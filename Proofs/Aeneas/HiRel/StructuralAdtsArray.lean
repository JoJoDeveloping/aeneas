/-
  Layer-2 Structural Fixed-Size Array `HiTyRel` Combinators (`Aeneas.HiRel.StructuralAdtsArray`).


  Implements Sections 4–6 of `M15` over `SemCtx.empty` (`§3.2`, `§3.6`, `§7.2`), importing
  `Proofs.Aeneas.HiRel.StructuralAdtsCore` (Sections 0–3):
  - Section 4: Fixed-size array combinator (`arrayHiTyRel` for `[T; N] ↔ { xs : List H_T.HiTy // xs.length = N }`),
      Layer-3 `arraySemTyInterp` & `ArraySemBridge` (direct and `PolyTyDef.Array`), sequential
      `arrayDropItree`, marker preservation (`HiCopy`, `HiPureDrop`, `HiSend`, `HiSync`, `HiAgree`),
      and element-indexing accessors (`array_ownHiPlace_index_acc`, `array_shrHiPlace_index`).
  - Section 5: N-variant enum combinator (`enumHiTyRel` for `enum E<T1..Tk>` over per-variant
      `FieldHiList` descriptors `EnumVariantHiSpec`), Layer-3 `enumSemTyInterp` & `EnumSemBridge`
      (direct and `PolyTyDef.Adt` `.Enum`), per-variant `enumDropItree`, marker preservation, and
      downcast / variant-construction accessors.
  - Section 6: Silent typeclass sanity canaries (`private example`).
-/
import Proofs.Aeneas.HiRel.StructuralAdtsCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.HiRel

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC

/-! ## Section 4: Fixed-Size Array Combinator (`arrayHiTyRel`) -/

section ArrayHiTyRelSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ### Layer-3 Fixed-Size Array Predicates & `SemTyInterp` -/

/-- Canonical `ResolvedTy` for sized MiniRust fixed-size array `.Array rElem.ty (Int.ofNat N)`. -/
def arrayResolvedTy (rElem : ResolvedTy) (elemSz : Size) (elemAl : Align) (N : Nat) : ResolvedTy where
  ty := .Array rElem.ty (Int.ofNat N)
  pointee := {
    layout := .Sized ⟨N * elemSz.raw⟩ elemAl
    inhabited := rElem.pointee.inhabited
    unsafe_cells := .Sized []
    freeze := rElem.pointee.freeze
    unpin := rElem.pointee.unpin
  }

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem arrayResolvedTy_wf (pc : ProgCtx T) (rElem : ResolvedTy) (elemSz : Size) (elemAl : Align)
    (N : Nat) (helay : rElem.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf : (Ty.Array rElem.ty (Int.ofNat N)).Wf T pc.env.prog) :
    LLBC.Poly.ResolvedTyWf T pc.env.prog (arrayResolvedTy rElem elemSz elemAl N) := by
  have hwl := Ty.wf_array_layout T pc.env.prog rElem.ty (Int.ofNat N) elemSz elemAl hwf helay
  have hlay_arr : (Ty.Array rElem.ty (Int.ofNat N)).layout? T = some (.Sized ⟨N * elemSz.raw⟩ elemAl) := by
    simpa using hwl.2.2.2
  have hvsz := sa_validSize_of_tyWf hwf hlay_arr
  have hcells : UnsafeCellStrategy.checkCells [] ⟨N * elemSz.raw⟩ = .ok () := by
    have hle : Size.ZERO ≤ (⟨N * elemSz.raw⟩ : Size) := Nat.zero_le _
    simp [UnsafeCellStrategy.checkCells, ensureWfPure, hle]
  refine ⟨hwf, hlay_arr, ?_, trivial⟩
  unfold PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf ensureWfPure
  dsimp only [arrayResolvedTy]
  simp only [hvsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  exact hcells

/-- Element-wise `ownPlace` recursion at `placeOffset p ⟨k * elemSz.raw⟩`. -/
def arrayOwnPlaceElems (I_T : SemTyInterp T GF pc) (p : MrPlace) (elemSz : Size)
    (k : Nat) (γt : LLBCThreadId) : List LLBCVal → IProp GF
  | [] => iprop(emp)
  | v :: vs =>
    iprop(I_T.ownPlace γt (placeOffset p ⟨k * elemSz.raw⟩) v ∗
      arrayOwnPlaceElems I_T p elemSz (k + 1) γt vs)

/-- Element-wise `shrPlace` recursion at `placeOffset p ⟨k * elemSz.raw⟩`. -/
def arrayShrPlaceElems (I_T : SemTyInterp T GF pc) (q : Qp) (p : MrPlace) (elemSz : Size)
    (k : Nat) (γt : LLBCThreadId) : List LLBCVal → IProp GF
  | [] => iprop(emp)
  | u :: us =>
    iprop(I_T.shrPlace γt q (placeOffset p ⟨k * elemSz.raw⟩) u ∗
      arrayShrPlaceElems I_T q p elemSz (k + 1) γt us)

/-- Element-wise `ownNoAddr` list recursion. -/
def arrayOwnNoAddrElems (I_T : SemTyInterp T GF pc) (γt : LLBCThreadId) : List LLBCVal → IProp GF
  | [] => iprop(emp)
  | v :: vs => iprop(I_T.ownNoAddr γt v ∗ arrayOwnNoAddrElems I_T γt vs)

/-- Element-wise `live_place_pts` recursion for array values. -/
def arrayPtsElems (pc : ProgCtx T) (elemTy : Ty) (p : MrPlace) (elemSz : Size)
    (k : Nat) : List MrValue → IProp GF
  | [] => iprop(emp)
  | mv :: mvs =>
    iprop(live_place_pts T pc.env (placeOffset p ⟨k * elemSz.raw⟩) (.own 1) mv elemTy ∗
      arrayPtsElems pc elemTy p elemSz (k + 1) mvs)

/-- Layer-3 `ownPlace` predicate for `[T; N]` over `I_T : SemTyInterp`. -/
def arrayOwnPlace (pc : ProgCtx T) (I_T : SemTyInterp T GF pc) (N : Nat) (elemSz : Size)
    (γt : LLBCThreadId) (p : MrPlace) : LLBCVal → IProp GF
  | .bot => live_place_pts_uninit T pc.env p (.own 1) (.Array I_T.resolvedTy.ty (Int.ofNat N))
  | .loanMut ℓ | .loanShr ℓ _ => iprop(ℓ ↦addr p)
  | .array vs =>
    if vs.length = N then
      iprop(∃ id off, place_meta T p (.Array I_T.resolvedTy.ty (Int.ofNat N)) id off ∗
        arrayOwnPlaceElems I_T p elemSz 0 γt vs)
    else iprop(⌜False⌝)
  | _ => iprop(⌜False⌝)

/-- Layer-3 `shrPlace` predicate for `[T; N]` over `I_T : SemTyInterp`. -/
def arrayShrPlace (pc : ProgCtx T) (I_T : SemTyInterp T GF pc) (N : Nat) (elemSz : Size)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) : LLBCVal → IProp GF
  | .array us =>
    if us.length = N then
      iprop(∃ id off, place_meta T p (.Array I_T.resolvedTy.ty (Int.ofNat N)) id off ∗
        arrayShrPlaceElems I_T q p elemSz 0 γt us)
    else iprop(⌜False⌝)
  | _ => iprop(⌜False⌝)

/-- Layer-3 `ownNoAddr` predicate for `[T; N]`. -/
def arrayOwnNoAddr (I_T : SemTyInterp T GF pc) (N : Nat) (γt : LLBCThreadId) : LLBCVal → IProp GF
  | .array vs => iprop(⌜vs.length = N⌝ ∗ arrayOwnNoAddrElems I_T γt vs)
  | _ => iprop(⌜False⌝)

/-- List-level `concretizes` for fixed-size arrays. -/
def arrayConcretizesList (I_T : SemTyInterp T GF pc) : List LLBCVal → List MrValue → IProp GF
  | [], [] => iprop(emp)
  | v :: vs, mv :: mvs => iprop(I_T.concretizes v mv ∗ arrayConcretizesList I_T vs mvs)
  | _, _ => iprop(⌜False⌝)

/-- Layer-3 `concretizes` predicate for `[T; N]`. -/
def arrayConcretizes (I_T : SemTyInterp T GF pc) (N : Nat) (v : LLBCVal) (mv : MrValue) : IProp GF :=
  match v, mv with
  | .array vs, .Tuple mvs =>
    iprop(⌜vs.length = N ∧ mvs.length = vs.length⌝ ∗ arrayConcretizesList I_T vs mvs)
  | _, _ => iprop(⌜False⌝)

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem sa_arr_ptsElems_iff_bigSepL (pc : ProgCtx T) (elemTy : Ty) (p : MrPlace) (elemSz : Size) :
    ∀ (k : Nat) (mvs : List MrValue),
      arrayPtsElems pc elemTy p elemSz k mvs ⊣⊢@{IProp GF}
        ([∗list] i ↦ mv ∈ mvs, live_place_pts T pc.env (placeOffset p ⟨(k + i) * elemSz.raw⟩) (.own 1) mv elemTy)
  | _, [] => by dsimp only [arrayPtsElems]; rw [BigSepL.bigSepL_nil.to_eq]; exact .rfl
  | k, mv :: mvs => by
    dsimp only [arrayPtsElems]; rw [BigSepL.bigSepL_cons.to_eq]
    have hshift : ([∗list] i ↦ x ∈ mvs,
          live_place_pts T pc.env (placeOffset p ⟨(k + (i + 1)) * elemSz.raw⟩) (.own 1) x elemTy : IProp GF) =
        ([∗list] i ↦ x ∈ mvs,
          live_place_pts T pc.env (placeOffset p ⟨(k + 1 + i) * elemSz.raw⟩) (.own 1) x elemTy) := by
      apply BigSepL.bigSepL_eq; intro i x _; rw [show k + (i + 1) = k + 1 + i by omega]
    rw [hshift]; have ih := sa_arr_ptsElems_iff_bigSepL pc elemTy p elemSz (k + 1) mvs
    have hk0 : k * elemSz.raw = (k + 0) * elemSz.raw := by simp
    isplit <;> iintro ⟨H1, H2⟩ <;> isplitl [H1]
    · rw [← hk0]; iexact H1
    · iapply ih.mp; iexact H2
    · rw [hk0]; iexact H1
    · iapply ih.mpr; iexact H2

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem sa_arr_ptsElems_zero_iff (pc : ProgCtx T) (elemTy : Ty) (p : MrPlace) (elemSz : Size) (mvs : List MrValue) :
    arrayPtsElems pc elemTy p elemSz 0 mvs ⊣⊢@{IProp GF}
      ([∗list] i ↦ mv ∈ mvs, live_place_pts T pc.env (placeOffset p ⟨i * elemSz.raw⟩) (.own 1) mv elemTy) := by
  have h := sa_arr_ptsElems_iff_bigSepL (GF := GF) pc elemTy p elemSz 0 mvs
  have hz : ([∗list] i ↦ mv ∈ mvs, live_place_pts T pc.env (placeOffset p ⟨(0 + i) * elemSz.raw⟩) (.own 1) mv elemTy : IProp GF) =
      ([∗list] i ↦ mv ∈ mvs, live_place_pts T pc.env (placeOffset p ⟨i * elemSz.raw⟩) (.own 1) mv elemTy) := by
    apply BigSepL.bigSepL_eq; intro i x _; simp
  rw [hz] at h; exact h

private theorem sa_arr_concretizesList_persistent (I_T : SemTyInterp T GF pc) :
    ∀ vs mvs, Persistent (PROP := IProp GF) (arrayConcretizesList I_T vs mvs)
  | [], [] | [], _ :: _ | _ :: _, [] => by dsimp only [arrayConcretizesList]; infer_instance
  | v :: vs, mv :: mvs => by
    haveI := I_T.concretizes_persistent v mv
    haveI := sa_arr_concretizesList_persistent I_T vs mvs
    dsimp only [arrayConcretizesList]; infer_instance

private theorem sa_arr_concretizesList_valid (I_T : SemTyInterp T GF pc) :
    ∀ vs mvs, arrayConcretizesList I_T vs mvs ⊢@{IProp GF}
      array_elems_valid T pc.env I_T.resolvedTy.ty mvs
  | [], [] => by dsimp only [arrayConcretizesList]; unfold array_elems_valid; exact .rfl
  | [], _ :: _ | _ :: _, [] => by dsimp only [arrayConcretizesList]; exact sa_false_entails
  | v :: vs, mv :: mvs => by
    dsimp only [arrayConcretizesList]; iintro ⟨Hc, Hrc⟩
    conv => rhs; unfold array_elems_valid
    isplitl [Hc]; · iapply I_T.concretizes_valid v mv $$ Hc
    · iapply sa_arr_concretizesList_valid I_T vs mvs $$ Hrc

private theorem sa_arr_shrElems_fractional (I_T : SemTyInterp T GF pc) (γt : LLBCThreadId)
    (p : MrPlace) (elemSz : Size) :
    ∀ (k : Nat) (us : List LLBCVal),
      Fractional (PROP := IProp GF) (fun q => arrayShrPlaceElems I_T q p elemSz k γt us)
  | _, [] => by
    constructor; intro _ _; dsimp only [arrayShrPlaceElems]; isplit <;> iintro _
    · isplitl [] <;> itrivial
    · itrivial
  | k, u :: us => by
    have hf1 := I_T.shrPlace_fractional γt (placeOffset p ⟨k * elemSz.raw⟩) u
    have hf2 := sa_arr_shrElems_fractional I_T γt p elemSz (k + 1) us
    constructor; intro q₁ q₂; dsimp only [arrayShrPlaceElems]; isplit
    · iintro ⟨Hh, Ht⟩
      icases (hf1.fractional q₁ q₂).mp $$ Hh with ⟨Hh1, Hh2⟩
      icases (hf2.fractional q₁ q₂).mp $$ Ht with ⟨Ht1, Ht2⟩
      isplitl [Hh1 Ht1]
      · iframe Hh1 Ht1
      · iframe Hh2 Ht2
    · iintro ⟨⟨Hh1, Ht1⟩, ⟨Hh2, Ht2⟩⟩
      isplitl [Hh1 Hh2]
      · iapply (hf1.fractional q₁ q₂).mpr; iframe Hh1 Hh2
      · iapply (hf2.fractional q₁ q₂).mpr; iframe Ht1 Ht2

private theorem arrayShrPlace_fractional (pc : ProgCtx T) (I_T : SemTyInterp T GF pc)
    (N : Nat) (elemSz : Size) (γt : LLBCThreadId) (p : MrPlace) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => arrayShrPlace pc I_T N elemSz γt q p u) := by
  cases u with
  | array us =>
    dsimp only [arrayShrPlace]
    by_cases hlen : us.length = N
    · simp only [hlen, ↓reduceIte]
      have hf := sa_arr_shrElems_fractional I_T γt p elemSz 0 us
      constructor; intro q₁ q₂; isplit
      · iintro ⟨%id, %off, #Hm, Helems⟩
        icases (hf.fractional q₁ q₂).mp $$ Helems with ⟨H1, H2⟩
        isplitl [H1] <;> iexists id, off <;> isplitr <;> first | iexact Hm | iexact H1 | iexact H2
      · iintro ⟨⟨%i1, %o1, #Hm1, H1⟩, ⟨%i2, %o2, #Hm2, H2⟩⟩
        ihave %heq := place_meta_agree T p (.Array I_T.resolvedTy.ty (Int.ofNat N)) i1 i2 o1 o2 $$ Hm1 Hm2
        obtain ⟨rfl, rfl⟩ := heq
        iexists i1, o1; isplitr; · iexact Hm1
        iapply (hf.fractional q₁ q₂).mpr; iframe H1 H2
    · simp only [hlen, ↓reduceIte]; exact sa_fractional_false
  | _ => dsimp only [arrayShrPlace]; exact sa_fractional_false

private theorem sa_arr_elems_iff_ownVal (I_T : SemTyInterp T GF pc)
    (hsized : I_T.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) (elemSz : Size) :
    ∀ (k : Nat) (vs : List LLBCVal),
      vs.all (fun x => !x.hasOuterLoan) = true →
      vs.all LLBCVal.hasNoBot = true →
      vs.all LLBCVal.hasNoOuterUnsafeCell = true →
      (I_T.resolvedTy.pointee.freeze = true ∨ vs.all LLBCVal.hasNoOuterAdt = true) →
      arrayOwnPlaceElems I_T p elemSz k γt vs ⊣⊢@{IProp GF}
        ∃ mvs : List MrValue, ⌜mvs.length = vs.length⌝ ∗
          arrayPtsElems pc I_T.resolvedTy.ty p elemSz k mvs ∗
          arrayConcretizesList I_T vs mvs ∗
          arrayOwnNoAddrElems I_T γt vs
  | _, [], _, _, _, _ => by
    dsimp only [arrayOwnPlaceElems, arrayOwnNoAddrElems]; isplit
    · iintro _; iexists []; isplitr; · ipureintro; rfl
      isplitr; · { unfold arrayPtsElems; itrivial }
      isplitr; · { unfold arrayConcretizesList; itrivial }
      · itrivial
    · iintro _; itrivial
  | k, v :: vs, hno, hbot, huc, hfr => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hno hbot huc
    have hfr1 : I_T.resolvedTy.pointee.freeze = true ∨ v.hasNoOuterAdt = true :=
      hfr.elim Or.inl (fun ha => Or.inr (by simp only [List.all_cons, Bool.and_eq_true] at ha; exact ha.1))
    have hfr2 : I_T.resolvedTy.pointee.freeze = true ∨ vs.all LLBCVal.hasNoOuterAdt = true :=
      hfr.elim Or.inl (fun ha => Or.inr (by simp only [List.all_cons, Bool.and_eq_true] at ha; exact ha.2))
    have hiff1 := I_T.ownPlace_iff_ownVal γt (placeOffset p ⟨k * elemSz.raw⟩) v hsized hno.1 hbot.1 huc.1 hfr1
    have hiff2 := sa_arr_elems_iff_ownVal I_T hsized γt p elemSz (k + 1) vs hno.2 hbot.2 huc.2 hfr2
    dsimp only [arrayOwnPlaceElems, arrayOwnNoAddrElems]; isplit
    · iintro ⟨Hhd, Htl⟩
      icases hiff1.mp $$ Hhd with ⟨%mv0, Hpts0, #Hc0, Hna0⟩
      icases hiff2.mp $$ Htl with ⟨%mvs, %hlen, Hpts_tl, Hc_tl, Hna_tl⟩
      haveI := sa_arr_concretizesList_persistent I_T vs mvs
      icases Hc_tl with #Hc_tl'
      iexists (mv0 :: mvs); isplitr; · ipureintro; simp [hlen]
      dsimp only [arrayPtsElems, arrayConcretizesList]
      isplitl [Hpts0 Hpts_tl]; · iframe Hpts0 Hpts_tl
      isplitr [Hna0 Hna_tl]; · iframe Hc0 Hc_tl'
      · iframe Hna0 Hna_tl
    · iintro ⟨%mvs, %hlen, Hpts, Hc, Hna⟩
      cases mvs with
      | nil => simp at hlen
      | cons mv0 mvs =>
        iunfold arrayPtsElems at Hpts
        iunfold arrayConcretizesList at Hc
        haveI := sa_arr_concretizesList_persistent I_T vs mvs
        icases Hpts with ⟨Hpts0, Hpts_tl⟩
        icases Hc with ⟨#Hc0, #Hc_tl⟩
        icases Hna with ⟨Hna0, Hna_tl⟩
        isplitl [Hpts0 Hna0]; · { iapply hiff1.mpr; iexists mv0; iframe Hpts0 Hc0 Hna0 }
        · iapply hiff2.mpr; iexists mvs; isplitr; · { ipureintro; simpa using hlen }; iframe Hpts_tl Hc_tl Hna_tl

private theorem sa_arr_elems_share (I_T : SemTyInterp T GF pc)
    (hz : ∀ v, I_T.shareSteps v = 0 ∧ I_T.unshareSteps v = 0)
    (γt : LLBCThreadId) (p : MrPlace) (elemSz : Size) (E : CoPset) :
    ∀ (k : Nat) (vs : List LLBCVal) (F : CoPset),
      vs.all LLBCVal.hasNoLoans = true → vs.all LLBCVal.hasNoBot = true →
      arrayOwnPlaceElems I_T p elemSz k γt vs ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ us : List LLBCVal, ⌜List.Forall₂ ShareRel vs us⌝ ∗
          arrayShrPlaceElems I_T 1 p elemSz k γt us ∗ NaPool γt F
  | _, [], F, _, _ => by
    dsimp only [arrayOwnPlaceElems]; iintro ⟨_, Hpool⟩; imodintro; iexists []
    isplitr; · ipureintro; exact .nil
    isplitr; · { dsimp only [arrayShrPlaceElems]; itrivial }; · iexact Hpool
  | k, v :: vs, F, hno, hbot => by
    simp only [List.all_cons, Bool.and_eq_true] at hno hbot
    dsimp only [arrayOwnPlaceElems]; iintro ⟨⟨Hhd, Htl⟩, Hpool⟩
    imod (I_T.share_keyed_zero γt (placeOffset p ⟨k * elemSz.raw⟩) v E F hno.1 hbot.1 (hz v).1) $$
      [Hhd Hpool] with ⟨%u0, %hr0, Hsh0, Hpool1⟩
    · iframe Hhd Hpool
    imod (sa_arr_elems_share I_T hz γt p elemSz E (k + 1) vs F hno.2 hbot.2) $$
      [Htl Hpool1] with ⟨%us, %hfa, Hshs, Hpool2⟩
    · iframe Htl Hpool1
    imodintro; iexists (u0 :: us); isplitr; · ipureintro; exact .cons hr0 hfa
    dsimp only [arrayShrPlaceElems]; isplitl [Hsh0 Hshs]; · iframe Hsh0 Hshs
    · iexact Hpool2

private theorem sa_arr_elems_unshare (I_T : SemTyInterp T GF pc)
    (hz : ∀ v, I_T.shareSteps v = 0 ∧ I_T.unshareSteps v = 0)
    (γt : LLBCThreadId) (p : MrPlace) (elemSz : Size) (E : CoPset) :
    ∀ (k : Nat) (us : List LLBCVal) (F : CoPset),
      us.foldr (fun u acc => I_T.unshareMask u ∪ acc) ∅ ⊆ E →
      arrayShrPlaceElems I_T 1 p elemSz k γt us ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ vs' : List LLBCVal, ⌜List.Forall₂ ShareRel vs' us⌝ ∗
          arrayOwnPlaceElems I_T p elemSz k γt vs' ∗ NaPool γt F
  | _, [], F, _ => by
    dsimp only [arrayShrPlaceElems]; iintro ⟨_, Hpool⟩; imodintro; iexists []
    isplitr; · ipureintro; exact .nil
    isplitr; · { dsimp only [arrayOwnPlaceElems]; itrivial }; · iexact Hpool
  | k, u :: us, F, hmask => by
    dsimp only [List.foldr] at hmask
    obtain ⟨hm1, hm2⟩ := sa_copset_union_subset hmask
    dsimp only [arrayShrPlaceElems]; iintro ⟨⟨Hhd, Htl⟩, Hpool⟩
    imod (I_T.unshare_keyed_zero γt (placeOffset p ⟨k * elemSz.raw⟩) u E F hm1 (hz u).2) $$
      [Hhd Hpool] with ⟨%v0, %hr0, Hown0, Hpool1⟩
    · iframe Hhd Hpool
    imod (sa_arr_elems_unshare I_T hz γt p elemSz E (k + 1) us F hm2) $$
      [Htl Hpool1] with ⟨%vs', %hfa, Howns, Hpool2⟩
    · iframe Htl Hpool1
    imodintro; iexists (v0 :: vs'); isplitr; · ipureintro; exact .cons hr0 hfa
    dsimp only [arrayOwnPlaceElems]; isplitl [Hown0 Howns]; · iframe Hown0 Howns
    · iexact Hpool2

private theorem sa_arr_foldr_mask_sub {α : Type _} (f : α → CoPset) (E : CoPset)
    (h : ∀ x, f x ⊆ E) : ∀ xs : List α, xs.foldr (fun x acc => f x ∪ acc) ∅ ⊆ E
  | [] => LawfulSet.empty_subset
  | x :: xs => sa_copset_subset_union (h x) (sa_arr_foldr_mask_sub f E h xs)

private theorem sa_arr_noOuterLoan_of_array {vs : List LLBCVal}
    (hno : (LLBCVal.array vs).hasOuterLoan = false) :
    vs.all (fun x => !x.hasOuterLoan) = true := by
  rw [LLBCVal.hasOuterLoan_array] at hno; rw [List.all_eq_true]; intro x hx
  cases hx_eq : x.hasOuterLoan
  · rfl
  · exfalso; have hany := List.any_eq_true.mpr ⟨x, hx, hx_eq⟩; rw [hany] at hno; cases hno

private theorem arraySem_send_of_iff {I_T arrSem : SemTyInterp T GF pc}
    {N : Nat} {elemSz : Size}
    (hown : ∀ γt p v, arrSem.ownPlace γt p v ⊣⊢@{IProp GF} arrayOwnPlace pc I_T N elemSz γt p v)
    (hona : ∀ γt v, arrSem.ownNoAddr γt v ⊣⊢@{IProp GF} arrayOwnNoAddr I_T N γt v)
    (hs : IsSemSend I_T) : IsSemSend arrSem := by
  have he_own : ∀ γt₁ γt₂ p k vs,
      arrayOwnPlaceElems I_T p elemSz k γt₁ vs ⊢@{IProp GF} arrayOwnPlaceElems I_T p elemSz k γt₂ vs := by
    intro γt₁ γt₂ p k vs; induction vs generalizing k with
    | nil => exact .rfl
    | cons v vs ih =>
      dsimp only [arrayOwnPlaceElems]; iintro ⟨Hh, Ht⟩; isplitl [Hh]
      · iapply hs.1 γt₁ γt₂ _ v $$ Hh
      · iapply ih (k + 1) $$ Ht
  have he_na : ∀ γt₁ γt₂ vs,
      arrayOwnNoAddrElems I_T γt₁ vs ⊢@{IProp GF} arrayOwnNoAddrElems I_T γt₂ vs := by
    intro γt₁ γt₂ vs; induction vs with
    | nil => exact .rfl
    | cons v vs ih =>
      dsimp only [arrayOwnNoAddrElems]; iintro ⟨Hh, Ht⟩; isplitl [Hh]
      · iapply hs.2 γt₁ γt₂ v $$ Hh
      · iapply ih $$ Ht
  constructor
  · intro γt₁ γt₂ p v; refine (hown γt₁ p v).1.trans (BI.Entails.trans ?_ (hown γt₂ p v).2)
    cases v <;> dsimp only [arrayOwnPlace] <;> try exact .rfl
    rename_i vs; split
    · iintro ⟨%id, %off, #Hm, Helems⟩; iexists id, off; isplitr; · iexact Hm
      iapply he_own γt₁ γt₂ p 0 vs $$ Helems
    · exact .rfl
  · intro γt₁ γt₂ v; refine (hona γt₁ v).1.trans (BI.Entails.trans ?_ (hona γt₂ v).2)
    cases v <;> dsimp only [arrayOwnNoAddr] <;> try exact .rfl
    rename_i vs
    iintro ⟨%hlen, Hna⟩; isplitr; · { ipureintro; exact hlen }
    iapply he_na γt₁ γt₂ vs $$ Hna

private theorem arraySem_sync_of_iff {I_T arrSem : SemTyInterp T GF pc}
    {N : Nat} {elemSz : Size}
    (hshr : ∀ γt q p u, arrSem.shrPlace γt q p u ⊣⊢@{IProp GF} arrayShrPlace pc I_T N elemSz γt q p u)
    (hs : IsSemSync I_T) : IsSemSync arrSem := by
  have he_shr : ∀ γt₁ γt₂ q p k us,
      arrayShrPlaceElems I_T q p elemSz k γt₁ us ⊢@{IProp GF} arrayShrPlaceElems I_T q p elemSz k γt₂ us := by
    intro γt₁ γt₂ q p k us; induction us generalizing k with
    | nil => exact .rfl
    | cons u us ih =>
      dsimp only [arrayShrPlaceElems]; iintro ⟨Hh, Ht⟩; isplitl [Hh]
      · iapply hs γt₁ γt₂ q _ u $$ Hh
      · iapply ih (k + 1) $$ Ht
  intro γt₁ γt₂ q p u; refine (hshr γt₁ q p u).1.trans (BI.Entails.trans ?_ (hshr γt₂ q p u).2)
  cases u <;> dsimp only [arrayShrPlace] <;> try exact .rfl
  rename_i us; split
  · iintro ⟨%id, %off, #Hm, Helems⟩; iexists id, off; isplitr; · iexact Hm
    iapply he_shr γt₁ γt₂ q p 0 us $$ Helems
  · exact .rfl

/-- Direct Layer-3 `SemTyInterp` for fixed-size arrays `[T; N]` over `H_T : HiTyRel`. -/
def arraySemTyInterp (pc : ProgCtx T) (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf : (Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog) :
    SemTyInterp T GF pc where
  resolvedTy := arrayResolvedTy H_T.semInterp.resolvedTy elemSz elemAl N
  tyWf := arrayResolvedTy_wf pc H_T.semInterp.resolvedTy elemSz elemAl N helay hwf
  isCycleStub_false := rfl
  concretizes := arrayConcretizes H_T.semInterp N
  ownNoAddr := arrayOwnNoAddr H_T.semInterp N
  ownPlace := arrayOwnPlace pc H_T.semInterp N elemSz
  shrPlace := arrayShrPlace pc H_T.semInterp N elemSz
  unshareMask := fun v_sh => match v_sh with
    | .array us => us.foldr (fun u acc => H_T.semInterp.unshareMask u ∪ acc) ∅
    | _ => ∅
  unshareMask_sub := fun v_sh => by
    cases v_sh with
    | array us => exact sa_arr_foldr_mask_sub H_T.semInterp.unshareMask ↑syncN H_T.semInterp.unshareMask_sub us
    | _ => exact LawfulSet.empty_subset
  shareSteps := fun _ => 0
  unshareSteps := fun _ => 0
  concretizes_persistent v mv := by
    cases v <;> cases mv <;> dsimp only [arrayConcretizes]
    case array.Tuple vs mvs => haveI := sa_arr_concretizesList_persistent H_T.semInterp; infer_instance
    all_goals infer_instance
  concretizes_valid v mv := by
    cases v <;> cases mv <;> dsimp only [arrayConcretizes]
    case array.Tuple vs mvs =>
      dsimp only [arrayResolvedTy]; simp only [val_valid]
      iintro ⟨⟨%hv, %hm⟩, Hc⟩
      isplitr; · { ipureintro; simp [SpecList.len, hv, hm] }
      · iapply sa_arr_concretizesList_valid H_T.semInterp vs mvs $$ Hc
    all_goals exact sa_false_entails
  ownPlace_bot _ _ _ := .rfl
  ownPlace_loanMut _ _ _ := .rfl
  ownPlace_loanShr _ _ _ _ := .rfl
  ownPlace_iff_ownVal γt p v _ hno hbot huc hfr := by
    cases v with
    | bot => simp at hbot
    | loanMut _ | loanShr _ _ => simp [LLBCVal.hasOuterLoan] at hno
    | array vs =>
      have hno' := sa_arr_noOuterLoan_of_array hno
      simp only [LLBCVal.hasNoBot_array] at hbot
      have huc' := sa_hasNoOuterUnsafeCell_array_all huc
      have hfr' : H_T.semInterp.resolvedTy.pointee.freeze = true ∨ vs.all LLBCVal.hasNoOuterAdt = true :=
        hfr.elim Or.inl (fun h => Or.inr (sa_hasNoOuterAdt_array_all h))
      have hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true := by
        have hle := H_T.semInterp.tyWf.layout_eq
        have hpl : H_T.semInterp.resolvedTy.pointee.layout = .Sized elemSz elemAl :=
          Option.some.inj (hle.symm.trans helay)
        rw [hpl]; rfl
      have hiff := sa_arr_elems_iff_ownVal H_T.semInterp hsized γt p elemSz 0 vs hno' hbot huc' hfr'
      have hsplit := fun mvs => live_place_pts_array_split (GF := GF) pc.env p (.own 1)
        mvs H_T.semInterp.resolvedTy.ty (Int.ofNat N) elemSz elemAl hwf helay
      dsimp only [arrayOwnPlace, arrayConcretizes, arrayOwnNoAddr, arrayResolvedTy]
      by_cases hlen : vs.length = N
      · simp only [hlen, ↓reduceIte]; isplit
        · iintro ⟨%id, %off, #Hm, Helems⟩
          icases hiff.mp $$ Helems with ⟨%mvs, %hmvs, Hpts_e, Hc, Hna⟩
          haveI := sa_arr_concretizesList_persistent H_T.semInterp vs mvs
          icases Hc with #Hc'
          iexists (.Tuple mvs)
          isplitl [Hpts_e]
          · iapply (hsplit mvs).mpr; iexists id, off; isplitr; · iexact Hm
            isplitr; · { ipureintro; exact hmvs.trans (hlen.trans (Int.toNat_natCast N).symm) }
            iapply (sa_arr_ptsElems_zero_iff (GF := GF) pc H_T.semInterp.resolvedTy.ty p elemSz mvs).mp
            iexact Hpts_e
          isplitr [Hna]
          · isplitr; · { ipureintro; exact ⟨hlen, hmvs⟩ }
            · iexact Hc'
          · isplitr; · { ipureintro; trivial }
            · iexact Hna
        · iintro ⟨%mv, Hpts, Hc, _, Hna⟩
          cases mv with
          | Tuple mvs =>
            icases Hc with ⟨⟨_, %hmvs⟩, Hc⟩
            icases (hsplit mvs).mp $$ Hpts with ⟨%id, %off, #Hm, _, Hpts_e⟩
            iexists id, off; isplitr; · iexact Hm
            iapply hiff.mpr; iexists mvs; isplitr; · { ipureintro; exact hmvs }
            isplitl [Hpts_e]
            · iapply (sa_arr_ptsElems_zero_iff (GF := GF) pc H_T.semInterp.resolvedTy.ty p elemSz mvs).mpr
              iexact Hpts_e
            · iframe Hc Hna
          | _ => icases Hc with %hf; cases hf
      · simp only [hlen, ↓reduceIte]; isplit
        · iintro %hf; cases hf
        · iintro ⟨%mv, _, _, %hf, _⟩; cases hf
    | _ =>
      dsimp only [arrayOwnPlace, arrayConcretizes, arrayOwnNoAddr]; isplit
      · iintro %hf; cases hf
      · iintro ⟨%mv, _, Hc, _⟩; cases mv <;> (icases Hc with %hf; cases hf)
  shrPlace_fractional := arrayShrPlace_fractional pc H_T.semInterp N elemSz
  share_keyed γt p v E F hno hbot := by
    cases v with
    | bot => simp at hbot
    | loanMut _ | loanShr _ _ => simp at hno
    | array vs =>
      simp only [LLBCVal.hasNoLoans_array, LLBCVal.hasNoBot_array] at hno hbot
      dsimp only [arrayOwnPlace, arrayShrPlace, step_fupdN]
      by_cases hlen : vs.length = N
      · simp only [hlen, ↓reduceIte]
        iintro ⟨⟨%id, %off, #Hm, Helems⟩, Hpool⟩
        imod (sa_arr_elems_share H_T.semInterp H_T.zeroShareSteps γt p elemSz E 0 vs F hno hbot) $$
          [Helems Hpool] with ⟨%us, %hfa, Hshs, Hpool'⟩
        · iframe Helems Hpool
        imodintro; iexists (.array us); isplitr; · ipureintro; exact .array hfa
        isplitr [Hpool']
        · simp only [hfa.length_eq.symm.trans hlen, ↓reduceIte]
          iexists id, off; isplitr; · iexact Hm
          iexact Hshs
        · iexact Hpool'
      · simp only [hlen, ↓reduceIte]; iintro ⟨%hf, _⟩; cases hf
    | _ => dsimp only [arrayOwnPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf
  unshare_keyed γt p u E F hmask := by
    cases u with
    | array us =>
      dsimp only [arrayShrPlace, arrayOwnPlace, step_fupdN] at hmask ⊢
      by_cases hlen : us.length = N
      · simp only [hlen, ↓reduceIte]
        iintro ⟨⟨%id, %off, #Hm, Helems⟩, Hpool⟩
        imod (sa_arr_elems_unshare H_T.semInterp H_T.zeroShareSteps γt p elemSz E 0 us F hmask) $$
          [Helems Hpool] with ⟨%vs', %hfa, Howns, Hpool'⟩
        · iframe Helems Hpool
        imodintro; iexists (.array vs'); isplitr; · ipureintro; exact .array hfa
        isplitr [Hpool']
        · simp only [hfa.length_eq.trans hlen, ↓reduceIte]
          iexists id, off; isplitr; · iexact Hm
          iexact Howns
        · iexact Hpool'
      · simp only [hlen, ↓reduceIte]; iintro ⟨%hf, _⟩; cases hf
    | _ => dsimp only [arrayShrPlace, step_fupdN]; iintro ⟨%hf, _⟩; cases hf

theorem arraySemTyInterp_send (pc : ProgCtx T) (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf : (Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (hs : IsSemSend H_T.semInterp) :
    IsSemSend (arraySemTyInterp pc H_T N elemSz elemAl helay hwf) :=
  arraySem_send_of_iff (fun _ _ _ => .rfl) (fun _ _ => .rfl) hs

theorem arraySemTyInterp_sync (pc : ProgCtx T) (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf : (Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (hs : IsSemSync H_T.semInterp) :
    IsSemSync (arraySemTyInterp pc H_T N elemSz elemAl helay hwf) :=
  arraySem_sync_of_iff (fun _ _ _ _ => .rfl) hs

/-! ### `ArraySemBridge` (Direct & `PolyTyDef.Array`) -/

/-- Bridge interface packaging any Layer-3 `arrSem : SemTyInterp T GF pc`
    (direct `arraySemTyInterp` or `evalPolyTySem` on `PolyTyDef.Array`) over `I_T`. -/
structure ArraySemBridge (pc : ProgCtx T) (I_T arrSem : SemTyInterp T GF pc)
    (N : Nat) : Type where
  elem_sz : Size
  elem_al : Align
  elem_layout : I_T.resolvedTy.ty.layout? T = some (.Sized elem_sz elem_al)
  ty_eq : arrSem.resolvedTy.ty = .Array I_T.resolvedTy.ty (Int.ofNat N)
  zeroShareSteps : ∀ v, arrSem.shareSteps v = 0 ∧ arrSem.unshareSteps v = 0
  ownPlace_iff : ∀ γt p v,
    arrSem.ownPlace γt p v ⊣⊢@{IProp GF} arrayOwnPlace pc I_T N elem_sz γt p v
  shrPlace_iff : ∀ γt q p u,
    arrSem.shrPlace γt q p u ⊣⊢@{IProp GF} arrayShrPlace pc I_T N elem_sz γt q p u
  unshareMask_array_sub : ∀ us,
    arrSem.unshareMask (.array us) ⊆ us.foldr (fun u acc => I_T.unshareMask u ∪ acc) ∅
  send_of_elem : IsSemSend I_T → IsSemSend arrSem
  sync_of_elem : IsSemSync I_T → IsSemSync arrSem

private theorem sa_arr_elems_shrSplit (I_T : SemTyInterp T GF pc)
    (hSplit : ∀ p' u', ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, I_T.shrPlace γt q p' u' ⊣⊢@{IProp GF} Spine ∗ Core q))
    (p : MrPlace) (elemSz : Size) :
    ∀ (k : Nat) (us : List LLBCVal),
      ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
        Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
        (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
        (∀ γt q, arrayShrPlaceElems I_T q p elemSz k γt us ⊣⊢@{IProp GF} Spine ∗ Core q)
  | _, [] =>
    ⟨iprop(emp), fun _ => iprop(emp), inferInstance, inferInstance, fun _ => inferInstance,
      fun _ _ => by dsimp only [arrayShrPlaceElems]; exact BI.emp_sep.symm⟩
  | k, u :: us => by
    obtain ⟨S1, C1, hP1, hF1, hT1, hEq1⟩ := hSplit (placeOffset p ⟨k * elemSz.raw⟩) u
    obtain ⟨S2, C2, hP2, hF2, hT2, hEq2⟩ := sa_arr_elems_shrSplit I_T hSplit p elemSz (k + 1) us
    refine ⟨iprop(S1 ∗ S2), fun q => iprop(C1 q ∗ C2 q), inferInstance, inferInstance,
      fun _ => inferInstance, fun γt q => ?_⟩
    dsimp only [arrayShrPlaceElems]; isplit
    · iintro ⟨H1, H2⟩
      icases (hEq1 γt q).mp $$ H1 with ⟨#HS1, HC1⟩
      icases (hEq2 γt q).mp $$ H2 with ⟨#HS2, HC2⟩
      isplitl []; · iframe HS1 HS2
      · iframe HC1 HC2
    · iintro ⟨⟨HS1, HS2⟩, ⟨HC1, HC2⟩⟩
      isplitl [HS1 HC1]; · { iapply (hEq1 γt q).mpr; iframe HS1 HC1 }
      · iapply (hEq2 γt q).mpr; iframe HS2 HC2

theorem ArraySemBridge.shrPlace_split_timeless {I_T arrSem : SemTyInterp T GF pc} {N : Nat}
    (br : ArraySemBridge pc I_T arrSem N)
    (hSplit : ∀ p' u', ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, I_T.shrPlace γt q p' u' ⊣⊢@{IProp GF} Spine ∗ Core q))
    (p : MrPlace) (u : LLBCVal) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, arrSem.shrPlace γt q p u ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  cases u with
  | array us =>
    by_cases hlen : us.length = N
    · obtain ⟨S_el, C_el, hP_el, hF_el, hT_el, hEq_el⟩ :=
        sa_arr_elems_shrSplit I_T hSplit p br.elem_sz 0 us
      let MetaCore : Qp → IProp GF := fun _ =>
        iprop(∃ id off, place_meta T p (.Array I_T.resolvedTy.ty (Int.ofNat N)) id off)
      have hFm : Fractional (PROP := IProp GF) MetaCore := by
        constructor; intro _ _; dsimp only [MetaCore]; isplit
        · iintro ⟨%id, %off, #Hm⟩; isplitl [] <;> iexists id, off <;> iexact Hm
        · iintro ⟨⟨%id, %off, #Hm⟩, _⟩; iexists id, off; iexact Hm
      have hTm : ∀ q, Timeless (PROP := IProp GF) (MetaCore q) := fun _ => by
        dsimp only [MetaCore]; infer_instance
      refine ⟨S_el, fun q => iprop(MetaCore q ∗ C_el q), hP_el, inferInstance, fun _ => inferInstance, fun γt q => ?_⟩
      refine (br.shrPlace_iff γt q p (.array us)).trans ?_
      dsimp only [arrayShrPlace]; simp only [hlen, ↓reduceIte]; isplit
      · iintro ⟨%id, %off, #Hm, Helems⟩
        icases (hEq_el γt q).mp $$ Helems with ⟨#HS, HC⟩
        isplitl []; · iexact HS
        isplitr [HC]; · { iexists id, off; iexact Hm }
        · iexact HC
      · iintro ⟨#HS, ⟨%id, %off, #Hm⟩, HC⟩
        iexists id, off; isplitr; · iexact Hm
        iapply (hEq_el γt q).mpr; iframe HS HC
    · exact sa_split_timeless_false _ fun γt q =>
        (br.shrPlace_iff γt q p (.array us)).1.trans (by
          dsimp only [arrayShrPlace]; simp only [hlen, ↓reduceIte]; exact .rfl)
  | _ =>
    exact sa_split_timeless_false _ fun γt q =>
      (br.shrPlace_iff γt q p _).1.trans (by dsimp only [arrayShrPlace]; exact .rfl)

def arraySemBridge_direct (pc : ProgCtx T) (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf : (Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog) :
    ArraySemBridge pc H_T.semInterp (arraySemTyInterp pc H_T N elemSz elemAl helay hwf) N where
  elem_sz := elemSz
  elem_al := elemAl
  elem_layout := helay
  ty_eq := rfl
  zeroShareSteps _ := ⟨rfl, rfl⟩
  ownPlace_iff _ _ _ := .rfl
  shrPlace_iff _ _ _ _ := .rfl
  unshareMask_array_sub _ := CoPset.subseteq_refl
  send_of_elem hs := arraySemTyInterp_send pc H_T N elemSz elemAl helay hwf hs
  sync_of_elem hs := arraySemTyInterp_sync pc H_T N elemSz elemAl helay hwf hs

private theorem sa_arr_evalOwnPlaceElems_iff (κ : InstCtx T GF pc SemCtx.empty)
    (elemApp : TyApp) (I_T : SemTyInterp T GF pc) (p : MrPlace) (elemSz : Size) (γt : LLBCThreadId)
    (heq : SemTyPredsEquiv I_T.preds (evalTyAppPreds κ elemApp)) :
    ∀ (k : Nat) (vs : List LLBCVal),
      evalOwnPlaceArrayElems κ (evalTyAppPreds κ) elemApp p elemSz k γt vs 64 ⊣⊢@{IProp GF}
        arrayOwnPlaceElems I_T p elemSz k γt vs
  | _, [] => by rw [evalOwnPlaceArrayElems.eq_1]; dsimp only [arrayOwnPlaceElems]; exact .rfl
  | k, v :: vs => by
    rw [evalOwnPlaceArrayElems.eq_2]; dsimp only [arrayOwnPlaceElems]
    have h1 : (evalTyAppPreds κ elemApp).ownPlace γt (placeOffset p ⟨k * elemSz.raw⟩) v ⊣⊢@{IProp GF}
        I_T.ownPlace γt (placeOffset p ⟨k * elemSz.raw⟩) v :=
      (heq.ownPlace_iff γt _ v).symm
    have h2 := sa_arr_evalOwnPlaceElems_iff κ elemApp I_T p elemSz γt heq (k + 1) vs
    isplit <;> iintro ⟨H1, H2⟩ <;> isplitl [H1]
    · iapply h1.mp; rw [evalTyAppPreds_ownPlace]; iexact H1
    · iapply h2.mp; iexact H2
    · rw [← evalTyAppPreds_ownPlace]; iapply h1.mpr; iexact H1
    · iapply h2.mpr; iexact H2

private theorem sa_arr_evalShrPlaceElems_iff (κ : InstCtx T GF pc SemCtx.empty)
    (elemApp : TyApp) (I_T : SemTyInterp T GF pc) (q : Qp) (p : MrPlace) (elemSz : Size) (γt : LLBCThreadId)
    (heq : SemTyPredsEquiv I_T.preds (evalTyAppPreds κ elemApp)) :
    ∀ (k : Nat) (us : List LLBCVal),
      evalShrPlaceArrayElems κ (evalTyAppPreds κ) elemApp q p elemSz k γt us 64 ⊣⊢@{IProp GF}
        arrayShrPlaceElems I_T q p elemSz k γt us
  | _, [] => by rw [evalShrPlaceArrayElems.eq_1]; dsimp only [arrayShrPlaceElems]; exact .rfl
  | k, u :: us => by
    rw [evalShrPlaceArrayElems.eq_2]; dsimp only [arrayShrPlaceElems]
    have h1 : (evalTyAppPreds κ elemApp).shrPlace γt q (placeOffset p ⟨k * elemSz.raw⟩) u ⊣⊢@{IProp GF}
        I_T.shrPlace γt q (placeOffset p ⟨k * elemSz.raw⟩) u :=
      (heq.shrPlace_iff γt q _ u).symm
    have h2 := sa_arr_evalShrPlaceElems_iff κ elemApp I_T q p elemSz γt heq (k + 1) us
    isplit <;> iintro ⟨H1, H2⟩ <;> isplitl [H1]
    · iapply h1.mp; rw [evalTyAppPreds_shrPlace]; iexact H1
    · iapply h2.mp; iexact H2
    · rw [← evalTyAppPreds_shrPlace]; iapply h1.mpr; iexact H1
    · iapply h2.mpr; iexact H2

private theorem sa_arr_evalOwnNoAddrList_iff (κ : InstCtx T GF pc SemCtx.empty)
    (elemApp : TyApp) (I_T : SemTyInterp T GF pc) (γt : LLBCThreadId)
    (heq : SemTyPredsEquiv I_T.preds (evalTyAppPreds κ elemApp)) :
    ∀ (vs : List LLBCVal),
      evalOwnNoAddrList κ (evalTyAppPreds κ) (List.replicate vs.length elemApp) γt vs 64 ⊣⊢@{IProp GF}
        arrayOwnNoAddrElems I_T γt vs
  | [] => by
    rw [List.length_nil, List.replicate_zero, evalOwnNoAddrList.eq_1]
    dsimp only [arrayOwnNoAddrElems]; exact .rfl
  | v :: vs => by
    rw [List.length_cons, List.replicate_succ, evalOwnNoAddrList.eq_2]
    dsimp only [arrayOwnNoAddrElems]
    have h1 : (evalTyAppPreds κ elemApp).ownNoAddr γt v ⊣⊢@{IProp GF} I_T.ownNoAddr γt v :=
      (heq.ownNoAddr_iff γt v).symm
    have h2 := sa_arr_evalOwnNoAddrList_iff κ elemApp I_T γt heq vs
    isplit <;> iintro ⟨H1, H2⟩ <;> isplitl [H1]
    · iapply h1.mp; rw [evalTyAppPreds_ownNoAddr]; iexact H1
    · iapply h2.mp; iexact H2
    · rw [← evalTyAppPreds_ownNoAddr]; iapply h1.mpr; iexact H1
    · iapply h2.mpr; iexact H2

private theorem sa_arr_unshareMaskArray_sub (κ : InstCtx T GF pc SemCtx.empty)
    (elemApp : TyApp) (I_T : SemTyInterp T GF pc)
    (hmask : ∀ u, unshareMaskApp κ SemCtxShareWf.empty elemApp u 64 ⊆ I_T.unshareMask u) :
    ∀ (us : List LLBCVal),
      unshareMaskArray κ SemCtxShareWf.empty elemApp us 64 ⊆
        us.foldr (fun u acc => I_T.unshareMask u ∪ acc) ∅
  | [] => by unfold unshareMaskArray; exact LawfulSet.empty_subset
  | u :: us => by
    rw [unshareMaskArray.eq_2]; dsimp only [List.foldr]
    intro x hx
    rcases (LawfulSet.mem_union).mp hx with hx | hx
    · exact (LawfulSet.mem_union).mpr (Or.inl (hmask u x hx))
    · exact (LawfulSet.mem_union).mpr (Or.inr (sa_arr_unshareMaskArray_sub κ elemApp I_T hmask us x hx))

noncomputable def arraySemBridge_of_polyArray
    (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty)
    (hz : κ.ShareStepsZero)
    {arrPty : PolyTyId} {rty : ResolvedTy} {elem : PolyTyId} {cN : PolyConst}
    (hres : κ.resolvePoly? arrPty false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem cN))
    (hShareable : ShareablePoly κ arrPty)
    (I_T : SemTyInterp T GF pc) {N : Nat} {elemSz : Size} {elemAl : Align}
    (harr : rty.ty = .Array I_T.resolvedTy.ty (Int.ofNat N))
    (helay : I_T.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hElemEquiv : SemTyPredsEquiv I_T.preds (evalTyAppPreds κ (TyApp.ofPoly κ elem)))
    (hElemMask : ∀ iu, unshareMaskPoly κ SemCtxShareWf.empty elem iu ⊆ I_T.unshareMask iu) :
    ArraySemBridge pc I_T
      (evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
        κ hres hShareable) N := by
  let arrSem := evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
    κ hres hShareable
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ arrPty) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ arrPty false 64).trans hres
  unfold TyApp.ofPoly at h1
  dsimp only [TyApp.ofPoly] at hElemEquiv
  have hrl := resolveList?_ofPoly_base κ 64
  have htrs := resolveTraitArgs?_ofPoly_clause κ
  have hcnt : (Int.ofNat N).toNat = N := Int.toNat_natCast N
  have hown : ∀ γt p v, arrSem.ownPlace γt p v ⊣⊢@{IProp GF} arrayOwnPlace pc I_T N elemSz γt p v := by
    intro γt p v; change ownValPlace κ γt p arrPty v ⊣⊢@{IProp GF} arrayOwnPlace pc I_T N elemSz γt p v
    cases v with
    | bot =>
      rw [ownValPlace_bot κ hres hgp γt p]; dsimp only [arrayOwnPlace]; rw [harr]; exact .rfl
    | loanMut ℓ =>
      rw [ownValPlace_loanMut κ hres hgp γt p ℓ]; exact .rfl
    | loanShr ℓ s =>
      rw [ownValPlace_loanShr κ hres hgp γt p ℓ s]; exact .rfl
    | array vs =>
      dsimp only [arrayOwnPlace]
      by_cases hlen : vs.length = N
      · simp only [hlen, ↓reduceIte]
        have hlen' : vs.length = (Int.ofNat N).toNat := hlen.trans hcnt.symm
        unfold ownValPlace TyApp.ofPoly
        rw [evalTyAppPreds_poly_ownPlace_array κ h1 hrl htrs hgp harr helay γt p vs hlen', harr]
        have he := sa_arr_evalOwnPlaceElems_iff κ (TyApp.ofPoly κ elem) I_T p elemSz γt hElemEquiv 0 vs
        dsimp only [TyApp.ofPoly] at he
        isplit
        · iintro ⟨%id, %off, #Hm, He⟩; iexists id, off; isplitr; · iexact Hm
          iapply he.mp; iexact He
        · iintro ⟨%id, %off, #Hm, He⟩; iexists id, off; isplitr; · iexact Hm
          iapply he.mpr; iexact He
      · have hlen_f : (vs.length == (Int.ofNat N).toNat) = false := beq_false_of_ne (by omega)
        simp only [hlen, ↓reduceIte]
        unfold ownValPlace TyApp.ofPoly; rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
        unfold evalOwnPlacePoly
        simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, harr, helay, hlen_f, Bool.false_eq_true, ↓reduceIte]
        exact .rfl
    | _ =>
      dsimp only [arrayOwnPlace]
      unfold ownValPlace TyApp.ofPoly; rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
      unfold evalOwnPlacePoly
      simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, harr]
      exact .rfl
  have hshr : ∀ γt q p u, arrSem.shrPlace γt q p u ⊣⊢@{IProp GF} arrayShrPlace pc I_T N elemSz γt q p u := by
    intro γt q p u; change shrValPlace κ γt q p arrPty u ⊣⊢@{IProp GF} arrayShrPlace pc I_T N elemSz γt q p u
    cases u with
    | array us =>
      dsimp only [arrayShrPlace]
      by_cases hlen : us.length = N
      · simp only [hlen, ↓reduceIte]
        have hlen' : us.length = (Int.ofNat N).toNat := hlen.trans hcnt.symm
        unfold shrValPlace TyApp.ofPoly
        rw [evalTyAppPreds_poly_shrPlace_array κ h1 hrl htrs hgp harr helay γt q p us hlen', harr]
        have he := sa_arr_evalShrPlaceElems_iff κ (TyApp.ofPoly κ elem) I_T q p elemSz γt hElemEquiv 0 us
        dsimp only [TyApp.ofPoly] at he
        isplit
        · iintro ⟨%id, %off, #Hm, He⟩; iexists id, off; isplitr; · iexact Hm
          iapply he.mp; iexact He
        · iintro ⟨%id, %off, #Hm, He⟩; iexists id, off; isplitr; · iexact Hm
          iapply he.mpr; iexact He
      · have hlen_f : (us.length == (Int.ofNat N).toNat) = false := beq_false_of_ne (by omega)
        simp only [hlen, ↓reduceIte]
        unfold shrValPlace TyApp.ofPoly; rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]
        unfold evalShrPlacePoly
        simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, harr, helay, hlen_f, Bool.false_eq_true, ↓reduceIte]
        exact .rfl
    | _ =>
      dsimp only [arrayShrPlace]
      unfold shrValPlace TyApp.ofPoly; rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]
      unfold evalShrPlacePoly
      simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, harr]
      exact .rfl
  have hona : ∀ γt v, arrSem.ownNoAddr γt v ⊣⊢@{IProp GF} arrayOwnNoAddr I_T N γt v := by
    intro γt v; change ownValNoAddr κ γt arrPty v ⊣⊢@{IProp GF} arrayOwnNoAddr I_T N γt v
    unfold ownValNoAddr TyApp.ofPoly; rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp]
    cases v with
    | bot | loanMut _ | loanShr _ _ => exact .rfl
    | array vs =>
      dsimp only [arrayOwnNoAddr]; rw [harr]; dsimp only; rw [hcnt]
      have he := sa_arr_evalOwnNoAddrList_iff κ (TyApp.ofPoly κ elem) I_T γt hElemEquiv vs
      dsimp only [TyApp.ofPoly] at he
      isplit <;> iintro ⟨%hlen, Hna⟩ <;> (isplitr; · { ipureintro; exact hlen })
      · iapply he.mp; iexact Hna
      · iapply he.mpr; iexact Hna
    | _ => dsimp only [arrayOwnNoAddr]; rw [harr]; exact .rfl
  refine ⟨elemSz, elemAl, helay, harr,
    fun v => ⟨evalPolyTySem_shareSteps_eq_zero hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty
      SemCtxShareWf.empty κ hz hres hShareable v,
      evalPolyTySem_unshareSteps_eq_zero hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty
      SemCtxShareWf.empty κ hz hres hShareable v⟩,
    hown, hshr, ?_, ?_, ?_⟩
  · intro us; change unshareMaskPoly κ SemCtxShareWf.empty arrPty (.array us) ⊆ _
    unfold unshareMaskPoly TyApp.ofPoly; rw [← TyApp.polyWith_true, unshareMaskApp_polyWith]
    unfold unshareMaskPolyApp; simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, harr, helay]
    split
    · exact sa_arr_unshareMaskArray_sub κ (TyApp.ofPoly κ elem) I_T hElemMask us
    · exact LawfulSet.empty_subset
  · exact arraySem_send_of_iff hown hona
  · exact arraySem_sync_of_iff hshr

/-! ### `arrayHiTyRelWithSem`, `arrayHiTyRel`, & `arrayHiTyRel_of_polyArray` -/

/-- Element-wise `ownRel` list predicate for fixed-size arrays. -/
def arrayOwnRelList (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) :
    List H_T.HiTy → List LLBCVal → IProp GF
  | [], [] => iprop(emp)
  | a :: xs, v :: vs => iprop(H_T.ownRel γt a v ∗ arrayOwnRelList H_T γt xs vs)
  | _, _ => iprop(⌜False⌝)

/-- Element-wise `shrRel` list predicate for fixed-size arrays. -/
def arrayShrRelList (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp) :
    List H_T.HiTy → List H_T.ShrWit → List LLBCVal → IProp GF
  | [], [], [] => iprop(emp)
  | a :: xs, w :: ws, u :: us => iprop(H_T.shrRel γt q a w u ∗ arrayShrRelList H_T γt q xs ws us)
  | _, _, _ => iprop(⌜False⌝)

/-- Element-wise `hiOwnVal` list predicate for fixed-size arrays. -/
def arrayHiOwnValList (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) :
    List H_T.HiTy → List MrValue → IProp GF
  | [], [] => iprop(emp)
  | a :: xs, mv :: mvs => iprop(H_T.hiOwnVal γt a mv ∗ arrayHiOwnValList H_T γt xs mvs)
  | _, _ => iprop(⌜False⌝)

/-- Element-wise `hiDerefTok` list predicate for fixed-size arrays. -/
def arrayHiDerefTokList (H_T : HiTyRel T GF Eff pc) : List MrValue → IProp GF
  | [] => iprop(emp)
  | mv :: mvs => iprop(H_T.hiDerefTok mv ∗ arrayHiDerefTokList H_T mvs)

/-- Sequential element-wise Layer-1 destructor ITree helper. -/
def arrayDropItreeList (H_T : HiTyRel T GF Eff pc) :
    List H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit
  | [] => pure ()
  | a :: xs => do H_T.dropItree a; arrayDropItreeList H_T xs

/-- Sequential element-wise Layer-1 destructor ITree for `[T; N]`. -/
def arrayDropItree (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (xs : { xs : List H_T.HiTy // xs.length = N }) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) Unit :=
  arrayDropItreeList H_T xs.1

/-- Element-wise unshare mask helper for `[T; N]`. -/
def arrayHiUnshareMaskList (H_T : HiTyRel T GF Eff pc) :
    List H_T.HiTy → List H_T.ShrWit → List LLBCVal → CoPset
  | a :: xs, w :: ws, u :: us =>
    H_T.hiUnshareMask a w u ∪ arrayHiUnshareMaskList H_T xs ws us
  | _, _, _ => ∅

private theorem sa_arr_hiUnshareMaskList_sub (H_T : HiTyRel T GF Eff pc) :
    ∀ (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal),
      arrayHiUnshareMaskList H_T xs ws us ⊆ ↑syncN
  | a :: xs, w :: ws, u :: us =>
    sa_copset_subset_union (H_T.hiUnshareMask_sub a w u) (sa_arr_hiUnshareMaskList_sub H_T xs ws us)
  | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => LawfulSet.empty_subset

private theorem sa_arr_hiDerefTokList_timeless (H_T : HiTyRel T GF Eff pc) :
    ∀ mvs : List MrValue, Timeless (PROP := IProp GF) (arrayHiDerefTokList H_T mvs)
  | [] => by dsimp only [arrayHiDerefTokList]; infer_instance
  | mv :: mvs => by
    haveI := sa_arr_hiDerefTokList_timeless H_T mvs
    dsimp only [arrayHiDerefTokList]; infer_instance

private theorem sa_arr_ownRelList_wf (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (xs : List H_T.HiTy) (vs : List LLBCVal),
      arrayOwnRelList H_T γt xs vs ⊢@{IProp GF}
        ⌜vs.length = xs.length ∧ vs.all LLBCVal.isUnshared = true ∧ vs.all LLBCVal.hasNoLoans = true ∧
          vs.all LLBCVal.hasNoBot = true ∧ (LLBCVal.array vs).hasNoOuterAdt = true⌝
  | [], [] => by iintro _; ipureintro; simp [sa_hasNoOuterAdt_array_nil]
  | [], _ :: _ | _ :: _, [] => by dsimp only [arrayOwnRelList]; exact sa_false_entails
  | a :: xs, v :: vs => by
    dsimp only [arrayOwnRelList]; iintro ⟨Hh, Ht⟩
    icases H_T.ownRel_wf γt a v $$ Hh with %hw1
    icases sa_arr_ownRelList_wf H_T γt xs vs $$ Ht with %hw2
    ipureintro
    simp only [List.length_cons, List.all_cons, Bool.and_eq_true, sa_hasNoOuterAdt_array_cons]
    exact ⟨by omega, ⟨hw1.1, hw2.2.1⟩, ⟨hw1.2.1, hw2.2.2.1⟩, ⟨hw1.2.2.1, hw2.2.2.2.1⟩,
      hw1.2.2.2, hw2.2.2.2.2⟩

private theorem sa_arr_shrRelList_wf (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp) :
    ∀ (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal),
      arrayShrRelList H_T γt q xs ws us ⊢@{IProp GF}
        ⌜us.length = xs.length ∧ ws.length = xs.length ∧
          us.all LLBCVal.hasNoLoans = true ∧ us.all LLBCVal.hasNoBot = true ∧
          (LLBCVal.array us).hasNoOuterAdt = true⌝
  | [], [], [] => by iintro _; ipureintro; simp [sa_hasNoOuterAdt_array_nil]
  | [], _ :: _, _ | [], [], _ :: _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by
    dsimp only [arrayShrRelList]; exact sa_false_entails
  | a :: xs, w :: ws, u :: us => by
    dsimp only [arrayShrRelList]; iintro ⟨Hh, Ht⟩
    icases H_T.shrRel_wf γt q a w u $$ Hh with %hw1
    icases sa_arr_shrRelList_wf H_T γt q xs ws us $$ Ht with %hw2
    ipureintro
    simp only [List.length_cons, List.all_cons, Bool.and_eq_true, sa_hasNoOuterAdt_array_cons]
    exact ⟨by omega, by omega, ⟨hw1.1, hw2.2.2.1⟩, ⟨hw1.2.1, hw2.2.2.2.1⟩,
      hw1.2.2, hw2.2.2.2.2⟩

private theorem sa_arr_shrRelList_fractional (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal),
      Fractional (PROP := IProp GF) (fun q => arrayShrRelList H_T γt q xs ws us)
  | [], [], [] => by
    constructor; intro _ _; dsimp only [arrayShrRelList]; isplit <;> iintro _
    · isplitl [] <;> itrivial
    · itrivial
  | [], _ :: _, _ | [], [], _ :: _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by
    dsimp only [arrayShrRelList]; exact sa_fractional_false
  | a :: xs, w :: ws, u :: us => by
    have hf1 := H_T.shrRel_fractional γt a w u
    have hf2 := sa_arr_shrRelList_fractional H_T γt xs ws us
    constructor; intro q₁ q₂; dsimp only [arrayShrRelList]; isplit
    · iintro ⟨Hh, Ht⟩
      icases (hf1.fractional q₁ q₂).mp $$ Hh with ⟨Hh1, Hh2⟩
      icases (hf2.fractional q₁ q₂).mp $$ Ht with ⟨Ht1, Ht2⟩
      isplitl [Hh1 Ht1]
      · iframe Hh1 Ht1
      · iframe Hh2 Ht2
    · iintro ⟨⟨Hh1, Ht1⟩, ⟨Hh2, Ht2⟩⟩
      isplitl [Hh1 Hh2]
      · iapply (hf1.fractional q₁ q₂).mpr; iframe Hh1 Hh2
      · iapply (hf2.fractional q₁ q₂).mpr; iframe Ht1 Ht2

private theorem sa_arr_hiOwnValList_acc_deref (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (xs : List H_T.HiTy) (mvs : List MrValue),
      arrayHiOwnValList H_T γt xs mvs ⊢@{IProp GF}
        arrayHiDerefTokList H_T mvs ∗ (arrayHiDerefTokList H_T mvs -∗ arrayHiOwnValList H_T γt xs mvs)
  | [], [] => by
    dsimp only [arrayHiOwnValList, arrayHiDerefTokList]; iintro _; isplitr; · itrivial
    · iintro _; itrivial
  | [], _ :: _ | _ :: _, [] => by dsimp only [arrayHiOwnValList]; iintro %hf; cases hf
  | a :: xs, mv :: mvs => by
    dsimp only [arrayHiOwnValList, arrayHiDerefTokList]; iintro ⟨Hh, Ht⟩
    icases H_T.hiOwnVal_acc_deref γt a mv $$ Hh with ⟨Hdh, Hbh⟩
    icases sa_arr_hiOwnValList_acc_deref H_T γt xs mvs $$ Ht with ⟨Hdt, Hbt⟩
    isplitl [Hdh Hdt]; · iframe Hdh Hdt
    · iintro ⟨Hdh', Hdt'⟩; isplitl [Hdh' Hbh]
      · iapply Hbh $$ Hdh'
      · iapply Hbt $$ Hdt'

private theorem sa_arr_checkDerefLang (H_T : HiTyRel T GF Eff pc)
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (Ms : CoPset) (tid : ThreadId) :
    ∀ (mvs : List MrValue),
      arrayHiDerefTokList H_T mvs ⊢@{IProp GF}
        WPi (embedLangStep tid (pc.env.checkArrayValsDerefLang H_T.semInterp.resolvedTy.ty mvs).run) @>
          langH T SpawnOblig NoErrPost; Ms {{ fun () => arrayHiDerefTokList H_T mvs }}
  | [] => by
    dsimp only [arrayHiDerefTokList]
    exact iwp_checkArrayValsDerefLang_nil SpawnOblig NoErrPost tid pc.env _ _
  | mv :: mvs => by
    dsimp only [arrayHiDerefTokList]
    refine iwp_checkArrayValsDerefLang_cons SpawnOblig NoErrPost tid pc.env _ mv mvs
      _ (iprop(H_T.hiDerefTok mv ∗ arrayHiDerefTokList H_T mvs)) _ ?_ ?_
    · iintro ⟨Hd, Hrest⟩
      ihave Hwp := H_T.hi_check_deref SpawnOblig Ms tid mv $$ Hd
      iapply wpi_wand $$ Hwp
      iintro %u Hd'; cases u; iframe Hd' Hrest
    · iintro ⟨Hd, Hrest⟩
      ihave Hwp := sa_arr_checkDerefLang H_T SpawnOblig Ms tid mvs $$ Hrest
      iapply wpi_wand $$ Hwp
      iintro %u Hrest'; cases u; iframe Hd Hrest'

private theorem sa_arr_hi_share_list (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (p : MrPlace) (elemSz : Size) (E : CoPset) (hsub : ↑syncN ⊆ E) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (vs : List LLBCVal) (F : CoPset),
      arrayOwnRelList H_T γt xs vs ∗
        arrayOwnPlaceElems H_T.semInterp p elemSz k γt vs ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ (ws : List H_T.ShrWit) (us : List LLBCVal),
          ⌜List.Forall₂ ShareRel vs us⌝ ∗
          arrayShrRelList H_T γt 1 xs ws us ∗
          arrayShrPlaceElems H_T.semInterp 1 p elemSz k γt us ∗ NaPool γt F
  | _, [], [], F => by
    dsimp only [arrayOwnPlaceElems]; iintro ⟨_, _, Hpool⟩; imodintro; iexists [], []
    isplitr; · ipureintro; exact .nil
    isplitr; · { unfold arrayShrRelList; itrivial }
    isplitr; · { unfold arrayShrPlaceElems; itrivial }
    · iexact Hpool
  | _, [], _ :: _, _ | _, _ :: _, [], _ => by
    dsimp only [arrayOwnRelList]; iintro ⟨%hf, _⟩; cases hf
  | k, a :: xs, v :: vs, F => by
    dsimp only [arrayOwnRelList, arrayOwnPlaceElems]
    iintro ⟨⟨Hoh, Hot⟩, ⟨Hph, Hpt⟩, Hpool⟩
    imod (H_T.hi_share γt (placeOffset p ⟨k * elemSz.raw⟩) a v E F hsub) $$
      [Hoh Hph Hpool] with ⟨%w0, %u0, %hr0, Hsh0, Hsph0, Hpool1⟩
    · iframe Hoh Hph Hpool
    imod (sa_arr_hi_share_list H_T γt p elemSz E hsub (k + 1) xs vs F) $$
      [Hot Hpt Hpool1] with ⟨%ws, %us, %hr_rest, Hshr_rest, Hspl_rest, Hpool2⟩
    · iframe Hot Hpt Hpool1
    imodintro; iexists (w0 :: ws), (u0 :: us)
    isplitr; · ipureintro; exact .cons hr0 hr_rest
    dsimp only [arrayShrRelList, arrayShrPlaceElems]
    isplitl [Hsh0 Hshr_rest]; · iframe Hsh0 Hshr_rest
    isplitl [Hsph0 Hspl_rest]; · iframe Hsph0 Hspl_rest
    · iexact Hpool2

private theorem sa_arr_hi_unshare_list (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (p : MrPlace) (elemSz : Size) (E : CoPset) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal) (F : CoPset),
      arrayHiUnshareMaskList H_T xs ws us ⊆ E →
      arrayShrRelList H_T γt 1 xs ws us ∗
        arrayShrPlaceElems H_T.semInterp 1 p elemSz k γt us ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ (vs' : List LLBCVal),
          ⌜List.Forall₂ ShareRel vs' us⌝ ∗
          arrayOwnRelList H_T γt xs vs' ∗
          arrayOwnPlaceElems H_T.semInterp p elemSz k γt vs' ∗ NaPool γt F
  | _, [], [], [], F, _ => by
    dsimp only [arrayShrPlaceElems]; iintro ⟨_, _, Hpool⟩; imodintro; iexists []
    isplitr; · ipureintro; exact .nil
    isplitr; · { unfold arrayOwnRelList; itrivial }
    isplitr; · { unfold arrayOwnPlaceElems; itrivial }
    · iexact Hpool
  | _, [], _ :: _, _, _, _ | _, [], [], _ :: _, _, _ | _, _ :: _, [], _, _, _ | _, _ :: _, _ :: _, [], _, _ => by
    dsimp only [arrayShrRelList]; iintro ⟨%hf, _⟩; cases hf
  | k, a :: xs, w :: ws, u :: us, F, hsub => by
    dsimp only [arrayHiUnshareMaskList] at hsub
    obtain ⟨hm1, hm2⟩ := sa_copset_union_subset hsub
    dsimp only [arrayShrRelList, arrayShrPlaceElems]
    iintro ⟨⟨Hsh, Hst⟩, ⟨Hph, Hpt⟩, Hpool⟩
    imod (H_T.hi_unshare γt (placeOffset p ⟨k * elemSz.raw⟩) a w u E F hm1) $$
      [Hsh Hph Hpool] with ⟨%v0, %hr0, Hoh0, Hph0, Hpool1⟩
    · iframe Hsh Hph Hpool
    imod (sa_arr_hi_unshare_list H_T γt p elemSz E (k + 1) xs ws us F hm2) $$
      [Hst Hpt Hpool1] with ⟨%vs', %hr_rest, Hot', Hpt', Hpool2⟩
    · iframe Hst Hpt Hpool1
    imodintro; iexists (v0 :: vs')
    isplitr; · ipureintro; exact .cons hr0 hr_rest
    dsimp only [arrayOwnRelList, arrayOwnPlaceElems]
    isplitl [Hoh0 Hot']; · iframe Hoh0 Hot'
    isplitl [Hph0 Hpt']; · iframe Hph0 Hpt'
    · iexact Hpool2

private theorem sa_arr_hi_load_val_list (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (p : MrPlace) (elemSz : Size) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (vs : List LLBCVal),
      arrayOwnRelList H_T γt xs vs ∗
        arrayOwnPlaceElems H_T.semInterp p elemSz k γt vs ⊢@{IProp GF}
        ∃ mvs : List MrValue, ⌜mvs.length = xs.length⌝ ∗
          arrayPtsElems pc H_T.semInterp.resolvedTy.ty p elemSz k mvs ∗
          array_elems_valid T pc.env H_T.semInterp.resolvedTy.ty mvs ∗
          arrayHiOwnValList H_T γt xs mvs
  | _, [], [] => by
    iintro _; iexists []; isplitr; · ipureintro; rfl
    isplitr; · { unfold arrayPtsElems; itrivial }
    isplitr; · { unfold array_elems_valid; itrivial }
    · unfold arrayHiOwnValList; itrivial
  | _, [], _ :: _ | _, _ :: _, [] => by
    dsimp only [arrayOwnRelList]; iintro ⟨%hf, _⟩; cases hf
  | k, a :: xs, v :: vs => by
    dsimp only [arrayOwnRelList, arrayOwnPlaceElems]
    iintro ⟨⟨Hoh, Hot⟩, ⟨Hph, Hpt⟩⟩
    icases H_T.hi_load_val γt (placeOffset p ⟨k * elemSz.raw⟩) a v hsized $$ [Hoh Hph] with
      ⟨%mv0, Hpts0, Hval0, Hmv0⟩
    · iframe Hoh Hph
    icases sa_arr_hi_load_val_list H_T γt p elemSz hsized (k + 1) xs vs $$ [Hot Hpt] with
      ⟨%mvs, %hlen, Hpts_rest, Hval_rest, Hmv_rest⟩
    · iframe Hot Hpt
    iexists (mv0 :: mvs); isplitr; · ipureintro; simp [hlen]
    isplitl [Hpts0 Hpts_rest]; · { dsimp only [arrayPtsElems]; iframe Hpts0 Hpts_rest }
    isplitl [Hval0 Hval_rest]
    · conv => rhs; unfold array_elems_valid
      iframe Hval0 Hval_rest
    · dsimp only [arrayHiOwnValList]; iframe Hmv0 Hmv_rest

private theorem sa_arr_hi_store_val_list (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (p' : MrPlace) (elemSz : Size) (E : CoPset) (hsub : ↑syncN ⊆ E)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (mvs : List MrValue),
      arrayPtsElems pc H_T.semInterp.resolvedTy.ty p' elemSz k mvs ∗
        arrayHiOwnValList H_T γt xs mvs ⊢@{IProp GF}
        |={E}=> ∃ vs' : List LLBCVal, ⌜vs'.length = xs.length⌝ ∗
          arrayOwnRelList H_T γt xs vs' ∗
          arrayOwnPlaceElems H_T.semInterp p' elemSz k γt vs'
  | _, [], [] => by
    iintro _; imodintro; iexists []
    isplitr; · ipureintro; rfl
    isplitr; · { unfold arrayOwnRelList; itrivial }
    · unfold arrayOwnPlaceElems; itrivial
  | _, [], _ :: _ | _, _ :: _, [] => by
    dsimp only [arrayHiOwnValList]; iintro ⟨_, %hf⟩; cases hf
  | k, a :: xs, mv :: mvs => by
    dsimp only [arrayPtsElems, arrayHiOwnValList]
    iintro ⟨⟨Hpts0, Hpts_rest⟩, ⟨Hmv0, Hmv_rest⟩⟩
    imod (H_T.hi_store_val γt (placeOffset p' ⟨k * elemSz.raw⟩) a mv E hsized hsub) $$
      [Hpts0 Hmv0] with ⟨%v0', Ho0, Hp0⟩
    · iframe Hpts0 Hmv0
    imod (sa_arr_hi_store_val_list H_T γt p' elemSz E hsub hsized (k + 1) xs mvs) $$
      [Hpts_rest Hmv_rest] with ⟨%vs', %hlen, Hot', Hpt'⟩
    · iframe Hpts_rest Hmv_rest
    imodintro; iexists (v0' :: vs'); isplitr; · ipureintro; simp [hlen]
    dsimp only [arrayOwnRelList, arrayOwnPlaceElems]
    isplitl [Ho0 Hot']; · iframe Ho0 Hot'
    · iframe Hp0 Hpt'

/-- Generic Layer-2 fixed-size array `[T; N]` `HiTyRel` combinator over any `ArraySemBridge`. -/
def arrayHiTyRelWithSem (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (arrSem : SemTyInterp T GF pc) (br : ArraySemBridge pc H_T.semInterp arrSem N) :
    HiTyRel T GF Eff pc where
  HiTy := { xs : List H_T.HiTy // xs.length = N }
  ShrWit := List H_T.ShrWit
  inh := ⟨⟨List.replicate N H_T.inh.default, List.length_replicate⟩⟩
  semInterp := arrSem
  zeroShareSteps := br.zeroShareSteps
  ownRel γt xs v := match v with | .array vs => arrayOwnRelList H_T γt xs.1 vs | _ => iprop(⌜False⌝)
  hiOwnVal γt xs mv := match mv with | .Tuple mvs => arrayHiOwnValList H_T γt xs.1 mvs | _ => iprop(⌜False⌝)
  shrRel γt q xs ws u := match u with | .array us => arrayShrRelList H_T γt q xs.1 ws us | _ => iprop(⌜False⌝)
  ownRel_wf γt xs v := by
    cases v with
    | array vs =>
      dsimp only; iintro Hown
      icases sa_arr_ownRelList_wf H_T γt xs.1 vs $$ Hown with %hwf; ipureintro
      simp only [LLBCVal.isUnshared_array, LLBCVal.hasNoLoans_array, LLBCVal.hasNoBot_array]
      exact ⟨hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2⟩
    | _ => dsimp only; exact sa_false_entails
  shrRel_wf γt q xs ws u := by
    cases u with
    | array us =>
      dsimp only; iintro Hshr
      icases sa_arr_shrRelList_wf H_T γt q xs.1 ws us $$ Hshr with %hwf; ipureintro
      simp only [LLBCVal.hasNoLoans_array, LLBCVal.hasNoBot_array]
      exact ⟨hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2⟩
    | _ => dsimp only; exact sa_false_entails
  shrRel_fractional γt xs ws u := by
    cases u with
    | array us => exact sa_arr_shrRelList_fractional H_T γt xs.1 ws us
    | _ => dsimp only; exact sa_fractional_false
  hiUnshareMask xs ws u := match u with | .array us => arrayHiUnshareMaskList H_T xs.1 ws us | _ => ∅
  hiUnshareMask_sub xs ws u := by
    cases u with
    | array us => exact sa_arr_hiUnshareMaskList_sub H_T xs.1 ws us
    | _ => exact LawfulSet.empty_subset
  hi_share γt p xs v E F hsub := by
    cases v with
    | array vs =>
      dsimp only; iintro ⟨Hown, Hpl, Hpool⟩
      icases sa_arr_ownRelList_wf H_T γt xs.1 vs $$ Hown with %hwf
      have hlen : vs.length = N := hwf.1.trans xs.2
      icases (br.ownPlace_iff γt p (.array vs)).mp $$ Hpl with Hpl'
      ihave Hpl'' := (show arrayOwnPlace pc H_T.semInterp N br.elem_sz γt p (.array vs) ⊢@{IProp GF}
        iprop(∃ id off, place_meta T p (.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)) id off ∗
          arrayOwnPlaceElems H_T.semInterp p br.elem_sz 0 γt vs) from by
        dsimp only [arrayOwnPlace]; simp only [hlen, ↓reduceIte]; exact .rfl) $$ Hpl'
      icases Hpl'' with ⟨%id, %off, #Hm, Helems⟩
      imod (sa_arr_hi_share_list H_T γt p br.elem_sz E hsub 0 xs.1 vs F) $$
        [Hown Helems Hpool] with ⟨%ws, %us, %hfa, Hshr, Hspl, Hpool'⟩
      · iframe Hown Helems Hpool
      imodintro; iexists ws, (.array us)
      isplitr; · ipureintro; exact .array hfa
      isplitl [Hshr]; · iexact Hshr
      isplitr [Hpool']
      · iapply (br.shrPlace_iff γt 1 p (.array us)).mpr
        dsimp only [arrayShrPlace]; simp only [hfa.length_eq.symm.trans hlen, ↓reduceIte]
        iexists id, off; iframe Hm Hspl
      · iexact Hpool'
    | _ => dsimp only; iintro ⟨%hf, _⟩; cases hf
  hi_unshare γt p xs ws u E F hsub := by
    cases u with
    | array us =>
      dsimp only at hsub ⊢; iintro ⟨Hshr, Hspl, Hpool⟩
      icases sa_arr_shrRelList_wf H_T γt 1 xs.1 ws us $$ Hshr with %hwf
      have hlen : us.length = N := hwf.1.trans xs.2
      icases (br.shrPlace_iff γt 1 p (.array us)).mp $$ Hspl with Hspl'
      ihave Hspl'' := (show arrayShrPlace pc H_T.semInterp N br.elem_sz γt 1 p (.array us) ⊢@{IProp GF}
        iprop(∃ id off, place_meta T p (.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)) id off ∗
          arrayShrPlaceElems H_T.semInterp 1 p br.elem_sz 0 γt us) from by
        dsimp only [arrayShrPlace]; simp only [hlen, ↓reduceIte]; exact .rfl) $$ Hspl'
      icases Hspl'' with ⟨%id, %off, #Hm, Helems⟩
      imod (sa_arr_hi_unshare_list H_T γt p br.elem_sz E 0 xs.1 ws us F hsub) $$
        [Hshr Helems Hpool] with ⟨%vs', %hfa, Hown', Hpl', Hpool'⟩
      · iframe Hshr Helems Hpool
      imodintro; iexists (.array vs')
      isplitr; · ipureintro; exact .array hfa
      isplitl [Hown']; · iexact Hown'
      isplitr [Hpool']
      · iapply (br.ownPlace_iff γt p (.array vs')).mpr
        dsimp only [arrayOwnPlace]; simp only [hfa.length_eq.trans hlen, ↓reduceIte]
        iexists id, off; iframe Hm Hpl'
      · iexact Hpool'
    | _ => dsimp only; iintro ⟨%hf, _⟩; cases hf
  hi_load_val γt p xs v _ := by
    cases v with
    | array vs =>
      dsimp only; iintro ⟨Hown, Hpl⟩
      icases sa_arr_ownRelList_wf H_T γt xs.1 vs $$ Hown with %hwf
      have hlen : vs.length = N := hwf.1.trans xs.2
      icases (br.ownPlace_iff γt p (.array vs)).mp $$ Hpl with Hpl'
      ihave Hpl'' := (show arrayOwnPlace pc H_T.semInterp N br.elem_sz γt p (.array vs) ⊢@{IProp GF}
        iprop(∃ id off, place_meta T p (.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)) id off ∗
          arrayOwnPlaceElems H_T.semInterp p br.elem_sz 0 γt vs) from by
        dsimp only [arrayOwnPlace]; simp only [hlen, ↓reduceIte]; exact .rfl) $$ Hpl'
      icases Hpl'' with ⟨%id, %off, #Hm, Helems⟩
      have hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true := by
        have hle := H_T.semInterp.tyWf.layout_eq
        have hpl : H_T.semInterp.resolvedTy.pointee.layout = .Sized br.elem_sz br.elem_al :=
          Option.some.inj (hle.symm.trans br.elem_layout)
        rw [hpl]; rfl
      have hwf_arr : (Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog := by
        have := arrSem.tyWf.ty_wf; rw [br.ty_eq] at this; exact this
      icases sa_arr_hi_load_val_list H_T γt p br.elem_sz hsized 0 xs.1 vs $$ [Hown Helems] with
        ⟨%mvs, %hmvs, Hpts_e, Hval_e, Hmv_e⟩
      · iframe Hown Helems
      iexists (.Tuple mvs)
      isplitl [Hpts_e]
      · rw [br.ty_eq]
        iapply (live_place_pts_array_split pc.env p (.own 1) mvs H_T.semInterp.resolvedTy.ty
          (Int.ofNat N) br.elem_sz br.elem_al hwf_arr br.elem_layout).mpr
        iexists id, off; isplitr; · iexact Hm
        isplitr; · { ipureintro; simpa using hmvs.trans xs.2 }
        iapply (sa_arr_ptsElems_zero_iff (GF := GF) pc H_T.semInterp.resolvedTy.ty p br.elem_sz mvs).mp
        iexact Hpts_e
      isplitr [Hmv_e]
      · rw [br.ty_eq]; simp only [val_valid]
        isplitr; · { ipureintro; simp [SpecList.len, hmvs, xs.2] }
        · iexact Hval_e
      · iexact Hmv_e
    | _ => dsimp only; iintro ⟨%hf, _⟩; cases hf
  hiDerefTok mv := match mv with | .Tuple mvs => arrayHiDerefTokList H_T mvs | _ => iprop(⌜False⌝)
  hiDerefTok_timeless mv := by
    cases mv with
    | Tuple mvs => exact sa_arr_hiDerefTokList_timeless H_T mvs
    | _ => dsimp only; infer_instance
  hiOwnVal_acc_deref γt xs mv := by
    cases mv with
    | Tuple mvs => exact sa_arr_hiOwnValList_acc_deref H_T γt xs.1 mvs
    | _ => dsimp only; exact sa_false_entails
  hi_check_deref SpawnOblig Ms tid mv := by
    rw [br.ty_eq]
    cases mv with
    | Tuple mvs =>
      exact iwp_checkValueDerefLang_array SpawnOblig NoErrPost tid pc.env mvs
        H_T.semInterp.resolvedTy.ty (Int.ofNat N) _ _ (sa_arr_checkDerefLang H_T SpawnOblig Ms tid mvs)
    | _ => dsimp only; exact sa_false_entails
  hi_store_val γt p' xs mv E _ hsub := by
    cases mv with
    | Tuple mvs =>
      dsimp only; rw [br.ty_eq]; iintro ⟨Hpts, Hmv⟩
      have hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true := by
        have hle := H_T.semInterp.tyWf.layout_eq
        have hpl : H_T.semInterp.resolvedTy.pointee.layout = .Sized br.elem_sz br.elem_al :=
          Option.some.inj (hle.symm.trans br.elem_layout)
        rw [hpl]; rfl
      have hwf_arr : (Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog := by
        have := arrSem.tyWf.ty_wf; rw [br.ty_eq] at this; exact this
      icases (live_place_pts_array_split pc.env p' (.own 1) mvs H_T.semInterp.resolvedTy.ty
          (Int.ofNat N) br.elem_sz br.elem_al hwf_arr br.elem_layout).mp $$ Hpts with
        ⟨%id, %off, #Hm, _, Hpts_e⟩
      ihave Hpts_e' := (sa_arr_ptsElems_zero_iff (GF := GF) pc H_T.semInterp.resolvedTy.ty p' br.elem_sz mvs).mpr $$ Hpts_e
      imod (sa_arr_hi_store_val_list H_T γt p' br.elem_sz E hsub hsized 0 xs.1 mvs) $$
        [Hpts_e' Hmv] with ⟨%vs', %hlen, Hown', Hpl'⟩
      · iframe Hpts_e' Hmv
      imodintro; iexists (.array vs')
      isplitl [Hown']; · iexact Hown'
      iapply (br.ownPlace_iff γt p' (.array vs')).mpr
      dsimp only [arrayOwnPlace]; simp only [hlen.trans xs.2, ↓reduceIte]
      iexists id, off; iframe Hm Hpl'
    | _ => dsimp only; iintro ⟨_, %hf⟩; cases hf
  dropItree := arrayDropItree H_T N

/-- Direct Layer-2 fixed-size array `[T; N]` `HiTyRel` combinator. -/
def arrayHiTyRel (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf : (Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog) :
    HiTyRel T GF Eff pc :=
  arrayHiTyRelWithSem H_T N (arraySemTyInterp pc H_T N elemSz elemAl helay hwf)
    (arraySemBridge_direct pc H_T N elemSz elemAl helay hwf)

/-- Layer-2 fixed-size array `[T; N]` `HiTyRel` combinator over `PolyTyDef.Array` (`evalPolyTySem`). -/
noncomputable def arrayHiTyRel_of_polyArray
    (hFuel : BundleFuelStable T pc.bundle) (κ : InstCtx T GF pc SemCtx.empty)
    (hz : κ.ShareStepsZero)
    {arrPty : PolyTyId} {rty : ResolvedTy} {elem : PolyTyId} {cN : PolyConst}
    (hres : κ.resolvePoly? arrPty false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem cN))
    (hShareable : ShareablePoly κ arrPty)
    (H_T : HiTyRel T GF Eff pc) {N : Nat} {elemSz : Size} {elemAl : Align}
    (harr : rty.ty = .Array H_T.semInterp.resolvedTy.ty (Int.ofNat N))
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hElemEquiv : SemTyPredsEquiv H_T.semInterp.preds (evalTyAppPreds κ (TyApp.ofPoly κ elem)))
    (hElemMask : ∀ iu, unshareMaskPoly κ SemCtxShareWf.empty elem iu ⊆ H_T.semInterp.unshareMask iu) :
    HiTyRel T GF Eff pc :=
  arrayHiTyRelWithSem H_T N
    (evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty κ hres hShareable)
    (arraySemBridge_of_polyArray hFuel κ hz hres hgp hShareable H_T.semInterp harr helay hElemEquiv hElemMask)

/-! ### Marker Preservation & Element Accessors for Fixed-Size Arrays -/

section ArrayMarkersAndAccessors

private theorem sa_arr_ownRelList_persistent (H_T : HiTyRel T GF Eff pc) [hc : HiCopy H_T]
    (γt : LLBCThreadId) : ∀ xs vs, Persistent (PROP := IProp GF) (arrayOwnRelList H_T γt xs vs)
  | [], [] | [], _ :: _ | _ :: _, [] => by dsimp only [arrayOwnRelList]; infer_instance
  | a :: xs, v :: vs => by
    haveI := sa_arr_ownRelList_persistent H_T γt xs vs; dsimp only [arrayOwnRelList]; infer_instance

private theorem sa_arr_ownRelList_timeless (H_T : HiTyRel T GF Eff pc) [hc : HiCopy H_T]
    (γt : LLBCThreadId) : ∀ xs vs, Timeless (PROP := IProp GF) (arrayOwnRelList H_T γt xs vs)
  | [], [] | [], _ :: _ | _ :: _, [] => by dsimp only [arrayOwnRelList]; infer_instance
  | a :: xs, v :: vs => by
    haveI := sa_arr_ownRelList_timeless H_T γt xs vs; dsimp only [arrayOwnRelList]; infer_instance

private theorem sa_arr_hiOwnValList_persistent (H_T : HiTyRel T GF Eff pc) [hc : HiCopy H_T]
    (γt : LLBCThreadId) : ∀ xs mvs, Persistent (PROP := IProp GF) (arrayHiOwnValList H_T γt xs mvs)
  | [], [] | [], _ :: _ | _ :: _, [] => by dsimp only [arrayHiOwnValList]; infer_instance
  | a :: xs, mv :: mvs => by
    haveI := sa_arr_hiOwnValList_persistent H_T γt xs mvs; dsimp only [arrayHiOwnValList]; infer_instance

private theorem sa_arr_hiOwnValList_timeless (H_T : HiTyRel T GF Eff pc) [hc : HiCopy H_T]
    (γt : LLBCThreadId) : ∀ xs mvs, Timeless (PROP := IProp GF) (arrayHiOwnValList H_T γt xs mvs)
  | [], [] | [], _ :: _ | _ :: _, [] => by dsimp only [arrayHiOwnValList]; infer_instance
  | a :: xs, mv :: mvs => by
    haveI := sa_arr_hiOwnValList_timeless H_T γt xs mvs; dsimp only [arrayHiOwnValList]; infer_instance

private theorem sa_arr_ownRelList_deepFreeze (H_T : HiTyRel T GF Eff pc) [hc : HiCopy H_T]
    (γt : LLBCThreadId) :
    ∀ xs vs, arrayOwnRelList H_T γt xs vs ⊢@{IProp GF} ⌜vs.all LLBCVal.isDeepFreezeVal = true⌝
  | [], [] => by iintro _; ipureintro; rfl
  | [], _ :: _ | _ :: _, [] => by dsimp only [arrayOwnRelList]; exact sa_false_entails
  | a :: xs, v :: vs => by
    dsimp only [arrayOwnRelList]; iintro ⟨Hh, Ht⟩
    icases hc.ownRel_deepFreeze γt a v $$ Hh with %hd1
    icases sa_arr_ownRelList_deepFreeze H_T γt xs vs $$ Ht with %hd2
    ipureintro; simp [hd1, hd2]

theorem arrayHiTyRelWithSem_hiCopy (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (arrSem : SemTyInterp T GF pc) (br : ArraySemBridge pc H_T.semInterp arrSem N)
    [hc : HiCopy H_T] :
    HiCopy (arrayHiTyRelWithSem H_T N arrSem br) where
  ownRel_persistent γt xs v := by
    cases v with | array vs => exact sa_arr_ownRelList_persistent H_T γt xs.1 vs | _ => dsimp only [arrayHiTyRelWithSem]; infer_instance
  ownRel_timeless γt xs v := by
    cases v with | array vs => exact sa_arr_ownRelList_timeless H_T γt xs.1 vs | _ => dsimp only [arrayHiTyRelWithSem]; infer_instance
  ownRel_deepFreeze γt xs v := by
    cases v with
    | array vs =>
      dsimp only [arrayHiTyRelWithSem]; iintro Hown
      icases sa_arr_ownRelList_deepFreeze H_T γt xs.1 vs $$ Hown with %hdf; ipureintro
      simp [LLBCVal.isDeepFreezeVal_array, hdf]
    | _ => dsimp only [arrayHiTyRelWithSem]; exact sa_false_entails
  hiOwnVal_persistent γt xs mv := by
    cases mv with | Tuple mvs => exact sa_arr_hiOwnValList_persistent H_T γt xs.1 mvs | _ => dsimp only [arrayHiTyRelWithSem]; infer_instance
  hiOwnVal_timeless γt xs mv := by
    cases mv with | Tuple mvs => exact sa_arr_hiOwnValList_timeless H_T γt xs.1 mvs | _ => dsimp only [arrayHiTyRelWithSem]; infer_instance

instance instHiCopyArrayHiTyRel (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf : (Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    [HiCopy H_T] :
    HiCopy (arrayHiTyRel H_T N elemSz elemAl helay hwf) :=
  arrayHiTyRelWithSem_hiCopy H_T N _ _

private theorem sa_arr_dropItreeList_pure (H_T : HiTyRel T GF Eff pc) [hd : HiPureDrop H_T] :
    ∀ xs : List H_T.HiTy, arrayDropItreeList H_T xs = pure ()
  | [] => rfl
  | a :: xs => by
    dsimp only [arrayDropItreeList]
    rw [hd.dropItree_eq a, sa_arr_dropItreeList_pure H_T xs, pure_bind]

theorem arrayHiTyRelWithSem_hiPureDrop (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (arrSem : SemTyInterp T GF pc) (br : ArraySemBridge pc H_T.semInterp arrSem N)
    [HiPureDrop H_T] :
    HiPureDrop (arrayHiTyRelWithSem H_T N arrSem br) :=
  ⟨fun xs => sa_arr_dropItreeList_pure H_T xs.1⟩

instance instHiPureDropArrayHiTyRel (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf : (Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    [HiPureDrop H_T] :
    HiPureDrop (arrayHiTyRel H_T N elemSz elemAl helay hwf) :=
  arrayHiTyRelWithSem_hiPureDrop H_T N _ _

private theorem sa_arr_ownRelList_send (H_T : HiTyRel T GF Eff pc) [hs : HiSend H_T]
    (γt₁ γt₂ : LLBCThreadId) : ∀ xs vs, arrayOwnRelList H_T γt₁ xs vs ⊢@{IProp GF} arrayOwnRelList H_T γt₂ xs vs
  | [], [] | [], _ :: _ | _ :: _, [] => .rfl
  | a :: xs, v :: vs => by
    dsimp only [arrayOwnRelList]; iintro ⟨Hh, Ht⟩; isplitl [Hh]
    · iapply hs.ownRel_send γt₁ γt₂ a v $$ Hh
    · iapply sa_arr_ownRelList_send H_T γt₁ γt₂ xs vs $$ Ht

private theorem sa_arr_hiOwnValList_send (H_T : HiTyRel T GF Eff pc) [hs : HiSend H_T]
    (γt₁ γt₂ : LLBCThreadId) : ∀ xs mvs, arrayHiOwnValList H_T γt₁ xs mvs ⊢@{IProp GF} arrayHiOwnValList H_T γt₂ xs mvs
  | [], [] | [], _ :: _ | _ :: _, [] => .rfl
  | a :: xs, mv :: mvs => by
    dsimp only [arrayHiOwnValList]; iintro ⟨Hh, Ht⟩; isplitl [Hh]
    · iapply hs.hiOwnVal_send γt₁ γt₂ a mv $$ Hh
    · iapply sa_arr_hiOwnValList_send H_T γt₁ γt₂ xs mvs $$ Ht

theorem arrayHiTyRelWithSem_hiSend (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (arrSem : SemTyInterp T GF pc) (br : ArraySemBridge pc H_T.semInterp arrSem N)
    [hs : HiSend H_T] :
    HiSend (arrayHiTyRelWithSem H_T N arrSem br) where
  sem_send := br.send_of_elem hs.sem_send
  ownRel_send γt₁ γt₂ xs v := by
    cases v with | array vs => exact sa_arr_ownRelList_send H_T γt₁ γt₂ xs.1 vs | _ => exact .rfl
  hiOwnVal_send γt₁ γt₂ xs mv := by
    cases mv with | Tuple mvs => exact sa_arr_hiOwnValList_send H_T γt₁ γt₂ xs.1 mvs | _ => exact .rfl

instance instHiSendArrayHiTyRel (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf : (Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    [HiSend H_T] :
    HiSend (arrayHiTyRel H_T N elemSz elemAl helay hwf) :=
  arrayHiTyRelWithSem_hiSend H_T N _ _

private theorem sa_arr_shrRelList_sync (H_T : HiTyRel T GF Eff pc) [hs : HiSync H_T]
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) :
    ∀ xs ws us, arrayShrRelList H_T γt₁ q xs ws us ⊢@{IProp GF} arrayShrRelList H_T γt₂ q xs ws us
  | [], [], [] | [], _ :: _, _ | [], [], _ :: _ | _ :: _, [], _ | _ :: _, _ :: _, [] => .rfl
  | a :: xs, w :: ws, u :: us => by
    dsimp only [arrayShrRelList]; iintro ⟨Hh, Ht⟩; isplitl [Hh]
    · iapply hs.shrRel_sync γt₁ γt₂ q a w u $$ Hh
    · iapply sa_arr_shrRelList_sync H_T γt₁ γt₂ q xs ws us $$ Ht

private theorem sa_arr_shrRelList_split_timeless (H_T : HiTyRel T GF Eff pc) [hs : HiSync H_T] :
    ∀ (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal),
      ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
        Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
        (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
        (∀ γt q, arrayShrRelList H_T γt q xs ws us ⊣⊢@{IProp GF} Spine ∗ Core q)
  | [], [], [] =>
    ⟨iprop(emp), fun _ => iprop(emp), inferInstance, inferInstance, fun _ => inferInstance,
      fun _ _ => BI.emp_sep.symm⟩
  | [], _ :: _, _ | [], [], _ :: _ | _ :: _, [], _ | _ :: _, _ :: _, [] =>
    sa_split_timeless_false _ fun _ _ => by dsimp only [arrayShrRelList]; exact .rfl
  | a :: xs, w :: ws, u :: us => by
    obtain ⟨S1, C1, hP1, hF1, hT1, hEq1⟩ := hs.shrRel_split_timeless a w u
    obtain ⟨S2, C2, hP2, hF2, hT2, hEq2⟩ := sa_arr_shrRelList_split_timeless H_T xs ws us
    refine ⟨iprop(S1 ∗ S2), fun q => iprop(C1 q ∗ C2 q), inferInstance, inferInstance,
      fun _ => inferInstance, fun γt q => ?_⟩
    dsimp only [arrayShrRelList]; isplit
    · iintro ⟨H1, H2⟩
      icases (hEq1 γt q).mp $$ H1 with ⟨#HS1, HC1⟩
      icases (hEq2 γt q).mp $$ H2 with ⟨#HS2, HC2⟩
      isplitl []; · iframe HS1 HS2
      · iframe HC1 HC2
    · iintro ⟨⟨HS1, HS2⟩, ⟨HC1, HC2⟩⟩
      isplitl [HS1 HC1]; · { iapply (hEq1 γt q).mpr; iframe HS1 HC1 }
      · iapply (hEq2 γt q).mpr; iframe HS2 HC2

theorem arrayHiTyRelWithSem_hiSync (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (arrSem : SemTyInterp T GF pc) (br : ArraySemBridge pc H_T.semInterp arrSem N)
    [hs : HiSync H_T] :
    HiSync (arrayHiTyRelWithSem H_T N arrSem br) where
  sem_sync := br.sync_of_elem hs.sem_sync
  shrRel_sync γt₁ γt₂ q xs ws u := by
    cases u with | array us => exact sa_arr_shrRelList_sync H_T γt₁ γt₂ q xs.1 ws us | _ => exact .rfl
  shrRel_split_timeless xs ws u := by
    cases u with
    | array us => exact sa_arr_shrRelList_split_timeless H_T xs.1 ws us
    | _ => exact sa_split_timeless_false _ fun _ _ => by dsimp only [arrayHiTyRelWithSem]; exact .rfl
  shrPlace_split_timeless p u := br.shrPlace_split_timeless hs.shrPlace_split_timeless p u

instance instHiSyncArrayHiTyRel (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf : (Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    [HiSync H_T] :
    HiSync (arrayHiTyRel H_T N elemSz elemAl helay hwf) :=
  arrayHiTyRelWithSem_hiSync H_T N _ _

private theorem sa_arr_ownRelList_agree (H_T : HiTyRel T GF Eff pc) [ha : HiAgree H_T]
    (γt : LLBCThreadId) :
    ∀ xs₁ xs₂ vs,
      arrayOwnRelList H_T γt xs₁ vs -∗ arrayOwnRelList H_T γt xs₂ vs -∗ (⌜xs₁ = xs₂⌝ : IProp GF) := by
  intro xs₁ xs₂ vs
  induction vs generalizing xs₁ xs₂ with
  | nil =>
    cases xs₁ <;> cases xs₂ <;> dsimp only [arrayOwnRelList]
    · iintro _ _; ipureintro; rfl
    all_goals first | (iintro %hf _; cases hf) | (iintro _ %hf; cases hf)
  | cons v vs ih =>
    cases xs₁ <;> cases xs₂ <;> dsimp only [arrayOwnRelList]
    case cons.cons a₁ xs₁ a₂ xs₂ =>
      iintro ⟨H1, Ht1⟩ ⟨H2, Ht2⟩
      ihave %heq1 := ha.ownRel_agree γt a₁ a₂ v $$ H1 H2
      ihave %heq2 := ih xs₁ xs₂ $$ Ht1 Ht2
      ipureintro; subst heq1 heq2; rfl
    all_goals first | (iintro %hf _; cases hf) | (iintro _ %hf; cases hf)

private theorem sa_arr_shrRelList_agree (H_T : HiTyRel T GF Eff pc) [ha : HiAgree H_T]
    (γt : LLBCThreadId) (q₁ q₂ : Qp) :
    ∀ xs₁ xs₂ ws₁ ws₂ us,
      arrayShrRelList H_T γt q₁ xs₁ ws₁ us -∗ arrayShrRelList H_T γt q₂ xs₂ ws₂ us -∗
        (⌜xs₁ = xs₂⌝ : IProp GF) := by
  intro xs₁ xs₂ ws₁ ws₂ us
  induction us generalizing xs₁ xs₂ ws₁ ws₂ with
  | nil =>
    cases xs₁ <;> cases ws₁ <;> cases xs₂ <;> cases ws₂ <;> dsimp only [arrayShrRelList]
    · iintro _ _; ipureintro; rfl
    all_goals first | (iintro %hf _; cases hf) | (iintro _ %hf; cases hf)
  | cons u us ih =>
    cases xs₁ <;> cases ws₁ <;> cases xs₂ <;> cases ws₂ <;> dsimp only [arrayShrRelList]
    case cons.cons.cons.cons a₁ xs₁ w₁ ws₁ a₂ xs₂ w₂ ws₂ =>
      iintro ⟨H1, Ht1⟩ ⟨H2, Ht2⟩
      ihave %heq1 := ha.shrRel_agree γt q₁ q₂ a₁ a₂ w₁ w₂ u $$ H1 H2
      ihave %heq2 := ih xs₁ xs₂ ws₁ ws₂ $$ Ht1 Ht2
      ipureintro; subst heq1 heq2; rfl
    all_goals first | (iintro %hf _; cases hf) | (iintro _ %hf; cases hf)

theorem arrayHiTyRelWithSem_hiAgree (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (arrSem : SemTyInterp T GF pc) (br : ArraySemBridge pc H_T.semInterp arrSem N)
    [ha : HiAgree H_T] :
    HiAgree (arrayHiTyRelWithSem H_T N arrSem br) where
  ownRel_agree γt xs₁ xs₂ v := by
    cases v with
    | array vs =>
      dsimp only [arrayHiTyRelWithSem]; iintro H1 H2
      ihave %heq := sa_arr_ownRelList_agree H_T γt xs₁.1 xs₂.1 vs $$ H1 H2
      ipureintro; exact Subtype.ext heq
    | _ => dsimp only [arrayHiTyRelWithSem]; iintro %hf _; cases hf
  shrRel_agree γt q₁ q₂ xs₁ xs₂ ws₁ ws₂ u := by
    cases u with
    | array us =>
      dsimp only [arrayHiTyRelWithSem]; iintro H1 H2
      ihave %heq := sa_arr_shrRelList_agree H_T γt q₁ q₂ xs₁.1 xs₂.1 ws₁ ws₂ us $$ H1 H2
      ipureintro; exact Subtype.ext heq
    | _ => dsimp only [arrayHiTyRelWithSem]; iintro %hf _; cases hf

instance instHiAgreeArrayHiTyRel (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf : (Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    [HiAgree H_T] :
    HiAgree (arrayHiTyRel H_T N elemSz elemAl helay hwf) :=
  arrayHiTyRelWithSem_hiAgree H_T N _ _

private theorem sa_arr_ownRelList_focus (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (xs : List H_T.HiTy) (vs : List LLBCVal) {i : Nat} (hix : i < xs.length) (hiv : i < vs.length),
      arrayOwnRelList H_T γt xs vs ⊢@{IProp GF}
        H_T.ownRel γt (xs[i]'hix) (vs[i]'hiv) ∗
        (∀ (a' : H_T.HiTy) (v' : LLBCVal),
          H_T.ownRel γt a' v' -∗
          arrayOwnRelList H_T γt (xs.set i a') (vs.set i v'))
  | [], _, _, hix, _ => by simp at hix
  | _ :: _, [], _, _, hiv => by simp at hiv
  | a :: xs, v :: vs, 0, _, _ => by
    dsimp only [arrayOwnRelList]; simp only [List.getElem_cons_zero, List.set_cons_zero]
    iintro ⟨Hh, Ht⟩; isplitl [Hh]; · iexact Hh
    · iintro %a' %v' Hh'; dsimp only [arrayOwnRelList]; iframe Hh' Ht
  | a :: xs, v :: vs, i + 1, hix, hiv => by
    dsimp only [arrayOwnRelList]; simp only [List.getElem_cons_succ, List.set_cons_succ]
    iintro ⟨Hh, Ht⟩
    icases sa_arr_ownRelList_focus H_T γt xs vs (Nat.lt_of_succ_lt_succ hix)
        (Nat.lt_of_succ_lt_succ hiv) $$ Ht with ⟨Hi, Hwand⟩
    isplitl [Hi]; · iexact Hi
    · iintro %a' %v' Hi'; dsimp only [arrayOwnRelList]
      isplitl [Hh]; · iexact Hh
      · iapply Hwand $$ %a' %v' Hi'

private theorem sa_arr_shrRelList_focus (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (q : Qp) :
    ∀ (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
      {i : Nat} (hix : i < xs.length) (hiw : i < ws.length) (hiu : i < us.length),
      arrayShrRelList H_T γt q xs ws us ⊢@{IProp GF}
        H_T.shrRel γt q (xs[i]'hix) (ws[i]'hiw) (us[i]'hiu) ∗
        (H_T.shrRel γt q (xs[i]'hix) (ws[i]'hiw) (us[i]'hiu) -∗
          arrayShrRelList H_T γt q xs ws us)
  | [], _, _, _, hix, _, _ => by simp at hix
  | _ :: _, [], _, _, _, hiw, _ => by simp at hiw
  | _ :: _, _ :: _, [], _, _, _, hiu => by simp at hiu
  | a :: xs, w :: ws, u :: us, 0, _, _, _ => by
    dsimp only [arrayShrRelList]; simp only [List.getElem_cons_zero]
    iintro ⟨Hh, Ht⟩; isplitl [Hh]; · iexact Hh
    · iintro Hh'; iframe Hh' Ht
  | a :: xs, w :: ws, u :: us, i + 1, hix, hiw, hiu => by
    dsimp only [arrayShrRelList]; simp only [List.getElem_cons_succ]
    iintro ⟨Hh, Ht⟩
    icases sa_arr_shrRelList_focus H_T γt q xs ws us (Nat.lt_of_succ_lt_succ hix)
        (Nat.lt_of_succ_lt_succ hiw) (Nat.lt_of_succ_lt_succ hiu) $$ Ht with ⟨Hi, Hwand⟩
    isplitl [Hi]; · iexact Hi
    · iintro Hi'
      isplitl [Hh]; · iexact Hh
      · iapply Hwand $$ Hi'

private theorem sa_arr_ownPlaceElems_focus (I_T : SemTyInterp T GF pc)
    (p : MrPlace) (elemSz : Size) (γt : LLBCThreadId) :
    ∀ (k : Nat) (vs : List LLBCVal) {i : Nat} (hiv : i < vs.length),
      arrayOwnPlaceElems I_T p elemSz k γt vs ⊢@{IProp GF}
        I_T.ownPlace γt (placeOffset p ⟨(k + i) * elemSz.raw⟩) (vs[i]'hiv) ∗
        (∀ v' : LLBCVal,
          I_T.ownPlace γt (placeOffset p ⟨(k + i) * elemSz.raw⟩) v' -∗
          arrayOwnPlaceElems I_T p elemSz k γt (vs.set i v'))
  | _, [], _, hiv => by simp at hiv
  | k, v :: vs, 0, _ => by
    dsimp only [arrayOwnPlaceElems]; simp only [List.getElem_cons_zero, List.set_cons_zero, Nat.add_zero]
    iintro ⟨Hh, Ht⟩; isplitl [Hh]; · iexact Hh
    · iintro %v' Hh'; dsimp only [arrayOwnPlaceElems]; iframe Hh' Ht
  | k, v :: vs, i + 1, hiv => by
    dsimp only [arrayOwnPlaceElems]; simp only [List.getElem_cons_succ, List.set_cons_succ]
    iintro ⟨Hh, Ht⟩
    icases sa_arr_ownPlaceElems_focus I_T p elemSz γt (k + 1) vs (Nat.lt_of_succ_lt_succ hiv) $$ Ht with ⟨Hi, Hwand⟩
    have hidx : k + 1 + i = k + (i + 1) := by omega
    rw [hidx]
    isplitl [Hi]; · iexact Hi
    · iintro %v' Hi'; dsimp only [arrayOwnPlaceElems]
      isplitl [Hh]; · iexact Hh
      · iapply Hwand $$ %v' Hi'

private theorem sa_arr_shrPlaceElems_focus (I_T : SemTyInterp T GF pc)
    (q : Qp) (p : MrPlace) (elemSz : Size) (γt : LLBCThreadId) :
    ∀ (k : Nat) (us : List LLBCVal) {i : Nat} (hiu : i < us.length),
      arrayShrPlaceElems I_T q p elemSz k γt us ⊢@{IProp GF}
        I_T.shrPlace γt q (placeOffset p ⟨(k + i) * elemSz.raw⟩) (us[i]'hiu) ∗
        (I_T.shrPlace γt q (placeOffset p ⟨(k + i) * elemSz.raw⟩) (us[i]'hiu) -∗
          arrayShrPlaceElems I_T q p elemSz k γt us)
  | _, [], _, hiu => by simp at hiu
  | k, u :: us, 0, _ => by
    dsimp only [arrayShrPlaceElems]; simp only [List.getElem_cons_zero, Nat.add_zero]
    iintro ⟨Hh, Ht⟩; isplitl [Hh]; · iexact Hh
    · iintro Hh'; iframe Hh' Ht
  | k, u :: us, i + 1, hiu => by
    dsimp only [arrayShrPlaceElems]; simp only [List.getElem_cons_succ]
    iintro ⟨Hh, Ht⟩
    icases sa_arr_shrPlaceElems_focus I_T q p elemSz γt (k + 1) us (Nat.lt_of_succ_lt_succ hiu) $$ Ht with ⟨Hi, Hwand⟩
    have hidx : k + 1 + i = k + (i + 1) := by omega
    rw [hidx]
    isplitl [Hi]; · iexact Hi
    · iintro Hi'
      isplitl [Hh]; · iexact Hh
      · iapply Hwand $$ Hi'

/-- Single-element write/update accessor for `(arrayHiTyRelWithSem ...).ownHiPlace` at index `i < N`. -/
theorem array_ownHiPlace_index_acc_withSem (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (arrSem : SemTyInterp T GF pc) (br : ArraySemBridge pc H_T.semInterp arrSem N)
    (γt : LLBCThreadId) (p : MrPlace) (xs : { xs : List H_T.HiTy // xs.length = N })
    (vs : List LLBCVal) {i : Nat} (hi : i < N) :
    (arrayHiTyRelWithSem H_T N arrSem br).ownHiPlace γt p xs (.array vs) ⊢@{IProp GF}
      ∃ (hiv : i < vs.length),
        H_T.ownHiPlace γt (placeOffset p ⟨i * br.elem_sz.raw⟩) (xs.1[i]'(xs.2.symm ▸ hi)) (vs[i]'hiv) ∗
        (∀ (a' : H_T.HiTy) (v' : LLBCVal),
          H_T.ownHiPlace γt (placeOffset p ⟨i * br.elem_sz.raw⟩) a' v' -∗
          (arrayHiTyRelWithSem H_T N arrSem br).ownHiPlace γt p
            ⟨xs.1.set i a', by simp [xs.2]⟩ (.array (vs.set i v'))) := by
  unfold HiTyRel.ownHiPlace; dsimp only [arrayHiTyRelWithSem]
  iintro ⟨Hown, Hpl⟩
  icases sa_arr_ownRelList_wf H_T γt xs.1 vs $$ Hown with %hwf
  have hlen : vs.length = N := hwf.1.trans xs.2
  have hix : i < xs.1.length := xs.2.symm ▸ hi
  have hiv : i < vs.length := hlen.symm ▸ hi
  icases sa_arr_ownRelList_focus H_T γt xs.1 vs hix hiv $$ Hown with ⟨Hoi, Hwo⟩
  icases (br.ownPlace_iff γt p (.array vs)).mp $$ Hpl with Hpl'
  ihave Hpl'' := (show arrayOwnPlace pc H_T.semInterp N br.elem_sz γt p (.array vs) ⊢@{IProp GF}
    iprop(∃ id off, place_meta T p (.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)) id off ∗
      arrayOwnPlaceElems H_T.semInterp p br.elem_sz 0 γt vs) from by
    dsimp only [arrayOwnPlace]; simp only [hlen, ↓reduceIte]; exact .rfl) $$ Hpl'
  icases Hpl'' with ⟨%id, %off, #Hm, Helems⟩
  have hfoc := sa_arr_ownPlaceElems_focus H_T.semInterp p br.elem_sz γt 0 vs hiv
  rw [Nat.zero_add] at hfoc
  icases hfoc $$ Helems with ⟨Hpi, Hwp⟩
  iexists hiv; isplitl [Hoi Hpi]; · iframe Hoi Hpi
  iintro %a' %v' ⟨Hoi', Hpi'⟩
  isplitl [Hoi' Hwo]; · iapply Hwo $$ %a' %v' Hoi'
  iapply (br.ownPlace_iff γt p (.array (vs.set i v'))).mpr
  dsimp only [arrayOwnPlace]; simp only [List.length_set, hlen, ↓reduceIte]
  iexists id, off; isplitr; · iexact Hm
  iapply Hwp $$ %v' Hpi'

/-- Specialization of `array_ownHiPlace_index_acc_withSem` to `arrayHiTyRel`. -/
theorem array_ownHiPlace_index_acc (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf : (Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (γt : LLBCThreadId) (p : MrPlace) (xs : { xs : List H_T.HiTy // xs.length = N })
    (vs : List LLBCVal) {i : Nat} (hi : i < N) :
    (arrayHiTyRel H_T N elemSz elemAl helay hwf).ownHiPlace γt p xs (.array vs) ⊢@{IProp GF}
      ∃ (hiv : i < vs.length),
        H_T.ownHiPlace γt (placeOffset p ⟨i * elemSz.raw⟩) (xs.1[i]'(xs.2.symm ▸ hi)) (vs[i]'hiv) ∗
        (∀ (a' : H_T.HiTy) (v' : LLBCVal),
          H_T.ownHiPlace γt (placeOffset p ⟨i * elemSz.raw⟩) a' v' -∗
          (arrayHiTyRel H_T N elemSz elemAl helay hwf).ownHiPlace γt p
            ⟨xs.1.set i a', by simp [xs.2]⟩ (.array (vs.set i v'))) :=
  array_ownHiPlace_index_acc_withSem H_T N _ (arraySemBridge_direct pc H_T N elemSz elemAl helay hwf)
    γt p xs vs hi

/-- Single-element read accessor for `(arrayHiTyRelWithSem ...).shrHiPlace` at index `i < N`. -/
theorem array_shrHiPlace_index_withSem (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (arrSem : SemTyInterp T GF pc) (br : ArraySemBridge pc H_T.semInterp arrSem N)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (xs : { xs : List H_T.HiTy // xs.length = N }) (ws : List H_T.ShrWit)
    (us : List LLBCVal) {i : Nat} (hi : i < N) :
    (arrayHiTyRelWithSem H_T N arrSem br).shrHiPlace γt q p xs ws (.array us) ⊢@{IProp GF}
      ∃ (hiw : i < ws.length) (hiu : i < us.length),
        H_T.shrHiPlace γt q (placeOffset p ⟨i * br.elem_sz.raw⟩)
          (xs.1[i]'(xs.2.symm ▸ hi)) (ws[i]'hiw) (us[i]'hiu) ∗
        (H_T.shrHiPlace γt q (placeOffset p ⟨i * br.elem_sz.raw⟩)
          (xs.1[i]'(xs.2.symm ▸ hi)) (ws[i]'hiw) (us[i]'hiu) -∗
          (arrayHiTyRelWithSem H_T N arrSem br).shrHiPlace γt q p xs ws (.array us)) := by
  unfold HiTyRel.shrHiPlace; dsimp only [arrayHiTyRelWithSem]
  iintro ⟨Hshr, Hspl⟩
  icases sa_arr_shrRelList_wf H_T γt q xs.1 ws us $$ Hshr with %hwf
  have hlen_u : us.length = N := hwf.1.trans xs.2
  have hlen_w : ws.length = N := hwf.2.1.trans xs.2
  have hix : i < xs.1.length := xs.2.symm ▸ hi
  have hiw : i < ws.length := hlen_w.symm ▸ hi
  have hiu : i < us.length := hlen_u.symm ▸ hi
  icases sa_arr_shrRelList_focus H_T γt q xs.1 ws us hix hiw hiu $$ Hshr with ⟨Hsi, Hws⟩
  icases (br.shrPlace_iff γt q p (.array us)).mp $$ Hspl with Hspl'
  ihave Hspl'' := (show arrayShrPlace pc H_T.semInterp N br.elem_sz γt q p (.array us) ⊢@{IProp GF}
    iprop(∃ id off, place_meta T p (.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)) id off ∗
      arrayShrPlaceElems H_T.semInterp q p br.elem_sz 0 γt us) from by
    dsimp only [arrayShrPlace]; simp only [hlen_u, ↓reduceIte]; exact .rfl) $$ Hspl'
  icases Hspl'' with ⟨%id, %off, #Hm, Helems⟩
  have hfoc := sa_arr_shrPlaceElems_focus H_T.semInterp q p br.elem_sz γt 0 us hiu
  rw [Nat.zero_add] at hfoc
  icases hfoc $$ Helems with ⟨Hpi, Hwp⟩
  iexists hiw, hiu; isplitl [Hsi Hpi]; · iframe Hsi Hpi
  iintro ⟨Hsi', Hpi'⟩
  isplitl [Hsi' Hws]; · iapply Hws $$ Hsi'
  iapply (br.shrPlace_iff γt q p (.array us)).mpr
  dsimp only [arrayShrPlace]; simp only [hlen_u, ↓reduceIte]
  iexists id, off; isplitr; · iexact Hm
  iapply Hwp $$ Hpi'

/-- Specialization of `array_shrHiPlace_index_withSem` to `arrayHiTyRel`. -/
theorem array_shrHiPlace_index (H_T : HiTyRel T GF Eff pc) (N : Nat)
    (elemSz : Size) (elemAl : Align)
    (helay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf : (Ty.Array H_T.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (xs : { xs : List H_T.HiTy // xs.length = N }) (ws : List H_T.ShrWit)
    (us : List LLBCVal) {i : Nat} (hi : i < N) :
    (arrayHiTyRel H_T N elemSz elemAl helay hwf).shrHiPlace γt q p xs ws (.array us) ⊢@{IProp GF}
      ∃ (hiw : i < ws.length) (hiu : i < us.length),
        H_T.shrHiPlace γt q (placeOffset p ⟨i * elemSz.raw⟩)
          (xs.1[i]'(xs.2.symm ▸ hi)) (ws[i]'hiw) (us[i]'hiu) ∗
        (H_T.shrHiPlace γt q (placeOffset p ⟨i * elemSz.raw⟩)
          (xs.1[i]'(xs.2.symm ▸ hi)) (ws[i]'hiw) (us[i]'hiu) -∗
          (arrayHiTyRel H_T N elemSz elemAl helay hwf).shrHiPlace γt q p xs ws (.array us)) :=
  array_shrHiPlace_index_withSem H_T N _ (arraySemBridge_direct pc H_T N elemSz elemAl helay hwf)
    γt q p xs ws us hi

end ArrayMarkersAndAccessors

end ArrayHiTyRelSection

end Aeneas.HiRel
