/-
  Generalized N-ary Hole Focusing over Value Ownership (`LLBC/ValOwnHoles.lean`).

  Connects `LLBC.Holes` (`ValStep`, `ValHole`, `getHole`, `setHole`) to the Banach
  fixpoint ownership predicates in `LLBC.ValOwnFix` (`evalTyAppPreds`, `ownValPlace`,
  `shrValPlace`), supporting structs, enums (`downcast` + `field`), fixed-size arrays,
  `&mut` borrows, transparent `TypeVar` / `Alias` unfoldings, and arbitrary chained paths.

  Implements:
  - Section 1: List Focusing Helpers (`evalOwnPlaceFieldList_focus`,
      `evalShrPlaceFieldList_focus`, `evalOwnPlaceArrayElems_focus`,
      `evalShrPlaceArrayElems_focus`)
  - Section 2: Single-Step & Variant-Field Focusing (`HasStepTrace`, `HasStepPlace`,
      `ownValPlace_field_focus`, `shrValPlace_field_focus`,
      `ownValPlace_enumField_focus`, `shrValPlace_enumField_focus`,
      `ownValPlace_index_focus`, `shrValPlace_index_focus`,
      `ownValPlace_borrowMut_focus`, `shrValPlace_borrowMut_focus`,
      `ownValPlace_box_focus`, `shrValPlace_box_focus`,
      `ownValPlace_adtBox_focus`, `shrValPlace_adtBox_focus`,
      `ownValPlace_step_acc`, `shrValPlace_step_acc`)
  - Section 3: Multi-Step Path Focusing (`HasHoleTrace`, `HasPureHolePlace`,
      `HasHolePlace`, `HasHolePlace_getHole`, `HasHolePlace_append`,
      `ownValPlace_hole_acc`, `shrValPlace_hole_acc`, `ownPolyPlace_hole_acc`,
      `shrPolyPlace_hole_acc`, `ownValPlace_pure_hole_acc`, `shrValPlace_pure_hole_acc`,
      `HasStepTrace_noCycleStubs`, `HasHoleTrace_noCycleStubs`, `HasHolePlace_noCycleStubs`)
-/
import Proofs.LLBC.ValOwnFix
import Proofs.LLBC.Holes

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly

/-! ## Section 1: List Focusing Helpers -/

section ListFocusing

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

private theorem evalOwnPlaceFieldList_cons (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (t : TyApp) (ts : List TyApp) (p : MrPlace) (f : Offset × Ty) (fs : List (Offset × Ty))
    (γt : LLBCThreadId) (v : LLBCVal) (vs : List LLBCVal) (af : Nat) :
    evalOwnPlaceFieldList κ Φ (t :: ts) p (f :: fs) γt (v :: vs) af =
      iprop(evalOwnPlace κ Φ t γt (placeOffset p f.1) v af ∗
        evalOwnPlaceFieldList κ Φ ts p fs γt vs af) := by
  rw [evalOwnPlaceFieldList.eq_2]

private theorem evalShrPlaceFieldList_cons (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (t : TyApp) (ts : List TyApp) (q : Qp) (p : MrPlace) (f : Offset × Ty)
    (fs : List (Offset × Ty)) (γt : LLBCThreadId) (v : LLBCVal) (vs : List LLBCVal) (af : Nat) :
    evalShrPlaceFieldList κ Φ (t :: ts) q p (f :: fs) γt (v :: vs) af =
      iprop(evalShrPlace κ Φ t γt q (placeOffset p f.1) v af ∗
        evalShrPlaceFieldList κ Φ ts q p fs γt vs af) := by
  rw [evalShrPlaceFieldList.eq_2]

private theorem evalOwnPlaceArrayElems_cons (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (elemApp : TyApp) (p : MrPlace) (elemSz : Size) (idx : Nat) (γt : LLBCThreadId)
    (v : LLBCVal) (vs : List LLBCVal) (af : Nat) :
    evalOwnPlaceArrayElems κ Φ elemApp p elemSz idx γt (v :: vs) af =
      iprop(evalOwnPlace κ Φ elemApp γt (placeOffset p ⟨idx * elemSz.raw⟩) v af ∗
        evalOwnPlaceArrayElems κ Φ elemApp p elemSz (idx + 1) γt vs af) := by
  rw [evalOwnPlaceArrayElems.eq_2]

private theorem evalShrPlaceArrayElems_cons (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (elemApp : TyApp) (q : Qp) (p : MrPlace) (elemSz : Size) (idx : Nat) (γt : LLBCThreadId)
    (v : LLBCVal) (vs : List LLBCVal) (af : Nat) :
    evalShrPlaceArrayElems κ Φ elemApp q p elemSz idx γt (v :: vs) af =
      iprop(evalShrPlace κ Φ elemApp γt q (placeOffset p ⟨idx * elemSz.raw⟩) v af ∗
        evalShrPlaceArrayElems κ Φ elemApp q p elemSz (idx + 1) γt vs af) := by
  rw [evalShrPlaceArrayElems.eq_2]

theorem evalOwnPlaceFieldList_focus (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (p : MrPlace) (γt : LLBCThreadId) (af : Nat) :
    ∀ {i : Nat} {ts : List TyApp} {fs : List (Offset × Ty)} {vs : List LLBCVal}
      {ti : TyApp} {off : Offset} {fty : Ty} {vi : LLBCVal},
      i < vs.length →
      ts.length = vs.length →
      fs.length = vs.length →
      ts[i]? = some ti →
      fs[i]? = some (off, fty) →
      vs[i]? = some vi →
      evalOwnPlaceFieldList κ Φ ts p fs γt vs af ⊢@{IProp GF}
        evalOwnPlace κ Φ ti γt (placeOffset p off) vi af ∗
        (∀ u, evalOwnPlace κ Φ ti γt (placeOffset p off) u af -∗
          evalOwnPlaceFieldList κ Φ ts p fs γt (vs.set i u) af)
  | 0, [], _, _, _, _, _, _, _, _, _, hti, _, _ => by cases hti
  | 0, _ :: _, [], _ :: _, _, _, _, _, _, _, _, _, hfi, _ => by cases hfi
  | 0, _ :: _, _ :: _, [], _, _, _, _, hlt, _, _, _, _, _ => by simp at hlt
  | 0, t :: ts, f :: fs, v :: vs, ti, off, fty, vi, _, _, _, hti, hfi, hvi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hti hfi hvi
    subst hti; subst hfi; subst hvi
    rw [evalOwnPlaceFieldList_cons]
    iintro ⟨Hhead, Htail⟩
    isplitl [Hhead]
    · iexact Hhead
    · iintro %u Hu
      simp only [List.set_cons_zero]
      rw [evalOwnPlaceFieldList_cons]
      iframe Hu Htail
  | i + 1, [], _, _, _, _, _, _, _, _, _, hti, _, _ => by cases hti
  | i + 1, _ :: _, [], _ :: _, _, _, _, _, _, _, _, _, hfi, _ => by cases hfi
  | i + 1, _ :: _, _ :: _, [], _, _, _, _, hlt, _, _, _, _, _ => by simp at hlt
  | i + 1, t :: ts, f :: fs, v :: vs, ti, off, fty, vi, hlt, hts, hfs, hti, hfi, hvi => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff] at hlt hts hfs
    simp only [List.getElem?_cons_succ] at hti hfi hvi
    rw [evalOwnPlaceFieldList_cons]
    iintro ⟨Hhead, Htail⟩
    icases evalOwnPlaceFieldList_focus κ Φ p γt af hlt hts hfs hti hfi hvi $$ Htail with ⟨Hi, Hwand⟩
    isplitl [Hi]
    · iexact Hi
    · iintro %u Hu
      simp only [List.set_cons_succ]
      rw [evalOwnPlaceFieldList_cons]
      isplitl [Hhead]
      · iexact Hhead
      · iapply Hwand
        iexact Hu

theorem evalShrPlaceFieldList_focus (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (q : Qp) (p : MrPlace) (γt : LLBCThreadId) (af : Nat) :
    ∀ {i : Nat} {ts : List TyApp} {fs : List (Offset × Ty)} {vs : List LLBCVal}
      {ti : TyApp} {off : Offset} {fty : Ty} {vi : LLBCVal},
      i < vs.length →
      ts.length = vs.length →
      fs.length = vs.length →
      ts[i]? = some ti →
      fs[i]? = some (off, fty) →
      vs[i]? = some vi →
      evalShrPlaceFieldList κ Φ ts q p fs γt vs af ⊢@{IProp GF}
        evalShrPlace κ Φ ti γt q (placeOffset p off) vi af ∗
        (evalShrPlace κ Φ ti γt q (placeOffset p off) vi af -∗
          evalShrPlaceFieldList κ Φ ts q p fs γt vs af)
  | 0, [], _, _, _, _, _, _, _, _, _, hti, _, _ => by cases hti
  | 0, _ :: _, [], _ :: _, _, _, _, _, _, _, _, _, hfi, _ => by cases hfi
  | 0, _ :: _, _ :: _, [], _, _, _, _, hlt, _, _, _, _, _ => by simp at hlt
  | 0, t :: ts, f :: fs, v :: vs, ti, off, fty, vi, _, _, _, hti, hfi, hvi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hti hfi hvi
    subst hti; subst hfi; subst hvi
    rw [evalShrPlaceFieldList_cons]
    iintro ⟨Hhead, Htail⟩
    isplitl [Hhead]
    · iexact Hhead
    · iintro Hu
      iframe Hu Htail
  | i + 1, [], _, _, _, _, _, _, _, _, _, hti, _, _ => by cases hti
  | i + 1, _ :: _, [], _ :: _, _, _, _, _, _, _, _, _, hfi, _ => by cases hfi
  | i + 1, _ :: _, _ :: _, [], _, _, _, _, hlt, _, _, _, _, _ => by simp at hlt
  | i + 1, t :: ts, f :: fs, v :: vs, ti, off, fty, vi, hlt, hts, hfs, hti, hfi, hvi => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff] at hlt hts hfs
    simp only [List.getElem?_cons_succ] at hti hfi hvi
    rw [evalShrPlaceFieldList_cons]
    iintro ⟨Hhead, Htail⟩
    icases evalShrPlaceFieldList_focus κ Φ q p γt af hlt hts hfs hti hfi hvi $$ Htail with ⟨Hi, Hwand⟩
    isplitl [Hi]
    · iexact Hi
    · iintro Hu
      isplitl [Hhead]
      · iexact Hhead
      · iapply Hwand
        iexact Hu

theorem evalOwnPlaceArrayElems_focus (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (elemApp : TyApp) (p : MrPlace) (elemSz : Size) (γt : LLBCThreadId) (af : Nat) :
    ∀ {i idx : Nat} {vs : List LLBCVal} {vi : LLBCVal},
      vs[i]? = some vi →
      evalOwnPlaceArrayElems κ Φ elemApp p elemSz idx γt vs af ⊢@{IProp GF}
        evalOwnPlace κ Φ elemApp γt (placeOffset p ⟨(idx + i) * elemSz.raw⟩) vi af ∗
        (∀ u, evalOwnPlace κ Φ elemApp γt (placeOffset p ⟨(idx + i) * elemSz.raw⟩) u af -∗
          evalOwnPlaceArrayElems κ Φ elemApp p elemSz idx γt (vs.set i u) af)
  | _, _, [], _, hvi => by simp at hvi
  | 0, idx, v :: vs, vi, hvi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hvi
    subst hvi
    rw [evalOwnPlaceArrayElems_cons]
    simp only [Nat.add_zero]
    iintro ⟨Hhead, Htail⟩
    isplitl [Hhead]
    · iexact Hhead
    · iintro %u Hu
      simp only [List.set_cons_zero]
      rw [evalOwnPlaceArrayElems_cons]
      iframe Hu Htail
  | i + 1, idx, v :: vs, vi, hvi => by
    simp only [List.getElem?_cons_succ] at hvi
    rw [evalOwnPlaceArrayElems_cons]
    iintro ⟨Hhead, Htail⟩
    icases evalOwnPlaceArrayElems_focus κ Φ elemApp p elemSz γt af (idx := idx + 1) hvi $$ Htail with
      ⟨Hi, Hwand⟩
    have hidx : idx + 1 + i = idx + (i + 1) := by omega
    rw [hidx]
    isplitl [Hi]
    · iexact Hi
    · iintro %u Hu
      simp only [List.set_cons_succ]
      rw [evalOwnPlaceArrayElems_cons]
      isplitl [Hhead]
      · iexact Hhead
      · iapply Hwand
        iexact Hu

theorem evalShrPlaceArrayElems_focus (κ : InstCtx T GF pc sem) (Φ : TyApp → SemTyPreds GF)
    (elemApp : TyApp) (q : Qp) (p : MrPlace) (elemSz : Size) (γt : LLBCThreadId) (af : Nat) :
    ∀ {i idx : Nat} {vs : List LLBCVal} {vi : LLBCVal},
      vs[i]? = some vi →
      evalShrPlaceArrayElems κ Φ elemApp q p elemSz idx γt vs af ⊢@{IProp GF}
        evalShrPlace κ Φ elemApp γt q (placeOffset p ⟨(idx + i) * elemSz.raw⟩) vi af ∗
        (evalShrPlace κ Φ elemApp γt q (placeOffset p ⟨(idx + i) * elemSz.raw⟩) vi af -∗
          evalShrPlaceArrayElems κ Φ elemApp q p elemSz idx γt vs af)
  | _, _, [], _, hvi => by simp at hvi
  | 0, idx, v :: vs, vi, hvi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hvi
    subst hvi
    rw [evalShrPlaceArrayElems_cons]
    simp only [Nat.add_zero]
    iintro ⟨Hhead, Htail⟩
    isplitl [Hhead]
    · iexact Hhead
    · iintro Hu
      iframe Hu Htail
  | i + 1, idx, v :: vs, vi, hvi => by
    simp only [List.getElem?_cons_succ] at hvi
    rw [evalShrPlaceArrayElems_cons]
    iintro ⟨Hhead, Htail⟩
    icases evalShrPlaceArrayElems_focus κ Φ elemApp q p elemSz γt af (idx := idx + 1) hvi $$ Htail with
      ⟨Hi, Hwand⟩
    have hidx : idx + 1 + i = idx + (i + 1) := by omega
    rw [hidx]
    isplitl [Hi]
    · iexact Hi
    · iintro Hu
      isplitl [Hhead]
      · iexact Hhead
      · iapply Hwand
        iexact Hu

end ListFocusing

/-! ## Unfolding & Fuel-Invariance Helpers -/

section UnfoldingHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

private theorem except_bind_ok_holes {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem resolve?_polyWith_parts (κ : InstCtx T GF pc sem)
    {nst : Bool} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {allowPo : Bool} {rty : ResolvedTy}
    (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) allowPo 64 = .ok rty) :
    ∃ (rTys : List ResolvedTy) (rTrs : List ResolvedTraitRef) (pty : PolyTyDef),
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok pty := by
  rw [TyApp.resolve?_polyWith pc κ nst id tyApps cArgs trArgs allowPo 64] at hres
  obtain ⟨rTys, hrl, hrest⟩ := except_bind_ok_holes hres
  obtain ⟨rTrs, htrs, hpoly⟩ := except_bind_ok_holes hrest
  unfold MiniRust.Poly.resolvePoly? at hpoly
  dsimp only at hpoly
  obtain ⟨pty, hgp, _⟩ := except_bind_ok_holes hpoly
  exact ⟨rTys, rTrs, pty, hrl, htrs, hgp⟩

private theorem resolve?_poly_parts (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {allowPo : Bool} {rty : ResolvedTy}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) allowPo 64 = .ok rty) :
    ∃ (rTys : List ResolvedTy) (rTrs : List ResolvedTraitRef) (pty : PolyTyDef),
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys ∧
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs ∧
      getPolyTy? pc.bundle id = .ok pty :=
  resolve?_polyWith_parts κ (nst := true) hres

theorem evalTyAppPreds_poly_ownPlace_array (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst}
    {mElem : Ty} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (harr : rty.ty = .Array mElem mCount)
    (hlay : mElem.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = mCount.toNat) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.array vs) =
      iprop(∃ id off, place_meta T p rty.ty id off ∗
        evalOwnPlaceArrayElems κ (evalTyAppPreds κ) (.poly elem tyApps cArgs trArgs)
          p elemSz 0 γt vs 64) := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, harr, hlay, hlen, beq_self_eq_true, ↓reduceIte]

theorem evalTyAppPreds_poly_shrPlace_array (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst}
    {mElem : Ty} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (harr : rty.ty = .Array mElem mCount)
    (hlay : mElem.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = mCount.toNat) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.array vs) =
      iprop(∃ id off, place_meta T p rty.ty id off ∗
        evalShrPlaceArrayElems κ (evalTyAppPreds κ) (.poly elem tyApps cArgs trArgs)
          q p elemSz 0 γt vs 64) := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, harr, hlay, hlen, beq_self_eq_true, ↓reduceIte]

theorem evalTyAppPreds_poly_shrPlace_adtAlias (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {inner : PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Alias inner)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hres_mid : TyApp.resolve? T pc κ
      (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
      false 64 = .ok rty)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p v =
      evalShrPlace κ (evalTyAppPreds κ) (.poly inner subApps mConsts' subTrArgs) γt q p v 63 := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]
  let rhs : IProp GF := evalShrPlace κ (evalTyAppPreds κ)
    (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
    γt q p v 63
  change evalShrPlacePoly κ (evalTyAppPreds κ) true id tyApps cArgs trArgs γt q p v 64 = rhs
  unfold evalShrPlacePoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind]
  exact guardAliasResolve_true hres_mid _

private def isOuterOrBot : LLBCVal → Bool
  | .bot | .loanMut _ | .loanShr _ _ => true
  | _ => false

private theorem eq_outer_of_isOuterOrBot {v : LLBCVal} (hv : isOuterOrBot v = true) :
    v = .bot ∨ (∃ ℓ, v = .loanMut ℓ) ∨ (∃ ℓ s, v = .loanShr ℓ s) := by
  cases v <;> simp [isOuterOrBot] at hv
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, _, rfl⟩)

private theorem evalOwnPlace_resolve_bot (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (p : MrPlace) :
    ∀ (a : TyApp) {rty : ResolvedTy},
      TyApp.resolve? T pc κ a false 64 = .ok rty →
      rty.pointee.layout.isSized = true →
      live_place_pts_uninit T pc.env p (.own 1) rty.ty ⊣⊢@{IProp GF}
        (evalTyAppPreds κ a).ownPlace γt p .bot
  | .base i, rty, hres_a, hsized => by
    rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; unfold TyApp.resolve? at hres_a
    cases hi : κ.tyArgs[i]? with
    | none => simp [hi, throw, throwThe, MonadExceptOf.throw] at hres_a
    | some I =>
      simp only [hi] at hres_a ⊢
      split at hres_a
      · simp [throw, throwThe, MonadExceptOf.throw] at hres_a
      · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hres_a
        subst hres_a
        exact (I.ownPlace_bot γt p hsized).symm
  | .assoc c aid, rty, hres_a, hsized => by
    rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; unfold TyApp.resolve? at hres_a
    cases ha : κ.traitArgs[c]?.bind (·.assocSem aid) with
    | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at hres_a
    | some I =>
      simp only [ha] at hres_a ⊢
      split at hres_a
      · simp [throw, throwThe, MonadExceptOf.throw] at hres_a
      · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hres_a
        subst hres_a
        exact (I.ownPlace_bot γt p hsized).symm
  | .poly id' ts' cs' trs', rty, hres_a, _hsized => by
    obtain ⟨rTys', rTrs', pty', hrl', htrs', hgp'⟩ := resolve?_polyWith_parts κ (nst := true) hres_a
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres_a, hrl', htrs', hgp']
    exact BIBase.BiEntails.rfl
  | .polyNoTrees id' ts' cs' trs', rty, hres_a, _hsized => by
    obtain ⟨rTys', rTrs', pty', hrl', htrs', hgp'⟩ := resolve?_polyWith_parts κ (nst := false) hres_a
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_polyNoTrees]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_false, hres_a, hrl', htrs', hgp']
    exact BIBase.BiEntails.rfl

private theorem evalOwnPlace_resolve_loanMut (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) :
    ∀ (a : TyApp) {rty : ResolvedTy},
      TyApp.resolve? T pc κ a false 64 = .ok rty →
      iprop(ℓ ↦addr p) ⊣⊢@{IProp GF}
        (evalTyAppPreds κ a).ownPlace γt p (.loanMut ℓ)
  | .base i, rty, hres_a => by
    rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; unfold TyApp.resolve? at hres_a
    cases hi : κ.tyArgs[i]? with
    | none => simp [hi, throw, throwThe, MonadExceptOf.throw] at hres_a
    | some I => exact I.ownPlace_loanMut γt p ℓ |>.symm
  | .assoc c aid, rty, hres_a => by
    rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; unfold TyApp.resolve? at hres_a
    cases ha : κ.traitArgs[c]?.bind (·.assocSem aid) with
    | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at hres_a
    | some I => exact I.ownPlace_loanMut γt p ℓ |>.symm
  | .poly id' ts' cs' trs', rty, hres_a => by
    obtain ⟨rTys', rTrs', pty', hrl', htrs', hgp'⟩ := resolve?_polyWith_parts κ (nst := true) hres_a
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres_a, hrl', htrs', hgp']
    exact BIBase.BiEntails.rfl
  | .polyNoTrees id' ts' cs' trs', rty, hres_a => by
    obtain ⟨rTys', rTrs', pty', hrl', htrs', hgp'⟩ := resolve?_polyWith_parts κ (nst := false) hres_a
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_polyNoTrees]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_false, hres_a, hrl', htrs', hgp']
    exact BIBase.BiEntails.rfl

private theorem evalOwnPlace_resolve_loanShr (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (snap : LLBCVal) :
    ∀ (a : TyApp) {rty : ResolvedTy},
      TyApp.resolve? T pc κ a false 64 = .ok rty →
      iprop(ℓ ↦addr p) ⊣⊢@{IProp GF}
        (evalTyAppPreds κ a).ownPlace γt p (.loanShr ℓ snap)
  | .base i, rty, hres_a => by
    rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; unfold TyApp.resolve? at hres_a
    cases hi : κ.tyArgs[i]? with
    | none => simp [hi, throw, throwThe, MonadExceptOf.throw] at hres_a
    | some I => exact I.ownPlace_loanShr γt p ℓ snap |>.symm
  | .assoc c aid, rty, hres_a => by
    rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; unfold TyApp.resolve? at hres_a
    cases ha : κ.traitArgs[c]?.bind (·.assocSem aid) with
    | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at hres_a
    | some I => exact I.ownPlace_loanShr γt p ℓ snap |>.symm
  | .poly id' ts' cs' trs', rty, hres_a => by
    obtain ⟨rTys', rTrs', pty', hrl', htrs', hgp'⟩ := resolve?_polyWith_parts κ (nst := true) hres_a
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres_a, hrl', htrs', hgp']
    exact BIBase.BiEntails.rfl
  | .polyNoTrees id' ts' cs' trs', rty, hres_a => by
    obtain ⟨rTys', rTrs', pty', hrl', htrs', hgp'⟩ := resolve?_polyWith_parts κ (nst := false) hres_a
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_polyNoTrees]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_false, hres_a, hrl', htrs', hgp']
    exact BIBase.BiEntails.rfl

theorem evalTyAppPreds_poly_ownPlace_typeVar_all (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {vid : Nat} {a : TyApp}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.TypeVar 0 vid))
    (harg : tyApps[vid]? = some a)
    (hres_a : TyApp.resolve? T pc κ a false 64 = .ok rty)
    (hsized : rty.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v ⊣⊢@{IProp GF}
      (evalTyAppPreds κ a).ownPlace γt p v := by
  cases hv : isOuterOrBot v with
  | false =>
    rw [evalTyAppPreds_ownPlace, evalTyAppPreds_ownPlace, evalOwnPlace_poly]
    let rhs : IProp GF := evalOwnPlace κ (evalTyAppPreds κ) a γt p v 64
    change evalOwnPlacePoly κ (evalTyAppPreds κ) true id tyApps cArgs trArgs γt p v 64 ⊣⊢@{IProp GF} rhs
    unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, beq_self_eq_true, ↓reduceIte]
    cases v <;> simp [isOuterOrBot] at hv <;> dsimp only <;>
      · split
        · rename_i a' ha'; rw [harg] at ha'; cases ha'; exact BIBase.BiEntails.rfl
        · rename_i hn; rw [harg] at hn; cases hn
  | true =>
    rcases eq_outer_of_isOuterOrBot hv with rfl | ⟨ℓ, rfl⟩ | ⟨ℓ, snap, rfl⟩
    · rw [evalTyAppPreds_ownPlace]
      have hlhs : evalOwnPlace κ (evalTyAppPreds κ) (.poly id tyApps cArgs trArgs) γt p .bot 64 =
          live_place_pts_uninit T pc.env p (.own 1) rty.ty := by
        rw [evalOwnPlace_poly]; unfold evalOwnPlacePoly
        simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]
      rw [hlhs]
      exact evalOwnPlace_resolve_bot κ γt p a hres_a hsized
    · rw [evalTyAppPreds_ownPlace]
      have hlhs : evalOwnPlace κ (evalTyAppPreds κ) (.poly id tyApps cArgs trArgs) γt p (.loanMut ℓ) 64 =
          iprop(ℓ ↦addr p) := by
        rw [evalOwnPlace_poly]; unfold evalOwnPlacePoly
        simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]
      rw [hlhs]
      exact evalOwnPlace_resolve_loanMut κ γt p ℓ a hres_a
    · rw [evalTyAppPreds_ownPlace]
      have hlhs : evalOwnPlace κ (evalTyAppPreds κ) (.poly id tyApps cArgs trArgs) γt p (.loanShr ℓ snap) 64 =
          iprop(ℓ ↦addr p) := by
        rw [evalOwnPlace_poly]; unfold evalOwnPlacePoly
        simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]
      rw [hlhs]
      exact evalOwnPlace_resolve_loanShr κ γt p ℓ snap a hres_a

theorem evalTyAppPreds_poly_ownPlace_adtAlias_all (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {inner : PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Alias inner)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hres_mid : TyApp.resolve? T pc κ
      (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
      false 64 = .ok rty)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
    let subTrArgs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v =
      evalOwnPlace κ (evalTyAppPreds κ) (.poly inner subApps mConsts' subTrArgs) γt p v 63 := by
  dsimp only
  cases hv : isOuterOrBot v with
  | false =>
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
    let rhs : IProp GF := evalOwnPlace κ (evalTyAppPreds κ)
      (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
      γt p v 63
    change evalOwnPlacePoly κ (evalTyAppPreds κ) true id tyApps cArgs trArgs γt p v 64 = rhs
    unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind]
    cases v <;> simp [isOuterOrBot] at hv <;> exact guardAliasResolve_true hres_mid _
  | true =>
    rcases eq_outer_of_isOuterOrBot hv with rfl | ⟨ℓ, rfl⟩ | ⟨ℓ, snap, rfl⟩
    · rw [evalTyAppPreds_ownPlace]
      obtain ⟨rSub, rTrs', pty', hrl', htrs', hgp'⟩ := resolve?_poly_parts κ hres_mid
      have hlhs : evalOwnPlace κ (evalTyAppPreds κ) (.poly id tyApps cArgs trArgs) γt p .bot 64 =
          live_place_pts_uninit T pc.env p (.own 1) rty.ty := by
        rw [evalOwnPlace_poly]; unfold evalOwnPlacePoly
        simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]
      have hrhs : evalOwnPlace κ (evalTyAppPreds κ)
          (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
          γt p .bot 63 = live_place_pts_uninit T pc.env p (.own 1) rty.ty := by
        rw [evalOwnPlace_poly (aliasFuel := 63)]; unfold evalOwnPlacePoly
        simp only [TyApp.polyWith_true, hres_mid, hrl', htrs', hgp']
      rw [hlhs, hrhs]
    · rw [evalTyAppPreds_ownPlace]
      obtain ⟨rSub, rTrs', pty', hrl', htrs', hgp'⟩ := resolve?_poly_parts κ hres_mid
      have hlhs : evalOwnPlace κ (evalTyAppPreds κ) (.poly id tyApps cArgs trArgs) γt p (.loanMut ℓ) 64 =
          iprop(ℓ ↦addr p) := by
        rw [evalOwnPlace_poly]; unfold evalOwnPlacePoly
        simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]
      have hrhs : evalOwnPlace κ (evalTyAppPreds κ)
          (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
          γt p (.loanMut ℓ) 63 = iprop(ℓ ↦addr p) := by
        rw [evalOwnPlace_poly (aliasFuel := 63)]; unfold evalOwnPlacePoly
        simp only [TyApp.polyWith_true, hres_mid, hrl', htrs', hgp']
      rw [hlhs, hrhs]
    · rw [evalTyAppPreds_ownPlace]
      obtain ⟨rSub, rTrs', pty', hrl', htrs', hgp'⟩ := resolve?_poly_parts κ hres_mid
      have hlhs : evalOwnPlace κ (evalTyAppPreds κ) (.poly id tyApps cArgs trArgs) γt p (.loanShr ℓ snap) 64 =
          iprop(ℓ ↦addr p) := by
        rw [evalOwnPlace_poly]; unfold evalOwnPlacePoly
        simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]
      have hrhs : evalOwnPlace κ (evalTyAppPreds κ)
          (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
          γt p (.loanShr ℓ snap) 63 = iprop(ℓ ↦addr p) := by
        rw [evalOwnPlace_poly (aliasFuel := 63)]; unfold evalOwnPlacePoly
        simp only [TyApp.polyWith_true, hres_mid, hrl', htrs', hgp']
      rw [hlhs, hrhs]

theorem evalOwnPlace_63_eq_64_base (κ : InstCtx T GF pc sem) (i : Nat)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    evalOwnPlace κ (evalTyAppPreds κ) (.base i) γt p v 63 =
      (evalTyAppPreds κ (.base i)).ownPlace γt p v := by
  rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; rfl

theorem evalShrPlace_63_eq_64_base (κ : InstCtx T GF pc sem) (i : Nat)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    evalShrPlace κ (evalTyAppPreds κ) (.base i) γt q p v 63 =
      (evalTyAppPreds κ (.base i)).shrPlace γt q p v := by
  rw [evalTyAppPreds_shrPlace]; unfold evalShrPlace; rfl

theorem evalOwnPlace_63_eq_64_assoc (κ : InstCtx T GF pc sem) (c a : Nat)
    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    evalOwnPlace κ (evalTyAppPreds κ) (.assoc c a) γt p v 63 =
      (evalTyAppPreds κ (.assoc c a)).ownPlace γt p v := by
  rw [evalTyAppPreds_ownPlace]; unfold evalOwnPlace; rfl

theorem evalShrPlace_63_eq_64_assoc (κ : InstCtx T GF pc sem) (c a : Nat)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    evalShrPlace κ (evalTyAppPreds κ) (.assoc c a) γt q p v 63 =
      (evalTyAppPreds κ (.assoc c a)).shrPlace γt q p v := by
  rw [evalTyAppPreds_shrPlace]; unfold evalShrPlace; rfl

theorem evalShrPlace_63_eq_64_nonAlias (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {pty : PolyTyDef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok pty)
    (hnoPat : ∀ base pat, pty ≠ .Pattern base pat)
    (hnoTV : ∀ d vid, pty ≠ .TypeVar d vid)
    (hnoTT : ∀ trId assocId extraTys extraConsts extraTrs,
      pty ≠ .TraitType trId assocId extraTys extraConsts extraTrs)
    (hnoAlias : ∀ declId tArgs cArgs' trArgs' adt inner,
      pty = .Adt declId tArgs cArgs' trArgs' → findAdt? pc.bundle declId = .ok adt →
      adt.kind ≠ .Alias inner)
    (hnoArr : ∀ elem count, pty ≠ .Array elem count)
    (hnoStruct : ∀ declId tArgs cArgs' trArgs' adt fields,
      pty = .Adt declId tArgs cArgs' trArgs' → findAdt? pc.bundle declId = .ok adt →
      adt.kind ≠ .Struct fields)
    (hnoEnum : ∀ declId tArgs cArgs' trArgs' adt variants,
      pty = .Adt declId tArgs cArgs' trArgs' → findAdt? pc.bundle declId = .ok adt →
      adt.kind ≠ .Enum variants)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    evalShrPlace κ (evalTyAppPreds κ) (.poly id tyApps cArgs trArgs) γt q p v 63 =
      (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p v := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly (aliasFuel := 63), evalShrPlace_poly]
  cases pty with
  | Pattern base pat => exact absurd rfl (hnoPat base pat)
  | TypeVar d vid => exact absurd rfl (hnoTV d vid)
  | TraitType trId assocId extraTys extraConsts extraTrs =>
    exact absurd rfl (hnoTT trId assocId extraTys extraConsts extraTrs)
  | Adt declId tArgs cArgs' trArgs' =>
    cases hadt : findAdt? pc.bundle declId with
    | error _ => unfold evalShrPlacePoly; simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt]
    | ok adt =>
      cases hct : resolveConstsAndTraitsLocal T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
      | error _ => unfold evalShrPlacePoly; simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct]
      | ok pr =>
        rcases pr with ⟨mConsts', rTraits'⟩
        cases hkind : adt.kind with
        | Alias inner => exact absurd hkind (hnoAlias declId tArgs cArgs' trArgs' adt inner rfl hadt)
        | Struct fields => exact absurd hkind (hnoStruct declId tArgs cArgs' trArgs' adt fields rfl hadt)
        | Enum variants => exact absurd hkind (hnoEnum declId tArgs cArgs' trArgs' adt variants rfl hadt)
        | Union _ | Opaque =>
          unfold evalShrPlacePoly
          simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind]
  | Ref mutbl _ =>
    cases mutbl <;> unfold evalShrPlacePoly <;> simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]
  | Array elem count => exact absurd rfl (hnoArr elem count)
  | Int _ _ | Bool | Char | RawByte | Str | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _
  | VTablePtr _ | Never | PtrMetadata _ | Box _ _ | Slice _ | DynTrait _ _ _ _ _ _ _ _
  | Unsupported _ =>
    unfold evalShrPlacePoly; simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]

end UnfoldingHelpers

/-! ## Section 2: Single-Step & Variant-Field Focusing -/

section SingleStepFocusing

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

theorem evalTyAppPreds_field_focus_own (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple sizedFields head none)
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = sizedFields.length ∧ vs.length = fields.length)
    (hal : tupleFieldsAligned T p sizedFields = true)
    {i : Nat} {ti : TyApp} {off : Offset} {fty : Ty} {vi : LLBCVal}
    (hti : (fields.map (fun fid => TyApp.poly fid
      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti)
    (hsfi : sizedFields[i]? = some (off, fty))
    (hvi : vs[i]? = some vi) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.tuple vs) ⊢@{IProp GF}
      (evalTyAppPreds κ ti).ownPlace γt (placeOffset p off) vi ∗
      (∀ u, (evalTyAppPreds κ ti).ownPlace γt (placeOffset p off) u -∗
        (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.tuple (vs.set i u))) := by
  have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
  have hts : (fields.map (fun fid => TyApp.poly fid
      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length =
      vs.length := by
    simp [hlen.2]
  have hfs : sizedFields.length = vs.length := hlen.1.symm
  rw [evalTyAppPreds_poly_ownPlace_struct_aligned κ hres hrl htrs hgp hadt hkind hct hnone
    hnotBox hnotUC htup γt p vs hlen hal]
  iintro ⟨%allocId, %allocOff, Hmeta, Hfields, Hgaps⟩
  icases evalOwnPlaceFieldList_focus κ (evalTyAppPreds κ) p γt 64 hlt hts hfs hti hsfi hvi $$ Hfields with
    ⟨Hi, Hwand⟩
  rw [← evalTyAppPreds_ownPlace]
  isplitl [Hi]
  · iexact Hi
  · iintro %u Hu
    have hlen_set : (vs.set i u).length = sizedFields.length ∧ (vs.set i u).length = fields.length := by
      simpa [List.length_set] using hlen
    rw [evalTyAppPreds_poly_ownPlace_struct_aligned κ hres hrl htrs hgp hadt hkind hct hnone
      hnotBox hnotUC htup γt p (vs.set i u) hlen_set hal]
    iexists allocId, allocOff
    isplitl [Hmeta]
    · iexact Hmeta
    · isplitr [Hgaps]
      · iapply Hwand
        rw [evalTyAppPreds_ownPlace]
        iexact Hu
      · iexact Hgaps

theorem evalTyAppPreds_field_focus_shr (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple sizedFields head none)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = sizedFields.length ∧ vs.length = fields.length)
    (hal : tupleFieldsAligned T p sizedFields = true)
    {i : Nat} {ti : TyApp} {off : Offset} {fty : Ty} {vi : LLBCVal}
    (hti : (fields.map (fun fid => TyApp.poly fid
      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti)
    (hsfi : sizedFields[i]? = some (off, fty))
    (hvi : vs[i]? = some vi) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.tuple vs) ⊢@{IProp GF}
      (evalTyAppPreds κ ti).shrPlace γt q (placeOffset p off) vi ∗
      ((evalTyAppPreds κ ti).shrPlace γt q (placeOffset p off) vi -∗
        (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.tuple vs)) := by
  have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
  have hts : (fields.map (fun fid => TyApp.poly fid
      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length =
      vs.length := by
    simp [hlen.2]
  have hfs : sizedFields.length = vs.length := hlen.1.symm
  rw [evalTyAppPreds_poly_shrPlace_struct_aligned κ hres hrl htrs hgp hadt hkind hct hnone
    hnotBox hnotUC htup γt q p vs hlen hal]
  iintro ⟨%allocId, %allocOff, Hmeta, Hfields, Hgaps⟩
  icases evalShrPlaceFieldList_focus κ (evalTyAppPreds κ) q p γt 64 hlt hts hfs hti hsfi hvi $$ Hfields with
    ⟨Hi, Hwand⟩
  rw [← evalTyAppPreds_shrPlace]
  isplitl [Hi]
  · iexact Hi
  · iintro Hu
    iexists allocId, allocOff
    isplitl [Hmeta]
    · iexact Hmeta
    · isplitr [Hgaps]
      · iapply Hwand
        rw [evalTyAppPreds_shrPlace]
        iexact Hu
      · iexact Hgaps

theorem ownValPlace_field_focus (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple sizedFields head none)
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = sizedFields.length ∧ vs.length = fields.length)
    (hal : tupleFieldsAligned T p sizedFields = true)
    {i : Nat} {ti : TyApp} {off : Offset} {fty : Ty} {vi : LLBCVal}
    (hti : (fields.map (fun fid => TyApp.poly fid
      (mkAdtSubApps pc.bundle adt tArgs ((List.range κ.tyArgs.length).map .base)
        κ.constArgs ((List.range κ.traitArgs.length).map .clause)) mConsts'
      (buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map .base)
        κ.constArgs ((List.range κ.traitArgs.length).map .clause) trArgs' rTraits')))[i]? = some ti)
    (hsfi : sizedFields[i]? = some (off, fty))
    (hvi : vs[i]? = some vi) :
    ownValPlace κ γt p id (.tuple vs) ⊢@{IProp GF}
      (evalTyAppPreds κ ti).ownPlace γt (placeOffset p off) vi ∗
      (∀ u, (evalTyAppPreds κ ti).ownPlace γt (placeOffset p off) u -∗
        ownValPlace κ γt p id (.tuple (vs.set i u))) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_field_focus_own κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp hadt hkind hct hnone
    hnotBox hnotUC htup γt p vs hlen hal hti hsfi hvi

theorem shrValPlace_field_focus (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple sizedFields head none)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = sizedFields.length ∧ vs.length = fields.length)
    (hal : tupleFieldsAligned T p sizedFields = true)
    {i : Nat} {ti : TyApp} {off : Offset} {fty : Ty} {vi : LLBCVal}
    (hti : (fields.map (fun fid => TyApp.poly fid
      (mkAdtSubApps pc.bundle adt tArgs ((List.range κ.tyArgs.length).map .base)
        κ.constArgs ((List.range κ.traitArgs.length).map .clause)) mConsts'
      (buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map .base)
        κ.constArgs ((List.range κ.traitArgs.length).map .clause) trArgs' rTraits')))[i]? = some ti)
    (hsfi : sizedFields[i]? = some (off, fty))
    (hvi : vs[i]? = some vi) :
    shrValPlace κ γt q p id (.tuple vs) ⊢@{IProp GF}
      (evalTyAppPreds κ ti).shrPlace γt q (placeOffset p off) vi ∗
      ((evalTyAppPreds κ ti).shrPlace γt q (placeOffset p off) vi -∗
        shrValPlace κ γt q p id (.tuple vs)) := by
  unfold shrValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_field_focus_shr κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp hadt hkind hct hnone
    hnotBox hnotUC htup γt q p vs hlen hal hti hsfi hvi

theorem evalTyAppPreds_enumField_focus_own (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
    {size : Size} {align : Align}
    {d : Int} {vName : String} {vFields : List PolyTyId} {var : Variant}
    {vSized : List (Offset × Ty)} {vHead : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Enum variants)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (henum : rty.ty = .Enum vmap dt disc size align)
    (hvf : variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields))
    (hvm : vmap.get d = some var)
    (hvty : var.ty = Ty.Tuple vSized vHead none)
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = vSized.length ∧ vs.length = vFields.length)
    (hdisj : intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true)
    (hal : tupleFieldsAligned T p vSized = true)
    {i : Nat} {ti : TyApp} {off : Offset} {fty : Ty} {vi : LLBCVal}
    (hti : (vFields.map (fun fid => TyApp.poly fid
      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti)
    (hsfi : vSized[i]? = some (off, fty))
    (hvi : vs[i]? = some vi) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.variant d vs) ⊢@{IProp GF}
      (evalTyAppPreds κ ti).ownPlace γt (placeOffset p off) vi ∗
      (∀ u, (evalTyAppPreds κ ti).ownPlace γt (placeOffset p off) u -∗
        (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.variant d (vs.set i u))) := by
  have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
  have hts : (vFields.map (fun fid => TyApp.poly fid
      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length =
      vs.length := by
    simp [hlen.2]
  have hfs : vSized.length = vs.length := hlen.1.symm
  rw [evalTyAppPreds_poly_ownPlace_enum_aligned κ hres hrl htrs hgp hadt hkind hct hnone
    hnotBox hnotUC henum hvf hvm hvty γt p vs hlen hdisj hal]
  iintro ⟨%allocId, %allocOff, Hmeta, Hfields, Htags, Hgaps⟩
  icases evalOwnPlaceFieldList_focus κ (evalTyAppPreds κ) p γt 64 hlt hts hfs hti hsfi hvi $$ Hfields with
    ⟨Hi, Hwand⟩
  rw [← evalTyAppPreds_ownPlace]
  isplitl [Hi]
  · iexact Hi
  · iintro %u Hu
    have hlen_set : (vs.set i u).length = vSized.length ∧ (vs.set i u).length = vFields.length := by
      simpa [List.length_set] using hlen
    rw [evalTyAppPreds_poly_ownPlace_enum_aligned κ hres hrl htrs hgp hadt hkind hct hnone
      hnotBox hnotUC henum hvf hvm hvty γt p (vs.set i u) hlen_set hdisj hal]
    iexists allocId, allocOff
    isplitl [Hmeta]
    · iexact Hmeta
    · isplitl [Hwand Hu]
      · iapply Hwand
        rw [evalTyAppPreds_ownPlace]
        iexact Hu
      · isplitl [Htags]
        · iexact Htags
        · iexact Hgaps

theorem evalTyAppPreds_enumField_focus_shr (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
    {size : Size} {align : Align}
    {d : Int} {vName : String} {vFields : List PolyTyId} {var : Variant}
    {vSized : List (Offset × Ty)} {vHead : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Enum variants)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (henum : rty.ty = .Enum vmap dt disc size align)
    (hvf : variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields))
    (hvm : vmap.get d = some var)
    (hvty : var.ty = Ty.Tuple vSized vHead none)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = vSized.length ∧ vs.length = vFields.length)
    (hdisj : intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true)
    (hal : tupleFieldsAligned T p vSized = true)
    {i : Nat} {ti : TyApp} {off : Offset} {fty : Ty} {vi : LLBCVal}
    (hti : (vFields.map (fun fid => TyApp.poly fid
      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti)
    (hsfi : vSized[i]? = some (off, fty))
    (hvi : vs[i]? = some vi) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.variant d vs) ⊢@{IProp GF}
      (evalTyAppPreds κ ti).shrPlace γt q (placeOffset p off) vi ∗
      ((evalTyAppPreds κ ti).shrPlace γt q (placeOffset p off) vi -∗
        (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.variant d vs)) := by
  have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
  have hts : (vFields.map (fun fid => TyApp.poly fid
      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).length =
      vs.length := by
    simp [hlen.2]
  have hfs : vSized.length = vs.length := hlen.1.symm
  rw [evalTyAppPreds_poly_shrPlace_enum_aligned κ hres hrl htrs hgp hadt hkind hct hnone
    hnotBox hnotUC henum hvf hvm hvty γt q p vs hlen hdisj hal]
  iintro ⟨%allocId, %allocOff, Hmeta, Hfields, Htags, Hgaps⟩
  icases evalShrPlaceFieldList_focus κ (evalTyAppPreds κ) q p γt 64 hlt hts hfs hti hsfi hvi $$ Hfields with
    ⟨Hi, Hwand⟩
  rw [← evalTyAppPreds_shrPlace]
  isplitl [Hi]
  · iexact Hi
  · iintro Hu
    iexists allocId, allocOff
    isplitl [Hmeta]
    · iexact Hmeta
    · isplitl [Hwand Hu]
      · iapply Hwand
        rw [evalTyAppPreds_shrPlace]
        iexact Hu
      · isplitl [Htags]
        · iexact Htags
        · iexact Hgaps

theorem ownValPlace_enumField_focus (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
    {size : Size} {align : Align}
    {d : Int} {vName : String} {vFields : List PolyTyId} {var : Variant}
    {vSized : List (Offset × Ty)} {vHead : TupleHeadLayout}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Enum variants)
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (henum : rty.ty = .Enum vmap dt disc size align)
    (hvf : variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields))
    (hvm : vmap.get d = some var)
    (hvty : var.ty = Ty.Tuple vSized vHead none)
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = vSized.length ∧ vs.length = vFields.length)
    (hdisj : intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true)
    (hal : tupleFieldsAligned T p vSized = true)
    {i : Nat} {ti : TyApp} {off : Offset} {fty : Ty} {vi : LLBCVal}
    (hti : (vFields.map (fun fid => TyApp.poly fid
      (mkAdtSubApps pc.bundle adt tArgs ((List.range κ.tyArgs.length).map .base)
        κ.constArgs ((List.range κ.traitArgs.length).map .clause)) mConsts'
      (buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map .base)
        κ.constArgs ((List.range κ.traitArgs.length).map .clause) trArgs' rTraits')))[i]? = some ti)
    (hsfi : vSized[i]? = some (off, fty))
    (hvi : vs[i]? = some vi) :
    ownValPlace κ γt p id (.variant d vs) ⊢@{IProp GF}
      (evalTyAppPreds κ ti).ownPlace γt (placeOffset p off) vi ∗
      (∀ u, (evalTyAppPreds κ ti).ownPlace γt (placeOffset p off) u -∗
        ownValPlace κ γt p id (.variant d (vs.set i u))) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_enumField_focus_own κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp hadt hkind hct hnone
    hnotBox hnotUC henum hvf hvm hvty γt p vs hlen hdisj hal hti hsfi hvi

theorem shrValPlace_enumField_focus (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
    {size : Size} {align : Align}
    {d : Int} {vName : String} {vFields : List PolyTyId} {var : Variant}
    {vSized : List (Offset × Ty)} {vHead : TupleHeadLayout}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Enum variants)
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (henum : rty.ty = .Enum vmap dt disc size align)
    (hvf : variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields))
    (hvm : vmap.get d = some var)
    (hvty : var.ty = Ty.Tuple vSized vHead none)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = vSized.length ∧ vs.length = vFields.length)
    (hdisj : intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true)
    (hal : tupleFieldsAligned T p vSized = true)
    {i : Nat} {ti : TyApp} {off : Offset} {fty : Ty} {vi : LLBCVal}
    (hti : (vFields.map (fun fid => TyApp.poly fid
      (mkAdtSubApps pc.bundle adt tArgs ((List.range κ.tyArgs.length).map .base)
        κ.constArgs ((List.range κ.traitArgs.length).map .clause)) mConsts'
      (buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map .base)
        κ.constArgs ((List.range κ.traitArgs.length).map .clause) trArgs' rTraits')))[i]? = some ti)
    (hsfi : vSized[i]? = some (off, fty))
    (hvi : vs[i]? = some vi) :
    shrValPlace κ γt q p id (.variant d vs) ⊢@{IProp GF}
      (evalTyAppPreds κ ti).shrPlace γt q (placeOffset p off) vi ∗
      ((evalTyAppPreds κ ti).shrPlace γt q (placeOffset p off) vi -∗
        shrValPlace κ γt q p id (.variant d vs)) := by
  unfold shrValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_enumField_focus_shr κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp hadt hkind hct hnone
    hnotBox hnotUC henum hvf hvm hvty γt q p vs hlen hdisj hal hti hsfi hvi

theorem evalTyAppPreds_index_focus_own (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst}
    {mElem : Ty} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (harr : rty.ty = .Array mElem mCount)
    (hlay : mElem.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = mCount.toNat)
    {i : Nat} {vi : LLBCVal} (hvi : vs[i]? = some vi) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.array vs) ⊢@{IProp GF}
      (evalTyAppPreds κ (.poly elem tyApps cArgs trArgs)).ownPlace γt
        (placeOffset p ⟨i * elemSz.raw⟩) vi ∗
      (∀ u, (evalTyAppPreds κ (.poly elem tyApps cArgs trArgs)).ownPlace γt
          (placeOffset p ⟨i * elemSz.raw⟩) u -∗
        (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.array (vs.set i u))) := by
  rw [evalTyAppPreds_poly_ownPlace_array κ hres hrl htrs hgp harr hlay γt p vs hlen]
  iintro ⟨%allocId, %allocOff, Hmeta, Helems⟩
  have hfocus := evalOwnPlaceArrayElems_focus κ (evalTyAppPreds κ) (.poly elem tyApps cArgs trArgs)
    p elemSz γt 64 (idx := 0) hvi
  rw [Nat.zero_add] at hfocus
  icases hfocus $$ Helems with ⟨Hi, Hwand⟩
  rw [← evalTyAppPreds_ownPlace]
  isplitl [Hi]
  · iexact Hi
  · iintro %u Hu
    have hlen_set : (vs.set i u).length = mCount.toNat := by simpa [List.length_set] using hlen
    rw [evalTyAppPreds_poly_ownPlace_array κ hres hrl htrs hgp harr hlay γt p (vs.set i u) hlen_set]
    iexists allocId, allocOff
    isplitl [Hmeta]
    · iexact Hmeta
    · iapply Hwand
      rw [evalTyAppPreds_ownPlace]
      iexact Hu

theorem evalTyAppPreds_index_focus_shr (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst}
    {mElem : Ty} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (harr : rty.ty = .Array mElem mCount)
    (hlay : mElem.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = mCount.toNat)
    {i : Nat} {vi : LLBCVal} (hvi : vs[i]? = some vi) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.array vs) ⊢@{IProp GF}
      (evalTyAppPreds κ (.poly elem tyApps cArgs trArgs)).shrPlace γt q
        (placeOffset p ⟨i * elemSz.raw⟩) vi ∗
      ((evalTyAppPreds κ (.poly elem tyApps cArgs trArgs)).shrPlace γt q
          (placeOffset p ⟨i * elemSz.raw⟩) vi -∗
        (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.array vs)) := by
  rw [evalTyAppPreds_poly_shrPlace_array κ hres hrl htrs hgp harr hlay γt q p vs hlen]
  iintro ⟨%allocId, %allocOff, Hmeta, Helems⟩
  have hfocus := evalShrPlaceArrayElems_focus κ (evalTyAppPreds κ) (.poly elem tyApps cArgs trArgs)
    q p elemSz γt 64 (idx := 0) hvi
  rw [Nat.zero_add] at hfocus
  icases hfocus $$ Helems with ⟨Hi, Hwand⟩
  rw [← evalTyAppPreds_shrPlace]
  isplitl [Hi]
  · iexact Hi
  · iintro Hu
    iexists allocId, allocOff
    isplitl [Hmeta]
    · iexact Hmeta
    · iapply Hwand
      rw [evalTyAppPreds_shrPlace]
      iexact Hu

theorem ownValPlace_index_focus (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy}
    {elem : PolyTyId} {count : PolyConst}
    {mElem : Ty} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (harr : rty.ty = .Array mElem mCount)
    (hlay : mElem.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = mCount.toNat)
    {i : Nat} {vi : LLBCVal} (hvi : vs[i]? = some vi) :
    ownValPlace κ γt p id (.array vs) ⊢@{IProp GF}
      ownValPlace κ γt (placeOffset p ⟨i * elemSz.raw⟩) elem vi ∗
      (∀ u, ownValPlace κ γt (placeOffset p ⟨i * elemSz.raw⟩) elem u -∗
        ownValPlace κ γt p id (.array (vs.set i u))) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_index_focus_own κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp harr hlay γt p vs hlen hvi

theorem shrValPlace_index_focus (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy}
    {elem : PolyTyId} {count : PolyConst}
    {mElem : Ty} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Array elem count))
    (harr : rty.ty = .Array mElem mCount)
    (hlay : mElem.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = mCount.toNat)
    {i : Nat} {vi : LLBCVal} (hvi : vs[i]? = some vi) :
    shrValPlace κ γt q p id (.array vs) ⊢@{IProp GF}
      shrValPlace κ γt q (placeOffset p ⟨i * elemSz.raw⟩) elem vi ∗
      (shrValPlace κ γt q (placeOffset p ⟨i * elemSz.raw⟩) elem vi -∗
        shrValPlace κ γt q p id (.array vs)) := by
  unfold shrValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_index_focus_shr κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp harr hlay γt q p vs hlen hvi

theorem evalTyAppPreds_borrowMut_acc_own (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (v_in : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.borrowMut ℓ v_in) ⊢@{IProp GF}
      ∃ p' : MrPlace,
        (ℓ ↦addr p') ∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' v_in ∗
        (∀ u, (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' u -∗
          (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.borrowMut ℓ u)) := by
  rw [evalTyAppPreds_poly_ownPlace_refMut κ hres hrl htrs hgp γt p ℓ v_in]
  iintro ⟨%p', Hpts, #Hp', Hin⟩
  iexists p'
  isplitr
  · iexact Hp'
  · isplitl [Hin]
    · iexact Hin
    · iintro %u Hu
      rw [evalTyAppPreds_poly_ownPlace_refMut κ hres hrl htrs hgp γt p ℓ u]
      iexists p'
      isplitl [Hpts]
      · iexact Hpts
      · isplitr
        · iexact Hp'
        · iexact Hu

theorem evalTyAppPreds_borrowMut_acc_shr (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (ℓ : Loan) (v_in : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.borrowMut ℓ v_in) ⊢@{IProp GF}
      ∃ p' : MrPlace,
        (ℓ ↦addr p') ∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).shrPlace γt q p' v_in ∗
        ((evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).shrPlace γt q p' v_in -∗
          (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.borrowMut ℓ v_in)) := by
  rw [evalTyAppPreds_poly_shrPlace_refMut κ hres hrl htrs hgp γt q p ℓ v_in]
  iintro ⟨%p', Hpts, #Hp', Hin⟩
  iexists p'
  isplitr
  · iexact Hp'
  · isplitl [Hin]
    · iexact Hin
    · iintro Hu
      iexists p'
      isplitl [Hpts]
      · iexact Hpts
      · isplitr
        · iexact Hp'
        · iexact Hu

theorem evalTyAppPreds_borrowMut_focus_own (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (v_in : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.borrowMut ℓ v_in) ⊢@{IProp GF}
      ∃ p' : MrPlace,
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
        (ℓ ↦addr p') ∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' v_in ∗
        (∀ u, live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty -∗
          (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' u -∗
          (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.borrowMut ℓ u)) := by
  rw [evalTyAppPreds_poly_ownPlace_refMut κ hres hrl htrs hgp γt p ℓ v_in]
  iintro ⟨%p', Hpts, #Hp', Hin⟩
  iexists p'
  isplitl [Hpts]
  · iexact Hpts
  · isplitr
    · iexact Hp'
    · isplitl [Hin]
      · iexact Hin
      · iintro %u Hpts' Hu
        rw [evalTyAppPreds_poly_ownPlace_refMut κ hres hrl htrs hgp γt p ℓ u]
        iexists p'
        isplitl [Hpts']
        · iexact Hpts'
        · isplitr
          · iexact Hp'
          · iexact Hu

theorem evalTyAppPreds_borrowMut_focus_shr (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (ℓ : Loan) (v_in : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.borrowMut ℓ v_in) ⊢@{IProp GF}
      ∃ p' : MrPlace,
        live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
        (ℓ ↦addr p') ∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).shrPlace γt q p' v_in ∗
        (live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty -∗
          (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).shrPlace γt q p' v_in -∗
          (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.borrowMut ℓ v_in)) := by
  rw [evalTyAppPreds_poly_shrPlace_refMut κ hres hrl htrs hgp γt q p ℓ v_in]
  iintro ⟨%p', Hpts, #Hp', Hin⟩
  iexists p'
  isplitl [Hpts]
  · iexact Hpts
  · isplitr
    · iexact Hp'
    · isplitl [Hin]
      · iexact Hin
      · iintro Hpts' Hu
        iexists p'
        isplitl [Hpts']
        · iexact Hpts'
        · isplitr
          · iexact Hp'
          · iexact Hu

theorem ownValPlace_borrowMut_focus (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy} {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (v_in : LLBCVal) :
    ownValPlace κ γt p id (.borrowMut ℓ v_in) ⊢@{IProp GF}
      ∃ p' : MrPlace,
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
        (ℓ ↦addr p') ∗
        ownValPlace κ γt p' inner v_in ∗
        (∀ u, live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty -∗
          ownValPlace κ γt p' inner u -∗
          ownValPlace κ γt p id (.borrowMut ℓ u)) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_borrowMut_focus_own κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt p ℓ v_in

theorem shrValPlace_borrowMut_focus (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy} {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (ℓ : Loan) (v_in : LLBCVal) :
    shrValPlace κ γt q p id (.borrowMut ℓ v_in) ⊢@{IProp GF}
      ∃ p' : MrPlace,
        live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
        (ℓ ↦addr p') ∗
        shrValPlace κ γt q p' inner v_in ∗
        (live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty -∗
          shrValPlace κ γt q p' inner v_in -∗
          shrValPlace κ γt q p id (.borrowMut ℓ v_in)) := by
  unfold shrValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_borrowMut_focus_shr κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt q p ℓ v_in

theorem ownValPlace_borrowMut_acc (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy} {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p : MrPlace) (ℓ : Loan) (v_in : LLBCVal) :
    ownValPlace κ γt p id (.borrowMut ℓ v_in) ⊢@{IProp GF}
      ∃ p' : MrPlace,
        (ℓ ↦addr p') ∗
        ownValPlace κ γt p' inner v_in ∗
        (∀ u, ownValPlace κ γt p' inner u -∗
          ownValPlace κ γt p id (.borrowMut ℓ u)) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_borrowMut_acc_own κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt p ℓ v_in

theorem shrValPlace_borrowMut_acc (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy} {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (ℓ : Loan) (v_in : LLBCVal) :
    shrValPlace κ γt q p id (.borrowMut ℓ v_in) ⊢@{IProp GF}
      ∃ p' : MrPlace,
        (ℓ ↦addr p') ∗
        shrValPlace κ γt q p' inner v_in ∗
        (shrValPlace κ γt q p' inner v_in -∗
          shrValPlace κ γt q p id (.borrowMut ℓ v_in)) := by
  unfold shrValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_borrowMut_acc_shr κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt q p ℓ v_in

theorem evalTyAppPreds_box_acc_own (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.box p' inner_v) ⊢@{IProp GF}
      (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' inner_v ∗
      (∀ u, (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' u -∗
        (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.box p' u)) := by
  rw [evalTyAppPreds_poly_ownPlace_box κ hres hrl htrs hgp γt p p' inner_v]
  iintro ⟨%bid, %sz, %al, %hpure, Hpts, Htok, Hin⟩
  isplitl [Hin]
  · iexact Hin
  · iintro %u Hu
    rw [evalTyAppPreds_poly_ownPlace_box κ hres hrl htrs hgp γt p p' u]
    iexists bid, sz, al
    isplitr [Hpts Htok Hu]
    · ipureintro; exact hpure
    · iframe Hpts Htok Hu

theorem evalTyAppPreds_box_acc_shr (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (q : Qp) (p p' : MrPlace) (inner_v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.box p' inner_v) ⊢@{IProp GF}
      (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).shrPlace γt q p' inner_v ∗
      ((evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).shrPlace γt q p' inner_v -∗
        (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.box p' inner_v)) := by
  rw [evalTyAppPreds_poly_shrPlace_box κ hres hrl htrs hgp γt q p p' inner_v]
  iintro ⟨%bid, %sz, %al, %hpure, Hpts, Hinfo, Halive, Hin⟩
  isplitl [Hin]
  · iexact Hin
  · iintro Hu
    iexists bid, sz, al
    isplitr [Hpts Hinfo Halive Hu]
    · ipureintro; exact hpure
    · iframe Hpts Hinfo Halive Hu

theorem evalTyAppPreds_box_focus_own (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.box p' inner_v) ⊢@{IProp GF}
      live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
      (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' inner_v ∗
      (∀ u, live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty -∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' u -∗
        (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.box p' u)) := by
  rw [evalTyAppPreds_poly_ownPlace_box κ hres hrl htrs hgp γt p p' inner_v]
  iintro ⟨%bid, %sz, %al, %hpure, Hpts, Htok, Hin⟩
  isplitl [Hpts]
  · iexact Hpts
  · isplitl [Hin]
    · iexact Hin
    · iintro %u Hpts' Hu
      rw [evalTyAppPreds_poly_ownPlace_box κ hres hrl htrs hgp γt p p' u]
      iexists bid, sz, al
      isplitr [Hpts' Htok Hu]
      · ipureintro; exact hpure
      · iframe Hpts' Htok Hu

theorem evalTyAppPreds_box_focus_shr (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (q : Qp) (p p' : MrPlace) (inner_v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.box p' inner_v) ⊢@{IProp GF}
      live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
      (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).shrPlace γt q p' inner_v ∗
      (live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty -∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).shrPlace γt q p' inner_v -∗
        (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.box p' inner_v)) := by
  rw [evalTyAppPreds_poly_shrPlace_box κ hres hrl htrs hgp γt q p p' inner_v]
  iintro ⟨%bid, %sz, %al, %hpure, Hpts, Hinfo, Halive, Hin⟩
  isplitl [Hpts]
  · iexact Hpts
  · isplitl [Hin]
    · iexact Hin
    · iintro Hpts' Hu
      iexists bid, sz, al
      isplitr [Hpts' Hinfo Halive Hu]
      · ipureintro; exact hpure
      · iframe Hpts' Hinfo Halive Hu

theorem ownValPlace_box_focus (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy} {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) :
    ownValPlace κ γt p id (.box p' inner_v) ⊢@{IProp GF}
      live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
      ownValPlace κ γt p' inner inner_v ∗
      (∀ u, live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty -∗
        ownValPlace κ γt p' inner u -∗
        ownValPlace κ γt p id (.box p' u)) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_box_focus_own κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt p p' inner_v

theorem shrValPlace_box_focus (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy} {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (q : Qp) (p p' : MrPlace) (inner_v : LLBCVal) :
    shrValPlace κ γt q p id (.box p' inner_v) ⊢@{IProp GF}
      live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
      shrValPlace κ γt q p' inner inner_v ∗
      (live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty -∗
        shrValPlace κ γt q p' inner inner_v -∗
        shrValPlace κ γt q p id (.box p' inner_v)) := by
  unfold shrValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_box_focus_shr κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt q p p' inner_v

theorem ownValPlace_box_acc (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy} {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) :
    ownValPlace κ γt p id (.box p' inner_v) ⊢@{IProp GF}
      ownValPlace κ γt p' inner inner_v ∗
      (∀ u, ownValPlace κ γt p' inner u -∗
        ownValPlace κ γt p id (.box p' u)) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_box_acc_own κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt p p' inner_v

theorem shrValPlace_box_acc (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy} {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (q : Qp) (p p' : MrPlace) (inner_v : LLBCVal) :
    shrValPlace κ γt q p id (.box p' inner_v) ⊢@{IProp GF}
      shrValPlace κ γt q p' inner inner_v ∗
      (shrValPlace κ γt q p' inner inner_v -∗
        shrValPlace κ γt q p id (.box p' inner_v)) := by
  unfold shrValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_box_acc_shr κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp γt q p p' inner_v

theorem evalTyAppPreds_adtBox_acc_own (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hbox : adt.isBox = true)
    (ht0 : tArgs[0]? = some inner)
    (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.box p' inner_v) ⊢@{IProp GF}
      (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' inner_v ∗
      (∀ u, (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' u -∗
        (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.box p' u)) := by
  rw [evalTyAppPreds_poly_ownPlace_adtBox κ hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0
    γt p p' inner_v]
  iintro ⟨%bid, %sz, %al, %hpure, Hpts, Htok, Hin⟩
  isplitl [Hin]
  · iexact Hin
  · iintro %u Hu
    rw [evalTyAppPreds_poly_ownPlace_adtBox κ hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0
      γt p p' u]
    iexists bid, sz, al
    isplitr [Hpts Htok Hu]
    · ipureintro; exact hpure
    · iframe Hpts Htok Hu

theorem evalTyAppPreds_adtBox_acc_shr (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hbox : adt.isBox = true)
    (ht0 : tArgs[0]? = some inner)
    (γt : LLBCThreadId) (q : Qp) (p p' : MrPlace) (inner_v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.box p' inner_v) ⊢@{IProp GF}
      (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).shrPlace γt q p' inner_v ∗
      ((evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).shrPlace γt q p' inner_v -∗
        (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.box p' inner_v)) := by
  rw [evalTyAppPreds_poly_shrPlace_adtBox κ hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0
    γt q p p' inner_v]
  iintro ⟨%bid, %sz, %al, %hpure, Hpts, Hinfo, Halive, Hin⟩
  isplitl [Hin]
  · iexact Hin
  · iintro Hu
    iexists bid, sz, al
    isplitr [Hpts Hinfo Halive Hu]
    · ipureintro; exact hpure
    · iframe Hpts Hinfo Halive Hu

theorem evalTyAppPreds_adtBox_focus_own (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hbox : adt.isBox = true)
    (ht0 : tArgs[0]? = some inner)
    (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.box p' inner_v) ⊢@{IProp GF}
      live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
      (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' inner_v ∗
      (∀ u, live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty -∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).ownPlace γt p' u -∗
        (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p (.box p' u)) := by
  rw [evalTyAppPreds_poly_ownPlace_adtBox κ hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0
    γt p p' inner_v]
  iintro ⟨%bid, %sz, %al, %hpure, Hpts, Htok, Hin⟩
  isplitl [Hpts]
  · iexact Hpts
  · isplitl [Hin]
    · iexact Hin
    · iintro %u Hpts' Hu
      rw [evalTyAppPreds_poly_ownPlace_adtBox κ hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0
        γt p p' u]
      iexists bid, sz, al
      isplitr [Hpts' Htok Hu]
      · ipureintro; exact hpure
      · iframe Hpts' Htok Hu

theorem evalTyAppPreds_adtBox_focus_shr (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hbox : adt.isBox = true)
    (ht0 : tArgs[0]? = some inner)
    (γt : LLBCThreadId) (q : Qp) (p p' : MrPlace) (inner_v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.box p' inner_v) ⊢@{IProp GF}
      live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
      (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).shrPlace γt q p' inner_v ∗
      (live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty -∗
        (evalTyAppPreds κ (.poly inner tyApps cArgs trArgs)).shrPlace γt q p' inner_v -∗
        (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p (.box p' inner_v)) := by
  rw [evalTyAppPreds_poly_shrPlace_adtBox κ hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0
    γt q p p' inner_v]
  iintro ⟨%bid, %sz, %al, %hpure, Hpts, Hinfo, Halive, Hin⟩
  isplitl [Hpts]
  · iexact Hpts
  · isplitl [Hin]
    · iexact Hin
    · iintro Hpts' Hu
      iexists bid, sz, al
      isplitr [Hpts' Hinfo Halive Hu]
      · ipureintro; exact hpure
      · iframe Hpts' Hinfo Halive Hu

theorem ownValPlace_adtBox_focus (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hbox : adt.isBox = true)
    (ht0 : tArgs[0]? = some inner)
    (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) :
    ownValPlace κ γt p id (.box p' inner_v) ⊢@{IProp GF}
      live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
      ownValPlace κ γt p' inner inner_v ∗
      (∀ u, live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty -∗
        ownValPlace κ γt p' inner u -∗
        ownValPlace κ γt p id (.box p' u)) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_adtBox_focus_own κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp hadt hnotAlias hct hnone hbox ht0 γt p p' inner_v

theorem shrValPlace_adtBox_focus (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hbox : adt.isBox = true)
    (ht0 : tArgs[0]? = some inner)
    (γt : LLBCThreadId) (q : Qp) (p p' : MrPlace) (inner_v : LLBCVal) :
    shrValPlace κ γt q p id (.box p' inner_v) ⊢@{IProp GF}
      live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty ∗
      shrValPlace κ γt q p' inner inner_v ∗
      (live_place_pts T pc.env p (.own q) (.Ptr p'.ptr) rty.ty -∗
        shrValPlace κ γt q p' inner inner_v -∗
        shrValPlace κ γt q p id (.box p' inner_v)) := by
  unfold shrValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_adtBox_focus_shr κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp hadt hnotAlias hct hnone hbox ht0 γt q p p' inner_v

theorem ownValPlace_adtBox_acc (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hbox : adt.isBox = true)
    (ht0 : tArgs[0]? = some inner)
    (γt : LLBCThreadId) (p p' : MrPlace) (inner_v : LLBCVal) :
    ownValPlace κ γt p id (.box p' inner_v) ⊢@{IProp GF}
      ownValPlace κ γt p' inner inner_v ∗
      (∀ u, ownValPlace κ γt p' inner u -∗
        ownValPlace κ γt p id (.box p' u)) := by
  unfold ownValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_adtBox_acc_own κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp hadt hnotAlias hct hnone hbox ht0 γt p p' inner_v

theorem shrValPlace_adtBox_acc (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hbox : adt.isBox = true)
    (ht0 : tArgs[0]? = some inner)
    (γt : LLBCThreadId) (q : Qp) (p p' : MrPlace) (inner_v : LLBCVal) :
    shrValPlace κ γt q p id (.box p' inner_v) ⊢@{IProp GF}
      shrValPlace κ γt q p' inner inner_v ∗
      (shrValPlace κ γt q p' inner inner_v -∗
        shrValPlace κ γt q p id (.box p' inner_v)) := by
  unfold shrValPlace TyApp.ofPoly
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  exact evalTyAppPreds_adtBox_acc_shr κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp hadt hnotAlias hct hnone hbox ht0 γt q p p' inner_v

/-- Pure single-step transition relation for `MrPlace` / `TyApp` projection, `&mut` deref, and `Box<T>` deref.
    An optional `(ℓ, p_mid)` witnesses the target address of a `.borrowMut` dereference. -/
inductive HasStepTrace (κ : InstCtx T GF pc sem) :
    Option (Loan × MrPlace) → TyApp → MrPlace → LLBCVal → ValHole → TyApp → MrPlace → LLBCVal → Prop where
  | field {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
      {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
      {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout}
      {p : MrPlace} {vs : List LLBCVal} {i : Nat} {ti : TyApp} {off : Offset} {fty : Ty} {vi : LLBCVal} :
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt →
      adt.kind = .Struct fields →
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      sem.adtEnv declId = none →
      adt.isBox = false →
      (adt.isUnsafeCell || adt.isUnsafePinned) = false →
      rty.ty = .Tuple sizedFields head none →
      vs.length = sizedFields.length →
      vs.length = fields.length →
      tupleFieldsAligned T p sizedFields = true →
      (fields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
      sizedFields[i]? = some (off, fty) →
      vs[i]? = some vi →
      HasStepTrace κ none (.poly id tyApps cArgs trArgs) p (.tuple vs) [.field i]
        ti (placeOffset p off) vi
  | enumField {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
      {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
      {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
      {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
      {size : Size} {align : Align}
      {d : Int} {vName : String} {vFields : List PolyTyId} {var : Variant}
      {vSized : List (Offset × Ty)} {vHead : TupleHeadLayout}
      {p : MrPlace} {vs : List LLBCVal} {i : Nat} {ti : TyApp} {off : Offset} {fty : Ty} {vi : LLBCVal} :
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt →
      adt.kind = .Enum variants →
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      sem.adtEnv declId = none →
      adt.isBox = false →
      (adt.isUnsafeCell || adt.isUnsafePinned) = false →
      rty.ty = .Enum vmap dt disc size align →
      variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields) →
      vmap.get d = some var →
      var.ty = Ty.Tuple vSized vHead none →
      vs.length = vSized.length →
      vs.length = vFields.length →
      intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true →
      tupleFieldsAligned T p vSized = true →
      (vFields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
      vSized[i]? = some (off, fty) →
      vs[i]? = some vi →
      HasStepTrace κ none (.poly id tyApps cArgs trArgs) p (.variant d vs)
        [.downcast d, .field i] ti (placeOffset p off) vi
  | index {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {elem : PolyTyId} {count : PolyConst}
      {mElem : Ty} {mCount : Int} {elemSz : Size} {elemAl : Align}
      {p : MrPlace} {vs : List LLBCVal} {i : Nat} {vi : LLBCVal} :
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Array elem count) →
      rty.ty = .Array mElem mCount →
      mElem.layout? T = some (.Sized elemSz elemAl) →
      vs.length = mCount.toNat →
      vs[i]? = some vi →
      HasStepTrace κ none (.poly id tyApps cArgs trArgs) p (.array vs) [.index i]
        (.poly elem tyApps cArgs trArgs) (placeOffset p ⟨i * elemSz.raw⟩) vi
  | borrowMut {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
      {p p_mid : MrPlace} {ℓ : Loan} {v_in : LLBCVal} :
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner) →
      HasStepTrace κ (some (ℓ, p_mid)) (.poly id tyApps cArgs trArgs) p (.borrowMut ℓ v_in)
        [.borrowMut] (.poly inner tyApps cArgs trArgs) p_mid v_in
  | box {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {inner : PolyTyId} {alloc? : Option PolyTyId} {p p_box : MrPlace} {inner_v : LLBCVal} :
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Box inner alloc?) →
      HasStepTrace κ none (.poly id tyApps cArgs trArgs) p (.box p_box inner_v)
        [.box] (.poly inner tyApps cArgs trArgs) p_box inner_v
  | adtBox {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
      {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
      {inner : PolyTyId} {p p_box : MrPlace} {inner_v : LLBCVal} :
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt →
      (∀ inner', adt.kind ≠ .Alias inner') →
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      sem.adtEnv declId = none →
      adt.isBox = true →
      tArgs[0]? = some inner →
      HasStepTrace κ none (.poly id tyApps cArgs trArgs) p (.box p_box inner_v)
        [.box] (.poly inner tyApps cArgs trArgs) p_box inner_v

/-- Persistent address-token wrapper for optional `&mut` loan addresses traversed by a step. -/
noncomputable def stepAddrTok (addr? : Option (Loan × MrPlace)) : IProp GF :=
  match addr? with
  | some (ℓ, p_mid) => iprop(ℓ ↦addr p_mid)
  | none => iprop(emp)

instance instPersistentStepAddrTok (addr? : Option (Loan × MrPlace)) :
    Persistent (PROP := IProp GF) (stepAddrTok (GF := GF) addr?) := by
  cases addr? <;> unfold stepAddrTok <;> infer_instance

private theorem stepAddrTok_elim {ℓ : Loan} {p : MrPlace} :
    stepAddrTok (GF := GF) (some (ℓ, p)) ⊢@{IProp GF} ℓ ↦addr p := by
  unfold stepAddrTok; exact BIBase.Entails.rfl

private theorem pair_loanAddrTok_elim {ℓ : Loan} {p : MrPlace} :
    (ℓ, p).1 ↦addr (ℓ, p).2 ⊢@{IProp GF} ℓ ↦addr p :=
  BIBase.Entails.rfl

/-- Iris-level persistent single-step place focusing witness. -/
noncomputable def HasStepPlace (κ : InstCtx T GF pc sem)
    (t : TyApp) (p : MrPlace) (v : LLBCVal) (stepHole : ValHole)
    (t' : TyApp) (p' : MrPlace) (v' : LLBCVal) : IProp GF :=
  iprop(∃ addr? : Option (Loan × MrPlace),
    ⌜HasStepTrace κ addr? t p v stepHole t' p' v'⌝ ∗ stepAddrTok (GF := GF) addr?)

instance instPersistentHasStepPlace (κ : InstCtx T GF pc sem)
    (t : TyApp) (p : MrPlace) (v : LLBCVal) (stepHole : ValHole)
    (t' : TyApp) (p' : MrPlace) (v' : LLBCVal) :
    Persistent (PROP := IProp GF) (HasStepPlace κ t p v stepHole t' p' v') := by
  unfold HasStepPlace; infer_instance

theorem HasStepPlace.borrowMut (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    {p p_mid : MrPlace} {ℓ : Loan} {v_in : LLBCVal}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner)) :
    (ℓ ↦addr p_mid) ⊢@{IProp GF}
      HasStepPlace κ (.poly id tyApps cArgs trArgs) p (.borrowMut ℓ v_in)
        [.borrowMut] (.poly inner tyApps cArgs trArgs) p_mid v_in := by
  unfold HasStepPlace stepAddrTok
  iintro Haddr
  iexists some (ℓ, p_mid)
  isplitr
  · ipureintro; exact .borrowMut hres hrl htrs hgp
  · iexact Haddr

theorem HasStepPlace.box (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId} {p p_box : MrPlace} {inner_v : LLBCVal}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?)) :
    ⊢@{IProp GF}
      HasStepPlace κ (.poly id tyApps cArgs trArgs) p (.box p_box inner_v)
        [.box] (.poly inner tyApps cArgs trArgs) p_box inner_v := by
  unfold HasStepPlace stepAddrTok
  iexists none
  isplitr
  · ipureintro; exact .box hres hrl htrs hgp
  · exact BIBase.Entails.rfl

theorem HasStepPlace.adtBox (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {inner : PolyTyId} {p p_box : MrPlace} {inner_v : LLBCVal}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none)
    (hbox : adt.isBox = true)
    (ht0 : tArgs[0]? = some inner) :
    ⊢@{IProp GF}
      HasStepPlace κ (.poly id tyApps cArgs trArgs) p (.box p_box inner_v)
        [.box] (.poly inner tyApps cArgs trArgs) p_box inner_v := by
  unfold HasStepPlace stepAddrTok
  iexists none
  isplitr
  · ipureintro; exact .adtBox hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0
  · exact BIBase.Entails.rfl

theorem HasStepTrace_getHole {κ : InstCtx T GF pc sem} {addr? : Option (Loan × MrPlace)}
    {t : TyApp} {p : MrPlace} {v : LLBCVal} {stepHole : ValHole}
    {t' : TyApp} {p' : MrPlace} {v' : LLBCVal}
    (h : HasStepTrace κ addr? t p v stepHole t' p' v') :
    getHole v stepHole = some v' := by
  cases h with
  | field _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hvi =>
    simp [getHole, listGet?, hvi]
  | enumField _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hvi =>
    simp [getHole, listGet?, hvi]
  | index _ _ _ _ _ _ _ hvi =>
    simp [getHole, listGet?, hvi]
  | borrowMut =>
    rfl
  | box =>
    rfl
  | adtBox =>
    rfl

theorem HasStepPlace_getHole (κ : InstCtx T GF pc sem)
    (t : TyApp) (p : MrPlace) (v : LLBCVal) (stepHole : ValHole)
    (t' : TyApp) (p' : MrPlace) (v' : LLBCVal) :
    HasStepPlace κ t p v stepHole t' p' v' ⊢@{IProp GF} ⌜getHole v stepHole = some v'⌝ := by
  unfold HasStepPlace
  iintro ⟨%addr?, %htrace, _⟩
  ipureintro
  exact HasStepTrace_getHole htrace

private theorem adtChild_noCycleStubs (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {adt : PolyAdtDecl} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hnc : TyAppNoCycleStubs (.poly id tyApps cArgs trArgs))
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (fid : PolyTyId) :
    TyAppNoCycleStubs (TyApp.poly fid
      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) := by
  rw [tyAppNoCycleStubs_poly] at hnc ⊢
  have henv_nc : LLBC.Poly.EnvNoCycleStubs
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
    ⟨TyApp.resolveList?_isCycleStub_false κ hnc.1 hrl,
     fun tr htr => resolvedTraitRefAll_to_traitRefAllTy
       (TyApp.resolveTraitArgs?_noCycleStubs κ hnc.2 htrs tr htr),
     fun _ h => by cases h⟩
  have hr_nc := resolveConstsAndTraits_noCycleStubs (pc := pc) henv_nc hct
  exact ⟨mkAdtSubApps_noCycleStubs pc.bundle adt tArgs hnc.1 hnc.2,
    buildTraitArgs_noCycleStubs hnc.1 hnc.2 hr_nc⟩

theorem HasStepTrace_noCycleStubs {κ : InstCtx T GF pc sem} {addr? : Option (Loan × MrPlace)}
    {t : TyApp} {p : MrPlace} {v : LLBCVal} {stepHole : ValHole}
    {t' : TyApp} {p' : MrPlace} {v' : LLBCVal}
    (hnc : TyAppNoCycleStubs t)
    (h : HasStepTrace κ addr? t p v stepHole t' p' v') :
    TyAppNoCycleStubs t' := by
  cases h with
  | field _ hrl htrs _ _ _ hct _ _ _ _ _ _ _ hti =>
    have hmem := List.mem_of_getElem? hti
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨fid, _, rfl⟩
    exact adtChild_noCycleStubs κ hnc hrl htrs hct fid
  | enumField _ hrl htrs _ _ _ hct _ _ _ _ _ _ _ _ _ _ _ hti =>
    have hmem := List.mem_of_getElem? hti
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨fid, _, rfl⟩
    exact adtChild_noCycleStubs κ hnc hrl htrs hct fid
  | index | borrowMut | box | adtBox =>
    rw [tyAppNoCycleStubs_poly] at hnc ⊢
    exact hnc

theorem HasStepPlace_noCycleStubs (κ : InstCtx T GF pc sem)
    (t : TyApp) (p : MrPlace) (v : LLBCVal) (stepHole : ValHole)
    (t' : TyApp) (p' : MrPlace) (v' : LLBCVal)
    (hnc : TyAppNoCycleStubs t) :
    HasStepPlace κ t p v stepHole t' p' v' ⊢@{IProp GF} ⌜TyAppNoCycleStubs t'⌝ := by
  unfold HasStepPlace
  iintro ⟨%addr?, %htrace, _⟩
  ipureintro
  exact HasStepTrace_noCycleStubs hnc htrace

theorem ownValPlace_step_acc (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {stepHole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    HasStepPlace κ t p v stepHole t' p' v' -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
      (evalTyAppPreds κ t').ownPlace γt p' v' ∗
      (∀ u v_new, ⌜setHole v stepHole u = some v_new⌝ -∗
        (evalTyAppPreds κ t').ownPlace γt p' u -∗
        (evalTyAppPreds κ t).ownPlace γt p v_new) := by
  unfold HasStepPlace
  iintro ⟨%addr?, %htrace, #Haddr⟩ Hown
  cases htrace with
  | field hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup hlen1 hlen2 hal hti hsfi hvi =>
    icases evalTyAppPreds_field_focus_own κ hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
      htup γt p _ ⟨hlen1, hlen2⟩ hal hti hsfi hvi $$ Hown with ⟨Hi, Hwand⟩
    isplitl [Hi]
    · iexact Hi
    · iintro %u %v_new %hset Hu
      simp only [setHole, listGet?, hvi] at hset
      have hlt : _ < _ := (List.getElem?_eq_some_iff.mp hvi).1
      simp only [listSet?, hlt, ↓reduceIte, Option.map_some, Option.some.injEq] at hset
      subst hset
      iapply Hwand
      iexact Hu
  | enumField hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum hvf hvm hvty hlen1 hlen2
      hdisj hal hti hsfi hvi =>
    icases evalTyAppPreds_enumField_focus_own κ hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
      henum hvf hvm hvty γt p _ ⟨hlen1, hlen2⟩ hdisj hal hti hsfi hvi $$ Hown with ⟨Hi, Hwand⟩
    isplitl [Hi]
    · iexact Hi
    · iintro %u %v_new %hset Hu
      simp only [setHole, beq_self_eq_true, ↓reduceIte, listGet?, hvi] at hset
      have hlt : _ < _ := (List.getElem?_eq_some_iff.mp hvi).1
      simp only [listSet?, hlt, ↓reduceIte, Option.map_some, Option.some.injEq] at hset
      subst hset
      iapply Hwand
      iexact Hu
  | index hres hrl htrs hgp harr hlay hlen hvi =>
    icases evalTyAppPreds_index_focus_own κ hres hrl htrs hgp harr hlay γt p _ hlen hvi $$ Hown with
      ⟨Hi, Hwand⟩
    isplitl [Hi]
    · iexact Hi
    · iintro %u %v_new %hset Hu
      simp only [setHole, listGet?, hvi] at hset
      have hlt : _ < _ := (List.getElem?_eq_some_iff.mp hvi).1
      simp only [listSet?, hlt, ↓reduceIte, Option.map_some, Option.some.injEq] at hset
      subst hset
      iapply Hwand
      iexact Hu
  | borrowMut hres hrl htrs hgp =>
    icases evalTyAppPreds_borrowMut_acc_own κ hres hrl htrs hgp γt p _ _ $$ Hown with
      ⟨%p_mid, #Hp_mid, Hin, Hwand⟩
    ihave #Haddr' := stepAddrTok_elim $$ Haddr
    icases loanAddrTok_agree (p₁ := p') (p₂ := p_mid) $$ [Haddr' Hp_mid] with %heq
    · isplitr
      · iexact Haddr'
      · iexact Hp_mid
    subst p_mid
    isplitl [Hin]
    · iexact Hin
    · iintro %u %v_new %hset Hu
      simp only [setHole, Option.map_some, Option.some.injEq] at hset
      subst hset
      iapply Hwand
      iexact Hu
  | box hres hrl htrs hgp =>
    icases evalTyAppPreds_box_acc_own κ hres hrl htrs hgp γt p p' _ $$ Hown with
      ⟨Hin, Hwand⟩
    isplitl [Hin]
    · iexact Hin
    · iintro %u %v_new %hset Hu
      simp only [setHole, Option.map_some, Option.some.injEq] at hset
      subst hset
      iapply Hwand
      iexact Hu
  | adtBox hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0 =>
    icases evalTyAppPreds_adtBox_acc_own κ hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0
      γt p p' _ $$ Hown with ⟨Hin, Hwand⟩
    isplitl [Hin]
    · iexact Hin
    · iintro %u %v_new %hset Hu
      simp only [setHole, Option.map_some, Option.some.injEq] at hset
      subst hset
      iapply Hwand
      iexact Hu

theorem shrValPlace_step_acc (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {q : Qp} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {stepHole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    HasStepPlace κ t p v stepHole t' p' v' -∗
    (evalTyAppPreds κ t).shrPlace γt q p v -∗
      (evalTyAppPreds κ t').shrPlace γt q p' v' ∗
      ((evalTyAppPreds κ t').shrPlace γt q p' v' -∗
        (evalTyAppPreds κ t).shrPlace γt q p v) := by
  unfold HasStepPlace
  iintro ⟨%addr?, %htrace, #Haddr⟩ Hshr
  cases htrace with
  | field hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup hlen1 hlen2 hal hti hsfi hvi =>
    iapply (evalTyAppPreds_field_focus_shr κ hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
      htup γt q p _ ⟨hlen1, hlen2⟩ hal hti hsfi hvi)
    iexact Hshr
  | enumField hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum hvf hvm hvty hlen1 hlen2
      hdisj hal hti hsfi hvi =>
    iapply (evalTyAppPreds_enumField_focus_shr κ hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
      henum hvf hvm hvty γt q p _ ⟨hlen1, hlen2⟩ hdisj hal hti hsfi hvi)
    iexact Hshr
  | index hres hrl htrs hgp harr hlay hlen hvi =>
    iapply (evalTyAppPreds_index_focus_shr κ hres hrl htrs hgp harr hlay γt q p _ hlen hvi)
    iexact Hshr
  | borrowMut hres hrl htrs hgp =>
    icases evalTyAppPreds_borrowMut_acc_shr κ hres hrl htrs hgp γt q p _ _ $$ Hshr with
      ⟨%p_mid, #Hp_mid, Hin, Hwand⟩
    ihave #Haddr' := stepAddrTok_elim $$ Haddr
    icases loanAddrTok_agree (p₁ := p') (p₂ := p_mid) $$ [Haddr' Hp_mid] with %heq
    · isplitr
      · iexact Haddr'
      · iexact Hp_mid
    subst p_mid
    isplitl [Hin]
    · iexact Hin
    · iintro Hu
      iapply Hwand
      iexact Hu
  | box hres hrl htrs hgp =>
    iapply (evalTyAppPreds_box_acc_shr κ hres hrl htrs hgp γt q p p' _)
    iexact Hshr
  | adtBox hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0 =>
    iapply (evalTyAppPreds_adtBox_acc_shr κ hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0
      γt q p p' _)
    iexact Hshr

theorem ownPolyPlace_step_acc (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {pty : PolyTyId} {p : MrPlace} {v : LLBCVal}
    {stepHole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    HasStepPlace κ (TyApp.ofPoly κ pty) p v stepHole t' p' v' -∗
    ownValPlace κ γt p pty v -∗
      (evalTyAppPreds κ t').ownPlace γt p' v' ∗
      (∀ u v_new, ⌜setHole v stepHole u = some v_new⌝ -∗
        (evalTyAppPreds κ t').ownPlace γt p' u -∗
        ownValPlace κ γt p pty v_new) :=
  ownValPlace_step_acc κ

theorem shrPolyPlace_step_acc (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {q : Qp} {pty : PolyTyId} {p : MrPlace} {v : LLBCVal}
    {stepHole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    HasStepPlace κ (TyApp.ofPoly κ pty) p v stepHole t' p' v' -∗
    shrValPlace κ γt q p pty v -∗
      (evalTyAppPreds κ t').shrPlace γt q p' v' ∗
      ((evalTyAppPreds κ t').shrPlace γt q p' v' -∗
        shrValPlace κ γt q p pty v) :=
  shrValPlace_step_acc κ

end SingleStepFocusing

/-! ## Section 3: Multi-Step Path Focusing -/

section MultiStepFocusing

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Pure multi-step path trace connecting a root `(t, p, v)` along `hole : ValHole` to
    `(t', p', v')`, collecting the `(ℓ, p_mid)` pairs of any traversed `&mut` borrows.
    Supports `nil`, transparent `TypeVar 0` / `.Alias` unfoldings, aligned `Struct` fields,
    aligned `Enum` downcast+field pairs, fixed-size `Array` indexing, `&mut` derefs,
    and `Box<T>` derefs.
    Note: constructors currently require `.poly` (not `.polyNoTrees`) parent nodes, so traces
    stop at `.polyNoTrees` type arguments produced by `mkAdtSubApps` when `hasPointeeOnly = false`. -/
inductive HasHoleTrace (κ : InstCtx T GF pc sem) :
    List (Loan × MrPlace) → TyApp → MrPlace → LLBCVal → ValHole →
    TyApp → MrPlace → LLBCVal → Prop where
  | nil (t : TyApp) (p : MrPlace) (v : LLBCVal) :
      HasHoleTrace κ [] t p v [] t p v
  | typeVar {addrs : List (Loan × MrPlace)}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {vid : Nat} {a : TyApp}
      {p : MrPlace} {v : LLBCVal} {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.TypeVar 0 vid) →
      tyApps[vid]? = some a →
      TyApp.resolve? T pc κ a false 64 = .ok rty →
      rty.pointee.layout.isSized = true →
      HasHoleTrace κ addrs a p v hole t' p' v' →
      HasHoleTrace κ addrs (.poly id tyApps cArgs trArgs) p v hole t' p' v'
  | adtAlias {addrs : List (Loan × MrPlace)}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
      {adt : PolyAdtDecl} {inner : PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
      {p : MrPlace} {v : LLBCVal} {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt →
      adt.kind = .Alias inner →
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      TyApp.resolve? T pc κ
        (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
        false 64 = .ok rty →
      (∀ γt' p_a u,
        evalOwnPlace κ (evalTyAppPreds κ)
          (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
          γt' p_a u 63 ⊣⊢@{IProp GF}
          (evalTyAppPreds κ
            (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
              (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).ownPlace
            γt' p_a u) →
      (∀ γt' q' p_a u,
        evalShrPlace κ (evalTyAppPreds κ)
          (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
          γt' q' p_a u 63 ⊣⊢@{IProp GF}
          (evalTyAppPreds κ
            (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
              (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).shrPlace
            γt' q' p_a u) →
      HasHoleTrace κ addrs
        (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
        p v hole t' p' v' →
      HasHoleTrace κ addrs (.poly id tyApps cArgs trArgs) p v hole t' p' v'
  | field {addrs : List (Loan × MrPlace)}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
      {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
      {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout}
      {p : MrPlace} {vs : List LLBCVal} {i : Nat} {ti : TyApp} {off : Offset} {fty : Ty} {vi : LLBCVal}
      {rest : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt →
      adt.kind = .Struct fields →
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      sem.adtEnv declId = none →
      adt.isBox = false →
      (adt.isUnsafeCell || adt.isUnsafePinned) = false →
      rty.ty = .Tuple sizedFields head none →
      vs.length = sizedFields.length →
      vs.length = fields.length →
      tupleFieldsAligned T p sizedFields = true →
      (fields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
      sizedFields[i]? = some (off, fty) →
      vs[i]? = some vi →
      HasHoleTrace κ addrs ti (placeOffset p off) vi rest t' p' v' →
      HasHoleTrace κ addrs (.poly id tyApps cArgs trArgs) p (.tuple vs) (.field i :: rest) t' p' v'
  | enumField {addrs : List (Loan × MrPlace)}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
      {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
      {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
      {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator}
      {size : Size} {align : Align}
      {d : Int} {vName : String} {vFields : List PolyTyId} {var : Variant}
      {vSized : List (Offset × Ty)} {vHead : TupleHeadLayout}
      {p : MrPlace} {vs : List LLBCVal} {i : Nat} {ti : TyApp} {off : Offset} {fty : Ty} {vi : LLBCVal}
      {rest : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt →
      adt.kind = .Enum variants →
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      sem.adtEnv declId = none →
      adt.isBox = false →
      (adt.isUnsafeCell || adt.isUnsafePinned) = false →
      rty.ty = .Enum vmap dt disc size align →
      variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields) →
      vmap.get d = some var →
      var.ty = Ty.Tuple vSized vHead none →
      vs.length = vSized.length →
      vs.length = vFields.length →
      intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true →
      tupleFieldsAligned T p vSized = true →
      (vFields.map (fun fid => TyApp.poly fid
        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))[i]? = some ti →
      vSized[i]? = some (off, fty) →
      vs[i]? = some vi →
      HasHoleTrace κ addrs ti (placeOffset p off) vi rest t' p' v' →
      HasHoleTrace κ addrs (.poly id tyApps cArgs trArgs) p (.variant d vs)
        (.downcast d :: .field i :: rest) t' p' v'
  | index {addrs : List (Loan × MrPlace)}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {elem : PolyTyId} {count : PolyConst}
      {mElem : Ty} {mCount : Int} {elemSz : Size} {elemAl : Align}
      {p : MrPlace} {vs : List LLBCVal} {i : Nat} {vi : LLBCVal}
      {rest : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Array elem count) →
      rty.ty = .Array mElem mCount →
      mElem.layout? T = some (.Sized elemSz elemAl) →
      vs.length = mCount.toNat →
      vs[i]? = some vi →
      HasHoleTrace κ addrs (.poly elem tyApps cArgs trArgs) (placeOffset p ⟨i * elemSz.raw⟩) vi rest t' p' v' →
      HasHoleTrace κ addrs (.poly id tyApps cArgs trArgs) p (.array vs) (.index i :: rest) t' p' v'
  | borrowMut {addrs : List (Loan × MrPlace)}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
      {p p_mid : MrPlace} {ℓ : Loan} {v_in : LLBCVal}
      {rest : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner) →
      HasHoleTrace κ addrs (.poly inner tyApps cArgs trArgs) p_mid v_in rest t' p' v' →
      HasHoleTrace κ ((ℓ, p_mid) :: addrs) (.poly id tyApps cArgs trArgs) p
        (.borrowMut ℓ v_in) (.borrowMut :: rest) t' p' v'
  | box {addrs : List (Loan × MrPlace)}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {inner : PolyTyId} {alloc? : Option PolyTyId} {p p_box : MrPlace} {inner_v : LLBCVal}
      {rest : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Box inner alloc?) →
      HasHoleTrace κ addrs (.poly inner tyApps cArgs trArgs) p_box inner_v rest t' p' v' →
      HasHoleTrace κ addrs (.poly id tyApps cArgs trArgs) p
        (.box p_box inner_v) (.box :: rest) t' p' v'
  | adtBox {addrs : List (Loan × MrPlace)}
      {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
      {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
      {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
      {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
      {inner : PolyTyId} {p p_box : MrPlace} {inner_v : LLBCVal}
      {rest : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
      TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty →
      TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys →
      TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs →
      getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs') →
      findAdt? pc.bundle declId = .ok adt →
      (∀ inner', adt.kind ≠ .Alias inner') →
      resolveConstsAndTraitsLocal T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
        .ok (mConsts', rTraits') →
      sem.adtEnv declId = none →
      adt.isBox = true →
      tArgs[0]? = some inner →
      HasHoleTrace κ addrs (.poly inner tyApps cArgs trArgs) p_box inner_v rest t' p' v' →
      HasHoleTrace κ addrs (.poly id tyApps cArgs trArgs) p
        (.box p_box inner_v) (.box :: rest) t' p' v'

/-- Pure in-place projection path witness (zero `&mut` or `Box` dereferences, zero `IProp` tokens). -/
abbrev HasPureHolePlace (κ : InstCtx T GF pc sem)
    (t : TyApp) (p : MrPlace) (v : LLBCVal) (hole : ValHole)
    (t' : TyApp) (p' : MrPlace) (v' : LLBCVal) : Prop :=
  HasHoleTrace κ [] t p v hole t' p' v' ∧ hole.isPureProj = true

/-- Persistent Iris witness for focusing from `(t, p, v)` along `hole` to `(t', p', v')`. -/
noncomputable def HasHolePlace (κ : InstCtx T GF pc sem)
    (t : TyApp) (p : MrPlace) (v : LLBCVal) (hole : ValHole)
    (t' : TyApp) (p' : MrPlace) (v' : LLBCVal) : IProp GF :=
  iprop(∃ addrs : List (Loan × MrPlace),
    ⌜HasHoleTrace κ addrs t p v hole t' p' v'⌝ ∗
    ([∗list] lp ∈ addrs, lp.1 ↦addr lp.2))

private instance instPersistentBigSepLLoanAddr (addrs : List (Loan × MrPlace)) :
    Persistent (PROP := IProp GF) (iprop([∗list] lp ∈ addrs, lp.1 ↦addr lp.2)) := by
  induction addrs with
  | nil =>
    change Persistent (PROP := IProp GF) iprop(emp)
    infer_instance
  | cons hd tl ih =>
    haveI := ih
    change Persistent (PROP := IProp GF) (iprop(hd.1 ↦addr hd.2 ∗ [∗list] lp ∈ tl, lp.1 ↦addr lp.2))
    infer_instance

instance instPersistentHasHolePlace (κ : InstCtx T GF pc sem)
    (t : TyApp) (p : MrPlace) (v : LLBCVal) (hole : ValHole)
    (t' : TyApp) (p' : MrPlace) (v' : LLBCVal) :
    Persistent (PROP := IProp GF) (HasHolePlace κ t p v hole t' p' v') := by
  unfold HasHolePlace
  infer_instance

private theorem bigSepL_loanAddr_app (xs ys : List (Loan × MrPlace)) :
    ([∗list] lp ∈ xs ++ ys, lp.1 ↦addr lp.2) ⊣⊢@{IProp GF}
      ([∗list] lp ∈ xs, lp.1 ↦addr lp.2) ∗ ([∗list] lp ∈ ys, lp.1 ↦addr lp.2) := by
  induction xs with
  | nil =>
    simp only [List.nil_append]
    constructor
    · iintro H
      isplitr [H]
      · exact BIBase.Entails.rfl
      · iexact H
    · iintro ⟨_, H⟩; iexact H
  | cons hd tl ih =>
    simp only [List.cons_append]
    constructor
    · iintro ⟨Hhd, Htl⟩
      icases ih.mp $$ Htl with ⟨Hxs, Hys⟩
      isplitr [Hys]
      · isplitl [Hhd]; iexact Hhd; iexact Hxs
      · iexact Hys
    · iintro ⟨⟨Hhd, Hxs⟩, Hys⟩
      isplitl [Hhd]; iexact Hhd
      iapply ih.mpr
      iframe Hxs Hys

theorem HasHoleTrace_getHole {κ : InstCtx T GF pc sem} {addrs : List (Loan × MrPlace)}
    {t : TyApp} {p : MrPlace} {v : LLBCVal} {hole : ValHole}
    {t' : TyApp} {p' : MrPlace} {v' : LLBCVal}
    (h : HasHoleTrace κ addrs t p v hole t' p' v') :
    getHole v hole = some v' := by
  induction h with
  | nil => rfl
  | typeVar _ _ _ _ _ _ _ _ ih => exact ih
  | adtAlias _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | field _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hvi _ ih =>
    simp only [getHole, listGet?, hvi]; exact ih
  | enumField _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hvi _ ih =>
    simp only [getHole, beq_self_eq_true, ↓reduceIte, listGet?, hvi]; exact ih
  | index _ _ _ _ _ _ _ hvi _ ih =>
    simp only [getHole, listGet?, hvi]; exact ih
  | borrowMut _ _ _ _ _ ih =>
    exact ih
  | box _ _ _ _ _ ih =>
    exact ih
  | adtBox _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih

theorem HasPureHolePlace_getHole {κ : InstCtx T GF pc sem}
    {t : TyApp} {p : MrPlace} {v : LLBCVal} {hole : ValHole}
    {t' : TyApp} {p' : MrPlace} {v' : LLBCVal}
    (h : HasPureHolePlace κ t p v hole t' p' v') :
    getHole v hole = some v' :=
  HasHoleTrace_getHole h.1

theorem HasHolePlace_getHole (κ : InstCtx T GF pc sem)
    (t : TyApp) (p : MrPlace) (v : LLBCVal) (hole : ValHole)
    (t' : TyApp) (p' : MrPlace) (v' : LLBCVal) :
    HasHolePlace κ t p v hole t' p' v' ⊢@{IProp GF} ⌜getHole v hole = some v'⌝ := by
  unfold HasHolePlace
  iintro ⟨%addrs, %htrace, _⟩
  ipureintro
  exact HasHoleTrace_getHole htrace

theorem HasHoleTrace_noCycleStubs {κ : InstCtx T GF pc sem} {addrs : List (Loan × MrPlace)}
    {t : TyApp} {p : MrPlace} {v : LLBCVal} {hole : ValHole}
    {t' : TyApp} {p' : MrPlace} {v' : LLBCVal}
    (hnc : TyAppNoCycleStubs t)
    (h : HasHoleTrace κ addrs t p v hole t' p' v') :
    TyAppNoCycleStubs t' := by
  induction h with
  | nil => exact hnc
  | typeVar _ _ _ _ harg _ _ _ ih =>
    rw [tyAppNoCycleStubs_poly] at hnc
    exact ih (hnc.1 _ (List.mem_of_getElem? harg))
  | adtAlias _ hrl htrs _ _ _ hct _ _ _ _ ih =>
    exact ih (adtChild_noCycleStubs κ hnc hrl htrs hct _)
  | field _ hrl htrs _ _ _ hct _ _ _ _ _ _ _ hti _ _ _ ih =>
    have hmem := List.mem_of_getElem? hti
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨fid, _, rfl⟩
    exact ih (adtChild_noCycleStubs κ hnc hrl htrs hct fid)
  | enumField _ hrl htrs _ _ _ hct _ _ _ _ _ _ _ _ _ _ _ hti _ _ _ ih =>
    have hmem := List.mem_of_getElem? hti
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨fid, _, rfl⟩
    exact ih (adtChild_noCycleStubs κ hnc hrl htrs hct fid)
  | index _ _ _ _ _ _ _ _ _ ih
  | borrowMut _ _ _ _ _ ih
  | box _ _ _ _ _ ih
  | adtBox _ _ _ _ _ _ _ _ _ _ _ ih =>
    rw [tyAppNoCycleStubs_poly] at hnc
    exact ih (tyAppNoCycleStubs_poly.mpr hnc)

theorem HasPureHolePlace_noCycleStubs {κ : InstCtx T GF pc sem}
    {t : TyApp} {p : MrPlace} {v : LLBCVal} {hole : ValHole}
    {t' : TyApp} {p' : MrPlace} {v' : LLBCVal}
    (hnc : TyAppNoCycleStubs t)
    (h : HasPureHolePlace κ t p v hole t' p' v') :
    TyAppNoCycleStubs t' :=
  HasHoleTrace_noCycleStubs hnc h.1

theorem HasHolePlace_noCycleStubs (κ : InstCtx T GF pc sem)
    (t : TyApp) (p : MrPlace) (v : LLBCVal) (hole : ValHole)
    (t' : TyApp) (p' : MrPlace) (v' : LLBCVal)
    (hnc : TyAppNoCycleStubs t) :
    HasHolePlace κ t p v hole t' p' v' ⊢@{IProp GF} ⌜TyAppNoCycleStubs t'⌝ := by
  unfold HasHolePlace
  iintro ⟨%addrs, %htrace, _⟩
  ipureintro
  exact HasHoleTrace_noCycleStubs hnc htrace

theorem HasPureHolePlace_isPureProj {κ : InstCtx T GF pc sem}
    {t : TyApp} {p : MrPlace} {v : LLBCVal} {hole : ValHole}
    {t' : TyApp} {p' : MrPlace} {v' : LLBCVal}
    (h : HasPureHolePlace κ t p v hole t' p' v') :
    hole.isPureProj = true :=
  h.2

theorem HasHoleTrace_append {κ : InstCtx T GF pc sem}
    {addrs₁ addrs₂ : List (Loan × MrPlace)}
    {t₁ t₂ t₃ : TyApp} {p₁ p₂ p₃ : MrPlace} {v₁ v₂ v₃ : LLBCVal} {h₁ h₂ : ValHole}
    (ht1 : HasHoleTrace κ addrs₁ t₁ p₁ v₁ h₁ t₂ p₂ v₂)
    (ht2 : HasHoleTrace κ addrs₂ t₂ p₂ v₂ h₂ t₃ p₃ v₃) :
    HasHoleTrace κ (addrs₁ ++ addrs₂) t₁ p₁ v₁ (h₁ ++ h₂) t₃ p₃ v₃ := by
  induction ht1 with
  | nil => simpa using ht2
  | typeVar h1 h2 h3 h4 h5 h6 h7 _ ih =>
    exact .typeVar h1 h2 h3 h4 h5 h6 h7 (ih ht2)
  | adtAlias h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ ih =>
    exact .adtAlias h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (ih ht2)
  | field h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 _ ih =>
    simpa only [List.cons_append] using
      HasHoleTrace.field h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 (ih ht2)
  | enumField h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 _ ih =>
    simpa only [List.cons_append] using
      HasHoleTrace.enumField h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 (ih ht2)
  | index h1 h2 h3 h4 h5 h6 h7 h8 _ ih =>
    simpa only [List.cons_append] using
      HasHoleTrace.index h1 h2 h3 h4 h5 h6 h7 h8 (ih ht2)
  | borrowMut h1 h2 h3 h4 _ ih =>
    simpa only [List.cons_append] using
      HasHoleTrace.borrowMut h1 h2 h3 h4 (ih ht2)
  | box h1 h2 h3 h4 _ ih =>
    simpa only [List.cons_append] using
      HasHoleTrace.box h1 h2 h3 h4 (ih ht2)
  | adtBox h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ ih =>
    simpa only [List.cons_append] using
      HasHoleTrace.adtBox h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (ih ht2)

theorem HasPureHolePlace_append {κ : InstCtx T GF pc sem}
    {t₁ t₂ t₃ : TyApp} {p₁ p₂ p₃ : MrPlace} {v₁ v₂ v₃ : LLBCVal} {h₁ h₂ : ValHole}
    (ht1 : HasPureHolePlace κ t₁ p₁ v₁ h₁ t₂ p₂ v₂)
    (ht2 : HasPureHolePlace κ t₂ p₂ v₂ h₂ t₃ p₃ v₃) :
    HasPureHolePlace κ t₁ p₁ v₁ (h₁ ++ h₂) t₃ p₃ v₃ := by
  refine ⟨HasHoleTrace_append ht1.1 ht2.1, ?_⟩
  simp only [ValHole.isPureProj, List.all_append, Bool.and_eq_true]
  exact ⟨ht1.2, ht2.2⟩

theorem HasHolePlace_append (κ : InstCtx T GF pc sem)
    {t₁ t₂ t₃ : TyApp} {p₁ p₂ p₃ : MrPlace} {v₁ v₂ v₃ : LLBCVal} {h₁ h₂ : ValHole} :
    HasHolePlace κ t₁ p₁ v₁ h₁ t₂ p₂ v₂ -∗
    HasHolePlace κ t₂ p₂ v₂ h₂ t₃ p₃ v₃ -∗
      HasHolePlace κ t₁ p₁ v₁ (h₁ ++ h₂) t₃ p₃ v₃ := by
  unfold HasHolePlace
  iintro ⟨%addrs₁, %ht1, Haddrs1⟩ ⟨%addrs₂, %ht2, Haddrs2⟩
  iexists (addrs₁ ++ addrs₂)
  isplitr
  · ipureintro
    exact HasHoleTrace_append ht1 ht2
  · iapply (bigSepL_loanAddr_app addrs₁ addrs₂).mpr
    iframe Haddrs1 Haddrs2

theorem HasPureHolePlace.to_HasHolePlace {κ : InstCtx T GF pc sem}
    {t : TyApp} {p : MrPlace} {v : LLBCVal} {hole : ValHole}
    {t' : TyApp} {p' : MrPlace} {v' : LLBCVal}
    (h : HasPureHolePlace κ t p v hole t' p' v') :
    ⊢@{IProp GF} HasHolePlace κ t p v hole t' p' v' := by
  unfold HasHolePlace
  iexists []
  isplitr
  · ipureintro; exact h.1
  · exact BIBase.Entails.rfl

theorem HasStepPlace.to_HasHolePlace (κ : InstCtx T GF pc sem)
    {t : TyApp} {p : MrPlace} {v : LLBCVal} {stepHole : ValHole}
    {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    HasStepPlace κ t p v stepHole t' p' v' -∗
      HasHolePlace κ t p v stepHole t' p' v' := by
  unfold HasStepPlace stepAddrTok HasHolePlace
  iintro ⟨%addr?, %htrace, Haddr⟩
  cases htrace with
  | field h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
    iexists []
    isplitr
    · ipureintro; exact .field h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 (.nil _ _ _)
    · exact BIBase.Entails.rfl
  | enumField h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 =>
    iexists []
    isplitr
    · ipureintro
      exact .enumField h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 (.nil _ _ _)
    · exact BIBase.Entails.rfl
  | index h1 h2 h3 h4 h5 h6 h7 h8 =>
    iexists []
    isplitr
    · ipureintro; exact .index h1 h2 h3 h4 h5 h6 h7 h8 (.nil _ _ _)
    · exact BIBase.Entails.rfl
  | borrowMut h1 h2 h3 h4 =>
    iexists [(_, _)]
    isplitr
    · ipureintro; exact .borrowMut h1 h2 h3 h4 (.nil _ _ _)
    · isplitl [Haddr]
      · iexact Haddr
      · exact BIBase.Entails.rfl
  | box h1 h2 h3 h4 =>
    iexists []
    isplitr
    · ipureintro; exact .box h1 h2 h3 h4 (.nil _ _ _)
    · exact BIBase.Entails.rfl
  | adtBox h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    iexists []
    isplitr
    · ipureintro; exact .adtBox h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (.nil _ _ _)
    · exact BIBase.Entails.rfl

private theorem setHole_field_some {vs : List LLBCVal} {i : Nat} {vi : LLBCVal}
    {rest : ValHole} {u v_new : LLBCVal}
    (hvi : vs[i]? = some vi)
    (hset : setHole (.tuple vs) (.field i :: rest) u = some v_new) :
    ∃ fi', setHole vi rest u = some fi' ∧ v_new = .tuple (vs.set i fi') := by
  simp only [setHole, listGet?, hvi] at hset
  cases hs : setHole vi rest u with
  | none => simp [hs] at hset
  | some fi' =>
    have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
    simp only [hs, listSet?, hlt, ↓reduceIte, Option.map_some, Option.some.injEq] at hset
    exact ⟨fi', rfl, hset.symm⟩

private theorem setHole_enumField_some {d : Int} {vs : List LLBCVal} {i : Nat} {vi : LLBCVal}
    {rest : ValHole} {u v_new : LLBCVal}
    (hvi : vs[i]? = some vi)
    (hset : setHole (.variant d vs) (.downcast d :: .field i :: rest) u = some v_new) :
    ∃ fi', setHole vi rest u = some fi' ∧ v_new = .variant d (vs.set i fi') := by
  simp only [setHole, beq_self_eq_true, ↓reduceIte, listGet?, hvi] at hset
  cases hs : setHole vi rest u with
  | none => simp [hs] at hset
  | some fi' =>
    have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
    simp only [hs, listSet?, hlt, ↓reduceIte, Option.map_some, Option.some.injEq] at hset
    exact ⟨fi', rfl, hset.symm⟩

private theorem setHole_index_some {vs : List LLBCVal} {i : Nat} {vi : LLBCVal}
    {rest : ValHole} {u v_new : LLBCVal}
    (hvi : vs[i]? = some vi)
    (hset : setHole (.array vs) (.index i :: rest) u = some v_new) :
    ∃ ei', setHole vi rest u = some ei' ∧ v_new = .array (vs.set i ei') := by
  simp only [setHole, listGet?, hvi] at hset
  cases hs : setHole vi rest u with
  | none => simp [hs] at hset
  | some ei' =>
    have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
    simp only [hs, listSet?, hlt, ↓reduceIte, Option.map_some, Option.some.injEq] at hset
    exact ⟨ei', rfl, hset.symm⟩

private theorem setHole_borrowMut_some {ℓ : Loan} {v_in : LLBCVal}
    {rest : ValHole} {u v_new : LLBCVal}
    (hset : setHole (.borrowMut ℓ v_in) (.borrowMut :: rest) u = some v_new) :
    ∃ v_in', setHole v_in rest u = some v_in' ∧ v_new = .borrowMut ℓ v_in' := by
  simp only [setHole] at hset
  cases hs : setHole v_in rest u with
  | none => simp [hs] at hset
  | some v_in' =>
    simp only [hs, Option.map_some, Option.some.injEq] at hset
    exact ⟨v_in', rfl, hset.symm⟩

private theorem setHole_box_some {p_box : MrPlace} {inner_v : LLBCVal}
    {rest : ValHole} {u v_new : LLBCVal}
    (hset : setHole (.box p_box inner_v) (.box :: rest) u = some v_new) :
    ∃ inner_v', setHole inner_v rest u = some inner_v' ∧ v_new = .box p_box inner_v' := by
  simp only [setHole] at hset
  cases hs : setHole inner_v rest u with
  | none => simp [hs] at hset
  | some inner_v' =>
    simp only [hs, Option.map_some, Option.some.injEq] at hset
    exact ⟨inner_v', rfl, hset.symm⟩

private theorem ownValPlace_trace_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) :
    ∀ {addrs : List (Loan × MrPlace)} {t : TyApp} {p : MrPlace} {v : LLBCVal}
      {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal},
      HasHoleTrace κ addrs t p v hole t' p' v' →
      ([∗list] lp ∈ addrs, lp.1 ↦addr lp.2) -∗
      (evalTyAppPreds κ t).ownPlace γt p v -∗
        (evalTyAppPreds κ t').ownPlace γt p' v' ∗
        (∀ u v_new, ⌜setHole v hole u = some v_new⌝ -∗
          (evalTyAppPreds κ t').ownPlace γt p' u -∗
          (evalTyAppPreds κ t).ownPlace γt p v_new)
  | _, _, _, _, _, _, _, _, htrace => by
    induction htrace with
    | nil =>
      iintro _ Hown
      isplitl [Hown]
      · iexact Hown
      · iintro %u %v_new %hset Hu
        simp only [setHole_nil, Option.some.injEq] at hset
        subst hset
        iexact Hu
    | typeVar hres hrl htrs hgp harg hres_a hsized _ ih =>
      iintro Haddrs Hown
      ihave Hown_a := (evalTyAppPreds_poly_ownPlace_typeVar_all κ hres hrl htrs hgp harg hres_a hsized γt _ _).mp $$ Hown
      ihave Hih := ih $$ Haddrs
      icases Hih $$ Hown_a with ⟨Htarget, Hwand⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro %u %v_new %hset Hu
        iapply (evalTyAppPreds_poly_ownPlace_typeVar_all κ hres hrl htrs hgp harg hres_a hsized γt _ v_new).mpr
        iapply Hwand
        · ipureintro; exact hset
        · iexact Hu
    | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfuelOwn _ _ ih =>
      iintro Haddrs Hown
      rw [evalTyAppPreds_poly_ownPlace_adtAlias_all κ hres hrl htrs hgp hadt hkind hct hres_mid γt _ _]
      ihave Hown_mid := (hfuelOwn γt _ _).mp $$ Hown
      ihave Hih := ih $$ Haddrs
      icases Hih $$ Hown_mid with ⟨Htarget, Hwand⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro %u %v_new %hset Hu
        rw [evalTyAppPreds_poly_ownPlace_adtAlias_all κ hres hrl htrs hgp hadt hkind hct hres_mid γt _ v_new]
        iapply (hfuelOwn γt _ v_new).mpr
        iapply Hwand
        · ipureintro; exact hset
        · iexact Hu
    | field hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup hlen1 hlen2 hal hti hsfi hvi _ ih =>
      iintro Haddrs Hown
      icases evalTyAppPreds_field_focus_own κ hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
        htup γt _ _ ⟨hlen1, hlen2⟩ hal hti hsfi hvi $$ Hown with ⟨Hmid, Hwand_outer⟩
      ihave Hih := ih $$ Haddrs
      icases Hih $$ Hmid with ⟨Htarget, Hwand_inner⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro %u %v_new %hset Hu
        rcases setHole_field_some hvi hset with ⟨fi', hs_rest, rfl⟩
        iapply Hwand_outer
        iapply Hwand_inner
        · ipureintro; exact hs_rest
        · iexact Hu
    | enumField hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum hvf hvm hvty hlen1 hlen2
        hdisj hal hti hsfi hvi _ ih =>
      iintro Haddrs Hown
      icases evalTyAppPreds_enumField_focus_own κ hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
        henum hvf hvm hvty γt _ _ ⟨hlen1, hlen2⟩ hdisj hal hti hsfi hvi $$ Hown with
        ⟨Hmid, Hwand_outer⟩
      ihave Hih := ih $$ Haddrs
      icases Hih $$ Hmid with ⟨Htarget, Hwand_inner⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro %u %v_new %hset Hu
        rcases setHole_enumField_some hvi hset with ⟨fi', hs_rest, rfl⟩
        iapply Hwand_outer
        iapply Hwand_inner
        · ipureintro; exact hs_rest
        · iexact Hu
    | index hres hrl htrs hgp harr hlay hlen hvi _ ih =>
      iintro Haddrs Hown
      icases evalTyAppPreds_index_focus_own κ hres hrl htrs hgp harr hlay γt _ _ hlen hvi $$ Hown with
        ⟨Hmid, Hwand_outer⟩
      ihave Hih := ih $$ Haddrs
      icases Hih $$ Hmid with ⟨Htarget, Hwand_inner⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro %u %v_new %hset Hu
        rcases setHole_index_some hvi hset with ⟨ei', hs_rest, rfl⟩
        iapply Hwand_outer
        iapply Hwand_inner
        · ipureintro; exact hs_rest
        · iexact Hu
    | borrowMut hres hrl htrs hgp _ ih =>
      iintro ⟨#Haddr, Haddrs_rest⟩ Hown
      ihave #Haddr' := pair_loanAddrTok_elim $$ Haddr
      icases evalTyAppPreds_borrowMut_acc_own κ hres hrl htrs hgp γt _ _ _ $$ Hown with
        ⟨%p_mid', #Hp_mid', Hmid, Hwand_outer⟩
      icases loanAddrTok_agree $$ [Haddr' Hp_mid'] with %heq
      · isplitr
        · iexact Haddr'
        · iexact Hp_mid'
      subst p_mid'
      ihave Hih := ih $$ Haddrs_rest
      icases Hih $$ Hmid with ⟨Htarget, Hwand_inner⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro %u %v_new %hset Hu
        rcases setHole_borrowMut_some hset with ⟨v_in', hs_rest, rfl⟩
        iapply Hwand_outer
        iapply Hwand_inner
        · ipureintro; exact hs_rest
        · iexact Hu
    | box hres hrl htrs hgp _ ih =>
      iintro Haddrs Hown
      icases evalTyAppPreds_box_acc_own κ hres hrl htrs hgp γt _ _ _ $$ Hown with
        ⟨Hmid, Hwand_outer⟩
      ihave Hih := ih $$ Haddrs
      icases Hih $$ Hmid with ⟨Htarget, Hwand_inner⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro %u %v_new %hset Hu
        rcases setHole_box_some hset with ⟨inner_v', hs_rest, rfl⟩
        iapply Hwand_outer
        iapply Hwand_inner
        · ipureintro; exact hs_rest
        · iexact Hu
    | adtBox hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0 _ ih =>
      iintro Haddrs Hown
      icases evalTyAppPreds_adtBox_acc_own κ hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0
        γt _ _ _ $$ Hown with ⟨Hmid, Hwand_outer⟩
      ihave Hih := ih $$ Haddrs
      icases Hih $$ Hmid with ⟨Htarget, Hwand_inner⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro %u %v_new %hset Hu
        rcases setHole_box_some hset with ⟨inner_v', hs_rest, rfl⟩
        iapply Hwand_outer
        iapply Hwand_inner
        · ipureintro; exact hs_rest
        · iexact Hu

private theorem shrValPlace_trace_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp) :
    ∀ {addrs : List (Loan × MrPlace)} {t : TyApp} {p : MrPlace} {v : LLBCVal}
      {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal},
      HasHoleTrace κ addrs t p v hole t' p' v' →
      ([∗list] lp ∈ addrs, lp.1 ↦addr lp.2) -∗
      (evalTyAppPreds κ t).shrPlace γt q p v -∗
        (evalTyAppPreds κ t').shrPlace γt q p' v' ∗
        ((evalTyAppPreds κ t').shrPlace γt q p' v' -∗
          (evalTyAppPreds κ t).shrPlace γt q p v)
  | _, _, _, _, _, _, _, _, htrace => by
    induction htrace with
    | nil =>
      iintro _ Hshr
      isplitl [Hshr]
      · iexact Hshr
      · iintro Hu; iexact Hu
    | typeVar hres hrl htrs hgp harg _ _ _ ih =>
      iintro Haddrs Hshr
      rw [evalTyAppPreds_poly_shrPlace_typeVar κ hres hrl htrs hgp harg γt q _ _]
      ihave Hih := ih $$ Haddrs
      icases Hih $$ Hshr with ⟨Htarget, Hwand⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro Hu
        iapply Hwand; iexact Hu
    | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid _ hfuelShr _ ih =>
      iintro Haddrs Hshr
      rw [evalTyAppPreds_poly_shrPlace_adtAlias κ hres hrl htrs hgp hadt hkind hct hres_mid γt q _ _]
      ihave Hshr_mid := (hfuelShr γt q _ _).mp $$ Hshr
      ihave Hih := ih $$ Haddrs
      icases Hih $$ Hshr_mid with ⟨Htarget, Hwand⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro Hu
        iapply (hfuelShr γt q _ _).mpr
        iapply Hwand; iexact Hu
    | field hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup hlen1 hlen2 hal hti hsfi hvi _ ih =>
      iintro Haddrs Hshr
      icases evalTyAppPreds_field_focus_shr κ hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
        htup γt q _ _ ⟨hlen1, hlen2⟩ hal hti hsfi hvi $$ Hshr with ⟨Hmid, Hwand_outer⟩
      ihave Hih := ih $$ Haddrs
      icases Hih $$ Hmid with ⟨Htarget, Hwand_inner⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro Hu; iapply Hwand_outer; iapply Hwand_inner; iexact Hu
    | enumField hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum hvf hvm hvty hlen1 hlen2
        hdisj hal hti hsfi hvi _ ih =>
      iintro Haddrs Hshr
      icases evalTyAppPreds_enumField_focus_shr κ hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC
        henum hvf hvm hvty γt q _ _ ⟨hlen1, hlen2⟩ hdisj hal hti hsfi hvi $$ Hshr with
        ⟨Hmid, Hwand_outer⟩
      ihave Hih := ih $$ Haddrs
      icases Hih $$ Hmid with ⟨Htarget, Hwand_inner⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro Hu; iapply Hwand_outer; iapply Hwand_inner; iexact Hu
    | index hres hrl htrs hgp harr hlay hlen hvi _ ih =>
      iintro Haddrs Hshr
      icases evalTyAppPreds_index_focus_shr κ hres hrl htrs hgp harr hlay γt q _ _ hlen hvi $$ Hshr with
        ⟨Hmid, Hwand_outer⟩
      ihave Hih := ih $$ Haddrs
      icases Hih $$ Hmid with ⟨Htarget, Hwand_inner⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro Hu; iapply Hwand_outer; iapply Hwand_inner; iexact Hu
    | borrowMut hres hrl htrs hgp _ ih =>
      iintro ⟨#Haddr, Haddrs_rest⟩ Hshr
      ihave #Haddr' := pair_loanAddrTok_elim $$ Haddr
      icases evalTyAppPreds_borrowMut_acc_shr κ hres hrl htrs hgp γt q _ _ _ $$ Hshr with
        ⟨%p_mid', #Hp_mid', Hmid, Hwand_outer⟩
      icases loanAddrTok_agree $$ [Haddr' Hp_mid'] with %heq
      · isplitr
        · iexact Haddr'
        · iexact Hp_mid'
      subst p_mid'
      ihave Hih := ih $$ Haddrs_rest
      icases Hih $$ Hmid with ⟨Htarget, Hwand_inner⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro Hu; iapply Hwand_outer; iapply Hwand_inner; iexact Hu
    | box hres hrl htrs hgp _ ih =>
      iintro Haddrs Hshr
      icases evalTyAppPreds_box_acc_shr κ hres hrl htrs hgp γt q _ _ _ $$ Hshr with
        ⟨Hmid, Hwand_outer⟩
      ihave Hih := ih $$ Haddrs
      icases Hih $$ Hmid with ⟨Htarget, Hwand_inner⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro Hu; iapply Hwand_outer; iapply Hwand_inner; iexact Hu
    | adtBox hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0 _ ih =>
      iintro Haddrs Hshr
      icases evalTyAppPreds_adtBox_acc_shr κ hres hrl htrs hgp hadt hnotAlias hct hnone hbox ht0
        γt q _ _ _ $$ Hshr with ⟨Hmid, Hwand_outer⟩
      ihave Hih := ih $$ Haddrs
      icases Hih $$ Hmid with ⟨Htarget, Hwand_inner⟩
      isplitl [Htarget]
      · iexact Htarget
      · iintro Hu; iapply Hwand_outer; iapply Hwand_inner; iexact Hu

theorem ownValPlace_hole_acc (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    HasHolePlace κ t p v hole t' p' v' -∗
    (evalTyAppPreds κ t).ownPlace γt p v -∗
      (evalTyAppPreds κ t').ownPlace γt p' v' ∗
      (∀ u v_new, ⌜setHole v hole u = some v_new⌝ -∗
        (evalTyAppPreds κ t').ownPlace γt p' u -∗
        (evalTyAppPreds κ t).ownPlace γt p v_new) := by
  unfold HasHolePlace
  iintro ⟨%addrs, %htrace, #Haddrs⟩ Hown
  ihave Hres := ownValPlace_trace_acc κ γt htrace $$ Haddrs
  iapply Hres
  iexact Hown

theorem shrValPlace_hole_acc (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {q : Qp} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    HasHolePlace κ t p v hole t' p' v' -∗
    (evalTyAppPreds κ t).shrPlace γt q p v -∗
      (evalTyAppPreds κ t').shrPlace γt q p' v' ∗
      ((evalTyAppPreds κ t').shrPlace γt q p' v' -∗
        (evalTyAppPreds κ t).shrPlace γt q p v) := by
  unfold HasHolePlace
  iintro ⟨%addrs, %htrace, #Haddrs⟩ Hshr
  ihave Hres := shrValPlace_trace_acc κ γt q htrace $$ Haddrs
  iapply Hres
  iexact Hshr

theorem ownPolyPlace_hole_acc (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {pty : PolyTyId} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    HasHolePlace κ (TyApp.ofPoly κ pty) p v hole t' p' v' -∗
    ownValPlace κ γt p pty v -∗
      (evalTyAppPreds κ t').ownPlace γt p' v' ∗
      (∀ u v_new, ⌜setHole v hole u = some v_new⌝ -∗
        (evalTyAppPreds κ t').ownPlace γt p' u -∗
        ownValPlace κ γt p pty v_new) :=
  ownValPlace_hole_acc κ

theorem shrPolyPlace_hole_acc (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {q : Qp} {pty : PolyTyId} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal} :
    HasHolePlace κ (TyApp.ofPoly κ pty) p v hole t' p' v' -∗
    shrValPlace κ γt q p pty v -∗
      (evalTyAppPreds κ t').shrPlace γt q p' v' ∗
      ((evalTyAppPreds κ t').shrPlace γt q p' v' -∗
        shrValPlace κ γt q p pty v) :=
  shrValPlace_hole_acc κ

theorem ownValPlace_pure_hole_acc (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal}
    (hpure : HasPureHolePlace κ t p v hole t' p' v') :
    (evalTyAppPreds κ t).ownPlace γt p v ⊢@{IProp GF}
      (evalTyAppPreds κ t').ownPlace γt p' v' ∗
      (∀ u v_new, ⌜setHole v hole u = some v_new⌝ -∗
        (evalTyAppPreds κ t').ownPlace γt p' u -∗
        (evalTyAppPreds κ t).ownPlace γt p v_new) := by
  iintro Hown
  iapply (ownValPlace_trace_acc κ γt hpure.1)
  · exact BIBase.Entails.rfl
  · iexact Hown

theorem shrValPlace_pure_hole_acc (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {q : Qp} {t : TyApp} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal}
    (hpure : HasPureHolePlace κ t p v hole t' p' v') :
    (evalTyAppPreds κ t).shrPlace γt q p v ⊢@{IProp GF}
      (evalTyAppPreds κ t').shrPlace γt q p' v' ∗
      ((evalTyAppPreds κ t').shrPlace γt q p' v' -∗
        (evalTyAppPreds κ t).shrPlace γt q p v) := by
  iintro Hshr
  iapply (shrValPlace_trace_acc κ γt q hpure.1)
  · exact BIBase.Entails.rfl
  · iexact Hshr

theorem ownPolyPlace_pure_hole_acc (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {pty : PolyTyId} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal}
    (hpure : HasPureHolePlace κ (TyApp.ofPoly κ pty) p v hole t' p' v') :
    ownValPlace κ γt p pty v ⊢@{IProp GF}
      (evalTyAppPreds κ t').ownPlace γt p' v' ∗
      (∀ u v_new, ⌜setHole v hole u = some v_new⌝ -∗
        (evalTyAppPreds κ t').ownPlace γt p' u -∗
        ownValPlace κ γt p pty v_new) :=
  ownValPlace_pure_hole_acc κ hpure

theorem shrPolyPlace_pure_hole_acc (κ : InstCtx T GF pc sem)
    {γt : LLBCThreadId} {q : Qp} {pty : PolyTyId} {p : MrPlace} {v : LLBCVal}
    {hole : ValHole} {t' : TyApp} {p' : MrPlace} {v' : LLBCVal}
    (hpure : HasPureHolePlace κ (TyApp.ofPoly κ pty) p v hole t' p' v') :
    shrValPlace κ γt q p pty v ⊢@{IProp GF}
      (evalTyAppPreds κ t').shrPlace γt q p' v' ∗
      ((evalTyAppPreds κ t').shrPlace γt q p' v' -∗
        shrValPlace κ γt q p pty v) :=
  shrValPlace_pure_hole_acc κ hpure

end MultiStepFocusing

end LLBC
