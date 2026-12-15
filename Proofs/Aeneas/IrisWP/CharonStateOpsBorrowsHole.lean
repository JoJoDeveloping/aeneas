/-
  Phase-2 `BoxDerefPtrCoherence` & `endShrBorHole` Hole-Focusing / 4-Way Transport Companion
  (`Aeneas.IrisWP.CharonStateOpsBorrowsHole`, Milestone `M48`).

  Companion module importing `Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsCore` (all Phase-2
  borrow modules stay `≤ 3,450` LoC, `0` `sorry`, `0` banned tokens):
  - **Section 1**: `BoxDerefPtrCoherence` preservation across hole `.bot` writes (`cbCtxAdapt`,
      `CbReplShape`, `cb_ctxShape_llbc_adapt`, `cb_boxDerefPtrCoherence_of_hole_write_bot`).
  - **Section 2**: Mode-A `AnonMutPayloads` hole-write update (`cb_anonValMutPayloads_plug_write_bot`,
      `cb_anonMutPayloads_hole_write_bot`), Mode-A `borrows_ownValLoanFrac_hole_acc`,
      `borrows_ownPlace_{borrowShr,borrowRes,borrowFake}_to_bot`, `cb_endShrBorHole_repack_core`,
      `cb_endShrBorHole_deposit_4way`, `cb_endShrBorHole_hole_update`, and unified `#4`/`#5`/`#6`
      (`borrows_endShrBorHole_{borrowShr,borrowRes,borrowFake}_transport`).
  - **Section 3**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsFocus

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `BoxDerefPtrCoherence` Across Hole `.bot` Writes (`M48` + `M57`) -/

section BoxDerefPtrHoleWrite

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Container predicate for `SymVal` (strictly outer constructors with child `SymVal`s). -/
def cbIsContainer : SymVal → Bool
  | .tuple _ | .variant _ _ _ _ | .array _ _ | .slice _ _
  | .box _ | .borrowMut _ _ | .loanShr _ _ => true
  | _ => false

/-- Update a target context `C_r` along a hole-write path `C ↦ v_new` so any disjoint sibling
    entry inside `pre_r`/`post_r` reflects `C.plug v_new`. -/
def cbCtxAdapt (v_new : SymVal) : SymValCtx → SymValCtx → SymValCtx
  | .hole, C_r => C_r
  | .box C', .box C_r' => .box (cbCtxAdapt v_new C' C_r')
  | .borrowMut _ C', .borrowMut ℓ' C_r' => .borrowMut ℓ' (cbCtxAdapt v_new C' C_r')
  | .loanShr _ C', .loanShr ℓ' C_r' => .loanShr ℓ' (cbCtxAdapt v_new C' C_r')
  | .tuple pre C' _, .tuple pre_r C_r' post_r =>
    if pre_r.length < pre.length then
      .tuple pre_r C_r' (post_r.set (pre.length - pre_r.length - 1) (C'.plug v_new))
    else if pre.length < pre_r.length then
      .tuple (pre_r.set pre.length (C'.plug v_new)) C_r' post_r
    else .tuple pre_r (cbCtxAdapt v_new C' C_r') post_r
  | .variant _ _ _ pre C' _, .variant tid' vid' disc' pre_r C_r' post_r =>
    if pre_r.length < pre.length then
      .variant tid' vid' disc' pre_r C_r' (post_r.set (pre.length - pre_r.length - 1) (C'.plug v_new))
    else if pre.length < pre_r.length then
      .variant tid' vid' disc' (pre_r.set pre.length (C'.plug v_new)) C_r' post_r
    else .variant tid' vid' disc' pre_r (cbCtxAdapt v_new C' C_r') post_r
  | .array _ pre C' _, .array et' pre_r C_r' post_r =>
    if pre_r.length < pre.length then
      .array et' pre_r C_r' (post_r.set (pre.length - pre_r.length - 1) (C'.plug v_new))
    else if pre.length < pre_r.length then
      .array et' (pre_r.set pre.length (C'.plug v_new)) C_r' post_r
    else .array et' pre_r (cbCtxAdapt v_new C' C_r') post_r
  | .slice _ pre C' _, .slice et' pre_r C_r' post_r =>
    if pre_r.length < pre.length then
      .slice et' pre_r C_r' (post_r.set (pre.length - pre_r.length - 1) (C'.plug v_new))
    else if pre.length < pre_r.length then
      .slice et' (pre_r.set pre.length (C'.plug v_new)) C_r' post_r
    else .slice et' pre_r (cbCtxAdapt v_new C' C_r') post_r
  | _, C_r => C_r

/-- Lift `cbCtxAdapt` across `SymHole` (`localHole` or `anonHole`). -/
def cbHoleAdapt (v_new : SymVal) (h_bor h : SymHole) : SymHole :=
  match h_bor, h with
  | .localHole x C, .localHole y C_r => if y = x then .localHole y (cbCtxAdapt v_new C C_r) else h
  | .anonHole u C, .anonHole w C_r => if w = u then .anonHole w (cbCtxAdapt v_new C C_r) else h
  | _, _ => h

private theorem cb_ctxAdapt_hole (v_new : SymVal) :
    ∀ C : SymValCtx, cbCtxAdapt v_new C .hole = .hole
  | .hole | .box _ | .borrowMut _ _ | .loanShr _ _
  | .tuple _ _ _ | .variant _ _ _ _ _ _ | .array _ _ _ _ | .slice _ _ _ _ => rfl

theorem cb_extTreeMap_erase_cons_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v : β} (hm : m[k]? = some v) :
    m.toList.Perm ((k, v) :: (m.erase k).toList) := by
  refine cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup m)
    (List.nodup_cons.mpr ⟨by simp [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some],
      cntExtTreeMap_toList_nodup (m.erase k)⟩) fun ⟨k', v'⟩ => ?_
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_cons,
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'; by_cases heq : k' = k
    · subst heq; rw [hm] at hk'; cases hk'; exact Or.inl rfl
    · exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm heq, hk'])
  · rintro (⟨rfl, rfl⟩ | hmem)
    · exact hm
    · split at hmem; { cases hmem }; { exact hmem }

theorem cb_extTreeMap_insert_some_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v_old : β} (v_new : β) (_hsome : m[k]? = some v_old) :
    (m.insert k v_new).toList.Perm ((k, v_new) :: (m.erase k).toList) := by
  refine cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup (m.insert k v_new))
    (List.nodup_cons.mpr ⟨by simp [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some],
      cntExtTreeMap_toList_nodup (m.erase k)⟩) fun ⟨k', v'⟩ => ?_
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
    List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'; by_cases heq : k = k'
    · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at hk'; exact Or.inl (hk' ▸ rfl)
    · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp only [hc, ↓reduceIte] at hk'; exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, heq, hk'])
  · rintro (⟨rfl, rfl⟩ | hmem)
    · simp [Std.ReflCmp.compare_self]
    · by_cases heq : k = k'
      · subst heq; simp at hmem
      · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
        simp only [hc, ↓reduceIte]; simp only [Std.LawfulEqCmp.compare_eq_iff_eq, heq, ↓reduceIte] at hmem; exact hmem

private theorem cb_list_set_append_cons {α : Type _} :
    ∀ (xs ys : List α) (v₁ v₂ : α),
      (xs ++ v₁ :: ys).set xs.length v₂ = xs ++ v₂ :: ys
  | [], _, _, _ => rfl
  | x :: xs, ys, v₁, v₂ => by
    simp only [List.cons_append, List.length_cons, List.set_cons_succ]
    exact congrArg (x :: ·) (cb_list_set_append_cons xs ys v₁ v₂)

theorem cb_list_append_set_lt {α : Type _} :
    ∀ (pre_r post_r pre : List α) (w v₁ v₂ : α) (post : List α),
      pre_r ++ w :: post_r = pre ++ v₁ :: post →
      pre_r.length < pre.length →
      pre_r ++ w :: (post_r.set (pre.length - pre_r.length - 1) v₂) = pre ++ v₂ :: post := by
  intro pre_r post_r pre
  induction pre generalizing pre_r post_r with
  | nil => intro _ _ _ _ _ hlt; simp at hlt
  | cons p ps ih =>
    intro w v₁ v₂ post heq hlt
    cases pre_r with
    | nil =>
      simp only [List.nil_append, List.length_nil, List.length_cons, List.cons_append] at heq hlt ⊢
      injection heq with hw htl; subst hw
      have hsub : ps.length + 1 - 0 - 1 = ps.length := by omega
      rw [hsub, htl]
      exact congrArg (w :: ·) (cb_list_set_append_cons ps post v₁ v₂)
    | cons r rs =>
      simp only [List.cons_append, List.length_cons] at heq hlt ⊢
      injection heq with hx htl; subst hx
      have hsub : (ps.length + 1) - (rs.length + 1) - 1 = ps.length - rs.length - 1 := by omega
      rw [hsub]
      exact congrArg (r :: ·) (ih rs post_r w v₁ v₂ post htl (by omega))

theorem cb_list_append_set_gt {α : Type _} :
    ∀ (pre_r post_r pre : List α) (w v₁ v₂ : α) (post : List α),
      pre_r ++ w :: post_r = pre ++ v₁ :: post →
      pre.length < pre_r.length →
      (pre_r.set pre.length v₂) ++ w :: post_r = pre ++ v₂ :: post
  | [], _, _, _, _, _, _, _, hlt => by simp at hlt
  | x :: pre_r, post_r, [], w, v₁, v₂, post, heq, _ => by
    simp only [List.nil_append, List.length_nil, List.cons_append, List.set_cons_zero] at heq ⊢
    injection heq with _ h2; exact congrArg (v₂ :: ·) h2
  | x :: pre_r, post_r, p :: pre, w, v₁, v₂, post, heq, hlt => by
    simp only [List.cons_append, List.length_cons, List.set_cons_succ] at heq hlt ⊢
    injection heq with hx htl; subst hx
    exact congrArg (x :: ·) (cb_list_append_set_gt pre_r post_r pre w v₁ v₂ post htl (by omega))

theorem cb_list_append_cons_eq_set {α : Type _} {pre_r post_r pre post : List α} {w v₁ : α}
    (heq : pre_r ++ w :: post_r = pre ++ v₁ :: post) (hlen : pre.length = pre_r.length) :
    pre_r = pre ∧ w = v₁ ∧ post_r = post := by
  induction pre generalizing pre_r with
  | nil =>
    cases pre_r with
    | nil => simp only [List.nil_append] at heq; injection heq with hw hp; exact ⟨rfl, hw, hp⟩
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases pre_r with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.cons_append, List.length_cons] at heq hlen
      injection heq with hpr htl
      obtain ⟨h1, h2, h3⟩ := ih htl (by omega)
      subst hpr h1 h2 h3; exact ⟨rfl, rfl, rfl⟩

private theorem cb_ctxAdapt_dichotomy (v_old v_new : SymVal) (hno : cbIsContainer v_old = false) :
    ∀ (C C_r : SymValCtx) (v_tgt : SymVal),
      C.plug v_old = C_r.plug v_tgt →
      ((cbCtxAdapt v_new C C_r).plug v_tgt = C.plug v_new ∧
        ∀ K : SymValCtx, cbCtxAdapt v_new C (C_r.comp K) = (cbCtxAdapt v_new C C_r).comp K) ∨
      (∃ C_tail : SymValCtx,
        C = C_r.comp C_tail ∧ v_tgt = C_tail.plug v_old ∧ cbCtxAdapt v_new C C_r = C_r)
  | .hole, C_r, v_tgt, heq => by
    cases C_r with
    | hole => exact Or.inr ⟨.hole, rfl, heq.symm, rfl⟩
    | _ => simp [SymValCtx.plug] at heq; rw [heq] at hno; cases hno
  | C, .hole, v_tgt, heq =>
    Or.inr ⟨C, rfl, heq.symm, by cases C <;> rfl⟩
  | .box C', .box C_r', v_tgt, heq => by
    simp only [SymValCtx.plug, SymVal.box.injEq] at heq
    rcases cb_ctxAdapt_dichotomy v_old v_new hno C' C_r' v_tgt heq with ⟨h1, h2⟩ | ⟨Ct, hc, hv, ha⟩
    · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
    · exact Or.inr ⟨Ct, by simp [hc, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
  | .borrowMut ℓ C', .borrowMut ℓ' C_r', v_tgt, heq => by
    simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq
    rcases heq with ⟨rfl, heq'⟩
    rcases cb_ctxAdapt_dichotomy v_old v_new hno C' C_r' v_tgt heq' with ⟨h1, h2⟩ | ⟨Ct, hc, hv, ha⟩
    · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
    · exact Or.inr ⟨Ct, by simp [hc, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
  | .loanShr ℓ C', .loanShr ℓ' C_r', v_tgt, heq => by
    simp only [SymValCtx.plug, SymVal.loanShr.injEq] at heq
    rcases heq with ⟨rfl, heq'⟩
    rcases cb_ctxAdapt_dichotomy v_old v_new hno C' C_r' v_tgt heq' with ⟨h1, h2⟩ | ⟨Ct, hc, hv, ha⟩
    · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
    · exact Or.inr ⟨Ct, by simp [hc, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
  | .tuple pre C' post, .tuple pre_r C_r' post_r, v_tgt, heq => by
    simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
    by_cases hlt1 : pre_r.length < pre.length
    · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
      simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.tuple.injEq]
      exact cb_list_append_set_lt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq.symm hlt1
    · by_cases hlt2 : pre.length < pre_r.length
      · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
        simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.tuple.injEq]
        exact cb_list_append_set_gt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq.symm hlt2
      · have hlen : pre.length = pre_r.length := by omega
        obtain ⟨rfl, hc, rfl⟩ := cb_list_append_cons_eq_set heq.symm hlen
        rcases cb_ctxAdapt_dichotomy v_old v_new hno C' C_r' v_tgt hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩
        · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
        · exact Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
  | .variant tid vid disc pre C' post, .variant tid' vid' disc' pre_r C_r' post_r, v_tgt, heq => by
    simp only [SymValCtx.plug, SymVal.variant.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, heq'⟩
    by_cases hlt1 : pre_r.length < pre.length
    · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
      simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.variant.injEq, true_and]
      exact cb_list_append_set_lt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt1
    · by_cases hlt2 : pre.length < pre_r.length
      · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
        simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.variant.injEq, true_and]
        exact cb_list_append_set_gt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt2
      · have hlen : pre.length = pre_r.length := by omega
        obtain ⟨rfl, hc, rfl⟩ := cb_list_append_cons_eq_set heq'.symm hlen
        rcases cb_ctxAdapt_dichotomy v_old v_new hno C' C_r' v_tgt hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩
        · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
        · exact Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
  | .array et pre C' post, .array et' pre_r C_r' post_r, v_tgt, heq => by
    simp only [SymValCtx.plug, SymVal.array.injEq] at heq
    rcases heq with ⟨rfl, heq'⟩
    by_cases hlt1 : pre_r.length < pre.length
    · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
      simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.array.injEq, true_and]
      exact cb_list_append_set_lt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt1
    · by_cases hlt2 : pre.length < pre_r.length
      · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
        simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.array.injEq, true_and]
        exact cb_list_append_set_gt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt2
      · have hlen : pre.length = pre_r.length := by omega
        obtain ⟨rfl, hc, rfl⟩ := cb_list_append_cons_eq_set heq'.symm hlen
        rcases cb_ctxAdapt_dichotomy v_old v_new hno C' C_r' v_tgt hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩
        · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
        · exact Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
  | .slice et pre C' post, .slice et' pre_r C_r' post_r, v_tgt, heq => by
    simp only [SymValCtx.plug, SymVal.slice.injEq] at heq
    rcases heq with ⟨rfl, heq'⟩
    by_cases hlt1 : pre_r.length < pre.length
    · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
      simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.slice.injEq, true_and]
      exact cb_list_append_set_lt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt1
    · by_cases hlt2 : pre.length < pre_r.length
      · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
        simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.slice.injEq, true_and]
        exact cb_list_append_set_gt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt2
      · have hlen : pre.length = pre_r.length := by omega
        obtain ⟨rfl, hc, rfl⟩ := cb_list_append_cons_eq_set heq'.symm hlen
        rcases cb_ctxAdapt_dichotomy v_old v_new hno C' C_r' v_tgt hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩
        · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
        · exact Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
  | .box _, .borrowMut _ _, _, heq | .box _, .loanShr _ _, _, heq
  | .box _, .tuple _ _ _, _, heq | .box _, .variant _ _ _ _ _ _, _, heq
  | .box _, .array _ _ _ _, _, heq | .box _, .slice _ _ _ _, _, heq
  | .borrowMut _ _, .box _, _, heq | .borrowMut _ _, .loanShr _ _, _, heq
  | .borrowMut _ _, .tuple _ _ _, _, heq | .borrowMut _ _, .variant _ _ _ _ _ _, _, heq
  | .borrowMut _ _, .array _ _ _ _, _, heq | .borrowMut _ _, .slice _ _ _ _, _, heq
  | .loanShr _ _, .box _, _, heq | .loanShr _ _, .borrowMut _ _, _, heq
  | .loanShr _ _, .tuple _ _ _, _, heq | .loanShr _ _, .variant _ _ _ _ _ _, _, heq
  | .loanShr _ _, .array _ _ _ _, _, heq | .loanShr _ _, .slice _ _ _ _, _, heq
  | .tuple _ _ _, .box _, _, heq | .tuple _ _ _, .borrowMut _ _, _, heq
  | .tuple _ _ _, .loanShr _ _, _, heq | .tuple _ _ _, .variant _ _ _ _ _ _, _, heq
  | .tuple _ _ _, .array _ _ _ _, _, heq | .tuple _ _ _, .slice _ _ _ _, _, heq
  | .variant _ _ _ _ _ _, .box _, _, heq | .variant _ _ _ _ _ _, .borrowMut _ _, _, heq
  | .variant _ _ _ _ _ _, .loanShr _ _, _, heq | .variant _ _ _ _ _ _, .tuple _ _ _, _, heq
  | .variant _ _ _ _ _ _, .array _ _ _ _, _, heq | .variant _ _ _ _ _ _, .slice _ _ _ _, _, heq
  | .array _ _ _ _, .box _, _, heq | .array _ _ _ _, .borrowMut _ _, _, heq
  | .array _ _ _ _, .loanShr _ _, _, heq | .array _ _ _ _, .tuple _ _ _, _, heq
  | .array _ _ _ _, .variant _ _ _ _ _ _, _, heq | .array _ _ _ _, .slice _ _ _ _, _, heq
  | .slice _ _ _ _, .box _, _, heq | .slice _ _ _ _, .borrowMut _ _, _, heq
  | .slice _ _ _ _, .loanShr _ _, _, heq | .slice _ _ _ _, .tuple _ _ _, _, heq
  | .slice _ _ _ _, .variant _ _ _ _ _ _, _, heq | .slice _ _ _ _, .array _ _ _ _, _, heq => by
    simp [SymValCtx.plug] at heq

theorem cb_symValCtxLLBC?_adapt (v_new : SymVal) :
    ∀ (C C_r : SymValCtx) (w : LLBCVal),
      symValCtxLLBC? (cbCtxAdapt v_new C C_r) w = symValCtxLLBC? C_r w
  | .hole, C_r, w => rfl
  | .box C', .box C_r', w => by
    cases w <;> simp only [cbCtxAdapt, symValCtxLLBC?]
    exact cb_symValCtxLLBC?_adapt v_new C' C_r' _
  | .borrowMut _ C', .borrowMut ℓ' C_r', w => by
    cases w <;> simp only [cbCtxAdapt, symValCtxLLBC?]
    exact cb_symValCtxLLBC?_adapt v_new C' C_r' _
  | .loanShr _ C', .loanShr ℓ' C_r', w => by
    cases w <;> simp only [cbCtxAdapt, symValCtxLLBC?]
    exact cb_symValCtxLLBC?_adapt v_new C' C_r' _
  | .tuple pre C' _, .tuple pre_r C_r' post_r, w => by
    cases w <;> simp only [cbCtxAdapt]
    all_goals
      by_cases h1 : pre_r.length < pre.length
      · simp [h1, symValCtxLLBC?]
      · by_cases h2 : pre.length < pre_r.length
        · simp [h1, h2, symValCtxLLBC?]
        · simp [h1, h2, symValCtxLLBC?]; try exact Option.bind_congr (fun a _ => cb_symValCtxLLBC?_adapt v_new C' C_r' a)
  | .variant _ _ _ pre C' _, .variant tid' vid' disc' pre_r C_r' post_r, w => by
    cases w <;> simp only [cbCtxAdapt]
    all_goals
      by_cases h1 : pre_r.length < pre.length
      · simp [h1, symValCtxLLBC?]
      · by_cases h2 : pre.length < pre_r.length
        · simp [h1, h2, symValCtxLLBC?]
        · simp [h1, h2, symValCtxLLBC?]
          try (split <;> first | exact Option.bind_congr (fun a _ => cb_symValCtxLLBC?_adapt v_new C' C_r' a) | rfl)
  | .array _ pre C' _, .array et' pre_r C_r' post_r, w => by
    cases w <;> simp only [cbCtxAdapt]
    all_goals
      by_cases h1 : pre_r.length < pre.length
      · simp [h1, symValCtxLLBC?]
      · by_cases h2 : pre.length < pre_r.length
        · simp [h1, h2, symValCtxLLBC?]
        · simp [h1, h2, symValCtxLLBC?]; try exact Option.bind_congr (fun a _ => cb_symValCtxLLBC?_adapt v_new C' C_r' a)
  | .slice _ pre C' _, .slice et' pre_r C_r' post_r, w => by
    cases w <;> simp only [cbCtxAdapt]
    all_goals
      by_cases h1 : pre_r.length < pre.length
      · simp [h1, symValCtxLLBC?]
      · by_cases h2 : pre.length < pre_r.length
        · simp [h1, h2, symValCtxLLBC?]
        · simp [h1, h2, symValCtxLLBC?]; try exact Option.bind_congr (fun a _ => cb_symValCtxLLBC?_adapt v_new C' C_r' a)
  | .box _, .hole, _ | .box _, .borrowMut _ _, _ | .box _, .loanShr _ _, _
  | .box _, .tuple _ _ _, _ | .box _, .variant _ _ _ _ _ _, _
  | .box _, .array _ _ _ _, _ | .box _, .slice _ _ _ _, _
  | .borrowMut _ _, .hole, _ | .borrowMut _ _, .box _, _ | .borrowMut _ _, .loanShr _ _, _
  | .borrowMut _ _, .tuple _ _ _, _ | .borrowMut _ _, .variant _ _ _ _ _ _, _
  | .borrowMut _ _, .array _ _ _ _, _ | .borrowMut _ _, .slice _ _ _ _, _
  | .loanShr _ _, .hole, _ | .loanShr _ _, .box _, _ | .loanShr _ _, .borrowMut _ _, _
  | .loanShr _ _, .tuple _ _ _, _ | .loanShr _ _, .variant _ _ _ _ _ _, _
  | .loanShr _ _, .array _ _ _ _, _ | .loanShr _ _, .slice _ _ _ _, _
  | .tuple _ _ _, .hole, _ | .tuple _ _ _, .box _, _ | .tuple _ _ _, .borrowMut _ _, _
  | .tuple _ _ _, .loanShr _ _, _ | .tuple _ _ _, .variant _ _ _ _ _ _, _
  | .tuple _ _ _, .array _ _ _ _, _ | .tuple _ _ _, .slice _ _ _ _, _
  | .variant _ _ _ _ _ _, .hole, _ | .variant _ _ _ _ _ _, .box _, _ | .variant _ _ _ _ _ _, .borrowMut _ _, _
  | .variant _ _ _ _ _ _, .loanShr _ _, _ | .variant _ _ _ _ _ _, .tuple _ _ _, _
  | .variant _ _ _ _ _ _, .array _ _ _ _, _ | .variant _ _ _ _ _ _, .slice _ _ _ _, _
  | .array _ _ _ _, .hole, _ | .array _ _ _ _, .box _, _ | .array _ _ _ _, .borrowMut _ _, _
  | .array _ _ _ _, .loanShr _ _, _ | .array _ _ _ _, .tuple _ _ _, _
  | .array _ _ _ _, .variant _ _ _ _ _ _, _ | .array _ _ _ _, .slice _ _ _ _, _
  | .slice _ _ _ _, .hole, _ | .slice _ _ _ _, .box _, _ | .slice _ _ _ _, .borrowMut _ _, _
  | .slice _ _ _ _, .loanShr _ _, _ | .slice _ _ _ _, .tuple _ _ _, _
  | .slice _ _ _ _, .variant _ _ _ _ _ _, _ | .slice _ _ _ _, .array _ _ _ _, _ => rfl

theorem cb_list_append_getElem?_eq_ne {α : Type _} (vs_pre vs_post : List α)
    (v₁ v₂ : α) {i : Nat} (hne : i ≠ vs_pre.length) :
    (vs_pre ++ v₂ :: vs_post)[i]? = (vs_pre ++ v₁ :: vs_post)[i]? := by
  by_cases hlt : i < vs_pre.length
  · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · have hgt : vs_pre.length < i := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hne.symm
    have hs₁ : vs_pre.length ≤ i := Nat.le_of_lt hgt
    rw [List.getElem?_append_right hs₁, List.getElem?_append_right hs₁]
    cases hi : i - vs_pre.length with
    | zero => omega
    | succ k => simp [List.getElem?_cons_succ]

theorem cb_getElem?_append_cons_zero {α : Type _} (pre post : List α) (x : α) :
    (pre ++ x :: post)[pre.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

theorem cb_ctxShape_llbc_adapt {krate : Crate}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal}
    {repl : LLBCVal → LLBCVal}
    (hsh : CbReplShape (krate := krate) C τ v_llbc τ_sub v_sub repl) :
    ∀ (C_r : SymValCtx) (v_old v_new v_tgt : SymVal) (w : LLBCVal),
      cbIsContainer v_old = false → C.plug v_old = C_r.plug v_tgt →
      symValCtxLLBC? C_r v_llbc = some w →
      ((∀ inner, v_tgt = .box inner → ∀ u,
          ∃ w', symValCtxLLBC? (cbCtxAdapt v_new C C_r) (repl u) = some w' ∧
            ∀ p_heap iv, w = .box p_heap iv → ∃ iv', w' = .box p_heap iv') ∧
       ((cbIsContainer v_tgt = false ∧ v_tgt ≠ v_old) →
          ∀ u, symValCtxLLBC? (cbCtxAdapt v_new C C_r) (repl u) = some w)) := by
  induction hsh with
  | hole _ _ =>
    intro C_r v_old v_new v_tgt w hno heq hll
    cases C_r with
    | hole =>
      refine ⟨fun _ hb => ?_, fun h => absurd heq.symm h.2⟩
      subst hb; simp only [SymValCtx.plug] at heq; rw [heq] at hno; cases hno
    | _ => simp [SymValCtx.plug] at heq; rw [heq] at hno; cases hno
  | pattern _ _ ih => exact ih
  | @tuple pre post C_i _ _ _ vs_pre v_mid vs_post _ _ repl_i _ _ hvs_pre _ _ ih =>
    intro C_r v_old v_new v_tgt w hno heq hll
    simp only [cb_symValCtxLLBC?_adapt]
    cases C_r with
    | hole =>
      simp only [SymValCtx.plug] at heq
      refine ⟨fun _ hb => (by subst hb; cases heq),
        fun h _ => (by subst heq; exact absurd h.1 (by simp [cbIsContainer]))⟩
    | tuple pre_r C_r' post_r =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
      simp only [symValCtxLLBC?] at hll ⊢
      by_cases hne : pre_r.length = pre.length
      · obtain ⟨_, hmid, _⟩ := cb_list_append_cons_eq_set heq.symm hne.symm
        have hlen_pre : pre_r.length = vs_pre.length := hne.trans hvs_pre.symm
        simp only [hlen_pre, cb_getElem?_append_cons_zero, Option.bind_some] at hll ⊢
        obtain ⟨hb, hd⟩ := ih C_r' v_old v_new v_tgt w hno hmid.symm hll
        exact ⟨fun inner hi u => by
          simpa [cb_symValCtxLLBC?_adapt] using hb inner hi u,
          fun hnd u => by simpa [cb_symValCtxLLBC?_adapt] using hd hnd u⟩
      · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
        refine ⟨fun _ _ u => ⟨w, ?_, fun _ _ h => ⟨_, h⟩⟩, fun _ u => ?_⟩ <;>
          · rw [cb_list_append_getElem?_eq_ne vs_pre vs_post v_mid (repl_i u) hne_vs]; exact hll
    | _ => simp [SymValCtx.plug] at heq
  | @struct _ _ _ _ _ pre post C_i _ _ _ vs_pre v_mid vs_post _ _ repl_i _ _ _ hvs_pre _ _ ih =>
    intro C_r v_old v_new v_tgt w hno heq hll
    simp only [cb_symValCtxLLBC?_adapt]
    cases C_r with
    | hole =>
      simp only [SymValCtx.plug] at heq
      refine ⟨fun _ hb => (by subst hb; cases heq),
        fun h _ => (by subst heq; exact absurd h.1 (by simp [cbIsContainer]))⟩
    | tuple pre_r C_r' post_r =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
      simp only [symValCtxLLBC?] at hll ⊢
      by_cases hne : pre_r.length = pre.length
      · obtain ⟨_, hmid, _⟩ := cb_list_append_cons_eq_set heq.symm hne.symm
        have hlen_pre : pre_r.length = vs_pre.length := hne.trans hvs_pre.symm
        simp only [hlen_pre, cb_getElem?_append_cons_zero, Option.bind_some] at hll ⊢
        obtain ⟨hb, hd⟩ := ih C_r' v_old v_new v_tgt w hno hmid.symm hll
        exact ⟨fun inner hi u => by
          simpa [cb_symValCtxLLBC?_adapt] using hb inner hi u,
          fun hnd u => by simpa [cb_symValCtxLLBC?_adapt] using hd hnd u⟩
      · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
        refine ⟨fun _ _ u => ⟨w, ?_, fun _ _ h => ⟨_, h⟩⟩, fun _ u => ?_⟩ <;>
          · rw [cb_list_append_getElem?_eq_ne vs_pre vs_post v_mid (repl_i u) hne_vs]; exact hll
    | _ => simp [SymValCtx.plug] at heq
  | @variant tyId vid disc _ _ _ _ pre post C_i _ _ _ vs_pre v_mid vs_post _ _ repl_i _ _ _ hvs_pre _ _ ih =>
    intro C_r v_old v_new v_tgt w hno heq hll
    simp only [cb_symValCtxLLBC?_adapt]
    cases C_r with
    | hole =>
      simp only [SymValCtx.plug] at heq
      refine ⟨fun _ hb => (by subst hb; cases heq),
        fun h _ => (by subst heq; exact absurd h.1 (by simp [cbIsContainer]))⟩
    | variant tid_r vid_r disc_r pre_r C_r' post_r =>
      simp only [SymValCtx.plug, SymVal.variant.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, heq'⟩
      simp only [symValCtxLLBC?, beq_self_eq_true, ↓reduceIte] at hll ⊢
      by_cases hne : pre_r.length = pre.length
      · obtain ⟨_, hmid, _⟩ := cb_list_append_cons_eq_set heq'.symm hne.symm
        have hlen_pre : pre_r.length = vs_pre.length := hne.trans hvs_pre.symm
        simp only [hlen_pre, cb_getElem?_append_cons_zero, Option.bind_some] at hll ⊢
        obtain ⟨hb, hd⟩ := ih C_r' v_old v_new v_tgt w hno hmid.symm hll
        exact ⟨fun inner hi u => by
          simpa [cb_symValCtxLLBC?_adapt] using hb inner hi u,
          fun hnd u => by simpa [cb_symValCtxLLBC?_adapt] using hd hnd u⟩
      · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
        refine ⟨fun _ _ u => ⟨w, ?_, fun _ _ h => ⟨_, h⟩⟩, fun _ u => ?_⟩ <;>
          · rw [cb_list_append_getElem?_eq_ne vs_pre vs_post v_mid (repl_i u) hne_vs]; exact hll
    | _ => simp [SymValCtx.plug] at heq
  | @array _ _ pre post C_i vs_pre v_mid vs_post _ _ repl_i hvs_pre _ _ ih =>
    intro C_r v_old v_new v_tgt w hno heq hll
    simp only [cb_symValCtxLLBC?_adapt]
    cases C_r with
    | hole =>
      simp only [SymValCtx.plug] at heq
      refine ⟨fun _ hb => (by subst hb; cases heq),
        fun h _ => (by subst heq; exact absurd h.1 (by simp [cbIsContainer]))⟩
    | array et_r pre_r C_r' post_r =>
      simp only [SymValCtx.plug, SymVal.array.injEq] at heq
      rcases heq with ⟨_, heq'⟩
      simp only [symValCtxLLBC?] at hll ⊢
      by_cases hne : pre_r.length = pre.length
      · obtain ⟨_, hmid, _⟩ := cb_list_append_cons_eq_set heq'.symm hne.symm
        have hlen_pre : pre_r.length = vs_pre.length := hne.trans hvs_pre.symm
        simp only [hlen_pre, cb_getElem?_append_cons_zero, Option.bind_some] at hll ⊢
        obtain ⟨hb, hd⟩ := ih C_r' v_old v_new v_tgt w hno hmid.symm hll
        exact ⟨fun inner hi u => by
          simpa [cb_symValCtxLLBC?_adapt] using hb inner hi u,
          fun hnd u => by simpa [cb_symValCtxLLBC?_adapt] using hd hnd u⟩
      · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
        refine ⟨fun _ _ u => ⟨w, ?_, fun _ _ h => ⟨_, h⟩⟩, fun _ u => ?_⟩ <;>
          · rw [cb_list_append_getElem?_eq_ne vs_pre vs_post v_mid (repl_i u) hne_vs]; exact hll
    | _ => simp [SymValCtx.plug] at heq
  | @slice _ _ pre post C_i vs_pre v_mid vs_post _ _ repl_i hvs_pre _ _ ih =>
    intro C_r v_old v_new v_tgt w hno heq hll
    simp only [cb_symValCtxLLBC?_adapt]
    cases C_r with
    | hole =>
      simp only [SymValCtx.plug] at heq
      refine ⟨fun _ hb => (by subst hb; cases heq),
        fun h _ => (by subst heq; exact absurd h.1 (by simp [cbIsContainer]))⟩
    | slice et_r pre_r C_r' post_r =>
      simp only [SymValCtx.plug, SymVal.slice.injEq] at heq
      rcases heq with ⟨_, heq'⟩
      simp only [symValCtxLLBC?] at hll ⊢
      by_cases hne : pre_r.length = pre.length
      · obtain ⟨_, hmid, _⟩ := cb_list_append_cons_eq_set heq'.symm hne.symm
        have hlen_pre : pre_r.length = vs_pre.length := hne.trans hvs_pre.symm
        simp only [hlen_pre, cb_getElem?_append_cons_zero, Option.bind_some] at hll ⊢
        obtain ⟨hb, hd⟩ := ih C_r' v_old v_new v_tgt w hno hmid.symm hll
        exact ⟨fun inner hi u => by
          simpa [cb_symValCtxLLBC?_adapt] using hb inner hi u,
          fun hnd u => by simpa [cb_symValCtxLLBC?_adapt] using hd hnd u⟩
      · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
        refine ⟨fun _ _ u => ⟨w, ?_, fun _ _ h => ⟨_, h⟩⟩, fun _ u => ?_⟩ <;>
          · rw [cb_list_append_getElem?_eq_ne vs_pre vs_post v_mid (repl_i u) hne_vs]; exact hll
    | _ => simp [SymValCtx.plug] at heq
  | sliceArray _ _ _ =>
    intro C_r v_old v_new v_tgt w hno heq hll
    cases C_r with
    | hole =>
      simp only [SymValCtx.plug] at heq
      refine ⟨fun _ hb => (by subst hb; cases heq),
        fun h _ => (by subst heq; exact absurd h.1 (by simp [cbIsContainer]))⟩
    | slice _ _ _ _ => simp [symValCtxLLBC?] at hll
    | _ => simp [SymValCtx.plug] at heq
  | @box C_i _ p_heap inner_v _ _ repl_i _ ih =>
    intro C_r v_old v_new v_tgt w hno heq hll
    simp only [cb_symValCtxLLBC?_adapt]
    cases C_r with
    | hole =>
      simp only [symValCtxLLBC?, Option.some.injEq] at hll; subst hll
      refine ⟨fun _ _ u => ⟨.box p_heap (repl_i u), rfl, fun _ _ hb => ?_⟩, fun h _ => ?_⟩
      · cases hb; exact ⟨repl_i u, rfl⟩
      · simp only [SymValCtx.plug] at heq; rw [← heq] at h; exact absurd h.1 (by simp [cbIsContainer])
    | box C_r' =>
      simp only [SymValCtx.plug, SymVal.box.injEq] at heq
      simp only [symValCtxLLBC?] at hll ⊢
      obtain ⟨hb, hd⟩ := ih C_r' v_old v_new v_tgt w hno heq hll
      exact ⟨fun inner hi u => by simpa [cb_symValCtxLLBC?_adapt] using hb inner hi u,
        fun hnd u => by simpa [cb_symValCtxLLBC?_adapt] using hd hnd u⟩
    | _ => simp [SymValCtx.plug] at heq
  | @borrowMut ℓ _ C_i _ _ v_in _ _ repl_i _ ih =>
    intro C_r v_old v_new v_tgt w hno heq hll
    simp only [cb_symValCtxLLBC?_adapt]
    cases C_r with
    | hole =>
      simp only [SymValCtx.plug] at heq
      refine ⟨fun _ hb => (by subst hb; cases heq),
        fun h _ => (by subst heq; exact absurd h.1 (by simp [cbIsContainer]))⟩
    | borrowMut ℓ' C_r' =>
      simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq
      rcases heq with ⟨_, heq'⟩
      simp only [symValCtxLLBC?] at hll ⊢
      obtain ⟨hb, hd⟩ := ih C_r' v_old v_new v_tgt w hno heq' hll
      exact ⟨fun inner hi u => by simpa [cb_symValCtxLLBC?_adapt] using hb inner hi u,
        fun hnd u => by simpa [cb_symValCtxLLBC?_adapt] using hd hnd u⟩
    | _ => simp [SymValCtx.plug] at heq

private theorem cb_boxDerefPtr_not_eq_old {bp : SymPlace} {it : SymTy} {v_old : SymVal}
    (hv : (∃ ℓ ty, v_old = .borrowShr ℓ ty) ∨
          (∃ ℓ ty, v_old = .borrowRes ℓ ty) ∨
          (∃ ty, v_old = .borrowFake ty)) :
    SymVal.boxDerefPtr bp it ≠ v_old := by
  rcases hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h

private theorem cb_old_is_not_container {v_old : SymVal}
    (hv : (∃ ℓ ty, v_old = .borrowShr ℓ ty) ∨
          (∃ ℓ ty, v_old = .borrowRes ℓ ty) ∨
          (∃ ty, v_old = .borrowFake ty)) :
    cbIsContainer v_old = false := by
  rcases hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem cb_ctxAdapt_comp_left (v_new : SymVal) :
    ∀ (C_r C_t K : SymValCtx),
      cbCtxAdapt v_new (C_r.comp C_t) (C_r.comp K) = C_r.comp (cbCtxAdapt v_new C_t K)
  | .hole, _, _ => rfl
  | .box C_r', C_t, K => by simp [SymValCtx.comp, cbCtxAdapt, cb_ctxAdapt_comp_left v_new C_r' C_t K]
  | .borrowMut ℓ C_r', C_t, K => by simp [SymValCtx.comp, cbCtxAdapt, cb_ctxAdapt_comp_left v_new C_r' C_t K]
  | .loanShr ℓ C_r', C_t, K => by simp [SymValCtx.comp, cbCtxAdapt, cb_ctxAdapt_comp_left v_new C_r' C_t K]
  | .tuple pre C_r' post, C_t, K => by
    simp [SymValCtx.comp, cbCtxAdapt, cb_ctxAdapt_comp_left v_new C_r' C_t K]
  | .variant tid vid disc pre C_r' post, C_t, K => by
    simp [SymValCtx.comp, cbCtxAdapt, cb_ctxAdapt_comp_left v_new C_r' C_t K]
  | .array et pre C_r' post, C_t, K => by
    simp [SymValCtx.comp, cbCtxAdapt, cb_ctxAdapt_comp_left v_new C_r' C_t K]
  | .slice et pre C_r' post, C_t, K => by
    simp [SymValCtx.comp, cbCtxAdapt, cb_ctxAdapt_comp_left v_new C_r' C_t K]

private theorem cb_holeAdapt_read? {Ω Ω' : SymState} {h_bor : SymHole} {v_old v_new : SymVal}
    (hno : cbIsContainer v_old = false)
    (hlook : h_bor.read? Ω = some v_old) (hupd : h_bor.write? Ω v_new = some Ω') :
    ∀ (h : SymHole) (v_tgt : SymVal), h.read? Ω = some v_tgt →
      ((cbHoleAdapt v_new h_bor h).read? Ω' = some v_tgt ∧
        ∀ K : SymValCtx, cbHoleAdapt v_new h_bor (h.comp K) = (cbHoleAdapt v_new h_bor h).comp K) ∨
      (∃ C_tail : SymValCtx,
        v_tgt = C_tail.plug v_old ∧
        (∀ K : SymValCtx, cbHoleAdapt v_new h_bor (h.comp K) = h.comp (cbCtxAdapt v_new C_tail K)) ∧
        h.read? Ω' = some (C_tail.plug v_new) ∧
        (h_bor.insideLoanShr = false → C_tail.insideLoanShr = false)) := by
  intro h v_tgt hr
  rcases cntWrite?_root_replace hlook hupd with
    ⟨x, v_root, hbx, hx, hroot, rfl⟩ | ⟨u, v_root, hbu, hu, hroot, rfl⟩
  · cases h with
    | anonHole u' C_r =>
      have hr' : (SymHole.anonHole u' C_r).read? (Ω.setLocal x (.live (h_bor.ctx.plug v_new))) = some v_tgt := hr
      have hca : ∀ K, cbHoleAdapt v_new h_bor (.anonHole u' K) = .anonHole u' K := fun K => by rw [hbx]; rfl
      exact Or.inl ⟨by rw [hca]; exact hr', fun K => by dsimp only [SymHole.comp]; rw [hca (C_r.comp K), hca C_r]⟩
    | localHole y C_r =>
      by_cases hyx : y = x
      · subst hyx
        simp only [SymHole.read?, hx, SymValCtx.extract?_eq_some_iff] at hr
        rw [hroot] at hr
        have hca : ∀ K, cbHoleAdapt v_new h_bor (.localHole y K) = .localHole y (cbCtxAdapt v_new h_bor.ctx K) :=
          fun K => by rw [hbx]; simp only [cbHoleAdapt, ↓reduceIte, SymHole.ctx]
        simp only [SymHole.comp, SymHole.read?, SymState.getLocal?_setLocal_self,
          SymValCtx.extract?_eq_some_iff, hca]
        rcases cb_ctxAdapt_dichotomy v_old v_new hno h_bor.ctx C_r v_tgt hr with ⟨h1, h2⟩ | ⟨Ct, hc, hv, _⟩
        · exact Or.inl ⟨h1.symm, fun K => congrArg (SymHole.localHole y) (h2 K)⟩
        · exact Or.inr ⟨Ct, hv, fun K => by
            have h1 := cb_ctxAdapt_comp_left v_new C_r Ct K
            rw [← hc] at h1; exact congrArg (SymHole.localHole y) h1,
            by rw [hc, SymValCtx.plug_comp], fun hns => by
              have hns' : h_bor.ctx.insideLoanShr = false := hns
              rw [hc, SymValCtx.insideLoanShr_comp, Bool.or_eq_false_iff] at hns'
              exact hns'.2⟩
      · have hr' : (SymHole.localHole y C_r).read? (Ω.setLocal x (.live (h_bor.ctx.plug v_new))) = some v_tgt := by
          simpa only [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] using hr
        have hca : ∀ K, cbHoleAdapt v_new h_bor (.localHole y K) = .localHole y K := fun K => by
          rw [hbx]; simp only [cbHoleAdapt, hyx, ↓reduceIte]
        exact Or.inl ⟨by rw [hca]; exact hr', fun K => by simp only [SymHole.comp, hca]⟩
  · cases h with
    | localHole y C_r =>
      have hr' : (SymHole.localHole y C_r).read? (Ω.setAnon u (h_bor.ctx.plug v_new)) = some v_tgt := hr
      have hca : ∀ K, cbHoleAdapt v_new h_bor (.localHole y K) = .localHole y K := fun K => by rw [hbu]; rfl
      exact Or.inl ⟨by rw [hca]; exact hr', fun K => by dsimp only [SymHole.comp]; rw [hca (C_r.comp K), hca C_r]⟩
    | anonHole w C_r =>
      by_cases hwu : w = u
      · subst hwu
        simp only [SymHole.read?, hu, SymValCtx.extract?_eq_some_iff] at hr
        rw [hroot] at hr
        have hca : ∀ K, cbHoleAdapt v_new h_bor (.anonHole w K) = .anonHole w (cbCtxAdapt v_new h_bor.ctx K) :=
          fun K => by rw [hbu]; simp only [cbHoleAdapt, ↓reduceIte, SymHole.ctx]
        simp only [SymHole.comp, SymHole.read?, SymState.getAnon?_setAnon_self,
          SymValCtx.extract?_eq_some_iff, hca]
        rcases cb_ctxAdapt_dichotomy v_old v_new hno h_bor.ctx C_r v_tgt hr with ⟨h1, h2⟩ | ⟨Ct, hc, hv, _⟩
        · exact Or.inl ⟨h1.symm, fun K => congrArg (SymHole.anonHole w) (h2 K)⟩
        · exact Or.inr ⟨Ct, hv, fun K => by
            have h1 := cb_ctxAdapt_comp_left v_new C_r Ct K
            rw [← hc] at h1; exact congrArg (SymHole.anonHole w) h1,
            by rw [hc, SymValCtx.plug_comp], fun hns => by
              have hns' : h_bor.ctx.insideLoanShr = false := hns
              rw [hc, SymValCtx.insideLoanShr_comp, Bool.or_eq_false_iff] at hns'
              exact hns'.2⟩
      · have hr' : (SymHole.anonHole w C_r).read? (Ω.setAnon u (h_bor.ctx.plug v_new)) = some v_tgt := by
          simpa only [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hwu)] using hr
        have hca : ∀ K, cbHoleAdapt v_new h_bor (.anonHole w K) = .anonHole w K := fun K => by
          rw [hbu]; simp only [cbHoleAdapt, hwu, ↓reduceIte]
        exact Or.inl ⟨by rw [hca]; exact hr', fun K => by simp only [SymHole.comp, hca]⟩

private theorem cb_resolvePlace_write_bot {Ω Ω' : SymState} {h_bor : SymHole} {v_old v_new : SymVal}
    (hno : cbIsContainer v_old = false)
    (hno_bdp : ∀ bp it, v_old ≠ .boxDerefPtr bp it)
    (hlook : h_bor.read? Ω = some v_old) (hupd : h_bor.write? Ω v_new = some Ω') :
    ∀ {bp : SymPlace} {hb : SymHole},
      ResolvePlace Ω bp hb → ResolvePlace Ω' bp (cbHoleAdapt v_new h_bor hb) := by
  intro bp hb hres
  induction hres with
  | @loc y _ hlook_y =>
    rcases cntWrite?_root_replace hlook hupd with ⟨x, _, hbx, hx, _, rfl⟩ | ⟨_, _, hbu, _, _, rfl⟩
    · rw [hbx]
      by_cases hyx : y = x
      · subst hyx
        have hce : cbHoleAdapt v_new (.localHole y h_bor.ctx) (.localHole y .hole) = .localHole y .hole := by
          cases hC : h_bor.ctx <;> simp [cbHoleAdapt, cbCtxAdapt]
        rw [hce]; exact ResolvePlace.loc (SymState.getLocal?_setLocal_self _ _ _)
      · simp only [cbHoleAdapt, hyx, ↓reduceIte]
        exact ResolvePlace.loc (by rwa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)])
    · rw [hbu]; exact ResolvePlace.loc hlook_y
  | @fieldTuple p h fid pre post f hp hread hfid ih =>
    rcases cb_holeAdapt_read? hno hlook hupd h (.tuple (pre ++ f :: post)) hread with
      ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr', _⟩
    · rw [hk]; exact ResolvePlace.fieldTuple ih hr' hfid
    · have ih' : ResolvePlace Ω' p h := by
        have hcomp := hk .hole; rw [SymHole.comp_hole, cb_ctxAdapt_hole, SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih
      rw [hk]
      cases Ct with
      | hole => dsimp only [SymValCtx.plug] at hv; rw [← hv] at hno; cases hno
      | tuple pre_c C_c post_c =>
        simp only [SymValCtx.plug, SymVal.tuple.injEq] at hv
        by_cases hlt1 : pre.length < pre_c.length
        · have heq := cb_list_append_set_lt pre post pre_c f (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt1
          dsimp only [SymValCtx.plug] at hr'; rw [← heq] at hr'
          simp only [cbCtxAdapt, hlt1, ↓reduceIte]
          exact ResolvePlace.fieldTuple ih' hr' hfid
        · by_cases hlt2 : pre_c.length < pre.length
          · have heq := cb_list_append_set_gt pre post pre_c f (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt2
            dsimp only [SymValCtx.plug] at hr'; rw [← heq] at hr'
            simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]
            exact ResolvePlace.fieldTuple ih' hr' (by simp [hfid])
          · have hlen : pre_c.length = pre.length := by omega
            obtain ⟨rfl, _, rfl⟩ := cb_list_append_cons_eq_set hv hlen
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte, cb_ctxAdapt_hole]
            exact ResolvePlace.fieldTuple ih' hr' hfid
      | _ => simp [SymValCtx.plug] at hv
  | @fieldVariant p h tyId vid disc fid pre post f hp hread hfid ih =>
    rcases cb_holeAdapt_read? hno hlook hupd h (.variant tyId vid disc (pre ++ f :: post)) hread with
      ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr', _⟩
    · rw [hk]; exact ResolvePlace.fieldVariant ih hr' hfid
    · have ih' : ResolvePlace Ω' p h := by
        have hcomp := hk .hole; rw [SymHole.comp_hole, cb_ctxAdapt_hole, SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih
      rw [hk]
      cases Ct with
      | hole => dsimp only [SymValCtx.plug] at hv; rw [← hv] at hno; cases hno
      | variant tid_c vid_c disc_c pre_c C_c post_c =>
        simp only [SymValCtx.plug, SymVal.variant.injEq] at hv
        rcases hv with ⟨rfl, rfl, rfl, hv⟩
        by_cases hlt1 : pre.length < pre_c.length
        · have heq := cb_list_append_set_lt pre post pre_c f (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt1
          dsimp only [SymValCtx.plug] at hr'; rw [← heq] at hr'
          simp only [cbCtxAdapt, hlt1, ↓reduceIte]
          exact ResolvePlace.fieldVariant ih' hr' hfid
        · by_cases hlt2 : pre_c.length < pre.length
          · have heq := cb_list_append_set_gt pre post pre_c f (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt2
            dsimp only [SymValCtx.plug] at hr'; rw [← heq] at hr'
            simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]
            exact ResolvePlace.fieldVariant ih' hr' (by simp [hfid])
          · have hlen : pre_c.length = pre.length := by omega
            obtain ⟨rfl, _, rfl⟩ := cb_list_append_cons_eq_set hv hlen
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte, cb_ctxAdapt_hole]
            exact ResolvePlace.fieldVariant ih' hr' hfid
      | _ => simp [SymValCtx.plug] at hv
  | @indexArray p h elemTy idx fromEnd pre post e hp hread hidx ih =>
    rcases cb_holeAdapt_read? hno hlook hupd h (.array elemTy (pre ++ e :: post)) hread with
      ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr', _⟩
    · rw [hk]; exact ResolvePlace.indexArray ih hr' hidx
    · have ih' : ResolvePlace Ω' p h := by
        have hcomp := hk .hole; rw [SymHole.comp_hole, cb_ctxAdapt_hole, SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih
      rw [hk]
      cases Ct with
      | hole => dsimp only [SymValCtx.plug] at hv; rw [← hv] at hno; cases hno
      | array et_c pre_c C_c post_c =>
        simp only [SymValCtx.plug, SymVal.array.injEq] at hv
        rcases hv with ⟨rfl, hv⟩
        by_cases hlt1 : pre.length < pre_c.length
        · have heq := cb_list_append_set_lt pre post pre_c e (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt1
          dsimp only [SymValCtx.plug] at hr'; rw [← heq] at hr'
          simp only [cbCtxAdapt, hlt1, ↓reduceIte]
          exact ResolvePlace.indexArray ih' hr' (by simpa [List.length_set] using hidx)
        · by_cases hlt2 : pre_c.length < pre.length
          · have heq := cb_list_append_set_gt pre post pre_c e (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt2
            dsimp only [SymValCtx.plug] at hr'; rw [← heq] at hr'
            simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]
            exact ResolvePlace.indexArray ih' hr' (by simpa [List.length_set] using hidx)
          · have hlen : pre_c.length = pre.length := by omega
            obtain ⟨rfl, _, rfl⟩ := cb_list_append_cons_eq_set hv hlen
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte, cb_ctxAdapt_hole]
            exact ResolvePlace.indexArray ih' hr' hidx
      | _ => simp [SymValCtx.plug] at hv
  | @indexSlice p h elemTy idx fromEnd pre post e hp hread hidx ih =>
    rcases cb_holeAdapt_read? hno hlook hupd h (.slice elemTy (pre ++ e :: post)) hread with
      ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr', _⟩
    · rw [hk]; exact ResolvePlace.indexSlice ih hr' hidx
    · have ih' : ResolvePlace Ω' p h := by
        have hcomp := hk .hole; rw [SymHole.comp_hole, cb_ctxAdapt_hole, SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih
      rw [hk]
      cases Ct with
      | hole => dsimp only [SymValCtx.plug] at hv; rw [← hv] at hno; cases hno
      | slice et_c pre_c C_c post_c =>
        simp only [SymValCtx.plug, SymVal.slice.injEq] at hv
        rcases hv with ⟨rfl, hv⟩
        by_cases hlt1 : pre.length < pre_c.length
        · have heq := cb_list_append_set_lt pre post pre_c e (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt1
          dsimp only [SymValCtx.plug] at hr'; rw [← heq] at hr'
          simp only [cbCtxAdapt, hlt1, ↓reduceIte]
          exact ResolvePlace.indexSlice ih' hr' (by simpa [List.length_set] using hidx)
        · by_cases hlt2 : pre_c.length < pre.length
          · have heq := cb_list_append_set_gt pre post pre_c e (C_c.plug v_old) (C_c.plug v_new) post_c hv hlt2
            dsimp only [SymValCtx.plug] at hr'; rw [← heq] at hr'
            simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]
            exact ResolvePlace.indexSlice ih' hr' (by simpa [List.length_set] using hidx)
          · have hlen : pre_c.length = pre.length := by omega
            obtain ⟨rfl, _, rfl⟩ := cb_list_append_cons_eq_set hv hlen
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte, cb_ctxAdapt_hole]
            exact ResolvePlace.indexSlice ih' hr' hidx
      | _ => simp [SymValCtx.plug] at hv
  | @derefMut p h ℓ inner hp hread ih =>
    rcases cb_holeAdapt_read? hno hlook hupd h (.borrowMut ℓ inner) hread with
      ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr', _⟩
    · rw [hk]; exact ResolvePlace.derefMut ih hr'
    · have ih' : ResolvePlace Ω' p h := by
        have hcomp := hk .hole; rw [SymHole.comp_hole, cb_ctxAdapt_hole, SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih
      rw [hk]
      cases Ct with
      | hole => dsimp only [SymValCtx.plug] at hv; rw [← hv] at hno; cases hno
      | borrowMut ℓ' C_c =>
        simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hv; rcases hv with ⟨rfl, _⟩
        simp only [cbCtxAdapt, cb_ctxAdapt_hole]; exact ResolvePlace.derefMut ih' hr'
      | _ => simp [SymValCtx.plug] at hv
  | @derefBox p h inner hp hread ih =>
    rcases cb_holeAdapt_read? hno hlook hupd h (.box inner) hread with
      ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr', _⟩
    · rw [hk]; exact ResolvePlace.derefBox ih hr'
    · have ih' : ResolvePlace Ω' p h := by
        have hcomp := hk .hole; rw [SymHole.comp_hole, cb_ctxAdapt_hole, SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih
      rw [hk]
      cases Ct with
      | hole => dsimp only [SymValCtx.plug] at hv; rw [← hv] at hno; cases hno
      | box C_c =>
        simp only [SymValCtx.plug, SymVal.box.injEq] at hv
        simp only [cbCtxAdapt, cb_ctxAdapt_hole]; exact ResolvePlace.derefBox ih' hr'
      | _ => simp [SymValCtx.plug] at hv
  | @derefBoxPtr p boxPlace h h_box innerTy inner hp hread hbox hreadBox ihp ihBox =>
    have hread' : (cbHoleAdapt v_new h_bor h).read? Ω' = some (.boxDerefPtr boxPlace innerTy) := by
      rcases cb_holeAdapt_read? hno hlook hupd h (.boxDerefPtr boxPlace innerTy) hread with
        ⟨hr', _⟩ | ⟨Ct, hv, _, _, _⟩
      · exact hr'
      · cases Ct with
        | hole => exact absurd hv.symm (hno_bdp boxPlace innerTy)
        | _ => simp [SymValCtx.plug] at hv
    rcases cb_holeAdapt_read? hno hlook hupd h_box (.box inner) hreadBox with
      ⟨hr_b, hk_b⟩ | ⟨Ct, hv_b, hk_b, hr_b, _⟩
    · rw [hk_b]; exact ResolvePlace.derefBoxPtr ihp hread' ihBox hr_b
    · have ihBox' : ResolvePlace Ω' boxPlace h_box := by
        have hcomp := hk_b .hole; rw [SymHole.comp_hole, cb_ctxAdapt_hole, SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ihBox
      rw [hk_b]
      cases Ct with
      | hole => dsimp only [SymValCtx.plug] at hv_b; rw [← hv_b] at hno; cases hno
      | box C_c =>
        simp only [SymValCtx.plug, SymVal.box.injEq] at hv_b
        simp only [cbCtxAdapt, cb_ctxAdapt_hole]
        exact ResolvePlace.derefBoxPtr ihp hread' ihBox' hr_b
      | _ => simp [SymValCtx.plug] at hv_b

theorem cb_holeLLBCVal?_local_ne {llbcLoc : LocalId → LLBCVal} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {x : LocalId} {v_new : LLBCVal} {h : SymHole} (hne : ∀ C, h ≠ .localHole x C) :
    holeLLBCVal? (fun y => if y = x then v_new else llbcLoc y) llbcAnon h =
      holeLLBCVal? llbcLoc llbcAnon h := by
  cases h with
  | localHole y C => simp [holeLLBCVal?, show y ≠ x from fun heq => hne C (heq ▸ rfl)]
  | anonHole _ _ => rfl

theorem cb_holeLLBCVal?_anon_ne {llbcLoc : LocalId → LLBCVal} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {u : LLBC.Unnamed} {v_new : LLBCVal} {h : SymHole} (hne : ∀ C, h ≠ .anonHole u C) :
    holeLLBCVal? llbcLoc (fun w => if w = u then v_new else llbcAnon w) h =
      holeLLBCVal? llbcLoc llbcAnon h := by
  cases h with
  | localHole _ _ => rfl
  | anonHole w C => simp [holeLLBCVal?, show w ≠ u from fun heq => hne C (heq ▸ rfl)]

/-- Full `BoxDerefPtrCoherence` preservation across `h_bor.write? Ω (.bot ty_bot) = some Ω'`
    coupled with either:
    - `.localHole x C` with `CbReplShape` on `(llbcLoc x)` (`llbcLoc' x := repl v_sub'`),
    - `.anonHole u C` with `CbReplShape` on `(llbcAnon u)` (`llbcAnon' u := repl v_sub'`), or
    - `.anonHole u .hole` clearing `(llbcAnon' u := .bot)`. -/
theorem cb_boxDerefPtrCoherence_of_hole_write_bot
    (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId)
    {llbcLoc : LocalId → LLBCVal} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {Ω Ω' : SymState} {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hv_old : (∃ ℓ ty, v_old = .borrowShr ℓ ty) ∨
              (∃ ℓ ty, v_old = .borrowRes ℓ ty) ∨
              (∃ ty, v_old = .borrowFake ty))
    (hlook : h_bor.read? Ω = some v_old)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal)
    (hll_spec :
      (∃ (x : LocalId) (C : SymValCtx) (τ : SymTy) (τ_sub : SymTy) (v_sub : LLBCVal)
          (repl : LLBCVal → LLBCVal) (u : LLBCVal),
        h_bor = .localHole x C ∧
        CbReplShape (krate := env.krate) C τ (llbcLoc x) τ_sub v_sub repl ∧
        llbcLoc' = (fun y => if y = x then repl u else llbcLoc y) ∧
        llbcAnon' = llbcAnon) ∨
      (∃ (u_id : LLBC.Unnamed) (C : SymValCtx) (τ : SymTy) (τ_sub : SymTy) (v_sub : LLBCVal)
          (repl : LLBCVal → LLBCVal) (u : LLBCVal),
        h_bor = .anonHole u_id C ∧
        CbReplShape (krate := env.krate) C τ (llbcAnon u_id) τ_sub v_sub repl ∧
        llbcLoc' = llbcLoc ∧
        llbcAnon' = (fun w => if w = u_id then repl u else llbcAnon w)) ∨
      (∃ (u_id : LLBC.Unnamed),
        h_bor = .anonHole u_id .hole ∧
        llbcLoc' = llbcLoc ∧
        llbcAnon' = (fun w => if w = u_id then .bot else llbcAnon w))) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc' llbcAnon' Ω' := by
  have hno := cb_old_is_not_container hv_old
  have hno_bdp : ∀ bp it, v_old ≠ .boxDerefPtr bp it := fun bp it h => cb_boxDerefPtr_not_eq_old hv_old h.symm
  have hbot_nobox : boxDerefPtrPlacesInVal (.bot ty_bot) = [] := by simp [boxDerefPtrPlacesInVal]
  have hsub : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces, bp ∈ Ω.allBoxDerefPtrPlaces := fun bp hm => by
    rcases allBoxDerefPtrPlaces_write?_sub hupd bp hm with hw | hold
    · rw [hbot_nobox] at hw; cases hw
    · exact hold
  have h_alive_box : ∀ {bp hb inner},
      ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) →
      ∃ inner', ResolvePlace Ω' bp (cbHoleAdapt (.bot ty_bot) h_bor hb) ∧
        (cbHoleAdapt (.bot ty_bot) h_bor hb).read? Ω' = some (.box inner') := by
    intro bp hb inner hres hread
    rcases cb_holeAdapt_read? hno hlook hupd hb (.box inner) hread with ⟨hr', _⟩ | ⟨Ct, hv, ha, hr', _⟩
    · exact ⟨inner, cb_resolvePlace_write_bot hno hno_bdp hlook hupd hres, hr'⟩
    · cases Ct with
      | hole => dsimp only [SymValCtx.plug] at hv; rw [← hv] at hno; cases hno
      | box C_i => exact ⟨C_i.plug (.bot ty_bot), cb_resolvePlace_write_bot hno hno_bdp hlook hupd hres, by
          rw [← SymHole.comp_hole hb, ha .hole, cb_ctxAdapt_hole, SymHole.comp_hole]; exact hr'⟩
      | _ => simp [SymValCtx.plug] at hv
  have hbot_nc : cbIsContainer (.bot ty_bot) = false := rfl
  have hrev_read : ∀ (h_src : SymHole) (bp : SymPlace) (it : SymTy),
      h_src.read? Ω' = some (.boxDerefPtr bp it) →
      (cbHoleAdapt v_old h_bor h_src).read? Ω = some (.boxDerefPtr bp it) ∧
      (∀ C_r u_id, h_bor = .anonHole u_id C_r → ∀ C_s, h_src = .anonHole u_id C_s →
        C_r.plug (.bot ty_bot) = C_s.plug (.boxDerefPtr bp it)) := by
    intro h_src bp it hr'
    rcases cntWrite?_root_replace hlook hupd with
      ⟨x, v_r, hbx, hx, hroot, rfl⟩ | ⟨u, v_r, hbu, hu, hroot, rfl⟩
    · refine ⟨?_, fun _ _ hb => by rw [hb] at hbx; cases hbx⟩
      cases h_src with
      | anonHole _ _ => rw [hbx]; exact hr'
      | localHole y C_s =>
        rw [hbx]
        by_cases hyx : y = x
        · subst hyx
          simp only [SymHole.read?, SymState.getLocal?_setLocal_self, SymValCtx.extract?_eq_some_iff] at hr'
          simp only [cbHoleAdapt, ↓reduceIte, SymHole.read?, hx, SymValCtx.extract?_eq_some_iff]
          rw [hroot]
          rcases cb_ctxAdapt_dichotomy (.bot ty_bot) v_old hbot_nc h_bor.ctx C_s (.boxDerefPtr bp it) hr' with
            ⟨h1, _⟩ | ⟨Ct, _, hv, _⟩
          · exact h1.symm
          · cases Ct with | hole => cases hv | _ => simp [SymValCtx.plug] at hv
        · simp only [cbHoleAdapt, hyx, ↓reduceIte, SymHole.read?,
            SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr' ⊢; exact hr'
    · refine ⟨?_, fun C_r u_id hb C_s hs => ?_⟩
      · cases h_src with
        | localHole _ _ => rw [hbu]; exact hr'
        | anonHole w C_s =>
          rw [hbu]
          by_cases hwu : w = u
          · subst hwu
            simp only [SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr'
            simp only [cbHoleAdapt, ↓reduceIte, SymHole.read?, hu, SymValCtx.extract?_eq_some_iff]
            rw [hroot]
            rcases cb_ctxAdapt_dichotomy (.bot ty_bot) v_old hbot_nc h_bor.ctx C_s (.boxDerefPtr bp it) hr' with
              ⟨h1, _⟩ | ⟨Ct, _, hv, _⟩
            · exact h1.symm
            · cases Ct with | hole => cases hv | _ => simp [SymValCtx.plug] at hv
          · simp only [cbHoleAdapt, hwu, ↓reduceIte, SymHole.read?,
              SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hwu)] at hr' ⊢; exact hr'
      · subst hb; injection hbu with huu _; subst huu
        subst hs; simp only [SymHole.read?, SymState.getAnon?_setAnon_self,
          SymValCtx.extract?_eq_some_iff] at hr'; exact hr'
  have hraw_pres : ∀ (bp : SymPlace) (p_heap : MrPlace) (h_src : SymHole) (it : SymTy),
      h_src.read? Ω' = some (.boxDerefPtr bp it) →
      (∀ hs it', hs.read? Ω = some (.boxDerefPtr bp it') →
        holeLLBCVal? llbcLoc llbcAnon hs = some (.rawPtr p_heap.ptr)) →
      holeLLBCVal? llbcLoc' llbcAnon' h_src = some (.rawPtr p_heap.ptr) := by
    intro bp p_heap h_src it hr' hraw
    obtain ⟨hread_src, h_an⟩ := hrev_read h_src bp it hr'
    have hll_raw := hraw (cbHoleAdapt v_old h_bor h_src) it hread_src
    rcases hll_spec with
      ⟨x, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ |
      ⟨u_id, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ |
      ⟨u_id, rfl, rfl, rfl⟩
    · cases h_src with
      | anonHole _ _ => exact hll_raw
      | localHole y C_s =>
        by_cases hyx : y = x
        · subst hyx
          have heq_plug' : C.plug (.bot ty_bot) = C_s.plug (.boxDerefPtr bp it) := by
            rcases cntWrite?_root_replace hlook hupd with ⟨_, _, hbx, _, _, rfl⟩ | ⟨_, _, hbu, _, _, _⟩
            · cases hbx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self,
                SymValCtx.extract?_eq_some_iff] at hr'; exact hr'
            · cases hbu
          have heq_plug : C.plug v_old = (cbCtxAdapt v_old C C_s).plug (.boxDerefPtr bp it) := by
            rcases cb_ctxAdapt_dichotomy (.bot ty_bot) v_old hbot_nc C C_s (.boxDerefPtr bp it) heq_plug' with
              ⟨h1, _⟩ | ⟨Ct, _, hv, _⟩
            · exact h1.symm
            · cases Ct with | hole => cases hv | _ => simp [SymValCtx.plug] at hv
          simp only [cbHoleAdapt, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢
          have hll_src := (cb_ctxShape_llbc_adapt hsh (cbCtxAdapt v_old C C_s) v_old (.bot ty_bot)
            (.boxDerefPtr bp it) (.rawPtr p_heap.ptr) hno heq_plug hll_raw).2
            ⟨rfl, cb_boxDerefPtr_not_eq_old hv_old⟩ u_val
          rw [cb_symValCtxLLBC?_adapt, cb_symValCtxLLBC?_adapt] at hll_src; exact hll_src
        · simp only [cbHoleAdapt, hyx, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢; exact hll_raw
    · cases h_src with
      | localHole _ _ => exact hll_raw
      | anonHole w C_s =>
        by_cases hwu : w = u_id
        · subst hwu
          have heq_plug' := h_an C w rfl C_s rfl
          have heq_plug : C.plug v_old = (cbCtxAdapt v_old C C_s).plug (.boxDerefPtr bp it) := by
            rcases cb_ctxAdapt_dichotomy (.bot ty_bot) v_old hbot_nc C C_s (.boxDerefPtr bp it) heq_plug' with
              ⟨h1, _⟩ | ⟨Ct, _, hv, _⟩
            · exact h1.symm
            · cases Ct with | hole => cases hv | _ => simp [SymValCtx.plug] at hv
          simp only [cbHoleAdapt, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢
          have hll_src := (cb_ctxShape_llbc_adapt hsh (cbCtxAdapt v_old C C_s) v_old (.bot ty_bot)
            (.boxDerefPtr bp it) (.rawPtr p_heap.ptr) hno heq_plug hll_raw).2
            ⟨rfl, cb_boxDerefPtr_not_eq_old hv_old⟩ u_val
          rw [cb_symValCtxLLBC?_adapt, cb_symValCtxLLBC?_adapt] at hll_src; exact hll_src
        · simp only [cbHoleAdapt, hwu, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢; exact hll_raw
    · cases h_src with
      | localHole _ _ => exact hll_raw
      | anonHole w C_s =>
        by_cases hwu : w = u_id
        · subst hwu; have heq_plug' := h_an .hole w rfl C_s rfl
          cases C_s with | hole => cases heq_plug' | _ => simp [SymValCtx.plug] at heq_plug'
        · simp only [cbHoleAdapt, hwu, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢; exact hll_raw
  have hbig_intro : ∀ {α : Type _} {P : IProp GF} [Persistent (PROP := IProp GF) P]
      {Φ : α → IProp GF} [∀ a, Persistent (PROP := IProp GF) (Φ a)] (l : List α),
      (∀ a ∈ l, P ⊢@{IProp GF} Φ a) → P ⊢@{IProp GF} ([∗list] a ∈ l, Φ a) := by
    intro α P _ Φ _ l h; induction l with
    | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons a l ih =>
      iintro #HP; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr; · { iapply (h a (.head _)); iexact HP }; · { iapply (ih fun b hb => h b (.tail _ hb)); iexact HP }
  unfold BoxDerefPtrCoherence
  iintro ⟨%halive, #Hlist⟩
  have halive' : Ω'.boxDerefPtrsAlive := fun bp hm =>
    let ⟨hb, inner, hres, hread⟩ := halive bp (hsub bp hm)
    let ⟨_, hres', hread'⟩ := h_alive_box hres hread
    ⟨cbHoleAdapt (.bot ty_bot) h_bor hb, _, hres', hread'⟩
  isplitr; · ipureintro; exact halive'
  iapply (hbig_intro Ω'.allBoxDerefPtrPlaces fun bp hm' => ?_) $$ Hlist
  have hm := hsub bp hm'
  iintro #HL
  icases (BigSepL.bigSepL_mem (PROP := IProp GF) hm) $$ HL with #Hbp
  unfold BoxDerefPtrTargetCoh
  icases Hbp with ⟨%hb, %inner, %p_heap, %inner_v, %⟨hres, hread, hll_hb, hraw⟩, #Hbak⟩
  obtain ⟨inner', hres', hread'⟩ := h_alive_box hres hread
  have hbak' : boxTargetBak env fr localPty? Ω hb ⊢@{IProp GF}
      boxTargetBak env fr localPty? Ω' (cbHoleAdapt (.bot ty_bot) h_bor hb) := by
    have hloc := hres.isLocal
    cases hb with
    | anonHole _ _ => simp [SymHole.isLocal] at hloc
    | localHole y C_r =>
      cases h_bor with
      | anonHole _ _ => exact .rfl
      | localHole x C => by_cases hyx : y = x <;> simp [cbHoleAdapt, hyx, boxTargetBak] <;> exact .rfl
  have hll_hb' : ∃ inner_v', holeLLBCVal? llbcLoc' llbcAnon' (cbHoleAdapt (.bot ty_bot) h_bor hb) =
      some (.box p_heap inner_v') := by
    have hloc := hres.isLocal
    rcases hll_spec with
      ⟨x, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ |
      ⟨u_id, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ |
      ⟨u_id, rfl, rfl, rfl⟩
    · cases hb with
      | anonHole _ _ => simp [SymHole.isLocal] at hloc
      | localHole y C_r =>
        by_cases hyx : y = x
        · subst hyx
          have heq_plug : C.plug v_old = C_r.plug (.box inner) := by
            rcases cntWrite?_root_replace hlook hupd with ⟨_, _, hbx, hx, hroot, rfl⟩ | ⟨_, _, hbu, _, _, _⟩
            · cases hbx; simp only [SymHole.read?, hx, SymValCtx.extract?_eq_some_iff] at hread
              rw [hroot] at hread; exact hread
            · cases hbu
          simp only [cbHoleAdapt, ↓reduceIte, holeLLBCVal?] at hll_hb ⊢
          obtain ⟨w', hw', hbox_w'⟩ := (cb_ctxShape_llbc_adapt hsh C_r v_old (.bot ty_bot)
            (.box inner) (.box p_heap inner_v) hno heq_plug hll_hb).1 inner rfl u_val
          obtain ⟨iv', rfl⟩ := hbox_w' p_heap inner_v rfl
          exact ⟨iv', hw'⟩
        · simp only [cbHoleAdapt, hyx, ↓reduceIte, holeLLBCVal?] at hll_hb ⊢; exact ⟨inner_v, hll_hb⟩
    · cases hb with
      | anonHole _ _ => simp [SymHole.isLocal] at hloc
      | localHole y C_r => exact ⟨inner_v, hll_hb⟩
    · cases hb with
      | anonHole _ _ => simp [SymHole.isLocal] at hloc
      | localHole y C_r => exact ⟨inner_v, hll_hb⟩
  obtain ⟨inner_v', hll_hb_eq⟩ := hll_hb'
  iexists cbHoleAdapt (.bot ty_bot) h_bor hb, inner', p_heap, inner_v'
  isplitr
  · ipureintro; exact ⟨hres', hread', hll_hb_eq, fun h_src it hr' => hraw_pres bp p_heap h_src it hr' hraw⟩
  · iapply hbak'; iexact Hbak

end BoxDerefPtrHoleWrite


/-! ## Section 2: `AnonMutPayloads`, Mode-A Focusing, `ownPlace` Weakening, Deposit & Repack, and `#4`/`#5`/`#6` -/

section HoleFocusAndWeakening

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem cb_anonValMutPayloads_pres_eval
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId)
    (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω Ω' : SymState} (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some v_old) (hns : h_bor.insideLoanShr = false)
    (hv_nol : v_old.hasLoans = false) (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal) :
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin v τ v_llbc := by
  have hbot_nol : (SymVal.bot ty_bot).hasLoans = false := by simp [SymVal.hasLoans]
  have hstat : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hupd
  exact AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig τ v_llbc
    (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
    (fun w τ_in a_in _ _ _ hev => cb_evalSymVal_congr_loanShr_pres
      (cb_findLoanShr_preserves_snap_of_noLoans_write hns hlook hv_nol hbot_nol hupd)
      (fun ℓ _ _ hs => by simpa [SymState.getStaticLoan?, hstat] using hs)
      (fun _ _ _ h => h) (fun _ _ _ h => h) hev)
    (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ _ => .rfl)

private theorem cb_anonValMutPayloads_strip_pat
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId)
    (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    (v : SymVal) (base : SymTy) (pat : TypePattern) (v_llbc : LLBCVal) :
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
        v (.pattern base pat) v_llbc =
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
        v base v_llbc := by
  rw [AnonValMutPayloads.eq_def]

private theorem cb_anonValMutPayloadsList_tail
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId)
    (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω Ω' : SymState} (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some v_old) (hns : h_bor.insideLoanShr = false)
    (hv_nol : v_old.hasLoans = false) (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω') :
    ∀ (post : List SymVal) (τ_post : List SymTy) (vs_post : List LLBCVal),
      AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin post τ_post vs_post ⊢@{IProp GF}
        AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin post τ_post vs_post
  | [], _, _ => by rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
  | _ :: _, [], _ => by rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
  | p :: ps, tp :: tps, vs_post => by
    rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
    iintro ⟨Hp, Hps⟩
    isplitl [Hp]; · { iapply (cb_anonValMutPayloads_pres_eval env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin hlook hns hv_nol hupd p tp _); iexact Hp }
    iapply (cb_anonValMutPayloadsList_tail env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin hlook hns hv_nol hupd ps tps vs_post.tail); iexact Hps

private theorem cb_anonValMutPayloadsList_step
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId)
    (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω Ω' : SymState} (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some v_old) (hns : h_bor.insideLoanShr = false)
    (hv_nol : v_old.hasLoans = false) (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω') :
    ∀ (pre post : List SymVal) (m₁ m₂ : SymVal) (τ_pre : List SymTy) (τ_mid : SymTy) (τ_post : List SymTy)
      (vs_pre : List LLBCVal) (v_mid v_mid' : LLBCVal) (vs_post : List LLBCVal),
      τ_pre.length = pre.length → vs_pre.length = pre.length →
      (AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin m₁ τ_mid v_mid ⊢@{IProp GF}
       AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin m₂ τ_mid v_mid') →
      AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
          (pre ++ m₁ :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post) ⊢@{IProp GF}
        AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin
          (pre ++ m₂ :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid' :: vs_post)
  | [], post, m₁, m₂, [], τ_mid, τ_post, [], v_mid, v_mid', vs_post, _, _, hmid => by
    simp only [List.nil_append]
    rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
    dsimp only [List.headD, List.tail]
    iintro ⟨Hm, Htail⟩
    isplitl [Hm]; · { iapply hmid; iexact Hm }
    iapply (cb_anonValMutPayloadsList_tail env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin hlook hns hv_nol hupd post τ_post vs_post); iexact Htail
  | p :: pre, post, m₁, m₂, tp :: τ_pre, τ_mid, τ_post, vp :: vs_pre, v_mid, v_mid', vs_post, hτ, hvs, hmid => by
    simp only [List.cons_append]
    rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
    dsimp only [List.headD, List.tail]
    iintro ⟨Hp, Htail⟩
    isplitl [Hp]
    · iapply (cb_anonValMutPayloads_pres_eval env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin hlook hns hv_nol hupd p tp vp); iexact Hp
    · iapply (cb_anonValMutPayloadsList_step env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin hlook hns hv_nol hupd pre post m₁ m₂ τ_pre τ_mid τ_post vs_pre v_mid v_mid' vs_post (by simpa using hτ) (by simpa using hvs) hmid)
      iexact Htail
  | _ :: _, _, _, _, [], _, _, _, _, _, _, hτ, _, _ | [], _, _, _, _ :: _, _, _, _, _, _, _, hτ, _, _ => by simp at hτ
  | _ :: _, _, _, _, _, _, _, [], _, _, _, _, hvs, _ | [], _, _, _, _, _, _, _ :: _, _, _, _, _, hvs, _ => by simp at hvs

/-- Update `AnonValMutPayloads` along a `C.insideBorrowMut = false` hole `.bot` write matching `CbReplShape`. -/
theorem cb_anonValMutPayloads_plug_write_bot
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (hkrate : env.krate = krate)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId)
    (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω Ω' : SymState} (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hv_old : (∃ ℓ ty, v_old = .borrowShr ℓ ty) ∨
              (∃ ℓ ty, v_old = .borrowRes ℓ ty) ∨
              (∃ ty, v_old = .borrowFake ty))
    (hlook : h_bor.read? Ω = some v_old) (hns : h_bor.insideLoanShr = false)
    (hv_nol : v_old.hasLoans = false) (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal}
    {repl : LLBCVal → LLBCVal}
    (hnb : C.insideBorrowMut = false)
    (hsh : CbReplShape (krate := env.krate) C τ v_llbc τ_sub v_sub repl) :
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
        (C.plug v_old) τ v_llbc ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin
        (C.plug (.bot ty_bot)) τ (repl .bot) := by
  induction hsh with
  | hole τ v_ll =>
    have hl1 : AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_old τ v_ll ⊢@{IProp GF} iprop(emp) := by
      rcases hv_old with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
        rw [AnonValMutPayloads_emp_of_leaf env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin trivial τ v_ll]
    have hl2 : iprop(emp) ⊢@{IProp GF} AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin (.bot ty_bot) τ .bot := by
      rw [AnonValMutPayloads_emp_of_leaf env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin trivial τ .bot]
    simp only [SymValCtx.plug]; exact hl1.trans hl2
  | pattern _ _ ih =>
    simpa only [cb_anonValMutPayloads_strip_pat] using ih hnb
  | @tuple pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hτp _ hvsp _ _ ih =>
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    exact cb_anonValMutPayloadsList_step env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin
      hlook hns hv_nol hupd pre post (C_i.plug v_old) (C_i.plug (.bot ty_bot)) τ_pre τ_mid τ_post
      vs_pre v_mid (repl_i .bot) vs_post hτp hvsp (ih hnb_i)
  | @struct id rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hst hτp _ hvsp _ _ ih =>
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hst' : structFieldSymTys? krate id rs ts cs trs = some (τ_pre ++ τ_mid :: τ_post) := hkrate ▸ hst
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    rw [hst']
    exact cb_anonValMutPayloadsList_step env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin
      hlook hns hv_nol hupd pre post (C_i.plug v_old) (C_i.plug (.bot ty_bot)) τ_pre τ_mid τ_post
      vs_pre v_mid (repl_i .bot) vs_post hτp hvsp (ih hnb_i)
  | @variant tyId vid disc rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hen hτp _ hvsp _ _ ih =>
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hen' : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs = some (τ_pre ++ τ_mid :: τ_post) := hkrate ▸ hen
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]; rw [hen']
    exact cb_anonValMutPayloadsList_step env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin
      hlook hns hv_nol hupd pre post (C_i.plug v_old) (C_i.plug (.bot ty_bot)) τ_pre τ_mid τ_post
      vs_pre v_mid (repl_i .bot) vs_post hτp hvsp (ih hnb_i)
  | @array et elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvsp _ _ ih =>
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    rw [show (pre ++ C_i.plug v_old :: post).map (fun _ => elemTy') =
          List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by
        simp [List.map_append, List.map_const'],
      show (pre ++ C_i.plug (.bot ty_bot) :: post).map (fun _ => elemTy') =
          List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by
        simp [List.map_append, List.map_const']]
    exact cb_anonValMutPayloadsList_step env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin
      hlook hns hv_nol hupd pre post (C_i.plug v_old) (C_i.plug (.bot ty_bot))
      (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre v_mid (repl_i .bot) vs_post (by simp) hvsp (ih hnb_i)
  | @slice et elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvsp _ _ ih =>
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    rw [show (pre ++ C_i.plug v_old :: post).map (fun _ => elemTy') =
          List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by
        simp [List.map_append, List.map_const'],
      show (pre ++ C_i.plug (.bot ty_bot) :: post).map (fun _ => elemTy') =
          List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by
        simp [List.map_append, List.map_const']]
    exact cb_anonValMutPayloadsList_step env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin
      hlook hns hv_nol hupd pre post (C_i.plug v_old) (C_i.plug (.bot ty_bot))
      (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre v_mid (repl_i .bot) vs_post (by simp) hvsp (ih hnb_i)
  | @sliceArray et elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvsp _ _ ih =>
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    rw [show (pre ++ C_i.plug v_old :: post).map (fun _ => elemTy') =
          List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by
        simp [List.map_append, List.map_const'],
      show (pre ++ C_i.plug (.bot ty_bot) :: post).map (fun _ => elemTy') =
          List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by
        simp [List.map_append, List.map_const']]
    exact cb_anonValMutPayloadsList_step env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin
      hlook hns hv_nol hupd pre post (C_i.plug v_old) (C_i.plug (.bot ty_bot))
      (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre v_mid (repl_i .bot) vs_post (by simp) hvsp (ih hnb_i)
  | @box C_i _ _ _ _ _ _ _ ih =>
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact ih hnb_i
  | borrowMut _ => simp [SymValCtx.insideBorrowMut] at hnb

/-- Whole-bag `AnonMutPayloads` transport across `h_bor.write? Ω (.bot ty_bot) = some Ω'`,
    covering both `localHole` writes (`llbcAnon' = llbcAnon`) and Mode-A/Mode-B `anonHole u C`
    writes (`llbcAnon' u = repl .bot` or `.bot`). -/
theorem cb_anonMutPayloads_hole_write_bot
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (hkrate : env.krate = krate)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId)
    (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    {Ω Ω' : SymState} (env_exec : SymExecEnv ctx)
    (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal)
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hv_old : (∃ ℓ ty, v_old = .borrowShr ℓ ty) ∨
              (∃ ℓ ty, v_old = .borrowRes ℓ ty) ∨
              (∃ ty, v_old = .borrowFake ty))
    (hlook : h_bor.read? Ω = some v_old) (hnb : h_bor.insideBorrowMut = false)
    (hns : h_bor.insideLoanShr = false) (hv_nol : v_old.hasLoans = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (hll_an :
      (h_bor.isLocal = true ∧ llbcAnon' = llbcAnon) ∨
      (∃ (u : LLBC.Unnamed) (C : SymValCtx), h_bor = .anonHole u C ∧
        llbcAnon' = (fun w => if w = u then llbcAnon' u else llbcAnon w) ∧
        (∀ τ_u, anonTy? u = some τ_u → anonApp? u = none →
          ∃ τ_sub v_sub repl, CbReplShape (krate := env.krate) C τ_u (llbcAnon u) τ_sub v_sub repl ∧
            llbcAnon' u = repl .bot))) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω' env_exec anonApp? llbcAnon' := by
  have hbot_nol : (SymVal.bot ty_bot).hasLoans = false := by simp [SymVal.hasLoans]
  have hstat : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hupd
  have hev_congr : ∀ w τ_in (a_in : ctx.carrier τ_in),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' env_exec.vals w τ_in a_in :=
    fun _ _ _ hev => cb_evalSymVal_congr_loanShr_pres
      (cb_findLoanShr_preserves_snap_of_noLoans_write hns hlook hv_nol hbot_nol hupd)
      (fun ℓ _ _ hs => by simpa [SymState.getStaticLoan?, hstat] using hs)
      (fun _ _ _ h => h) (fun _ _ _ h => h) hev
  rcases hll_an with ⟨hloc_b, rfl⟩ | ⟨u, C, rfl, hll_eq, hmodeA⟩
  · have han_eq : Ω'.anons = Ω.anons := by
      cases h_bor with
      | localHole x C_loc =>
        simp only [SymHole.write?] at hupd
        cases hx : Ω.getLocal? x <;> simp [hx] at hupd
        rename_i sl; cases sl <;> simp at hupd
        rcases hupd with ⟨_, rfl⟩; rfl
      | anonHole _ _ => cases hloc_b
    exact AnonMutPayloads_congr_eval env ctx bridge γt U opaqueAdts sglobSig anonTy?
      (fun _ _ => rfl) (fun _ _ _ => entails_refl) (fun w τ_in a_in hev => hev_congr w τ_in a_in hev)
      (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => entails_refl) han_eq anonApp? llbcAnon'
  · have hu_root : ∃ v_r, Ω.getAnon? u = some v_r ∧ v_r = C.plug v_old ∧ Ω' = Ω.setAnon u (C.plug (.bot ty_bot)) := by
      simp only [SymHole.read?, SymHole.write?] at hlook hupd
      cases hu : Ω.getAnon? u <;> simp [hu] at hlook hupd
      rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
      rcases hupd with ⟨_, hupd⟩; exact ⟨_, rfl, rfl, hupd.symm⟩
    obtain ⟨v_r, hu_get, rfl, rfl⟩ := hu_root
    have hperm₁ := cb_extTreeMap_erase_cons_perm Ω.anons hu_get
    have hperm₂ := cb_extTreeMap_insert_some_perm Ω.anons (C.plug (.bot ty_bot)) hu_get
    unfold AnonMutPayloads
    iintro Han
    icases (BigSepL.bigSepL_perm (PROP := IProp GF) hperm₁).1 $$ Han with Han'
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Han' with ⟨Hu, Hrest⟩
    dsimp only [SymState.setAnon]
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm₂).2
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hu]
    · unfold AnonMutSlot
      cases hτ : anonTy? u with
      | none => iexact Hu
      | some τ_u =>
        cases ha : anonApp? u with
        | some _ => iexact Hu
        | none =>
          obtain ⟨τ_sub, v_sub, repl, hsh, hll_u⟩ := hmodeA τ_u hτ ha
          dsimp only; rw [hll_u]
          dsimp only [SymHole.ctx, SymHole.insideBorrowMut] at hnb ⊢
          have hupd' : (SymHole.anonHole u C).write? Ω (.bot ty_bot) =
              some { locals := Ω.locals, anons := Ω.anons.insert u (C.plug (.bot ty_bot)),
                     staticLoans := Ω.staticLoans, abs := Ω.abs } := hupd
          iapply (cb_anonValMutPayloads_plug_write_bot env ctx bridge hkrate L γt slotRes U opaqueAdts sglobSig
            env_exec placePin hv_old hlook hns hv_nol hupd' (C := C) hnb hsh); iexact Hu
    · iapply (BigSepL.bigSepL_mono (fun {_} {p} hmem => ?_)) $$ Hrest
      have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
      rw [Std.ExtTreeMap.getElem?_erase] at hm'
      by_cases hpu : p.1 = u
      · subst hpu; simp at hm'
      · have hll_p : llbcAnon' p.1 = llbcAnon p.1 := by rw [hll_eq]; simp [hpu]
        rw [hll_p]; unfold AnonMutSlot
        cases anonTy? p.1 <;> cases anonApp? p.1 <;> try exact entails_refl
        exact AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig _ (llbcAnon p.1)
          (fun _ _ => rfl) (fun _ _ _ _ => entails_refl) (fun w τ_in a_in _ _ _ hev => hev_congr w τ_in a_in hev)
          (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ _ => entails_refl)

private theorem cb_list_hctx_gen {pre post : List SymVal} {C : SymValCtx}
    {L L' : LLBC.Loan → LLBC.Loan} {Γ Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc}
    (h1 : OvsCtxPreserves (.tuple pre C post) L L' Γ Γ' Γ_symB Γ_symB' S S') :
    OvsListCtxPreserves (pre ++ post) L L' Γ Γ' Γ_symB Γ_symB' S S' ∧
    OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S' :=
  ⟨ovs_list_hctx_of_ctx h1, ovs_inner_hctx_of_list h1⟩

/-- Mode-A 1-hole focus & plug accessor directly over `OwnValLoanFrac` for any `C` with
    `C.insideBorrowMut = false ∧ C.insideLoanShr = false` (including `.slice` over `.array`). -/
theorem borrows_ownValLoanFrac_hole_acc
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ {C : SymValCtx} {τ : SymTy} {F : BorShrFracMap} {v_sym v_hole : SymVal} {v_llbc : LLBCVal},
      C.insideBorrowMut = false → C.insideLoanShr = false → v_sym = C.plug v_hole →
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜CbReplShape (krate := env.krate) C τ v_llbc τ_sub v_sub repl⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ (repl v_sub'))
  | .hole, τ, F, _, v_hole, v_llbc, _, _, rfl => by
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole, BorShrFracMap.plugCtx_hole]
    iintro H; iexists τ, v_llbc, id; isplitr; · ipureintro; exact .hole τ v_llbc
    isplitl [H]; · iexact H
    iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' _ H'; dsimp only [id]; iexact H'
  | .loanShr _ _, _, _, _, _, _, _, hns, _ => by simp [SymValCtx.insideLoanShr] at hns
  | .borrowMut _ _, _, _, _, _, _, hnb, _, _ => by simp [SymValCtx.insideBorrowMut] at hnb
  | .box C_i, τ, F, v_sym, v_hole, v_llbc, hnb, hns, hplug => by
    subst hplug
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    induction τ with
    | pattern base pat ih_p =>
      have hnot : ∀ t ℓ σ snap, SymVal.box (C_i.plug v_hole) ≠ .bot t ∧ SymVal.box (C_i.plug v_hole) ≠ .loanMut ℓ t ∧
          SymVal.box (C_i.plug v_hole) ≠ .ignored t ∧ SymVal.box (C_i.plug v_hole) ≠ .sym σ t ∧
          SymVal.box (C_i.plug v_hole) ≠ .symB σ t ∧ SymVal.box (C_i.plug v_hole) ≠ .loanShr ℓ snap :=
        fun _ _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.box (C_i.plug v_hole)) base pat v_llbc hnot).1.trans ?_
      refine ih_p.trans ?_
      iintro ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hw⟩
      iexists τ_sub, v_sub, repl; isplitr; · { ipureintro; exact .pattern (by simp) hsh }
      isplitl [Hsub]; · { iexact Hsub }
      iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres H'
      have hnot' : ∀ t ℓ σ snap, SymVal.box (C_i.plug vh') ≠ .bot t ∧ SymVal.box (C_i.plug vh') ≠ .loanMut ℓ t ∧
          SymVal.box (C_i.plug vh') ≠ .ignored t ∧ SymVal.box (C_i.plug vh') ≠ .sym σ t ∧
          SymVal.box (C_i.plug vh') ≠ .symB σ t ∧ SymVal.box (C_i.plug vh') ≠ .loanShr ℓ snap :=
        fun _ _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
      dsimp only [SymValCtx.plug]
      iapply (OwnValLoanFrac_pattern_iff env L' Γ' ΓB' S' γt (F.plugCtx (.box C_i) Fh') (.box (C_i.plug vh')) base pat (repl vs') hnot').mpr
      iapply Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres; iexact H'
    | box innerTy =>
      cases v_llbc with
      | box p_heap inner_v =>
        dsimp only [SymValCtx.plug]
        iintro H
        icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).mp $$ H with Hin
        icases (borrows_ownValLoanFrac_hole_acc env L Γ Γ_symB S γt (C := C_i) (τ := innerTy) (F := F.atInner)
          (v_hole := v_hole) (v_llbc := inner_v) hnb_i hns_i rfl) $$ Hin with ⟨%τ_sub, %v_sub, %repl_i, %hsh_i, Hsub, Hw⟩
        iexists τ_sub, v_sub, (fun u => .box p_heap (repl_i u))
        isplitr; · { ipureintro; exact .box hsh_i }
        rw [BorShrFracMap.atCtx_box]; isplitl [Hsub]; · { iexact Hsub }
        iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres H'
        dsimp only [SymValCtx.plug]
        iapply (OwnValLoanFrac_box_iff env L' Γ' ΓB' S' γt (F.plugCtx (.box C_i) Fh') (C_i.plug vh') innerTy p_heap (repl_i vs')).mpr
        rw [show (F.plugCtx (.box C_i) Fh').atInner = F.atInner.plugCtx C_i Fh' from
          BorShrFracMap.plugPath_cons_atIdx_eq 0 (symValCtxPath C_i) F Fh']
        iapply Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres; iexact H'
      | _ => unfold OwnValLoanFrac; dsimp only [SymValCtx.plug]; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => unfold OwnValLoanFrac; dsimp only [SymValCtx.plug]; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | .tuple pre C_i post, τ, F, v_sym, v_hole, v_llbc, hnb, hns, hplug => by
    subst hplug
    dsimp only [SymValCtx.plug]
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    induction τ with
    | pattern base pat ih_p =>
      have hnot : ∀ t ℓ σ snap, SymVal.tuple (pre ++ C_i.plug v_hole :: post) ≠ .bot t ∧
          SymVal.tuple (pre ++ C_i.plug v_hole :: post) ≠ .loanMut ℓ t ∧
          SymVal.tuple (pre ++ C_i.plug v_hole :: post) ≠ .ignored t ∧
          SymVal.tuple (pre ++ C_i.plug v_hole :: post) ≠ .sym σ t ∧
          SymVal.tuple (pre ++ C_i.plug v_hole :: post) ≠ .symB σ t ∧
          SymVal.tuple (pre ++ C_i.plug v_hole :: post) ≠ .loanShr ℓ snap :=
        fun _ _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ base pat v_llbc hnot).1.trans ?_
      refine ih_p.trans ?_
      iintro ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hw⟩
      iexists τ_sub, v_sub, repl; isplitr; · { ipureintro; exact .pattern (by simp) hsh }
      isplitl [Hsub]; · { iexact Hsub }
      iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres H'
      have hnot' : ∀ t ℓ σ snap, SymVal.tuple (pre ++ C_i.plug vh' :: post) ≠ .bot t ∧
          SymVal.tuple (pre ++ C_i.plug vh' :: post) ≠ .loanMut ℓ t ∧
          SymVal.tuple (pre ++ C_i.plug vh' :: post) ≠ .ignored t ∧
          SymVal.tuple (pre ++ C_i.plug vh' :: post) ≠ .sym σ t ∧
          SymVal.tuple (pre ++ C_i.plug vh' :: post) ≠ .symB σ t ∧
          SymVal.tuple (pre ++ C_i.plug vh' :: post) ≠ .loanShr ℓ snap :=
        fun _ _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
      iapply (OwnValLoanFrac_pattern_iff env L' Γ' ΓB' S' γt _ _ base pat (repl vs') hnot').mpr
      iapply Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres; iexact H'
    | tuple τs =>
      cases v_llbc with
      | tuple vs =>
        iintro H
        icases (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) τs vs).mp $$ H with
          ⟨%⟨hτlen, hvlen⟩, Hlist⟩
        have hlt_τ : pre.length < τs.length := by rw [← hτlen]; simp
        generalize hτm : τs[pre.length] = τ_mid
        obtain ⟨τ_pre, τ_post, rfl, hτp⟩ : ∃ tp tq, τs = tp ++ τ_mid :: tq ∧ tp.length = pre.length :=
          ⟨τs.take pre.length, τs.drop (pre.length + 1),
            by rw [← hτm, ← List.drop_eq_getElem_cons hlt_τ, List.take_append_drop],
            by simp [Nat.min_eq_left (Nat.le_of_lt hlt_τ)]⟩
        have hτpost : τ_post.length = post.length := by simp only [List.length_append, List.length_cons] at hτlen; omega
        have hlt_v : pre.length < vs.length := by rw [hvlen]; simp
        generalize hvm : vs[pre.length] = v_mid
        obtain ⟨vs_pre, vs_post, rfl, hvsp⟩ : ∃ vp vq, vs = vp ++ v_mid :: vq ∧ vp.length = pre.length :=
          ⟨vs.take pre.length, vs.drop (pre.length + 1),
            by rw [← hvm, ← List.drop_eq_getElem_cons hlt_v, List.take_append_drop],
            by simp [Nat.min_eq_left (Nat.le_of_lt hlt_v)]⟩
        have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hvlen; omega
        icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
          τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvsp).mp $$ Hlist with
          ⟨Hmid, Hpre, Hpost⟩
        icases (borrows_ownValLoanFrac_hole_acc env L Γ Γ_symB S γt (C := C_i) (τ := τ_mid)
          (F := F.atIdx pre.length) (v_hole := v_hole) (v_llbc := v_mid) hnb_i hns_i rfl) $$ Hmid with
          ⟨%τ_sub, %v_sub, %repl_i, %hsh_i, Hsub, Hw⟩
        iexists τ_sub, v_sub, (fun u => .tuple (vs_pre ++ repl_i u :: vs_post))
        isplitr; · { ipureintro; exact .tuple hτp hτpost hvsp hvpost hsh_i }
        rw [BorShrFracMap.atCtx_tuple]
        isplitl [Hsub]; · { iexact Hsub }
        iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres H'
        obtain ⟨hlc, hic⟩ := cb_list_hctx_gen hpres
        ihave Hmid' := Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hic H'
        iapply (OwnValLoanFrac_tuple_iff env L' Γ' ΓB' S' γt (F.plugCtx (.tuple pre C_i post) Fh')
          (pre ++ C_i.plug vh' :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ repl_i vs' :: vs_post)).mpr
        isplitr; · { ipureintro; exact ⟨by simp [hτp, hτpost], by simp [hvsp, hvpost]⟩ }
        rw [show BorShrFracMap.plugCtx (.tuple pre C_i post) F Fh' =
          BorShrFracMap.plugPath (pre.length :: symValCtxPath C_i) F Fh' from rfl]
        iapply (ovsOwnValLoanFracList_plug_at0 env γt (F := F) pre (C_i.plug vh') post
          τ_pre τ_mid τ_post vs_pre (repl_i vs') vs_post C_i Fh' hτp hvsp hlc) $$ Hmid' Hpre Hpost
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | adt id rs ts cs trs =>
      cases v_llbc with
      | tuple vs =>
        cases hst : structFieldSymTys? env.krate id rs ts cs trs with
        | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hst]; iintro %hf; exact False.elim hf
        | some fTys =>
          iintro H
          icases (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) id rs ts cs trs vs hst).mp $$ H with
            ⟨%⟨hflen, hvlen⟩, Hlist⟩
          have hlt_f : pre.length < fTys.length := by rw [← hflen]; simp
          obtain ⟨τ_pre, τ_post, hfeq, hτp⟩ : ∃ tp tq, fTys = tp ++ fTys[pre.length] :: tq ∧ tp.length = pre.length := by
            refine ⟨fTys.take pre.length, fTys.drop (pre.length + 1), ?_, by simp [Nat.min_eq_left (Nat.le_of_lt hlt_f)]⟩
            conv => lhs; rw [← List.take_append_drop pre.length fTys]
            rw [List.drop_eq_getElem_cons hlt_f]
          have hst' := hst; rw [hfeq] at hst'
          have hτpost : τ_post.length = post.length := by rw [hfeq] at hflen; simp only [List.length_append, List.length_cons] at hflen; omega
          have hlt_v : pre.length < vs.length := by rw [hvlen]; simp
          generalize hvm : vs[pre.length] = v_mid
          obtain ⟨vs_pre, vs_post, rfl, hvsp⟩ : ∃ vp vq, vs = vp ++ v_mid :: vq ∧ vp.length = pre.length :=
            ⟨vs.take pre.length, vs.drop (pre.length + 1),
              by rw [← hvm, ← List.drop_eq_getElem_cons hlt_v, List.take_append_drop],
              by simp [Nat.min_eq_left (Nat.le_of_lt hlt_v)]⟩
          have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hvlen; omega
          irevert Hlist; rw [hfeq]; iintro Hlist
          icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
            τ_pre (fTys[pre.length]) τ_post vs_pre v_mid vs_post hτp hvsp).mp $$ Hlist with
            ⟨Hmid, Hpre, Hpost⟩
          icases (borrows_ownValLoanFrac_hole_acc env L Γ Γ_symB S γt (C := C_i) (τ := fTys[pre.length])
            (F := F.atIdx pre.length) (v_hole := v_hole) (v_llbc := v_mid) hnb_i hns_i rfl) $$ Hmid with
            ⟨%τ_sub, %v_sub, %repl_i, %hsh_i, Hsub, Hw⟩
          iexists τ_sub, v_sub, (fun u => .tuple (vs_pre ++ repl_i u :: vs_post))
          isplitr; · { ipureintro; exact .struct hst' hτp hτpost hvsp hvpost hsh_i }
          rw [BorShrFracMap.atCtx_tuple]
          isplitl [Hsub]; · { iexact Hsub }
          iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres H'
          obtain ⟨hlc, hic⟩ := cb_list_hctx_gen hpres
          ihave Hmid' := Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hic H'
          iapply (OwnValLoanFrac_struct_iff env L' Γ' ΓB' S' γt (F.plugCtx (.tuple pre C_i post) Fh')
            (pre ++ C_i.plug vh' :: post) id rs ts cs trs (vs_pre ++ repl_i vs' :: vs_post) hst').mpr
          isplitr; · { ipureintro; exact ⟨by simp [hτp, hτpost], by simp [hvsp, hvpost]⟩ }
          rw [show BorShrFracMap.plugCtx (.tuple pre C_i post) F Fh' =
            BorShrFracMap.plugPath (pre.length :: symValCtxPath C_i) F Fh' from rfl]
          iapply (ovsOwnValLoanFracList_plug_at0 env γt (F := F) pre (C_i.plug vh') post
            τ_pre (fTys[pre.length]) τ_post vs_pre (repl_i vs') vs_post C_i Fh' hτp hvsp hlc) $$ Hmid' Hpre Hpost
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | .variant tyId vid disc pre C_i post, τ, F, v_sym, v_hole, v_llbc, hnb, hns, hplug => by
    subst hplug
    dsimp only [SymValCtx.plug]
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    induction τ with
    | pattern base pat ih_p =>
      have hnot : ∀ t ℓ σ snap, SymVal.variant tyId vid disc (pre ++ C_i.plug v_hole :: post) ≠ .bot t ∧
          SymVal.variant tyId vid disc (pre ++ C_i.plug v_hole :: post) ≠ .loanMut ℓ t ∧
          SymVal.variant tyId vid disc (pre ++ C_i.plug v_hole :: post) ≠ .ignored t ∧
          SymVal.variant tyId vid disc (pre ++ C_i.plug v_hole :: post) ≠ .sym σ t ∧
          SymVal.variant tyId vid disc (pre ++ C_i.plug v_hole :: post) ≠ .symB σ t ∧
          SymVal.variant tyId vid disc (pre ++ C_i.plug v_hole :: post) ≠ .loanShr ℓ snap :=
        fun _ _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ base pat v_llbc hnot).1.trans ?_
      refine ih_p.trans ?_
      iintro ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hw⟩
      iexists τ_sub, v_sub, repl; isplitr; · { ipureintro; exact .pattern (by simp) hsh }
      isplitl [Hsub]; · { iexact Hsub }
      iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres H'
      have hnot' : ∀ t ℓ σ snap, SymVal.variant tyId vid disc (pre ++ C_i.plug vh' :: post) ≠ .bot t ∧
          SymVal.variant tyId vid disc (pre ++ C_i.plug vh' :: post) ≠ .loanMut ℓ t ∧
          SymVal.variant tyId vid disc (pre ++ C_i.plug vh' :: post) ≠ .ignored t ∧
          SymVal.variant tyId vid disc (pre ++ C_i.plug vh' :: post) ≠ .sym σ t ∧
          SymVal.variant tyId vid disc (pre ++ C_i.plug vh' :: post) ≠ .symB σ t ∧
          SymVal.variant tyId vid disc (pre ++ C_i.plug vh' :: post) ≠ .loanShr ℓ snap :=
        fun _ _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
      iapply (OwnValLoanFrac_pattern_iff env L' Γ' ΓB' S' γt _ _ base pat (repl vs') hnot').mpr
      iapply Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres; iexact H'
    | adt tyId' rs ts cs trs =>
      cases v_llbc with
      | variant d' vs =>
        by_cases htid : tyId = tyId'
        · subst htid
          by_cases hd : disc = d'
          · subst hd
            cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
            | none =>
              unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
              simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hen]; iintro %hf; exact False.elim hf
            | some vTys =>
              iintro H
              icases (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc
                (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs hen).mp $$ H with ⟨%⟨hvlen, hvs_len⟩, Hlist⟩
              have hlt_v : pre.length < vTys.length := by rw [← hvlen]; simp
              obtain ⟨τ_pre, τ_post, hveq, hτp⟩ : ∃ tp tq, vTys = tp ++ vTys[pre.length] :: tq ∧ tp.length = pre.length := by
                refine ⟨vTys.take pre.length, vTys.drop (pre.length + 1), ?_, by simp [Nat.min_eq_left (Nat.le_of_lt hlt_v)]⟩
                conv => lhs; rw [← List.take_append_drop pre.length vTys]
                rw [List.drop_eq_getElem_cons hlt_v]
              have hen' := hen; rw [hveq] at hen'
              have hτpost : τ_post.length = post.length := by rw [hveq] at hvlen; simp only [List.length_append, List.length_cons] at hvlen; omega
              have hlt_vs : pre.length < vs.length := by rw [hvs_len]; simp
              generalize hvm : vs[pre.length] = v_mid
              obtain ⟨vs_pre, vs_post, rfl, hvsp⟩ : ∃ vp vq, vs = vp ++ v_mid :: vq ∧ vp.length = pre.length :=
                ⟨vs.take pre.length, vs.drop (pre.length + 1),
                  by rw [← hvm, ← List.drop_eq_getElem_cons hlt_vs, List.take_append_drop],
                  by simp [Nat.min_eq_left (Nat.le_of_lt hlt_vs)]⟩
              have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hvs_len; omega
              irevert Hlist; rw [hveq]; iintro Hlist
              icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
                τ_pre (vTys[pre.length]) τ_post vs_pre v_mid vs_post hτp hvsp).mp $$ Hlist with
                ⟨Hmid, Hpre, Hpost⟩
              icases (borrows_ownValLoanFrac_hole_acc env L Γ Γ_symB S γt (C := C_i) (τ := vTys[pre.length])
                (F := F.atIdx pre.length) (v_hole := v_hole) (v_llbc := v_mid) hnb_i hns_i rfl) $$ Hmid with
                ⟨%τ_sub, %v_sub, %repl_i, %hsh_i, Hsub, Hw⟩
              iexists τ_sub, v_sub, (fun u => .variant disc (vs_pre ++ repl_i u :: vs_post))
              isplitr; · { ipureintro; exact .variant hen' hτp hτpost hvsp hvpost hsh_i }
              rw [BorShrFracMap.atCtx_variant]
              isplitl [Hsub]; · { iexact Hsub }
              iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres H'
              obtain ⟨hlc, hic⟩ := cb_list_hctx_gen hpres
              ihave Hmid' := Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hic H'
              iapply (OwnValLoanFrac_variant_iff env L' Γ' ΓB' S' γt
                (F.plugCtx (.variant tyId vid disc pre C_i post) Fh') tyId vid disc
                (pre ++ C_i.plug vh' :: post) rs ts cs trs (vs_pre ++ repl_i vs' :: vs_post) hen').mpr
              isplitr; · { ipureintro; exact ⟨by simp [hτp, hτpost], by simp [hvsp, hvpost]⟩ }
              rw [show BorShrFracMap.plugCtx (.variant tyId vid disc pre C_i post) F Fh' =
                BorShrFracMap.plugPath (pre.length :: symValCtxPath C_i) F Fh' from rfl]
              iapply (ovsOwnValLoanFracList_plug_at0 env γt (F := F) pre (C_i.plug vh') post
                τ_pre (vTys[pre.length]) τ_post vs_pre (repl_i vs') vs_post C_i Fh' hτp hvsp hlc) $$ Hmid' Hpre Hpost
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
            simp only [beq_self_eq_true, beq_false_of_ne hd, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            iintro %hf; exact False.elim hf
        · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
          simp only [beq_false_of_ne htid, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          iintro %hf; exact False.elim hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | .array et pre C_i post, τ, F, v_sym, v_hole, v_llbc, hnb, hns, hplug => by
    subst hplug
    dsimp only [SymValCtx.plug]
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    induction τ with
    | pattern base pat ih_p =>
      have hnot : ∀ t ℓ σ snap, SymVal.array et (pre ++ C_i.plug v_hole :: post) ≠ .bot t ∧
          SymVal.array et (pre ++ C_i.plug v_hole :: post) ≠ .loanMut ℓ t ∧
          SymVal.array et (pre ++ C_i.plug v_hole :: post) ≠ .ignored t ∧
          SymVal.array et (pre ++ C_i.plug v_hole :: post) ≠ .sym σ t ∧
          SymVal.array et (pre ++ C_i.plug v_hole :: post) ≠ .symB σ t ∧
          SymVal.array et (pre ++ C_i.plug v_hole :: post) ≠ .loanShr ℓ snap :=
        fun _ _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ base pat v_llbc hnot).1.trans ?_
      refine ih_p.trans ?_
      iintro ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hw⟩
      iexists τ_sub, v_sub, repl; isplitr; · { ipureintro; exact .pattern (by simp) hsh }
      isplitl [Hsub]; · { iexact Hsub }
      iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres H'
      have hnot' : ∀ t ℓ σ snap, SymVal.array et (pre ++ C_i.plug vh' :: post) ≠ .bot t ∧
          SymVal.array et (pre ++ C_i.plug vh' :: post) ≠ .loanMut ℓ t ∧
          SymVal.array et (pre ++ C_i.plug vh' :: post) ≠ .ignored t ∧
          SymVal.array et (pre ++ C_i.plug vh' :: post) ≠ .sym σ t ∧
          SymVal.array et (pre ++ C_i.plug vh' :: post) ≠ .symB σ t ∧
          SymVal.array et (pre ++ C_i.plug vh' :: post) ≠ .loanShr ℓ snap :=
        fun _ _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
      iapply (OwnValLoanFrac_pattern_iff env L' Γ' ΓB' S' γt _ _ base pat (repl vs') hnot').mpr
      iapply Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres; iexact H'
    | array elemTy' len =>
      cases v_llbc with
      | array vs =>
        iintro H
        icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C_i.plug v_hole :: post) len vs).mp $$ H with
          ⟨%⟨hlen_a, hvs_len⟩, Hlist⟩
        have hlen_es : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        have hlen_eq : len = pre.length + 1 + post.length := hlen_a.symm.trans hlen_es
        have hlt_vs : pre.length < vs.length := by rw [hvs_len]; simp
        generalize hvm : vs[pre.length] = v_mid
        obtain ⟨vs_pre, vs_post, rfl, hvsp⟩ : ∃ vp vq, vs = vp ++ v_mid :: vq ∧ vp.length = pre.length :=
          ⟨vs.take pre.length, vs.drop (pre.length + 1),
            by rw [← hvm, ← List.drop_eq_getElem_cons hlt_vs, List.take_append_drop],
            by simp [Nat.min_eq_left (Nat.le_of_lt hlt_vs)]⟩
        have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hvs_len; omega
        irevert Hlist; rw [hlen_es, ovs_replicate_split elemTy' pre.length post.length]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
          (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
          vs_pre v_mid vs_post (by simp) hvsp).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        icases (borrows_ownValLoanFrac_hole_acc env L Γ Γ_symB S γt (C := C_i) (τ := elemTy')
          (F := F.atIdx pre.length) (v_hole := v_hole) (v_llbc := v_mid) hnb_i hns_i rfl) $$ Hmid with
          ⟨%τ_sub, %v_sub, %repl_i, %hsh_i, Hsub, Hw⟩
        iexists τ_sub, v_sub, (fun u => .array (vs_pre ++ repl_i u :: vs_post))
        isplitr; · { ipureintro; rw [hlen_eq]; exact .array hvsp hvpost hsh_i }
        rw [BorShrFracMap.atCtx_array]
        isplitl [Hsub]; · { iexact Hsub }
        iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres H'
        obtain ⟨hlc, hic⟩ := cb_list_hctx_gen hpres
        ihave Hmid' := Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hic H'
        iapply (OwnValLoanFrac_array_iff env L' Γ' ΓB' S' γt (F.plugCtx (.array et pre C_i post) Fh')
          et elemTy' (pre ++ C_i.plug vh' :: post) len (vs_pre ++ repl_i vs' :: vs_post)).mpr
        isplitr; · { ipureintro; exact ⟨by simp at hlen_a ⊢; exact hlen_a, by simp [hvsp, hvpost]⟩ }
        rw [show (pre ++ C_i.plug vh' :: post).length = pre.length + 1 + post.length from by simp; omega,
          ovs_replicate_split elemTy' pre.length post.length]
        rw [show BorShrFracMap.plugCtx (.array et pre C_i post) F Fh' =
          BorShrFracMap.plugPath (pre.length :: symValCtxPath C_i) F Fh' from rfl]
        iapply (ovsOwnValLoanFracList_plug_at0 env γt (F := F) pre (C_i.plug vh') post
          (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
          vs_pre (repl_i vs') vs_post C_i Fh' (by simp) hvsp hlc) $$ Hmid' Hpre Hpost
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | .slice et pre C_i post, τ, F, v_sym, v_hole, v_llbc, hnb, hns, hplug => by
    subst hplug
    dsimp only [SymValCtx.plug]
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    induction τ with
    | pattern base pat ih_p =>
      have hnot : ∀ t ℓ σ snap, SymVal.slice et (pre ++ C_i.plug v_hole :: post) ≠ .bot t ∧
          SymVal.slice et (pre ++ C_i.plug v_hole :: post) ≠ .loanMut ℓ t ∧
          SymVal.slice et (pre ++ C_i.plug v_hole :: post) ≠ .ignored t ∧
          SymVal.slice et (pre ++ C_i.plug v_hole :: post) ≠ .sym σ t ∧
          SymVal.slice et (pre ++ C_i.plug v_hole :: post) ≠ .symB σ t ∧
          SymVal.slice et (pre ++ C_i.plug v_hole :: post) ≠ .loanShr ℓ snap :=
        fun _ _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
      refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ base pat v_llbc hnot).1.trans ?_
      refine ih_p.trans ?_
      iintro ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hw⟩
      iexists τ_sub, v_sub, repl; isplitr; · { ipureintro; exact .pattern (by simp) hsh }
      isplitl [Hsub]; · { iexact Hsub }
      iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres H'
      have hnot' : ∀ t ℓ σ snap, SymVal.slice et (pre ++ C_i.plug vh' :: post) ≠ .bot t ∧
          SymVal.slice et (pre ++ C_i.plug vh' :: post) ≠ .loanMut ℓ t ∧
          SymVal.slice et (pre ++ C_i.plug vh' :: post) ≠ .ignored t ∧
          SymVal.slice et (pre ++ C_i.plug vh' :: post) ≠ .sym σ t ∧
          SymVal.slice et (pre ++ C_i.plug vh' :: post) ≠ .symB σ t ∧
          SymVal.slice et (pre ++ C_i.plug vh' :: post) ≠ .loanShr ℓ snap :=
        fun _ _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
      iapply (OwnValLoanFrac_pattern_iff env L' Γ' ΓB' S' γt _ _ base pat (repl vs') hnot').mpr
      iapply Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres; iexact H'
    | slice elemTy' =>
      cases v_llbc with
      | slice vs =>
        iintro H
        icases (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C_i.plug v_hole :: post) vs).mp $$ H with
          ⟨%hvs_len, Hlist⟩
        have hlen_es : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        have hlt_vs : pre.length < vs.length := by rw [hvs_len]; simp
        generalize hvm : vs[pre.length] = v_mid
        obtain ⟨vs_pre, vs_post, rfl, hvsp⟩ : ∃ vp vq, vs = vp ++ v_mid :: vq ∧ vp.length = pre.length :=
          ⟨vs.take pre.length, vs.drop (pre.length + 1),
            by rw [← hvm, ← List.drop_eq_getElem_cons hlt_vs, List.take_append_drop],
            by simp [Nat.min_eq_left (Nat.le_of_lt hlt_vs)]⟩
        have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hvs_len; omega
        irevert Hlist; rw [hlen_es, ovs_replicate_split elemTy' pre.length post.length]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
          (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
          vs_pre v_mid vs_post (by simp) hvsp).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        icases (borrows_ownValLoanFrac_hole_acc env L Γ Γ_symB S γt (C := C_i) (τ := elemTy')
          (F := F.atIdx pre.length) (v_hole := v_hole) (v_llbc := v_mid) hnb_i hns_i rfl) $$ Hmid with
          ⟨%τ_sub, %v_sub, %repl_i, %hsh_i, Hsub, Hw⟩
        iexists τ_sub, v_sub, (fun u => .slice (vs_pre ++ repl_i u :: vs_post))
        isplitr; · { ipureintro; exact .slice hvsp hvpost hsh_i }
        rw [BorShrFracMap.atCtx_slice]
        isplitl [Hsub]; · { iexact Hsub }
        iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres H'
        obtain ⟨hlc, hic⟩ := cb_list_hctx_gen hpres
        ihave Hmid' := Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hic H'
        iapply (OwnValLoanFrac_slice_iff env L' Γ' ΓB' S' γt (F.plugCtx (.slice et pre C_i post) Fh')
          et elemTy' (pre ++ C_i.plug vh' :: post) (vs_pre ++ repl_i vs' :: vs_post)).mpr
        isplitr; · { ipureintro; simp [hvsp, hvpost] }
        rw [show (pre ++ C_i.plug vh' :: post).length = pre.length + 1 + post.length from by simp; omega,
          ovs_replicate_split elemTy' pre.length post.length]
        rw [show BorShrFracMap.plugCtx (.slice et pre C_i post) F Fh' =
          BorShrFracMap.plugPath (pre.length :: symValCtxPath C_i) F Fh' from rfl]
        iapply (ovsOwnValLoanFracList_plug_at0 env γt (F := F) pre (C_i.plug vh') post
          (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
          vs_pre (repl_i vs') vs_post C_i Fh' (by simp) hvsp hlc) $$ Hmid' Hpre Hpost
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | array elemTy' len =>
      cases v_llbc with
      | array vs =>
        iintro H
        icases (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C_i.plug v_hole :: post) len vs).mp $$ H with
          ⟨%⟨hlen_a, hvs_len⟩, Hlist⟩
        have hlen_es : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        have hlen_eq : len = pre.length + 1 + post.length := hlen_a.symm.trans hlen_es
        have hlt_vs : pre.length < vs.length := by rw [hvs_len]; simp
        generalize hvm : vs[pre.length] = v_mid
        obtain ⟨vs_pre, vs_post, rfl, hvsp⟩ : ∃ vp vq, vs = vp ++ v_mid :: vq ∧ vp.length = pre.length :=
          ⟨vs.take pre.length, vs.drop (pre.length + 1),
            by rw [← hvm, ← List.drop_eq_getElem_cons hlt_vs, List.take_append_drop],
            by simp [Nat.min_eq_left (Nat.le_of_lt hlt_vs)]⟩
        have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hvs_len; omega
        irevert Hlist; rw [hlen_es, ovs_replicate_split elemTy' pre.length post.length]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
          (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
          vs_pre v_mid vs_post (by simp) hvsp).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        icases (borrows_ownValLoanFrac_hole_acc env L Γ Γ_symB S γt (C := C_i) (τ := elemTy')
          (F := F.atIdx pre.length) (v_hole := v_hole) (v_llbc := v_mid) hnb_i hns_i rfl) $$ Hmid with
          ⟨%τ_sub, %v_sub, %repl_i, %hsh_i, Hsub, Hw⟩
        iexists τ_sub, v_sub, (fun u => .array (vs_pre ++ repl_i u :: vs_post))
        isplitr; · { ipureintro; rw [hlen_eq]; exact .sliceArray hvsp hvpost hsh_i }
        rw [BorShrFracMap.atCtx_slice]
        isplitl [Hsub]; · { iexact Hsub }
        iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpres H'
        obtain ⟨hlc, hic⟩ := cb_list_hctx_gen hpres
        ihave Hmid' := Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hic H'
        iapply (OwnValLoanFrac_slice_at_array_iff env L' Γ' ΓB' S' γt (F.plugCtx (.slice et pre C_i post) Fh')
          et elemTy' (pre ++ C_i.plug vh' :: post) len (vs_pre ++ repl_i vs' :: vs_post)).mpr
        isplitr; · { ipureintro; exact ⟨by simp at hlen_a ⊢; exact hlen_a, by simp [hvsp, hvpost]⟩ }
        rw [show (pre ++ C_i.plug vh' :: post).length = pre.length + 1 + post.length from by simp; omega,
          ovs_replicate_split elemTy' pre.length post.length]
        rw [show BorShrFracMap.plugCtx (.slice et pre C_i post) F Fh' =
          BorShrFracMap.plugPath (pre.length :: symValCtxPath C_i) F Fh' from rfl]
        iapply (ovsOwnValLoanFracList_plug_at0 env γt (F := F) pre (C_i.plug vh') post
          (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
          vs_pre (repl_i vs') vs_post C_i Fh' (by simp) hvsp hlc) $$ Hmid' Hpre Hpost
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf

omit [LLBCBaseGS GF] in
private theorem cb_live_place_pts_to_uninit (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : _root_.MiniRust.Ty) :
    live_place_pts T env p dq v ty ⊢@{IProp GF} live_place_pts_uninit T env p dq ty := by
  unfold live_place_pts live_place_pts_uninit
  iintro ⟨%bs, _, Hr, _⟩; iexists bs; iexact Hr

/-- Weakening `(evalTyAppPreds ... t).ownPlace γt p (.borrowShr ℓ_w)` to `.bot` for any
    `SymTyAppCompat env τ t` with `ovsStripPatternsCore τ = .ref ρ innerTy rk`. -/
theorem borrows_ownPlace_borrowShr_to_bot
    {env : HiTypeEnv T GF Eff pc} (γt : LLBCThreadId) (p : MrPlace)
    {τ : SymTy} {t : TyApp} {ρ : RegionVar} {innerTy : SymTy} {rk : RefKind}
    (hstrip : ovsStripPatternsCore τ = .ref ρ innerTy rk)
    (hcomp : SymTyAppCompat env τ t) (ℓ_w : LLBC.Loan) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p (.borrowShr ℓ_w) ⊢@{IProp GF}
      (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p .bot := by
  induction hcomp with
  | typeVar hres hrl htrs hgp harg hres_a hsized _ ih =>
    have h1 := evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt p (.borrowShr ℓ_w)
    have h2 := evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt p .bot
    exact h1.1.trans ((ih hstrip).trans h2.2)
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfOwn _ _ _ ih =>
    have h1 := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt p (.borrowShr ℓ_w)
    have h2 := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt p .bot
    iintro H
    rw [h2]; iapply (hfOwn γt p .bot).2
    iapply (ih hstrip)
    iapply (hfOwn γt p (.borrowShr ℓ_w)).1
    rw [← h1]; iexact H
  | patternPoly _ _ _ _ _ _ hfOwn _ _ _ ih =>
    exact (hfOwn γt p (.borrowShr ℓ_w)).1.trans ((ih hstrip).trans (hfOwn γt p .bot).2)
  | patternSym _ _ ih => exact ih (by simpa [ovsStripPatternsCore] using hstrip)
  | refShr hres hrl htrs hgp _ _ =>
    rw [evalTyAppPreds_poly_ownPlace_refShr env.hκ.toInstCtx hres hrl htrs hgp γt p (by intro h; cases h) rfl]
    rw [evalTyAppPreds_poly_ownPlace_bot env.hκ.toInstCtx hres hrl htrs hgp γt p]
    iintro ⟨%ℓ₀, %p', _, Hpts, _⟩
    iapply cb_live_place_pts_to_uninit; iexact Hpts
  | refMut hres hrl htrs hgp _ _ =>
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
    conv => lhs; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]
    iintro %hf; exact False.elim hf
  | @hiResolved _ _ _ H _ hleaf₀ heq₀ hres_hi hsz_hi _ _ _ hown _ _ =>
    iintro Hpl
    ihave H1 := (hown γt p (.borrowShr ℓ_w)).1 $$ Hpl
    icases (H.semInterp.ownPlace_iff_ownVal γt p (.borrowShr ℓ_w) hsz_hi
        (by rfl) (by rfl) (by simp [LLBCVal.hasNoOuterUnsafeCell]) (Or.inr (by simp [LLBCVal.hasNoOuterAdt]))).1 $$ H1 with
      ⟨%mv, Hpts, _, _⟩
    iapply (hown γt p .bot).2
    iapply (H.semInterp.ownPlace_bot γt p hsz_hi).2
    iapply cb_live_place_pts_to_uninit; iexact Hpts
  | _ => cases hstrip

/-- Weakening `(evalTyAppPreds ... t).ownPlace γt p (.borrowRes ℓ_w)` to `.bot` for any
    `SymTyAppCompat env τ t` with `ovsStripPatternsCore τ = .ref ρ innerTy .Mut`. -/
theorem borrows_ownPlace_borrowRes_to_bot
    {env : HiTypeEnv T GF Eff pc} (γt : LLBCThreadId) (p : MrPlace)
    {τ : SymTy} {t : TyApp} {ρ : RegionVar} {innerTy : SymTy}
    (hstrip : ovsStripPatternsCore τ = .ref ρ innerTy .Mut)
    (hcomp : SymTyAppCompat env τ t) (ℓ_w : LLBC.Loan) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p (.borrowRes ℓ_w) ⊢@{IProp GF}
      (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p .bot := by
  induction hcomp with
  | typeVar hres hrl htrs hgp harg hres_a hsized _ ih =>
    have h1 := evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt p (.borrowRes ℓ_w)
    have h2 := evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt p .bot
    exact h1.1.trans ((ih hstrip).trans h2.2)
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfOwn _ _ _ ih =>
    have h1 := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt p (.borrowRes ℓ_w)
    have h2 := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt p .bot
    iintro H
    rw [h2]; iapply (hfOwn γt p .bot).2
    iapply (ih hstrip)
    iapply (hfOwn γt p (.borrowRes ℓ_w)).1
    rw [← h1]; iexact H
  | patternPoly _ _ _ _ _ _ hfOwn _ _ _ ih =>
    exact (hfOwn γt p (.borrowRes ℓ_w)).1.trans ((ih hstrip).trans (hfOwn γt p .bot).2)
  | patternSym _ _ ih => exact ih (by simpa [ovsStripPatternsCore] using hstrip)
  | refMut hres hrl htrs hgp _ _ =>
    rw [evalTyAppPreds_poly_ownPlace_refMut_borrowRes env.hκ.toInstCtx hres hrl htrs hgp γt p ℓ_w]
    rw [evalTyAppPreds_poly_ownPlace_bot env.hκ.toInstCtx hres hrl htrs hgp γt p]
    iintro ⟨%p', Hpts, _⟩
    iapply cb_live_place_pts_to_uninit; iexact Hpts
  | @hiResolved _ τ _ H _ hleaf₀ heq₀ _ _ _ _ _ _ _ _ =>
    exfalso
    have hl : SymTyIsLeafOrOpaque env.krate τ := hleaf₀.of_regionShapeEq heq₀
    cases τ with
    | ref _ _ rk => cases rk <;> simp [ovsStripPatternsCore, SymTyIsLeafOrOpaque] at hstrip hl
    | pattern _ _ => simp only [SymTyIsLeafOrOpaque] at hl
    | _ => simp [ovsStripPatternsCore] at hstrip
  | _ => cases hstrip

/-- Weakening `(evalTyAppPreds ... t).ownPlace γt p (.borrowShr ℓ_f)` (from `.borrowFake`) to `.bot`. -/
theorem borrows_ownPlace_borrowFake_to_bot
    {env : HiTypeEnv T GF Eff pc} (γt : LLBCThreadId) (p : MrPlace)
    {τ : SymTy} {t : TyApp} {ρ : RegionVar} {innerTy : SymTy} {rk : RefKind}
    (hstrip : ovsStripPatternsCore τ = .ref ρ innerTy rk)
    (hcomp : SymTyAppCompat env τ t) (ℓ_f : LLBC.Loan) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p (.borrowShr ℓ_f) ⊢@{IProp GF}
      (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p .bot :=
  borrows_ownPlace_borrowShr_to_bot γt p hstrip hcomp ℓ_f


private theorem cb_symValContainsBorrowShrLeaf_of_extract {Ω : SymState} {h : SymHole} {ℓ : LLBC.Loan} {ty : SymTy}
    (hr : h.read? Ω = some (.borrowShr ℓ ty)) : SymStateContainsBorrowShr Ω ℓ := by
  have hleaf : ∀ C : SymValCtx, symValContainsBorrowShrLeaf ℓ (C.plug (.borrowShr ℓ ty)) := fun C => by
    induction C with
    | hole => exact .borrowShr
    | box _ ih => exact .box ih
    | borrowMut _ _ ih => exact .borrowMut ih
    | loanShr _ _ ih => exact .loanShr ih
    | tuple pre _ post ih => exact .tuple (by simp) ih
    | variant _ _ _ pre _ post ih => exact .variant (by simp) ih
    | array _ pre _ post ih => exact .array (by simp) ih
    | slice _ pre _ post ih => exact .slice (by simp) ih
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp [hx] at hr
    rename_i s; cases s <;> simp at hr; rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
    exact Or.inl ⟨x, _, hx, hleaf C⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp [hu] at hr
    rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
    exact Or.inr (Or.inl ⟨u, _, hu, hleaf C⟩)

private theorem cb_symValContainsBorrowResTy_of_extract {Ω : SymState} {h : SymHole} {ℓ : LLBC.Loan} {ty : SymTy}
    (hr : h.read? Ω = some (.borrowRes ℓ ty)) :
    (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty v) ∨
    (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty v) := by
  have hleaf : ∀ C : SymValCtx, symValContainsBorrowResTy ℓ ty (C.plug (.borrowRes ℓ ty)) := fun C => by
    induction C with
    | hole => exact .borrowRes
    | box _ ih => exact .box ih
    | borrowMut _ _ ih => exact .borrowMut ih
    | loanShr _ _ ih => exact .loanShr ih
    | tuple pre _ post ih => exact .tuple (by simp) ih
    | variant _ _ _ pre _ post ih => exact .variant (by simp) ih
    | array _ pre _ post ih => exact .array (by simp) ih
    | slice _ pre _ post ih => exact .slice (by simp) ih
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp [hx] at hr
    rename_i s; cases s <;> simp at hr; rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
    exact Or.inl ⟨x, _, hx, hleaf C⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp [hu] at hr
    rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
    exact Or.inr ⟨u, _, hu, hleaf C⟩

private theorem cb_extract_borrowShr
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (tb : SymTy) (v_llbc : LLBCVal) :
    ∀ τ : SymTy,
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ tb) τ v_llbc ⊢@{IProp GF}
        ∃ (ρ : RegionVar) (innerTy : SymTy) (pin : ShrLoanPinEntry T GF Eff pc) (ℓ_w : LLBC.Loan) (q : Qp),
          ⌜ovsStripPatternsCore τ = .ref ρ innerTy .Shared ∧
            S.get? (L ℓ) = some pin ∧
            v_llbc = .borrowShr ℓ_w ∧
            F.get? [] ℓ = some q⌝ ∗
          pin.tokOf γt q (L ℓ)
  | .pattern base pat => by
    have hnot : ∀ t ℓ' σ snap, SymVal.borrowShr ℓ tb ≠ .bot t ∧ SymVal.borrowShr ℓ tb ≠ .loanMut ℓ' t ∧
        SymVal.borrowShr ℓ tb ≠ .ignored t ∧ SymVal.borrowShr ℓ tb ≠ .sym σ t ∧
        SymVal.borrowShr ℓ tb ≠ .symB σ t ∧ SymVal.borrowShr ℓ tb ≠ .loanShr ℓ' snap :=
      fun _ _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
    refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.borrowShr ℓ tb) base pat v_llbc hnot).1.trans ?_
    simpa only [ovsStripPatternsCore] using cb_extract_borrowShr env L Γ Γ_symB S γt F ℓ tb v_llbc base
  | .ref ρ innerTy .Shared => by
    cases hS : S.get? (L ℓ) with
    | none =>
      unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hS]
      iintro %hf; exact False.elim hf
    | some pin =>
      refine (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F ℓ tb ρ innerTy v_llbc hS).1.trans ?_
      iintro ⟨%ℓ_w, %q, %⟨hv, hq⟩, _, Htok⟩
      iexists ρ, innerTy, pin, ℓ_w, q
      isplitr; · ipureintro; exact ⟨rfl, rfl, hv, hq⟩
      iexact Htok
  | .ref _ _ .Mut => by
    unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _ | .box _
  | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => by
    unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf

private theorem cb_extract_borrowRes
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (tb : SymTy) (v_llbc : LLBCVal) :
    ∀ τ : SymTy,
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ tb) τ v_llbc ⊢@{IProp GF}
        ∃ (ρ : RegionVar) (innerTy : SymTy) (pin : ShrLoanPinEntry T GF Eff pc) (ℓ_w : LLBC.Loan) (q : Qp),
          ⌜ovsStripPatternsCore τ = .ref ρ innerTy .Mut ∧
            S.get? (L ℓ) = some pin ∧
            v_llbc = .borrowRes ℓ_w ∧
            F.get? [] ℓ = some q⌝ ∗
          pin.tokOf γt q (L ℓ)
  | .pattern base pat => by
    have hnot : ∀ t ℓ' σ snap, SymVal.borrowRes ℓ tb ≠ .bot t ∧ SymVal.borrowRes ℓ tb ≠ .loanMut ℓ' t ∧
        SymVal.borrowRes ℓ tb ≠ .ignored t ∧ SymVal.borrowRes ℓ tb ≠ .sym σ t ∧
        SymVal.borrowRes ℓ tb ≠ .symB σ t ∧ SymVal.borrowRes ℓ tb ≠ .loanShr ℓ' snap :=
      fun _ _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
    refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.borrowRes ℓ tb) base pat v_llbc hnot).1.trans ?_
    simpa only [ovsStripPatternsCore] using cb_extract_borrowRes env L Γ Γ_symB S γt F ℓ tb v_llbc base
  | .ref ρ innerTy .Mut => by
    cases hS : S.get? (L ℓ) with
    | none =>
      unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hS]
      iintro %hf; exact False.elim hf
    | some pin =>
      refine (OwnValLoanFrac_borrowRes_pinned_iff env L Γ Γ_symB S γt F ℓ tb ρ innerTy v_llbc hS).1.trans ?_
      iintro ⟨%ℓ_w, %q, %⟨hv, hq⟩, _, Htok⟩
      iexists ρ, innerTy, pin, ℓ_w, q
      isplitr; · ipureintro; exact ⟨rfl, rfl, hv, hq⟩
      iexact Htok
  | .ref _ _ .Shared => by
    unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _ | .box _
  | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => by
    unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf

private theorem cb_extract_borrowFake
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (tb : SymTy) (v_llbc : LLBCVal) :
    ∀ τ : SymTy,
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowFake tb) τ v_llbc ⊢@{IProp GF}
        ∃ (ρ : RegionVar) (innerTy : SymTy) (rk : RefKind) (ℓ_f : LLBC.Loan) (p_f : MrPlace),
          ⌜ovsStripPatternsCore τ = .ref ρ innerTy rk ∧ v_llbc = .borrowShr ℓ_f⌝ ∗
          (ℓ_f ↦addr p_f)
  | .pattern base pat => by
    have hnot : ∀ t ℓ' σ snap, SymVal.borrowFake tb ≠ .bot t ∧ SymVal.borrowFake tb ≠ .loanMut ℓ' t ∧
        SymVal.borrowFake tb ≠ .ignored t ∧ SymVal.borrowFake tb ≠ .sym σ t ∧
        SymVal.borrowFake tb ≠ .symB σ t ∧ SymVal.borrowFake tb ≠ .loanShr ℓ' snap :=
      fun _ _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩
    refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.borrowFake tb) base pat v_llbc hnot).1.trans ?_
    simpa only [ovsStripPatternsCore] using cb_extract_borrowFake env L Γ Γ_symB S γt F tb v_llbc base
  | .ref ρ innerTy rk => by
    refine (OwnValLoanFrac_borrowFake_iff env L Γ Γ_symB S γt F tb ρ innerTy rk v_llbc).1.trans ?_
    iintro ⟨%ℓ_f, %p_f, %hv, #Haddr⟩
    iexists ρ, innerTy, rk, ℓ_f, p_f
    isplitr; · ipureintro; exact ⟨rfl, hv⟩
    iexact Haddr
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _ | .box _
  | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => by
    unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf

private theorem cb_ownValLoanFrac_ne_bot_of_ne_hole
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    {C : SymValCtx} (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    (v_hole : SymVal) (τ : SymTy) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ .bot ⊢@{IProp GF} ⌜False⌝ := by
  induction τ with
  | pattern base pat ih =>
    have hnot : ∀ t ℓ' σ snap, C.plug v_hole ≠ .bot t ∧ C.plug v_hole ≠ .loanMut ℓ' t ∧
        C.plug v_hole ≠ .ignored t ∧ C.plug v_hole ≠ .sym σ t ∧
        C.plug v_hole ≠ .symB σ t ∧ C.plug v_hole ≠ .loanShr ℓ' snap := fun t ℓ' σ snap => by
      cases C with
      | hole => exact absurd rfl hne
      | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
      | _ => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; cases h)
    exact (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat .bot hnot).1.trans ih
  | ref ρ innerTy rk =>
    cases C with
    | hole => exact absurd rfl hne
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | box _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ =>
      unfold OwnValLoanFrac; dsimp only [SymValCtx.plug]; rw [ownValLoanFracCore.eq_def]
      try (iintro %hf; exact False.elim hf)
    | borrowMut _ _ =>
      unfold OwnValLoanFrac; dsimp only [SymValCtx.plug]; rw [ownValLoanFracCore.eq_def]; dsimp only
      cases rk with
      | Shared => iintro %hf; exact False.elim hf
      | Mut =>
        dsimp only
        split
        · cases env.resolveSem? innerTy with
          | none => iintro %hf; exact False.elim hf
          | some _ => iintro ⟨%_, %_, %_, %hf, _⟩; cases hf
        · iintro %hf; exact False.elim hf
  | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _
  | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
    cases C with
    | hole => exact absurd rfl hne
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | borrowMut _ _ =>
      unfold OwnValLoanFrac; dsimp only [SymValCtx.plug]; rw [ownValLoanFracCore.eq_def]
      try (iintro %hf; exact False.elim hf)
    | box _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ =>
      try (unfold OwnValLoanFrac; dsimp only [SymValCtx.plug]; rw [ownValLoanFracCore.eq_def]
           try dsimp only
           try (split <;> (iintro %hf; exact False.elim hf))
           try (iintro %hf; exact False.elim hf))

private theorem cb_wandListWf_abs_eq {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω Ω' : SymState} (habs : Ω'.abs = Ω.abs) :
    ∀ {ws : List (CallShrRegionWand T GF Eff pc S L γt)}
      {relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)},
      CallShrWandsBag.WandListWf Ω ws relays →
      CallShrWandsBag.WandListWf Ω' ws relays
  | [], _, _ => trivial
  | _ :: _, _, ⟨h1, h2, h3, h4, h5, h6, h7, h8, hwl⟩ => by
    refine ⟨h1, h2, h3, h4, fun p hp hc => ?_, h6, h7, fun p hp hc => ?_, cb_wandListWf_abs_eq habs hwl⟩
    · rcases h5 p hp hc with ⟨⟨A, hA, hAid, sn, hmem⟩ | hrel, hws⟩
      · exact ⟨Or.inl ⟨A, habs ▸ hA, hAid, sn, hmem⟩, hws⟩
      · exact ⟨Or.inr hrel, hws⟩
    · rcases h8 p hp hc with ⟨A, hA, hAid, sn, hmem⟩ | hrel
      · exact Or.inl ⟨A, habs ▸ hA, hAid, sn, hmem⟩
      · exact Or.inr hrel

private theorem cb_localShrLoanLedger_transport_eq
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω Ω' : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (l : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (hcov' : ∀ ℓ', SymHoleHostedLoanShr Ω' ℓ' → SymHoleHostedLoanShr Ω ℓ')
    (hhost_pres : ∀ e ∈ l.entries, ∃ h : SymHole, h.read? Ω' = some (.loanShr e.ℓ_root e.snap))
    (hsum_eq : ∀ e ∈ l.entries,
      stateShrFracSumPhys S.ownsSnapFn env.krate Ω' Γ_symB L F_loc F_anon F_abs e.ℓ_phys complSyms =
        stateShrFracSumPhys S.ownsSnapFn env.krate Ω Γ_symB L F_loc F_anon F_abs e.ℓ_phys complSyms)
    (hshadow_pres : ∀ e ∈ l.entries,
      RootShrShadowed env.krate S.ownsSnapFn Ω' Γ_symB L F_loc F_anon F_abs e.ℓ_root e.ℓ_phys complSyms) :
    ∃ l' : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω' F_loc F_anon F_abs complSyms,
      (l.inv ⊢@{IProp GF} l'.inv) ∧
      l'.entries.map (·.snap) = l.entries.map (·.snap) ∧
      (∀ e' ∈ l'.entries, ∃ e ∈ l.entries,
        e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
        e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧
        e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v) ∧
        (e.q_ret.isSome = true → e'.q_ret.isSome = true)) := by
  let tr : ∀ e ∈ l.entries,
      LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω' F_loc F_anon F_abs complSyms :=
    fun e he =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
        F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
        hosted := hhost_pres e he, hL := e.hL, hS := e.hS
        hsum := by rw [hsum_eq e he]; exact e.hsum
        hshadow := hshadow_pres e he
        unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac }
  let entries' := l.entries.attach.map fun p => tr p.1 p.2
  have hmap_root : entries'.map (·.ℓ_root) = l.entries.map (·.ℓ_root) :=
    cb_attach_map_eq l.entries tr (·.ℓ_root) (·.ℓ_root) (fun _ _ => rfl)
  have hmap_snap : entries'.map (·.snap) = l.entries.map (·.snap) :=
    cb_attach_map_eq l.entries tr (·.snap) (·.snap) (fun _ _ => rfl)
  let l' : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω' F_loc F_anon F_abs complSyms :=
    { entries := entries', nodupRoot := hmap_root ▸ l.nodupRoot
      covers := fun ℓ_r hr => by
        obtain ⟨e, he, rfl⟩ := l.covers ℓ_r (hcov' ℓ_r hr)
        exact ⟨tr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, rfl⟩ }
  refine ⟨l', ?_, hmap_snap, fun e' he' => ?_⟩
  · unfold LocalShrLoanLedger.inv
    exact cb_bigSepL_attach_map_eq l.entries tr (·.retTok) (·.retTok) (fun _ _ => rfl)
  · simp only [l', entries', List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
    rcases he' with ⟨e, he, rfl⟩
    exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩

private theorem cb_absShrLoanLedger_transport_eq
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac} {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {complSyms : List SymId} {cancelledSym : LLBC.Loan → Rat}
    (l : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)
    (habs : Ω'.abs = Ω.abs)
    (hsum_eq : ∀ e ∈ l.entries,
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω' Γ_symB F_loc F_anon F_abs e.ℓ_root complSyms =
        stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω Γ_symB F_loc F_anon F_abs e.ℓ_root complSyms) :
    ∃ l' : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon F_abs shrReqs complSyms cancelledSym,
      (l.inv ⊢@{IProp GF} l'.inv) ∧
      (l'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) =
        (l.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) := by
  let tr : ∀ e ∈ l.entries,
      AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon F_abs shrReqs complSyms cancelledSym :=
    fun e he =>
      { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
        q_ret := e.q_ret, q_tot := e.q_tot
        hosted := habs ▸ e.hosted, hL := e.hL, hS := e.hS
        hq_tot := fun A hA => e.hq_tot A (habs ▸ hA)
        hscaledQtot := e.hscaledQtot
        hsum := by rw [hsum_eq e he]; exact e.hsum }
  let entries' := l.entries.attach.map fun p => tr p.1 p.2
  have hmap_root : entries'.map (·.ℓ_root) = l.entries.map (·.ℓ_root) :=
    cb_attach_map_eq l.entries tr (·.ℓ_root) (·.ℓ_root) (fun _ _ => rfl)
  have hmap_tup : (entries'.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) =
      (l.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) :=
    cb_attach_map_eq l.entries tr (fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (fun _ _ => rfl)
  let l' : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon F_abs shrReqs complSyms cancelledSym :=
    { entries := entries', nodupRoot := hmap_root ▸ l.nodupRoot
      covers := fun ℓ_r hr => by
        obtain ⟨e, he, rfl⟩ := l.covers ℓ_r (by rcases hr with ⟨A, hA, sn, hs⟩; exact ⟨A, habs ▸ hA, sn, hs⟩)
        exact ⟨tr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, rfl⟩ }
  refine ⟨l', ?_, hmap_tup⟩
  unfold AbsShrLoanLedger.inv
  exact cb_bigSepL_attach_map_eq l.entries tr (·.retTok) (·.retTok) (fun _ _ => rfl)

private theorem cb_staticShrLoanReserve_transport_eq
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω Ω' : SymState}
    (res : StaticShrLoanReserve T GF Eff pc sglob S L γt (Ω.crateStaticView sglobSig))
    (hstat_eq : Ω'.staticLoans = Ω.staticLoans) :
    ∃ res' : StaticShrLoanReserve T GF Eff pc sglob S L γt (Ω'.crateStaticView sglobSig),
      res.inv ⊢@{IProp GF} res'.inv := by
  have hv : ∀ ℓ', (Ω'.crateStaticView sglobSig).getStaticLoan? ℓ' =
      (Ω.crateStaticView sglobSig).getStaticLoan? ℓ' := fun ℓ' => by
    simp only [SymState.crateStaticView, SymState.getStaticLoan?, hstat_eq]
  exact ⟨{ entries := res.entries, nodupLoans := res.nodupLoans, staticL := res.staticL
           inView := fun x hx => by rw [hv]; exact res.inView x hx
           covers := fun ℓ' ty' hst => res.covers ℓ' ty' ((hv ℓ').symm ▸ hst) }, .rfl⟩

private theorem cb_localSidecar_covers_of_map
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω Ω' : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt}
    {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {ledger' : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω' F_loc F_anon F_abs complSyms}
    {pins : List (LLBC.Loan × MrPlace)}
    (hcov : side.Covers ledger (some pins))
    (hmap : ∀ e' ∈ ledger'.entries, ∃ e ∈ ledger.entries,
      e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
      e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧
      e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v)) :
    side.Covers ledger' (some pins) := by
  refine ⟨fun e' he' => ?_, hcov.2⟩
  obtain ⟨e, he, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hmap e' he'
  obtain ⟨s, hs, s1, s2, s3, s4, s5, s6, s7, s8⟩ := hcov.1 e he
  exact ⟨s, hs, s1.trans h1, s2.trans h2, s3.trans h3, s4.trans h4, s5.trans h5, s6.trans h6,
    s7.trans h7, fun v => (s8 v).trans (h8 v)⟩

/-- Shared 20-conjunct `CharonStateInterpBody -> CharonStateInterp` repacking engine across
    `endShrBorHole` (`h_bor.write? Ω (.bot ty_bot) = some Ω'`). -/
theorem cb_endShrBorHole_repack_core
    (sc : CharonStateCtx T GF Eff pc krate fd) (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hv_old : (∃ ℓ ty, v_old = .borrowShr ℓ ty) ∨
              (∃ ℓ ty, v_old = .borrowRes ℓ ty) ∨
              (∃ ty, v_old = .borrowFake ty))
    (hlook : h_bor.read? Ω = some v_old)
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (hreorg_one : Aeneas.Sym.ReorgOne krate sc.opaqueAdts Ω Ω')
    (hinj_pres : ExtRootLoanMapInj sc.ext Ω' sc.sglob wit.L)
    (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
      edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
      shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet')
    (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal)
    (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω'
      wit.F_loc wit.F_anon wit.F_abs wit.complSyms)
    (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω'
      wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym)
    (statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig))
    (dynStatRes' : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig wit.S wit.L γt env_exec.vals Ω')
    (hsnap_eq : ledger'.entries.map (·.snap) = wit.ledger.entries.map (·.snap))
    (hloc_map : ∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries,
      e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
      e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧
      e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v) ∧
      (e.q_ret.isSome = true → e'.q_ret.isSome = true))
    (habs_tup : (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) =
      (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))) :
    ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗
    ⌜SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans⌝ ∗
    ⌜CharonWireCoherent Ω env_exec.innerOrigin wit.ectx ∧
      AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω ∧
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec ∧
      (∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true) ∧
      wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins) ∧
      wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit.callShrBag.addrPins) ∧
      CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag ∧
      CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag ∧
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired⌝ ∗
    sc.sglob.inv ∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc' Ω' ∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.anonTy? wit.F_anon llbcAnon' Ω' ∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω' ∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env_exec wit.anonApp? llbcAnon' ∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω' ∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ∗
    wit.callShrBag.inv ∗
    ledger'.inv ∗
    absLedger'.inv ∗
    statRes'.inv ∗
    dynStatRes'.inv ∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ∗
    LoanPlaceBounds T wit.loanTy? ∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω' env_exec extPin₂ := by
  have hv_nol : v_old.hasLoans = false := by
    rcases hv_old with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [SymVal.hasLoans]
  have hv_nols : ∀ ℓ, v_old.containsLoanShr ℓ = false := os_containsLoanShr_imp_hasLoans_false hv_nol
  have habs_eq : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd
  let wit' : CharonStateWit sc γt Ω' env_exec :=
    { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB, S := wit.S
      anonTy? := wit.anonTy?, anonApp? := wit.anonApp?, F_loc := wit.F_loc, F_anon := wit.F_anon
      F_abs := wit.F_abs, complSyms := wit.complSyms, llbcLoc := llbcLoc', llbcAnon := llbcAnon'
      slotRes := wit.slotRes, U := wit.U, ectx := wit.ectx, edges := wit.edges
      shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?
      ledger := ledger', callShrBag := wit.callShrBag
      callShrBagRetPinned := wit.callShrBagRetPinned, callShrBagParkedPinned := wit.callShrBagParkedPinned
      callShrSubpinsPinned := wit.callShrSubpinsPinned
      absLedger := absLedger', statRes := statRes', dynStatRes := dynStatRes'
      extShrRetired := wit.extShrRetired, localShrSide := wit.localShrSide, absShrSide := wit.absShrSide
      placePin := wit.placePin, slotResWit := wit.slotResWit, Γ_symB_free := wit.Γ_symB_free
      F_abs_free := wit.F_abs_free, extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
  iintro ⟨%hwf, %hcoh, %⟨hwire, hpin, huns, hsb, hqret, hlocCov, habsCov, hsymBFree, hfAbsFree, hex⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  iapply (CharonStateInterp_intro wit')
  unfold CharonStateInterpBody
  dsimp only [wit']
  isplitr; · ipureintro; exact hwf.reorgOne hreorg_one
  isplitr; · ipureintro; exact cb_symEnvCoherence_endShrBorHole hcoh hlook hnotInBor.2 hv_nol hupd
  isplitr; · ipureintro; exact hinj_pres
  isplitr
  · ipureintro
    refine ⟨hwire.perm (habs_eq ▸ .refl _), ?_, ?_, ?_, ?_, ?_, ?_, hsymBFree, ?_,
      hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hex⟩
    · rw [hsnap_eq]; exact cb_allShrRefLoansPinned_endShrBorHole hpin hlook hv_nols hupd
    · exact cb_unsizeReadyInv_endShrBorHole huns hlook hv_nols hupd
    · exact cb_symBLeafCoherent_endShrBorHole hsb hlook hv_nols hupd
    · intro e' he'; obtain ⟨e, he, _, _, _, _, _, _, _, _, hqr⟩ := hloc_map e' he'; exact hqr (hqret e he)
    · exact cb_localSidecar_covers_of_map hlocCov fun e' he' =>
        let ⟨e, he, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := hloc_map e' he'; ⟨e, he, h1, h2, h3, h4, h5, h6, h7, h8⟩
    · rw [habs_tup]; exact habsCov
    · have hsub_l := (cb_endShrBorHole_write_bot_sub hlook hupd hv_nols).2.2.2.2.2.2.1
      rcases hfAbsFree with ⟨hpk, ⟨hnodup, hrel⟩, habs_free, hwl⟩
      refine ⟨fun w hw p hp hc => ?_, ⟨hnodup, fun r hr => ?_⟩, fun A hA => habs_free A (habs_eq ▸ hA), cb_wandListWf_abs_eq habs_eq hwl⟩
      · obtain ⟨A, hA, hAid, ty_p, hmem_p⟩ := hpk w hw p hp hc
        exact ⟨A, habs_eq ▸ hA, hAid, ty_p, hmem_p⟩
      · exact ⟨fun hc => (hrel r hr).1 ((mem_allLoans_iff_containsLoan Ω r.ℓ_root).mp
            (hsub_l r.ℓ_root ((mem_allLoans_iff_containsLoan Ω' r.ℓ_root).mpr hc))),
          (hrel r hr).2⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · iexact Hloc
  isplitl [Han]; · iexact Han
  isplitl [Hpoly]; · iexact Hpoly
  isplitl [HanonMut]; · iexact HanonMut
  isplitr; · iexact Hbdp
  isplitl [Hdag]; · iapply (cb_interpAbsDag_endShrBorHole hlook hnotInBor.1 hv_old hv_nols hupd); iexact Hdag
  isplitl [HshrDag]; · iapply (cb_interpAbsShrDagEager_endShrBorHole habs_eq); iexact HshrDag
  iframe Hbag Hled HabsLed Hstat Hdyn Hcomp Hlb Hret

/-- Shared 4-way deposit over `ledger`, `absLedger`, `statRes`, and `dynStatRes` when ending
    `.borrowShr ℓ ty` (`isBorShr = true`) or `.borrowRes ℓ ty` (`isBorShr = false`). -/
theorem cb_endShrBorHole_deposit_4way
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx} (wit : CharonStateWit sc γt Ω env_exec)
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy} {ℓ : LLBC.Loan} {pin : ShrLoanPinEntry T GF Eff pc}
    {q_add : Qp}
    (hv_old : (∃ ty, v_old = .borrowShr ℓ ty) ∨ (∃ ty, v_old = .borrowRes ℓ ty))
    (hlook : h_bor.read? Ω = some v_old) (hns : h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (hcont : Ω.containsLoanShr ℓ) (hS : wit.S.get? (wit.L ℓ) = some pin)
    (hF : (match h_bor with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).get? [] ℓ = some q_add)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (habs_flat : ∀ A ∈ Ω.abs,
      (∀ ℓ' sn, .loanShr ℓ' sn ∈ A.entries → sn.hasLoans = false) ∧
      (∀ ℓ' v, .borrowMut ℓ' v ∈ A.entries → v.hasLoans = false))
    (hinj : ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L)
    (hsym_not_abs : ∀ (e_loc : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
        wit.F_loc wit.F_anon wit.F_abs wit.complSyms),
      (∃ ty, v_old = .borrowShr ℓ ty) →
      e_loc ∈ wit.ledger.entries → e_loc.ℓ_root = ℓ →
      SymStateContainsBorrowShr Ω' ℓ ∨
        RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω' wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ (wit.L ℓ) wit.complSyms)
    (hdyn_disj : (∃ ty, v_old = .borrowShr ℓ ty) →
      (∃ symTy, Ω.getStaticLoan? ℓ = some symTy) →
      (∀ gid e, sc.sglobSig gid = some e → e.loanId ≠ ℓ) →
      ∀ e ∈ wit.ledger.entries, wit.L ℓ ≠ e.ℓ_phys)
    (hres_no_stat : (∃ ty, v_old = .borrowRes ℓ ty) →
      SymHoleHostedLoanShr Ω ℓ ∨ AbsHostedLoanShr Ω ℓ) :
    wit.ledger.inv ∗ wit.absLedger.inv ∗ wit.statRes.inv ∗ wit.dynStatRes.inv ∗ pin.tokOf γt q_add (wit.L ℓ) ⊢@{IProp GF}
      ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω'
          wit.F_loc wit.F_anon wit.F_abs wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω'
          wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym)
        (statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig))
        (dynStatRes' : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig wit.S wit.L γt env_exec.vals Ω'),
        ⌜ledger'.entries.map (·.snap) = wit.ledger.entries.map (·.snap) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries,
            e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
            e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧
            e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v) ∧
            (e.q_ret.isSome = true → e'.q_ret.isSome = true)) ∧
          (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) =
            (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))⌝ ∗
        ledger'.inv ∗ absLedger'.inv ∗ statRes'.inv ∗ dynStatRes'.inv := by
  have hv_sum : (∃ ℓ₀ ty₀, v_old = .borrowShr ℓ₀ ty₀) ∨ (∃ ℓ₀ ty₀, v_old = .borrowRes ℓ₀ ty₀) ∨ (∃ ty₀, v_old = .borrowFake ty₀) :=
    hv_old.elim (fun ⟨ty, h⟩ => Or.inl ⟨ℓ, ty, h⟩) (fun ⟨ty, h⟩ => Or.inr (Or.inl ⟨ℓ, ty, h⟩))
  have hv_nol : v_old.hasLoans = false := by rcases hv_old with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [SymVal.hasLoans]
  have hv_nols : ∀ ℓ', v_old.containsLoanShr ℓ' = false := os_containsLoanShr_imp_hasLoans_false hv_nol
  have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd
  have hstat_eq : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hupd
  have hcov_loc : ∀ ℓ', SymHoleHostedLoanShr Ω' ℓ' → SymHoleHostedLoanShr Ω ℓ' :=
    cb_endShrBorHole_write_bot_sub hlook hupd hv_nols |>.2.2.2.2.2.2.2.2.2.1
  let F_hole := match h_bor with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C
  have hsymB_in_L : ∀ C : SymValCtx, C.insideLoanShr = false → ∀ ℓ_p,
      valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p (C.plug v_old) =
        valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p (C.plug (.bot ty_bot)) :=
    fun C _ ℓ_p => cb_valSymBShrFracSum_plug_bot_eq _ _ _ hv_sum ℓ_p C
  have hsymB_in_id : ∀ C : SymValCtx, C.insideLoanShr = false → ∀ ℓ_r,
      valSymBShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) wit.Γ_symB id ℓ_r (C.plug v_old) =
        valSymBShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) wit.Γ_symB id ℓ_r (C.plug (.bot ty_bot)) :=
    fun C _ ℓ_r => cb_valSymBShrFracSum_plug_bot_eq _ _ _ hv_sum ℓ_r C
  have hphys_shift : ∀ ℓ_p,
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms =
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω' wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms +
          (if wit.L ℓ == ℓ_p then q_add.val else 0) := fun ℓ_p => by
    have hcon := cb_stateShrFracSumPhys_write_bot (krate := sc.env.krate) wit.S.ownsSnapFn wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs wit.complSyms
      hlook hns hupd hsymB_in_L ℓ_p
    cases h_bor with
    | localHole x C =>
      have hv_val : valShrFracSum wit.S.ownsSnapFn wit.L ((wit.F_loc x).atCtx C) ℓ_p v_old =
          if wit.L ℓ == ℓ_p then q_add.val else 0 := by
        rcases hv_old with ⟨ty, rfl⟩ | ⟨ty, rfl⟩ <;> rw [valShrFracSum.eq_def] <;> simp [hF]
      simpa only [hv_val] using hcon
    | anonHole u C =>
      have hv_val : valShrFracSum wit.S.ownsSnapFn wit.L ((wit.F_anon u).atCtx C) ℓ_p v_old =
          if wit.L ℓ == ℓ_p then q_add.val else 0 := by
        rcases hv_old with ⟨ty, rfl⟩ | ⟨ty, rfl⟩ <;> rw [valShrFracSum.eq_def] <;> simp [hF]
      simpa only [hv_val] using hcon
  have hsym_shift : ∀ ℓ_r,
      stateShrFracSumSym (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms =
        stateShrFracSumSym (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) sc.env.krate Ω' wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms +
          (if ℓ == ℓ_r then q_add.val else 0) := fun ℓ_r => by
    have hcon := cb_stateShrFracSumSym_write_bot (krate := sc.env.krate) (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs wit.complSyms
      hlook hns hupd hsymB_in_id ℓ_r
    cases h_bor with
    | localHole x C =>
      have hv_val : valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ((wit.F_loc x).atCtx C) ℓ_r v_old =
          if ℓ == ℓ_r then q_add.val else 0 := by
        rcases hv_old with ⟨ty, rfl⟩ | ⟨ty, rfl⟩ <;> rw [valShrFracSum.eq_def] <;> simp [hF]
      simpa only [hv_val] using hcon
    | anonHole u C =>
      have hv_val : valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ((wit.F_anon u).atCtx C) ℓ_r v_old =
          if ℓ == ℓ_r then q_add.val else 0 := by
        rcases hv_old with ⟨ty, rfl⟩ | ⟨ty, rfl⟩ <;> rw [valShrFracSum.eq_def] <;> simp [hF]
      simpa only [hv_val] using hcon
  have hroot_other_shadow : ∀ (e : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
      wit.F_loc wit.F_anon wit.F_abs wit.complSyms), e.ℓ_root ≠ ℓ →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω' wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs e.ℓ_root e.ℓ_phys wit.complSyms :=
    fun e hne => cb_rootShrShadowed_of_write_bot hlook hns hupd (fun h => by
      rcases hv_old with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h; exact hne rfl) hv_sum e.hshadow
  have hhost_loc_pres : ∀ (e : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
      wit.F_loc wit.F_anon wit.F_abs wit.complSyms), ∃ h : SymHole, h.read? Ω' = some (.loanShr e.ℓ_root e.snap) := fun e => by
    obtain ⟨h_l, hr_l⟩ := e.hosted
    have hr' := cb_holeAdapt_read? (cb_old_is_not_container hv_sum) hlook hupd h_l (.loanShr e.ℓ_root e.snap) hr_l
    rcases hr' with ⟨hr_new, _⟩ | ⟨Ct, hv, _, hr_new, hct_ns⟩
    · exact ⟨cbHoleAdapt (.bot ty_bot) h_bor h_l, hr_new⟩
    · cases Ct with
      | hole => rcases hv_old with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hv
      | loanShr _ _ => have hf := hct_ns hns; simp [SymValCtx.insideLoanShr] at hf
      | box _ | borrowMut _ _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ => simp [SymValCtx.plug] at hv
  let mkLocOther : ∀ e ∈ wit.ledger.entries, e.ℓ_root ≠ ℓ → wit.L ℓ ≠ e.ℓ_phys →
      LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon wit.F_abs wit.complSyms :=
    fun e _ hne_r hne_p =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
        F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
        hosted := hhost_loc_pres e, hL := e.hL, hS := e.hS
        hsum := by
          have hs := hphys_shift e.ℓ_phys
          simp only [beq_false_of_ne hne_p, Bool.false_eq_true, ↓reduceIte, Rat.add_zero] at hs
          rw [← hs]; exact e.hsum
        hshadow := hroot_other_shadow e hne_r
        unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac }
  have mkAbsNe : ∀ (hno : ¬ AbsHostedLoanShr Ω ℓ),
      ∃ absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω'
          wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym,
        (wit.absLedger.inv ⊢@{IProp GF} absLedger'.inv) ∧
        (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) =
          (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) := fun hno =>
    cb_absShrLoanLedger_transport_eq wit.absLedger habs fun e _ => by
      have hne : e.ℓ_root ≠ ℓ := fun heq => hno (heq ▸ let ⟨A, hA, _, sn, hs⟩ := e.hosted; ⟨A, hA, sn, hs⟩)
      have hs := hsym_shift e.ℓ_root
      simp only [beq_false_of_ne hne.symm, Bool.false_eq_true, ↓reduceIte, Rat.add_zero] at hs
      exact hs.symm
  have mkLocNe : (∀ e ∈ wit.ledger.entries, e.ℓ_root ≠ ℓ ∧ wit.L ℓ ≠ e.ℓ_phys) →
      ∃ ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω'
          wit.F_loc wit.F_anon wit.F_abs wit.complSyms,
        (wit.ledger.inv ⊢@{IProp GF} ledger'.inv) ∧
        ledger'.entries.map (·.snap) = wit.ledger.entries.map (·.snap) ∧
        (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries,
          e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
          e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧
          e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v) ∧
          (e.q_ret.isSome = true → e'.q_ret.isSome = true)) := fun hdis =>
    cb_localShrLoanLedger_transport_eq wit.ledger hcov_loc (fun e _ => hhost_loc_pres e)
      (fun e he => by
        have hs := hphys_shift e.ℓ_phys
        simp only [beq_false_of_ne (hdis e he).2, Bool.false_eq_true, ↓reduceIte, Rat.add_zero] at hs
        exact hs.symm)
      (fun e he => hroot_other_shadow e (hdis e he).1)
  have hstat_res_eq := cb_staticShrLoanReserve_transport_eq wit.statRes hstat_eq
  have hdyn_res_eq : ∃ res' : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig
        wit.S wit.L γt env_exec.vals Ω', wit.dynStatRes.inv ⊢@{IProp GF} res'.inv :=
    DynStaticShrLoanReserve.transport_congr wit.dynStatRes
      (fun ℓ' ty' hst _ => by simpa [SymState.getStaticLoan?, hstat_eq] using hst)
      (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => e.hstat) wit.dynStatRes.statUniq
  rcases borrows_shrLoan_four_way_partition (sglobSig := sc.sglobSig) hwf
      (fun A hA e he => ⟨fun _ _ h => (habs_flat A hA).1 _ _ (h ▸ he), fun _ _ h => (habs_flat A hA).2 _ _ (h ▸ he)⟩) hcont with
    ⟨hhost, hnoabs, _⟩ | ⟨hhost, hnoloc, _⟩ | ⟨⟨symTy, hstat⟩, hnoloc, hnoabs⟩ | ⟨⟨symTy, hdyn⟩, hnonGlob, hnoloc, hnoabs⟩
  · -- Arm 1: `SymHoleHostedLoanShr Ω ℓ`
    obtain ⟨e_hit, he_hit, hr_hit, ledger', hled_upd, hsnap_eq, hloc_map⟩ :=
      LocalShrLoanLedger.deposit_at wit.ledger ℓ hhost q_add
        (fun e he hne => mkLocOther e he hne fun hLp =>
          hne (hinj.rootInj ℓ e.ℓ_root (Or.inl hhost) (Or.inl e.hostedShr) (hLp.trans e.hL.symm)).symm)
        (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩) hcov_loc
        (fun e he hr =>
          let hshadow' : RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω' wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs e.ℓ_root e.ℓ_phys wit.complSyms := by
            rcases hv_old with ⟨ty, hvs⟩ | ⟨ty, hvs⟩
            · rcases hsym_not_abs e ⟨ty, hvs⟩ he hr with hhas | hs_sh
              · refine hr ▸ ⟨⟨?_, ?_, ?_, Or.inr hhas⟩, ⟨fun _ _ _ => Or.inr hhas, ?_⟩⟩
                · exact fun _ _ _ => Or.inr hhas
                · exact fun _ _ _ => Or.inr hhas
                · exact fun _ _ => Or.inr hhas
                · intro ℓ_v hne hL
                  have hz := e.hshadow.2.2 ℓ_v (hr ▸ hne) hL
                  have hle := cb_stateResOnlyFracSum_write_bot_le
                    (ownsSnap := fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) (L := id)
                    (F_loc := wit.F_loc) (F_anon := wit.F_anon) (F_abs := wit.F_abs) hlook hns hupd ℓ_v
                  have hnn := stateResOnlyFracSum_nonneg (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) Ω' id wit.F_loc wit.F_anon wit.F_abs ℓ_v
                  grind
              · have hLp : wit.L ℓ = e.ℓ_phys := hr ▸ e.hL
                rw [hr]; exact hLp ▸ hs_sh
            · exact cb_rootShrShadowed_of_write_bot hlook hns hupd (fun h => by rw [hvs] at h; cases h) hv_sum e.hshadow
          let hsum' : optQpVal (some (match e.q_ret with | some q => q + q_add | none => q_add)) +
              stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω' wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs e.ℓ_phys wit.complSyms = 1 := by
            have hs := hphys_shift e.ℓ_phys
            have hLp : wit.L ℓ = e.ℓ_phys := hr ▸ e.hL
            simp only [hLp, beq_self_eq_true, ↓reduceIte] at hs
            have h1 := e.hsum
            cases hqr : e.q_ret with
            | none => rw [hqr] at h1; simp only [optQpVal_none, optQpVal_some] at h1 ⊢; grind
            | some q => rw [hqr] at h1; simp only [optQpVal_some] at h1 ⊢; grind
          ⟨{ ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
             place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin
             q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add)
             F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
             hosted := hhost_loc_pres e, hL := e.hL, hS := e.hS, hsum := hsum', hshadow := hshadow'
             unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac },
           LocalShrLoanLedgerEntry.deposit e q_add _ e.hL e.hS hsum' hshadow' e.unshareWand e.ownSnapToFrac,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩)
    obtain ⟨absLedger', habs_upd, habs_tup⟩ := mkAbsNe hnoabs
    obtain ⟨statRes', hstat_upd⟩ := hstat_res_eq
    obtain ⟨dynStatRes', hdyn_upd⟩ := hdyn_res_eq
    have hpin_eq : e_hit.pin = pin ∧ e_hit.ℓ_phys = wit.L ℓ := by
      have hL_eq : e_hit.ℓ_phys = wit.L ℓ := e_hit.hL.symm.trans (congrArg wit.L hr_hit)
      have hS_e := e_hit.hS; rw [hL_eq, hS] at hS_e; cases hS_e; exact ⟨rfl, hL_eq⟩
    iintro ⟨Hled, HabsLed, Hstat, Hdyn, Htok⟩
    iexists ledger', absLedger', statRes', dynStatRes'
    isplitr; · ipureintro; exact ⟨hsnap_eq, hloc_map, habs_tup⟩
    isplitl [Hled Htok]
    · iapply hled_upd; rw [hpin_eq.1, hpin_eq.2]; iframe Hled Htok
    isplitl [HabsLed]; · iapply habs_upd; iexact HabsLed
    isplitl [Hstat]; · iapply hstat_upd; iexact Hstat
    · iapply hdyn_upd; iexact Hdyn
  · -- Arm 2: `AbsHostedLoanShr Ω ℓ`
    obtain ⟨e_hit, he_hit, hr_hit, absLedger', habs_upd, habs_tup⟩ :=
      AbsShrLoanLedger.deposit_at wit.absLedger ℓ hhost q_add
        (fun e _ hne =>
          { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
            q_ret := e.q_ret, q_tot := e.q_tot, hosted := habs ▸ e.hosted, hL := e.hL, hS := e.hS
            hq_tot := fun A hA => e.hq_tot A (habs ▸ hA), hscaledQtot := e.hscaledQtot
            hsum := by
              have hs := hsym_shift e.ℓ_root
              simp only [beq_false_of_ne hne.symm, Bool.false_eq_true, ↓reduceIte, Rat.add_zero] at hs
              rw [← hs]; exact e.hsum })
        (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (fun ℓ' ⟨A, hA, sn, hs⟩ => ⟨A, habs ▸ hA, sn, hs⟩)
        (fun e _ hr =>
          let hsum' : optQpVal (some (match e.q_ret with | some q => q + q_add | none => q_add)) +
              stateShrFracSumSym (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) sc.env.krate Ω' wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs e.ℓ_root wit.complSyms +
              wit.callShrBag.cancelledFracSym e.ℓ_root = e.q_tot.val := by
            have hs := hsym_shift e.ℓ_root
            simp only [hr, beq_self_eq_true, ↓reduceIte] at hs
            have h1 := e.hsum
            cases hqr : e.q_ret with
            | none => rw [hqr] at h1; simp only [optQpVal_none, optQpVal_some] at h1 ⊢; grind
            | some q => rw [hqr] at h1; simp only [optQpVal_some] at h1 ⊢; grind
          ⟨{ aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
             q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add)
             q_tot := e.q_tot, hosted := habs ▸ e.hosted, hL := e.hL, hS := e.hS
             hq_tot := fun A hA => e.hq_tot A (habs ▸ hA), hscaledQtot := e.hscaledQtot, hsum := hsum' },
           AbsShrLoanLedgerEntry.deposit e q_add e.q_tot e.hL (habs ▸ e.hosted)
             (fun A hA => e.hq_tot A (habs ▸ hA)) e.hscaledQtot hsum',
           rfl, rfl, rfl, rfl⟩)
    obtain ⟨ledger', hled_upd, hsnap_eq, hloc_map⟩ := mkLocNe fun e _ =>
      ⟨fun heq => hnoloc (heq ▸ e.hostedShr),
       fun hLp => hinj.symAbsPhysDisj e.ℓ_root ℓ e.hostedShr hhost (e.hL.trans hLp.symm)⟩
    obtain ⟨statRes', hstat_upd⟩ := hstat_res_eq
    obtain ⟨dynStatRes', hdyn_upd⟩ := hdyn_res_eq
    have hpin_eq : e_hit.pin = pin ∧ e_hit.ℓ_phys = wit.L ℓ := by
      have hL_eq : e_hit.ℓ_phys = wit.L ℓ := e_hit.hL.symm.trans (congrArg wit.L hr_hit)
      have hS_e := e_hit.hS; rw [hL_eq, hS] at hS_e; cases hS_e; exact ⟨rfl, hL_eq⟩
    iintro ⟨Hled, HabsLed, Hstat, Hdyn, Htok⟩
    iexists ledger', absLedger', statRes', dynStatRes'
    isplitr; · ipureintro; exact ⟨hsnap_eq, hloc_map, habs_tup⟩
    isplitl [Hled]; · iapply hled_upd; iexact Hled
    isplitl [HabsLed Htok]; · iapply habs_upd; rw [hpin_eq.1, hpin_eq.2]; iframe HabsLed Htok
    isplitl [Hstat]; · iapply hstat_upd; iexact Hstat
    · iapply hdyn_upd; iexact Hdyn
  · -- Arm 3: `(Ω.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some symTy`
    rcases hv_old with ⟨_, _⟩ | ⟨ty, hvs⟩
    · obtain ⟨statRes', hstat_upd⟩ := StaticShrLoanReserve.deposit wit.statRes hstat hS q_add hstat_eq
      obtain ⟨⟨p_st, ep_st⟩, hmem_st, hp_eq⟩ := wit.statRes.covers ℓ symTy hstat
      have hLℓ : wit.L ℓ = ℓ := by have hl := wit.statRes.staticL ⟨p_st, ep_st⟩ hmem_st; rw [hp_eq] at hl; exact hl
      have hnon_st : ∀ e ∈ wit.ledger.entries, e.ℓ_root ≠ ℓ ∧ wit.L ℓ ≠ e.ℓ_phys := fun e _ => by
        refine ⟨fun heq => hnoloc (heq ▸ e.hostedShr), fun hLp => ?_⟩
        cases ep_st with
        | unmaterialized eg hmeg hleg _ hunp =>
          have h1 := hp_eq; have heq : eg.staticLoan = ℓ := hleg.trans (congrArg Prod.fst h1)
          exact hinj.nonStaticDisj e.ℓ_root (Or.inl e.hostedShr) eg hmeg (e.hL.trans hLp.symm |>.trans (hLℓ.trans heq.symm))
        | pinned eg hmeg hleg _ _ _ _ _ =>
          have h1 := hp_eq; have heq : eg.staticLoan = ℓ := hleg.trans (congrArg Prod.fst h1)
          exact hinj.nonStaticDisj e.ℓ_root (Or.inl e.hostedShr) eg hmeg (e.hL.trans hLp.symm |>.trans (hLℓ.trans heq.symm))
      obtain ⟨ledger', hled_upd, hsnap_eq, hloc_map⟩ := mkLocNe hnon_st
      obtain ⟨absLedger', habs_upd, habs_tup⟩ := mkAbsNe hnoabs
      obtain ⟨dynStatRes', hdyn_upd⟩ := hdyn_res_eq
      iintro ⟨Hled, HabsLed, Hstat, Hdyn, Htok⟩
      iexists ledger', absLedger', statRes', dynStatRes'
      isplitr; · ipureintro; exact ⟨hsnap_eq, hloc_map, habs_tup⟩
      isplitl [Hled]; · iapply hled_upd; iexact Hled
      isplitl [HabsLed]; · iapply habs_upd; iexact HabsLed
      isplitl [Hstat Htok]; · iapply hstat_upd; iframe Hstat Htok
      · iapply hdyn_upd; iexact Hdyn
    · exfalso; rcases hres_no_stat ⟨ty, hvs⟩ with h | h <;> first | exact hnoloc h | exact hnoabs h
  · -- Arm 4: DynStatic (`Ω.getStaticLoan? ℓ = some symTy ∧ ∀ gid e, sglobSig gid = some e → e.loanId ≠ ℓ`)
    rcases hv_old with ⟨ty, hvs⟩ | ⟨ty, hvs⟩
    · obtain ⟨dynStatRes', hdyn_upd⟩ := DynStaticShrLoanReserve.deposit wit.dynStatRes hdyn hnonGlob hS q_add hstat_eq
      have hdisj_l := hdyn_disj ⟨ty, hvs⟩ ⟨symTy, hdyn⟩ hnonGlob
      obtain ⟨ledger', hled_upd, hsnap_eq, hloc_map⟩ := mkLocNe fun e he =>
        ⟨fun heq => hnoloc (heq ▸ e.hostedShr), hdisj_l e he⟩
      obtain ⟨absLedger', habs_upd, habs_tup⟩ := mkAbsNe hnoabs
      obtain ⟨statRes', hstat_upd⟩ := hstat_res_eq
      iintro ⟨Hled, HabsLed, Hstat, Hdyn, Htok⟩
      iexists ledger', absLedger', statRes', dynStatRes'
      isplitr; · ipureintro; exact ⟨hsnap_eq, hloc_map, habs_tup⟩
      isplitl [Hled]; · iapply hled_upd; iexact Hled
      isplitl [HabsLed]; · iapply habs_upd; iexact HabsLed
      isplitl [Hstat]; · iapply hstat_upd; iexact Hstat
      · iapply hdyn_upd; iframe Hdyn Htok
    · exfalso; rcases hres_no_stat ⟨ty, hvs⟩ with h | h <;> first | exact hnoloc h | exact hnoabs h

private theorem cb_plugCtx_atCtx_self (F : BorShrFracMap) (C : SymValCtx) :
    F.plugCtx C (F.atCtx C) = F := by
  have hg : (F.plugCtx C (F.atCtx C)).get? = F.get? :=
    funext fun p => funext fun ℓ => BorShrFracMap.plugCtx_atCtx_self C F p ℓ
  cases h₁ : F.plugCtx C (F.atCtx C)
  cases F
  rw [h₁] at hg
  exact congrArg BorShrFracMap.mk hg

private theorem cb_lupd1_mono {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {P Q : IProp GF} :
    ⊢@{IProp GF} (P -∗ Q) -∗ LUpd1 κ γt γf E F P -∗ LUpd1 κ γt γf E F Q := by
  rw [← LUpd1Steps_zero_eq]; exact LUpd1Steps_mono 0 κ γt γf

private theorem cb_lupd1_bind {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {P Q : IProp GF} :
    LUpd1 κ γt γf E F P -∗ (P -∗ LUpd1 κ γt γf E F Q) -∗ LUpd1 κ γt γf E F Q := by
  simp only [← LUpd1Steps_zero_eq]; exact LUpd1Steps_trans (n₁ := 0) (n₂ := 0) κ γt γf

/-- Shared hole-update engine (`OwnLocalSlots`, `OwnAnonSlots`, `OwnAnonPolyVals`, `AnonMutPayloads`,
    `BoxDerefPtrCoherence`) for ending `.borrowShr ℓ ty`, `.borrowRes ℓ ty`, or `.borrowFake ty`
    at `h_bor` (`h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false`), handling all 3
    structural cases (`localHole x C`, Mode-A `anonHole u C`, Mode-B `anonHole u C`). -/
theorem cb_endShrBorHole_hole_update
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId} {γf : GName}
    {fr : StackFrame (BasicMem T)}
    {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx} (wit : CharonStateWit sc γt Ω env_exec)
    (hSlCoh : CbSliceSemBridgeCoh sc.env)
    (huns_only_slice : ∀ τ_u, isUnsizedTarget sc.env τ_u = true → ∃ el, ovsStripPatternsCore τ_u = .slice el)
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hv_old : (∃ ℓ ty, v_old = .borrowShr ℓ ty) ∨
              (∃ ℓ ty, v_old = .borrowRes ℓ ty) ∨
              (∃ ty, v_old = .borrowFake ty))
    (hlook : h_bor.read? Ω = some v_old)
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (hloc_compat : ∀ x C τ_x pty,
      h_bor = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) →
      sc.localTy? x = some τ_x → sc.localPty? x = some pty →
      SymTyAppCompat sc.env τ_x (TyApp.ofPoly sc.env.hκ.toInstCtx pty))
    (hmodeB : ∀ u C τ_u t_u,
      h_bor = .anonHole u C → C ≠ .hole → wit.anonTy? u = some τ_u → wit.anonApp? u = some t_u →
      cbHasAddrHop C = true) :
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal),
          OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc' Ω' ∗
          OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon' Ω' ∗
          OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω' ∗
          AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env_exec wit.anonApp? llbcAnon' ∗
          BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω' ∗
          match v_old with
          | .borrowShr ℓ _ =>
            iprop(∃ (pin : ShrLoanPinEntry T GF Eff pc) (q : Qp),
              ⌜wit.S.get? (wit.L ℓ) = some pin ∧
                (match h_bor with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).get? [] ℓ = some q⌝ ∗
              pin.tokOf γt q (wit.L ℓ))
          | .borrowRes ℓ _ =>
            iprop(∃ (pin : ShrLoanPinEntry T GF Eff pc) (q : Qp),
              ⌜wit.S.get? (wit.L ℓ) = some pin ∧
                (match h_bor with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).get? [] ℓ = some q⌝ ∗
              pin.tokOf γt q (wit.L ℓ))
          | .borrowFake _ => iprop(emp)) := by
  have hv_nol : v_old.hasLoans = false := by
    rcases hv_old with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [SymVal.hasLoans]
  let tokOfHole : BorShrFracMap → IProp GF := fun F_s =>
    match v_old with
    | .borrowShr ℓ _ => iprop(∃ pin q, ⌜wit.S.get? (wit.L ℓ) = some pin ∧ F_s.get? [] ℓ = some q⌝ ∗ pin.tokOf γt q (wit.L ℓ))
    | .borrowRes ℓ _ => iprop(∃ pin q, ⌜wit.S.get? (wit.L ℓ) = some pin ∧ F_s.get? [] ℓ = some q⌝ ∗ pin.tokOf γt q (wit.L ℓ))
    | .borrowFake _ => iprop(emp)
  have hweak_noPlace : ∀ (τ_s : SymTy) (F_s : BorShrFracMap) (v_sub : LLBCVal),
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s v_old τ_s v_sub ⊢@{IProp GF}
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s (.bot ty_bot) τ_s .bot ∗ tokOfHole F_s := by
    intro τ_s F_s v_sub
    have Hbot : ⊢@{IProp GF} OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s (.bot ty_bot) τ_s .bot := by
      iapply (OwnValLoanFrac_bot_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s ty_bot τ_s .bot).mpr
      ipureintro; rfl
    rcases hv_old with ⟨ℓ, ty, hvs⟩ | ⟨ℓ, ty, hvs⟩ | ⟨ty, hvs⟩ <;> subst hvs
    · iintro Hfr
      icases (cb_extract_borrowShr sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s ℓ ty v_sub τ_s) $$ Hfr with
        ⟨%_, %_, %pin, %ℓ_w, %q, %⟨_, hS, _, hq⟩, Htok⟩
      isplitr; · iapply Hbot
      dsimp only [tokOfHole]; iexists pin, q; isplitr; · { ipureintro; exact ⟨hS, hq⟩ }; iexact Htok
    · iintro Hfr
      icases (cb_extract_borrowRes sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s ℓ ty v_sub τ_s) $$ Hfr with
        ⟨%_, %_, %pin, %ℓ_w, %q, %⟨_, hS, _, hq⟩, Htok⟩
      isplitr; · iapply Hbot
      dsimp only [tokOfHole]; iexists pin, q; isplitr; · { ipureintro; exact ⟨hS, hq⟩ }; iexact Htok
    · iintro Hfr
      icases (cb_extract_borrowFake sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s ty v_sub τ_s) $$ Hfr with
        ⟨%_, %_, %_, %_, %_, _, _⟩
      isplitr; · iapply Hbot
      dsimp only [tokOfHole]; itrivial
  have hweak_hole : ∀ (p : MrPlace) (τ_s : SymTy) (t_s : TyApp)
      (F_s : BorShrFracMap) (v_sub : LLBCVal),
      SymTyAppCompat sc.env τ_s t_s →
      (evalTyAppPreds sc.env.hκ.toInstCtx t_s).ownPlace γt p v_sub ∗
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s v_old τ_s v_sub ⊢@{IProp GF}
      (evalTyAppPreds sc.env.hκ.toInstCtx t_s).ownPlace γt p .bot ∗
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s (.bot ty_bot) τ_s .bot ∗
      tokOfHole F_s := by
    intro p τ_s t_s F_s v_sub hcomp
    have Hbot : ⊢@{IProp GF} OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s (.bot ty_bot) τ_s .bot := by
      iapply (OwnValLoanFrac_bot_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s ty_bot τ_s .bot).mpr
      ipureintro; rfl
    rcases hv_old with ⟨ℓ, ty, hvs⟩ | ⟨ℓ, ty, hvs⟩ | ⟨ty, hvs⟩ <;> subst hvs
    · iintro ⟨Hpl, Hfr⟩
      icases (cb_extract_borrowShr sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s ℓ ty v_sub τ_s) $$ Hfr with
        ⟨%ρ, %innerTy, %pin, %ℓ_w, %q, %⟨hstrip, hS, hv_eq, hq⟩, Htok⟩
      subst hv_eq
      ihave Hpl' := borrows_ownPlace_borrowShr_to_bot γt p hstrip hcomp ℓ_w $$ Hpl
      isplitl [Hpl']; · iexact Hpl'
      isplitr; · iapply Hbot
      dsimp only [tokOfHole]; iexists pin, q; isplitr; · { ipureintro; exact ⟨hS, hq⟩ }; iexact Htok
    · iintro ⟨Hpl, Hfr⟩
      icases (cb_extract_borrowRes sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s ℓ ty v_sub τ_s) $$ Hfr with
        ⟨%ρ, %innerTy, %pin, %ℓ_w, %q, %⟨hstrip, hS, hv_eq, hq⟩, Htok⟩
      subst hv_eq
      ihave Hpl' := borrows_ownPlace_borrowRes_to_bot γt p hstrip hcomp ℓ_w $$ Hpl
      isplitl [Hpl']; · iexact Hpl'
      isplitr; · iapply Hbot
      dsimp only [tokOfHole]; iexists pin, q; isplitr; · { ipureintro; exact ⟨hS, hq⟩ }; iexact Htok
    · iintro ⟨Hpl, Hfr⟩
      icases (cb_extract_borrowFake sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s ty v_sub τ_s) $$ Hfr with
        ⟨%ρ, %innerTy, %rk, %ℓ_f, %p_f, %⟨hstrip, hv_eq⟩, _⟩
      subst hv_eq
      ihave Hpl' := borrows_ownPlace_borrowFake_to_bot γt p hstrip hcomp ℓ_f $$ Hpl
      isplitl [Hpl']; · iexact Hpl'
      isplitr; · iapply Hbot
      dsimp only [tokOfHole]; itrivial
  have hctx_pres_refl : ∀ C : SymValCtx,
      OvsCtxPreserves C wit.L wit.L wit.Γ wit.Γ wit.Γ_symB wit.Γ_symB wit.S wit.S := fun _ =>
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
     fun _ _ => rfl⟩
  cases h_bor with
  | localHole x C =>
    have hx_dest : ∃ v_r, Ω.getLocal? x = some (.live v_r) ∧ v_r = C.plug v_old ∧
        Ω' = Ω.setLocal x (.live (C.plug (.bot ty_bot))) := by
      simp only [SymHole.read?, SymHole.write?] at hlook hupd
      cases hx : Ω.getLocal? x <;> simp [hx] at hlook hupd
      rename_i sl; cases sl <;> simp at hlook hupd
      rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
      rcases hupd with ⟨_, hupd⟩; exact ⟨_, rfl, rfl, hupd.symm⟩
    obtain ⟨v_r, hx, rfl, rfl⟩ := hx_dest
    have han_eq : (Ω.setLocal x (.live (C.plug (.bot ty_bot)))).anons = Ω.anons := rfl
    iintro ⟨Hloc, Han, Hpoly, HanonMut, #Hbdp⟩
    by_cases hndg : x ≠ 1 ∨ sc.dropRoot? = none
    · cases hty : sc.localTy? x with
      | none =>
        iexfalso
        icases (OwnLocalSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
          sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx) $$ Hloc with ⟨Hx, _⟩
        have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, h2⟩ => by
          rcases hndg with h | h; exact h h1; rw [h] at h2; cases h2
        irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty]; iintro %hf; exact False.elim hf
      | some τ_x =>
        cases hpty : sc.localPty? x with
        | none =>
          iexfalso
          icases (OwnLocalSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
            sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx) $$ Hloc with ⟨Hx, _⟩
          have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, h2⟩ => by
            rcases hndg with h | h; exact h h1; rw [h] at h2; cases h2
          irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty, hpty]; iintro %hf; exact False.elim hf
        | some pty =>
          have hcomp := hloc_compat x C τ_x pty rfl hndg hty hpty
          iapply (cb_lupd1_bind sc.env.hκ.toInstCtx γt γf) $$ [Hloc] [Han Hpoly HanonMut]
          · iapply (lupd_locals_ownValPlace_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
              wit.F_loc wit.llbcLoc (E := ⊤) (F := ↑unsyncN) Ω hndg hx hty hpty)
            iexact Hloc
          iintro ⟨%id, %ba, %sz, %al, %rty, _, _, _, Hvp, Hclose⟩
          irevert Hvp; unfold OwnValPlace ownValPlace; iintro Hvp
          icases Hvp with ⟨Hfrac, Hpl⟩
          icases (borrows_placed_hole_focus_acc sc.env hSlCoh huns_only_slice
              wit.L wit.Γ wit.Γ_symB wit.S γt (C := C) hnotInBor.2 hcomp rfl) $$ [Hpl Hfrac] with
            (⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hcomp', _, _, _, _, hsh⟩, Ht', Hfr_sub, Hw⟩ |
             ⟨%C_o, %ℓ_s, %_, %_, %_, %_, %_, %⟨hC_eq, _⟩, _⟩)
          · iframe Hpl Hfrac
          · have hsh_cb : CbReplShape (krate := sc.env.krate) C τ_x (wit.llbcLoc x) τ_sub v_sub repl := by
              rcases hsh with h | ⟨hb, _⟩
              · exact h
              · have hf : C.insideBorrowMut = false := hnotInBor.1
                rw [hf] at hb; cases hb
            icases (hweak_hole p' τ_sub t' ((wit.F_loc x).atCtx C) v_sub hcomp') $$ [Ht' Hfr_sub] with
              ⟨Ht'_bot, Hfr_bot, Htok⟩
            · iframe Ht' Hfr_sub
            icases Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %((wit.F_loc x).atCtx C) %(.bot ty_bot) %.bot
              %(hctx_pres_refl C) Ht'_bot Hfr_bot with ⟨Hpl_out, Hfr_out⟩
            irevert Hfr_out; rw [cb_plugCtx_atCtx_self]; iintro Hfr_out
            ihave Hloc_upd : LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
                (OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
                  sc.argCount wit.F_loc sc.dropRoot?
                  (fun y => if y = x then repl .bot else wit.llbcLoc y)
                  (Ω.setLocal x (.live (C.plug (.bot ty_bot))))) $$ [Hclose Hfr_out Hpl_out]
            · iapply Hclose $$ %(C.plug (.bot ty_bot)) %(repl .bot) %⊤ %(↑unsyncN)
              iframe Hfr_out Hpl_out
            iapply (cb_lupd1_mono sc.env.hκ.toInstCtx γt γf) $$ [Han Hpoly HanonMut Htok] Hloc_upd
            iintro Hloc'
            let llbcLoc' : LocalId → LLBCVal := fun y => if y = x then repl .bot else wit.llbcLoc y
            iexists llbcLoc', wit.llbcAnon
            isplitl [Hloc']; · iexact Hloc'
            isplitl [Han]; · irevert Han; unfold OwnAnonSlots; rw [han_eq]; iintro Han; iexact Han
            isplitl [Hpoly]; · rw [OwnAnonPolyVals_absPerm sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon han_eq]; iexact Hpoly
            isplitl [HanonMut]
            · iapply (cb_anonMutPayloads_hole_write_bot sc.env sc.ctx sc.bridge sc.henv_krate wit.L γt wit.slotRes wit.U
                sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin env_exec wit.anonApp? wit.llbcAnon wit.llbcAnon
                hv_old hlook hnotInBor.1 hnotInBor.2 hv_nol hupd (Or.inl ⟨rfl, rfl⟩))
              iexact HanonMut
            isplitr [Htok]
            · iapply (cb_boxDerefPtrCoherence_of_hole_write_bot sc.env fr sc.localPty? hv_old hlook hupd llbcLoc' wit.llbcAnon
                (Or.inl ⟨x, C, τ_x, τ_sub, v_sub, repl, .bot, rfl, hsh_cb, rfl, rfl⟩))
              iexact Hbdp
            · rcases hv_old with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> (dsimp only [tokOfHole]; iexact Htok)
          · exfalso
            have hf : C.insideBorrowMut = false := hnotInBor.1
            rw [hC_eq, SymValCtx.insideBorrowMut_comp, SymValCtx.insideBorrowMut, Bool.or_true] at hf
            cases hf
    · have hx1 : x = 1 ∧ ∃ cfg, sc.dropRoot? = some cfg := by
        cases hdr : sc.dropRoot? with
        | none => exfalso; exact hndg (Or.inr hdr)
        | some cfg =>
          by_cases hx1 : x = 1
          · exact ⟨hx1, cfg, rfl⟩
          · exfalso; exact hndg (Or.inl hx1)
      rcases hx1 with ⟨rfl, cfg, hcfg⟩
      iexfalso
      icases (OwnLocalSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
        sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx) $$ Hloc with ⟨H1, _⟩
      irevert H1; rw [hcfg, OwnLocalSlot_dropRoot_eq]; iintro H1
      icases H1 with ⟨_, Hdg⟩
      iapply (borrows_local_dropRoot_false (env := sc.env) (L := wit.L) (Γ := wit.Γ) (Γ_symB := wit.Γ_symB)
        (S := wit.S) (γt := γt) (γf := γf) (fr := fr) (F_1 := wit.F_loc 1) (cfg := cfg) (C := C)
        hnotInBor.1 hv_old)
      iexact Hdg
  | anonHole u C =>
    have hu_dest : ∃ v_r, Ω.getAnon? u = some v_r ∧ v_r = C.plug v_old ∧
        Ω' = Ω.setAnon u (C.plug (.bot ty_bot)) := by
      simp only [SymHole.read?, SymHole.write?] at hlook hupd
      cases hu : Ω.getAnon? u <;> simp [hu] at hlook hupd
      rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
      rcases hupd with ⟨_, hupd⟩; exact ⟨_, rfl, rfl, hupd.symm⟩
    obtain ⟨v_r, hu, rfl, rfl⟩ := hu_dest
    have hloc_eq : (Ω.setAnon u (C.plug (.bot ty_bot))).locals = Ω.locals := rfl
    iintro ⟨Hloc, Han, Hpoly, HanonMut, #Hbdp⟩
    unfold LUpd1 LUpd; iintro Hframe Hpool; imodintro; iframe Hframe Hpool
    icases (OwnAnonSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu) $$ Han with
      ⟨Hu_fr, Hclose_an⟩
    unfold OwnAnonSlot
    cases hτ : wit.anonTy? u with
    | none => iexfalso; iexact Hu_fr
    | some τ_u =>
      cases ha : wit.anonApp? u with
      | none =>
        -- Mode A: `wit.anonApp? u = none`
        icases (borrows_ownValLoanFrac_hole_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
            (C := C) hnotInBor.1 hnotInBor.2 rfl) $$ Hu_fr with
          ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hw⟩
        icases (hweak_noPlace τ_sub ((wit.F_anon u).atCtx C) v_sub) $$ Hsub with ⟨Hbot_sub, Htok⟩
        ihave Hfr_out := Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %((wit.F_anon u).atCtx C) %(.bot ty_bot) %.bot
          %(hctx_pres_refl C) Hbot_sub
        irevert Hfr_out; rw [cb_plugCtx_atCtx_self]; iintro Hfr_out
        let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then repl .bot else wit.llbcAnon w
        ihave Han' : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon'
            (Ω.setAnon u (C.plug (.bot ty_bot))) $$ [Hclose_an Hfr_out]
        · iapply Hclose_an $$ %(C.plug (.bot ty_bot)) %(repl .bot)
          simp only [↓reduceIte]; iexact Hfr_out
        icases (OwnAnonPolyVals_update sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu) $$ Hpoly with ⟨_, Hclose_poly⟩
        ihave Hpoly' : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon'
            (Ω.setAnon u (C.plug (.bot ty_bot))) $$ [Hclose_poly]
        · iapply Hclose_poly $$ %(C.plug (.bot ty_bot)) %(repl .bot)
          rw [OwnAnonPolySlot_eq_emp_of_anonApp_none sc.env γt _ hτ ha]; itrivial
        iexists wit.llbcLoc, llbcAnon'
        isplitl [Hloc]; · irevert Hloc; unfold OwnLocalSlots; rw [hloc_eq]; iintro Hloc; iexact Hloc
        isplitl [Han']; · iexact Han'
        isplitl [Hpoly']; · iexact Hpoly'
        isplitl [HanonMut]
        · iapply (cb_anonMutPayloads_hole_write_bot sc.env sc.ctx sc.bridge sc.henv_krate wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin env_exec wit.anonApp? wit.llbcAnon llbcAnon'
            hv_old hlook hnotInBor.1 hnotInBor.2 hv_nol hupd (Or.inr ⟨u, C, rfl,
              (funext fun w => by by_cases hw : w = u <;> simp [llbcAnon', hw]),
              fun τ_u' hτ' _ => by
                rw [hτ] at hτ'; injection hτ' with heq; subst heq; exact ⟨τ_sub, v_sub, repl, hsh, by simp [llbcAnon']⟩⟩))
          iexact HanonMut
        isplitr [Htok]
        · iapply (cb_boxDerefPtrCoherence_of_hole_write_bot sc.env fr sc.localPty? hv_old hlook hupd wit.llbcLoc llbcAnon'
            (Or.inr (Or.inl ⟨u, C, τ_u, τ_sub, v_sub, repl, .bot, rfl, hsh, rfl, rfl⟩)))
          iexact Hbdp
        · rcases hv_old with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> (dsimp only [tokOfHole]; iexact Htok)
      | some t_u =>
        -- Mode B: `wit.anonApp? u = some t_u`
        icases (OwnAnonPolyVals_update sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu) $$ Hpoly with
          ⟨Hu_pl, Hclose_poly⟩
        irevert Hu_pl; rw [OwnAnonPolySlot_eq sc.env γt wit.llbcAnon hτ ha]; iintro Hu_pl
        icases Hu_pl with ⟨%hcomp_u, Hna⟩
        by_cases hC_hole : C = .hole
        · subst hC_hole
          irevert Hu_fr; simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole]; iintro Hu_fr
          icases (hweak_noPlace τ_u (wit.F_anon u) (wit.llbcAnon u)) $$ Hu_fr with ⟨Hbot_fr, Htok⟩
          let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then .bot else wit.llbcAnon w
          ihave Han' : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon'
              (Ω.setAnon u (.bot ty_bot)) $$ [Hclose_an Hbot_fr]
          · iapply Hclose_an $$ %(.bot ty_bot) %.bot
            simp only [↓reduceIte]; iexact Hbot_fr
          ihave Hpoly' : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon'
              (Ω.setAnon u (.bot ty_bot)) $$ [Hclose_poly]
          · iapply Hclose_poly $$ %(.bot ty_bot) %.bot
            rw [OwnAnonPolySlot_eq sc.env γt llbcAnon' hτ ha]
            isplitr; · ipureintro; exact hcomp_u
            simp only [llbcAnon', ↓reduceIte, ownValNoAddrAppOpt_bot]; itrivial
          have hloc_eq' : (Ω.setAnon u (.bot ty_bot)).locals = Ω.locals := rfl
          have hupd' : (SymHole.anonHole u .hole).write? Ω (.bot ty_bot) = some (Ω.setAnon u (.bot ty_bot)) := hupd
          iexists wit.llbcLoc, llbcAnon'
          isplitl [Hloc]; · irevert Hloc; unfold OwnLocalSlots; rw [hloc_eq']; iintro Hloc; iexact Hloc
          isplitl [Han']; · iexact Han'
          isplitl [Hpoly']; · iexact Hpoly'
          isplitl [HanonMut]
          · iapply (cb_anonMutPayloads_hole_write_bot sc.env sc.ctx sc.bridge sc.henv_krate wit.L γt wit.slotRes wit.U
              sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin env_exec wit.anonApp? wit.llbcAnon llbcAnon'
              hv_old hlook hnotInBor.1 hnotInBor.2 hv_nol hupd' (Or.inr ⟨u, .hole, rfl,
                (funext fun w => by by_cases hw : w = u <;> simp [llbcAnon', hw]),
                fun _ _ ha' => by rw [ha] at ha'; cases ha'⟩))
            iexact HanonMut
          isplitr [Htok]
          · iapply (cb_boxDerefPtrCoherence_of_hole_write_bot sc.env fr sc.localPty? hv_old hlook hupd' wit.llbcLoc llbcAnon'
              (Or.inr (Or.inr ⟨u, rfl, rfl, rfl⟩)))
            iexact Hbdp
          · rcases hv_old with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> (dsimp only [tokOfHole]; iexact Htok)
        · have hbox := hmodeB u C τ_u t_u rfl hC_hole hτ ha
          have hnbot_peek : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u)
              (C.plug v_old) τ_u (wit.llbcAnon u) ⊢@{IProp GF}
              ⌜wit.llbcAnon u ≠ .bot⌝ ∗
              OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u)
                (C.plug v_old) τ_u (wit.llbcAnon u) := by
            by_cases h1 : wit.llbcAnon u = .bot
            · iintro Hfr; iexfalso; irevert Hfr; rw [h1]; iintro Hfr
              iapply (cb_ownValLoanFrac_ne_bot_of_ne_hole sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                (wit.F_anon u) hC_hole hnotInBor.2 v_old τ_u); iexact Hfr
            · iintro Hfr; isplitr; · { ipureintro; exact h1 }; iexact Hfr
          icases hnbot_peek $$ Hu_fr with ⟨%hnbot, Hu_fr⟩
          irevert Hna; rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hnbot]; iintro Hna
          icases (borrows_anon_modeB_focus_acc sc.env hSlCoh huns_only_slice
              wit.L wit.Γ wit.Γ_symB wit.S γt (C := C) hnotInBor.2 hcomp_u rfl) $$ [Hna Hu_fr] with
            (⟨%t', %p?, %τ_sub, %v_sub, %repl, %⟨hcomp', _, hhop, _, hnb_repl, _, hsh⟩, Hown_p?, Hfr_sub, Hw⟩ |
             ⟨%C_o, %ℓ_s, %_, %_, %_, %_, %_, %⟨hC_eq, _⟩, _⟩)
          · iframe Hna Hu_fr
          · obtain ⟨p', rfl⟩ := hhop hbox
            have hsh_cb : CbReplShape (krate := sc.env.krate) C τ_u (wit.llbcAnon u) τ_sub v_sub repl := by
              rcases hsh with h | ⟨hb, _⟩
              · exact h
              · have hf : C.insideBorrowMut = false := hnotInBor.1
                rw [hf] at hb; cases hb
            irevert Hown_p?; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Hown_p?
            icases (hweak_hole p' τ_sub t' ((wit.F_anon u).atCtx C) v_sub hcomp') $$ [Hown_p? Hfr_sub] with
              ⟨Ht'_bot, Hfr_bot, Htok⟩
            · iframe Hown_p? Hfr_sub
            icases Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %((wit.F_anon u).atCtx C) %(.bot ty_bot) %.bot
              %(hctx_pres_refl C) Ht'_bot Hfr_bot with ⟨Hna_out, Hfr_out⟩
            irevert Hfr_out; rw [cb_plugCtx_atCtx_self]; iintro Hfr_out
            let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then repl .bot else wit.llbcAnon w
            ihave Han' : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon'
                (Ω.setAnon u (C.plug (.bot ty_bot))) $$ [Hclose_an Hfr_out]
            · iapply Hclose_an $$ %(C.plug (.bot ty_bot)) %(repl .bot)
              simp only [↓reduceIte]; iexact Hfr_out
            have hnbot_repl : repl .bot ≠ .bot := hnb_repl hC_hole .bot
            ihave Hpoly' : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon'
                (Ω.setAnon u (C.plug (.bot ty_bot))) $$ [Hclose_poly Hna_out]
            · iapply Hclose_poly $$ %(C.plug (.bot ty_bot)) %(repl .bot)
              rw [OwnAnonPolySlot_eq sc.env γt llbcAnon' hτ ha]
              isplitr; · ipureintro; exact hcomp_u
              simp only [llbcAnon', ↓reduceIte]
              rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hnbot_repl]
              iexact Hna_out
            iexists wit.llbcLoc, llbcAnon'
            isplitl [Hloc]; · irevert Hloc; unfold OwnLocalSlots; rw [hloc_eq]; iintro Hloc; iexact Hloc
            isplitl [Han']; · iexact Han'
            isplitl [Hpoly']; · iexact Hpoly'
            isplitl [HanonMut]
            · iapply (cb_anonMutPayloads_hole_write_bot sc.env sc.ctx sc.bridge sc.henv_krate wit.L γt wit.slotRes wit.U
                sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin env_exec wit.anonApp? wit.llbcAnon llbcAnon'
                hv_old hlook hnotInBor.1 hnotInBor.2 hv_nol hupd (Or.inr ⟨u, C, rfl,
                  (funext fun w => by by_cases hw : w = u <;> simp [llbcAnon', hw]),
                  fun _ _ ha' => by rw [ha] at ha'; cases ha'⟩))
              iexact HanonMut
            isplitr [Htok]
            · iapply (cb_boxDerefPtrCoherence_of_hole_write_bot sc.env fr sc.localPty? hv_old hlook hupd wit.llbcLoc llbcAnon'
                (Or.inr (Or.inl ⟨u, C, τ_u, τ_sub, v_sub, repl, .bot, rfl, hsh_cb, rfl, rfl⟩)))
              iexact Hbdp
            · rcases hv_old with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> (dsimp only [tokOfHole]; iexact Htok)
          · exfalso
            have hf : C.insideBorrowMut = false := hnotInBor.1
            rw [hC_eq, SymValCtx.insideBorrowMut_comp, SymValCtx.insideBorrowMut, Bool.or_true] at hf
            cases hf

/-! ### 2.2 `#4`/`#5`/`#6` Unified Concrete `endShrBorHole` Transports (`BorrowsOps`) -/

private theorem cb_reorg_borrows_resLoan_hosted
    {krate : Crate} {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv ctx} {vals_symB : SymValEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (_ : StateWF krate opaqueAdts ext Ω)
    (habs_flat : ∀ A ∈ Ω.abs,
      (∀ ℓ sn, .loanShr ℓ sn ∈ A.entries → sn.hasLoans = false) ∧
      (∀ ℓ v, .borrowMut ℓ v ∈ A.entries → v.hasLoans = false))
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy}
    (hlook : h_bor.read? Ω = some (.borrowRes ℓ ty)) :
    SymHoleHostedLoanShr Ω ℓ ∨ AbsHostedLoanShr Ω ℓ := by
  obtain ⟨t_loan, snap, _, ht, hr, _⟩ :=
    hcoh.resLoanSnapEval ℓ ty ty (cb_symValContainsBorrowResTy_of_extract hlook)
      (by simp [SymTy.eqUpToErasedRegions]) rfl
  cases t_loan with
  | symHole sh => exact Or.inl ⟨sh, snap, hr⟩
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
  | absHole aid idx C_a =>
    dsimp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid with
    | none => simp [hfa] at hr
    | some A =>
      rw [hfa] at hr; have hA := List.mem_of_find?_eq_some hfa
      cases he : A.entries[idx]? with
      | none => simp [he] at hr
      | some ent =>
        simp only [he, AbsProjEntry.val?] at hr
        cases ent with
        | loanShr ℓ₀ sn₀ =>
          cases C_a with
          | hole =>
            simp only [SymValCtx.extract?] at hr
            rcases hr with ⟨rfl, rfl⟩
            exact Or.inr ⟨A, hA, _, List.mem_of_getElem? he⟩
          | loanShr ℓ' C_i =>
            dsimp only [Option.bind] at hr
            simp only [SymValCtx.extract?] at hr
            split at hr
            · rw [SymValCtx.extract?_eq_some_iff] at hr
              have hcl := (habs_flat A hA).1 ℓ₀ sn₀ (List.mem_of_getElem? he)
              have hcs : sn₀.containsLoanShr ℓ = true :=
                (mem_shrLoansInVal_iff ℓ sn₀).mp (hr ▸ (mem_shrLoansInVal_plug C_i (.loanShr ℓ snap) ℓ).mpr
                  (Or.inr (by simp [shrLoansInVal])))
              exfalso; have hf := os_containsLoanShr_imp_hasLoans_false hcl ℓ; rw [hf] at hcs; cases hcs
            · cases hr
          | _ => simp [SymValCtx.extract?] at hr
        | borrowMut ℓ₀ v₀ =>
          cases C_a with
          | hole => cases hr
          | borrowMut ℓ' C_i =>
            dsimp only [Option.bind] at hr
            simp only [SymValCtx.extract?] at hr
            split at hr
            · rw [SymValCtx.extract?_eq_some_iff] at hr
              have hcl := (habs_flat A hA).2 ℓ₀ v₀ (List.mem_of_getElem? he)
              have hcs : v₀.containsLoanShr ℓ = true :=
                (mem_shrLoansInVal_iff ℓ v₀).mp (hr ▸ (mem_shrLoansInVal_plug C_i (.loanShr ℓ snap) ℓ).mpr
                  (Or.inr (by simp [shrLoansInVal])))
              exfalso; have hf := os_containsLoanShr_imp_hasLoans_false hcl ℓ; rw [hf] at hcs; cases hcs
            · cases hr
          | _ => simp [SymValCtx.extract?] at hr
        | _ => simp at hr

/-- **#4 (`endShrBorHoleBorrowShrTransport`)**: Concrete Phase-2 transport for ending a dead
    `.borrowShr ℓ ty` at `h_bor` across all 4 ledger/reserve hosts (`Local`, `Abs`, `Static`,
    `DynStatic`) over native 20-conjunct `CharonStateInterpBody`. -/
theorem borrows_endShrBorHole_borrowShr_transport
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hSlCoh : CbSliceSemBridgeCoh sc.env)
    (huns_only_slice : ∀ τ_u, isUnsizedTarget sc.env τ_u = true → ∃ el, ovsStripPatternsCore τ_u = .slice el)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy)
    (hlook : h_bor.read? Ω = some (.borrowShr ℓ ty))
    (hcont : Ω.containsLoanShr ℓ)
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω (.bot (.ref .erased ty .Shared)) = some Ω')
    (hloc_compat : ∀ x C τ_x pty,
      h_bor = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) →
      sc.localTy? x = some τ_x → sc.localPty? x = some pty →
      SymTyAppCompat sc.env τ_x (TyApp.ofPoly sc.env.hκ.toInstCtx pty))
    (hmodeB : ∀ u C τ_u t_u,
      h_bor = .anonHole u C → C ≠ .hole → wit.anonTy? u = some τ_u → wit.anonApp? u = some t_u →
      cbHasAddrHop C = true)
    (hshadow_end : SymHoleHostedLoanShr Ω ℓ →
      SymStateContainsBorrowShr Ω' ℓ ∨
        RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω' wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ (wit.L ℓ) wit.complSyms)
    (hdyn_disj : (∃ symTy, Ω.getStaticLoan? ℓ = some symTy) →
      (∀ gid e, sc.sglobSig gid = some e → e.loanId ≠ ℓ) →
      ∀ e ∈ wit.ledger.entries, wit.L ℓ ≠ e.ℓ_phys)
    (habs_flat : ∀ A ∈ Ω.abs,
      (∀ ℓ' sn, .loanShr ℓ' sn ∈ A.entries → sn.hasLoans = false) ∧
      (∀ ℓ' v, .borrowMut ℓ' v ∈ A.entries → v.hasLoans = false))
    (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
      edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
      shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂) := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %hextra, #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp,
    Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  ihave Hup := cb_endShrBorHole_hole_update wit hSlCoh huns_only_slice
    (Or.inl ⟨ℓ, ty, rfl⟩) hlook hnotInBor hupd
    hloc_compat hmodeB $$ [Hloc Han Hpoly HanonMut Hbdp]
  · iframe Hloc Han Hpoly HanonMut Hbdp
  iapply (cb_lupd1_mono sc.env.hκ.toInstCtx γt γf) $$
    [Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hret] Hup
  iintro ⟨%llbcLoc', %llbcAnon', Hloc', Han', Hpoly', HanonMut', #Hbdp', %pin, %q_add, %⟨hS, hF⟩, Htok⟩
  icases (cb_endShrBorHole_deposit_4way wit (Or.inl ⟨ty, rfl⟩) hlook hnotInBor.2 hupd hcont hS hF
    hwf habs_flat hinj (fun e _ _ hr => hshadow_end (hr ▸ e.hostedShr))
    (fun _ => hdyn_disj) (fun ⟨_, h⟩ => by cases h)) $$ [Hled HabsLed Hstat Hdyn Htok] with
    ⟨%ledger', %absLedger', %statRes', %dynStatRes', %⟨hsnap_eq, hloc_map, habs_tup⟩, Hled', HabsLed', Hstat', Hdyn'⟩
  · iframe Hled HabsLed Hstat Hdyn Htok
  iapply (cb_endShrBorHole_repack_core sc extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit
    (Or.inl ⟨ℓ, ty, rfl⟩) hlook hnotInBor hupd
    (Aeneas.Sym.ReorgOne.endShrBorHole hlook (Or.inl ⟨ℓ, ty, rfl, hcont, rfl⟩) hnotInBor hupd)
    (extRootLoanMapInj_endShrBorHole hinj hlook (Or.inl ⟨ℓ, ty, rfl, hcont, rfl⟩) hupd)
    hExtPin llbcLoc' llbcAnon' ledger' absLedger' statRes' dynStatRes' hsnap_eq hloc_map habs_tup)
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh
  isplitr; · ipureintro; exact hextra
  iframe Hsglob Hloc' Han' Hpoly' HanonMut' Hbdp' Hdag HshrDag Hbag Hled' HabsLed' Hstat' Hdyn' Hcomp Hlb Hret

/-- **#5 (`endShrBorHoleBorrowResTransport`)**: Concrete Phase-2 transport for ending a dead
    `.borrowRes ℓ ty` at `h_bor` (requiring zero `hshadow_end` / `hdyn_disj` since `resLoanSnapEval`
    pins `SymHoleHostedLoanShr Ω ℓ ∨ AbsHostedLoanShr Ω ℓ`). -/
theorem borrows_endShrBorHole_borrowRes_transport
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hSlCoh : CbSliceSemBridgeCoh sc.env)
    (huns_only_slice : ∀ τ_u, isUnsizedTarget sc.env τ_u = true → ∃ el, ovsStripPatternsCore τ_u = .slice el)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy)
    (hlook : h_bor.read? Ω = some (.borrowRes ℓ ty))
    (hcont : Ω.containsLoanShr ℓ)
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω')
    (hloc_compat : ∀ x C τ_x pty,
      h_bor = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) →
      sc.localTy? x = some τ_x → sc.localPty? x = some pty →
      SymTyAppCompat sc.env τ_x (TyApp.ofPoly sc.env.hκ.toInstCtx pty))
    (hmodeB : ∀ u C τ_u t_u,
      h_bor = .anonHole u C → C ≠ .hole → wit.anonTy? u = some τ_u → wit.anonApp? u = some t_u →
      cbHasAddrHop C = true)
    (habs_flat : ∀ A ∈ Ω.abs,
      (∀ ℓ sn, .loanShr ℓ sn ∈ A.entries → sn.hasLoans = false) ∧
      (∀ ℓ v, .borrowMut ℓ v ∈ A.entries → v.hasLoans = false))
    (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
      edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
      shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂) := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %hextra, #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp,
    Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  ihave Hup := cb_endShrBorHole_hole_update wit hSlCoh huns_only_slice
    (Or.inr (Or.inl ⟨ℓ, ty, rfl⟩)) hlook hnotInBor hupd
    hloc_compat hmodeB $$ [Hloc Han Hpoly HanonMut Hbdp]
  · iframe Hloc Han Hpoly HanonMut Hbdp
  iapply (cb_lupd1_mono sc.env.hκ.toInstCtx γt γf) $$
    [Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hret] Hup
  iintro ⟨%llbcLoc', %llbcAnon', Hloc', Han', Hpoly', HanonMut', #Hbdp', %pin, %q_add, %⟨hS, hF⟩, Htok⟩
  icases (cb_endShrBorHole_deposit_4way wit (Or.inr ⟨ty, rfl⟩) hlook hnotInBor.2 hupd hcont hS hF
    hwf habs_flat hinj (fun _ ⟨_, h⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
    (fun _ => cb_reorg_borrows_resLoan_hosted hwf habs_flat hcoh hlook)) $$ [Hled HabsLed Hstat Hdyn Htok] with
    ⟨%ledger', %absLedger', %statRes', %dynStatRes', %⟨hsnap_eq, hloc_map, habs_tup⟩, Hled', HabsLed', Hstat', Hdyn'⟩
  · iframe Hled HabsLed Hstat Hdyn Htok
  iapply (cb_endShrBorHole_repack_core sc extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit
    (Or.inr (Or.inl ⟨ℓ, ty, rfl⟩)) hlook hnotInBor hupd
    (Aeneas.Sym.ReorgOne.endShrBorHole hlook (Or.inr (Or.inl ⟨ℓ, ty, rfl, hcont, rfl⟩)) hnotInBor hupd)
    (extRootLoanMapInj_endShrBorHole hinj hlook (Or.inr (Or.inl ⟨ℓ, ty, rfl, hcont, rfl⟩)) hupd)
    hExtPin llbcLoc' llbcAnon' ledger' absLedger' statRes' dynStatRes' hsnap_eq hloc_map habs_tup)
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh
  isplitr; · ipureintro; exact hextra
  iframe Hsglob Hloc' Han' Hpoly' HanonMut' Hbdp' Hdag HshrDag Hbag Hled' HabsLed' Hstat' Hdyn' Hcomp Hlb Hret

/-- **#6 (`endShrBorHoleBorrowFake`)**: Concrete Phase-2 transport for ending `.borrowFake ty` at
    `h_bor` (zero token deposit; preserves all 4 ledgers/reserves directly). -/
theorem borrows_endShrBorHole_borrowFake_transport
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hSlCoh : CbSliceSemBridgeCoh sc.env)
    (huns_only_slice : ∀ τ_u, isUnsizedTarget sc.env τ_u = true → ∃ el, ovsStripPatternsCore τ_u = .slice el)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (h_bor : SymHole) (ty : SymTy)
    (hlook : h_bor.read? Ω = some (.borrowFake ty))
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω (.bot (.ref .erased ty .Shared)) = some Ω')
    (hloc_compat : ∀ x C τ_x pty,
      h_bor = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) →
      sc.localTy? x = some τ_x → sc.localPty? x = some pty →
      SymTyAppCompat sc.env τ_x (TyApp.ofPoly sc.env.hκ.toInstCtx pty))
    (hmodeB : ∀ u C τ_u t_u,
      h_bor = .anonHole u C → C ≠ .hole → wit.anonTy? u = some τ_u → wit.anonApp? u = some t_u →
      cbHasAddrHop C = true)
    (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
      edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
      shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂) := by
  have hv_sum : (∃ ℓ₀ ty₀, SymVal.borrowFake ty = .borrowShr ℓ₀ ty₀) ∨
      (∃ ℓ₀ ty₀, SymVal.borrowFake ty = .borrowRes ℓ₀ ty₀) ∨
      (∃ ty₀, SymVal.borrowFake ty = .borrowFake ty₀) := Or.inr (Or.inr ⟨ty, rfl⟩)
  have hcov_loc : ∀ ℓ', SymHoleHostedLoanShr Ω' ℓ' → SymHoleHostedLoanShr Ω ℓ' :=
    (cb_endShrBorHole_write_bot_sub hlook hupd (fun _ => by simp [SymVal.containsLoanShr])).2.2.2.2.2.2.2.2.2.1
  have habs_eq : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd
  have hstat_eq : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hupd
  have hhost_pres : ∀ e : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
      wit.F_loc wit.F_anon wit.F_abs wit.complSyms, ∃ h : SymHole, h.read? Ω' = some (.loanShr e.ℓ_root e.snap) := fun e => by
    obtain ⟨h_l, hr_l⟩ := e.hosted
    rcases cb_holeAdapt_read? rfl hlook hupd h_l (.loanShr e.ℓ_root e.snap) hr_l with
      ⟨hr_new, _⟩ | ⟨Ct, hv, _, hr_new, hct_ns⟩
    · exact ⟨cbHoleAdapt (.bot (.ref .erased ty .Shared)) h_bor h_l, hr_new⟩
    · cases Ct with
      | hole => cases hv
      | loanShr _ _ => have hf := hct_ns hnotInBor.2; simp [SymValCtx.insideLoanShr] at hf
      | _ => simp [SymValCtx.plug] at hv
  have hphys_eq : ∀ ℓ_p,
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω' wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms =
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := fun ℓ_p => by
    have hc := cb_stateShrFracSumPhys_write_bot (krate := sc.env.krate) wit.S.ownsSnapFn wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs wit.complSyms
      hlook hnotInBor.2 hupd (fun C _ ℓ' => cb_valSymBShrFracSum_plug_bot_eq _ _ _ hv_sum ℓ' C) ℓ_p
    have hf0 : ∀ F_h, valShrFracSum wit.S.ownsSnapFn wit.L F_h ℓ_p (.borrowFake ty) = 0 := fun F_h => by
      rw [valShrFracSum.eq_def]
    simp only [hf0, Rat.add_zero] at hc; exact hc.symm
  have hsym_eq : ∀ ℓ_r,
      stateShrFracSumSym (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) sc.env.krate Ω' wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms =
        stateShrFracSumSym (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms := fun ℓ_r => by
    have hc := cb_stateShrFracSumSym_write_bot (krate := sc.env.krate) (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs wit.complSyms
      hlook hnotInBor.2 hupd (fun C _ ℓ' => cb_valSymBShrFracSum_plug_bot_eq _ _ _ hv_sum ℓ' C) ℓ_r
    cases h_bor with
    | localHole x C =>
      have hf0 : valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ((wit.F_loc x).atCtx C) ℓ_r (.borrowFake ty) = 0 := by
        rw [valShrFracSum.eq_def]
      simpa only [hf0, Rat.add_zero] using hc.symm
    | anonHole u C =>
      have hf0 : valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ((wit.F_anon u).atCtx C) ℓ_r (.borrowFake ty) = 0 := by
        rw [valShrFracSum.eq_def]
      simpa only [hf0, Rat.add_zero] using hc.symm
  obtain ⟨ledger', hled_upd, hsnap_eq, hloc_map⟩ :=
    cb_localShrLoanLedger_transport_eq wit.ledger hcov_loc (fun e _ => hhost_pres e)
      (fun e _ => hphys_eq e.ℓ_phys)
      (fun e _ => cb_rootShrShadowed_of_write_bot hlook hnotInBor.2 hupd (fun h => by cases h) hv_sum e.hshadow)
  obtain ⟨absLedger', habs_upd, habs_tup⟩ :=
    cb_absShrLoanLedger_transport_eq wit.absLedger habs_eq (fun e _ => hsym_eq e.ℓ_root)
  obtain ⟨statRes', hstat_upd⟩ := cb_staticShrLoanReserve_transport_eq wit.statRes hstat_eq
  obtain ⟨dynStatRes', hdyn_upd⟩ := DynStaticShrLoanReserve.transport_congr (Ω₂ := Ω') wit.dynStatRes
    (fun ℓ' ty' hst _ => by simpa [SymState.getStaticLoan?, hstat_eq] using hst)
    (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => e.hstat) wit.dynStatRes.statUniq
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %hextra, #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp,
    Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  ihave Hup := cb_endShrBorHole_hole_update wit hSlCoh huns_only_slice
    (Or.inr (Or.inr ⟨ty, rfl⟩)) hlook hnotInBor hupd
    hloc_compat hmodeB $$ [Hloc Han Hpoly HanonMut Hbdp]
  · iframe Hloc Han Hpoly HanonMut Hbdp
  iapply (cb_lupd1_mono sc.env.hκ.toInstCtx γt γf) $$
    [Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn Hcomp Hret] Hup
  iintro ⟨%llbcLoc', %llbcAnon', Hloc', Han', Hpoly', HanonMut', #Hbdp', _⟩
  ihave Hled' := hled_upd $$ Hled
  ihave HabsLed' := habs_upd $$ HabsLed
  ihave Hstat' := hstat_upd $$ Hstat
  ihave Hdyn' := hdyn_upd $$ Hdyn
  iapply (cb_endShrBorHole_repack_core sc extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit
    (Or.inr (Or.inr ⟨ty, rfl⟩)) hlook hnotInBor hupd
    (Aeneas.Sym.ReorgOne.endShrBorHole hlook (Or.inr (Or.inr ⟨ty, rfl, rfl⟩)) hnotInBor hupd)
    (extRootLoanMapInj_endShrBorHole hinj hlook (Or.inr (Or.inr ⟨ty, rfl, rfl⟩)) hupd)
    hExtPin llbcLoc' llbcAnon' ledger' absLedger' statRes' dynStatRes' hsnap_eq hloc_map habs_tup)
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh
  isplitr; · ipureintro; exact hextra
  iframe Hsglob Hloc' Han' Hpoly' HanonMut' Hbdp' Hdag HshrDag Hbag Hled' HabsLed' Hstat' Hdyn' Hcomp Hlb Hret

end HoleFocusAndWeakening

/-! ## Section 3: Silent Kernel Sanity Canaries (`private example`) -/

section HoleSanityCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example
    {env : HiTypeEnv T GF Eff pc} (γt : LLBCThreadId) (p : MrPlace)
    {τ : SymTy} {t : TyApp} {ρ : RegionVar} {innerTy : SymTy} {rk : RefKind}
    (hstrip : ovsStripPatternsCore τ = .ref ρ innerTy rk)
    (hcomp : SymTyAppCompat env τ t) (ℓ_w : LLBC.Loan) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p (.borrowShr ℓ_w) ⊢@{IProp GF}
      (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p .bot :=
  borrows_ownPlace_borrowShr_to_bot γt p hstrip hcomp ℓ_w

end HoleSanityCanaries

end Aeneas.IrisWP