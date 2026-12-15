/-
  Phase-2 Mutable-Loan Lifecycle Auxiliaries (`BoxDerefPtrCoherence`, 2-Hole `AnonMutPayloads`,
  `AllShrRefLoansPinned`, `RootShrShadowed`, `LocalShrLoanLedger`, `AbsShrLoanLedger`, and
  20-Conjunct `CharonStateInterp` Repacks for `#8`, `#9`, `#10`, & `#11`)
  (`Aeneas.IrisWP.CharonStateOpsBorrowsMutAux`, Milestone `M48`).

  Companion module importing `Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsMutCore` and
  imported by `Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsMut` (keeping every Phase-2 borrow
  module strictly `≤ 3,450` LoC, `0` `sorry`, `0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsMutCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `BoxDerefPtrCoherence` & 2-Hole `AnonMutPayloads` (`#8`, `#9`, `#10`, `#11`) -/

section MutBoxAndAnonHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem cm_list_append_set_lt {α : Type _} :
    ∀ (pre_r post_r pre : List α) (w v₁ v₂ : α) (post : List α),
      pre_r ++ w :: post_r = pre ++ v₁ :: post → pre_r.length < pre.length →
      pre_r ++ w :: (post_r.set (pre.length - pre_r.length - 1) v₂) = pre ++ v₂ :: post
  | [], w' :: post_r, _ :: pre, w, v₁, v₂, post, heq, _ => by
    simp only [List.nil_append, List.length_nil, List.length_cons, List.cons_append] at heq ⊢
    injection heq with _ htl; refine congrArg (w :: ·) ?_
    clear htl; revert post_r v₁ v₂ post
    induction pre with
    | nil =>
      intro post_r v₁ v₂ post htl; rcases post_r with _ | ⟨x, xs⟩ <;> simp at htl ⊢
      injection htl with _ h2; subst h2; rfl
    | cons p ps ih =>
      intro post_r v₁ v₂ post htl; rcases post_r with _ | ⟨x, xs⟩ <;> simp at htl ⊢
      injection htl with _ h2
      rw [show ps.length + 1 - 0 - 1 = (ps.length - 0 - 1) + 1 by omega]
      simp only [List.set_cons_succ, List.length_nil, Nat.sub_zero]
      exact congrArg (x :: ·) (ih xs v₁ v₂ post h2)
  | [], [], _ :: _, _, _, _, _, heq, _ => by simp at heq
  | x :: pre_r, post_r, _ :: pre, w, v₁, v₂, post, heq, _ => by
    simp only [List.cons_append, List.length_cons] at heq ⊢; injection heq with _ htl
    rw [show (pre.length + 1) - (pre_r.length + 1) - 1 = pre.length - pre_r.length - 1 by omega]
    exact congrArg (x :: ·) (cm_list_append_set_lt pre_r post_r pre w v₁ v₂ post htl (by omega))
  | _ :: _, _, [], _, _, _, _, _, hlt => by simp at hlt

private theorem cm_list_append_set_gt {α : Type _} :
    ∀ (pre_r post_r pre : List α) (w v₁ v₂ : α) (post : List α),
      pre_r ++ w :: post_r = pre ++ v₁ :: post → pre.length < pre_r.length →
      (pre_r.set pre.length v₂) ++ w :: post_r = pre ++ v₂ :: post
  | [], _, _, _, _, _, _, _, hlt => by simp at hlt
  | x :: pre_r, post_r, [], w, v₁, v₂, post, heq, _ => by
    simp only [List.nil_append, List.length_nil, List.cons_append, List.set_cons_zero] at heq ⊢
    injection heq with _ h2; exact congrArg (v₂ :: ·) h2
  | x :: pre_r, post_r, p :: pre, w, v₁, v₂, post, heq, _ => by
    simp only [List.cons_append, List.length_cons, List.set_cons_succ] at heq ⊢
    injection heq with _ htl
    exact congrArg (x :: ·) (cm_list_append_set_gt pre_r post_r pre w v₁ v₂ post htl (by omega))

private theorem cm_list_append_cons_eq_set {α : Type _} {pre_r post_r pre post : List α} {w v₁ : α}
    (heq : pre_r ++ w :: post_r = pre ++ v₁ :: post) (hlen : pre.length = pre_r.length) :
    pre_r = pre ∧ w = v₁ ∧ post_r = post := by
  induction pre generalizing pre_r with
  | nil => cases pre_r with | nil => simpa using heq | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases pre_r with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.cons_append, List.length_cons] at heq hlen; injection heq with hpr htl
      obtain ⟨h1, h2, h3⟩ := ih htl (by omega); subst hpr h1 h2 h3; exact ⟨rfl, rfl, rfl⟩

private theorem cm_ctxAdapt_dichotomy_mutBor (v_old v_new : SymVal) :
    ∀ (C C_r : SymValCtx) (v_tgt : SymVal),
      (∀ K : SymValCtx, v_old = K.plug v_tgt → K = .hole ∧ v_old = v_tgt) →
      v_old ≠ v_tgt →
      C.plug v_old = C_r.plug v_tgt →
      ((cbCtxAdapt v_new C C_r).plug v_tgt = C.plug v_new ∧
        ∀ K : SymValCtx, cbCtxAdapt v_new C (C_r.comp K) = (cbCtxAdapt v_new C C_r).comp K) ∨
      (∃ C_tail : SymValCtx,
        C = C_r.comp C_tail ∧ v_tgt = C_tail.plug v_old ∧ cbCtxAdapt v_new C C_r = C_r) := by
  intro C C_r v_tgt hdisj hne heq
  induction C generalizing C_r with
  | hole => obtain ⟨rfl, rfl⟩ := hdisj C_r heq; exact absurd rfl hne
  | box C' ih =>
    cases C_r with
    | hole => exact Or.inr ⟨.box C', rfl, heq.symm, rfl⟩
    | box Cr' =>
      simp only [SymValCtx.plug, SymVal.box.injEq] at heq
      rcases ih Cr' heq with ⟨h1, h2⟩ | ⟨Ct, hc, hv, ha⟩
      · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
      · exact Or.inr ⟨Ct, by simp [hc, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
    | _ => simp [SymValCtx.plug] at heq
  | borrowMut ℓ C' ih =>
    cases C_r with
    | hole => exact Or.inr ⟨.borrowMut ℓ C', rfl, heq.symm, rfl⟩
    | borrowMut _ Cr' =>
      simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
      rcases ih Cr' heq' with ⟨h1, h2⟩ | ⟨Ct, hc, hv, ha⟩
      · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
      · exact Or.inr ⟨Ct, by simp [hc, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
    | _ => simp [SymValCtx.plug] at heq
  | loanShr ℓ C' ih =>
    cases C_r with
    | hole => exact Or.inr ⟨.loanShr ℓ C', rfl, heq.symm, rfl⟩
    | loanShr _ Cr' =>
      simp only [SymValCtx.plug, SymVal.loanShr.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
      rcases ih Cr' heq' with ⟨h1, h2⟩ | ⟨Ct, hc, hv, ha⟩
      · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
      · exact Or.inr ⟨Ct, by simp [hc, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
    | _ => simp [SymValCtx.plug] at heq
  | tuple pre C' post ih =>
    cases C_r with
    | hole => exact Or.inr ⟨.tuple pre C' post, rfl, heq.symm, rfl⟩
    | tuple pre_r Cr' post_r =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
      by_cases hlt1 : pre_r.length < pre.length
      · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
        simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.tuple.injEq]
        exact (cm_list_append_set_lt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq.symm hlt1).symm
      · by_cases hlt2 : pre.length < pre_r.length
        · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
          simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.tuple.injEq]
          exact (cm_list_append_set_gt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq.symm hlt2).symm
        · obtain ⟨rfl, hc, rfl⟩ := cm_list_append_cons_eq_set heq.symm (by omega)
          rcases ih Cr' hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩
          · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
          · exact Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
    | _ => simp [SymValCtx.plug] at heq
  | variant tid vid disc pre C' post ih =>
    cases C_r with
    | hole => exact Or.inr ⟨.variant tid vid disc pre C' post, rfl, heq.symm, rfl⟩
    | variant _ _ _ pre_r Cr' post_r =>
      simp only [SymValCtx.plug, SymVal.variant.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, heq'⟩
      by_cases hlt1 : pre_r.length < pre.length
      · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
        simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.variant.injEq]
        exact ⟨rfl, rfl, rfl, (cm_list_append_set_lt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt1).symm⟩
      · by_cases hlt2 : pre.length < pre_r.length
        · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
          simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.variant.injEq]
          exact ⟨rfl, rfl, rfl, (cm_list_append_set_gt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt2).symm⟩
        · obtain ⟨rfl, hc, rfl⟩ := cm_list_append_cons_eq_set heq'.symm (by omega)
          rcases ih Cr' hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩
          · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
          · exact Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
    | _ => simp [SymValCtx.plug] at heq
  | array et pre C' post ih =>
    cases C_r with
    | hole => exact Or.inr ⟨.array et pre C' post, rfl, heq.symm, rfl⟩
    | array _ pre_r Cr' post_r =>
      simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
      by_cases hlt1 : pre_r.length < pre.length
      · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
        simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.array.injEq]
        exact ⟨rfl, (cm_list_append_set_lt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt1).symm⟩
      · by_cases hlt2 : pre.length < pre_r.length
        · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
          simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.array.injEq]
          exact ⟨rfl, (cm_list_append_set_gt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt2).symm⟩
        · obtain ⟨rfl, hc, rfl⟩ := cm_list_append_cons_eq_set heq'.symm (by omega)
          rcases ih Cr' hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩
          · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
          · exact Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
    | _ => simp [SymValCtx.plug] at heq
  | slice et pre C' post ih =>
    cases C_r with
    | hole => exact Or.inr ⟨.slice et pre C' post, rfl, heq.symm, rfl⟩
    | slice _ pre_r Cr' post_r =>
      simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
      by_cases hlt1 : pre_r.length < pre.length
      · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
        simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.slice.injEq]
        exact ⟨rfl, (cm_list_append_set_lt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt1).symm⟩
      · by_cases hlt2 : pre.length < pre_r.length
        · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
          simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.slice.injEq]
          exact ⟨rfl, (cm_list_append_set_gt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt2).symm⟩
        · obtain ⟨rfl, hc, rfl⟩ := cm_list_append_cons_eq_set heq'.symm (by omega)
          rcases ih Cr' hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩
          · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
          · exact Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩
    | _ => simp [SymValCtx.plug] at heq

private theorem cm_holeAdapt_read?_gen {Ω Ω' : SymState} {h_upd : SymHole} {v_old v_new : SymVal}
    (hlook : h_upd.read? Ω = some v_old) (hupd : h_upd.write? Ω v_new = some Ω')
    (h : SymHole) (v_tgt : SymVal) :
    h.read? Ω = some v_tgt →
    ((cbHoleAdapt v_new h_upd h).read? Ω' = some v_tgt ∧
      ∀ K : SymValCtx, cbHoleAdapt v_new h_upd (h.comp K) = (cbHoleAdapt v_new h_upd h).comp K) ∨
    (∃ C_tail : SymValCtx, v_tgt = C_tail.plug v_old ∧
      (∀ K : SymValCtx, cbHoleAdapt v_new h_upd (h.comp K) = h.comp (cbCtxAdapt v_new C_tail K)) ∧
      h.read? Ω' = some (C_tail.plug v_new)) ∨
    (∃ C_tail : SymValCtx, h = h_upd.comp C_tail ∧ v_old = C_tail.plug v_tgt) := by
  have hdich : ∀ (C C_r : SymValCtx) (v_tgt : SymVal), C.plug v_old = C_r.plug v_tgt →
      ((cbCtxAdapt v_new C C_r).plug v_tgt = C.plug v_new ∧
        ∀ K : SymValCtx, cbCtxAdapt v_new C (C_r.comp K) = (cbCtxAdapt v_new C C_r).comp K) ∨
      (∃ Ct : SymValCtx, C = C_r.comp Ct ∧ v_tgt = Ct.plug v_old ∧ cbCtxAdapt v_new C C_r = C_r) ∨
      (∃ Ct : SymValCtx, C_r = C.comp Ct ∧ v_old = Ct.plug v_tgt) := by
    intro C; induction C with
    | hole => intro C_r v_tgt heq; exact Or.inr (Or.inr ⟨C_r, rfl, heq⟩)
    | box C' ih =>
      intro C_r v_tgt heq; cases C_r with
      | hole => exact Or.inr (Or.inl ⟨.box C', rfl, heq.symm, rfl⟩)
      | box Cr' =>
        simp only [SymValCtx.plug, SymVal.box.injEq] at heq
        rcases ih Cr' v_tgt heq with ⟨h1, h2⟩ | ⟨Ct, hc, hv, ha⟩ | ⟨Ct, hc, hv⟩
        · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
        · exact Or.inr (Or.inl ⟨Ct, by simp [hc, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩)
        · exact Or.inr (Or.inr ⟨Ct, by simp [hc, SymValCtx.comp], hv⟩)
      | _ => simp [SymValCtx.plug] at heq
    | borrowMut ℓ C' ih =>
      intro C_r v_tgt heq; cases C_r with
      | hole => exact Or.inr (Or.inl ⟨.borrowMut ℓ C', rfl, heq.symm, rfl⟩)
      | borrowMut _ Cr' =>
        simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
        rcases ih Cr' v_tgt heq' with ⟨h1, h2⟩ | ⟨Ct, hc, hv, ha⟩ | ⟨Ct, hc, hv⟩
        · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
        · exact Or.inr (Or.inl ⟨Ct, by simp [hc, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩)
        · exact Or.inr (Or.inr ⟨Ct, by simp [hc, SymValCtx.comp], hv⟩)
      | _ => simp [SymValCtx.plug] at heq
    | loanShr ℓ C' ih =>
      intro C_r v_tgt heq; cases C_r with
      | hole => exact Or.inr (Or.inl ⟨.loanShr ℓ C', rfl, heq.symm, rfl⟩)
      | loanShr _ Cr' =>
        simp only [SymValCtx.plug, SymVal.loanShr.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
        rcases ih Cr' v_tgt heq' with ⟨h1, h2⟩ | ⟨Ct, hc, hv, ha⟩ | ⟨Ct, hc, hv⟩
        · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
        · exact Or.inr (Or.inl ⟨Ct, by simp [hc, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩)
        · exact Or.inr (Or.inr ⟨Ct, by simp [hc, SymValCtx.comp], hv⟩)
      | _ => simp [SymValCtx.plug] at heq
    | tuple pre C' post ih =>
      intro C_r v_tgt heq; cases C_r with
      | hole => exact Or.inr (Or.inl ⟨.tuple pre C' post, rfl, heq.symm, rfl⟩)
      | tuple pre_r Cr' post_r =>
        simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
        by_cases hlt1 : pre_r.length < pre.length
        · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
          simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.tuple.injEq]
          exact (cm_list_append_set_lt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq.symm hlt1).symm
        · by_cases hlt2 : pre.length < pre_r.length
          · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
            simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.tuple.injEq]
            exact (cm_list_append_set_gt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq.symm hlt2).symm
          · obtain ⟨rfl, hc, rfl⟩ := cm_list_append_cons_eq_set heq.symm (by omega)
            rcases ih Cr' v_tgt hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩ | ⟨Ct, hct, hv⟩
            · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
            · exact Or.inr (Or.inl ⟨Ct, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩)
            · exact Or.inr (Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv⟩)
      | _ => simp [SymValCtx.plug] at heq
    | variant tid vid disc pre C' post ih =>
      intro C_r v_tgt heq; cases C_r with
      | hole => exact Or.inr (Or.inl ⟨.variant tid vid disc pre C' post, rfl, heq.symm, rfl⟩)
      | variant _ _ _ pre_r Cr' post_r =>
        simp only [SymValCtx.plug, SymVal.variant.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, heq'⟩
        by_cases hlt1 : pre_r.length < pre.length
        · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
          simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.variant.injEq]
          exact ⟨rfl, rfl, rfl, (cm_list_append_set_lt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt1).symm⟩
        · by_cases hlt2 : pre.length < pre_r.length
          · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
            simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.variant.injEq]
            exact ⟨rfl, rfl, rfl, (cm_list_append_set_gt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt2).symm⟩
          · obtain ⟨rfl, hc, rfl⟩ := cm_list_append_cons_eq_set heq'.symm (by omega)
            rcases ih Cr' v_tgt hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩ | ⟨Ct, hct, hv⟩
            · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
            · exact Or.inr (Or.inl ⟨Ct, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩)
            · exact Or.inr (Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv⟩)
      | _ => simp [SymValCtx.plug] at heq
    | array et pre C' post ih =>
      intro C_r v_tgt heq; cases C_r with
      | hole => exact Or.inr (Or.inl ⟨.array et pre C' post, rfl, heq.symm, rfl⟩)
      | array _ pre_r Cr' post_r =>
        simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
        by_cases hlt1 : pre_r.length < pre.length
        · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
          simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.array.injEq]
          exact ⟨rfl, (cm_list_append_set_lt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt1).symm⟩
        · by_cases hlt2 : pre.length < pre_r.length
          · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
            simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.array.injEq]
            exact ⟨rfl, (cm_list_append_set_gt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt2).symm⟩
          · obtain ⟨rfl, hc, rfl⟩ := cm_list_append_cons_eq_set heq'.symm (by omega)
            rcases ih Cr' v_tgt hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩ | ⟨Ct, hct, hv⟩
            · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
            · exact Or.inr (Or.inl ⟨Ct, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩)
            · exact Or.inr (Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv⟩)
      | _ => simp [SymValCtx.plug] at heq
    | slice et pre C' post ih =>
      intro C_r v_tgt heq; cases C_r with
      | hole => exact Or.inr (Or.inl ⟨.slice et pre C' post, rfl, heq.symm, rfl⟩)
      | slice _ pre_r Cr' post_r =>
        simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
        by_cases hlt1 : pre_r.length < pre.length
        · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
          simp only [cbCtxAdapt, hlt1, ↓reduceIte, SymValCtx.plug, SymVal.slice.injEq]
          exact ⟨rfl, (cm_list_append_set_lt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt1).symm⟩
        · by_cases hlt2 : pre.length < pre_r.length
          · refine Or.inl ⟨?_, fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
            simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte, SymValCtx.plug, SymVal.slice.injEq]
            exact ⟨rfl, (cm_list_append_set_gt pre_r post_r pre (Cr'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt2).symm⟩
          · obtain ⟨rfl, hc, rfl⟩ := cm_list_append_cons_eq_set heq'.symm (by omega)
            rcases ih Cr' v_tgt hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩ | ⟨Ct, hct, hv⟩
            · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
            · exact Or.inr (Or.inl ⟨Ct, by simp [hct, SymValCtx.comp], hv, by simp [cbCtxAdapt, ha]⟩)
            · exact Or.inr (Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv⟩)
      | _ => simp [SymValCtx.plug] at heq
  intro hr
  rcases cntWrite?_root_replace hlook hupd with
    ⟨x, _, hbx, hx, hroot, rfl⟩ | ⟨u, _, hbu, hu, hroot, rfl⟩
  · cases h with
    | anonHole _ _ => exact Or.inl ⟨hr, fun K => by rw [hbx]; rfl⟩
    | localHole y C_r =>
      by_cases hyx : y = x
      · subst hyx; simp only [SymHole.read?, hx, SymValCtx.extract?_eq_some_iff] at hr; rw [hroot, hbx] at hr ⊢
        simp only [cbHoleAdapt, ↓reduceIte, SymHole.comp, SymHole.read?, SymState.getLocal?_setLocal_self, SymValCtx.extract?_eq_some_iff]
        rcases hdich h_upd.ctx C_r v_tgt (by simpa [hbx] using hr) with ⟨h1, h2⟩ | ⟨Ct, hc, hv, _⟩ | ⟨Ct, hc, hv⟩
        · exact Or.inl ⟨h1.symm, fun K => by simp [cbHoleAdapt, hbx, h2 K]⟩
        · exact Or.inr (Or.inl ⟨Ct, hv, fun K => by
            simp only [cbHoleAdapt, ↓reduceIte, SymHole.comp]; rw [hc, cb_ctxAdapt_comp_left],
            by rw [hc, SymValCtx.plug_comp]⟩)
        · exact Or.inr (Or.inr ⟨Ct, by simp [hbx, SymHole.comp, hc], hv⟩)
      · rw [hbx]; simp only [cbHoleAdapt, hyx, ↓reduceIte, SymHole.comp, SymHole.read?,
          SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr ⊢
        exact Or.inl ⟨hr, fun K => by simp [cbHoleAdapt, hyx]⟩
  · cases h with
    | localHole _ _ => exact Or.inl ⟨hr, fun K => by rw [hbu]; rfl⟩
    | anonHole w C_r =>
      by_cases hwu : w = u
      · subst hwu; simp only [SymHole.read?, hu, SymValCtx.extract?_eq_some_iff] at hr; rw [hroot, hbu] at hr ⊢
        simp only [cbHoleAdapt, ↓reduceIte, SymHole.comp, SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff]
        rcases hdich h_upd.ctx C_r v_tgt (by simpa [hbu] using hr) with ⟨h1, h2⟩ | ⟨Ct, hc, hv, _⟩ | ⟨Ct, hc, hv⟩
        · exact Or.inl ⟨h1.symm, fun K => by simp [cbHoleAdapt, hbu, h2 K]⟩
        · exact Or.inr (Or.inl ⟨Ct, hv, fun K => by
            simp only [cbHoleAdapt, ↓reduceIte, SymHole.comp]; rw [hc, cb_ctxAdapt_comp_left],
            by rw [hc, SymValCtx.plug_comp]⟩)
        · exact Or.inr (Or.inr ⟨Ct, by simp [hbu, SymHole.comp, hc], hv⟩)
      · rw [hbu]; simp only [cbHoleAdapt, hwu, ↓reduceIte, SymHole.comp, SymHole.read?,
          SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hwu)] at hr ⊢
        exact Or.inl ⟨hr, fun K => by simp [cbHoleAdapt, hwu]⟩

private theorem cm_noBoxDeref_of_val_no_bdp {Ω : SymState} {h_bor h_src : SymHole} {ℓ : LLBC.Loan}
    {v_inner : SymVal} {bp : SymPlace} {it : SymTy}
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hno_bdp : boxDerefPtrPlacesInVal v_inner = [])
    (hread : h_src.read? Ω = some (.boxDerefPtr bp it)) :
    ¬ ∃ C_tail, h_src = h_bor.comp C_tail := by
  rintro ⟨C_tail, rfl⟩
  rw [SymHole.read?_comp, hbor, SymValCtx.extract?_eq_some_iff] at hread
  cases C_tail with
  | hole => cases hread
  | borrowMut _ C_i =>
    simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hread; rcases hread with ⟨_, rfl⟩
    have hmem : ∀ C' : SymValCtx, bp ∈ boxDerefPtrPlacesInVal (C'.plug (.boxDerefPtr bp it)) := by
      intro C'; induction C' with
      | hole => simp [boxDerefPtrPlacesInVal]
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [boxDerefPtrPlacesInVal] using ih
      | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
        simp only [SymValCtx.plug, boxDerefPtrPlacesInVal, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
        exact ⟨_, by simp, ih⟩
    have hm := hmem C_i; rw [hno_bdp] at hm; cases hm
  | _ => simp [SymValCtx.plug] at hread

private theorem cm_noStepIn_of_comp {h_bor h : SymHole} (C_step : SymValCtx)
    (hno : ¬ ∃ C_tail, h.comp C_step = h_bor.comp C_tail) : ¬ ∃ C_tail, h = h_bor.comp C_tail := by
  rintro ⟨C_tail, rfl⟩; exact hno ⟨C_tail.comp C_step, (SymHole.comp_assoc _ _ _).symm⟩

private theorem cm_resolvePlace_borrowMut_write_bot
    {Ω Ω' : SymState} {h_bor : SymHole} {ℓ : LLBC.Loan} {v_inner : SymVal} {ty_bot : SymTy}
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hno_bdp : boxDerefPtrPlacesInVal v_inner = [])
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω') :
    ∀ {bp : SymPlace} {hb : SymHole},
      ResolvePlace Ω bp hb →
      (¬ ∃ C_tail, hb = h_bor.comp C_tail) →
      ResolvePlace Ω' bp (cbHoleAdapt (.bot ty_bot) h_bor hb) := by
  intro bp hb hres; induction hres with
  | @loc y _ hlook_y =>
    intro _
    rcases cntWrite?_root_replace hbor hupd with ⟨x, _, hbx, _, _, rfl⟩ | ⟨_, _, hbu, _, _, rfl⟩
    · rw [hbx]; by_cases hyx : y = x
      · subst hyx; have hce : cbHoleAdapt (.bot ty_bot) (.localHole y h_bor.ctx) (.localHole y .hole) = .localHole y .hole := by
          cases h_bor.ctx <;> simp [cbHoleAdapt, cbCtxAdapt]
        rw [hce]; exact ResolvePlace.loc (SymState.getLocal?_setLocal_self _ _ _)
      · simp only [cbHoleAdapt, hyx, ↓reduceIte]; exact ResolvePlace.loc (by rwa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)])
    · rw [hbu]; exact ResolvePlace.loc hlook_y
  | @fieldTuple p h fid pre post f hp hread hfid ih =>
    intro hno; have ih' := ih (cm_noStepIn_of_comp (.tuple pre .hole post) hno)
    rcases cm_holeAdapt_read?_gen hbor hupd h (.tuple (pre ++ f :: post)) hread with ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr'⟩ | ⟨Ct, rfl, _⟩
    · rw [hk]; exact ResolvePlace.fieldTuple ih' hr' hfid
    · have ih'' : ResolvePlace Ω' p h := by have hcomp := hk .hole; rw [SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih'
      rw [hk]; cases Ct with | hole => cases hv | tuple pre_c C_c post_c =>
        simp only [SymValCtx.plug, SymVal.tuple.injEq] at hv
        by_cases hlt1 : pre.length < pre_c.length
        · have heq := cm_list_append_set_lt pre post pre_c f (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt1
          rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, ↓reduceIte]; exact ResolvePlace.fieldTuple ih'' hr' hfid
        · by_cases hlt2 : pre_c.length < pre.length
          · have heq := cm_list_append_set_gt pre post pre_c f (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt2
            rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]; exact ResolvePlace.fieldTuple ih'' hr' (by simp [hfid])
          · obtain ⟨rfl, _, rfl⟩ := cm_list_append_cons_eq_set hv (by omega)
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte]; exact ResolvePlace.fieldTuple ih'' hr' hfid
      | _ => simp [SymValCtx.plug] at hv
    · exact False.elim (cm_noStepIn_of_comp (.tuple pre .hole post) hno ⟨Ct, rfl⟩)
  | @fieldVariant p h tyId vid disc fid pre post f hp hread hfid ih =>
    intro hno; have ih' := ih (cm_noStepIn_of_comp (.variant tyId vid disc pre .hole post) hno)
    rcases cm_holeAdapt_read?_gen hbor hupd h (.variant tyId vid disc (pre ++ f :: post)) hread with ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr'⟩ | ⟨Ct, rfl, _⟩
    · rw [hk]; exact ResolvePlace.fieldVariant ih' hr' hfid
    · have ih'' : ResolvePlace Ω' p h := by have hcomp := hk .hole; rw [SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih'
      rw [hk]; cases Ct with | hole => cases hv | variant _ _ _ pre_c C_c post_c =>
        simp only [SymValCtx.plug, SymVal.variant.injEq] at hv; rcases hv with ⟨rfl, rfl, rfl, hv⟩
        by_cases hlt1 : pre.length < pre_c.length
        · have heq := cm_list_append_set_lt pre post pre_c f (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt1
          rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, ↓reduceIte]; exact ResolvePlace.fieldVariant ih'' hr' hfid
        · by_cases hlt2 : pre_c.length < pre.length
          · have heq := cm_list_append_set_gt pre post pre_c f (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt2
            rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]; exact ResolvePlace.fieldVariant ih'' hr' (by simp [hfid])
          · obtain ⟨rfl, _, rfl⟩ := cm_list_append_cons_eq_set hv (by omega)
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte]; exact ResolvePlace.fieldVariant ih'' hr' hfid
      | _ => simp [SymValCtx.plug] at hv
    · exact False.elim (cm_noStepIn_of_comp (.variant tyId vid disc pre .hole post) hno ⟨Ct, rfl⟩)
  | @indexArray p h elemTy idx fromEnd pre post e hp hread hidx ih =>
    intro hno; have ih' := ih (cm_noStepIn_of_comp (.array elemTy pre .hole post) hno)
    rcases cm_holeAdapt_read?_gen hbor hupd h (.array elemTy (pre ++ e :: post)) hread with ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr'⟩ | ⟨Ct, rfl, _⟩
    · rw [hk]; exact ResolvePlace.indexArray ih' hr' hidx
    · have ih'' : ResolvePlace Ω' p h := by have hcomp := hk .hole; rw [SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih'
      rw [hk]; cases Ct with | hole => cases hv | array _ pre_c C_c post_c =>
        simp only [SymValCtx.plug, SymVal.array.injEq] at hv; rcases hv with ⟨rfl, hv⟩
        by_cases hlt1 : pre.length < pre_c.length
        · have heq := cm_list_append_set_lt pre post pre_c e (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt1
          rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, ↓reduceIte]; exact ResolvePlace.indexArray ih'' hr' (by simpa [List.length_set] using hidx)
        · by_cases hlt2 : pre_c.length < pre.length
          · have heq := cm_list_append_set_gt pre post pre_c e (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt2
            rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]; exact ResolvePlace.indexArray ih'' hr' (by simpa [List.length_set] using hidx)
          · obtain ⟨rfl, _, rfl⟩ := cm_list_append_cons_eq_set hv (by omega)
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte]; exact ResolvePlace.indexArray ih'' hr' hidx
      | _ => simp [SymValCtx.plug] at hv
    · exact False.elim (cm_noStepIn_of_comp (.array elemTy pre .hole post) hno ⟨Ct, rfl⟩)
  | @indexSlice p h elemTy idx fromEnd pre post e hp hread hidx ih =>
    intro hno; have ih' := ih (cm_noStepIn_of_comp (.slice elemTy pre .hole post) hno)
    rcases cm_holeAdapt_read?_gen hbor hupd h (.slice elemTy (pre ++ e :: post)) hread with ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr'⟩ | ⟨Ct, rfl, _⟩
    · rw [hk]; exact ResolvePlace.indexSlice ih' hr' hidx
    · have ih'' : ResolvePlace Ω' p h := by have hcomp := hk .hole; rw [SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih'
      rw [hk]; cases Ct with | hole => cases hv | slice _ pre_c C_c post_c =>
        simp only [SymValCtx.plug, SymVal.slice.injEq] at hv; rcases hv with ⟨rfl, hv⟩
        by_cases hlt1 : pre.length < pre_c.length
        · have heq := cm_list_append_set_lt pre post pre_c e (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt1
          rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, ↓reduceIte]; exact ResolvePlace.indexSlice ih'' hr' (by simpa [List.length_set] using hidx)
        · by_cases hlt2 : pre_c.length < pre.length
          · have heq := cm_list_append_set_gt pre post pre_c e (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt2
            rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]; exact ResolvePlace.indexSlice ih'' hr' (by simpa [List.length_set] using hidx)
          · obtain ⟨rfl, _, rfl⟩ := cm_list_append_cons_eq_set hv (by omega)
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte]; exact ResolvePlace.indexSlice ih'' hr' hidx
      | _ => simp [SymValCtx.plug] at hv
    · exact False.elim (cm_noStepIn_of_comp (.slice elemTy pre .hole post) hno ⟨Ct, rfl⟩)
  | @derefMut p h ℓ' inner hp hread ih =>
    intro hno; have ih' := ih (cm_noStepIn_of_comp (.borrowMut ℓ' .hole) hno)
    rcases cm_holeAdapt_read?_gen hbor hupd h (.borrowMut ℓ' inner) hread with ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr'⟩ | ⟨Ct, rfl, _⟩
    · rw [hk]; exact ResolvePlace.derefMut ih' hr'
    · have ih'' : ResolvePlace Ω' p h := by have hcomp := hk .hole; rw [SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih'
      rw [hk]; cases Ct with
      | hole => exact False.elim (hno ⟨.borrowMut ℓ' .hole, rfl⟩)
      | borrowMut _ _ => simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hv; rcases hv with ⟨rfl, _⟩; simp only [cbCtxAdapt]; exact ResolvePlace.derefMut ih'' hr'
      | _ => simp [SymValCtx.plug] at hv
    · exact False.elim (cm_noStepIn_of_comp (.borrowMut ℓ' .hole) hno ⟨Ct, rfl⟩)
  | @derefBox p h inner hp hread ih =>
    intro hno; have ih' := ih (cm_noStepIn_of_comp (.box .hole) hno)
    rcases cm_holeAdapt_read?_gen hbor hupd h (.box inner) hread with ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr'⟩ | ⟨Ct, rfl, _⟩
    · rw [hk]; exact ResolvePlace.derefBox ih' hr'
    · have ih'' : ResolvePlace Ω' p h := by have hcomp := hk .hole; rw [SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih'
      rw [hk]; cases Ct with | hole => cases hv | box _ => simp only [cbCtxAdapt]; exact ResolvePlace.derefBox ih'' hr' | _ => simp [SymValCtx.plug] at hv
    · exact False.elim (cm_noStepIn_of_comp (.box .hole) hno ⟨Ct, rfl⟩)
  | @derefBoxPtr p boxPlace h h_box innerTy inner hp hread hbox hreadBox ihp ihBox =>
    intro hno
    have hno_h := cm_noBoxDeref_of_val_no_bdp hbor hno_bdp hread
    have ihp' := ihp hno_h
    have ihBox' := ihBox (cm_noStepIn_of_comp (.box .hole) hno)
    have hread' : (cbHoleAdapt (.bot ty_bot) h_bor h).read? Ω' = some (.boxDerefPtr boxPlace innerTy) := by
      rcases cm_holeAdapt_read?_gen hbor hupd h (.boxDerefPtr boxPlace innerTy) hread with ⟨hr', _⟩ | ⟨Ct, hv, _, _⟩ | ⟨Ct, rfl, _⟩
      · exact hr'
      · cases Ct with | hole => cases hv | _ => simp [SymValCtx.plug] at hv
      · exact False.elim (hno_h ⟨Ct, rfl⟩)
    rcases cm_holeAdapt_read?_gen hbor hupd h_box (.box inner) hreadBox with ⟨hr_b, hk_b⟩ | ⟨Ct, hv_b, hk_b, hr_b⟩ | ⟨Ct, rfl, _⟩
    · rw [hk_b]; exact ResolvePlace.derefBoxPtr ihp' hread' ihBox' hr_b
    · have ihBox'' : ResolvePlace Ω' boxPlace h_box := by
        have hcomp := hk_b .hole; rw [SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ihBox'
      rw [hk_b]; cases Ct with | hole => cases hv_b | box _ => simp only [cbCtxAdapt]; exact ResolvePlace.derefBoxPtr ihp' hread' ihBox'' hr_b | _ => simp [SymValCtx.plug] at hv_b
    · exact False.elim (cm_noStepIn_of_comp (.box .hole) hno ⟨Ct, rfl⟩)

private theorem cm_ctxShape_llbc_adapt_box {krate : Crate}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal}
    {repl : LLBCVal → LLBCVal}
    (hsh : CbReplShape (krate := krate) C τ v_llbc τ_sub v_sub repl) :
    ∀ (C_r : SymValCtx) (ℓ : LLBC.Loan) (v_inner v_new inner : SymVal) (w : LLBCVal),
      (∀ C_tail, C_r ≠ C.comp C_tail) →
      C.plug (.borrowMut ℓ v_inner) = C_r.plug (.box inner) →
      symValCtxLLBC? C_r v_llbc = some w →
      ∀ u p_heap iv, w = .box p_heap iv →
        ∃ iv', symValCtxLLBC? (cbCtxAdapt v_new C C_r) (repl u) = some (.box p_heap iv') := by
  induction hsh with
  | hole _ _ => intro C_r _ _ _ _ _ hno _ _ _ _ _ _; exact False.elim (hno C_r rfl)
  | pattern _ _ ih => exact ih
  | @tuple pre post C_i _ _ _ vs_pre v_mid vs_post _ _ repl_i _ _ hvs_pre _ _ ih =>
    intro C_r ℓ v_inner v_new inner w hno heq hll u p_heap iv hw
    rw [cb_symValCtxLLBC?_adapt]; cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | tuple pre_r C_r' post_r =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq; simp only [symValCtxLLBC?] at hll ⊢
      by_cases hne : pre_r.length = pre.length
      · obtain ⟨_, hmid, _⟩ := cm_list_append_cons_eq_set heq.symm hne
        simp only [hne.trans hvs_pre.symm, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.bind_some] at hll ⊢
        obtain ⟨iv', hiv'⟩ := ih C_r' ℓ v_inner v_new inner w (fun Ct h => hno Ct (by simp [SymValCtx.comp, h])) hmid.symm hll u p_heap iv hw
        exact ⟨iv', by simpa [cb_symValCtxLLBC?_adapt] using hiv'⟩
      · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
        refine ⟨iv, ?_⟩; rw [cm_append_getElem?_ne vs_pre vs_post v_mid (repl_i u) hne_vs, hll, hw]
    | _ => simp [SymValCtx.plug] at heq
  | @struct _ _ _ _ _ pre post C_i _ _ _ vs_pre v_mid vs_post _ _ repl_i _ _ _ hvs_pre _ _ ih =>
    intro C_r ℓ v_inner v_new inner w hno heq hll u p_heap iv hw
    rw [cb_symValCtxLLBC?_adapt]; cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | tuple pre_r C_r' post_r =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq; simp only [symValCtxLLBC?] at hll ⊢
      by_cases hne : pre_r.length = pre.length
      · obtain ⟨_, hmid, _⟩ := cm_list_append_cons_eq_set heq.symm hne
        simp only [hne.trans hvs_pre.symm, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.bind_some] at hll ⊢
        obtain ⟨iv', hiv'⟩ := ih C_r' ℓ v_inner v_new inner w (fun Ct h => hno Ct (by simp [SymValCtx.comp, h])) hmid.symm hll u p_heap iv hw
        exact ⟨iv', by simpa [cb_symValCtxLLBC?_adapt] using hiv'⟩
      · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
        refine ⟨iv, ?_⟩; rw [cm_append_getElem?_ne vs_pre vs_post v_mid (repl_i u) hne_vs, hll, hw]
    | _ => simp [SymValCtx.plug] at heq
  | @variant _ _ _ _ _ _ pre post C_i _ _ _ vs_pre v_mid vs_post _ _ repl_i _ _ _ hvs_pre _ _ ih =>
    intro C_r ℓ v_inner v_new inner w hno heq hll u p_heap iv hw
    rw [cb_symValCtxLLBC?_adapt]; cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | variant _ _ _ pre_r C_r' post_r =>
      simp only [SymValCtx.plug, SymVal.variant.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, heq'⟩
      simp only [symValCtxLLBC?, beq_self_eq_true, ↓reduceIte] at hll ⊢
      by_cases hne : pre_r.length = pre.length
      · obtain ⟨_, hmid, _⟩ := cm_list_append_cons_eq_set heq'.symm hne
        simp only [hne.trans hvs_pre.symm, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.bind_some] at hll ⊢
        obtain ⟨iv', hiv'⟩ := ih C_r' ℓ v_inner v_new inner w (fun Ct h => hno Ct (by simp [SymValCtx.comp, h])) hmid.symm hll u p_heap iv hw
        exact ⟨iv', by simpa [cb_symValCtxLLBC?_adapt] using hiv'⟩
      · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
        refine ⟨iv, ?_⟩; rw [cm_append_getElem?_ne vs_pre vs_post v_mid (repl_i u) hne_vs, hll, hw]
    | _ => simp [SymValCtx.plug] at heq
  | @array _ _ pre post C_i _ _ vs_pre v_mid vs_post _ _ repl_i hvs_pre _ ih =>
    intro C_r ℓ v_inner v_new inner w hno heq hll u p_heap iv hw
    rw [cb_symValCtxLLBC?_adapt]; cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | array _ pre_r C_r' post_r =>
      simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, heq'⟩; simp only [symValCtxLLBC?] at hll ⊢
      by_cases hne : pre_r.length = pre.length
      · obtain ⟨_, hmid, _⟩ := cm_list_append_cons_eq_set heq'.symm hne
        simp only [hne.trans hvs_pre.symm, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.bind_some] at hll ⊢
        obtain ⟨iv', hiv'⟩ := ih C_r' ℓ v_inner v_new inner w (fun Ct h => hno Ct (by simp [SymValCtx.comp, h])) hmid.symm hll u p_heap iv hw
        exact ⟨iv', by simpa [cb_symValCtxLLBC?_adapt] using hiv'⟩
      · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
        refine ⟨iv, ?_⟩; rw [cm_append_getElem?_ne vs_pre vs_post v_mid (repl_i u) hne_vs, hll, hw]
    | _ => simp [SymValCtx.plug] at heq
  | @slice _ _ pre post C_i _ _ vs_pre v_mid vs_post _ _ repl_i hvs_pre _ ih =>
    intro C_r ℓ v_inner v_new inner w hno heq hll u p_heap iv hw
    rw [cb_symValCtxLLBC?_adapt]; cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | slice _ pre_r C_r' post_r =>
      simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, heq'⟩; simp only [symValCtxLLBC?] at hll ⊢
      by_cases hne : pre_r.length = pre.length
      · obtain ⟨_, hmid, _⟩ := cm_list_append_cons_eq_set heq'.symm hne
        simp only [hne.trans hvs_pre.symm, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.bind_some] at hll ⊢
        obtain ⟨iv', hiv'⟩ := ih C_r' ℓ v_inner v_new inner w (fun Ct h => hno Ct (by simp [SymValCtx.comp, h])) hmid.symm hll u p_heap iv hw
        exact ⟨iv', by simpa [cb_symValCtxLLBC?_adapt] using hiv'⟩
      · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
        refine ⟨iv, ?_⟩; rw [cm_append_getElem?_ne vs_pre vs_post v_mid (repl_i u) hne_vs, hll, hw]
    | _ => simp [SymValCtx.plug] at heq
  | @sliceArray _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro C_r _ _ _ _ _ _ heq hll _ _ _ _
    cases C_r with | hole => simp [SymValCtx.plug] at heq | slice _ _ _ _ => simp [symValCtxLLBC?] at hll | _ => simp [SymValCtx.plug] at heq
  | @box C_i _ p_h _ _ _ repl_i _ ih =>
    intro C_r ℓ v_inner v_new inner w hno heq hll u p_heap iv hw
    rw [cb_symValCtxLLBC?_adapt]; cases C_r with
    | hole =>
      simp only [symValCtxLLBC?, Option.some.injEq] at hll; subst hll
      injection hw with hp _; subst hp; exact ⟨repl_i u, rfl⟩
    | box C_r' =>
      simp only [SymValCtx.plug, SymVal.box.injEq] at heq; simp only [symValCtxLLBC?] at hll ⊢
      obtain ⟨iv', hiv'⟩ := ih C_r' ℓ v_inner v_new inner w (fun Ct h => hno Ct (by simp [SymValCtx.comp, h])) heq hll u p_heap iv hw
      exact ⟨iv', by simpa [cb_symValCtxLLBC?_adapt] using hiv'⟩
    | _ => simp [SymValCtx.plug] at heq
  | @borrowMut _ C_i _ _ _ _ _ repl_i _ ih =>
    intro C_r ℓ v_inner v_new inner w hno heq hll u p_heap iv hw
    rw [cb_symValCtxLLBC?_adapt]; cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | borrowMut _ C_r' =>
      simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq; rcases heq with ⟨_, heq'⟩
      simp only [symValCtxLLBC?] at hll ⊢
      obtain ⟨iv', hiv'⟩ := ih C_r' ℓ v_inner v_new inner w (fun Ct h => hno Ct (by simp [SymValCtx.comp, h])) heq' hll u p_heap iv hw
      exact ⟨iv', by simpa [cb_symValCtxLLBC?_adapt] using hiv'⟩
    | _ => simp [SymValCtx.plug] at heq
where
  cm_append_getElem?_ne {α : Type _} (vs_pre vs_post : List α) (v₁ v₂ : α) {i : Nat}
      (hne : i ≠ vs_pre.length) : (vs_pre ++ v₂ :: vs_post)[i]? = (vs_pre ++ v₁ :: vs_post)[i]? := by
    by_cases hlt : i < vs_pre.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · have hs₁ : vs_pre.length ≤ i := Nat.le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hne.symm)
      rw [List.getElem?_append_right hs₁, List.getElem?_append_right hs₁]
      cases hi : i - vs_pre.length with | zero => omega | succ _ => simp [List.getElem?_cons_succ]

/-- Step-1 `BoxDerefPtrCoherence` transport across `h_bor.write? Ω (.bot ty_bot) = some Ω₁`
    under `noBoxDerefIntoMutHole Ω h_bor = true` (`#8`, `#9`, `#10`, `#11`). -/
theorem cs_boxDerefPtrCoherence_of_hole_write_mutBor_bot
    (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId)
    {llbcLoc : LocalId → LLBCVal} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {Ω Ω₁ : SymState} {h_bor : SymHole} {ℓ : LLBC.Loan} {v_in : SymVal} {ty_bot : SymTy}
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hno_boxDeref : noBoxDerefIntoMutHole Ω h_bor = true)
    (hno_bdp : boxDerefPtrPlacesInVal v_in = [])
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω₁)
    (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal)
    (hll_spec :
      (∃ (x : LocalId) (C : SymValCtx) (τ τ_sub : SymTy) (v_sub : LLBCVal)
          (repl : LLBCVal → LLBCVal) (u : LLBCVal),
        h_bor = .localHole x C ∧ CbReplShape (krate := env.krate) C τ (llbcLoc x) τ_sub v_sub repl ∧
        llbcLoc' = (fun y => if y = x then repl u else llbcLoc y) ∧ llbcAnon' = llbcAnon) ∨
      (∃ (u_id : LLBC.Unnamed) (C : SymValCtx) (τ τ_sub : SymTy) (v_sub : LLBCVal)
          (repl : LLBCVal → LLBCVal) (u : LLBCVal),
        h_bor = .anonHole u_id C ∧ CbReplShape (krate := env.krate) C τ (llbcAnon u_id) τ_sub v_sub repl ∧
        llbcLoc' = llbcLoc ∧ llbcAnon' = (fun w => if w = u_id then repl u else llbcAnon w)) ∨
      (∃ (u_id : LLBC.Unnamed),
        h_bor = .anonHole u_id .hole ∧ llbcLoc' = llbcLoc ∧
        llbcAnon' = (fun w => if w = u_id then .bot else llbcAnon w))) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc' llbcAnon' Ω₁ := by
  have hno_container : cbIsContainer (.bot ty_bot) = false := rfl
  have hbot_nobox : boxDerefPtrPlacesInVal (.bot ty_bot) = [] := by simp [boxDerefPtrPlacesInVal]
  have hsub : ∀ bp ∈ Ω₁.allBoxDerefPtrPlaces, bp ∈ Ω.allBoxDerefPtrPlaces := fun bp hm => by
    rcases allBoxDerefPtrPlaces_write?_sub hupd bp hm with hw | hold
    · rw [hbot_nobox] at hw; cases hw
    · exact hold
  have h_alive_box : ∀ {bp hb inner}, bp ∈ Ω₁.allBoxDerefPtrPlaces →
      ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) →
      ∃ inner', ResolvePlace Ω₁ bp (cbHoleAdapt (.bot ty_bot) h_bor hb) ∧
        (cbHoleAdapt (.bot ty_bot) h_bor hb).read? Ω₁ = some (.box inner') := by
    intro bp hb inner hbp' hres hread
    have hno_hb : ¬ ∃ C_tail, hb = h_bor.comp C_tail := fun ⟨Ct, hc⟩ =>
      noBoxDerefIntoMutHole_ne_comp hno_boxDeref (hsub bp hbp') hres Ct hc
    refine ⟨_, cm_resolvePlace_borrowMut_write_bot hbor hno_bdp hupd hres hno_hb, ?_⟩
    rcases cm_holeAdapt_read?_gen hbor hupd hb (.box inner) hread with ⟨hr', _⟩ | ⟨Ct, hv, ha, hr'⟩ | ⟨Ct, rfl, _⟩
    · exact hr'
    · rw [ha]; cases Ct with | hole => cases hv | box _ => exact hr' | _ => simp [SymValCtx.plug] at hv
    · exact False.elim (hno_hb ⟨Ct, rfl⟩)
  have hrev_read : ∀ (h_src : SymHole) (bp : SymPlace) (it : SymTy),
      h_src.read? Ω₁ = some (.boxDerefPtr bp it) →
      (cbHoleAdapt (.borrowMut ℓ v_in) h_bor h_src).read? Ω = some (.boxDerefPtr bp it) ∧
      (∀ C_r u_id, h_bor = .anonHole u_id C_r → ∀ C_s, h_src = .anonHole u_id C_s →
        C_r.plug (.bot ty_bot) = C_s.plug (.boxDerefPtr bp it)) := by
    intro h_src bp it hr'
    have hdisj_b : ∀ K : SymValCtx, SymVal.bot ty_bot = K.plug (.boxDerefPtr bp it) →
        K = .hole ∧ SymVal.bot ty_bot = .boxDerefPtr bp it := fun K h => by
      cases K with | hole => cases h | _ => simp [SymValCtx.plug] at h
    rcases cntWrite?_root_replace hbor hupd with ⟨x, _, hbx, hx, hroot, rfl⟩ | ⟨u, _, hbu, hu, hroot, rfl⟩
    · refine ⟨?_, fun _ _ hb => by rw [hb] at hbx; cases hbx⟩
      cases h_src with
      | anonHole _ _ => rw [hbx]; exact hr'
      | localHole y C_s =>
        rw [hbx]; by_cases hyx : y = x
        · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self, SymValCtx.extract?_eq_some_iff] at hr'
          simp only [cbHoleAdapt, ↓reduceIte, SymHole.read?, hx, SymValCtx.extract?_eq_some_iff]; rw [hroot]
          rcases cm_ctxAdapt_dichotomy_mutBor (.bot ty_bot) (.borrowMut ℓ v_in)
              h_bor.ctx C_s (.boxDerefPtr bp it) hdisj_b (by intro h; cases h) hr' with ⟨h1, _⟩ | ⟨Ct, _, hv, _⟩
          · exact h1.symm
          · cases Ct with | hole => cases hv | _ => simp [SymValCtx.plug] at hv
        · simp only [cbHoleAdapt, hyx, ↓reduceIte, SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr' ⊢; exact hr'
    · refine ⟨?_, fun C_r u_id hb C_s hs => ?_⟩
      · cases h_src with
        | localHole _ _ => rw [hbu]; exact hr'
        | anonHole w C_s =>
          rw [hbu]; by_cases hwu : w = u
          · subst hwu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr'
            simp only [cbHoleAdapt, ↓reduceIte, SymHole.read?, hu, SymValCtx.extract?_eq_some_iff]; rw [hroot]
            rcases cm_ctxAdapt_dichotomy_mutBor (.bot ty_bot) (.borrowMut ℓ v_in)
                h_bor.ctx C_s (.boxDerefPtr bp it) hdisj_b (by intro h; cases h) hr' with ⟨h1, _⟩ | ⟨Ct, _, hv, _⟩
            · exact h1.symm
            · cases Ct with | hole => cases hv | _ => simp [SymValCtx.plug] at hv
          · simp only [cbHoleAdapt, hwu, ↓reduceIte, SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hwu)] at hr' ⊢; exact hr'
      · rw [hb] at hbu; injection hbu with huu hcc; subst huu hcc hs
        simp only [SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr'; exact hr'
  have hraw_pres : ∀ (bp : SymPlace) (p_heap : MrPlace) (h_src : SymHole) (it : SymTy),
      h_src.read? Ω₁ = some (.boxDerefPtr bp it) →
      (∀ hs it', hs.read? Ω = some (.boxDerefPtr bp it') →
        holeLLBCVal? llbcLoc llbcAnon hs = some (.rawPtr p_heap.ptr)) →
      holeLLBCVal? llbcLoc' llbcAnon' h_src = some (.rawPtr p_heap.ptr) := by
    intro bp p_heap h_src it hr' hraw
    obtain ⟨hread_src, h_an⟩ := hrev_read h_src bp it hr'
    have hll_raw := hraw (cbHoleAdapt (.borrowMut ℓ v_in) h_bor h_src) it hread_src
    have h_adapt_not_in : ∀ (C C_s : SymValCtx),
        C.plug (.bot ty_bot) = C_s.plug (.boxDerefPtr bp it) →
        C.plug (.borrowMut ℓ v_in) = (cbCtxAdapt (.borrowMut ℓ v_in) C C_s).plug (.boxDerefPtr bp it) := by
      intro C C_s heq'
      have hdisj_b : ∀ K : SymValCtx, SymVal.bot ty_bot = K.plug (.boxDerefPtr bp it) →
          K = .hole ∧ SymVal.bot ty_bot = .boxDerefPtr bp it := fun K h => by
        cases K with | hole => cases h | _ => simp [SymValCtx.plug] at h
      rcases cm_ctxAdapt_dichotomy_mutBor (.bot ty_bot) (.borrowMut ℓ v_in)
          C C_s (.boxDerefPtr bp it) hdisj_b (by intro h; cases h) heq' with ⟨h1, _⟩ | ⟨Ct, _, hv, _⟩
      · exact h1.symm
      · cases Ct with | hole => cases hv | _ => simp [SymValCtx.plug] at hv
    rcases hll_spec with
      ⟨x, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ |
      ⟨u_id, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ |
      ⟨u_id, rfl, rfl, rfl⟩
    · cases h_src with | anonHole _ _ => exact hll_raw | localHole y C_s =>
        by_cases hyx : y = x
        · subst hyx
          have heq_plug' : C.plug (.bot ty_bot) = C_s.plug (.boxDerefPtr bp it) := by
            rcases cntWrite?_root_replace hbor hupd with ⟨_, _, hbx, _, _, rfl⟩ | ⟨_, _, hbu, _, _, _⟩
            · cases hbx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self, SymValCtx.extract?_eq_some_iff] at hr'; exact hr'
            · cases hbu
          simp only [cbHoleAdapt, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢
          have hll_src := (cb_ctxShape_llbc_adapt hsh).2 (cbCtxAdapt (.borrowMut ℓ v_in) C C_s)
            (.borrowMut ℓ v_in) (.bot ty_bot) (.boxDerefPtr bp it) (.rawPtr p_heap.ptr)
            hno_container (h_adapt_not_in C C_s heq_plug') hll_raw ⟨rfl, by intro h; cases h⟩ u_val
          rw [cb_symValCtxLLBC?_adapt, cb_symValCtxLLBC?_adapt] at hll_src; exact hll_src
        · simp only [cbHoleAdapt, hyx, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢; exact hll_raw
    · cases h_src with | localHole _ _ => exact hll_raw | anonHole w C_s =>
        by_cases hwu : w = u_id
        · subst hwu; simp only [cbHoleAdapt, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢
          have hll_src := (cb_ctxShape_llbc_adapt hsh).2 (cbCtxAdapt (.borrowMut ℓ v_in) C C_s)
            (.borrowMut ℓ v_in) (.bot ty_bot) (.boxDerefPtr bp it) (.rawPtr p_heap.ptr)
            hno_container (h_adapt_not_in C C_s (h_an C u_id rfl C_s rfl)) hll_raw ⟨rfl, by intro h; cases h⟩ u_val
          rw [cb_symValCtxLLBC?_adapt, cb_symValCtxLLBC?_adapt] at hll_src; exact hll_src
        · simp only [cbHoleAdapt, hwu, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢; exact hll_raw
    · cases h_src with | localHole _ _ => exact hll_raw | anonHole w C_s =>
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
  unfold BoxDerefPtrCoherence; iintro ⟨%halive, #Hlist⟩
  have halive' : Ω₁.boxDerefPtrsAlive := fun bp hm =>
    let ⟨hb, inner, hres, hread⟩ := halive bp (hsub bp hm)
    let ⟨_, hres', hread'⟩ := h_alive_box hm hres hread
    ⟨cbHoleAdapt (.bot ty_bot) h_bor hb, _, hres', hread'⟩
  isplitr; · ipureintro; exact halive'
  iapply (hbig_intro Ω₁.allBoxDerefPtrPlaces fun bp hm' => ?_) $$ Hlist
  have hm := hsub bp hm'; iintro #HL
  icases (BigSepL.bigSepL_mem (PROP := IProp GF) hm) $$ HL with #Hbp
  unfold BoxDerefPtrTargetCoh
  icases Hbp with ⟨%hb, %inner, %p_heap, %inner_v, %⟨hres, hread, hll_hb, hraw⟩, #Hbak⟩
  obtain ⟨inner', hres', hread'⟩ := h_alive_box hm' hres hread
  have hno_hb : ∀ C_t, hb ≠ h_bor.comp C_t := noBoxDerefIntoMutHole_ne_comp hno_boxDeref hm hres
  have hbak' : boxTargetBak env fr localPty? Ω hb ⊢@{IProp GF} boxTargetBak env fr localPty? Ω₁ (cbHoleAdapt (.bot ty_bot) h_bor hb) := by
    have hloc := hres.isLocal; cases hb with | anonHole _ _ => simp [SymHole.isLocal] at hloc | localHole y _ =>
      cases h_bor with | anonHole _ _ => exact .rfl | localHole x _ => by_cases hyx : y = x <;> simp [cbHoleAdapt, hyx, boxTargetBak] <;> exact .rfl
  have hll_hb' : ∃ inner_v', holeLLBCVal? llbcLoc' llbcAnon' (cbHoleAdapt (.bot ty_bot) h_bor hb) = some (.box p_heap inner_v') := by
    have hloc := hres.isLocal
    rcases hll_spec with ⟨x, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ |
        ⟨u_id, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ | ⟨u_id, rfl, rfl, rfl⟩
    · cases hb with | anonHole _ _ => simp [SymHole.isLocal] at hloc | localHole y C_r =>
        by_cases hyx : y = x
        · subst hyx
          have heq_plug : C.plug (.borrowMut ℓ v_in) = C_r.plug (.box inner) := by
            rcases cntWrite?_root_replace hbor hupd with ⟨_, _, hbx, hx, hroot, rfl⟩ | ⟨_, _, hbu, _, _, _⟩
            · cases hbx; simp only [SymHole.read?, hx, SymValCtx.extract?_eq_some_iff] at hread; rw [hroot] at hread; exact hread
            · cases hbu
          simp only [cbHoleAdapt, ↓reduceIte, holeLLBCVal?] at hll_hb ⊢
          have hll_src := cm_ctxShape_llbc_adapt_box hsh C_r ℓ v_in (.bot ty_bot) inner (.box p_heap inner_v)
            (fun Ct h => hno_hb Ct (by simp [SymHole.comp, h])) heq_plug hll_hb u_val p_heap inner_v rfl
          rwa [cb_symValCtxLLBC?_adapt] at hll_src
        · simp only [cbHoleAdapt, hyx, ↓reduceIte, holeLLBCVal?] at hll_hb ⊢; exact ⟨inner_v, hll_hb⟩
    · cases hb with | anonHole _ _ => simp [SymHole.isLocal] at hloc | localHole _ _ => exact ⟨inner_v, hll_hb⟩
    · cases hb with | anonHole _ _ => simp [SymHole.isLocal] at hloc | localHole _ _ => exact ⟨inner_v, hll_hb⟩
  obtain ⟨inner_v', hll_hb_eq⟩ := hll_hb'
  iexists cbHoleAdapt (.bot ty_bot) h_bor hb, inner', p_heap, inner_v'
  isplitr; · ipureintro; exact ⟨hres', hread', hll_hb_eq, fun h_src it hr' => hraw_pres bp p_heap h_src it hr' hraw⟩
  · iapply hbak'; iexact Hbak

/-- Plug-level `AnonValMutPayloads` transport for Mode-A `h_bor = .anonHole u C` writing
    `.bot ty_bot` across two-step `endMutLoanLocal` or `endMutLoanAbs` (`Ω → Ω'`, `env_exec → env'`). -/
theorem cs_anonValMutPayloads_plug_write_bot_vals
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω Ω' : SymState} {env_exec env' : SymExecEnv ctx} (placePin : BackSlotKey → List MrPlace)
    (hev_congr : ∀ w τ_in (a_in : ctx.carrier τ_in),
      (∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' env'.vals w τ_in a_in)
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal}
    {repl : LLBCVal → LLBCVal} {v_old : SymVal} {ty_bot : SymTy}
    (hnb : C.insideBorrowMut = false)
    (hbr_new : ∀ ℓ₀, (C.plug (.bot ty_bot)).containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀)
    (hsh : CbReplShape (krate := env.krate) C τ v_llbc τ_sub v_sub repl) :
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
        (C.plug v_old) τ v_llbc ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env' placePin
        (C.plug (.bot ty_bot)) τ (repl .bot) := by
  have hleaf : AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_old τ_sub v_sub ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env' placePin (.bot ty_bot) τ_sub .bot := by
    rw [AnonValMutPayloads_emp_of_leaf env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env' placePin trivial τ_sub .bot]
    iintro _; itrivial
  have hlist : ∀ (pre post : List SymVal) (m₁ m₂ : SymVal)
      (τ_pre : List SymTy) (τ_mid : SymTy) (τ_post : List SymTy)
      (vs_pre : List LLBCVal) (v_mid v_mid' : LLBCVal) (vs_post : List LLBCVal),
      (∀ w ∈ pre ++ post, ∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀) →
      τ_pre.length = pre.length → vs_pre.length = pre.length →
      (AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin m₁ τ_mid v_mid ⊢@{IProp GF}
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env' placePin m₂ τ_mid v_mid') →
      AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
          (pre ++ m₁ :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post) ⊢@{IProp GF}
        AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env' placePin
          (pre ++ m₂ :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid' :: vs_post) := by
    intro pre; induction pre with
    | nil =>
      intro post m₁ m₂ τ_pre τ_mid τ_post vs_pre v_mid v_mid' vs_post hbr_l hτ hvs hmid
      cases τ_pre <;> cases vs_pre <;> try (simp at hτ hvs; done)
      simp only [List.nil_append]; rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
      dsimp only [List.headD, List.tail]; iintro ⟨Hm, Htl⟩
      isplitl [Hm]; · exact hmid $$ Hm
      clear hmid Hm m₁ m₂ v_mid v_mid' τ_mid
      induction post generalizing τ_post vs_post with
      | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; iexact Htl
      | cons p ps ih =>
        cases τ_post with
        | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; iexact Htl
        | cons tp tps =>
          rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; irevert Htl; iintro ⟨Hp, Hps⟩
          isplitl [Hp]
          · iapply (AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig tp _
              (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
              (fun w' τ' a' _ hsub hev => hev_congr w' τ' a' (fun ℓ₀ hc =>
                hbr_l p (.head _) ℓ₀ (SubSymVal.containsBorrowShrRes hsub hc)) hev)
              (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl))
            exact Hp
          · iapply (ih (fun z hz => hbr_l z (.tail _ hz)) tps vs_post.tail); iexact Hps
    | cons p pre' ih =>
      intro post m₁ m₂ τ_pre τ_mid τ_post vs_pre v_mid v_mid' vs_post hbr_l hτ hvs hmid
      cases τ_pre <;> cases vs_pre <;> try (simp at hτ hvs; done)
      simp only [List.cons_append]; rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
      dsimp only [List.headD, List.tail]; iintro ⟨Hp, Htl⟩
      isplitl [Hp]
      · iapply (AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig _ _
          (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
          (fun w' τ' a' _ hsub hev => hev_congr w' τ' a' (fun ℓ₀ hc =>
            hbr_l p (.head _) ℓ₀ (SubSymVal.containsBorrowShrRes hsub hc)) hev)
          (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl))
        exact Hp
      · exact ih post m₁ m₂ _ τ_mid τ_post _ v_mid v_mid' vs_post (fun z hz => hbr_l z (.tail _ hz))
          (by simpa using hτ) (by simpa using hvs) hmid $$ Htl
  induction hsh with
  | hole => exact hleaf
  | pattern _ _ ih =>
    simpa only [show ∀ w bs pat l,
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin w (.pattern bs pat) l =
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin w bs l from fun _ _ _ _ => AnonValMutPayloads.eq_def ..,
      show ∀ w bs pat l,
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env' placePin w (.pattern bs pat) l =
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env' placePin w bs l from fun _ _ _ _ => AnonValMutPayloads.eq_def ..] using
      ih hnb hbr_new hleaf
  | box _ ih =>
    simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    exact ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (fun ℓ₀ hc => hbr_new ℓ₀ (by simpa [SymValCtx.plug, SymVal.containsBorrowShrRes] using hc)) hleaf
  | borrowMut _ => simp [SymValCtx.insideBorrowMut] at hnb
  | @tuple pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hτp _ hvsp _ _ ih =>
    simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    exact hlist pre post (C_i.plug v_old) (C_i.plug (.bot ty_bot)) τ_pre τ_mid τ_post vs_pre v_mid (repl_i .bot) vs_post
      (fun w hw ℓ₀ hc => hbr_new ℓ₀ (by
        simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        rcases List.mem_append.mp hw with ha | hb
        · exact ⟨w, List.mem_append_left _ ha, hc⟩
        · exact ⟨w, List.mem_append_right _ (.tail _ hb), hc⟩))
      hτp hvsp (ih (by simpa [SymValCtx.insideBorrowMut] using hnb)
        (fun ℓ₀ hc => hbr_new ℓ₀ (by
          simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨_, by simp, hc⟩)) hleaf)
  | @struct id rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hst hτp _ hvsp _ _ ih =>
    simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only [hst]; rw [hst]
    exact hlist pre post (C_i.plug v_old) (C_i.plug (.bot ty_bot)) τ_pre τ_mid τ_post vs_pre v_mid (repl_i .bot) vs_post
      (fun w hw ℓ₀ hc => hbr_new ℓ₀ (by
        simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        rcases List.mem_append.mp hw with ha | hb
        · exact ⟨w, List.mem_append_left _ ha, hc⟩
        · exact ⟨w, List.mem_append_right _ (.tail _ hb), hc⟩))
      hτp hvsp (ih (by simpa [SymValCtx.insideBorrowMut] using hnb)
        (fun ℓ₀ hc => hbr_new ℓ₀ (by
          simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨_, by simp, hc⟩)) hleaf)
  | @variant tyId vid disc rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hen hτp _ hvsp _ _ ih =>
    simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    simp only [beq_self_eq_true, ↓reduceIte, hen]
    exact hlist pre post (C_i.plug v_old) (C_i.plug (.bot ty_bot)) τ_pre τ_mid τ_post vs_pre v_mid (repl_i .bot) vs_post
      (fun w hw ℓ₀ hc => hbr_new ℓ₀ (by
        simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        rcases List.mem_append.mp hw with ha | hb
        · exact ⟨w, List.mem_append_left _ ha, hc⟩
        · exact ⟨w, List.mem_append_right _ (.tail _ hb), hc⟩))
      hτp hvsp (ih (by simpa [SymValCtx.insideBorrowMut] using hnb)
        (fun ℓ₀ hc => hbr_new ℓ₀ (by
          simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨_, by simp, hc⟩)) hleaf)
  | @array _ elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvsp _ _ ih
  | @slice _ elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvsp _ _ ih
  | @sliceArray _ elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvsp _ _ ih =>
    simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    rw [show (pre ++ C_i.plug v_old :: post).map (fun _ => elemTy') = List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by simp [List.map_append, List.map_replicate],
      show (pre ++ C_i.plug (.bot ty_bot) :: post).map (fun _ => elemTy') = List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by simp [List.map_append, List.map_replicate]]
    exact hlist pre post (C_i.plug v_old) (C_i.plug (.bot ty_bot)) (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre v_mid (repl_i .bot) vs_post
      (fun w hw ℓ₀ hc => hbr_new ℓ₀ (by
        simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        rcases List.mem_append.mp hw with ha | hb
        · exact ⟨w, List.mem_append_left _ ha, hc⟩
        · exact ⟨w, List.mem_append_right _ (.tail _ hb), hc⟩))
      (by simp) hvsp (ih (by simpa [SymValCtx.insideBorrowMut] using hnb)
        (fun ℓ₀ hc => hbr_new ℓ₀ (by
          simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨_, by simp, hc⟩)) hleaf)

/-- Whole-bag two-hole `AnonMutPayloads` transport across `endMutLoanLocal` (`Ω → Ω₁ → Ω'`)
    where `hl` is never Mode-A and `h_bor` may be local, Mode-B, or Mode-A. -/
theorem cs_anonMutPayloads_endMutLoanLocal_upd
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) {Ω Ω₁ Ω' : SymState} {env_exec env' : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec)
    {h_bor hl : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    (hloan : hl.read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hloan_mid : hl.read? Ω₁ = some (.loanMut ℓ ty))
    (hupd₂ : hl.write? Ω₁ v_out = some Ω')
    (hdisj_an : ∀ u w C₁ C₂, h_bor = .anonHole u C₁ → hl = .anonHole w C₂ → u ≠ w)
    (hev_congr : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
      (∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_in a_in)
    (hl_not_modeA : ∀ u C, hl = .anonHole u C → (wit.anonApp? u).isSome = true)
    (llbcAnon' : LLBC.Unnamed → LLBCVal)
    (hll_ne : ∀ w, (∀ C_b, h_bor ≠ .anonHole w C_b) → (∀ C_l, hl ≠ .anonHole w C_l) → llbcAnon' w = wit.llbcAnon w)
    (hbor_modeA : ∀ u C τ_u, h_bor = .anonHole u C → wit.anonTy? u = some τ_u → wit.anonApp? u = none →
      C.insideBorrowMut = false ∧ ∃ τ_sub v_sub repl,
        CbReplShape (krate := sc.env.krate) C τ_u (wit.llbcAnon u) τ_sub v_sub repl ∧
        llbcAnon' u = repl .bot) :
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ⊢@{IProp GF}
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env' wit.anonApp? llbcAnon' := by
  have han₁_eq : Ω₁.anons = Ω.anons ∨ ∃ u_b C_b v_rb, h_bor = .anonHole u_b C_b ∧
      Ω.getAnon? u_b = some v_rb ∧ v_rb = C_b.plug (.borrowMut ℓ v_in) ∧ Ω₁ = Ω.setAnon u_b (C_b.plug (.bot (.ref .erased ty .Mut))) := by
    cases h_bor with
    | localHole _ _ => exact Or.inl (SymHole.write?_anons_eq hupd₁)
    | anonHole u_b C_b =>
      simp only [SymHole.read?, SymHole.write?] at hbor hupd₁
      cases hu : Ω.getAnon? u_b <;> simp [hu] at hbor hupd₁
      rw [SymValCtx.extract?_eq_some_iff] at hbor; subst hbor; exact Or.inr ⟨u_b, C_b, _, rfl, hu, rfl, hupd₁.symm⟩
  have han₂_eq : Ω'.anons = Ω₁.anons ∨ ∃ u_l C_l v_rl, hl = .anonHole u_l C_l ∧
      Ω₁.getAnon? u_l = some v_rl ∧ v_rl = C_l.plug (.loanMut ℓ ty) ∧ Ω' = Ω₁.setAnon u_l (C_l.plug v_out) := by
    cases hl with
    | localHole _ _ => exact Or.inl (SymHole.write?_anons_eq hupd₂)
    | anonHole u_l C_l =>
      simp only [SymHole.read?, SymHole.write?] at hloan_mid hupd₂
      cases hu : Ω₁.getAnon? u_l <;> simp [hu] at hloan_mid hupd₂
      rw [SymValCtx.extract?_eq_some_iff] at hloan_mid; subst hloan_mid; exact Or.inr ⟨u_l, C_l, _, rfl, hu, rfl, hupd₂.symm⟩
  have hkeys : ∀ k, Ω'.anons[k]?.isSome = true → Ω.anons[k]?.isSome = true := by
    intro k hk; obtain ⟨vk, hvk⟩ := Option.isSome_iff_exists.mp hk
    have hvk' : Ω'.getAnon? k = some vk := hvk
    have hk₁ : Ω₁.anons[k]?.isSome = true := by
      rcases han₂_eq with hm2 | ⟨u_l, C_l, _, _, hu₁, _, rfl⟩
      · exact Option.isSome_iff_exists.mpr ⟨vk, by simpa [SymState.getAnon?, hm2] using hvk'⟩
      · by_cases heq : k = u_l
        · subst heq; exact Option.isSome_iff_exists.mpr ⟨_, hu₁⟩
        · rw [SymState.getAnon?_setAnon_ne Ω₁ _ heq.symm] at hvk'; exact Option.isSome_iff_exists.mpr ⟨vk, hvk'⟩
    obtain ⟨vk₁, hvk₁⟩ := Option.isSome_iff_exists.mp hk₁
    rcases han₁_eq with hm1 | ⟨u_b, C_b, _, _, hu₀, _, rfl⟩
    · exact Option.isSome_iff_exists.mpr ⟨vk₁, by simpa [SymState.getAnon?, hm1] using hvk₁⟩
    · by_cases heq : k = u_b
      · subst heq; exact Option.isSome_iff_exists.mpr ⟨_, hu₀⟩
      · rw [SymState.getAnon?_setAnon_ne Ω _ heq.symm] at hvk₁; exact Option.isSome_iff_exists.mpr ⟨vk₁, hvk₁⟩
  have hslot_step : ∀ u vu, Ω'.getAnon? u = some vu →
      (match Ω.getAnon? u with
       | some v₀ => AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
           sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon u v₀
       | none => emp) ⊢@{IProp GF}
      AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env' wit.anonApp? llbcAnon' u vu := by
    intro u vu hu
    by_cases hb : ∃ C_b, h_bor = .anonHole u C_b
    · obtain ⟨C_b, rfl⟩ := hb
      have hu_l : ∀ C_l, hl ≠ .anonHole u C_l := fun C_l h => hdisj_an u u C_b C_l rfl h rfl
      have hu_orig : Ω.getAnon? u = some (C_b.plug (.borrowMut ℓ v_in)) := by
        simp only [SymHole.read?] at hbor; cases hg : Ω.getAnon? u <;> simp [hg] at hbor
        rw [SymValCtx.extract?_eq_some_iff] at hbor; rw [← hbor]; exact hg
      have hvu_eq : vu = C_b.plug (.bot (.ref .erased ty .Mut)) := by
        have h1 : Ω₁.getAnon? u = some (C_b.plug (.bot (.ref .erased ty .Mut))) := by
          rcases han₁_eq with hm1 | ⟨u_b, C_b', _, hb', _, _, rfl⟩
          · cases hb'
          · cases hb'; exact SymState.getAnon?_setAnon_self _ _ _
        rcases han₂_eq with hm2 | ⟨u_l, C_l, _, hle, _, _, rfl⟩
        · rw [SymState.getAnon?, hm2, ← SymState.getAnon?, h1] at hu; cases hu; rfl
        · have hne : u ≠ u_l := fun h => hu_l C_l (h ▸ hle)
          rw [SymState.getAnon?_setAnon_ne Ω₁ _ hne.symm, h1] at hu; cases hu; rfl
      rw [hu_orig, hvu_eq]; unfold AnonMutSlot
      cases hτ : wit.anonTy? u with | none => exact .rfl | some τ_u =>
        cases ha : wit.anonApp? u with | some _ => exact .rfl | none =>
          obtain ⟨hnb_c, τ_sub, v_sub, repl, hsh, hll_eq⟩ := hbor_modeA u C_b τ_u rfl hτ ha
          rw [hll_eq]
          have hbr_new : ∀ ℓ₀, (C_b.plug (.bot (.ref .erased ty .Mut))).containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ :=
            fun ℓ₀ hc => Or.inr (Or.inl ⟨u, C_b.plug (.bot (.ref .erased ty .Mut)), hvu_eq ▸ hu, hc⟩)
          exact cs_anonValMutPayloads_plug_write_bot_vals sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig wit.placePin hev_congr hnb_c hbr_new hsh
    · by_cases hlt : ∃ C_l, hl = .anonHole u C_l
      · obtain ⟨C_l, rfl⟩ := hlt
        have happ := hl_not_modeA u C_l rfl
        have hu_orig : Ω.getAnon? u = some (C_l.plug (.loanMut ℓ ty)) := by
          simp only [SymHole.read?] at hloan; cases hg : Ω.getAnon? u <;> simp [hg] at hloan
          rw [SymValCtx.extract?_eq_some_iff] at hloan; rw [← hloan]; exact hg
        rw [hu_orig]; unfold AnonMutSlot
        cases wit.anonTy? u with | none => exact .rfl | some _ =>
          cases ha : wit.anonApp? u with | some _ => exact .rfl | none => simp [ha] at happ
      · have hu_orig : Ω.getAnon? u = some vu := by
          have hu_mid : Ω₁.getAnon? u = some vu := by
            rcases han₂_eq with hm2 | ⟨u_l, C_l, _, hle, _, _, rfl⟩
            · rwa [← SymState.getAnon?, ← hm2]
            · have hne : u ≠ u_l := fun h => hlt ⟨C_l, h ▸ hle⟩
              rwa [SymState.getAnon?_setAnon_ne Ω₁ _ hne.symm] at hu
          rcases han₁_eq with hm1 | ⟨u_b, C_b, _, hbe, _, _, rfl⟩
          · rwa [← SymState.getAnon?, ← hm1]
          · have hne : u ≠ u_b := fun h => hb ⟨C_b, h ▸ hbe⟩
            rwa [SymState.getAnon?_setAnon_ne Ω _ hne.symm] at hu_mid
        rw [hu_orig, hll_ne u hb hlt]; unfold AnonMutSlot
        cases wit.anonTy? u with | none => exact .rfl | some _ =>
          cases wit.anonApp? u with | some _ => exact .rfl | none =>
            exact AnonValMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt wit.U sc.opaqueAdts sc.sglobSig _ _
              (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
              (fun w τ' a' _ hsub hev => hev_congr w τ' a' (fun ℓ₀ hc =>
                Or.inr (Or.inl ⟨u, vu, hu, SubSymVal.containsBorrowShrRes hsub hc⟩)) hev)
              (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl)
  have hmem_map_orig : ∀ (l' : List (LLBC.Unnamed × SymVal)) (m_orig : Std.ExtTreeMap LLBC.Unnamed SymVal compare),
      (l'.map Prod.fst).Nodup → (∀ p ∈ l', m_orig[p.1]?.isSome = true) →
      ([∗list] p ∈ m_orig.toList, AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon p.1 p.2) ⊢@{IProp GF}
      [∗list] p ∈ l', match m_orig[p.1]? with
        | some v₀ => AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon p.1 v₀
        | none => emp := by
    intro l'; induction l' with
    | nil => intro _ _ _; iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons p l' ih =>
      intro m_orig hnd hl'; rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.mp (hl' p (.head _))
      iintro Hm; icases (BigSepL.bigSepL_perm (PROP := IProp GF) (cntExtTreeMap_erase_cons_perm m_orig p.1 hvp)).1 $$ Hm with Hm'
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hm' with ⟨Hp, Hm_er⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hp]; · rw [hvp]; exact Hp
      · have hih := ih (m_orig.erase p.1) hnd.2 (fun q hq => by
          have hne : q.1 ≠ p.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hq)
          rw [Std.ExtTreeMap.getElem?_erase]; simp [Std.LawfulEqCmp.compare_eq_iff_eq, hne.symm]; exact hl' q (.tail _ hq)) $$ Hm_er
        iapply (BigSepL.bigSepL_mono (fun {_} {q} hqm => ?_)) $$ hih
        have hne : q.1 ≠ p.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem (List.mem_of_getElem? hqm))
        rw [Std.ExtTreeMap.getElem?_erase]; simp [Std.LawfulEqCmp.compare_eq_iff_eq, hne.symm]; exact .rfl
  unfold AnonMutPayloads; iintro Han
  ihave Hl' := hmem_map_orig Ω'.anons.toList Ω.anons
    (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (cntExtTreeMap_toList_pairwise_ne _)))
    (fun p hp => hkeys p.1 (Option.isSome_iff_exists.mpr ⟨p.2, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp⟩)) $$ Han
  iapply (BigSepL.bigSepL_mono (fun {_} {p} hp => hslot_step p.1 p.2 (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hp))))
  exact Hl'

end MutBoxAndAnonHelpers

/-! ## Section 2: Shared Two-Hole `CharonStateInterp` Repack (`#8`, `#9`, `#10`) -/

section MutLocalRepackSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem cm_allShrRefLoansPinned_endMutLoanLocal
    {Ω Ω₁ Ω' : SymState} {hl h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {snaps : List SymVal} {complSyms : List SymId}
    (hpin : AllShrRefLoansPinned Ω Γ_symB S L snaps complSyms)
    (hloan : hl.read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hloan_mid : hl.read? Ω₁ = some (.loanMut ℓ ty))
    (hupd₂ : hl.write? Ω₁ v_out = some Ω')
    (hcoerce : coerceEndedMutVal ty v_in = some v_out)
    (hv_nol : v_in.hasLoans = false)
    (habs' : Ω'.abs = Ω.abs) (hsub_symB : ∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ) :
    AllShrRefLoansPinned Ω' Γ_symB S L snaps complSyms := by
  have hv_out_nol : v_out.hasLoans = false := (coerceEndedMutVal_hasLoans hcoerce).trans hv_nol
  have hvo_sh : ∀ ℓ₀, v_out.containsLoanShr ℓ₀ = false := fun ℓ₀ => os_containsLoanShr_imp_hasLoans_false hv_out_nol ℓ₀
  have hvo_br : ∀ ℓ₀, v_out.containsBorrowShrRes ℓ₀ = true → (SymVal.borrowMut ℓ v_in).containsBorrowShrRes ℓ₀ = true := by
    intro ℓ₀ hc
    rcases coerceEndedMutVal_elim hcoerce with rfl | ⟨_, _, _, _, rfl, rfl, _, rfl⟩
    · simpa [SymVal.containsBorrowShrRes] using hc
    · simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hc ⊢; exact hc
  have hplug_ls : ∀ (v₁ v₂ : SymVal) (C : SymValCtx) (ℓ₀ : LLBC.Loan),
      v₂.containsLoanShr ℓ₀ = false → (C.plug v₂).containsLoanShr ℓ₀ = true → (C.plug v₁).containsLoanShr ℓ₀ = true := by
    intro v₁ v₂ C ℓ₀ hv2 hc
    rcases (mem_shrLoansInVal_plug C v₂ ℓ₀).mp ((mem_shrLoansInVal_iff ℓ₀ _).mpr hc) with hm | hbad
    · exact (mem_shrLoansInVal_iff ℓ₀ _).mp ((mem_shrLoansInVal_plug C v₁ ℓ₀).mpr (Or.inl hm))
    · rw [(mem_shrLoansInVal_iff ℓ₀ v₂).mp hbad] at hv2; cases hv2
  have hplug_br_ctx : ∀ (v₁ v₂ : SymVal) (C : SymValCtx) (ℓ₀ : LLBC.Loan),
      (∀ C', v₂.containsBorrowShrRes ℓ₀ = true → False) →
      (C.plug v₂).containsBorrowShrRes ℓ₀ = true → (C.plug v₁).containsBorrowShrRes ℓ₀ = true := by
    intro v₁ v₂ C ℓ₀ hno hc
    induction C with
    | hole => exact absurd hc (hno .hole)
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      simpa [SymValCtx.plug, SymVal.containsBorrowShrRes] using ih (by simpa [SymValCtx.plug, SymVal.containsBorrowShrRes] using hc)
    | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
      simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists,
        List.mem_append, List.mem_cons] at hc ⊢
      rcases hc with ⟨f, hp | rfl | hp, hf⟩
      · exact ⟨f, Or.inl hp, hf⟩
      · exact ⟨_, Or.inr (Or.inl rfl), ih hf⟩
      · exact ⟨f, Or.inr (Or.inr hp), hf⟩
  have hplug_br_mono : ∀ (v₁ v₂ : SymVal) (C : SymValCtx) (ℓ₀ : LLBC.Loan),
      (v₂.containsBorrowShrRes ℓ₀ = true → v₁.containsBorrowShrRes ℓ₀ = true) →
      (C.plug v₂).containsBorrowShrRes ℓ₀ = true → (C.plug v₁).containsBorrowShrRes ℓ₀ = true := by
    intro v₁ v₂ C ℓ₀ himp hc
    induction C with
    | hole => exact himp hc
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      simpa [SymValCtx.plug, SymVal.containsBorrowShrRes] using ih (by simpa [SymValCtx.plug, SymVal.containsBorrowShrRes] using hc)
    | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
      simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists,
        List.mem_append, List.mem_cons] at hc ⊢
      rcases hc with ⟨f, hp | rfl | hp, hf⟩
      · exact ⟨f, Or.inl hp, hf⟩
      · exact ⟨_, Or.inr (Or.inl rfl), ih hf⟩
      · exact ⟨f, Or.inr (Or.inr hp), hf⟩
  have hlr_step1 : ∀ ℓ₀, ((∃ x v, Ω₁.getLocal? x = some (.live v) ∧ (v.containsLoanShr ℓ₀ = true ∨ v.containsBorrowShrRes ℓ₀ = true)) ∨
      (∃ u v, Ω₁.getAnon? u = some v ∧ (v.containsLoanShr ℓ₀ = true ∨ v.containsBorrowShrRes ℓ₀ = true))) →
      (S.get? (L ℓ₀)).isSome = true := by
    rintro ℓ₀ (⟨x, v, hx, hlr⟩ | ⟨u, v, hu, hlr⟩)
    · rcases cntWrite?_root_replace hbor hupd₁ with ⟨x_b, _, _, hx₀, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
      · by_cases hxb : x = x_b
        · subst hxb; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hx; subst hx
          rcases hlr with hl' | hb'
          · exact hpin.1 x _ hx₀ ℓ₀ (Or.inl (hplug_ls (.borrowMut ℓ v_in) (.bot (.ref .erased ty .Mut)) h_bor.ctx ℓ₀ (by simp [SymVal.containsLoanShr]) hl'))
          · exact hpin.1 x _ hx₀ ℓ₀ (Or.inr (hplug_br_ctx (.borrowMut ℓ v_in) (.bot (.ref .erased ty .Mut)) h_bor.ctx ℓ₀ (fun _ h => by simp [SymVal.containsBorrowShrRes] at h) hb'))
        · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxb)] at hx; exact hpin.1 x v hx ℓ₀ hlr
      · exact hpin.1 x v hx ℓ₀ hlr
    · rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, _, _, _, rfl⟩ | ⟨u_b, _, _, hu₀, _, rfl⟩
      · exact hpin.2.1 u v hu ℓ₀ hlr
      · by_cases hub : u = u_b
        · subst hub; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
          rcases hlr with hl' | hb'
          · exact hpin.2.1 u _ hu₀ ℓ₀ (Or.inl (hplug_ls (.borrowMut ℓ v_in) (.bot (.ref .erased ty .Mut)) h_bor.ctx ℓ₀ (by simp [SymVal.containsLoanShr]) hl'))
          · exact hpin.2.1 u _ hu₀ ℓ₀ (Or.inr (hplug_br_ctx (.borrowMut ℓ v_in) (.bot (.ref .erased ty .Mut)) h_bor.ctx ℓ₀ (fun _ h => by simp [SymVal.containsBorrowShrRes] at h) hb'))
        · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hub)] at hu; exact hpin.2.1 u v hu ℓ₀ hlr
  have hbor_pin : ∀ ℓ₀, (SymVal.borrowMut ℓ v_in).containsBorrowShrRes ℓ₀ = true → (S.get? (L ℓ₀)).isSome = true := by
    intro ℓ₀ hc
    cases h_bor with
    | localHole x_b C_b =>
      simp only [SymHole.read?] at hbor; cases hx : Ω.getLocal? x_b <;> simp [hx] at hbor
      rename_i sl; cases sl <;> simp at hbor; rw [SymValCtx.extract?_eq_some_iff] at hbor
      exact hpin.1 x_b _ hx ℓ₀ (Or.inr (hbor ▸ hplug_br_mono _ _ C_b ℓ₀ (fun h => h) hc))
    | anonHole u_b C_b =>
      simp only [SymHole.read?] at hbor; cases hu : Ω.getAnon? u_b <;> simp [hu] at hbor
      rw [SymValCtx.extract?_eq_some_iff] at hbor
      exact hpin.2.1 u_b _ hu ℓ₀ (Or.inr (hbor ▸ hplug_br_mono _ _ C_b ℓ₀ (fun h => h) hc))
  have hlr_step2 : ∀ ℓ₀, ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ (v.containsLoanShr ℓ₀ = true ∨ v.containsBorrowShrRes ℓ₀ = true)) ∨
      (∃ u v, Ω'.getAnon? u = some v ∧ (v.containsLoanShr ℓ₀ = true ∨ v.containsBorrowShrRes ℓ₀ = true))) →
      (S.get? (L ℓ₀)).isSome = true := by
    rintro ℓ₀ (⟨x, v, hx, hlr⟩ | ⟨u, v, hu, hlr⟩)
    · rcases cntWrite?_root_replace hloan_mid hupd₂ with ⟨x_l, _, _, hx₁, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
      · by_cases hxl : x = x_l
        · subst hxl; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hx; subst hx
          rcases hlr with hl' | hb'
          · exact hlr_step1 ℓ₀ (Or.inl ⟨x, _, hx₁, Or.inl (hplug_ls (.loanMut ℓ ty) v_out hl.ctx ℓ₀ (hvo_sh ℓ₀) hl')⟩)
          · by_cases hvob : v_out.containsBorrowShrRes ℓ₀ = true
            · exact hbor_pin ℓ₀ (hvo_br ℓ₀ hvob)
            · exact hlr_step1 ℓ₀ (Or.inl ⟨x, _, hx₁, Or.inr (hplug_br_ctx (.loanMut ℓ ty) v_out hl.ctx ℓ₀ (fun _ h => hvob h) hb')⟩)
        · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hxl)] at hx; exact hlr_step1 ℓ₀ (Or.inl ⟨x, v, hx, hlr⟩)
      · exact hlr_step1 ℓ₀ (Or.inl ⟨x, v, hx, hlr⟩)
    · rcases cntWrite?_root_replace hloan_mid hupd₂ with ⟨_, _, _, _, _, rfl⟩ | ⟨u_l, _, _, hu₁, _, rfl⟩
      · exact hlr_step1 ℓ₀ (Or.inr ⟨u, v, hu, hlr⟩)
      · by_cases hul : u = u_l
        · subst hul; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
          rcases hlr with hl' | hb'
          · exact hlr_step1 ℓ₀ (Or.inr ⟨u, _, hu₁, Or.inl (hplug_ls (.loanMut ℓ ty) v_out hl.ctx ℓ₀ (hvo_sh ℓ₀) hl')⟩)
          · by_cases hvob : v_out.containsBorrowShrRes ℓ₀ = true
            · exact hbor_pin ℓ₀ (hvo_br ℓ₀ hvob)
            · exact hlr_step1 ℓ₀ (Or.inr ⟨u, _, hu₁, Or.inr (hplug_br_ctx (.loanMut ℓ ty) v_out hl.ctx ℓ₀ (fun _ h => hvob h) hb')⟩)
        · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hul)] at hu; exact hlr_step1 ℓ₀ (Or.inr ⟨u, v, hu, hlr⟩)
  exact ⟨fun x v hx ℓ₀ hlr => hlr_step2 ℓ₀ (Or.inl ⟨x, v, hx, hlr⟩),
    fun u v hu ℓ₀ hlr => hlr_step2 ℓ₀ (Or.inr ⟨u, v, hu, hlr⟩),
    fun A hA => hpin.2.2.1 A (habs' ▸ hA),
    fun σ e hc hg => hpin.2.2.2.1 σ e (hc.imp (hsub_symB σ) id) hg,
    hpin.2.2.2.2⟩

private theorem cm_rootShrShadowed_endMutLoanLocal
    {ownsSnap : LLBC.Loan → Bool} {Ω Ω₁ Ω' : SymState} {Γ_symB : SymBValEnv}
    {L : LLBC.Loan → LLBC.Loan} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId} {ℓ_root ℓ_phys : LLBC.Loan}
    {hl h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    (hloan : hl.read? Ω = some (.loanMut ℓ ty)) (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hloan_mid : hl.read? Ω₁ = some (.loanMut ℓ ty)) (hupd₂ : hl.write? Ω₁ v_out = some Ω')
    (hns_b : h_bor.insideLoanShr = false) (hns_l : hl.insideLoanShr = false)
    (hdisj_loc : ∀ x y C₁ C₂, h_bor = .localHole x C₁ → hl = .localHole y C₂ → x ≠ y)
    (hdisj_an : ∀ u w C₁ C₂, h_bor = .anonHole u C₁ → hl = .anonHole w C₂ → u ≠ w)
    (habs' : Ω'.abs = Ω.abs) (hcon_shr : SymStateContainsBorrowShr Ω ℓ_root → SymStateContainsBorrowShr Ω' ℓ_root)
    (hvsb_eq : valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v_out = valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v_in)
    (hsym_eq : ∀ ℓ_v, stateShrFracSumSym (fun ℓ₀ => ownsSnap (L ℓ₀)) krate Ω' Γ_symB F_loc' F_anon' F_abs ℓ_v complSyms =
        stateShrFracSumSym (fun ℓ₀ => ownsSnap (L ℓ₀)) krate Ω Γ_symB F_loc F_anon F_abs ℓ_v complSyms)
    (hres_eq : ∀ ℓ_v, stateResOnlyFracSum (fun ℓ₀ => ownsSnap (L ℓ₀)) Ω' id F_loc' F_anon' F_abs ℓ_v =
        stateResOnlyFracSum (fun ℓ₀ => ownsSnap (L ℓ₀)) Ω id F_loc F_anon F_abs ℓ_v)
    (hs : RootShrShadowed krate ownsSnap Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms) :
    RootShrShadowed krate ownsSnap Ω' Γ_symB L F_loc' F_anon' F_abs ℓ_root ℓ_phys complSyms := by
  obtain ⟨⟨hs_loc, hs_an, hs_abs, hs_comp⟩, ⟨ha_shr, ha_res⟩⟩ := hs
  have hbot_v : valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (.bot (.ref .erased ty .Mut)) = 0 := by rw [valSymBShrFracSum.eq_def]
  have hlm_v : valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (.loanMut ℓ ty) = 0 := by rw [valSymBShrFracSum.eq_def]
  have hbm_v : valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (.borrowMut ℓ v_in) = valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v_in := by
    rw [valSymBShrFracSum.eq_def]
  have hstep1_loc : ∀ x v, Ω₁.getLocal? x = some (.live v) →
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v = 0 ∨ SymStateContainsBorrowShr Ω ℓ_root := fun x v hx => by
    rcases cntWrite?_root_replace hbor hupd₁ with ⟨x_b, _, _, hx₀, hroot, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
    · by_cases hxb : x = x_b
      · subst hxb; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hx; subst hx
        rcases hs_loc x _ hx₀ with h0 | hshr
        · left; have h1 := cm_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_phys (.bot (.ref .erased ty .Mut)) h_bor.ctx hns_b
          have h2 := cm_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_phys (.borrowMut ℓ v_in) h_bor.ctx hns_b
          rw [hbot_v, Rat.add_zero] at h1; rw [← hroot, h0] at h2
          have hnn1 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys (h_bor.ctx.plug (.bot .never))
          have hnn2 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys (.borrowMut ℓ v_in)
          grind
        · exact Or.inr hshr
      · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxb)] at hx; exact hs_loc x v hx
    · exact hs_loc x v hx
  have hstep1_an : ∀ u v, Ω₁.getAnon? u = some v →
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v = 0 ∨ SymStateContainsBorrowShr Ω ℓ_root := fun u v hu => by
    rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, _, _, _, rfl⟩ | ⟨u_b, _, _, hu₀, hroot, rfl⟩
    · exact hs_an u v hu
    · by_cases hub : u = u_b
      · subst hub; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
        rcases hs_an u _ hu₀ with h0 | hshr
        · left; have h1 := cm_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_phys (.bot (.ref .erased ty .Mut)) h_bor.ctx hns_b
          have h2 := cm_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_phys (.borrowMut ℓ v_in) h_bor.ctx hns_b
          rw [hbot_v, Rat.add_zero] at h1; rw [← hroot, h0] at h2
          have hnn1 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys (h_bor.ctx.plug (.bot .never))
          have hnn2 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys (.borrowMut ℓ v_in)
          grind
        · exact Or.inr hshr
      · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hub)] at hu; exact hs_an u v hu
  have hbor_0 : valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v_in = 0 ∨ SymStateContainsBorrowShr Ω ℓ_root := by
    cases h_bor with
    | localHole x_b C_b =>
      simp only [SymHole.read?] at hbor; cases hx₀ : Ω.getLocal? x_b <;> simp [hx₀] at hbor
      rename_i sl; cases sl <;> simp at hbor; rw [SymValCtx.extract?_eq_some_iff] at hbor
      rcases hs_loc x_b _ hx₀ with h0 | hshr
      · left; rw [hbor, cm_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_phys (.borrowMut ℓ v_in) C_b hns_b, hbm_v] at h0
        have hnn1 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys (C_b.plug (.bot .never))
        have hnn2 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys v_in
        grind
      · exact Or.inr hshr
    | anonHole u_b C_b =>
      simp only [SymHole.read?] at hbor; cases hu₀ : Ω.getAnon? u_b <;> simp [hu₀] at hbor
      rw [SymValCtx.extract?_eq_some_iff] at hbor
      rcases hs_an u_b _ hu₀ with h0 | hshr
      · left; rw [hbor, cm_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_phys (.borrowMut ℓ v_in) C_b hns_b, hbm_v] at h0
        have hnn1 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys (C_b.plug (.bot .never))
        have hnn2 := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys v_in
        grind
      · exact Or.inr hshr
  refine ⟨⟨fun x v hx => ?_, fun u v hu => ?_, fun A hA => (hs_abs A (habs' ▸ hA)).imp id hcon_shr, hs_comp.imp id hcon_shr⟩,
    ⟨fun ℓ_v hne hL => (hsym_eq ℓ_v ▸ ha_shr ℓ_v hne hL).imp id hcon_shr, fun ℓ_v hne hL => hres_eq ℓ_v ▸ ha_res ℓ_v hne hL⟩⟩
  · rcases cntWrite?_root_replace hloan_mid hupd₂ with ⟨x_l, _, _, hx₁, hroot, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
    · by_cases hxl : x = x_l
      · subst hxl; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hx; subst hx
        rcases hstep1_loc x _ hx₁ with h0 | hshr
        · rcases hbor_0 with hvin0 | hshr
          · left; have h1 := cm_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_phys v_out hl.ctx hns_l
            have h2 := cm_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_phys (.loanMut ℓ ty) hl.ctx hns_l
            rw [hlm_v, Rat.add_zero] at h2; rw [← hroot, h0] at h2
            rw [h1, hvsb_eq, hvin0, h2.symm, Rat.add_zero]
          · exact Or.inr (hcon_shr hshr)
        · exact Or.inr (hcon_shr hshr)
      · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hxl)] at hx; exact (hstep1_loc x v hx).imp id hcon_shr
    · exact (hstep1_loc x v hx).imp id hcon_shr
  · rcases cntWrite?_root_replace hloan_mid hupd₂ with ⟨_, _, _, _, _, rfl⟩ | ⟨u_l, _, _, hu₁, hroot, rfl⟩
    · exact (hstep1_an u v hu).imp id hcon_shr
    · by_cases hul : u = u_l
      · subst hul; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
        rcases hstep1_an u _ hu₁ with h0 | hshr
        · rcases hbor_0 with hvin0 | hshr
          · left; have h1 := cm_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_phys v_out hl.ctx hns_l
            have h2 := cm_valSymBShrFracSum_plug_split ownsSnap Γ_symB L ℓ_phys (.loanMut ℓ ty) hl.ctx hns_l
            rw [hlm_v, Rat.add_zero] at h2; rw [← hroot, h0] at h2
            rw [h1, hvsb_eq, hvin0, h2.symm, Rat.add_zero]
          · exact Or.inr (hcon_shr hshr)
        · exact Or.inr (hcon_shr hshr)
      · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hul)] at hu; exact (hstep1_an u v hu).imp id hcon_shr

/-- Shared 20-conjunct `CharonStateInterpBody → CharonStateInterp` repack across two-step
    `endMutLoanLocal` (`Ω → Ω₁ → Ω'`) for `#8`, `#9`, and `#10`. -/
theorem cs_endMutLoanLocal_repack_state
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω₁ Ω' : SymState} {env_exec env' : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec)
    {hl h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    (hloan : hl.read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hns_l : hl.insideLoanShr = false)
    (hnb_b : h_bor.insideBorrowMut = false) (hns_b : h_bor.insideLoanShr = false)
    (hcan : v_in.canEndMutBor = true)
    (hcoerce : coerceEndedMutVal ty v_in = some v_out)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hnoEnd : ¬ Ω₁.containsBorrowMut ℓ)
    (hloan_mid : hl.read? Ω₁ = some (.loanMut ℓ ty))
    (hupd₂ : hl.write? Ω₁ v_out = some Ω')
    (hdisj_loc : ∀ x y C₁ C₂, h_bor = .localHole x C₁ → hl = .localHole y C₂ → x ≠ y)
    (hdisj_an : ∀ u w C₁ C₂, h_bor = .anonHole u C₁ → hl = .anonHole w C₂ → u ≠ w)
    (Γ' : SymValTypedEnv T GF Eff pc) (vals_symB' : SymValEnv sc.ctx)
    (henv'_io : env'.innerOrigin = env_exec.innerOrigin ∧ env'.usedOrigins = env_exec.usedOrigins ∧ env'.backs = env_exec.backs)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω' Γ' wit.Γ_symB wit.S wit.L env' vals_symB' wit.extShrLoans)
    (hinj : ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L)
    (hwire : CharonWireCoherent Ω env_exec.innerOrigin wit.ectx)
    (hpin : AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω')
    (hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω' Γ' wit.Γ_symB vals_symB' env')
    (hqret : ∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true)
    (hlocCov : wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins))
    (habsCov : wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins))
    (hsymBF : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag)
    (hfAbsF : CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag)
    (hextPin : extPin₂ Ω' wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)
    (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal)
    (F_loc' : LocalId → BorShrFracMap) (F_anon' : LLBC.Unnamed → BorShrFracMap)
    (hF_loc_eq : F_loc' = match hl with
      | .localHole x C => fun y => if y = x then ((match h_bor with | .localHole x_b C_b => fun y => if y = x_b then (wit.F_loc x_b).plugCtx C_b .empty else wit.F_loc y | .anonHole _ _ => wit.F_loc) x).plugCtx C
          ((match h_bor with | .localHole x_b C_b => (wit.F_loc x_b).atCtx C_b | .anonHole u_b C_b => (wit.F_anon u_b).atCtx C_b).atInner)
        else (match h_bor with | .localHole x_b C_b => fun y => if y = x_b then (wit.F_loc x_b).plugCtx C_b .empty else wit.F_loc y | .anonHole _ _ => wit.F_loc) y
      | .anonHole _ _ => match h_bor with | .localHole x_b C_b => fun y => if y = x_b then (wit.F_loc x_b).plugCtx C_b .empty else wit.F_loc y | .anonHole _ _ => wit.F_loc)
    (hF_anon_eq : F_anon' = match hl with
      | .localHole _ _ => match h_bor with | .localHole _ _ => wit.F_anon | .anonHole u_b C_b => fun w => if w = u_b then (wit.F_anon u_b).plugCtx C_b .empty else wit.F_anon w
      | .anonHole u C => fun w => if w = u then ((match h_bor with | .localHole _ _ => wit.F_anon | .anonHole u_b C_b => fun w => if w = u_b then (wit.F_anon u_b).plugCtx C_b .empty else wit.F_anon w) u).plugCtx C
          ((match h_bor with | .localHole x_b C_b => (wit.F_loc x_b).atCtx C_b | .anonHole u_b C_b => (wit.F_anon u_b).atCtx C_b).atInner)
        else (match h_bor with | .localHole _ _ => wit.F_anon | .anonHole u_b C_b => fun w => if w = u_b then (wit.F_anon u_b).plugCtx C_b .empty else wit.F_anon w) w)
    (hvs_sb : ∀ (ownsS : LLBC.Loan → Bool) (L_m : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      valShrFracSum ownsS L_m ((match h_bor with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner) ℓ_p v_out =
      valShrFracSum ownsS L_m ((match h_bor with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner) ℓ_p v_in)
    (hvr_sb : ∀ (ownsS : LLBC.Loan → Bool) (L_m : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      valResFracSum ownsS L_m ((match h_bor with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner) ℓ_p v_out =
      valResFracSum ownsS L_m ((match h_bor with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner) ℓ_p v_in)
    (hvsb_sb : ∀ (ownsS : LLBC.Loan → Bool) (L_m : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
      valSymBShrFracSum ownsS wit.Γ_symB L_m ℓ_p v_out = valSymBShrFracSum ownsS wit.Γ_symB L_m ℓ_p v_in)
    (hΓ_snap : ∀ e ∈ wit.ledger.entries,
      (∀ s, e.snap.containsSym s = true → Γ'.get? s = wit.Γ.get? s) ∧
      (∀ σ₀ entry, e.snap.containsSymB σ₀ = true → wit.Γ_symB.get? σ₀ = some entry →
        (∀ s, (entry.valSym.containsSym s = true ∨ entry.inner.containsPlainSym s = true) →
          Γ'.get? s = wit.Γ.get? s)))
    (hΓ_abs : ∀ A ∈ Ω'.abs, ∀ e ∈ A.entries, ∀ σ, e.containsSym σ = true → Γ'.get? σ = wit.Γ.get? σ)
    (hΓ_symB_abs : ∀ A ∈ Ω'.abs, ∀ e ∈ A.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      wit.Γ_symB_free.get? σ = some entry →
      (∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) →
        Γ'.get? σ' = wit.Γ.get? σ'))
    (hdyn_vals : ∀ p e, ⟨p, e⟩ ∈ wit.dynStatRes.entries → env'.vals.stat p.1 p.2 = some e.a_l1)
    (hdyn_uniq : env'.vals.StatTypeUniq) :
    sc.sglob.inv ∗
    OwnLocalSlots sc.env wit.L Γ' wit.Γ_symB wit.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω' ∗
    OwnAnonSlots sc.env wit.L Γ' wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon' Ω' ∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω' ∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env' wit.anonApp? llbcAnon' ∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω' ∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ∗
    wit.callShrBag.inv ∗
    wit.ledger.inv ∗
    wit.absLedger.inv ∗
    wit.statRes.inv ∗
    wit.dynStatRes.inv ∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ∗
    LoanPlaceBounds T wit.loanTy? ∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr Ω' env' extPin₂ := by
  have hv_nol : v_in.hasLoans = false := SymVal.hasLoans_false_of_canEndMutBor hcan
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' :=
    hwf.reorgOne (.endMutLoan hloan hbor hns_l ⟨hnb_b, hns_b⟩ hcan
      (fun _ _ => hwf.partialWF.allUniqueAbs) (fun h => by cases hl <;> simp [SymLoanTarget.insideAbs] at h)
      hcoerce hupd₁ hnoEnd hupd₂)
  obtain ⟨habs', hstat', hsub_sym, hsub_symB, _, _, hsub_loans, _, _, hsub_shHost, hsub_absHost,
      hsub_lmAt, hsub_proj, _, _, hcon_shr, _, hcomp_mut⟩ :=
    cs_endMutLoanLocal_back_sub hloan hbor hns_l hns_b hv_nol hcoerce hupd₁ hupd₂ hloan_mid hdisj_loc hdisj_an
  have hv_out_nol : v_out.hasLoans = false := (coerceEndedMutVal_hasLoans hcoerce).trans hv_nol
  have hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob wit.L :=
    cs_endMutLoanLocal_extRootLoanMapInj hinj hloan hbor hns_l hns_b hv_nol hcoerce hupd₁ hupd₂ hloan_mid hdisj_loc hdisj_an
  have hpin' : AllShrRefLoansPinned Ω' wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms :=
    cm_allShrRefLoansPinned_endMutLoanLocal hpin hloan hbor hupd₁ hloan_mid hupd₂ hcoerce hv_nol habs' hsub_symB
  have hfrac := cs_endMutLoanLocal_fracSums sc.env.krate wit.S.ownsSnapFn wit.Γ_symB wit.Γ_symB wit.L
    wit.F_loc wit.F_anon wit.F_abs wit.complSyms hbor hupd₁ hloan_mid hupd₂ hns_l hns_b hdisj_loc hdisj_an
    hvs_sb hvr_sb hvsb_sb (fun _ _ _ _ _ => rfl)
  dsimp only at hfrac
  rw [← hF_loc_eq, ← hF_anon_eq] at hfrac
  have hhost_step : ∀ {Ωa Ωb : SymState} {h_w : SymHole} {v_old v_new : SymVal} {ℓ_r : LLBC.Loan} {sn : SymVal},
      h_w.read? Ωa = some v_old → h_w.write? Ωa v_new = some Ωb →
      (∀ C_t, v_old ≠ C_t.plug (.loanShr ℓ_r sn)) →
      (∃ h₀ : SymHole, h₀.read? Ωa = some (.loanShr ℓ_r sn)) →
      (∃ h₁ : SymHole, h₁.read? Ωb = some (.loanShr ℓ_r sn)) := fun hw_r hw_w hne ⟨h₀, hr₀⟩ => by
    rcases cm_holeAdapt_read?_gen hw_r hw_w h₀ (.loanShr ℓ_r sn) hr₀ with ⟨hr₁, _⟩ | ⟨_, _, _, hr₁⟩ | ⟨Ct, _, hbad⟩
    · exact ⟨cbHoleAdapt v_new h_w h₀, hr₁⟩
    · exact ⟨h₀, by rw [← SymValCtx.plug_comp]; exact hr₁⟩
    · exact False.elim (hne Ct hbad)
  have hhost_pres : ∀ e ∈ wit.ledger.entries, ∃ h : SymHole, h.read? Ω' = some (.loanShr e.ℓ_root e.snap) := fun e _ => by
    have hm1 := hhost_step hbor hupd₁ (fun Ct hbad => by
      cases Ct with | hole => cases hbad | borrowMut _ C' =>
        simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hbad; rcases hbad with ⟨_, rfl⟩
        have hc := (mem_shrLoansInVal_iff e.ℓ_root _).mp ((mem_shrLoansInVal_plug C' (.loanShr e.ℓ_root e.snap) e.ℓ_root).mpr (Or.inr (by simp [shrLoansInVal])))
        rw [SymVal.containsLoan_false_of_hasLoans hv_nol] at hc; cases hc
      | _ => simp [SymValCtx.plug] at hbad) e.hosted
    exact hhost_step hloan_mid hupd₂ (fun Ct hbad => by cases Ct with | hole => cases hbad | _ => simp [SymValCtx.plug] at hbad) hm1
  let trLoc : ∀ e ∈ wit.ledger.entries, LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L Γ' wit.Γ_symB wit.S γt Ω'
      F_loc' F_anon' wit.F_abs wit.complSyms := fun e he =>
    { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
      place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
      F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
      hosted := hhost_pres e he, hL := e.hL, hS := e.hS
      hsum := by rw [hfrac.1 e.ℓ_phys]; exact e.hsum
      hshadow := cm_rootShrShadowed_endMutLoanLocal hloan hbor hupd₁ hloan_mid hupd₂ hns_b hns_l hdisj_loc hdisj_an
        habs' hcon_shr (hvsb_sb wit.S.ownsSnapFn wit.L e.ℓ_phys) hfrac.2.1 hfrac.2.2 e.hshadow
      unshareWand := e.unshareWand
      ownSnapToFrac := fun v' => (e.ownSnapToFrac v').trans (OwnValLoanFrac_congr_ctx sc.env γt true
        (fun _ _ => rfl) (hΓ_snap e he).1 (fun _ _ => rfl)
        (fun σ₀ entry hs hg => ⟨fun _ _ => rfl, (hΓ_snap e he).2 σ₀ entry hs hg, fun _ _ => rfl⟩)
        (fun _ _ => rfl) (fun _ _ => rfl)).1 }
  let led' : LocalShrLoanLedger T GF Eff pc sc.env wit.L Γ' wit.Γ_symB wit.S γt Ω' F_loc' F_anon' wit.F_abs wit.complSyms :=
    { entries := wit.ledger.entries.attach.map fun p => trLoc p.1 p.2
      nodupRoot := by
        have hm : (wit.ledger.entries.attach.map fun p => trLoc p.1 p.2).map (·.ℓ_root) = wit.ledger.entries.map (·.ℓ_root) := by
          rw [List.map_map]; exact (List.map_congr_left (fun _ _ => rfl)).trans (by simp [List.map_attach_eq_pmap])
        rw [hm]; exact wit.ledger.nodupRoot
      covers := fun ℓ_r hr => by
        obtain ⟨e, he, rfl⟩ := wit.ledger.covers ℓ_r (hsub_shHost ℓ_r hr)
        exact ⟨trLoc e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, rfl⟩ }
  have hlocCov' : wit.localShrSide.Covers led' (some wit.callShrBag.addrPins) :=
    ⟨fun e' he' => by
      simp only [led', List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
      rcases he' with ⟨e, he, rfl⟩; obtain ⟨s, hs, h1⟩ := hlocCov.1 e he; exact ⟨s, hs, h1⟩, hlocCov.2⟩
  have hqret' : ∀ e' ∈ led'.entries, e'.q_ret.isSome = true := fun e' he' => by
    simp only [led', List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
    rcases he' with ⟨e, he, rfl⟩; exact hqret e he
  have hsnap_map : led'.entries.map (·.snap) = wit.ledger.entries.map (·.snap) := by
    rw [List.map_map]; exact (List.map_congr_left (fun _ _ => rfl)).trans (by simp [List.map_attach_eq_pmap])
  let trAbs : AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω
      wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym →
      AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω'
        F_loc' F_anon' wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym := fun e =>
    { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, q_tot := e.q_tot
      hosted := habs' ▸ e.hosted, hL := e.hL, hS := e.hS
      hq_tot := fun A hA => e.hq_tot A (habs' ▸ hA), hscaledQtot := e.hscaledQtot
      hsum := by rw [hfrac.2.1 e.ℓ_root]; exact e.hsum }
  let absLed' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω'
      F_loc' F_anon' wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym :=
    { entries := wit.absLedger.entries.map trAbs
      nodupRoot := by rw [List.map_map]; exact wit.absLedger.nodupRoot
      covers := fun ℓ_r ⟨A, hA, sn, hs⟩ => by
        obtain ⟨e, he, rfl⟩ := wit.absLedger.covers ℓ_r ⟨A, habs' ▸ hA, sn, hs⟩
        exact ⟨trAbs e, List.mem_map_of_mem he, rfl⟩ }
  have habs_tup : (absLed'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) =
      (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) := by
    rw [List.map_map]; rfl
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by simpa [crateStaticView_getStaticLoan?, SymState.getStaticLoan?, hstat'] using wit.statRes.inView x hx
      covers := fun ℓ' ty' hst => wit.statRes.covers ℓ' ty' (by simpa [crateStaticView_getStaticLoan?, SymState.getStaticLoan?, hstat'] using hst) }
  obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
    (fun ℓ' ty' hst _ => by simpa [SymState.getStaticLoan?, hstat'] using hst)
    (fun _ _ _ => rfl) (fun _ e _ => e.hpin) hdyn_vals hdyn_uniq
  let wit' : CharonStateWit sc γt Ω' env' :=
    { L := wit.L, Γ := Γ', Γ_symB := wit.Γ_symB, vals_symB := vals_symB', S := wit.S
      anonTy? := wit.anonTy?, anonApp? := wit.anonApp?, F_loc := F_loc', F_anon := F_anon'
      F_abs := wit.F_abs, complSyms := wit.complSyms, llbcLoc := llbcLoc', llbcAnon := llbcAnon'
      slotRes := wit.slotRes, U := wit.U, ectx := wit.ectx, edges := wit.edges
      shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?
      ledger := led', callShrBag := wit.callShrBag
      callShrBagRetPinned := wit.callShrBagRetPinned, callShrBagParkedPinned := wit.callShrBagParkedPinned
      callShrSubpinsPinned := wit.callShrSubpinsPinned
      absLedger := absLed', statRes := statRes', dynStatRes := dynStatRes'
      extShrRetired := wit.extShrRetired, localShrSide := wit.localShrSide, absShrSide := wit.absShrSide
      placePin := wit.placePin, slotResWit := wit.slotResWit, Γ_symB_free := wit.Γ_symB_free
      F_abs_free := wit.F_abs_free, extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
  iintro ⟨#Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn_res, Hcomp, #Hlb, Hret⟩
  iapply (CharonStateInterp_intro wit'); unfold CharonStateInterpBody; dsimp only [wit']
  isplitr; · ipureintro; exact hwf'
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr
  · ipureintro
    refine ⟨by rw [henv'_io.1]; exact hwire.perm (habs' ▸ .refl _), hsnap_map ▸ hpin', huns', hsbLeaf',
      hqret', hlocCov', habs_tup ▸ habsCov, hsymBF, ?_, hextPin⟩
    rcases hfAbsF with ⟨hpk, hrel, habs_free, hwl⟩
    exact ⟨hpk, hrel, fun A hA => habs_free A (habs' ▸ hA), habs' ▸ hwl⟩
  isplitr; · exact Hsglob
  isplitl [Hloc]; · exact Hloc
  isplitl [Han]; · exact Han
  isplitl [Hpoly]; · exact Hpoly
  isplitl [HanonMut]; · exact HanonMut
  isplitr; · exact Hbdp
  isplitl [Hdag]
  · irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwc, hwe, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    have hcomp_vout : ∀ (ℓ₀ : LLBC.Loan) (τ₂ : SymTy) (C : SymValCtx),
        valLoanMutCompat ℓ₀ τ₂ (C.plug (.loanMut ℓ ty)) = true →
        valLoanMutCompat ℓ₀ τ₂ (C.plug v_out) = true := by
      intro ℓ₀ τ₂ C h0
      have hvo_c : valLoanMutCompat ℓ₀ τ₂ v_out = true := by
        have hv : ∀ v : SymVal, v.hasLoans = false → valLoanMutCompat ℓ₀ τ₂ v = true := by
          intro v; induction v using SymVal.ind with
          | loanMut _ _ => intro h; simp [SymVal.hasLoans] at h
          | loanShr _ _ => intro h; simp [SymVal.hasLoans] at h
          | box _ ih | borrowMut _ _ ih => intro h; simpa [valLoanMutCompat] using ih (by simpa [SymVal.hasLoans] using h)
          | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
            intro h; rw [SymVal.hasLoans, List.any_eq_false] at h
            have hall : ∀ xs : List SymVal, (∀ f ∈ xs, valLoanMutCompat ℓ₀ τ₂ f = true) → valListLoanMutCompat ℓ₀ τ₂ xs = true := by
              intro xs hxs; induction xs with | nil => rfl | cons z zs ihz => simp [valListLoanMutCompat, hxs z (.head _), ihz (fun w hw => hxs w (.tail _ hw))]
            simpa [valLoanMutCompat] using hall fs fun f hf => ih f hf (Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht))
          | _ => intro _; simp [valLoanMutCompat]
        exact hv v_out hv_out_nol
      induction C with
      | hole => exact hvo_c
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, valLoanMutCompat] using ih (by simpa [SymValCtx.plug, valLoanMutCompat] using h0)
      | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
        have hall : ∀ xs : List SymVal, valListLoanMutCompat ℓ₀ τ₂ xs = true ↔ ∀ f ∈ xs, valLoanMutCompat ℓ₀ τ₂ f = true := by
          intro xs; induction xs with | nil => simp [valListLoanMutCompat] | cons z zs ihz => simp [valListLoanMutCompat, ihz]
        simp only [SymValCtx.plug, valLoanMutCompat] at h0 ⊢; rw [hall] at h0 ⊢
        intro f hf; simp only [List.mem_append, List.mem_cons] at hf
        rcases hf with hp | rfl | hp; · exact h0 f (List.mem_append_left _ hp); · exact ih (h0 _ (by simp)); · exact h0 f (List.mem_append_right _ (.tail _ hp))
    have hmut' : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω' := fun A₁ hA₁ e₁ he₁ ℓ₀ v₀ heq hv => by
      rw [habs'] at hA₁
      obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut_d A₁ hA₁ e₁ he₁ ℓ₀ v₀ heq hv
      refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty' hty' => hmatch ty' (hsub_lmAt ℓ₀ ty' hty')⟩
      unfold loanMutEraseTyCompat at hcomp ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
      have hloc₁ : ∀ p : LocalId × LocalSlot, p ∈ Ω₁.locals.toList →
          (match p.2 with | .live v => valLoanMutCompat ℓ₀ τ₂ v | .dead _ => true) = true := fun ⟨y, sy⟩ hy => by
        rw [← SymState.getLocal?_eq_some_iff_mem_toList] at hy
        rcases cntWrite?_root_replace hbor hupd₁ with ⟨x_b, _, _, hx₀, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
        · by_cases hyx : y = x_b
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy; subst hy
            exact hcomp_mut ℓ₀ τ₂ h_bor.ctx (hcomp.1.1 (y, .live (h_bor.ctx.plug (.borrowMut ℓ v_in))) ((Ω.getLocal?_eq_some_iff_mem_toList y _).mp hx₀))
          · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
            exact hcomp.1.1 (y, sy) ((Ω.getLocal?_eq_some_iff_mem_toList y sy).mp hy)
        · exact hcomp.1.1 (y, sy) ((Ω.getLocal?_eq_some_iff_mem_toList y sy).mp hy)
      have han₁ : ∀ p : LLBC.Unnamed × SymVal, p ∈ Ω₁.anons.toList → valLoanMutCompat ℓ₀ τ₂ p.2 = true := fun ⟨u, vu⟩ hu => by
        rw [← SymState.getAnon?_eq_some_iff_mem_toList] at hu
        rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, _, _, _, rfl⟩ | ⟨u_b, _, _, hu₀, rfl, rfl⟩
        · exact hcomp.1.2 (u, vu) ((Ω.getAnon?_eq_some_iff_mem_toList u vu).mp hu)
        · by_cases huu : u = u_b
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
            exact hcomp_mut ℓ₀ τ₂ h_bor.ctx (hcomp.1.2 (u, h_bor.ctx.plug (.borrowMut ℓ v_in)) ((Ω.getAnon?_eq_some_iff_mem_toList u _).mp hu₀))
          · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu
            exact hcomp.1.2 (u, vu) ((Ω.getAnon?_eq_some_iff_mem_toList u vu).mp hu)
      refine ⟨⟨fun ⟨y, sy⟩ hy => ?_, fun ⟨u, vu⟩ hu => ?_⟩, by simpa [habs'] using hcomp.2⟩
      · rw [← SymState.getLocal?_eq_some_iff_mem_toList] at hy
        rcases cntWrite?_root_replace hloan_mid hupd₂ with ⟨x_l, _, _, hx₁, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
        · by_cases hyx : y = x_l
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy; subst hy
            exact hcomp_vout ℓ₀ τ₂ hl.ctx (hloc₁ (y, .live (hl.ctx.plug (.loanMut ℓ ty))) ((Ω₁.getLocal?_eq_some_iff_mem_toList y _).mp hx₁))
          · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy
            exact hloc₁ (y, sy) ((Ω₁.getLocal?_eq_some_iff_mem_toList y sy).mp hy)
        · exact hloc₁ (y, sy) ((Ω₁.getLocal?_eq_some_iff_mem_toList y sy).mp hy)
      · rw [← SymState.getAnon?_eq_some_iff_mem_toList] at hu
        rcases cntWrite?_root_replace hloan_mid hupd₂ with ⟨_, _, _, _, _, rfl⟩ | ⟨u_l, _, _, hu₁, rfl, rfl⟩
        · exact han₁ (u, vu) ((Ω₁.getAnon?_eq_some_iff_mem_toList u vu).mp hu)
        · by_cases huu : u = u_l
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
            exact hcomp_vout ℓ₀ τ₂ hl.ctx (han₁ (u, hl.ctx.plug (.loanMut ℓ ty)) ((Ω₁.getAnon?_eq_some_iff_mem_toList u _).mp hu₁))
          · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm huu)] at hu
            exact han₁ (u, vu) ((Ω₁.getAnon?_eq_some_iff_mem_toList u vu).mp hu)
    have hsr' := hsr_d.mono_active hsub_loans
    have hcongr_env : ([∗list] A ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
        ([∗list] A ∈ Ω'.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx env' wit.edges A (wit.F_abs A.id)) := by
      rw [habs']
      exact BigSepL.bigSepL_mono fun _ _ _ => (OwnAbsDagEntry_congr_back (env_exec := env_exec) (env_exec' := env')
        (fun m => by rw [henv'_io.2.2])).1
    have Hdag1 : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω' env_exec $$ [HdagL] := by
      have H0 : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
            wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω' env_exec $$ [HdagL] := by
        unfold InterpAbsDag; isplitr
        · ipureintro
          exact ⟨by simpa [EdgeResCtxWF, SymState.AbsIdFresh, habs'] using hwc,
            by simpa [HandoffEdgesWF, habs'] using hwe, hEnv,
            fun σ r τ₁ τ₂ h1 h2 => hcoh_d σ r τ₁ τ₂ (hsub_proj σ r τ₁ h1) (hsub_proj σ r τ₂ h2),
            hmut', hsr', fun aid haid => hfr_d aid (by simpa [SymState.AbsIdFresh, habs'] using haid),
            fun ℓ' hℓ' => hio_d ℓ' (hsub_loans ℓ' hℓ'), by simpa [habs'] using hwu_d, by simpa [habs'] using hru_d⟩
        · rw [habs']; exact HdagL
      exact InterpAbsDag_congr_ctx wit.Γ Γ' wit.Γ_symB wit.Γ_symB wit.S wit.S (fun _ _ => rfl) hsr' $$ H0
    irevert Hdag1; unfold InterpAbsDag; iintro ⟨%⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, Hl⟩
    isplitr
    · ipureintro; exact ⟨a1, a2, a3, a4, a5, a6, fun aid haid => by rw [henv'_io.2.2]; exact a7 aid haid,
        fun ℓ' hℓ' => by rw [henv'_io.1, henv'_io.2.1]; exact a8 ℓ' hℓ',
        fun A hA o r τ hm => by rw [henv'_io.2.1]; exact a9 A hA o r τ hm,
        fun A hA k hk o r hkr => by rw [henv'_io.2.1]; exact a10 A hA k hk o r hkr⟩
    · rw [← habs'] at Hl; iapply hcongr_env; exact Hl
  isplitl [HshrDag]
  · iapply (InterpAbsShrDagEager_absPerm (habs' ▸ .refl _))
    iapply (InterpAbsShrDagEager_congr_ctx wit.Γ Γ' wit.Γ_symB_free wit.Γ_symB_free wit.S wit.S
      (fun _ _ => rfl) (fun A hA e he σ hs => hΓ_abs A (habs' ▸ hA) e he σ hs)
      (fun _ _ _ _ _ _ => rfl) (fun A hA e he σ entry hs hg =>
        ⟨fun _ _ => rfl, hΓ_symB_abs A (habs' ▸ hA) e he σ entry hs hg, fun _ _ => rfl⟩)
      (fun _ _ _ _ _ => rfl)).1
    exact HshrDag
  isplitl [Hbag]; · exact Hbag
  isplitl [Hled]; · unfold LocalShrLoanLedger.inv; dsimp only [led']; rw [BigSepL.bigSepL_map]; exact Hled
  isplitl [HabsLed]; · unfold AbsShrLoanLedger.inv; dsimp only [absLed']; rw [BigSepL.bigSepL_map]; exact HabsLed
  isplitl [Hstat]; · unfold StaticShrLoanReserve.inv; dsimp only [statRes']; exact Hstat
  isplitl [Hdyn_res]; · iapply hDyn; exact Hdyn_res
  iframe Hcomp Hlb Hret

end MutLocalRepackSection

/-! ## Section 3: `#11` (`endMutLoanAbs`) Helpers & 20-Conjunct `CharonStateInterp` Repack -/

section MutAbsRepackSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Pure invariants entailed by `v.isPlain = true`. -/
theorem cm_isPlain_facts : ∀ v : SymVal, v.isPlain = true →
    v.hasLoans = false ∧ v.hasBorrows = false ∧ v.hasMutBorrow = false ∧ v.hasNoSymB = true ∧
    (∀ ℓ, v.containsLoan ℓ = false) ∧ (∀ ℓ, v.containsLoanShr ℓ = false) ∧
    (∀ ℓ, v.containsBorrowShrRes ℓ = false) ∧ (∀ σ, v.containsSymB σ = false) ∧
    (∀ ℓ, v.containsBorrowMut ℓ = false)
  | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _ | .sym _ _, _ =>
    ⟨rfl, rfl, rfl, rfl, fun _ => by simp [SymVal.containsLoan], fun _ => by simp [SymVal.containsLoanShr],
     fun _ => by simp [SymVal.containsBorrowShrRes], fun _ => by simp [SymVal.containsSymB], fun _ => by simp [SymVal.containsBorrowMut]⟩
  | .symB _ _, h | .bot _, h | .loanMut _ _, h | .borrowMut _ _, h | .loanShr _ _, h
  | .borrowShr _ _, h | .borrowRes _ _, h | .borrowFake _, h | .ignored _, h => by simp [SymVal.isPlain] at h
  | .box inner, h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := cm_isPlain_facts inner (by simpa [SymVal.isPlain] using h)
    exact ⟨by simpa [SymVal.hasLoans] using h1, by simpa [SymVal.hasBorrows] using h2,
      by simpa [SymVal.hasMutBorrow] using h3, by simpa [SymVal.hasNoSymB] using h4,
      fun ℓ => by simpa [SymVal.containsLoan] using h5 ℓ, fun ℓ => by simpa [SymVal.containsLoanShr] using h6 ℓ,
      fun ℓ => by simpa [SymVal.containsBorrowShrRes] using h7 ℓ, fun σ => by simpa [SymVal.containsSymB] using h8 σ,
      fun ℓ => by simpa [SymVal.containsBorrowMut] using h9 ℓ⟩
  | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at h
    have hf : ∀ f ∈ fs, f.hasLoans = false ∧ f.hasBorrows = false ∧ f.hasMutBorrow = false ∧ f.hasNoSymB = true ∧
        (∀ ℓ, f.containsLoan ℓ = false) ∧ (∀ ℓ, f.containsLoanShr ℓ = false) ∧
        (∀ ℓ, f.containsBorrowShrRes ℓ = false) ∧ (∀ σ, f.containsSymB σ = false) ∧
        (∀ ℓ, f.containsBorrowMut ℓ = false) := fun f hm => cm_isPlain_facts f (h ⟨f, hm⟩)
    refine ⟨?_, ?_, ?_, ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun σ => ?_, fun ℓ => ?_⟩
    · rw [SymVal.hasLoans, List.any_eq_false]; intro ⟨f, hm⟩ _; simp [(hf f hm).1]
    · rw [SymVal.hasBorrows, List.any_eq_false]; intro ⟨f, hm⟩ _; simp [(hf f hm).2.1]
    · rw [SymVal.hasMutBorrow, List.any_eq_false]; intro ⟨f, hm⟩ _; simp [(hf f hm).2.2.1]
    · simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false]; intro ⟨f, hm⟩ _; have h4 := (hf f hm).2.2.2.1; simp [SymVal.hasNoSymB] at h4; exact h4
    · rw [SymVal.containsLoan, List.any_eq_false]; intro ⟨f, hm⟩ _; simp [(hf f hm).2.2.2.2.1 ℓ]
    · rw [SymVal.containsLoanShr, List.any_eq_false]; intro ⟨f, hm⟩ _; simp [(hf f hm).2.2.2.2.2.1 ℓ]
    · rw [SymVal.containsBorrowShrRes, List.any_eq_false]; intro ⟨f, hm⟩ _; simp [(hf f hm).2.2.2.2.2.2.1 ℓ]
    · rw [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hm⟩ _; simp [(hf f hm).2.2.2.2.2.2.2.1 σ]
    · rw [SymVal.containsBorrowMut, List.any_eq_false]; intro ⟨f, hm⟩ _; simp [(hf f hm).2.2.2.2.2.2.2.2 ℓ]

private theorem cm_coerce_isPlain {ty : SymTy} {v_in v_out : SymVal}
    (hpl : v_in.isPlain = true) (hcoerce : coerceEndedMutVal ty v_in = some v_out) : v_out.isPlain = true := by
  rcases coerceEndedMutVal_elim hcoerce with rfl | ⟨_, _, _, _, rfl, rfl, _, rfl⟩
  · exact hpl
  · simpa [SymVal.isPlain] using hpl

/-- `fAbsFreeCoherent` preservation across dropping `.loanMut ℓ ty` at `idx` (`#11`),
    shifting parked `.borrowShr` indices via `cs_callShrWandsBag_spliceAbsEntry ... aid idx 0 none`. -/
theorem cs_callShrWandsBag_dropLoanMut_fAbsFree
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt)
    {Ω₁ : SymState} {F_abs F_abs_free : AbsId → List AbsEntryFrac}
    {aid : AbsId} {A : RegionAbs} {ℓ : LLBC.Loan} {ty : SymTy} {pre suf : List AbsProjEntry}
    (hA : Ω₁.findAbs? aid = some A) (hua : Ω₁.AllUniqueAbs)
    (hes : A.entries = pre ++ [.loanMut ℓ ty] ++ suf)
    (hf : CallShrWandsBag.fAbsFreeCoherent Ω₁ F_abs F_abs_free bag) :
    let Ω' := Ω₁.updateAbsEntries aid (pre ++ suf)
    let F_abs' := fun bid => if bid == aid then dagEndDropAt pre.length (F_abs aid) else F_abs bid
    let F_abs_free' := fun bid => if bid == aid then dagEndDropAt pre.length (F_abs_free aid) else F_abs_free bid
    CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free'
      (cs_callShrWandsBag_spliceAbsEntry bag aid pre.length 0 none) := by
  intro Ω' F_abs' F_abs_free'
  let bag' := cs_callShrWandsBag_spliceAbsEntry bag aid pre.length 0 none
  let A' : RegionAbs := { A with entries := pre ++ suf }
  have hAid := os_findAbs?_id hA
  have hA_mem : A ∈ Ω₁.abs := List.mem_of_find?_eq_some hA
  have hA'_mem : A' ∈ Ω'.abs := List.mem_map.mpr ⟨A, hA_mem, by simp [A', hAid]⟩
  have hsub_abs : ∀ B' ∈ Ω'.abs, (B' ∈ Ω₁.abs ∧ B'.id ≠ aid) ∨ B' = A' := fun B' hB' => by
    simp only [Ω', SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨C, hC, rfl⟩
    by_cases hc : C.id = aid
    · have hCA := hua.eq_of_findAbs? hA hC hc; subst hCA; right; simp [A', hAid]
    · left; exact ⟨hC, hc⟩
  have hloans_sub : ∀ ℓ₀, Ω'.containsLoan ℓ₀ → Ω₁.containsLoan ℓ₀ := fun ℓ₀ hl => by
    rcases hl with h1 | h2 | h3 | ⟨B', hB', hc⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · rcases hsub_abs B' hB' with ⟨hB, _⟩ | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨B', hB, hc⟩))
      · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc
        exact Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, by
          rw [hes]; rcases List.mem_append.mp he with ha | hb
          · exact List.mem_append_left _ (List.mem_append_left _ ha)
          · exact List.mem_append_right _ hb, hce⟩⟩))
  have hlen_f : (F_abs A.id).length = A.entries.length := (hf.2.2.1 A hA_mem).2.1
  have hlen_g : (F_abs_free A.id).length = A.entries.length := (hf.2.2.1 A hA_mem).2.2.1
  have hget_drop : ∀ {α : Type _} (fs : List α) (k j : Nat), k < fs.length →
      (j < k → (dagEndDropAt k fs)[j]? = fs[j]?) ∧
      (k ≤ j → (dagEndDropAt k fs)[j]? = fs[j + 1]?) := fun fs k j hk => by
    dsimp only [dagEndDropAt]
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hj]
    · have htk : (fs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
      rw [List.getElem?_append_right (by omega), List.getElem?_drop]; congr 1; omega
  have hget_drop_len : ∀ {α : Type _} (fs : List α) (k : Nat), k < fs.length →
      (dagEndDropAt k fs).length = fs.length - 1 := fun fs k hk => by
    dsimp only [dagEndDropAt]; simp [List.length_take, List.length_drop]; omega
  have hget_es_lo : ∀ j, j < pre.length → (pre ++ suf)[j]? = A.entries[j]? := fun j hj => by
    rw [hes, List.append_assoc, List.getElem?_append_left hj, List.getElem?_append_left hj]
  have hget_es_hi : ∀ j, pre.length ≤ j → (pre ++ suf)[j]? = A.entries[j + 1]? := fun j hj => by
    rw [hes, List.append_assoc, List.getElem?_append_right hj, List.getElem?_append_right (by omega)]
    rw [show j + 1 - pre.length = (j - pre.length) + 1 by omega, List.getElem?_cons_succ]
  have hn_lt : pre.length < A.entries.length := by rw [hes]; simp
  have hpark_ne : ∀ bid j, bid ≠ aid → bag'.parkedActiveFracAt bid j = bag.parkedActiveFracAt bid j := fun bid j hbid => by
    unfold CallShrWandsBag.parkedActiveFracAt bag' cs_callShrWandsBag_spliceAbsEntry; dsimp only
    congr 1; induction bag.wands with | nil => rfl | cons w ws ih =>
      simp only [List.map_cons, List.flatMap_cons, ih]; congr 1; rw [List.map_map]
      apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]; split
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; simp [beq_false_of_ne (hc.1.2.symm ▸ hbid.symm)]
      · rfl
  have hpark_aid_lo : ∀ j, j < pre.length → bag'.parkedActiveFracAt aid j = bag.parkedActiveFracAt aid j := fun j hj => by
    unfold CallShrWandsBag.parkedActiveFracAt bag' cs_callShrWandsBag_spliceAbsEntry; dsimp only
    congr 1; induction bag.wands with | nil => rfl | cons w ws ih =>
      simp only [List.map_cons, List.flatMap_cons, ih]; congr 1; rw [List.map_map]
      apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]; split
      · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hc
        simp [hc.1.1, hc.1.2, beq_false_of_ne (show p.idx + 0 - 1 ≠ j by omega), beq_false_of_ne (show p.idx ≠ j by omega)]
      · rfl
  have hpark_aid_hi : ∀ j, pre.length ≤ j → bag'.parkedActiveFracAt aid j = bag.parkedActiveFracAt aid (j + 1) := fun j hj => by
    unfold CallShrWandsBag.parkedActiveFracAt bag' cs_callShrWandsBag_spliceAbsEntry; dsimp only
    congr 1; induction bag.wands with | nil => rfl | cons w ws ih =>
      simp only [List.map_cons, List.flatMap_cons, ih]; congr 1; rw [List.map_map]
      apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]
      by_cases hnc : p.isCancelled = false
      · by_cases ha : p.aid = aid
        · by_cases hlt : pre.length < p.idx
          · simp only [hnc, ha, hlt, Bool.not_false, beq_self_eq_true, Bool.and_self, decide_true, ↓reduceIte]
            simp [show (p.idx + 0 - 1 == j) = (p.idx == j + 1) from Bool.eq_iff_iff.mpr ⟨fun h => by simp at h; omega, fun h => by simp at h; omega⟩]
          · simp only [hnc, ha, hlt, Bool.not_false, beq_self_eq_true, Bool.and_self, decide_false, Bool.and_false, ↓reduceIte]
            simp [beq_false_of_ne (show p.idx ≠ j by omega), beq_false_of_ne (show p.idx ≠ j + 1 by omega)]
        · simp [hnc, beq_false_of_ne ha]
      · have hct : p.isCancelled = true := by cases c : p.isCancelled <;> simp_all
        simp [hct]
  let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
    if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + 0 - 1 } else p
  let trW : CallShrRegionWand T GF Eff pc S L γt → CallShrRegionWand T GF Eff pc S L γt := fun w =>
    { w with parkedIn := w.parkedIn.map trP, hinTokens := by
        have hm : (w.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
          rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def, trP]; split <;> rfl
        rw [hm]; exact w.hinTokens }
  have htrP_c : ∀ q : CallParkedBorrow, (trP q).isCancelled = q.isCancelled := fun q => by dsimp only [trP]; split <;> rfl
  have htrP_aid : ∀ q : CallParkedBorrow, (trP q).aid = q.aid := fun q => by dsimp only [trP]; split <;> rfl
  have htrP_l : ∀ q : CallParkedBorrow, (trP q).ℓ_in = q.ℓ_in := fun q => by dsimp only [trP]; split <;> rfl
  have hmap_shr : ∀ {B₀ : RegionAbs} {ℓ₀ : LLBC.Loan} {sn₀ : SymVal},
      B₀ ∈ Ω₁.abs → .loanShr ℓ₀ sn₀ ∈ B₀.entries →
      ∃ B' ∈ Ω'.abs, B'.id = B₀.id ∧ .loanShr ℓ₀ sn₀ ∈ B'.entries := fun hB₀ hsn => by
    by_cases hid : B₀.id = aid
    · have hBA := hua.eq_of_findAbs? hA hB₀ hid; subst hBA
      rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at hsn
      refine ⟨A', hA'_mem, hAid, ?_⟩; dsimp only [A']; rcases hsn with (h1 | hc) | h2
      · exact List.mem_append_left _ h1
      · cases hc
      · exact List.mem_append_right _ h2
    · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [beq_false_of_ne hid]⟩, rfl, hsn⟩
  have hwl' : CallShrWandsBag.WandListWf Ω' bag'.wands bag'.relays := by
    have haux : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt),
        CallShrWandsBag.WandListWf Ω₁ ws bag.relays →
        CallShrWandsBag.WandListWf Ω' (ws.map trW) bag.relays := by
      intro ws hw; induction ws with | nil => trivial | cons w ws ih =>
        refine ⟨hw.1,
          fun p hp w' hw' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact hw.2.1 p hp w₀ hw₀,
          fun p hp => ⟨fun q' hq' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]; exact (hw.2.2.1 p hp).1 q hq,
            fun w' hw' q' hq' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]; exact (hw.2.2.1 p hp).2 w₀ hw₀ q hq⟩,
          fun q' hq' hnc' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hnc'; rw [htrP_aid]; exact hw.2.2.2.1 q hq hnc',
          fun q' hq' hqc' => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hqc'; rw [htrP_l]
            obtain ⟨hor, haid⟩ := hw.2.2.2.2.1 q hq hqc'
            refine ⟨?_, fun w' hw' pr hpr_in hnc_pr hpr => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact haid w₀ hw₀ pr hpr_in hnc_pr hpr⟩
            rcases hor with ⟨B₀, hB₀, hid, sn₀, hsn₀⟩ | hrel
            · obtain ⟨B', hB', hid', hsn'⟩ := hmap_shr hB₀ hsn₀
              exact Or.inl ⟨B', hB', hid'.trans hid, sn₀, hsn'⟩
            · exact Or.inr hrel,
          hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1,
          fun p hp hnc => by
            rcases hw.2.2.2.2.2.2.2.1 p hp hnc with ⟨B₀, hB₀, hid, sn₀, hsn₀⟩ | hrel
            · obtain ⟨B', hB', hid', hsn'⟩ := hmap_shr hB₀ hsn₀
              exact Or.inl ⟨B', hB', hid'.trans hid, sn₀, hsn'⟩
            · exact Or.inr hrel,
          ih hw.2.2.2.2.2.2.2.2⟩
    exact haux bag.wands hf.2.2.2
  refine ⟨?_, ⟨hf.2.1.1, fun r hr => ?_⟩, fun B' hB' => ?_, hwl'⟩
  · intro w' hw' p' hp' hnc'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    have hnc : p.isCancelled = false := by cases hc : p.isCancelled; rfl; simp [trP, hc] at hnc'
    obtain ⟨A₀, hA₀, hid₀, ty_b, hget⟩ := hf.1 w hw p hp hnc
    by_cases ha : p.aid = aid
    · have hA_eq := hua.eq_of_findAbs? hA hA₀ (hid₀.trans ha); subst hA_eq
      have hne_len : p.idx ≠ pre.length := fun heq => by
        rw [hes, heq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget; cases hget
      by_cases hlt : pre.length < p.idx
      · have htr : trP p = { p with idx := p.idx + 0 - 1 } := by simp [trP, hnc, ha, hlt]
        rw [htr]; refine ⟨A', hA'_mem, by simp [A', hAid, ha], ty_b, ?_⟩
        dsimp only [A']; rw [hget_es_hi (p.idx + 0 - 1) (by omega), show p.idx + 0 - 1 + 1 = p.idx by omega]; exact hget
      · have htr : trP p = p := by simp [trP, hnc, ha, hlt]
        rw [htr]; refine ⟨A', hA'_mem, by simp [A', hAid, ha], ty_b, ?_⟩
        dsimp only [A']; rw [hget_es_lo p.idx (by omega)]; exact hget
    · have htr : trP p = p := by simp [trP, hnc, beq_false_of_ne ha]
      rw [htr]; have hA₀_ne : A₀.id ≠ aid := hid₀.symm ▸ ha
      exact ⟨A₀, List.mem_map.mpr ⟨A₀, hA₀, by simp [beq_false_of_ne hA₀_ne]⟩, hid₀, ty_b, hget⟩
  · obtain ⟨hno, hsum⟩ := hf.2.1.2 r hr
    rw [cs_callShrWandsBag_spliceAbsEntry_cancelled]; exact ⟨fun hc => hno (hloans_sub _ hc), hsum⟩
  · rcases hsub_abs B' hB' with ⟨hB, hBne⟩ | rfl
    · obtain ⟨hnp, hl1, hl2, hloop⟩ := hf.2.2.1 B' hB
      simp only [F_abs', F_abs_free', beq_false_of_ne hBne, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hnp, hl1, hl2, fun j e hj => ?_⟩
      have hAe := hloop j e hj; cases e with
      | borrowShr ℓ_in _ => simp only [hpark_ne B'.id j hBne] at hAe ⊢; exact hAe
      | _ => exact hAe
    · obtain ⟨hnp, hl1, hl2, hloop⟩ := hf.2.2.1 A hA_mem
      have hlen_f' : (F_abs' aid).length = A'.entries.length := by
        dsimp only [F_abs', A']; simp only [beq_self_eq_true, ↓reduceIte]
        rw [hget_drop_len _ pre.length (by rw [← hAid, hlen_f]; exact hn_lt), ← hAid, hlen_f, hes]; simp
      have hlen_g' : (F_abs_free' aid).length = A'.entries.length := by
        dsimp only [F_abs_free', A']; simp only [beq_self_eq_true, ↓reduceIte]
        rw [hget_drop_len _ pre.length (by rw [← hAid, hlen_g]; exact hn_lt), ← hAid, hlen_g, hes]; simp
      have hnp' : ∀ f ∈ F_abs' aid, f ≠ .parked := fun f hf_m => by
        dsimp only [F_abs'] at hf_m; simp only [beq_self_eq_true, ↓reduceIte] at hf_m
        obtain ⟨j, hj_lt, hj⟩ := List.mem_iff_getElem.mp hf_m
        have hj_g : (dagEndDropAt pre.length (F_abs aid))[j]? = some f := List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj⟩
        have hlt_f : pre.length < (F_abs aid).length := by rw [← hAid, hlen_f]; exact hn_lt
        by_cases hjk : j < pre.length
        · rw [(hget_drop (F_abs aid) pre.length j hlt_f).1 hjk] at hj_g
          exact hnp f (List.mem_of_getElem? hj_g)
        · rw [(hget_drop (F_abs aid) pre.length j hlt_f).2 (Nat.le_of_not_lt hjk)] at hj_g
          exact hnp f (List.mem_of_getElem? hj_g)
      simp only [A', hAid] at hlen_f' hlen_g' ⊢
      refine ⟨hnp', hlen_f', hlen_g', fun j e hj => ?_⟩
      dsimp only [F_abs', F_abs_free']; simp only [beq_self_eq_true, ↓reduceIte]
      have hlt_f : pre.length < (F_abs aid).length := by rw [← hAid, hlen_f]; exact hn_lt
      have hlt_g : pre.length < (F_abs_free aid).length := by rw [← hAid, hlen_g]; exact hn_lt
      by_cases hjk : j < pre.length
      · have hjA : A.entries[j]? = some e := (hget_es_lo j hjk).symm.trans hj
        have h0 := hloop j e hjA; rw [hAid] at h0
        rw [(hget_drop (F_abs aid) pre.length j hlt_f).1 hjk, (hget_drop (F_abs_free aid) pre.length j hlt_g).1 hjk]
        cases e with
        | borrowShr ℓ_in _ =>
          dsimp only at h0 ⊢; rw [hpark_aid_lo j hjk]
          refine ⟨fun w' hw' p' hp' hnc' ha' hj' => ?_, h0.2⟩
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
          have hnc : p.isCancelled = false := by cases hc : p.isCancelled; rfl; simp [trP, hc] at hnc'
          have ha : p.aid = aid := (htrP_aid p).symm.trans ha'
          have hp_idx : p.idx = j := by
            dsimp only [trP] at hj'; split at hj'
            · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
            · exact hj'
          exact h0.1 w hw p hp hnc ha hp_idx
        | _ => exact h0
      · have hle := Nat.le_of_not_lt hjk
        have hjA : A.entries[j + 1]? = some e := (hget_es_hi j hle).symm.trans hj
        have h0 := hloop (j + 1) e hjA; rw [hAid] at h0
        rw [(hget_drop (F_abs aid) pre.length j hlt_f).2 hle, (hget_drop (F_abs_free aid) pre.length j hlt_g).2 hle]
        cases e with
        | borrowShr ℓ_in _ =>
          dsimp only at h0 ⊢; rw [hpark_aid_hi j hle]
          refine ⟨fun w' hw' p' hp' hnc' ha' hj' => ?_, h0.2⟩
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
          have hnc : p.isCancelled = false := by cases hc : p.isCancelled; rfl; simp [trP, hc] at hnc'
          have ha : p.aid = aid := (htrP_aid p).symm.trans ha'
          have hp_idx : p.idx = j + 1 := by
            dsimp only [trP] at hj'; split at hj'
            · exact by omega
            · rename_i hc; obtain ⟨_, _, _, hget_p⟩ := hf.1 w hw p hp hnc
              have hA₀ := hua.eq_of_findAbs? hA ‹_› (‹_›.trans ha); subst hA₀
              have hne_pre : p.idx ≠ pre.length := fun heq => by
                rw [hes, heq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget_p; cases hget_p
              exfalso; simp [hnc, ha] at hc; exact absurd (by omega) hc
          exact h0.1 w hw p hp hnc ha hp_idx
        | _ => exact h0

/-- Complete 20-conjunct `CharonStateInterpBody → CharonStateInterp` repack for `#11`
    (`endMutLoanAbs` with `C = .hole`), feeding `LoanMutSlotPayload` via
    `InterpAbsDag_partialApplyKey_removeLoanMut` and `bag'` via `cs_callShrWandsBag_spliceAbsEntry`. -/
theorem cs_endMutLoanAbs_repack_state
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    {Ω Ω₁ Ω' : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec)
    {aid : AbsId} {idx : Nat} {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    {A : RegionAbs} {pre suf : List AbsProjEntry} (a_l1 : sc.ctx.carrier ty)
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hes : A.entries = pre ++ [.loanMut ℓ ty] ++ suf) (hidx : pre.length = idx)
    (hloan : (SymLoanTarget.absHole aid idx .hole).read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hnb_b : h_bor.insideBorrowMut = false) (hns_b : h_bor.insideLoanShr = false)
    (hcan : v_in.canEndMutBor = true) (hplain : v_in.isPlain = true)
    (hcoerce : coerceEndedMutVal ty v_in = some v_out)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hnoEnd : ¬ Ω₁.containsBorrowMut ℓ)
    (hupd₂ : (SymLoanTarget.absHole aid idx .hole).replaceWithVal? Ω₁ v_out = some Ω')
    (hrel_a : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty a_l1)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hinj : ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L)
    (hwire' : CharonWireCoherent Ω' env_exec.innerOrigin wit.ectx)
    (hpin : AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω')
    (hsbLeaf : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ wit.Γ_symB wit.vals_symB env_exec)
    (hqret : ∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true)
    (hlocCov : wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins))
    (habsCov : wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins))
    (hsymBF : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag)
    (hfAbsF : CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag)
    (hextPin : extPin₂ Ω' wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx
      (fun bid => if bid == aid then dagEndDropAt idx (wit.F_abs aid) else wit.F_abs bid)
      wit.shrReqs wit.extShrRetired)
    (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal)
    (F_loc' : LocalId → BorShrFracMap) (F_anon' : LLBC.Unnamed → BorShrFracMap)
    (hF_loc_eq : F_loc' = match h_bor with | .localHole x C => fun y => if y = x then (wit.F_loc x).plugCtx C .empty else wit.F_loc y | .anonHole _ _ => wit.F_loc)
    (hF_anon_eq : F_anon' = match h_bor with | .localHole _ _ => wit.F_anon | .anonHole u C => fun w => if w = u then (wit.F_anon u).plugCtx C .empty else wit.F_anon w) :
    LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) ty a_l1 -∗
    sc.sglob.inv -∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω₁ -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon' Ω₁ -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω₁ -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env_exec wit.anonApp? llbcAnon' -∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω₁ -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec -∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω -∗
    wit.callShrBag.inv -∗
    wit.ledger.inv -∗
    wit.absLedger.inv -∗
    wit.statRes.inv -∗
    wit.dynStatRes.inv -∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
    LoanPlaceBounds T wit.loanTy? -∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx -∗
    CharonStateInterp sc γt γf fr Ω' (env_exec.partialApplyKey aid (.loan ℓ) ty a_l1) extPin₂ := by
  obtain ⟨hv_nl, _, _, _, hv_cl, hv_cls, hv_cbr, hv_csb, _⟩ := cm_isPlain_facts v_in hplain
  have hvo_plain : v_out.isPlain = true := cm_coerce_isPlain hplain hcoerce
  have hvo_abs : valToAbsEntries? v_out = some [] := cs_valToAbsEntries?_of_isPlain v_out hvo_plain
  have hbot_sub := cb_endShrBorHole_write_bot_sub hbor hupd₁ (fun ℓ₀ => os_containsLoanShr_imp_hasLoans_false (by simp [SymVal.hasLoans, hv_nl]) ℓ₀)
  have habs₁ : Ω₁.abs = Ω.abs := hbot_sub.1
  have hstat₁ : Ω₁.staticLoans = Ω.staticLoans := hbot_sub.2.1
  have hAid := os_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hupd_eq : Ω' = Ω₁.updateAbsEntries aid (pre ++ suf) := by
    simp only [SymLoanTarget.replaceWithVal?] at hupd₂
    have hA₁ : Ω₁.findAbs? aid = some A := by simpa [SymState.findAbs?, habs₁] using hA
    rw [hA₁] at hupd₂
    have hget : A.entries[idx]? = some (.loanMut ℓ ty) := by
      rw [hes, ← hidx, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    rw [hget] at hupd₂; dsimp only [AbsProjEntry.replaceLoanWith?] at hupd₂; rw [hvo_abs] at hupd₂
    have htk : A.entries.take idx = pre := by
      rw [hes, ← hidx, List.append_assoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have hdr : A.entries.drop (idx + 1) = suf := by
      rw [hes, ← hidx, List.append_assoc, List.drop_append_eq_append_drop,
        List.drop_of_length_le (Nat.le_of_lt (Nat.lt_succ_self _)), List.nil_append]
      rw [show pre.length + 1 - pre.length = 1 by omega]; rfl
    rw [htk, hdr] at hupd₂; simp only [List.append_nil, Option.some.injEq] at hupd₂; exact hupd₂.symm
  let A' : RegionAbs := { A with entries := pre ++ suf }
  have hloc_eq' : Ω'.locals = Ω₁.locals := by rw [hupd_eq]; rfl
  have han_eq' : Ω'.anons = Ω₁.anons := by rw [hupd_eq]; rfl
  have hstat_eq' : Ω'.staticLoans = Ω₁.staticLoans := by rw [hupd_eq]; rfl
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' :=
    hwf.reorgOne (.endMutLoan hloan hbor rfl ⟨hnb_b, hns_b⟩ hcan (fun _ h => by cases h; exact huniq)
      (fun _ => hplain) hcoerce hupd₁ hnoEnd hupd₂)
  have hupd_abs_map : Ω'.abs = Ω₁.abs.map fun B => if B.id == aid then A' else B := by
    rw [hupd_eq]; dsimp only [SymState.updateAbsEntries]
  have hsub_abs' : ∀ B ∈ Ω'.abs, B ∈ Ω₁.abs ∨ B = A' := fun B hB => by
    rw [hupd_abs_map, List.mem_map] at hB; rcases hB with ⟨C, hC, rfl⟩
    by_cases hc : C.id = aid
    · have hCA := (habs₁ ▸ huniq).eq_of_findAbs? (by simpa [SymState.findAbs?, habs₁] using hA) hC hc
      subst hCA; right; simp [hc, A']
    · left; simp [beq_false_of_ne hc, hC]
  have hsub_ent' : ∀ B ∈ Ω'.abs, ∀ e ∈ B.entries, ∃ B₀ ∈ Ω.abs, e ∈ B₀.entries := fun B hB e he => by
    rcases hsub_abs' B hB with hB1 | rfl
    · exact ⟨B, habs₁ ▸ hB1, he⟩
    · exact ⟨A, hA_mem, by rw [hes]; rcases List.mem_append.mp he with h1 | h2; exact List.mem_append_left _ (List.mem_append_left _ h1); exact List.mem_append_right _ h2⟩
  have hsub_loc_or_an_Ω : ∀ P : SymVal → Prop, (∀ C : SymValCtx, P (C.plug (.bot (.ref .erased ty .Mut))) → P (C.plug (.borrowMut ℓ v_in))) →
      ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ P v) ∨ (∃ u v, Ω'.getAnon? u = some v ∧ P v)) →
      ((∃ x v, Ω.getLocal? x = some (.live v) ∧ P v) ∨ (∃ u v, Ω.getAnon? u = some v ∧ P v)) := fun P hp h => by
    rw [SymState.getLocal?, SymState.getAnon?, hloc_eq', han_eq', ← SymState.getLocal?, ← SymState.getAnon?] at h
    rcases cntWrite?_root_replace hbor hupd₁ with ⟨x_b, _, _, hx, _, rfl⟩ | ⟨u_b, _, _, hu, _, rfl⟩
    · rcases h with ⟨y, vy, hy, hpy⟩ | ⟨u, vu, hu, hpu⟩
      · by_cases hyx : y = x_b
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          exact Or.inl ⟨y, _, hx, hp _ hpy⟩
        · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hpy⟩
      · exact Or.inr ⟨u, vu, hu, hpu⟩
    · rcases h with ⟨y, vy, hy, hpy⟩ | ⟨u, vu, hu, hpu⟩
      · exact Or.inl ⟨y, vy, hy, hpy⟩
      · by_cases huu : u = u_b
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
          exact Or.inr ⟨u, _, hu, hp _ hpu⟩
        · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu; exact Or.inr ⟨u, vu, hu, hpu⟩
  have hbot_sub_all : ∀ {P : SymVal → Prop} {Q : RegionAbs → Prop},
      (∀ C : SymValCtx, P (C.plug (.bot (.ref .erased ty .Mut))) → P (C.plug (.borrowMut ℓ v_in))) →
      (∀ B ∈ Ω'.abs, Q B → ∃ B₀ ∈ Ω.abs, Q B₀) →
      ((∃ x v, Ω'.getLocal? x = some (.live v) ∧ P v) ∨ (∃ u v, Ω'.getAnon? u = some v ∧ P v) ∨ ∃ B ∈ Ω'.abs, Q B) →
      ((∃ x v, Ω.getLocal? x = some (.live v) ∧ P v) ∨ (∃ u v, Ω.getAnon? u = some v ∧ P v) ∨ ∃ B ∈ Ω.abs, Q B) := by
    intro P Q hp hq hm
    rcases hm with h1 | h2 | ⟨B, hB, qb⟩
    · exact (hsub_loc_or_an_Ω P hp (Or.inl h1)).elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact (hsub_loc_or_an_Ω P hp (Or.inr h2)).elim Or.inl (fun h => Or.inr (Or.inl h))
    · obtain ⟨B₀, hB₀, qb₀⟩ := hq B hB qb; exact Or.inr (Or.inr ⟨B₀, hB₀, qb₀⟩)
  have hnol_bot : (SymVal.bot (.ref .erased ty .Mut)).hasLoans = false := by simp [SymVal.hasLoans]
  have hcoh₁ := cb_symEnvCoherence_endShrBorHole hcoh hbor hns_b (by simp [SymVal.hasLoans, hv_nl]) hupd₁
  have hsb₁ := cb_symBLeafCoherent_endShrBorHole hsbLeaf hbor (fun ℓ₀ => os_containsLoanShr_imp_hasLoans_false (by simp [SymVal.hasLoans, hv_nl]) ℓ₀) hupd₁
  have hshr_pres_abs : ∀ ℓ' (t₁ : SymReadTarget) sn₁,
      findLoanShr? Ω₁ ℓ' = some t₁ → t₁.isHoleTarget = true → t₁.read? Ω₁ = some (.loanShr ℓ' sn₁) →
      ∃ t₂, findLoanShr? Ω' ℓ' = some t₂ ∧ t₂.isHoleTarget = true ∧ t₂.read? Ω' = some (.loanShr ℓ' sn₁) := by
    intro ℓ' t₁ sn₁ hf₁ ht₁ hr₁
    cases t₁ with
    | symHole sh =>
      exact ⟨.symHole sh, os_findLoanShr?_symHole_preserve hloc_eq'.symm han_eq'.symm hf₁, ht₁,
        by cases sh <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_eq', han_eq'] using hr₁⟩
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₁
    | absHole aid₀ idx₀ C₀ =>
      refine os_findLoanShr?_abs_preserve hloc_eq'.symm han_eq'.symm hwf'.partialWF.allUniqueAbs hwf'.partialWF.uniqueLoanDefs hf₁ ?_
      simp only [SymReadTarget.read?] at hr₁
      cases hfa : Ω₁.findAbs? aid₀ <;> simp only [hfa] at hr₁ <;> try contradiction
      rename_i A₀; cases hent : A₀.entries[idx₀]? <;> simp only [hent] at hr₁ <;> try contradiction
      rename_i e₀; simp only [Option.bind_eq_some_iff] at hr₁; rcases hr₁ with ⟨v₀, hv₀, hex₀⟩
      have hA₀_mem := List.mem_of_find?_eq_some hfa
      by_cases ha : A₀.id = aid
      · have hA_eq := (habs₁ ▸ huniq).eq_of_findAbs? (by simpa [SymState.findAbs?, habs₁] using hA) hA₀_mem ha; subst hA_eq
        have hne_len : idx₀ ≠ pre.length := fun heq => by
          subst heq; rw [hes, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hent
          cases hent; simp [AbsProjEntry.val?] at hv₀
        by_cases hlt : idx₀ < pre.length
        · refine ⟨A', hupd_eq ▸ List.mem_map.mpr ⟨A, habs₁ ▸ hA_mem, by simp [A', hAid]⟩, idx₀, C₀, ?_⟩
          have he_p : pre[idx₀]? = some e₀ := by rw [hes, List.append_assoc, List.getElem?_append_left hlt] at hent; exact hent
          dsimp only [A']; rw [List.getElem?_append_left hlt, he_p]; simp [hv₀, hex₀]
        · refine ⟨A', hupd_eq ▸ List.mem_map.mpr ⟨A, habs₁ ▸ hA_mem, by simp [A', hAid]⟩, idx₀ - 1, C₀, ?_⟩
          have hgt : pre.length < idx₀ := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hne_len.symm
          have he_s : suf[idx₀ - 1 - pre.length]? = some e₀ := by
            rw [hes, List.append_assoc, List.getElem?_append_right (by omega)] at hent
            cases hd : idx₀ - pre.length with | zero => omega | succ d =>
              rw [hd] at hent; simp only [List.getElem?_cons_succ] at hent
              simpa [show idx₀ - 1 - pre.length = d by omega] using hent
          dsimp only [A']; rw [List.getElem?_append_right (by omega), he_s]; simp [hv₀, hex₀]
      · refine ⟨A₀, ?_, idx₀, C₀, ?_⟩
        · rw [hupd_abs_map, List.mem_map]; exact ⟨A₀, hA₀_mem, by simp [beq_false_of_ne ha]⟩
        · rw [hent]; simp [hv₀, hex₀]
  have hev_congr' : ∀ {v τ a}, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env_exec.vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env_exec.vals v τ a := fun hev =>
    cb_evalSymVal_congr_loanShr_pres hshr_pres_abs (fun _ _ _ hs => by simpa [SymState.getStaticLoan?, hstat_eq'] using hs)
      (fun _ _ _ h => h) (fun _ _ _ h => h) hev
  have hev_congr_ghost : ∀ {v τ a}, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω₁.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a := fun hev =>
    cb_evalSymVal_congr_loanShr_pres
      (fun ℓ' t₁ sn₁ hf₁ ht₁ hr₁ => by
        obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres_abs ℓ' t₁ sn₁
          ((SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω₁ wit.extShrLoans ℓ' ht₁).mp hf₁) ht₁
          ((SymState.withGhostStaticLoans_readTarget_read? Ω₁ wit.extShrLoans ht₁).symm.trans hr₁)
        exact ⟨t₂, (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' wit.extShrLoans ℓ' ht₂).mpr hf₂, ht₂,
          (SymState.withGhostStaticLoans_readTarget_read? Ω' wit.extShrLoans ht₂).trans hr₂⟩)
      (fun _ _ _ hs => hs) (fun _ _ _ h => h) (fun _ _ _ h => h) hev
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω' wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans :=
    { staticSigValid := fun g e hs => by simpa [SymState.getStaticLoan?, hstat_eq'] using hcoh₁.staticSigValid g e hs
      staticLoansWf := by simpa [hstat_eq'] using hcoh₁.staticLoansWf
      symCoherent := fun s τ' hc => by
        apply hcoh₁.symCoherent s τ'
        rcases hc with h1 | h2 | ⟨B, hB, ⟨ℓ₀, v₀, he, hv⟩ | ⟨ℓ₀, sn, he, hv⟩⟩
        · exact Or.inl (by simpa [SymState.getLocal?, hloc_eq'] using h1)
        · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, han_eq'] using h2))
        · obtain ⟨B₀, hB₀, he₀⟩ := hsub_ent' B hB _ he; exact Or.inr (Or.inr ⟨B₀, habs₁ ▸ hB₀, Or.inl ⟨ℓ₀, v₀, he₀, hv⟩⟩)
        · obtain ⟨B₀, hB₀, he₀⟩ := hsub_ent' B hB _ he; exact Or.inr (Or.inr ⟨B₀, habs₁ ▸ hB₀, Or.inr ⟨ℓ₀, sn, he₀, hv⟩⟩)
      symBCoherent := fun σ₀ τ' hc => by
        have hc₁ : SymStateContainsEnvSymBTy Ω₁ σ₀ τ' := by
          rcases hc with h1 | h2 | ⟨B, hB, ⟨ℓ₀, v₀, he, hv⟩ | ⟨ℓ₀, sn, he, hv⟩⟩
          · exact Or.inl (by simpa [SymState.getLocal?, hloc_eq'] using h1)
          · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, han_eq'] using h2))
          · obtain ⟨B₀, hB₀, he₀⟩ := hsub_ent' B hB _ he; exact Or.inr (Or.inr ⟨B₀, habs₁ ▸ hB₀, Or.inl ⟨ℓ₀, v₀, he₀, hv⟩⟩)
          · obtain ⟨B₀, hB₀, he₀⟩ := hsub_ent' B hB _ he; exact Or.inr (Or.inr ⟨B₀, habs₁ ▸ hB₀, Or.inr ⟨ℓ₀, sn, he₀, hv⟩⟩)
        rcases hcoh₁.symBCoherent σ₀ τ' hc₁ with ⟨e, al, heq, hg, hor, hv, hev⟩ | ⟨el, len, e, asl, aar, heq, rfl, her, hg, hsl, har, hl, hc, hev⟩
        · exact Or.inl ⟨e, al, heq, hg, hor, hv, hev_congr_ghost hev⟩
        · exact Or.inr ⟨el, len, e, asl, aar, heq, rfl, her, hg, hsl, har, hl, hc, hev_congr_ghost hev⟩
      symBPlainSymCoherent := fun σ_b e s τ₀ hΩ' hg hcs => by
        have hΩ₁ : Ω₁.containsSymB σ_b := by
          rcases hΩ' with h1 | h2 | ⟨B, hB, ha⟩
          · exact Or.inl (by simpa [SymState.getLocal?, hloc_eq'] using h1)
          · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, han_eq'] using h2))
          · obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp ha; obtain ⟨B₀, hB₀, he₀⟩ := hsub_ent' B hB e' he'
            exact Or.inr (Or.inr ⟨B₀, habs₁ ▸ hB₀, List.any_eq_true.mpr ⟨e', he₀, hc'⟩⟩)
        exact hcoh₁.symBPlainSymCoherent σ_b e s τ₀ hΩ₁ hg hcs
      symBInnerCoherent := fun σ_b e hΩ' hg => by
        have hΩ₁ : Ω₁.containsSymB σ_b := by
          rcases hΩ' with h1 | h2 | ⟨B, hB, ha⟩
          · exact Or.inl (by simpa [SymState.getLocal?, hloc_eq'] using h1)
          · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, han_eq'] using h2))
          · obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp ha; obtain ⟨B₀, hB₀, he₀⟩ := hsub_ent' B hB e' he'
            exact Or.inr (Or.inr ⟨B₀, habs₁ ▸ hB₀, List.any_eq_true.mpr ⟨e', he₀, hc'⟩⟩)
        exact cb_symBInnerCoherent_congr_eval hev_congr_ghost e.inner e.valSym e.origTy (hcoh₁.symBInnerCoherent σ_b e hΩ₁ hg)
      pinCoherent := fun ℓ_root snap H ah w u ⟨sh, hr⟩ hp => by
        have hr₁ : sh.read? Ω₁ = some (.loanShr ℓ_root snap) := by cases sh <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_eq', han_eq'] using hr
        obtain ⟨τ_s, hr_s, al, hbr, hev⟩ := hcoh₁.pinCoherent ℓ_root snap H ah w u ⟨sh, hr₁⟩ hp
        exact ⟨τ_s, hr_s, al, hbr, hev_congr' hev⟩
      sglobCoherent := hcoh₁.sglobCoherent
      shrLoanSnapEval := fun ℓ' ty_b τ hc heq hcar => by
        have hc₁ : (∃ x v, Ω₁.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
            (∃ u v, Ω₁.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
            (∃ B ∈ Ω₁.abs, (.borrowShr ℓ' ty_b ∈ B.entries) ∨ (∃ ℓ₀ v, .loanShr ℓ₀ v ∈ B.entries ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨ (∃ ℓ₀ v, .borrowMut ℓ₀ v ∈ B.entries ∧ symValContainsBorrowShrTy ℓ' ty_b v)) := by
          rcases hc with h1 | h2 | ⟨B, hB, he | ⟨ℓ₀, v, he, hv⟩ | ⟨ℓ₀, v, he, hv⟩⟩
          · exact Or.inl (by simpa [SymState.getLocal?, hloc_eq'] using h1)
          · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, han_eq'] using h2))
          · obtain ⟨B₀, hB₀, he₀⟩ := hsub_ent' B hB _ he; exact Or.inr (Or.inr ⟨B₀, habs₁ ▸ hB₀, Or.inl he₀⟩)
          · obtain ⟨B₀, hB₀, he₀⟩ := hsub_ent' B hB _ he; exact Or.inr (Or.inr ⟨B₀, habs₁ ▸ hB₀, Or.inr (Or.inl ⟨ℓ₀, v, he₀, hv⟩)⟩)
          · obtain ⟨B₀, hB₀, he₀⟩ := hsub_ent' B hB _ he; exact Or.inr (Or.inr ⟨B₀, habs₁ ▸ hB₀, Or.inr (Or.inr ⟨ℓ₀, v, he₀, hv⟩)⟩)
        rcases hcoh₁.shrLoanSnapEval ℓ' ty_b τ hc₁ heq hcar with ⟨t_loan, sn, hf, ht, hr, a_sn, hev⟩ | hglob | ⟨ty_s, a_st, hs, hng, hgt, heqr, hcr⟩
        · obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres_abs ℓ' t_loan sn hf ht hr
          exact Or.inl ⟨t₂, sn, hf₂, ht₂, hr₂, a_sn, hev_congr' hev⟩
        · exact Or.inr (Or.inl hglob)
        · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, hstat_eq'] using hs, hng, hgt, heqr, hcr⟩)
      resLoanSnapEval := fun ℓ' ty_b τ hc heq hcar => by
        have hc₁ : (∃ x v, Ω₁.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ' ty_b v) ∨
            (∃ u v, Ω₁.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ' ty_b v) := by
          rcases hc with h1 | h2
          · exact Or.inl (by simpa [SymState.getLocal?, hloc_eq'] using h1)
          · exact Or.inr (by simpa [SymState.getAnon?, han_eq'] using h2)
        obtain ⟨t_loan, sn, hf, ht, hr, a_sn, hev⟩ := hcoh₁.resLoanSnapEval ℓ' ty_b τ hc₁ heq hcar
        obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres_abs ℓ' t_loan sn hf ht hr
        exact ⟨t₂, sn, hf₂, ht₂, hr₂, a_sn, hev_congr' hev⟩ }
  have hsub_all_syms : ∀ s ∈ Ω'.allSyms, s ∈ Ω.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs ⊢
    have hp_s : ∀ C : SymValCtx, (C.plug (.bot (.ref .erased ty .Mut))).containsSym s = true →
        (C.plug (.borrowMut ℓ v_in)).containsSym s = true := fun C h => by
      have hc := ((mem_symsInVal_iff s _).mpr h)
      have hp1 := (symsInVal_plug_perm C (.bot (.ref .erased ty .Mut))).mem_iff.mp hc
      rcases List.mem_append.mp hp1 with h1 | h2
      · exact (mem_symsInVal_iff s _).mp ((symsInVal_plug_perm C (.borrowMut ℓ v_in)).mem_iff.mpr (List.mem_append_left _ h1))
      · simp [symsInVal] at h2
    exact hbot_sub_all hp_s (fun B hB hc => by
      obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc; obtain ⟨B₀, hB₀, he₀⟩ := hsub_ent' B hB e he
      exact ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he₀, hce⟩⟩) hs
  have hsub_symB' : ∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ := fun σ hs => by
    have hp_sb : ∀ C : SymValCtx, (C.plug (.bot (.ref .erased ty .Mut))).containsSymB σ = true →
        (C.plug (.borrowMut ℓ v_in)).containsSymB σ = true := fun C h => by
      induction C with
      | hole => simp [SymVal.containsSymB] at h
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, SymVal.containsSymB] using ih h
      | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
        simp only [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true, List.mem_attach, true_and, Subtype.exists,
          List.mem_append, List.mem_cons] at h ⊢
        rcases h with ⟨f, ha | rfl | hb, hf⟩
        · exact ⟨f, Or.inl ha, hf⟩
        · exact ⟨_, Or.inr (Or.inl rfl), ih hf⟩
        · exact ⟨f, Or.inr (Or.inr hb), hf⟩
    exact hbot_sub_all hp_sb (fun B hB hc => by
      obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc; obtain ⟨B₀, hB₀, he₀⟩ := hsub_ent' B hB e he
      exact ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he₀, hce⟩⟩) hs
  have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω' wit.Γ wit.Γ_symB wit.vals_symB (env_exec.partialApplyKey aid (.loan ℓ) ty a_l1) :=
    ⟨fun s hs τ₀ => hsbLeaf.1 s (hsub_all_syms s hs) τ₀,
     fun ℓ' ty' hs => hsbLeaf.2.1 ℓ' ty' (by simpa [SymState.getStaticLoan?, hstat₁, hstat_eq'] using hs),
     fun σ e hΩ' hg => hsbLeaf.2.2 σ e (hsub_symB' σ hΩ') hg⟩
  have hpin' : AllShrRefLoansPinned Ω' wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms := by
    have h1 := cb_allShrRefLoansPinned_endShrBorHole hpin hbor (fun ℓ₀ => os_containsLoanShr_imp_hasLoans_false (by simp [SymVal.hasLoans, hv_nl]) ℓ₀) hupd₁
    exact ⟨by simpa [SymState.getLocal?, hloc_eq'] using h1.1, by simpa [SymState.getAnon?, han_eq'] using h1.2.1,
      fun B hB e he ℓ₀ hlr => let ⟨B₀, hB₀, he₀⟩ := hsub_ent' B hB e he; h1.2.2.1 B₀ (habs₁ ▸ hB₀) e he₀ ℓ₀ hlr,
      fun σ e hc hg => h1.2.2.2.1 σ e (hc.imp (fun h => by
        rcases h with hloc | han | ⟨B, hB, ha⟩
        · exact Or.inl (by simpa [SymState.getLocal?, hloc_eq'] using hloc)
        · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, han_eq'] using han))
        · obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp ha; obtain ⟨B₀, hB₀, he₀⟩ := hsub_ent' B hB e' he'
          exact Or.inr (Or.inr ⟨B₀, habs₁ ▸ hB₀, List.any_eq_true.mpr ⟨e', he₀, hc'⟩⟩)) id) hg,
      h1.2.2.2.2⟩
  have hsh_back : ∀ ℓ₀, SymHoleHostedLoanShr Ω' ℓ₀ → SymHoleHostedLoanShr Ω ℓ₀ := fun ℓ₀ ⟨sh, sn, hr_s⟩ =>
    hbot_sub.2.2.2.2.2.2.2.2.2.1 ℓ₀ ⟨sh, sn, by cases sh <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_eq', han_eq'] using hr_s⟩
  have hm_back : ∀ ℓ₀, SymHoleHostedLoanMut Ω' ℓ₀ → SymHoleHostedLoanMut Ω ℓ₀ := fun ℓ₀ ⟨sh, ty₀, hr_m⟩ => by
    have hr_m1 : sh.read? Ω₁ = some (.loanMut ℓ₀ ty₀) := by
      cases sh <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_eq', han_eq'] using hr_m
    exact cm_hole_write_symHoleHostedLoanMut_back hbor hupd₁ (by simp [SymVal.hasLoans])
      (fun K ℓ₁ ty₁ heq => by
        cases K with
        | hole => cases heq
        | borrowMut _ K' => simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq; exact cm_hasLoans_false_ne_plug_loanMut hv_nl K' heq.2
        | _ => simp [SymValCtx.plug] at heq) ⟨sh, ty₀, hr_m1⟩
  have hbm_back : ∀ ℓ₀, Ω'.containsBorrowMut ℓ₀ → Ω.containsBorrowMut ℓ₀ := fun ℓ₀ hc => by
    have hp_bm : ∀ C : SymValCtx, (C.plug (.bot (.ref .erased ty .Mut))).containsBorrowMut ℓ₀ = true →
        (C.plug (.borrowMut ℓ v_in)).containsBorrowMut ℓ₀ = true := fun C h => by
      induction C with
      | hole => simp [SymVal.containsBorrowMut] at h
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, SymVal.containsBorrowMut] using ih h
      | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
        simp only [SymValCtx.plug, SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, true_and, Subtype.exists,
          List.mem_append, List.mem_cons] at h ⊢
        rcases h with ⟨f, ha | rfl | hb, hf⟩
        · exact ⟨f, Or.inl ha, hf⟩
        · exact ⟨_, Or.inr (Or.inl rfl), ih hf⟩
        · exact ⟨f, Or.inr (Or.inr hb), hf⟩
    exact hbot_sub_all hp_bm (fun B hB hc => by
      obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc; obtain ⟨B₀, hB₀, he₀⟩ := hsub_ent' B hB e he
      exact ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he₀, hce⟩⟩) hc
  have hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob wit.L :=
    hinj.mono (fun ℓ₀ ty₀ hs => by simpa [SymState.getStaticLoan?, hstat₁, hstat_eq'] using hs)
      (fun ℓ₀ hr => by
        rcases hr with h1 | ⟨e, he, hel, hst⟩ | h3 | ⟨hm, hbm⟩
        · exact Or.inl (hsh_back ℓ₀ h1)
        · exact Or.inr (Or.inl ⟨e, he, hel, by simpa [SymState.getStaticLoan?, hstat₁, hstat_eq'] using hst⟩)
        · exact Or.inr (Or.inr (Or.inl (hm_back ℓ₀ h3)))
        · exact Or.inr (Or.inr (Or.inr ⟨hm, hbm_back ℓ₀ hbm⟩)))
      (fun ℓ₀ hn => by
        rcases hn with h1 | h3 | ⟨hm, hbm⟩
        · exact Or.inl (hsh_back ℓ₀ h1)
        · exact Or.inr (Or.inl (hm_back ℓ₀ h3))
        · exact Or.inr (Or.inr ⟨hm, hbm_back ℓ₀ hbm⟩))
      (fun ℓ₀ ⟨_, hst⟩ => ⟨_, by simpa [SymState.getStaticLoan?, hstat₁, hstat_eq'] using hst⟩)
      (fun ℓ₀ ⟨B, hB, sn, hs⟩ => let ⟨B₀, hB₀, he₀⟩ := hsub_ent' B hB _ hs; ⟨B₀, hB₀, sn, he₀⟩)
  let F_abs' : AbsId → List AbsEntryFrac := fun bid => if bid == aid then dagEndDropAt idx (wit.F_abs aid) else wit.F_abs bid
  let F_abs_free' : AbsId → List AbsEntryFrac := fun bid => if bid == aid then dagEndDropAt idx (wit.F_abs_free aid) else wit.F_abs_free bid
  let bag' := cs_callShrWandsBag_spliceAbsEntry wit.callShrBag aid idx 0 none
  have hbag_canc : bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym := by
    funext ℓ_r; exact cs_callShrWandsBag_spliceAbsEntry_cancelled wit.callShrBag aid idx 0 none ℓ_r
  have hA₁ : Ω₁.findAbs? aid = some A := by simpa [SymState.findAbs?, habs₁] using hA
  have huniq₁ : Ω₁.UniqueAbsAt aid := habs₁ ▸ huniq
  have hbot_frac_0 : ∀ ownsS L_m ℓ_p, valShrFracSum ownsS L_m BorShrFracMap.empty ℓ_p (.bot (.ref .erased ty .Mut)) = 0 :=
    fun _ _ _ => by rw [valShrFracSum.eq_def]
  have hbot_res_0 : ∀ ownsS L_m ℓ_p, valResFracSum ownsS L_m BorShrFracMap.empty ℓ_p (.bot (.ref .erased ty .Mut)) = 0 :=
    fun _ _ _ => by rw [valResFracSum.eq_def]
  have hbot_sb_0 : ∀ ownsS L_m ℓ_p, valSymBShrFracSum ownsS wit.Γ_symB L_m ℓ_p (.bot (.ref .erased ty .Mut)) = 0 :=
    fun _ _ _ => by rw [valSymBShrFracSum.eq_def]
  have hvin_frac_0 : ∀ ownsS L_m F_m ℓ_p, valShrFracSum ownsS L_m F_m ℓ_p v_in = 0 := by
    intro ownsS L_m F_m ℓ_p
    have h0 : ∀ v : SymVal, v.isPlain = true → ∀ F₀, valShrFracSum ownsS L_m F₀ ℓ_p v = 0 := by
      intro v hv; induction v using SymVal.ind with
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => intro _; rw [valShrFracSum.eq_def]
      | symB _ _ | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
        simp [SymVal.isPlain] at hv
      | box _ ih => intro F₀; rw [valShrFracSum.eq_def]; exact ih (by simpa [SymVal.isPlain] using hv) F₀.atInner
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        intro F₀; rw [SymVal.isPlain, List.all_eq_true, List.mem_attach] at hv
        have hlist : ∀ (k : Nat) (gs : List SymVal), (∀ g ∈ gs, ∀ F', valShrFracSum ownsS L_m F' ℓ_p g = 0) →
            valShrFracSumList ownsS L_m F₀ ℓ_p k gs = 0 := fun k gs hgs => by
          induction gs generalizing k with | nil => rw [valShrFracSumList.eq_def] | cons g gs ihg =>
            rw [valShrFracSumList.eq_def]; rw [hgs g (.head _), ihg (k + 1) (fun z hz => hgs z (.tail _ hz)), Rat.zero_add]
        rw [valShrFracSum.eq_def]; exact hlist 0 fs fun f hf => ih f hf (hv ⟨f, hf⟩ rfl)
    exact h0 v_in hplain F_m
  have hvin_res_0 : ∀ ownsS L_m F_m ℓ_p, valResFracSum ownsS L_m F_m ℓ_p v_in = 0 := by
    intro ownsS L_m F_m ℓ_p
    have h0 : ∀ v : SymVal, v.isPlain = true → ∀ F₀, valResFracSum ownsS L_m F₀ ℓ_p v = 0 := by
      intro v hv; induction v using SymVal.ind with
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => intro _; rw [valResFracSum.eq_def]
      | symB _ _ | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
        simp [SymVal.isPlain] at hv
      | box _ ih => intro F₀; rw [valResFracSum.eq_def]; exact ih (by simpa [SymVal.isPlain] using hv) F₀.atInner
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        intro F₀; rw [SymVal.isPlain, List.all_eq_true, List.mem_attach] at hv
        have hlist : ∀ (k : Nat) (gs : List SymVal), (∀ g ∈ gs, ∀ F', valResFracSum ownsS L_m F' ℓ_p g = 0) →
            valResFracSumList ownsS L_m F₀ ℓ_p k gs = 0 := fun k gs hgs => by
          induction gs generalizing k with | nil => rw [valResFracSumList.eq_def] | cons g gs ihg =>
            rw [valResFracSumList.eq_def]; rw [hgs g (.head _), ihg (k + 1) (fun z hz => hgs z (.tail _ hz)), Rat.zero_add]
        rw [valResFracSum.eq_def]; exact hlist 0 fs fun f hf => ih f hf (hv ⟨f, hf⟩ rfl)
    exact h0 v_in hplain F_m
  have hvin_sb_0 : ∀ ownsS L_m ℓ_p, valSymBShrFracSum ownsS wit.Γ_symB L_m ℓ_p v_in = 0 := by
    intro ownsS L_m ℓ_p
    have h0 : ∀ v : SymVal, v.isPlain = true → valSymBShrFracSum ownsS wit.Γ_symB L_m ℓ_p v = 0 := by
      intro v hv; induction v using SymVal.ind with
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => rw [valSymBShrFracSum.eq_def]
      | symB _ _ | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
        simp [SymVal.isPlain] at hv
      | box _ ih => rw [valSymBShrFracSum.eq_def]; exact ih (by simpa [SymVal.isPlain] using hv)
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        rw [SymVal.isPlain, List.all_eq_true, List.mem_attach] at hv
        have hlist : ∀ gs : List SymVal, (∀ g ∈ gs, valSymBShrFracSum ownsS wit.Γ_symB L_m ℓ_p g = 0) →
            valSymBShrFracSumList ownsS wit.Γ_symB L_m ℓ_p gs = 0 := fun gs hgs => by
          induction gs with | nil => rw [valSymBShrFracSumList.eq_def] | cons g gs ihg =>
            rw [valSymBShrFracSumList.eq_def]; rw [hgs g (.head _), ihg (fun z hz => hgs z (.tail _ hz)), Rat.zero_add]
        rw [valSymBShrFracSum.eq_def]; exact hlist fs fun f hf => ih f hf (hv ⟨f, hf⟩ rfl)
    exact h0 v_in hplain
  have hsb_bot_plug : ∀ (ownsS : LLBC.Loan → Bool) (L_m : LLBC.Loan → LLBC.Loan) (C : SymValCtx) (ℓ_p : LLBC.Loan),
      valSymBShrFracSum ownsS wit.Γ_symB L_m ℓ_p (C.plug (.borrowMut ℓ v_in)) =
        valSymBShrFracSum ownsS wit.Γ_symB L_m ℓ_p (C.plug (.bot (.ref .erased ty .Mut))) := fun ownsS L_m C ℓ_p => by
    have hs1 : valSymBShrFracSum ownsS wit.Γ_symB L_m ℓ_p (.borrowMut ℓ v_in) = 0 := by
      rw [valSymBShrFracSum.eq_def]; exact hvin_sb_0 ownsS L_m ℓ_p
    have hs2 : valSymBShrFracSum ownsS wit.Γ_symB L_m ℓ_p (.bot (.ref .erased ty .Mut)) = 0 := by rw [valSymBShrFracSum.eq_def]
    induction C with
    | hole => rw [SymValCtx.plug, SymValCtx.plug, hs1, hs2]
    | box _ ih | borrowMut _ _ ih =>
      simp only [SymValCtx.plug]; first | rw [valSymBShrFracSum.eq_def (v := .box _), valSymBShrFracSum.eq_def (v := .box _)] | rw [valSymBShrFracSum.eq_def (v := .borrowMut _ _), valSymBShrFracSum.eq_def (v := .borrowMut _ _)]; exact ih
    | loanShr _ _ ih => simp only [SymValCtx.plug]; rw [valSymBShrFracSum.eq_def (v := .loanShr _ _), valSymBShrFracSum.eq_def (v := .loanShr _ _)]; dsimp only; split; rfl; exact ih
    | tuple pre C_i post ih | variant _ _ _ pre C_i post ih | array _ pre C_i post ih | slice _ pre C_i post ih =>
      have hls : ∀ gs : List SymVal, valSymBShrFracSumList ownsS wit.Γ_symB L_m ℓ_p (gs ++ C_i.plug (.borrowMut ℓ v_in) :: post) =
          valSymBShrFracSumList ownsS wit.Γ_symB L_m ℓ_p (gs ++ C_i.plug (.bot (.ref .erased ty .Mut)) :: post) := fun gs => by
        induction gs with | nil => simp only [List.nil_append]; rw [valSymBShrFracSumList.eq_2, valSymBShrFracSumList.eq_2, ih]
        | cons g gs ihg => simp only [List.cons_append]; rw [valSymBShrFracSumList.eq_2, valSymBShrFracSumList.eq_2, ihg]
      simp only [SymValCtx.plug]
      first | rw [valSymBShrFracSum.eq_def (v := .tuple _), valSymBShrFracSum.eq_def (v := .tuple _)]
            | rw [valSymBShrFracSum.eq_def (v := .variant _ _ _ _), valSymBShrFracSum.eq_def (v := .variant _ _ _ _)]
            | rw [valSymBShrFracSum.eq_def (v := .array _ _), valSymBShrFracSum.eq_def (v := .array _ _)]
            | rw [valSymBShrFracSum.eq_def (v := .slice _ _), valSymBShrFracSum.eq_def (v := .slice _ _)]
      exact hls pre
  have hbm_shr_eq : ∀ (ownsS : LLBC.Loan → Bool) (L_m : LLBC.Loan → LLBC.Loan) F_m ℓ_p,
      valShrFracSum ownsS L_m F_m ℓ_p (.borrowMut ℓ v_in) = 0 := fun ownsS L_m F_m ℓ_p => by
    rw [valShrFracSum.eq_def]; exact hvin_frac_0 ownsS L_m F_m.atInner ℓ_p
  have hbm_res_eq : ∀ (ownsS : LLBC.Loan → Bool) (L_m : LLBC.Loan → LLBC.Loan) F_m ℓ_p,
      valResFracSum ownsS L_m F_m ℓ_p (.borrowMut ℓ v_in) = 0 := fun ownsS L_m F_m ℓ_p => by
    rw [valResFracSum.eq_def]; exact hvin_res_0 ownsS L_m F_m.atInner ℓ_p
  have hlen_f : (wit.F_abs A.id).length = A.entries.length := (hfAbsF.2.2.1 A hA_mem).2.1
  have hlen_g : (wit.F_abs_free A.id).length = A.entries.length := (hfAbsF.2.2.1 A hA_mem).2.2.1
  have hfilt_F : ∀ ℓ_p ownsS L_m,
      absEntriesShrFracSum ownsS L_m (pre ++ suf) (dagEndDropAt idx (wit.F_abs aid)) ℓ_p =
        absEntriesShrFracSum ownsS L_m A.entries (wit.F_abs A.id) ℓ_p := fun ℓ_p ownsS L_m => by
    rw [hes]; subst hidx; rw [hAid]
    have hzp := dagEnd_zip_filter_dropAt_of_false (fun e => match e with | .borrowShr _ _ => true | _ => false)
      pre suf (.loanMut ℓ ty) (wit.F_abs aid) (by rw [← hAid, ← hes, hlen_f]) rfl
    -- Both `absEntriesShrFracSum` and `absEntriesSymBShrFracSum` only sum over `.borrowShr` and `.borrowMut`/`.loanShr` —
    -- note `.loanMut` contributes `0` in all entry frac sums!
    have hl_zero : ∀ (gs : List (AbsProjEntry × AbsEntryFrac)),
        (∀ p ∈ gs, match p.1 with | .loanMut _ _ => True | _ => False) → True := fun _ _ => trivial
    have hdrop_eq : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac) (k : Nat) (e_rm : AbsProjEntry)
        (pre' suf' : List AbsProjEntry), es = pre' ++ [e_rm] ++ suf' → pre'.length = k → es.length = fs.length →
        (∃ ℓ' ty', e_rm = .loanMut ℓ' ty') →
        absEntriesShrFracSum ownsS L_m (pre' ++ suf') (dagEndDropAt k fs) ℓ_p =
          absEntriesShrFracSum ownsS L_m es fs ℓ_p := by
      intro es fs k e_rm pre' suf' he hpk hlen ⟨_, _, rfl⟩
      subst he hpk
      have hlen1 : pre'.length ≤ fs.length := by rw [← hlen]; simp
      have htk : (fs.take pre'.length).length = pre'.length := List.length_take_of_le hlen1
      have hdp : (fs.drop pre'.length).length = 1 + suf'.length := by rw [List.length_drop, ← hlen]; simp; omega
      cases hd : fs.drop pre'.length with
      | nil => rw [hd] at hdp; cases hdp
      | cons f_m fss =>
        have hf_eq : fs = fs.take pre'.length ++ (f_m :: fss) := by rw [← hd, List.take_append_drop]
        have hf_drop : dagEndDropAt pre'.length fs = fs.take pre'.length ++ fss := by
          dsimp only [dagEndDropAt]; rw [show fs.drop (pre'.length + 1) = (fs.drop pre'.length).drop 1 by simp [List.drop_drop], hd]; rfl
        have hlen_s : suf'.length = fss.length := by rw [← hlen] at hf_eq; have := congrArg List.length hf_eq; simp [htk] at this; omega
        rw [hf_drop]; conv => rhs; rw [List.append_assoc, hf_eq]
        rw [absEntriesShrFracSum_append _ _ htk.symm, absEntriesShrFracSum_append _ _ htk.symm]
        congr 1
        rw [absEntriesShrFracSum_cons]; simp [absEntryShrFracVal]
    exact hdrop_eq A.entries (wit.F_abs aid) pre.length (.loanMut ℓ ty) pre suf (by rw [hes]) rfl (hAid ▸ hlen_f.symm) ⟨ℓ, ty, rfl⟩
  have hfilt_absSymB : ∀ ℓ_p ownsS L_m,
      absEntriesSymBShrFracSum ownsS wit.Γ_symB L_m (pre ++ suf) (dagEndDropAt idx (wit.F_abs aid)) ℓ_p =
        absEntriesSymBShrFracSum ownsS wit.Γ_symB L_m A.entries (wit.F_abs A.id) ℓ_p := fun ℓ_p ownsS L_m => by
    subst hidx; rw [hAid]
    have hlen_f' : (pre ++ [.loanMut ℓ ty] ++ suf).length = (wit.F_abs aid).length := by rw [← hes, ← hAid, hlen_f]
    have hlen1 : pre.length ≤ (wit.F_abs aid).length := by rw [← hlen_f']; simp
    have htk : ((wit.F_abs aid).take pre.length).length = pre.length := List.length_take_of_le hlen1
    have hdp : ((wit.F_abs aid).drop pre.length).length = 1 + suf.length := by rw [List.length_drop, ← hlen_f']; simp; omega
    cases hd : (wit.F_abs aid).drop pre.length with
    | nil => rw [hd] at hdp; cases hdp
    | cons f_m fss =>
      have hf_eq : wit.F_abs aid = (wit.F_abs aid).take pre.length ++ (f_m :: fss) := by rw [← hd, List.take_append_drop]
      have hf_drop : dagEndDropAt pre.length (wit.F_abs aid) = (wit.F_abs aid).take pre.length ++ fss := by
        dsimp only [dagEndDropAt]; rw [show (wit.F_abs aid).drop (pre.length + 1) = ((wit.F_abs aid).drop pre.length).drop 1 by simp [List.drop_drop], hd]; rfl
      rw [hf_drop]; conv => rhs; rw [hes, List.append_assoc, hf_eq]
      rw [absEntriesSymBShrFracSum_append _ _ htk.symm, absEntriesSymBShrFracSum_append _ _ htk.symm]
      congr 1; rw [absEntriesSymBShrFracSum_cons]; simp [absEntrySymBShrFracVal]
  have habs_proj_eq : ∀ L_m ℓ_p,
      absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L_m ℓ_p A'.entries =
        absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L_m ℓ_p A.entries := fun L_m ℓ_p => by
    dsimp only [A']; rw [hes]
    unfold absProjBorrowsShrFracSum
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; grind
  have habs_phys_eq : ∀ ownsS L_m ℓ_p,
      (Ω'.abs.map fun B => absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L_m ℓ_p B.entries +
          absEntriesSymBShrFracSum ownsS wit.Γ_symB L_m B.entries (F_abs' B.id) ℓ_p +
          absEntriesShrFracSum ownsS L_m B.entries (F_abs' B.id) ℓ_p).sum =
        (Ω.abs.map fun B => absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L_m ℓ_p B.entries +
          absEntriesSymBShrFracSum ownsS wit.Γ_symB L_m B.entries (wit.F_abs B.id) ℓ_p +
          absEntriesShrFracSum ownsS L_m B.entries (wit.F_abs B.id) ℓ_p).sum := fun ownsS L_m ℓ_p => by
    rw [hupd_abs_map, ← habs₁, List.map_map]
    congr 1; apply List.map_congr_left; intro B hB; dsimp only [Function.comp_def]
    by_cases hid : B.id = aid
    · have hBA := huniq.eq_of_findAbs? hA hB hid; subst hBA
      simp only [beq_iff_eq.mpr hid, ↓reduceIte, A', F_abs']
      rw [habs_proj_eq L_m ℓ_p, hfilt_absSymB ℓ_p ownsS L_m, hfilt_F ℓ_p ownsS L_m]
    · simp [beq_false_of_ne hid, F_abs']
  have hstate_phys_eq : ∀ ℓ_p,
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω' wit.Γ_symB wit.L F_loc' F_anon' F_abs' ℓ_p wit.complSyms =
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := fun ℓ_p => by
    have h1 := cb_stateShrFracSumPhys_write_bot wit.S.ownsSnapFn wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs wit.complSyms
      hbor hns_b hupd₁ (fun C _ ℓ' => hsb_bot_plug wit.S.ownsSnapFn wit.L C ℓ') ℓ_p
    dsimp only at h1; rw [hbm_shr_eq, Rat.add_zero] at h1
    have h2 : stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω₁ wit.Γ_symB wit.L F_loc' F_anon' wit.F_abs ℓ_p wit.complSyms =
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω₁ wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := by
      have hm := cs_stateShrFracSumPhys_write_hole wit.S.ownsSnapFn wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs wit.complSyms
        .empty hbor hns_b hupd₁ ℓ_p
      dsimp only at hm; rw [← hF_loc_eq, ← hF_anon_eq, hbot_frac_0, hbm_shr_eq, Rat.add_zero, Rat.add_zero] at hm
      exact hm.symm
    have h3 : stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω' wit.Γ_symB wit.L F_loc' F_anon' F_abs' ℓ_p wit.complSyms =
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω₁ wit.Γ_symB wit.L F_loc' F_anon' wit.F_abs ℓ_p wit.complSyms := by
      unfold stateShrFracSumPhys; rw [hloc_eq', han_eq', habs_phys_eq wit.S.ownsSnapFn wit.L ℓ_p, habs₁]
    rw [h3, h2, ← h1]
  have hstate_sym_eq : ∀ ℓ_r,
      stateShrFracSumSym (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) sc.env.krate Ω' wit.Γ_symB F_loc' F_anon' F_abs' ℓ_r wit.complSyms =
        stateShrFracSumSym (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms := fun ℓ_r => by
    unfold stateShrFracSumSym stateShrFracSumPhys
    have h1 := cs_stateShrFracSumPhys_write_hole (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) wit.Γ_symB id wit.F_loc wit.F_anon wit.F_abs wit.complSyms
      .empty hbor hns_b hupd₁ ℓ_r
    dsimp only at h1; rw [← hF_loc_eq, ← hF_anon_eq, hbot_frac_0, hbm_shr_eq, Rat.add_zero, Rat.add_zero] at h1
    have h2 : stateShrFracSumPhys (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) sc.env.krate Ω₁ wit.Γ_symB id wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms =
        stateShrFracSumPhys (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) sc.env.krate Ω wit.Γ_symB id wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms := by
      have hm := cb_stateShrFracSumPhys_write_bot (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) wit.Γ_symB id wit.F_loc wit.F_anon wit.F_abs wit.complSyms
        hbor hns_b hupd₁ (fun C _ ℓ' => hsb_bot_plug (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) id C ℓ') ℓ_r
      dsimp only at hm; rw [hbm_shr_eq, Rat.add_zero] at hm; exact hm.symm
    have h3 : stateShrFracSumPhys (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) sc.env.krate Ω' wit.Γ_symB id F_loc' F_anon' F_abs' ℓ_r wit.complSyms =
        stateShrFracSumPhys (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) sc.env.krate Ω₁ wit.Γ_symB id F_loc' F_anon' wit.F_abs ℓ_r wit.complSyms := by
      unfold stateShrFracSumPhys; rw [hloc_eq', han_eq', habs_phys_eq (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) id ℓ_r, habs₁]
    rw [h3, h1, h2]
  have hstate_res_eq : ∀ ℓ_p,
      stateResOnlyFracSum (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) Ω' id F_loc' F_anon' F_abs' ℓ_p =
        stateResOnlyFracSum (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) Ω id wit.F_loc wit.F_anon wit.F_abs ℓ_p := fun ℓ_p => by
    have h1 := cs_stateResOnlyFracSum_write_hole (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) id wit.F_loc wit.F_anon wit.F_abs
      .empty hbor hns_b hupd₁ ℓ_p
    dsimp only at h1; rw [← hF_loc_eq, ← hF_anon_eq, hbot_res_0, hbm_res_eq, Rat.add_zero, Rat.add_zero] at h1
    have h3 : stateResOnlyFracSum (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) Ω' id F_loc' F_anon' F_abs' ℓ_p =
        stateResOnlyFracSum (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) Ω₁ id F_loc' F_anon' wit.F_abs ℓ_p := by
      unfold stateResOnlyFracSum; rw [hloc_eq', han_eq']
      congr 1; congr 1
      rw [hupd_abs_map, ← habs₁, List.map_map]; congr 1; apply List.map_congr_left; intro B hB; dsimp only [Function.comp_def]
      by_cases hid : B.id = aid
      · have hBA := huniq.eq_of_findAbs? hA hB hid; subst hBA
        simp only [beq_iff_eq.mpr hid, ↓reduceIte, A']
        dsimp only [absResEntriesFracSum]
        -- Neither `pre ++ [.loanMut ℓ ty] ++ suf` nor `pre ++ suf` changes `.borrowRes` (in fact `.borrowRes` never appears in `abs`)
        rw [hes]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, absEntryResFracVal]; grind
      · simp [beq_false_of_ne hid]
    rw [h3, h1]
  have hhost_pres : ∀ e ∈ wit.ledger.entries, ∃ h : SymHole, h.read? Ω' = some (.loanShr e.ℓ_root e.snap) := fun e _ => by
    obtain ⟨h₀, hr₀⟩ := e.hosted
    rcases cm_holeAdapt_read?_gen hbor hupd₁ h₀ (.loanShr e.ℓ_root e.snap) hr₀ with ⟨hr₁, _⟩ | ⟨_, _, _, hr₁⟩ | ⟨Ct, _, hbad⟩
    · refine ⟨cbHoleAdapt (.bot (.ref .erased ty .Mut)) h_bor h₀, ?_⟩
      cases cbHoleAdapt (.bot (.ref .erased ty .Mut)) h_bor h₀ <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_eq', han_eq'] using hr₁
    · refine ⟨h₀, ?_⟩
      cases h₀ <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_eq', han_eq'] using (by rw [← SymValCtx.plug_comp]; exact hr₁)
    · exfalso; cases Ct with | hole => cases hbad | borrowMut _ C' =>
        simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hbad; rcases hbad with ⟨_, rfl⟩
        have hc := (mem_shrLoansInVal_iff e.ℓ_root _).mp ((mem_shrLoansInVal_plug C' (.loanShr e.ℓ_root e.snap) e.ℓ_root).mpr (Or.inr (by simp [shrLoansInVal])))
        rw [hv_cl e.ℓ_root] at hc; cases hc
      | _ => simp [SymValCtx.plug] at hbad
  have hmap_shr_abs : ∀ {B₀ : RegionAbs} {ℓ₀ : LLBC.Loan} {sn₀ : SymVal},
      B₀ ∈ Ω.abs → .loanShr ℓ₀ sn₀ ∈ B₀.entries →
      ∃ B' ∈ Ω'.abs, B'.id = B₀.id ∧ .loanShr ℓ₀ sn₀ ∈ B'.entries := fun {B₀ _ _} hB₀ hsn => by
    by_cases hid : B₀.id = aid
    · have hBA := huniq.eq_of_findAbs? hA hB₀ hid; subst hBA
      rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at hsn
      refine ⟨A', hupd_eq ▸ List.mem_map.mpr ⟨A, habs₁ ▸ hB₀, by simp [A', hAid]⟩, hAid, ?_⟩
      dsimp only [A']; rcases hsn with (h1 | hc) | h2
      · exact List.mem_append_left _ h1
      · cases hc
      · exact List.mem_append_right _ h2
    · exact ⟨B₀, hupd_abs_map ▸ List.mem_map.mpr ⟨B₀, habs₁ ▸ hB₀, by simp [beq_false_of_ne hid]⟩, rfl, hsn⟩
  have hshadow_pres : ∀ e ∈ wit.ledger.entries,
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω' wit.Γ_symB wit.L F_loc' F_anon' F_abs' e.ℓ_root e.ℓ_phys wit.complSyms := fun e _ => by
    have hno_bs_vin : ¬ symValContainsBorrowShrLeaf e.ℓ_root (.borrowMut ℓ v_in) := by
      intro h; rcases symValContainsBorrowShrLeaf_iff_exists_ty.mp h with ⟨ty_b, ht⟩
      cases ht with | borrowMut ht' =>
        have h0 : ∀ {w : SymVal} {ty₀ : SymTy}, symValContainsBorrowShrTy e.ℓ_root ty₀ w → w.containsBorrowShr e.ℓ_root = true := by
          intro w ty₀ hw; induction hw with | borrowShr => simp [SymVal.containsBorrowShr] | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsBorrowShr] using ih
          | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih => simp only [SymVal.containsBorrowShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨_, hm, ih⟩
        have h1 := SymVal.containsBorrowShrRes_of_containsBorrowShr (h0 ht')
        rw [hv_cbr e.ℓ_root] at h1; cases h1
    have hcon_sh : SymStateContainsBorrowShr Ω e.ℓ_root → SymStateContainsBorrowShr Ω' e.ℓ_root := by
      rintro (⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩ | ⟨B, hB, hce⟩)
      · rcases cntWrite?_root_replace hbor hupd₁ with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
        · by_cases hyx : y = x
          · subst hyx; rw [hx] at hy; injection hy with hy'; injection hy' with hy''; subst hy''
            exact Or.inl ⟨y, _, hloc_eq' ▸ SymState.getLocal?_setLocal_self _ _ _, cb_plug_symValContainsBorrowShrLeaf_fwd_of_ne hno_bs_vin hvy⟩
          · exact Or.inl ⟨y, vy, by simpa [SymState.getLocal?, hloc_eq'] using (by rwa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)]), hvy⟩
        · exact Or.inl ⟨y, vy, by simpa [SymState.getLocal?, hloc_eq'] using hy, hvy⟩
      · rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, _, _, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨u', vu, by simpa [SymState.getAnon?, han_eq'] using hu', hvu⟩)
        · by_cases huu : u' = u
          · subst huu; rw [hu] at hu'; injection hu' with hu''; subst hu''
            exact Or.inr (Or.inl ⟨u', _, han_eq' ▸ SymState.getAnon?_setAnon_self _ _ _, cb_plug_symValContainsBorrowShrLeaf_fwd_of_ne hno_bs_vin hvu⟩)
          · exact Or.inr (Or.inl ⟨u', vu, by simpa [SymState.getAnon?, han_eq'] using (by rwa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)]), hvu⟩)
      · by_cases hid : B.id = aid
        · have hBA := huniq.eq_of_findAbs? hA hB hid; subst hBA
          obtain ⟨ent, hent, hc_ent⟩ := List.any_eq_true.mp hce
          rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at hent
          refine Or.inr (Or.inr ⟨A', hupd_eq ▸ List.mem_map.mpr ⟨A, habs₁ ▸ hB, by simp [A', hAid]⟩, List.any_eq_true.mpr ⟨ent, ?_, hc_ent⟩⟩)
          dsimp only [A']; rcases hent with (h1 | rfl) | h2
          · exact List.mem_append_left _ h1
          · simp [AbsProjEntry.containsBorrowShr] at hc_ent
          · exact List.mem_append_right _ h2
        · exact Or.inr (Or.inr ⟨B, hupd_abs_map ▸ List.mem_map.mpr ⟨B, habs₁ ▸ hB, by simp [beq_false_of_ne hid]⟩, hce⟩)
    obtain ⟨⟨hs_loc, hs_an, hs_abs, hs_comp⟩, ⟨ha_shr, ha_res⟩⟩ := e.hshadow
    refine ⟨⟨fun y vy hy => ?_, fun u' vu hu' => ?_, fun B hB => ?_, hs_comp.imp id hcon_sh⟩,
      ⟨fun ℓ_v hne hL => (hstate_sym_eq ℓ_v ▸ ha_shr ℓ_v hne hL).imp id hcon_sh,
       fun ℓ_v hne hL => hstate_res_eq ℓ_v ▸ ha_res ℓ_v hne hL⟩⟩
    · rw [SymState.getLocal?, hloc_eq', ← SymState.getLocal?] at hy
      rcases cntWrite?_root_replace hbor hupd₁ with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
      · by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          exact (hs_loc y _ hx).imp (fun h0 => by rw [← hsb_bot_plug wit.S.ownsSnapFn wit.L h_bor.ctx e.ℓ_phys]; exact h0) hcon_sh
        · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy; exact (hs_loc y vy hy).imp id hcon_sh
      · exact (hs_loc y vy hy).imp id hcon_sh
    · rw [SymState.getAnon?, han_eq', ← SymState.getAnon?] at hu'
      rcases cntWrite?_root_replace hbor hupd₁ with ⟨_, _, _, _, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
      · exact (hs_an u' vu hu').imp id hcon_sh
      · by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          exact (hs_an u' _ hu).imp (fun h0 => by rw [← hsb_bot_plug wit.S.ownsSnapFn wit.L h_bor.ctx e.ℓ_phys]; exact h0) hcon_sh
        · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'; exact (hs_an u' vu hu').imp id hcon_sh
    · by_cases hid : B.id = aid
      · have hB_eq : B = A' := by
          rw [hupd_abs_map, List.mem_map] at hB; rcases hB with ⟨C, hC, rfl⟩
          have hCA := (habs₁ ▸ huniq).eq_of_findAbs? hA₁ hC hid; subst hCA; simp [hid, A']
        subst hB_eq
        exact (hs_abs A hA_mem).imp (fun h0 => by
          simp only [F_abs', A', hAid, beq_self_eq_true, ↓reduceIte]
          rw [habs_proj_eq wit.L e.ℓ_phys, hfilt_absSymB e.ℓ_phys wit.S.ownsSnapFn wit.L, hAid]; exact h0) hcon_sh
      · have hB0 : B ∈ Ω.abs := by
          rcases hsub_abs' B hB with hB1 | rfl
          · exact habs₁ ▸ hB1
          · exact absurd hAid hid
        exact (hs_abs B hB0).imp (fun h0 => by simp only [F_abs', beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte]; exact h0) hcon_sh
  let trLoc : ∀ e ∈ wit.ledger.entries, LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω'
      F_loc' F_anon' F_abs' wit.complSyms := fun e he =>
    { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
      place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
      F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
      hosted := hhost_pres e he, hL := e.hL, hS := e.hS
      hsum := by rw [hstate_phys_eq e.ℓ_phys]; exact e.hsum
      hshadow := hshadow_pres e he
      unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac }
  let led' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' F_loc' F_anon' F_abs' wit.complSyms :=
    { entries := wit.ledger.entries.attach.map fun p => trLoc p.1 p.2
      nodupRoot := by
        have hm : (wit.ledger.entries.attach.map fun p => trLoc p.1 p.2).map (·.ℓ_root) = wit.ledger.entries.map (·.ℓ_root) := by
          rw [List.map_map]; exact (List.map_congr_left (fun _ _ => rfl)).trans (by simp [List.map_attach_eq_pmap])
        rw [hm]; exact wit.ledger.nodupRoot
      covers := fun ℓ_r hr => by
        obtain ⟨e, he, rfl⟩ := wit.ledger.covers ℓ_r (hsh_back ℓ_r hr)
        exact ⟨trLoc e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, rfl⟩ }
  let trAbs : AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω
      wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym →
      AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω'
        F_loc' F_anon' F_abs' wit.shrReqs wit.complSyms bag'.cancelledFracSym := fun e =>
    { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, q_tot := e.q_tot
      hosted := by
        obtain ⟨B, hB, hBid, sn, hs⟩ := e.hosted
        rcases hmap_shr_abs hB hs with ⟨B', hB', hBid', hs'⟩
        exact ⟨B', hB', hBid'.trans hBid, sn, hs'⟩
      hL := e.hL, hS := e.hS
      hq_tot := fun B hB sn hm => by
        obtain ⟨B₀, hB₀, hm₀⟩ := hsub_ent' B hB (.loanShr e.ℓ_root sn) hm
        exact e.hq_tot B₀ hB₀ sn hm₀
      hscaledQtot := e.hscaledQtot
      hsum := by rw [hbag_canc, hstate_sym_eq e.ℓ_root]; exact e.hsum }
  let absLed' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω'
      F_loc' F_anon' F_abs' wit.shrReqs wit.complSyms bag'.cancelledFracSym :=
    { entries := wit.absLedger.entries.map trAbs
      nodupRoot := by rw [List.map_map]; exact wit.absLedger.nodupRoot
      covers := fun ℓ_r ⟨B, hB, sn, hs⟩ => by
        obtain ⟨B₀, hB₀, hm₀⟩ := hsub_ent' B hB (.loanShr ℓ_r sn) hs
        obtain ⟨e, he, rfl⟩ := wit.absLedger.covers ℓ_r ⟨B₀, hB₀, sn, hm₀⟩
        exact ⟨trAbs e, List.mem_map_of_mem he, rfl⟩ }
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by simpa [crateStaticView_getStaticLoan?, SymState.getStaticLoan?, hstat₁, hstat_eq'] using wit.statRes.inView x hx
      covers := fun ℓ' ty' hst => wit.statRes.covers ℓ' ty' (by simpa [crateStaticView_getStaticLoan?, SymState.getStaticLoan?, hstat₁, hstat_eq'] using hst) }
  obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
    (fun ℓ' ty' hst _ => by simpa [SymState.getStaticLoan?, hstat₁, hstat_eq'] using hst)
    (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => e.hstat)
  have hlocCov' : wit.localShrSide.Covers led' (some bag'.addrPins) :=
    ⟨fun e' he' => by
      simp only [led', List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
      rcases he' with ⟨e, he, rfl⟩; obtain ⟨s, hs, h1⟩ := hlocCov.1 e he; exact ⟨s, hs, h1⟩, hlocCov.2⟩
  have hqret' : ∀ e' ∈ led'.entries, e'.q_ret.isSome = true := fun e' he' => by
    simp only [led', List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
    rcases he' with ⟨e, he, rfl⟩; exact hqret e he
  have hsnap_map : led'.entries.map (·.snap) = wit.ledger.entries.map (·.snap) := by
    rw [List.map_map]; exact (List.map_congr_left (fun _ _ => rfl)).trans (by simp [List.map_attach_eq_pmap])
  have habs_tup : (absLed'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) =
      (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) := by
    rw [List.map_map]; rfl
  have hfAbsF' : CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag' := by
    have hf₁ : CallShrWandsBag.fAbsFreeCoherent Ω₁ wit.F_abs wit.F_abs_free wit.callShrBag := by
      rcases hfAbsF with ⟨hpk, hrel, habs_free, hwl⟩
      exact ⟨fun w hw p hp hnc => let ⟨B, hB, hr⟩ := hpk w hw p hp hnc; ⟨B, habs₁ ▸ hB, hr⟩,
        ⟨hrel.1, fun r hr => ⟨fun hc => (hrel.2 r hr).1 ((mem_allLoans_iff_containsLoan Ω r.ℓ_root).mp
          (hbot_sub.2.2.2.2.2.2.1 r.ℓ_root ((mem_allLoans_iff_containsLoan Ω₁ r.ℓ_root).mpr hc))), (hrel.2 r hr).2⟩⟩,
        fun B hB => habs_free B (habs₁ ▸ hB), habs₁ ▸ hwl⟩
    simpa only [hidx] using cs_callShrWandsBag_dropLoanMut_fAbsFree wit.callShrBag hA₁ (habs₁ ▸ huniq) hes hf₁
  have hbagRet' : ∀ w ∈ bag'.wands, ∀ p ∈ w.retCollected, (wit.S.get? (wit.L p.1)).isSome = true := fun w hw p hp => by
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw; exact wit.callShrBagRetPinned w₀ hw₀ p hp
  have hbagParked' : ∀ w ∈ bag'.wands, ∀ p ∈ w.parkedIn, (wit.S.get? (wit.L p.ℓ_in)).isSome = true := fun w hw p hp => by
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    have hl_eq : (if !p₀.isCancelled && (p₀.aid == aid) && (idx < p₀.idx) then { p₀ with idx := p₀.idx + 0 - 1 } else p₀).ℓ_in = p₀.ℓ_in := by
      split <;> rfl
    rw [hl_eq]; exact wit.callShrBagParkedPinned w₀ hw₀ p₀ hp₀
  have hne_ps : ∀ p ∈ (pre ++ suf).flatMap absInKeysOfEntry, p.1 ≠ .loan ℓ := by
    intro p hp heq; simp only [List.mem_flatMap] at hp; rcases hp with ⟨e, he, hpe⟩
    have hlo : ∃ ty', e = .loanMut ℓ ty' := by
      cases e with
      | loanMut ℓ' ty' => simp [absInKeysOfEntry] at hpe; subst hpe; exact ⟨ty', heq ▸ rfl⟩
      | projLoans _ _ _ => simp [absInKeysOfEntry] at hpe; rcases hpe with ⟨_, _, _, rfl⟩; cases heq
      | _ => simp [absInKeysOfEntry] at hpe
    obtain ⟨ty', rfl⟩ := hlo
    have hcnt : (mutLoansInAbs A).count ℓ ≤ Ω.allLoanDefs.count ℓ := by
      rw [count_allLoanDefs_eq]
      obtain ⟨pre_a, suf_a, hsp_a⟩ := List.append_of_mem hA_mem
      rw [hsp_a, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_append, List.count_cons]; omega
    have h2 : 2 ≤ (mutLoansInAbs A).count ℓ := by
      simp only [mutLoansInAbs, hes, List.flatMap_append, List.flatMap_cons, mutLoansInAbsEntry, List.count_append, List.count_cons]
      have hm : ℓ ∈ (pre ++ suf).flatMap mutLoansInAbsEntry := by
        simp only [List.mem_flatMap]; exact ⟨.loanMut ℓ ty', he, by simp [mutLoansInAbsEntry]⟩
      have hc := List.count_pos_iff.mpr hm
      rw [List.flatMap_append, List.count_append] at hc; omega
    have h1 := (uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ; omega
  let wit' : CharonStateWit sc γt Ω' (env_exec.partialApplyKey aid (.loan ℓ) ty a_l1) :=
    { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB, S := wit.S
      anonTy? := wit.anonTy?, anonApp? := wit.anonApp?, F_loc := F_loc', F_anon := F_anon'
      F_abs := F_abs', complSyms := wit.complSyms, llbcLoc := llbcLoc', llbcAnon := llbcAnon'
      slotRes := wit.slotRes, U := wit.U, ectx := wit.ectx, edges := wit.edges
      shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?
      ledger := led', callShrBag := bag'
      callShrBagRetPinned := hbagRet', callShrBagParkedPinned := hbagParked', callShrSubpinsPinned := wit.callShrSubpinsPinned
      absLedger := absLed', statRes := statRes', dynStatRes := dynStatRes'
      extShrRetired := wit.extShrRetired, localShrSide := wit.localShrSide, absShrSide := wit.absShrSide
      placePin := wit.placePin, slotResWit := wit.slotResWit, Γ_symB_free := wit.Γ_symB_free
      F_abs_free := F_abs_free', extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
  iintro Hpay #Hsglob Hloc1 Han1 Hpoly1 HanonMut1 #Hbdp1 Hdag HshrDag Hbag Hled HabsLed Hstat Hdyn_res Hcomp #Hlb Hret
  iapply (CharonStateInterp_intro wit'); unfold CharonStateInterpBody; dsimp only [wit']
  isplitr; · ipureintro; exact hwf'
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr
  · ipureintro
    exact ⟨by simp [SymExecEnv.partialApplyKey]; exact hwire', hsnap_map ▸ hpin', huns', hsbLeaf',
      hqret', hlocCov', habs_tup ▸ habsCov, hsymBF, hfAbsF', hextPin⟩
  isplitr; · exact Hsglob
  isplitl [Hloc1]; · rw [OwnLocalSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' (by rw [hloc_eq'])]; exact Hloc1
  isplitl [Han1]; · rw [OwnAnonSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon' (by rw [han_eq'])]; exact Han1
  isplitl [Hpoly1]; · rw [OwnAnonPolyVals_absPerm sc.env γt wit.anonTy? wit.anonApp? llbcAnon' (by rw [han_eq'])]; exact Hpoly1
  isplitl [HanonMut1]
  · exact AnonMutPayloads_congr_eval sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
      wit.anonTy? (fun _ _ => rfl) (fun _ _ _ _ => .rfl) (fun _ _ _ => hev_congr')
      (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl) han_eq'.symm wit.anonApp? llbcAnon' $$ HanonMut1
  isplitr; · exact os_boxDerefPtrCoherence_congr_loc_an sc.env fr sc.localPty? llbcLoc' llbcAnon' hloc_eq'.symm han_eq'.symm $$ Hbdp1
  isplitl [Hdag Hpay]
  · have hcomp_bor : ∀ ℓ₀ τ₂ (C : SymValCtx), valLoanMutCompat ℓ₀ τ₂ (C.plug (.borrowMut ℓ v_in)) = true →
        valLoanMutCompat ℓ₀ τ₂ (C.plug (.bot (.ref .erased ty .Mut))) = true := fun ℓ₀ τ₂ C h0 => by
      induction C with
      | hole => simp [valLoanMutCompat]
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, valLoanMutCompat] using ih (by simpa [SymValCtx.plug, valLoanMutCompat] using h0)
      | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
        have hall : ∀ xs : List SymVal, valListLoanMutCompat ℓ₀ τ₂ xs = true ↔ ∀ f ∈ xs, valLoanMutCompat ℓ₀ τ₂ f = true := by
          intro xs; induction xs with | nil => simp [valListLoanMutCompat] | cons z zs ihz => simp [valListLoanMutCompat, ihz]
        simp only [SymValCtx.plug, valLoanMutCompat] at h0 ⊢; rw [hall] at h0 ⊢
        intro f hf; simp only [List.mem_append, List.mem_cons] at hf
        rcases hf with hp | rfl | hp; · exact h0 f (List.mem_append_left _ hp); · exact ih (h0 _ (by simp)); · exact h0 f (List.mem_append_right _ (.tail _ hp))
    have Hdag1 := cs_interpAbsDag_of_hole_write hbor hupd₁
      (fun σ r τ' h => hbot_sub.2.2.2.2.2.2.2.2.2.2.2.2 σ r τ' h)
      (fun ℓ₀ ty₀ h => hbot_sub.2.2.2.2.2.2.2.2.2.2.2.1 ℓ₀ ty₀ h)
      (fun ℓ₀ h => hbot_sub.2.2.2.2.2.2.1 ℓ₀ h) hcomp_bor $$ Hdag
    rw [hupd_eq]
    exact InterpAbsDag_partialApplyKey_removeLoanMut a_l1 hA₁ huniq₁ hes hidx hne_ps hrel_a $$ Hpay Hdag1
  isplitl [HshrDag]
  · ihave Hshr1 := cb_interpAbsShrDagEager_endShrBorHole habs₁ $$ HshrDag
    irevert Hshr1; unfold InterpAbsShrDagEager; iintro ⟨%⟨hnd_s, hmem_s, hfr_s⟩, Hlist⟩
    obtain ⟨pre_a, suf_a, hsp_a⟩ := List.append_of_mem (habs₁ ▸ hA_mem)
    have hne_ps_a : ∀ B ∈ pre_a ++ suf_a, B.id ≠ aid := fun B hB hid => by
      have hcnt : (pre_a ++ A :: suf_a).countP (fun X => X.id == aid) = 1 := hsp_a ▸ (habs₁ ▸ huniq)
      rw [List.countP_append, List.countP_cons, beq_iff_eq.mpr hAid] at hcnt
      have hc0 : (pre_a ++ suf_a).countP (fun X => X.id == aid) = 0 := by rw [List.countP_append]; simp only [↓reduceIte] at hcnt; omega
      have hp := List.countP_pos_iff.mpr ⟨B, hB, beq_iff_eq.mpr hid⟩; omega
    have hperm_abs : Ω'.abs.Perm (pre_a ++ A' :: suf_a) := by
      rw [hupd_abs_map, hsp_a, List.map_append, List.map_cons]
      have hm1 : pre_a.map (fun B => if B.id == aid then A' else B) = pre_a :=
        (List.map_congr_left (fun B hB => by simp [beq_false_of_ne (hne_ps_a B (List.mem_append_left _ hB))])).trans (List.map_id _)
      have hm2 : suf_a.map (fun B => if B.id == aid then A' else B) = suf_a :=
        (List.map_congr_left (fun B hB => by simp [beq_false_of_ne (hne_ps_a B (List.mem_append_right _ hB))])).trans (List.map_id _)
      rw [hm1, hm2, hAid, beq_self_eq_true]; exact .refl _
    have hfm_eq : (pre_a ++ A' :: suf_a).flatMap (fun B => wit.shrReqs B.id) = Ω₁.abs.flatMap (fun B => wit.shrReqs B.id) := by
      rw [hsp_a]; simp [List.flatMap_append, List.flatMap_cons, A']
    have hnd_s' : ((Ω'.abs.flatMap fun B => wit.shrReqs B.id).map Prod.fst).Nodup := by
      have hp_f : (Ω'.abs.flatMap fun B => wit.shrReqs B.id).Perm ((pre_a ++ A' :: suf_a).flatMap fun B => wit.shrReqs B.id) := by
        clear hmem_s hfr_s; induction hperm_abs with
        | nil => exact .nil | cons _ _ ih => simpa only [List.flatMap_cons] using ih.append_left _
        | swap _ _ _ => simpa only [List.flatMap_cons, ← List.append_assoc] using (List.perm_append_comm ..).append_right _
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      rw [hfm_eq] at hp_f; exact (hp_f.map Prod.fst).symm.nodup_iff.mp hnd_s
    have hmem_s' : ∀ B ∈ Ω'.abs, ∀ p ∈ wit.shrReqs B.id, ∃ snap, .loanShr p.1 snap ∈ B.entries := fun B hB p hp => by
      rcases hsub_abs' B hB with hB1 | rfl
      · exact hmem_s B hB1 p hp
      · obtain ⟨sn, hs⟩ := hmem_s A (habs₁ ▸ hA_mem) p hp
        obtain ⟨B', hB', _, hs'⟩ := hmap_shr_abs hA_mem hs
        have hBA' : B' = A' := (hupd_eq ▸ huniq₁).eq_of_findAbs? (by simpa [SymState.findAbs?, hupd_eq] using hB) hB' (hAid.symm ▸ (by simp [A']))
        exact ⟨sn, hBA' ▸ hs'⟩
    have hfr_s' : ∀ bid, Ω'.AbsIdFresh bid → wit.shrReqs bid = [] := fun bid hfb =>
      hfr_s bid fun ⟨B, hB, hid⟩ => hfb ⟨B, hupd_abs_map ▸ List.mem_map.mpr ⟨B, hB, by
        by_cases hc : B.id = aid; simp [hc, A', hid]; simp [beq_false_of_ne hc, hid]⟩, by
        by_cases hc : B.id = aid <;> simp [hc, A', hid]⟩
    isplitr; · ipureintro; exact ⟨hnd_s', hmem_s', hfr_s'⟩
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm_abs).2
    irevert Hlist; rw [hsp_a]; iintro Hlist
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hlist with ⟨Hsp1, Hsp2⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hsp2 with ⟨HA_e, Hsp3⟩
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hsp1]
    · iapply (BigSepL.bigSepL_mono fun {_} {B} hm => ?_) $$ Hsp1
      have hne := hne_ps_a B (List.mem_append_left _ (List.mem_of_getElem? hm))
      simp only [F_abs_free', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact .rfl
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [HA_e]
    · simp only [A', F_abs_free', hAid, beq_self_eq_true, ↓reduceIte]
      unfold OwnAbsShrEntryEager; icases HA_e with ⟨H1, H2, H3⟩
      have hlen_g' : (pre ++ [.loanMut ℓ ty] ++ suf).length = (wit.F_abs_free aid).length := by rw [← hes, ← hAid, hlen_g]
      have hz1 := dagEnd_zip_filter_dropAt_of_false AbsProjEntry.isLoanShr pre suf (.loanMut ℓ ty) (wit.F_abs_free aid) hlen_g' rfl
      have hz2 := dagEnd_zip_filter_dropAt_of_false (fun e => !e.isLoanShr) pre suf (.loanMut ℓ ty) (wit.F_abs_free aid) hlen_g' (by simp [AbsProjEntry.isLoanShr])
      isplitl [H1]; · exact H1
      isplitl [H2]; · rw [← hidx, hz1, hes]; exact H2
      · rw [← hidx, ← hz2, hes]
        have hlen1 : pre.length ≤ (wit.F_abs_free aid).length := by rw [← hlen_g']; simp
        have htk : ((wit.F_abs_free aid).take pre.length).length = pre.length := List.length_take_of_le hlen1
        have hdp : ((wit.F_abs_free aid).drop pre.length).length = 1 + suf.length := by rw [List.length_drop, ← hlen_g']; simp; omega
        cases hd : (wit.F_abs_free aid).drop pre.length with
        | nil => rw [hd] at hdp; cases hdp
        | cons g_m gss =>
          have hg_eq : wit.F_abs_free aid = (wit.F_abs_free aid).take pre.length ++ (g_m :: gss) := by rw [← hd, List.take_append_drop]
          have hg_drop : dagEndDropAt pre.length (wit.F_abs_free aid) = (wit.F_abs_free aid).take pre.length ++ gss := by
            dsimp only [dagEndDropAt]; rw [show (wit.F_abs_free aid).drop (pre.length + 1) = ((wit.F_abs_free aid).drop pre.length).drop 1 by simp [List.drop_drop], hd]; rfl
          have hes_f : (((pre ++ [.loanMut ℓ ty] ++ suf).zip (wit.F_abs_free aid)).filter (fun p => !p.1.isLoanShr)) =
              ((pre.zip ((wit.F_abs_free aid).take pre.length)).filter (fun p => !p.1.isLoanShr)) ++
                [(.loanMut ℓ ty, g_m)] ++ ((suf.zip gss).filter (fun p => !p.1.isLoanShr)) := by
            rw [List.append_assoc, hg_eq, List.zip_append htk.symm, List.zip_cons_cons, List.filter_append, List.filter_cons]
            simp [AbsProjEntry.isLoanShr, List.append_assoc]
          have hd_f : (((pre ++ suf).zip (dagEndDropAt pre.length (wit.F_abs_free aid))).filter (fun p => !p.1.isLoanShr)) =
              ((pre.zip ((wit.F_abs_free aid).take pre.length)).filter (fun p => !p.1.isLoanShr)) ++
                ((suf.zip gss).filter (fun p => !p.1.isLoanShr)) := by
            rw [hg_drop, List.zip_append htk.symm, List.filter_append]
          cases wit.shrReqs aid with
          | nil =>
            dsimp only at H3 ⊢; rw [hes_f] at H3; rw [hd_f]
            icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ H3 with ⟨Ha, Hbc⟩
            icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hbc with ⟨_, Hc⟩
            iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Ha Hc
          | cons _ _ =>
            dsimp only at H3 ⊢; iintro Hpool Hreqs
            imod H3 $$ Hpool Hreqs with ⟨Hpool', H3'⟩; imodintro; isplitl [Hpool']; exact Hpool'
            rw [hes_f] at H3'; rw [hd_f]
            icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ H3' with ⟨Ha, Hbc⟩
            icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hbc with ⟨_, Hc⟩
            iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Ha Hc
    · iapply (BigSepL.bigSepL_mono fun {_} {B} hm => ?_) $$ Hsp3
      have hne := hne_ps_a B (List.mem_append_right _ (List.mem_of_getElem? hm))
      simp only [F_abs_free', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact .rfl
  isplitl [Hbag]; · iapply (cs_callShrWandsBag_spliceAbsEntry_inv wit.callShrBag aid idx 0 none); isplitl [Hbag]; · exact Hbag; · itrivial
  isplitl [Hled]; · unfold LocalShrLoanLedger.inv; dsimp only [led']; rw [BigSepL.bigSepL_map]; exact Hled
  isplitl [HabsLed]; · unfold AbsShrLoanLedger.inv; dsimp only [absLed']; rw [BigSepL.bigSepL_map]; exact HabsLed
  isplitl [Hstat]; · unfold StaticShrLoanReserve.inv; dsimp only [statRes']; exact Hstat
  isplitl [Hdyn_res]; · iapply hDyn; exact Hdyn_res
  iframe Hcomp Hlb Hret

end MutAbsRepackSection

end Aeneas.IrisWP