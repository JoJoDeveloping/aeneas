/-
  Single-Wand DAG Abstraction Ending Core Helpers
  (`Aeneas.IrisWP.OwnStateDagEndCore`, Hybrid Approach C Seam 2).

  Imports ONLY `OwnStateDagCore` and proves the core helpers for:
  1. `InterpAbsDag_endAbsFlat_fire` (`ReorgOneWithEnv.endAbsFlat`)
  2. `InterpAbsDag_endAbsDag_fire` (unified `|childIds| = 0, 1, ≥ 2` for `ReorgOneWithEnv.endAbsDag`)
-/
import Proofs.Aeneas.IrisWP.OwnStateDagCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Pure `SlotValMap`, `List`, `projMaskMatch`, & `SymState` Helpers -/

section DagEndPureHelpers

variable {GF : BundledGFunctors} {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}

theorem dagEnd_bigSepL_mono {α : Type} {xs : List α} {Φ Ψ : α → IProp GF}
    (h : ∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) :
    ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans
      (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
    exact BI.sep_mono (h x (.head _)) (ih fun y hy => h y (.tail _ hy))

theorem dagEnd_bigSepL_sep {α : Type} (xs : List α) (Φ Ψ : α → IProp GF) :
    (([∗list] x ∈ xs, Φ x) ∗ ([∗list] x ∈ xs, Ψ x)) ⊣⊢@{IProp GF}
      ([∗list] x ∈ xs, Φ x ∗ Ψ x) := by
  induction xs with
  | nil =>
    exact (BI.sep_congr (BigSepL.bigSepL_nil (PROP := IProp GF))
      (BigSepL.bigSepL_nil (PROP := IProp GF))).trans
      (BI.sep_emp.trans (BigSepL.bigSepL_nil (PROP := IProp GF)).symm)
  | cons x xs ih =>
    isplit
    · iintro ⟨H1, H2⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H1 with ⟨Hx1, Hxs1⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2 with ⟨Hx2, Hxs2⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
      isplitl [Hx1 Hx2]; · iframe Hx1 Hx2
      iapply ih.1; iframe Hxs1 Hxs2
    · iintro H
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨⟨Hx1, Hx2⟩, Htl⟩
      icases ih.2 $$ Htl with ⟨Hxs1, Hxs2⟩
      isplitl [Hx1 Hxs1]
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2; iframe Hx1 Hxs1
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2; iframe Hx2 Hxs2

theorem projMaskMatch_R_eq {τ₁ τ₂ : SymTy} {R₁ R₂ : List RegionVar}
    (h : projMaskMatch τ₁ R₁ τ₂ R₂ = true) :
    ∀ r, R₁.contains r = R₂.contains r := by
  simp only [projMaskMatch, Bool.and_eq_true, List.all_eq_true] at h
  intro r
  cases h1 : R₁.contains r with
  | true => exact (h.1.1.2 r (List.contains_iff_mem.mp h1)).symm
  | false =>
    cases h2 : R₂.contains r with
    | false => rfl
    | true =>
      have hmem := h.1.2 r (List.contains_iff_mem.mp h2)
      rw [h1] at hmem; cases hmem

theorem dagEnd_wireSlotBag_projSubset {T : Type} [Target T] {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat} (σ : SymId) (m : SlotValMap ctx) :
    ∀ (R' R : List RegionVar) (ty' ty : SymTy),
      R'.Nodup → (∀ r ∈ R', r ∈ R) →
      (∀ r ∈ R', ty.giveBackSlotTy? [r] = ty'.giveBackSlotTy? [r]) →
      WireSlotBag env ctx bridge L γt slotRes U
        (R.filterMap fun r => (ty.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) m ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U
        (R'.filterMap fun r => (ty'.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) m
  | [], _, _, _, _, _, _ => by simp only [List.filterMap_nil, WireSlotBag_nil]; iintro _; itrivial
  | r :: rs', R, ty', ty, hnd, hsub, hcoh => by
    rw [List.nodup_cons] at hnd
    obtain ⟨R₁, R₂, rfl⟩ := List.append_of_mem (hsub r (.head _))
    have hsplit : WireSlotBag env ctx bridge L γt slotRes U
          ((R₁ ++ r :: R₂).filterMap fun r' => (ty.giveBackSlotTy? [r']).map fun τ_s => (.proj σ r', τ_s)) m ⊢@{IProp GF}
        (match ty.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m
          | none => iprop(emp)) ∗
        WireSlotBag env ctx bridge L γt slotRes U
          ((R₁ ++ R₂).filterMap fun r' => (ty.giveBackSlotTy? [r']).map fun τ_s => (.proj σ r', τ_s)) m := by
      simp only [List.filterMap_append, List.filterMap_cons]
      refine (WireSlotBag_append env ctx bridge L γt slotRes _ _ m).1.trans ?_
      iintro ⟨H1, H23⟩
      cases hgr : ty.giveBackSlotTy? [r] with
      | none =>
        irevert H23; simp only [Option.map_none]; iintro H23; isplitl []; · itrivial
        iapply (WireSlotBag_append env ctx bridge L γt slotRes _ _ m).2; iframe H1 H23
      | some τ_s =>
        irevert H23; simp only [Option.map_some]; iintro H23
        icases (WireSlotBag_cons env ctx bridge L γt slotRes (.proj σ r, τ_s) _ m).1 $$ H23 with ⟨Hr, H2⟩
        isplitl [Hr]; · iexact Hr
        iapply (WireSlotBag_append env ctx bridge L γt slotRes _ _ m).2; iframe H1 H2
    refine hsplit.trans ?_; iintro ⟨Hr, Hrest⟩
    have hsub' : ∀ r' ∈ rs', r' ∈ R₁ ++ R₂ := fun r' hr' => by
      rcases List.mem_append.mp (hsub r' (.tail _ hr')) with h1 | hm
      · exact List.mem_append_left _ h1
      · rcases List.mem_cons.mp hm with rfl | h2
        · exact absurd hr' hnd.1
        · exact List.mem_append_right _ h2
    ihave Hrs := dagEnd_wireSlotBag_projSubset env ctx bridge L γt slotRes (U := U) σ m rs' (R₁ ++ R₂) ty' ty
      hnd.2 hsub' (fun r' hr' => hcoh r' (.tail _ hr')) $$ Hrest
    simp only [List.filterMap_cons, ← hcoh r (.head _)]
    cases ty.giveBackSlotTy? [r] with
    | none => simp only [Option.map_none]; iexact Hrs
    | some τ_s =>
      simp only [Option.map_some]
      iapply (WireSlotBag_cons env ctx bridge L γt slotRes (.proj σ r, τ_s) _ m).2; iframe Hr Hrs

theorem dagEnd_findAbs?_id {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (h : Ω.findAbs? aid = some A) : A.id = aid := by
  dsimp only [SymState.findAbs?] at h
  generalize Ω.abs = xs at h
  induction xs with
  | nil => simp at h
  | cons B Bs ih =>
    simp only [List.find?_cons] at h
    cases hb : B.id == aid
    · simp only [hb] at h; exact ih h
    · simp only [hb, Option.some.injEq] at h; subst h; exact beq_iff_eq.mp hb

theorem dagEnd_findAbs?_mem {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (h : Ω.findAbs? aid = some A) : A ∈ Ω.abs :=
  List.mem_of_find?_eq_some h

theorem dagEnd_flatMap_nodup_of_sublist {α β : Type}
    (idOf : α → AbsId) (f' f : α → List β) :
    ∀ (ys xs : List α),
      (ys.map idOf).Nodup →
      (∀ y ∈ ys, ∃ x ∈ xs, idOf x = idOf y ∧ (f' y).Sublist (f x)) →
      (xs.flatMap f).Nodup →
      (ys.flatMap f').Nodup
  | [], _, _, _, _ => List.nodup_nil
  | y :: ys, xs, hnd_y, hsub, hnd_x => by
    rw [List.map_cons, List.nodup_cons] at hnd_y
    obtain ⟨x, hx, hid, hsub_xy⟩ := hsub y (.head _)
    obtain ⟨xs₁, xs₂, rfl⟩ := List.append_of_mem hx
    have hperm_x : ((xs₁ ++ x :: xs₂).flatMap f).Perm (f x ++ (xs₁ ++ xs₂).flatMap f) := by
      simp only [List.flatMap_append, List.flatMap_cons]
      exact .trans (List.Perm.append_left _ List.perm_append_comm)
        (by rw [← List.append_assoc]; exact List.perm_append_comm)
    have hnd_split := (List.nodup_append.mp (hperm_x.nodup_iff.mp hnd_x))
    have hsub' : ∀ y' ∈ ys, ∃ x' ∈ xs₁ ++ xs₂, idOf x' = idOf y' ∧ (f' y').Sublist (f x') := by
      intro y' hy'
      obtain ⟨x', hx', hid', hsub'⟩ := hsub y' (.tail _ hy')
      rcases List.mem_append.mp hx' with h1 | h2
      · exact ⟨x', List.mem_append_left _ h1, hid', hsub'⟩
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact absurd (hid.symm.trans hid') (fun h => hnd_y.1 (h ▸ List.mem_map_of_mem hy'))
        · exact ⟨x', List.mem_append_right _ h3, hid', hsub'⟩
    have hnd_tl := dagEnd_flatMap_nodup_of_sublist idOf f' f ys (xs₁ ++ xs₂) hnd_y.2 hsub' hnd_split.2.1
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hnd_split.1.sublist hsub_xy, hnd_tl, fun b hb₁ b' hb₂ hbeq => ?_⟩
    subst hbeq
    rw [List.mem_flatMap] at hb₂
    rcases hb₂ with ⟨y', hy', hb'⟩
    obtain ⟨x', hx', _, hsub'⟩ := hsub' y' hy'
    exact hnd_split.2.2 b (hsub_xy.subset hb₁) b (List.mem_flatMap.mpr ⟨x', hx', hsub'.subset hb'⟩) rfl

theorem dagEnd_symValContainsSymBTy_imp_containsSym {σ : SymId} {τ : SymTy} {v : SymVal}
    (h : SymValContainsSymBTy σ τ v) : v.containsSym σ = true := by
  induction h with
  | symB => simp [SymVal.containsSym]
  | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨_, hm, ih⟩

theorem dagEnd_symValContainsSymBTy_mkSym {σ σ₀ : SymId} {τ τ₀ : SymTy}
    (h : SymValContainsSymBTy σ τ (SymVal.mkSym σ₀ τ₀)) : σ = σ₀ ∧ τ = τ₀ := by
  dsimp only [SymVal.mkSym] at h
  split at h <;> cases h; exact ⟨rfl, rfl⟩

theorem dagEnd_not_symStateProjTyAt_of_symFresh {Ω : SymState} {σ : SymId}
    (hf : Ω.SymFresh σ) : ∀ r τ, ¬ SymStateProjTyAt Ω σ r τ := by
  intro r τ hp
  apply hf
  rcases hp with ⟨A, hA, e, he, hm⟩ | ⟨hb, _⟩
  · refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
    cases e <;> try contradiction
    all_goals (rcases hm with ⟨rfl, _, _⟩; simp [AbsProjEntry.containsSym])
  · rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, (⟨ℓ, v, rfl, hv⟩ | ⟨ℓ, s, rfl, hv⟩)⟩
    · exact Or.inl ⟨x, v, hx, dagEnd_symValContainsSymBTy_imp_containsSym hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, dagEnd_symValContainsSymBTy_imp_containsSym hv⟩)
    · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by
        simpa [AbsProjEntry.containsSym] using dagEnd_symValContainsSymBTy_imp_containsSym hv⟩⟩)
    · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by
        simpa [AbsProjEntry.containsSym] using dagEnd_symValContainsSymBTy_imp_containsSym hv⟩⟩)

def dagEndDropAt (idx : Nat) (fs : List AbsEntryFrac) : List AbsEntryFrac :=
  fs.take idx ++ fs.drop (idx + 1)

theorem dagEndDropAt_length (idx : Nat) (fs : List AbsEntryFrac) (h : idx < fs.length) :
    (dagEndDropAt idx fs).length = fs.length - 1 := by
  dsimp only [dagEndDropAt]
  rw [List.length_append, List.length_take, List.length_drop]
  omega

theorem dagEnd_InterpAbsOutEntries_drop_zero {T : Type} [Target T] {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (m : SlotValMap ctx) (pre suf : List AbsProjEntry) (e : AbsProjEntry)
    (fs : List AbsEntryFrac) (hlen : (pre ++ [e] ++ suf).length = fs.length) :
    InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m (pre ++ [e] ++ suf) fs ⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m (pre ++ suf)
        (dagEndDropAt pre.length fs) := by
  have hlen1 : pre.length ≤ fs.length := by
    rw [← hlen, List.length_append, List.length_append, List.length_singleton]; omega
  have hlen_take : (fs.take pre.length).length = pre.length := List.length_take_of_le hlen1
  have hlen_drop : (fs.drop pre.length).length = 1 + suf.length := by
    rw [List.length_drop, ← hlen, List.length_append, List.length_append, List.length_singleton]; omega
  cases hd : fs.drop pre.length with
  | nil => rw [hd, List.length_nil] at hlen_drop; omega
  | cons f_mid fss =>
    have hf_eq : fs = fs.take pre.length ++ (f_mid :: fss) := by
      rw [← hd, List.take_append_drop]
    have hd1 : fs.drop (pre.length + 1) = fss := by
      have h1 : fs.drop (pre.length + 1) = (fs.drop pre.length).drop 1 := by simp [List.drop_drop]
      rw [h1, hd]; rfl
    have hdrop_eq : dagEndDropAt pre.length fs = fs.take pre.length ++ fss := by
      dsimp only [dagEndDropAt]; rw [hd1]
    rw [hdrop_eq]
    have hes_eq : pre ++ [e] ++ suf = pre ++ (e :: suf) := by simp [List.append_assoc]
    have hcongr : InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m (pre ++ [e] ++ suf) fs =
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m (pre ++ (e :: suf))
          (fs.take pre.length ++ (f_mid :: fss)) := by
      rw [hes_eq, ← hf_eq]
    rw [hcongr]
    iintro H
    icases (InterpAbsOutEntries_append env ctx bridge L Γ Γ_symB S γt slotRes (U := U) m
        pre (e :: suf) (fs.take pre.length) (f_mid :: fss) hlen_take.symm).1 $$ H with ⟨Hpre, Hrest⟩
    icases (InterpAbsOutEntries_cons env ctx bridge L Γ Γ_symB S γt slotRes (U := U) m e suf f_mid fss).1 $$ Hrest with
      ⟨_, Hsuf⟩
    iapply (InterpAbsOutEntries_append env ctx bridge L Γ Γ_symB S γt slotRes (U := U) m
        pre suf (fs.take pre.length) fss hlen_take.symm).2
    iframe Hpre Hsuf

theorem dagEnd_InterpAbsOutEntries_len_eq {T : Type} [Target T] {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (m : SlotValMap ctx) (es : List AbsProjEntry) (fs : List AbsEntryFrac) :
    InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m es fs ⊢@{IProp GF}
      ⌜es.length = fs.length⌝ ∗
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m es fs := by
  unfold InterpAbsOutEntries
  iintro ⟨%hl, H⟩
  isplitr; · ipureintro; exact hl
  isplitr; · ipureintro; exact hl
  iexact H

theorem dagEnd_InterpAbsOutEntries_zero_of_all_emp {T : Type} [Target T] {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (m : SlotValMap ctx) (es : List AbsProjEntry) (fs : List AbsEntryFrac)
    (hzero : ∀ e ∈ es, ∀ f, InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes U m e f = iprop(emp))
    (hlen : es.length = fs.length) :
    iprop(emp) ⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m es fs := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => exact (InterpAbsOutEntries_nil ..).2
    | cons _ _ => simp at hlen
  | cons e es ih =>
    cases fs with
    | nil => simp at hlen
    | cons f fs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      refine .trans ?_ (InterpAbsOutEntries_cons ..).2
      iintro H
      isplitl [H]
      · rw [hzero e (.head _) f]; iexact H
      · iapply (ih fs (fun x hx => hzero x (.tail _ hx)) hlen); itrivial

theorem dagEnd_InterpAbsOutEntries_append_none {T : Type} [Target T] {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (m : SlotValMap ctx) (es₁ es₂ : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac)
    (hzero : ∀ e ∈ es₂, ∀ f, InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes U m e f = iprop(emp))
    (hlen₂ : es₂.length = fs₂.length) :
    InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m es₁ fs₁ ⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m (es₁ ++ es₂) (fs₁ ++ fs₂) := by
  iintro H₁
  icases (dagEnd_InterpAbsOutEntries_len_eq env ctx bridge L Γ Γ_symB S γt slotRes (U := U) m es₁ fs₁) $$ H₁ with
    ⟨%hlen₁, H₁'⟩
  iapply (InterpAbsOutEntries_append env ctx bridge L Γ Γ_symB S γt slotRes (U := U) m es₁ es₂ fs₁ fs₂ hlen₁).2
  isplitl [H₁']; · iexact H₁'
  iapply (dagEnd_InterpAbsOutEntries_zero_of_all_emp env ctx bridge L Γ Γ_symB S γt slotRes (U := U) m es₂ fs₂ hzero hlen₂)
  itrivial

theorem dagEnd_InterpAbsInEntry_emp_of_not_activeLoan {T : Type} [Target T] {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) {U : LLBC.Loan → Option Nat}
    (m : SlotValMap ctx)
    {e : AbsProjEntry} (hna : e.isActiveLoan = false) :
    InterpAbsInEntry env ctx bridge L γt slotRes U m e = iprop(emp) := by
  cases e with
  | loanMut _ _ | projLoans _ _ _ => simp [AbsProjEntry.isActiveLoan] at hna
  | symProj _ _ _ isLoan =>
    cases isLoan with
    | true => simp [AbsProjEntry.isActiveLoan] at hna
    | false => rfl
  | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projBorrows _ _ _ => rfl

theorem dagEnd_wireSlotBag_perm {T : Type} [Target T] {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    {ks₁ ks₂ : List (BackSlotKey × SymTy)} (hp : ks₁.Perm ks₂) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L γt slotRes U ks₁ m ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U ks₂ m :=
  (BigSepL.bigSepL_perm (PROP := IProp GF) hp).1

theorem dagEnd_InterpAbsInEntries_emp_of_hasNoLoans {T : Type} [Target T] {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) {U : LLBC.Loan → Option Nat}
    (m : SlotValMap ctx)
    {es : List AbsProjEntry} (hnl : ∀ e ∈ es, e.isActiveLoan = false) :
    iprop(emp) ⊢@{IProp GF} InterpAbsInEntries env ctx bridge L γt slotRes U m es := by
  unfold InterpAbsInEntries
  induction es with
  | nil =>
    iintro _
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    itrivial
  | cons e es ih =>
    refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)
      (Φ := fun _ e => InterpAbsInEntry env ctx bridge L γt slotRes U m e)).2
    iintro H
    isplitl [H]
    · rw [dagEnd_InterpAbsInEntry_emp_of_not_activeLoan env ctx bridge L γt slotRes (U := U) m (hnl e (.head _))]
      iexact H
    · iapply (ih fun x hx => hnl x (.tail _ hx)); itrivial

theorem dagEnd_InterpAbsOutEntry_projLoans_emp {T : Type} [Target T] {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (m : SlotValMap ctx) (σ : SymId) (ty : SymTy) (R : List RegionVar) (f : AbsEntryFrac) :
    InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes U m (.projLoans σ ty R) f = iprop(emp) := rfl

/-- Routed inner-loan `(BackSlotKey, SymTy)` pairs produced by `routeProjToInner` on child `C`. -/
def dagEnd_routedInnerKeys (innerOrigin : LLBC.Loan → LLBC.Loan)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) (C : RegionAbs) :
    List (BackSlotKey × SymTy) :=
  outSyms.flatMap fun (ℓ, _σ, ty) =>
    if ty.hasBorrows then
      (childProjRegs ty C).filterMap fun r =>
        (ty.giveBackSlotTy? [r]).map fun τ_s => (.loanInner (innerOrigin ℓ) r, τ_s)
    else []

end DagEndPureHelpers

/-! ## Section 2: Private `OwnAbsDagEntry` Combinators (`partialApplyMap`, `preMap`) -/

section PrivateDagCombinators

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem dagEnd_partialApplyMap
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs : List AbsEntryFrac}
    {pre suf : List AbsProjEntry} {e_rm : AbsProjEntry} (m_fix : SlotValMap ctx)
    (hentries : A.entries = pre ++ [e_rm] ++ suf)
    (hout_nil : absOutKeysOfEntry e_rm = [])
    (hsc_e : EdgeResScoped ectx)
    (hsc_h : ∀ e ∈ edges, HandoffEdgeScoped e)
    (hnone_pre_suf : ∀ p ∈ (pre ++ suf).flatMap absInKeysOfEntry, m_fix p.1 = none)
    (hnone_wires : ∀ p ∈ ectx.inWiresOf A.id, m_fix p.1 = none)
    (hnone_edge : ∀ p c k, m_fix (.edge p c k) = none) :
    InterpAbsInEntry env ctx bridge L γt slotRes U m_fix e_rm -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx
      (env_exec.partialApplyMap A.id m_fix) edges
      { A with entries := pre ++ suf } (dagEndDropAt pre.length fs) := by
  unfold OwnAbsDagEntry InterpAbsDagWand
  iintro Hfix ⟨%held, Hh, %hlen, Hwand⟩
  let held' : IProp GF := iprop(InterpAbsInEntry env ctx bridge L γt slotRes U m_fix e_rm ∗ held)
  iexists held'
  isplitl [Hfix Hh]
  · dsimp only [held']; iframe Hfix Hh
  isplitr
  · ipureintro
    have hlt : pre.length < fs.length := by
      rw [← hlen, hentries, List.length_append, List.length_append, List.length_singleton]; omega
    rw [dagEndDropAt_length pre.length fs hlt, ← hlen, hentries]
    simp only [List.length_append, List.length_singleton]
    omega
  dsimp only [SymExecEnv.partialApplyMap, SymExecEnv.insertBack]
  iintro %m_in %TermPost %Ψ ⟨Hfix', Hh'⟩ Hpool Hin Hwin Hpar HexIn Hwp
  have hin_perm : ((pre ++ suf).flatMap absInKeysOfEntry ++ absInKeysOfEntry e_rm).Perm
      ((pre ++ [e_rm] ++ suf).flatMap absInKeysOfEntry) := by
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  have hfix_single : InterpAbsInEntry env ctx bridge L γt slotRes U m_fix e_rm ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U (absInKeysOfEntry e_rm) m_fix := by
    have h1 := InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (U := U) m_fix [e_rm]
    unfold InterpAbsInEntries at h1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1
    refine BI.BiEntails.trans ?_ h1
    exact ((BI.sep_congr .rfl (BigSepL.bigSepL_nil (PROP := IProp GF))).trans BI.sep_emp).symm.trans
      (BigSepL.bigSepL_cons (PROP := IProp GF)
        (Φ := fun _ e => InterpAbsInEntry env ctx bridge L γt slotRes U m_fix e)).symm
  have hHin' :
      InterpAbsInEntries env ctx bridge L γt slotRes U m_in (pre ++ suf) ∗
      InterpAbsInEntry env ctx bridge L γt slotRes U m_fix e_rm ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U (m_fix.union m_in) A.entries := by
    iintro ⟨H0, Hfx⟩
    iapply (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (U := U) _ A.entries).2
    rw [hentries]
    iapply (dagEnd_wireSlotBag_perm env ctx bridge L γt slotRes (U := U) hin_perm _)
    iapply (WireSlotBag_append env ctx bridge L γt slotRes _ _ _).2
    isplitl [H0]
    · iapply (WireSlotBag_union_right hnone_pre_suf)
      iapply (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (U := U) m_in (pre ++ suf)).1
      iexact H0
    · iapply WireSlotBag_union_left
      iapply hfix_single.1
      iexact Hfx
  ihave Hin' := hHin' $$ [Hin Hfix']
  · iframe Hin Hfix'
  have hHwin' :
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) m_in ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) (m_fix.union m_in) :=
    WireSlotBag_union_right hnone_wires
  ihave Hwin' := hHwin' $$ Hwin
  have hedge_eq : ∀ p c k, (m_fix.union m_in) (.edge p c k) = m_in (.edge p c k) := fun p c k =>
    SlotValMap.union_eq_right (hnone_edge p c k)
  have hHpar' :
      ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id m_in) ⊢@{IProp GF}
      ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id (m_fix.union m_in)) :=
    dagEnd_bigSepL_mono fun pid _ => hsc_e pid A.id _ _ (fun k v h => (hedge_eq pid A.id k).symm ▸ h)
  ihave Hpar' := hHpar' $$ Hpar
  have hHexIn' :
      ([∗list] p ∈ edgesExtraIn edges A.id, p.2 m_in) ⊢@{IProp GF}
      ([∗list] p ∈ edgesExtraIn edges A.id, p.2 (m_fix.union m_in)) :=
    dagEnd_bigSepL_mono fun p hp => by
      simp only [edgesExtraIn, List.mem_map, List.mem_filter] at hp
      rcases hp with ⟨e, ⟨he, hce⟩, rfl⟩
      have heq : e.consId = A.id := beq_iff_eq.mp hce
      exact hsc_h e he _ _ (fun k v h => by rw [heq]; rw [hedge_eq e.prodId A.id k]; rwa [← heq])
  ihave HexIn' := hHexIn' $$ HexIn
  irevert Hwp
  simp only [beq_self_eq_true, ↓reduceIte]
  iintro Hwp
  imod Hwand $$ %(m_fix.union m_in) %TermPost %Ψ
    Hh' Hpool Hin' Hwin' Hpar' HexIn' Hwp with
    ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
  imodintro; iexists m_out
  have hdom' : OutputKeyDom { A with entries := pre ++ suf }
      (ectx.outWiresOf { A with entries := pre ++ suf }.id)
      (ectx.retiredWires { A with entries := pre ++ suf }.id) m_out := by
    refine OutputKeyDom_mono (A := A) (A' := { A with entries := pre ++ suf }) rfl (fun k hk => ?_) hdom
    simp only [List.map_append, List.mem_append] at hk ⊢
    rcases hk with (h | h) | h
    · left; left
      simp only [absOutKeys, hentries, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        hout_nil, List.append_nil, List.map_append] at h ⊢
      exact h
    · left; right; exact h
    · right; exact h
  isplitr; · ipureintro; exact hdom'
  iframe Hpool' Hwout Hcons HexOut Hψ
  have hlen_ent : (pre ++ [e_rm] ++ suf).length = fs.length := by
    rw [← hentries]; exact hlen
  iapply (dagEnd_InterpAbsOutEntries_drop_zero env ctx bridge L Γ Γ_symB S γt slotRes (U := U) m_out
    pre suf e_rm fs hlen_ent)
  rw [← hentries]
  iexact Hout

theorem dagEnd_preMap
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx ectx' : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges edges' : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs fs' : List AbsEntryFrac}
    (f : SlotValMap ctx → SlotValMap ctx) (P : IProp GF)
    (hid : A'.id = A.id)
    (hlen' : A'.entries.length = fs'.length)
      (hpre : ∀ m_in : SlotValMap ctx,
      P -∗
      InterpAbsInEntries env ctx bridge L γt slotRes U m_in A'.entries -∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx'.inWiresOf A'.id) m_in -∗
      ([∗list] pid ∈ A'.parents, ectx'.edgeRes pid A'.id m_in) -∗
      ([∗list] p ∈ edgesExtraIn edges' A'.id, p.2 m_in) -∗
      InterpAbsInEntries env ctx bridge L γt slotRes U (f m_in) A.entries ∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) (f m_in) ∗
      ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id (f m_in)) ∗
      ([∗list] p ∈ edgesExtraIn edges A.id, p.2 (f m_in)))
    (hdom : ∀ m_out : SlotValMap ctx,
      OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out →
      OutputKeyDom A' (ectx'.outWiresOf A'.id) (ectx'.retiredWires A'.id) m_out)
    (hout : ∀ m_out,
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A'.entries fs')
    (hwout : ∀ m_out,
      WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U (ectx'.outWiresOf A'.id) m_out)
    (hcons : ∀ m_out,
      ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ⊢@{IProp GF}
      ([∗list] cid ∈ ectx'.consumers A'.id, ectx'.edgeRes A'.id cid m_out))
    (hexOut : ∀ m_out,
      ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) ⊢@{IProp GF}
      ([∗list] p ∈ edgesExtraOut edges' A'.id, p.2 m_out)) :
    P -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx'
      (env_exec.preMapBack A.id f) edges' A' fs' := by
  unfold OwnAbsDagEntry InterpAbsDagWand
  iintro HP ⟨%held, Hh, %_, Hwand⟩
  let held' : IProp GF := iprop(P ∗ held)
  iexists held'
  isplitl [HP Hh]
  · dsimp only [held']; iframe HP Hh
  isplitr; · ipureintro; exact hlen'
  dsimp only [SymExecEnv.preMapBack, SymExecEnv.insertBack]
  iintro %m_in %TermPost %Ψ ⟨HP', Hh'⟩ Hpool Hin Hwin Hpar HexIn Hwp
  icases hpre m_in $$ HP' Hin Hwin Hpar HexIn with ⟨Hin0, Hwin0, Hpar0, HexIn0⟩
  irevert Hwp
  simp only [hid, beq_self_eq_true, ↓reduceIte]
  iintro Hwp
  imod Hwand $$ %(f m_in) %TermPost %Ψ
    Hh' Hpool Hin0 Hwin0 Hpar0 HexIn0 Hwp with
    ⟨%m_out, %hdom0, Hpool', Hout, Hwout, Hcons0, HexOut0, Hψ⟩
  imodintro; iexists m_out
  isplitr; · ipureintro; have hdm := hdom m_out hdom0; rwa [hid] at hdm
  iframe Hpool' Hψ
  isplitl [Hout]; · iapply hout; iexact Hout
  isplitl [Hwout]; · have hw := hwout m_out; rw [hid] at hw; iapply hw; iexact Hwout
  isplitl [Hcons0]; · have hc := hcons m_out; rw [hid] at hc; iapply hc; iexact Hcons0
  · have he := hexOut m_out; rw [hid] at he; iapply he; iexact HexOut0

end PrivateDagCombinators

/-! ## Section 3: Abstraction Ending (`InterpAbsDag_endAbsFlat_fire`, `InterpAbsDag_endAbsDag_fire`) -/

section DagEndFirePure

def dagEnd_childDepositEntries (outSyms : List (LLBC.Loan × SymId × SymTy))
    (C : RegionAbs) : List AbsProjEntry :=
  outSyms.flatMap fun (_, σ, ty) =>
    if ty.hasBorrows then
      let R_c := childProjRegs ty C
      if R_c.isEmpty then [] else [.projLoans σ ty R_c]
    else []

def dagEnd_depositAll (aid : AbsId)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) (abs : List RegionAbs) : List RegionAbs :=
  outSyms.foldl (fun absAcc (_, σ, ty) =>
    if ty.hasBorrows then depositChildProjLoans aid σ ty absAcc else absAcc) abs

def dagEnd_depositOne (aid : AbsId) (σ : SymId) (ty : SymTy) (C : RegionAbs) : RegionAbs :=
  if C.parents.contains aid then
    let R_c := childProjRegs ty C
    if R_c.isEmpty then C else { C with entries := C.entries ++ [.projLoans σ ty R_c] }
  else C

theorem dagEnd_depositOne_id (aid : AbsId) (σ : SymId) (ty : SymTy) (C : RegionAbs) :
    (dagEnd_depositOne aid σ ty C).id = C.id := by
  dsimp only [dagEnd_depositOne]
  split
  · split <;> rfl
  · rfl

theorem dagEnd_depositOne_regions (aid : AbsId) (σ : SymId) (ty : SymTy) (C : RegionAbs) :
    (dagEnd_depositOne aid σ ty C).regions = C.regions := by
  dsimp only [dagEnd_depositOne]
  split
  · split <;> rfl
  · rfl

theorem dagEnd_depositOne_parents (aid : AbsId) (σ : SymId) (ty : SymTy) (C : RegionAbs) :
    (dagEnd_depositOne aid σ ty C).parents = C.parents := by
  dsimp only [dagEnd_depositOne]
  split
  · split <;> rfl
  · rfl

theorem dagEnd_depositOne_canEnd (aid : AbsId) (σ : SymId) (ty : SymTy) (C : RegionAbs) :
    (dagEnd_depositOne aid σ ty C).canEnd = C.canEnd := by
  dsimp only [dagEnd_depositOne]
  split
  · split <;> rfl
  · rfl

theorem dagEnd_childProjRegs_depositOne (aid : AbsId) (σ : SymId) (ty ty' : SymTy) (C : RegionAbs) :
    childProjRegs ty' (dagEnd_depositOne aid σ ty C) = childProjRegs ty' C := by
  simp only [childProjRegs, dagEnd_depositOne_regions]

theorem dagEnd_depositChildProjLoans_eq (aid : AbsId) (σ : SymId) (ty : SymTy) (abs : List RegionAbs) :
    depositChildProjLoans aid σ ty abs = abs.map (dagEnd_depositOne aid σ ty) := rfl

theorem dagEnd_depositAll_eq_map (aid : AbsId)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) (abs : List RegionAbs) :
    dagEnd_depositAll aid outSyms abs =
      abs.map fun C =>
        if C.parents.contains aid then { C with entries := C.entries ++ dagEnd_childDepositEntries outSyms C }
        else C := by
  induction outSyms generalizing abs with
  | nil =>
    simp only [dagEnd_depositAll, List.foldl_nil, dagEnd_childDepositEntries, List.flatMap_nil]
    symm
    induction abs with
    | nil => rfl
    | cons C Cs ih =>
      simp only [List.map_cons, ih]
      split <;> simp
  | cons p rest ih =>
    rcases p with ⟨ℓ, σ, ty⟩
    dsimp only [dagEnd_depositAll] at ih ⊢
    rw [List.foldl_cons, ih]
    simp only [dagEnd_childDepositEntries, List.flatMap_cons]
    by_cases htb : ty.hasBorrows = true
    · simp only [htb, ↓reduceIte, dagEnd_depositChildProjLoans_eq, List.map_map, Function.comp_def]
      refine List.map_congr_left fun C _ => ?_
      simp only [dagEnd_depositOne_parents, dagEnd_childProjRegs_depositOne]
      by_cases hpar : C.parents.contains aid = true
      · simp only [hpar, ↓reduceIte, dagEnd_depositOne]
        by_cases hne : (childProjRegs ty C).isEmpty = true
        · simp [hne]
        · simp [hne, List.append_assoc]
      · have hpf : C.parents.contains aid = false := Bool.eq_false_iff.mpr hpar
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, dagEnd_depositOne]
    · simp only [htb, Bool.false_eq_true, ↓reduceIte, List.nil_append]

/-- Ordered tail freshness for `ReleaseAbsEntriesSyms`: every borrow-bearing `.borrowMut`
    step mints a `σ` disjoint from all `projLinks'` emitted in its suffix `es'`. -/
inductive ReleaseSymsTailFresh :
    ∀ {allowNested : Bool} {aid : AbsId} {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁ → Prop where
  | nil {allowNested : Bool} {aid : AbsId} {Ω : SymState} :
      ReleaseSymsTailFresh (.nil (allowNested := allowNested) (releasingAid := aid) Ω)
  | borrowShr {allowNested : Bool} {aid : AbsId} {Ω Ω' : SymState}
      {ℓ : LLBC.Loan} {ty : SymTy} {es : List AbsProjEntry}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)} {u : Unnamed}
      {hfresh : Ω.AnonFresh u}
      {hrest : ReleaseAbsEntriesSyms allowNested aid (Ω.setAnon u (.borrowShr ℓ ty)) es outSyms projLinks Ω'} :
      ReleaseSymsTailFresh hrest →
      ReleaseSymsTailFresh (.borrowShr hfresh hrest)
  | borrowMut {allowNested : Bool} {aid : AbsId} {Ω Ω' : SymState}
      {ℓ : LLBC.Loan} {v' : SymVal} {ty : SymTy} {es : List AbsProjEntry}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)} {u : Unnamed} {σ : SymId}
      {hty : v'.absBorrowMutPointeeTy? = some ty}
      {hclean : v'.hasLoans = false ∧ v'.hasBorrows = false}
      {hflat : allowNested = false → ty.hasBorrows = false}
      {hfreshAnon : Ω.AnonFresh u} {hfreshSym : Ω.SymFresh σ}
      {hgtSym : ∀ s ∈ Ω.allSyms, s < σ}
      {hcover : ty.hasBorrows = true → childProjLoansCover aid ty Ω.abs = true}
      {hrest : ReleaseAbsEntriesSyms allowNested aid
        (let Ω₁ := Ω.setAnon u (.borrowMut ℓ (.mkSym σ ty))
         if ty.hasBorrows = true then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs } else Ω₁)
        es outSyms projLinks Ω'} :
      (ty.hasBorrows = true → ∀ pl ∈ projLinks, σ ≠ pl.2.1) →
      ReleaseSymsTailFresh hrest →
      ReleaseSymsTailFresh (.borrowMut hty hclean hflat hfreshAnon hfreshSym hgtSym hcover hrest)
  | projBorrows {allowNested : Bool} {aid : AbsId} {Ω Ω' : SymState}
      {σ : SymId} {ty ty' : SymTy} {R R' : List RegionVar} {es : List AbsProjEntry}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)}
      {ancId : AbsId} {A_anc : RegionAbs} {pre suf : List AbsProjEntry}
      {hanc : Ω.findAbs? ancId = some A_anc} {huniq : Ω.UniqueAbsAt ancId}
      {hentries : A_anc.entries = pre ++ [.projLoans σ ty' R'] ++ suf}
      {huniqSlot : ∀ e ∈ pre ++ suf, ¬(e.kind = .projLoans ∧ e.symId? = some σ ∧ e.regions = R')}
      {huniqLender : ∀ B ∈ Ω.abs, B.id ≠ ancId → ∀ e ∈ B.entries,
        ¬(e.kind = .projLoans ∧ e.symId? = some σ ∧ e.regions = R')}
      {hmask : projMaskMatch ty R ty' R' = true}
      {hrest : ReleaseAbsEntriesSyms allowNested aid (Ω.updateAbsEntries ancId (pre ++ suf)) es outSyms projLinks Ω'} :
      ReleaseSymsTailFresh hrest →
      ReleaseSymsTailFresh (.projBorrows hanc huniq hentries huniqSlot huniqLender hmask hrest)
  | symProjBorrow {allowNested : Bool} {aid : AbsId} {Ω Ω' : SymState}
      {σ : SymId} {ty ty' : SymTy} {R R' : List RegionVar} {es : List AbsProjEntry}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)}
      {ancId : AbsId} {A_anc : RegionAbs} {pre suf : List AbsProjEntry}
      {hanc : Ω.findAbs? ancId = some A_anc} {huniq : Ω.UniqueAbsAt ancId}
      {hentries : A_anc.entries = pre ++ [.symProj σ ty' R' true] ++ suf}
      {huniqSlot : ∀ e ∈ pre ++ suf, ¬(e.kind = .symProj ∧ e.symId? = some σ ∧ e.regions = R' ∧ e.isActiveLoan = true)}
      {huniqLender : ∀ B ∈ Ω.abs, B.id ≠ ancId → ∀ e ∈ B.entries,
        ¬(e.kind = .symProj ∧ e.symId? = some σ ∧ e.regions = R' ∧ e.isActiveLoan = true)}
      {hmask : projMaskMatch ty R ty' R' = true}
      {hrest : ReleaseAbsEntriesSyms allowNested aid (Ω.updateAbsEntries ancId (pre ++ suf)) es outSyms projLinks Ω'} :
      ReleaseSymsTailFresh hrest →
      ReleaseSymsTailFresh (.symProjBorrow hanc huniq hentries huniqSlot huniqLender hmask hrest)

inductive DagEndProjLinkList :
    List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy) →
    SymState → SymState → Prop where
  | nil (Ω : SymState) : DagEndProjLinkList [] Ω Ω
  | cons {Ω Ω' : SymState} {ancId : AbsId} {σ : SymId} {R' R : List RegionVar}
      {ty ty' : SymTy} {rest : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)}
      {A_anc : RegionAbs} {pre suf : List AbsProjEntry} {e_rm : AbsProjEntry}
      (hanc : Ω.findAbs? ancId = some A_anc)
      (huniq : Ω.UniqueAbsAt ancId)
      (hentries : A_anc.entries = pre ++ [e_rm] ++ suf)
      (hin_eq : e_rm = .projLoans σ ty' R' ∨ e_rm = .symProj σ ty' R' true)
      (hmask : projMaskMatch ty R ty' R' = true)
      (hrest : DagEndProjLinkList rest (Ω.updateAbsEntries ancId (pre ++ suf)) Ω') :
      DagEndProjLinkList ((ancId, σ, R', ty, R, ty') :: rest) Ω Ω'

theorem dagEndProjLinkList_of_abs_eq {ex : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)}
    {Ω₁ Ω₂ Ω₁' : SymState} (h : DagEndProjLinkList ex Ω₁ Ω₁') (habs : Ω₂.abs = Ω₁.abs) :
    ∃ Ω₂', DagEndProjLinkList ex Ω₂ Ω₂' ∧ Ω₂'.abs = Ω₁'.abs := by
  induction h generalizing Ω₂ with
  | nil _ => exact ⟨Ω₂, .nil _, habs⟩
  | @cons Ω_a Ω_b ancId σ R' R ty ty' rest A_anc pre suf e_rm hanc huniq hentries hin_eq hmask _ ih =>
    have hanc₂ : Ω₂.findAbs? ancId = some A_anc := by simpa [SymState.findAbs?, habs] using hanc
    have huniq₂ : Ω₂.UniqueAbsAt ancId := by simpa [SymState.UniqueAbsAt, habs] using huniq
    have habs' : (Ω₂.updateAbsEntries ancId (pre ++ suf)).abs =
        (Ω_a.updateAbsEntries ancId (pre ++ suf)).abs := by
      simp [SymState.updateAbsEntries, habs]
    obtain ⟨Ω₂', hrest₂, habs''⟩ := ih habs'
    exact ⟨Ω₂', .cons hanc₂ huniq₂ hentries hin_eq hmask hrest₂, habs''⟩

theorem dagEnd_list_append_singleton_split {α : Type} {xs pre suf : List α} {x d : α}
    (h : xs ++ [d] = pre ++ [x] ++ suf) (hne : x ≠ d) :
    ∃ suf₀, suf = suf₀ ++ [d] ∧ xs = pre ++ [x] ++ suf₀ := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.append_assoc, List.cons_append] at hrev
  cases hsr : suf.reverse with
  | nil =>
    rw [hsr, List.nil_append] at hrev
    injection hrev with hdx _
    exact absurd hdx.symm hne
  | cons s sr =>
    rw [hsr, List.cons_append] at hrev
    injection hrev with hsd htail
    subst hsd
    refine ⟨sr.reverse, ?_, ?_⟩
    · have := congrArg List.reverse hsr
      simpa using this
    · have := congrArg List.reverse htail
      simpa [List.append_assoc] using this

theorem dagEnd_findAbs?_eq_of_mem_unique {Ω : SymState} {aid : AbsId} {A B : RegionAbs}
    (hfind : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hB : B ∈ Ω.abs) (hid : B.id = aid) : B = A := by
  dsimp only [SymState.findAbs?] at hfind
  dsimp only [SymState.UniqueAbsAt] at huniq
  generalize Ω.abs = xs at hfind huniq hB
  induction xs with
  | nil => cases hB
  | cons C Cs ih =>
    simp only [List.find?_cons, List.countP_cons] at hfind huniq
    cases hc : C.id == aid
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hfind huniq
      rcases List.mem_cons.mp hB with rfl | htl
      · simp [hid] at hc
      · exact ih hfind huniq htl
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hfind huniq
      subst hfind
      rcases List.mem_cons.mp hB with rfl | htl
      · rfl
      · exfalso
        have hpos := List.countP_pos_iff (p := fun X : RegionAbs => X.id == aid) |>.mpr
          ⟨B, htl, beq_iff_eq.mpr hid⟩
        omega

theorem dagEnd_commute_updateAbs_deposit (aid ancId : AbsId) (σ_d : SymId) (ty_d : SymTy)
    {Ω : SymState} {A_anc : RegionAbs}
    (hf : Ω.findAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
    (es_d es₀ : List AbsProjEntry)
    (hmatch : dagEnd_depositOne aid σ_d ty_d { A_anc with entries := es₀ } =
      { dagEnd_depositOne aid σ_d ty_d A_anc with entries := es_d }) :
    ({ Ω with abs := depositChildProjLoans aid σ_d ty_d Ω.abs }.updateAbsEntries ancId es_d).abs =
      depositChildProjLoans aid σ_d ty_d (Ω.updateAbsEntries ancId es₀).abs := by
  simp only [SymState.updateAbsEntries, dagEnd_depositChildProjLoans_eq, List.map_map, Function.comp_def]
  refine List.map_congr_left fun B hB => ?_
  by_cases hbid : (B.id == ancId) = true
  · have hBeq := dagEnd_findAbs?_eq_of_mem_unique hf huniq hB (beq_iff_eq.mp hbid)
    subst hBeq
    rw [dagEnd_depositOne_id]
    simp only [hbid, ↓reduceIte]
    simpa [dagEnd_depositOne_id, dagEnd_depositOne_regions, dagEnd_depositOne_parents, dagEnd_depositOne_canEnd] using hmatch.symm
  · have hne_id : (B.id == ancId) = false := Bool.eq_false_iff.mpr hbid
    simp [dagEnd_depositOne_id, hne_id]

theorem dagEnd_commute_deposit_projLinkList (aid : AbsId) (σ_d : SymId) (ty_d : SymTy)
    {ex : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)}
    (hσ : ∀ x ∈ ex, σ_d ≠ x.2.1) :
    ∀ {Ω Ω' : SymState},
      DagEndProjLinkList ex { Ω with abs := depositChildProjLoans aid σ_d ty_d Ω.abs } Ω' →
      ∃ Ω_p, DagEndProjLinkList ex Ω Ω_p ∧ depositChildProjLoans aid σ_d ty_d Ω_p.abs = Ω'.abs
  | Ω, _, .nil _ => ⟨Ω, .nil _, rfl⟩
  | Ω, Ω', @DagEndProjLinkList.cons _ _ ancId σ R' R ty ty' rest A_anc_d pre suf e_rm
      hanc huniq hentries hin_eq hmask hrest => by
    have hne_σ : σ_d ≠ σ := hσ _ (.head _)
    have hfind_map : ({ Ω with abs := depositChildProjLoans aid σ_d ty_d Ω.abs }).findAbs? ancId =
        (Ω.findAbs? ancId).map (dagEnd_depositOne aid σ_d ty_d) := by
      simp only [SymState.findAbs?, dagEnd_depositChildProjLoans_eq, List.find?_map, Function.comp_def,
        dagEnd_depositOne_id]
    rw [hfind_map] at hanc
    cases hf : Ω.findAbs? ancId with
    | none => simp [hf] at hanc
    | some A_anc =>
      rw [hf] at hanc; simp only [Option.map_some, Option.some.injEq] at hanc
      have huniq₀ : Ω.UniqueAbsAt ancId := by
        simpa [SymState.UniqueAbsAt, dagEnd_depositChildProjLoans_eq, List.countP_map, Function.comp_def,
          dagEnd_depositOne_id] using huniq
      have hne_rm : e_rm ≠ AbsProjEntry.projLoans σ_d ty_d (childProjRegs ty_d A_anc) := fun heq => by
        rcases hin_eq with rfl | rfl
        · simp at heq; exact hne_σ heq.1.symm
        · simp at heq
      by_cases hdep : A_anc.parents.contains aid = true ∧ (childProjRegs ty_d A_anc).isEmpty = false
      · have hanc_eq : A_anc_d = { A_anc with entries := A_anc.entries ++ [.projLoans σ_d ty_d (childProjRegs ty_d A_anc)] } := by
          rw [← hanc]; simp only [dagEnd_depositOne, hdep.1, ↓reduceIte, hdep.2, Bool.false_eq_true]
        rw [hanc_eq] at hentries
        obtain ⟨suf₀, rfl, hentries₀⟩ := dagEnd_list_append_singleton_split hentries hne_rm
        have hupd_eq := dagEnd_commute_updateAbs_deposit aid ancId σ_d ty_d hf huniq₀
          (pre ++ (suf₀ ++ [AbsProjEntry.projLoans σ_d ty_d (childProjRegs ty_d A_anc)])) (pre ++ suf₀) (by
            have h1 : (childProjRegs ty_d A_anc).isEmpty = false := hdep.2
            have h2 : (childProjRegs ty_d { A_anc with entries := pre ++ suf₀ }).isEmpty = false := hdep.2
            simp only [dagEnd_depositOne, hdep.1, ↓reduceIte, h1, h2, Bool.false_eq_true, List.append_assoc]; rfl)
        obtain ⟨Ω_d', hrest_d', habs_d'⟩ := dagEndProjLinkList_of_abs_eq
          (Ω₂ := { Ω.updateAbsEntries ancId (pre ++ suf₀) with
            abs := depositChildProjLoans aid σ_d ty_d (Ω.updateAbsEntries ancId (pre ++ suf₀)).abs })
          hrest hupd_eq.symm
        obtain ⟨Ω_p, hrest_p, hdep_p⟩ :=
          dagEnd_commute_deposit_projLinkList aid σ_d ty_d (fun x hx => hσ x (.tail _ hx)) hrest_d'
        exact ⟨Ω_p, .cons hf huniq₀ hentries₀ hin_eq hmask hrest_p, hdep_p.trans habs_d'⟩
      · have hbr_true : A_anc.parents.contains aid = true → (childProjRegs ty_d A_anc).isEmpty = true := fun hbp => by
          cases he : (childProjRegs ty_d A_anc).isEmpty
          · exact absurd ⟨hbp, he⟩ hdep
          · rfl
        have hanc_eq : A_anc_d = A_anc := by
          rw [← hanc]; dsimp only [dagEnd_depositOne]
          by_cases hbp : A_anc.parents.contains aid = true
          · simp only [hbp, ↓reduceIte, hbr_true hbp]
          · have hpf : A_anc.parents.contains aid = false := Bool.eq_false_iff.mpr hbp
            simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        rw [hanc_eq] at hentries
        have hupd_eq := dagEnd_commute_updateAbs_deposit aid ancId σ_d ty_d hf huniq₀
          (pre ++ suf) (pre ++ suf) (by
            dsimp only [dagEnd_depositOne]
            by_cases hbp : A_anc.parents.contains aid = true
            · have hbr := hbr_true hbp
              have hbr' : (childProjRegs ty_d { A_anc with entries := pre ++ suf }).isEmpty = true := hbr
              simp only [hbp, ↓reduceIte, hbr, hbr']
            · have hpf : A_anc.parents.contains aid = false := Bool.eq_false_iff.mpr hbp
              simp only [hpf, Bool.false_eq_true, ↓reduceIte])
        obtain ⟨Ω_d', hrest_d', habs_d'⟩ := dagEndProjLinkList_of_abs_eq
          (Ω₂ := { Ω.updateAbsEntries ancId (pre ++ suf) with
            abs := depositChildProjLoans aid σ_d ty_d (Ω.updateAbsEntries ancId (pre ++ suf)).abs })
          hrest hupd_eq.symm
        obtain ⟨Ω_p, hrest_p, hdep_p⟩ :=
          dagEnd_commute_deposit_projLinkList aid σ_d ty_d (fun x hx => hσ x (.tail _ hx)) hrest_d'
        exact ⟨Ω_p, .cons hf huniq₀ hentries hin_eq hmask hrest_p, hdep_p.trans habs_d'⟩

end DagEndFirePure

section DagEndFire

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem dagEnd_projRegs_to_wireSlotBag
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} (m : SlotValMap ctx)
    (σ : SymId) (ty : SymTy) :
    ∀ R : List RegionVar,
      ([∗list] r ∈ R, match ty.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m
        | none => iprop(emp)) ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U
        (R.filterMap fun r => (ty.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) m
  | [] => by simp only [List.filterMap_nil, WireSlotBag_nil]; iintro _; itrivial
  | r :: rs => by
    simp only [List.filterMap_cons]
    refine (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ x =>
      match ty.giveBackSlotTy? [x] with
      | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ x) τ_s m
      | none => iprop(emp))).1.trans ?_
    iintro ⟨Hr, Hrs⟩
    cases hgb : ty.giveBackSlotTy? [r] with
    | none =>
      simp only [Option.map_none]
      iapply (dagEnd_projRegs_to_wireSlotBag (U := U) m σ ty rs)
      iexact Hrs
    | some τ_s =>
      simp only [Option.map_some]
      iapply (WireSlotBag_cons env ctx bridge L γt slotRes (.proj σ r, τ_s) _ m).2
      isplitl [Hr]; · iexact Hr
      iapply (dagEnd_projRegs_to_wireSlotBag (U := U) m σ ty rs)
      iexact Hrs

theorem dagEnd_projLinkList_entries_subset
    {ex : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)}
    {Ω₁ Ω₂ : SymState} (h : DagEndProjLinkList ex Ω₁ Ω₂) :
    ∀ B ∈ Ω₂.abs, ∃ B₀ ∈ Ω₁.abs, B₀.id = B.id ∧ ∀ e ∈ B.entries, e ∈ B₀.entries := by
  induction h with
  | nil _ => exact fun B hB => ⟨B, hB, rfl, fun _ h => h⟩
  | @cons Ωa Ωb ancId _ _ _ _ _ _ _ pre suf e_rm hanc huniq hentries _ _ _ ih =>
    intro B hB
    obtain ⟨B₁, hB₁, hid₁, hsub₁⟩ := ih B hB
    simp only [SymState.updateAbsEntries, List.mem_map] at hB₁
    rcases hB₁ with ⟨B₀, hB₀, rfl⟩
    by_cases h1 : B₀.id == ancId
    · simp only [h1, ↓reduceIte] at hid₁ hsub₁
      have hBeq := dagEnd_findAbs?_eq_of_mem_unique hanc huniq hB₀ (beq_iff_eq.mp h1)
      subst hBeq
      refine ⟨B₀, hB₀, hid₁, fun e he => ?_⟩
      rw [hentries]
      rcases List.mem_append.mp (hsub₁ e he) with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hid₁ hsub₁
      exact ⟨B₀, hB₀, hid₁, hsub₁⟩

theorem dagEnd_splitReleaseSyms {allowNested : Bool} {aid : AbsId} {Ω₀ Ω_mid : SymState}
    {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω_mid)
    (htail : ReleaseSymsTailFresh hrel) :
    ∃ (ex : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)) (Ω_proj : SymState),
      ex.map (fun x => (x.1, x.2.1, x.2.2.1)) = projLinks ∧
      DagEndProjLinkList ex Ω₀ Ω_proj ∧
      dagEnd_depositAll aid outSyms Ω_proj.abs = Ω_mid.abs ∧
      (∀ x ∈ ex, ∃ e ∈ es,
        e = .projBorrows x.2.1 x.2.2.2.1 x.2.2.2.2.1 ∨
        e = .symProj x.2.1 x.2.2.2.1 x.2.2.2.2.1 false) ∧
      (∀ B ∈ Ω_proj.abs, ∀ os ∈ outSyms, B.containsSym os.2.1 = false) ∧
      ∀ {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
        [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
        {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
        {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
        {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
        {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
        {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
        {U : LLBC.Loan → Option Nat}
        (m_out : SlotValMap ctx) (fs : List AbsEntryFrac),
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out es fs ⊢@{IProp GF}
          outSymsSlotBag env ctx bridge L γt slotRes U m_out outSyms ∗
          [∗list] x ∈ ex, WireSlotBag env ctx bridge L γt slotRes U
            (x.2.2.2.2.1.filterMap fun r => (x.2.2.2.1.giveBackSlotTy? [r]).map fun τ_s => (.proj x.2.1 r, τ_s)) m_out := by
  induction htail with
  | @nil Ω =>
    refine ⟨[], Ω, rfl, .nil _, rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h),
        fun {_} {_} {GF} {_} {_} {_} {_} {_} {_} {_} {_}
          {env} {ctx} {bridge} {L} {Γ} {Γ_symB} {S} {γt} {slotRes} {U} m_out fs => ?_⟩
    iintro _
    isplitl []
    · unfold outSymsSlotBag; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  | @borrowShr Ω Ω' ℓ ty es' outSyms' projLinks' u _ _ _ ih =>
    obtain ⟨ex, Ω_p', hmap, hlist, hdep, hmem, hfr_p, hwand⟩ := ih
    obtain ⟨Ω_p, hlist₀, habs⟩ := dagEndProjLinkList_of_abs_eq (Ω₂ := Ω) hlist rfl
    refine ⟨ex, Ω_p, hmap, hlist₀, habs.symm ▸ hdep,
        (fun x hx => let ⟨e, he, heo⟩ := hmem x hx; ⟨e, .tail _ he, heo⟩),
        (fun B hB => hfr_p B (habs ▸ hB)),
        fun {_} {_} {GF} {_} {_} {_} {_} {_} {_} {_} {_}
          {env} {ctx} {bridge} {L} {Γ} {Γ_symB} {S} {γt} {slotRes} {U} m_out fs => ?_⟩
    cases fs with
    | nil => unfold InterpAbsOutEntries; iintro ⟨%hl, _⟩; simp at hl
    | cons f fs =>
      refine (InterpAbsOutEntries_cons ..).1.trans ?_
      iintro ⟨_, Htl⟩
      iapply hwand; iexact Htl
  | @borrowMut Ω Ω' ℓ v' ty es' outSyms' projLinks' u σ hty _ _ _ hfreshSym _ _ _ htail_hd _ ih =>
    obtain ⟨ex, Ω_p', hmap, hlist, hdep, hmem, hfr_p, hwand⟩ := ih
    have hstep : ∃ Ω_p : SymState, DagEndProjLinkList ex Ω Ω_p ∧
        (if ty.hasBorrows = true then depositChildProjLoans aid σ ty Ω_p.abs else Ω_p.abs) = Ω_p'.abs := by
      by_cases htb : ty.hasBorrows = true
      · simp only [htb, ↓reduceIte] at hlist ⊢
        obtain ⟨Ω_p1, hlist1, habs1⟩ := dagEndProjLinkList_of_abs_eq
          (Ω₂ := { Ω with abs := depositChildProjLoans aid σ ty Ω.abs }) hlist rfl
        obtain ⟨Ω_p, hlist_p, hdep_p⟩ := dagEnd_commute_deposit_projLinkList aid σ ty
          (fun x hx => by
            have hmem' : (x.1, x.2.1, x.2.2.1) ∈ projLinks' := hmap ▸ List.mem_map_of_mem hx
            exact htail_hd htb _ hmem') hlist1
        exact ⟨Ω_p, hlist_p, hdep_p.trans habs1⟩
      · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hlist ⊢
        exact dagEndProjLinkList_of_abs_eq (Ω₂ := Ω) hlist rfl
    obtain ⟨Ω_p, hlist₀, habs₀⟩ := hstep
    have hfr_p' : ∀ B ∈ Ω_p.abs, ∀ os ∈ (ℓ, σ, ty) :: outSyms', B.containsSym os.2.1 = false := by
      intro B hB os hos
      rcases List.mem_cons.mp hos with rfl | htl
      · cases hb : B.containsSym σ
        · rfl
        · exfalso; apply hfreshSym
          obtain ⟨B₀, hB₀, _, hsub⟩ := dagEnd_projLinkList_entries_subset hlist₀ B hB
          simp only [RegionAbs.containsSym, List.any_eq_true] at hb
          obtain ⟨e, he, hce⟩ := hb
          exact Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, hsub e he, hce⟩⟩)
      · by_cases htb : ty.hasBorrows = true
        · simp only [htb, ↓reduceIte] at habs₀
          have hmem_dep : dagEnd_depositOne aid σ ty B ∈ Ω_p'.abs :=
            habs₀ ▸ List.mem_map_of_mem hB
          have hfalse := hfr_p (dagEnd_depositOne aid σ ty B) hmem_dep os htl
          cases hb : B.containsSym os.2.1
          · rfl
          · exfalso
            simp only [RegionAbs.containsSym, List.any_eq_true] at hb
            obtain ⟨e, he, hce⟩ := hb
            have hsub_dep : e ∈ (dagEnd_depositOne aid σ ty B).entries := by
              dsimp only [dagEnd_depositOne]
              split
              · split
                · exact he
                · exact List.mem_append_left _ he
              · exact he
            exact Bool.false_ne_true (hfalse ▸ List.any_eq_true.mpr ⟨e, hsub_dep, hce⟩)
        · simp only [htb, Bool.false_eq_true, ↓reduceIte] at habs₀
          exact hfr_p B (habs₀ ▸ hB) os htl
    refine ⟨ex, Ω_p, hmap, hlist₀, ?_,
        (fun x hx => let ⟨e, he, heo⟩ := hmem x hx; ⟨e, .tail _ he, heo⟩), hfr_p',
        fun {_} {_} {GF} {_} {_} {_} {_} {_} {_} {_} {_}
          {env} {ctx} {bridge} {L} {Γ} {Γ_symB} {S} {γt} {slotRes} {U} m_out fs => ?_⟩
    · dsimp only [dagEnd_depositAll, List.foldl_cons]
      by_cases htb : ty.hasBorrows = true
      · simp only [htb, ↓reduceIte] at habs₀ ⊢; rw [habs₀]; exact hdep
      · simp only [htb, Bool.false_eq_true, ↓reduceIte] at habs₀ ⊢; rw [habs₀]; exact hdep
    · cases fs with
      | nil => unfold InterpAbsOutEntries; iintro ⟨%hl, _⟩; simp at hl
      | cons f fs =>
        refine (InterpAbsOutEntries_cons ..).1.trans ?_
        iintro ⟨Hhd, Htl⟩
        icases hwand m_out fs $$ Htl with ⟨Hout, Hproj⟩
        isplitl [Hhd Hout]
        · unfold outSymsSlotBag
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)
            (Φ := fun _ (p : LLBC.Loan × SymId × SymTy) =>
              SlotResEntry env ctx bridge L γt slotRes U (.loan p.1) p.2.2 m_out)).2
          isplitl [Hhd]
          · irevert Hhd; dsimp only [InterpAbsOutEntry]; rw [hty]; iintro Hhd; iexact Hhd
          · iexact Hout
        · iexact Hproj
  | @projBorrows Ω Ω' σ ty ty' R R' es' outSyms' projLinks' ancId A_anc pre suf
      hanc huniq hentries _ _ hmask _ _ ih =>
    obtain ⟨ex, Ω_p, hmap, hlist, hdep, hmem, hfr_p, hwand⟩ := ih
    refine ⟨(ancId, σ, R', ty, R, ty') :: ex, Ω_p, by simp [hmap],
      .cons hanc huniq hentries (.inl rfl) hmask hlist, hdep, ?_, hfr_p,
      fun {_} {_} {GF} {_} {_} {_} {_} {_} {_} {_} {_}
        {env} {ctx} {bridge} {L} {Γ} {Γ_symB} {S} {γt} {slotRes} {U} m_out fs => ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨_, .head _, .inl rfl⟩
      · obtain ⟨e, he, heo⟩ := hmem x htl
        exact ⟨e, .tail _ he, heo⟩
    · cases fs with
      | nil => unfold InterpAbsOutEntries; iintro ⟨%hl, _⟩; simp at hl
      | cons f fs =>
        refine (InterpAbsOutEntries_cons ..).1.trans ?_
        iintro ⟨Hhd, Htl⟩
        icases hwand m_out fs $$ Htl with ⟨Hout, Hproj⟩
        isplitl [Hout]; · iexact Hout
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
        isplitl [Hhd]
        · irevert Hhd; dsimp only [InterpAbsOutEntry]
          refine BI.wand_intro (BI.emp_sep.1.trans
            (dagEnd_projRegs_to_wireSlotBag (env := env) (ctx := ctx) (bridge := bridge) (L := L)
              (γt := γt) (slotRes := slotRes) (U := U) m_out σ ty R))
        · iexact Hproj
  | @symProjBorrow Ω Ω' σ ty ty' R R' es' outSyms' projLinks' ancId A_anc pre suf
      hanc huniq hentries _ _ hmask _ _ ih =>
    obtain ⟨ex, Ω_p, hmap, hlist, hdep, hmem, hfr_p, hwand⟩ := ih
    refine ⟨(ancId, σ, R', ty, R, ty') :: ex, Ω_p, by simp [hmap],
      .cons hanc huniq hentries (.inr rfl) hmask hlist, hdep, ?_, hfr_p,
      fun {_} {_} {GF} {_} {_} {_} {_} {_} {_} {_} {_}
        {env} {ctx} {bridge} {L} {Γ} {Γ_symB} {S} {γt} {slotRes} {U} m_out fs => ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨_, .head _, .inr rfl⟩
      · obtain ⟨e, he, heo⟩ := hmem x htl
        exact ⟨e, .tail _ he, heo⟩
    · cases fs with
      | nil => unfold InterpAbsOutEntries; iintro ⟨%hl, _⟩; simp at hl
      | cons f fs =>
        refine (InterpAbsOutEntries_cons ..).1.trans ?_
        iintro ⟨Hhd, Htl⟩
        icases hwand m_out fs $$ Htl with ⟨Hout, Hproj⟩
        isplitl [Hout]; · iexact Hout
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
        isplitl [Hhd]
        · irevert Hhd; dsimp only [InterpAbsOutEntry]
          refine BI.wand_intro (BI.emp_sep.1.trans
            (dagEnd_projRegs_to_wireSlotBag (env := env) (ctx := ctx) (bridge := bridge) (L := L)
              (γt := γt) (slotRes := slotRes) (U := U) m_out σ ty R))
        · iexact Hproj

theorem dagEnd_updateAbsEntries_mem_entry {Ω : SymState} {ancId : AbsId}
    {A_anc : RegionAbs} {pre suf : List AbsProjEntry} {e_rm : AbsProjEntry}
    (hanc : Ω.findAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
    (hentries : A_anc.entries = pre ++ [e_rm] ++ suf)
    {A : RegionAbs} (hA : A ∈ (Ω.updateAbsEntries ancId (pre ++ suf)).abs) :
    ∃ B ∈ Ω.abs, ∀ e ∈ A.entries, e ∈ B.entries := by
  simp only [SymState.updateAbsEntries, List.mem_map] at hA
  rcases hA with ⟨B, hB, rfl⟩
  refine ⟨B, hB, fun e he => ?_⟩
  by_cases h1 : B.id == ancId
  · simp only [h1, ↓reduceIte] at he
    have hBeq := dagEnd_findAbs?_eq_of_mem_unique hanc huniq hB (beq_iff_eq.mp h1)
    subst hBeq; rw [hentries]
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at he; exact he

theorem dagEnd_depositOne_mem_entry {aid : AbsId} {σ : SymId} {ty : SymTy} {B : RegionAbs}
    {e : AbsProjEntry} (he : e ∈ (dagEnd_depositOne aid σ ty B).entries) :
    e ∈ B.entries ∨ e = .projLoans σ ty (childProjRegs ty B) := by
  dsimp only [dagEnd_depositOne] at he
  split at he
  · split at he
    · exact Or.inl he
    · rcases List.mem_append.mp he with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_singleton.mp h)
  · exact Or.inl he

theorem dagEndProjLinkList_mem_projTy
    {ex : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)}
    {Ω₁ Ω₂ : SymState} (h : DagEndProjLinkList ex Ω₁ Ω₂) :
    ∀ x ∈ ex, ∀ r ∈ x.2.2.1, SymStateProjTyAt Ω₁ x.2.1 r x.2.2.2.2.2 := by
  induction h with
  | nil _ => intro _ hx; cases hx
  | @cons Ωa Ωb ancId σ R' R ty ty' rest A_anc pre suf e_rm
      hanc huniq hentries hin_eq _ hrest ih =>
    intro x hx r hr
    rcases List.mem_cons.mp hx with rfl | htl
    · have he_mem : e_rm ∈ A_anc.entries := by rw [hentries]; simp
      rcases hin_eq with rfl | rfl <;> exact Or.inl ⟨A_anc, dagEnd_findAbs?_mem hanc, _, he_mem, rfl, hr, rfl⟩
    · rcases ih x htl r hr with ⟨A, hA, e, he, hm⟩ | ⟨hb, hreg⟩
      · obtain ⟨B, hB, hsub⟩ := dagEnd_updateAbsEntries_mem_entry hanc huniq hentries hA
        exact Or.inl ⟨B, hB, e, hsub e he, hm⟩
      · refine Or.inr ⟨?_, hreg⟩
        rcases hb with ⟨x', v, hx', hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hs⟩
        · exact Or.inl ⟨x', v, hx', hv⟩
        · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
        · obtain ⟨B, hB, hsub⟩ := dagEnd_updateAbsEntries_mem_entry hanc huniq hentries hA
          exact Or.inr (Or.inr ⟨B, hB, e, hsub e he, hs⟩)

theorem dagEnd_releaseAbs_map_id {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁) :
    Ω₁.abs.map RegionAbs.id = Ω₀.abs.map RegionAbs.id ∧
    (∀ pl ∈ projLinks, ∃ B ∈ Ω₀.abs, B.id = pl.1) := by
  induction hrel with
  | nil _ => exact ⟨rfl, fun _ h => by cases h⟩
  | borrowShr _ _ ih => exact ih
  | @borrowMut Ω _ ℓ _ ty _ _ _ u σ _ _ _ _ _ _ _ _ ih =>
    have hid_step : (let Ω₁ := Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty));
        if ty.hasBorrows = true then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs } else Ω₁).abs.map
        RegionAbs.id = Ω.abs.map RegionAbs.id := by
      dsimp only; split
      · simp only [dagEnd_depositChildProjLoans_eq, List.map_map, Function.comp_def, SymState.setAnon]
        exact List.map_congr_left fun B _ => dagEnd_depositOne_id aid σ ty B
      · rfl
    refine ⟨ih.1.trans hid_step, fun pl hpl => ?_⟩
    obtain ⟨B, hB, hid⟩ := ih.2 pl hpl
    by_cases htb : ty.hasBorrows = true
    · simp only [htb, ↓reduceIte, dagEnd_depositChildProjLoans_eq, List.mem_map, SymState.setAnon] at hB
      rcases hB with ⟨B₀, hB₀, rfl⟩
      exact ⟨B₀, hB₀, hid.symm.trans (dagEnd_depositOne_id aid σ ty B₀) |>.symm⟩
    · simp only [htb, Bool.false_eq_true, ↓reduceIte, SymState.setAnon] at hB
      exact ⟨B, hB, hid⟩
  | @projBorrows Ω _ _ _ _ _ _ _ _ _ ancId _ pre suf hanc _ _ _ _ _ _ ih
  | @symProjBorrow Ω _ _ _ _ _ _ _ _ _ ancId _ pre suf hanc _ _ _ _ _ _ ih =>
    have hid_upd : (Ω.updateAbsEntries ancId (pre ++ suf)).abs.map RegionAbs.id = Ω.abs.map RegionAbs.id := by
      rw [SymState.updateAbsEntries_eq_updateAbs,
        SymState.abs_map_id_updateAbs (Ω := Ω) (f := RegionAbs.withEntries (pre ++ suf)) (fun _ _ => rfl)]
    refine ⟨ih.1.trans hid_upd, fun pl hpl => ?_⟩
    rcases List.mem_cons.mp hpl with rfl | htl
    · exact ⟨_, dagEnd_findAbs?_mem hanc, dagEnd_findAbs?_id hanc⟩
    · obtain ⟨B, hB, hid⟩ := ih.2 pl htl
      simp only [SymState.updateAbsEntries, List.mem_map] at hB
      rcases hB with ⟨B₀, hB₀, rfl⟩
      exact ⟨B₀, hB₀, hid.symm.trans (by split <;> rfl) |>.symm⟩

theorem dagEnd_allLoans_subset_release {allowNested : Bool} {aid : AbsId}
    {Ω_top Ω₀ Ω₁ : SymState} {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁)
    (hsub : ∀ ℓ ∈ Ω₀.allLoans, ℓ ∈ Ω_top.allLoans)
    (hes : ∀ e ∈ es, ∀ ℓ, e.containsLoan ℓ = true → ℓ ∈ Ω_top.allLoans) :
    ∀ ℓ ∈ Ω₁.allLoans, ℓ ∈ Ω_top.allLoans := by
  have hmk_f : ∀ σ ty ℓ, (SymVal.mkSym σ ty).containsLoan ℓ = false := fun σ ty ℓ => by
    dsimp only [SymVal.mkSym]; split <;> simp [SymVal.containsLoan]
  induction hrel with
  | nil _ => exact hsub
  | @borrowShr Ω _ ℓ₀ ty es' _ _ u _ _ ih =>
    refine ih (fun ℓ hℓ => ?_) (fun e he => hes e (.tail _ he))
    rw [mem_allLoans_iff_containsLoan] at hℓ
    rcases hℓ with ⟨x, v, hx, hv⟩ | ⟨u', v, hu', hv⟩ | hst | ⟨B, hB, hBc⟩
    · exact hsub ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, v, hx, hv⟩))
    · by_cases huu : u = u'
      · subst huu; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
        simp only [SymVal.containsLoan, beq_iff_eq] at hv; subst hv
        exact hes (.borrowShr ℓ ty) (.head _) ℓ (by simp [AbsProjEntry.containsLoan])
      · rw [SymState.getAnon?_setAnon_ne _ _ huu] at hu'
        exact hsub ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u', v, hu', hv⟩)))
    · exact hsub ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inl hst))))
    · exact hsub ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB, hBc⟩))))
  | @borrowMut Ω _ ℓ₀ v' ty es' _ _ u σ _ _ _ _ _ _ _ _ ih =>
    refine ih (fun ℓ hℓ => ?_) (fun e he => hes e (.tail _ he))
    rw [mem_allLoans_iff_containsLoan] at hℓ
    rcases hℓ with ⟨x, v, hx, hv⟩ | ⟨u', v, hu', hv⟩ | hst | ⟨B, hB, hBc⟩
    · have hx₀ : Ω.getLocal? x = some (.live v) := by
        by_cases htb : ty.hasBorrows = true <;> simpa [htb, SymState.getLocal?, SymState.setAnon] using hx
      exact hsub ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, v, hx₀, hv⟩))
    · have hu_eq : (let Ω₁ := Ω.setAnon u (.borrowMut ℓ₀ (SymVal.mkSym σ ty));
          if ty.hasBorrows = true then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs } else Ω₁).getAnon? u' =
          (Ω.setAnon u (.borrowMut ℓ₀ (SymVal.mkSym σ ty))).getAnon? u' := by
        dsimp only [SymState.getAnon?]; split <;> rfl
      rw [hu_eq] at hu'
      by_cases huu : u = u'
      · subst huu; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
        simp only [SymVal.containsLoan, hmk_f, Bool.or_false, beq_iff_eq] at hv; subst hv
        exact hes (.borrowMut ℓ v') (.head _) ℓ (by simp [AbsProjEntry.containsLoan])
      · rw [SymState.getAnon?_setAnon_ne _ _ huu] at hu'
        exact hsub ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u', v, hu', hv⟩)))
    · have hst' : (Ω.getStaticLoan? ℓ).isSome = true := by
        by_cases htb : ty.hasBorrows = true <;> simpa [htb, SymState.getStaticLoan?, SymState.setAnon] using hst
      exact hsub ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inl hst'))))
    · by_cases htb : ty.hasBorrows = true
      · simp only [htb, ↓reduceIte, dagEnd_depositChildProjLoans_eq, List.mem_map, SymState.setAnon] at hB
        rcases hB with ⟨B₀, hB₀, rfl⟩
        simp only [RegionAbs.containsLoan, List.any_eq_true] at hBc
        obtain ⟨e, he, hce⟩ := hBc
        rcases dagEnd_depositOne_mem_entry he with h | rfl
        · exact hsub ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, h, hce⟩⟩))))
        · cases hce
      · simp only [htb, Bool.false_eq_true, ↓reduceIte, SymState.setAnon] at hB
        exact hsub ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB, hBc⟩))))
  | projBorrows hanc _ hentries _ _ _ _ ih | symProjBorrow hanc _ hentries _ _ _ _ ih =>
    refine ih (fun ℓ hℓ => ?_) (fun e he => hes e (.tail _ he))
    rw [mem_allLoans_iff_containsLoan] at hℓ
    apply hsub ℓ; rw [mem_allLoans_iff_containsLoan]
    rcases hℓ with h | h | h | ⟨A, hA, hAc⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · obtain ⟨B, hB, hsub_e⟩ := dagEnd_updateAbsEntries_mem_entry hanc ‹_› hentries hA
      simp only [RegionAbs.containsLoan, List.any_eq_true] at hAc
      obtain ⟨e, he, hce⟩ := hAc
      exact Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, hsub_e e he, hce⟩⟩))

theorem dagEnd_mutLoanSlotTyCoherent_release {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁)
    (hmut : MutLoanSlotTyCoherent env L U Ω₀) : MutLoanSlotTyCoherent env L U Ω₁ := by
  have hmk_noLoan : ∀ σ₀ ty₀ ℓ ty, ¬ SymValHasLoanMutAt ℓ ty (SymVal.mkSym σ₀ ty₀) := by
    intro σ₀ ty₀ ℓ ty h; dsimp only [SymVal.mkSym] at h; split at h <;> cases h
  have hmk_compat : ∀ σ₀ ty₀ ℓ τ₂, valLoanMutCompat ℓ τ₂ (SymVal.mkSym σ₀ ty₀) = true := by
    intro σ₀ ty₀ ℓ τ₂; dsimp only [SymVal.mkSym]; split <;> rfl
  induction hrel with
  | nil _ => exact hmut
  | @borrowShr Ω _ ℓ₀ ty₀ _ _ _ u _ _ ih =>
    refine ih fun A₁ hA₁ e₁ he₁ ℓ v he hv => ?_
    obtain ⟨τ₂, hpt, hc, hwf_sl, hm⟩ := hmut A₁ hA₁ e₁ he₁ ℓ v he hv
    refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hm ty ?_⟩
    · unfold loanMutEraseTyCompat at hc ⊢
      simp only [Bool.and_eq_true, List.all_eq_true] at hc ⊢
      refine ⟨⟨hc.1.1, fun ⟨u', v'⟩ hmem => ?_⟩, hc.2⟩
      have hu' := ((Ω.setAnon u (.borrowShr ℓ₀ ty₀)).getAnon?_eq_some_iff_mem_toList u' v').mpr hmem
      by_cases huu : u = u'
      · subst huu; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'; rfl
      · rw [SymState.getAnon?_setAnon_ne _ _ huu] at hu'
        exact hc.1.2 (u', v') ((Ω.getAnon?_eq_some_iff_mem_toList u' v').mp hu')
    · rcases hty with ⟨x, vx, hx, hvx⟩ | ⟨u', vu, hu', hvu⟩ | ⟨A, hA, e, he, hs⟩
      · exact Or.inl ⟨x, vx, hx, hvx⟩
      · by_cases huu : u = u'
        · subst huu; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'; cases hvu
        · rw [SymState.getAnon?_setAnon_ne _ _ huu] at hu'
          exact Or.inr (Or.inl ⟨u', vu, hu', hvu⟩)
      · exact Or.inr (Or.inr ⟨A, hA, e, he, hs⟩)
  | @borrowMut Ω _ ℓ₀ _ ty₀ _ _ _ u σ _ _ _ _ _ _ _ _ ih =>
    let Ω_step :=
      let Ω₁ := Ω.setAnon u (.borrowMut ℓ₀ (SymVal.mkSym σ ty₀))
      if ty₀.hasBorrows = true then { Ω₁ with abs := depositChildProjLoans aid σ ty₀ Ω₁.abs } else Ω₁
    have hback : ∀ A ∈ Ω_step.abs, ∃ B ∈ Ω.abs,
        (∀ e ∈ A.entries,
          (∃ ℓ₁ v₀, e = .borrowMut ℓ₁ v₀) ∨ (∃ ℓ₁ ty₁, e = .loanMut ℓ₁ ty₁) ∨
          (∃ ℓ₁ s, e = .loanShr ℓ₁ s) → e ∈ B.entries) ∧
        (∀ e ∈ A.entries, e ∈ B.entries ∨ e = .projLoans σ ty₀ (childProjRegs ty₀ B)) := by
      intro A hA
      by_cases htb : ty₀.hasBorrows = true
      · simp only [Ω_step, htb, ↓reduceIte, dagEnd_depositChildProjLoans_eq, List.mem_map, SymState.setAnon] at hA
        rcases hA with ⟨B, hB, rfl⟩
        refine ⟨B, hB, fun e he hm => ?_, fun e he => dagEnd_depositOne_mem_entry he⟩
        rcases dagEnd_depositOne_mem_entry he with h | rfl
        · exact h
        · rcases hm with ⟨_, _, hcon⟩ | ⟨_, _, hcon⟩ | ⟨_, _, hcon⟩ <;> cases hcon
      · simp only [Ω_step, htb, Bool.false_eq_true, ↓reduceIte, SymState.setAnon] at hA
        exact ⟨A, hA, (fun _ h _ => h), fun _ h => Or.inl h⟩
    refine ih fun A₁ hA₁ e₁ he₁ ℓ v he hv => ?_
    obtain ⟨B₁, hB₁, hsub₁, _⟩ := hback A₁ hA₁
    obtain ⟨τ₂, hpt, hc, hwf_sl, hm⟩ := hmut B₁ hB₁ e₁ (hsub₁ e₁ he₁ (Or.inl ⟨ℓ, v, he⟩)) ℓ v he hv
    refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hm ty ?_⟩
    · unfold loanMutEraseTyCompat at hc ⊢
      simp only [Bool.and_eq_true, List.all_eq_true] at hc ⊢
      refine ⟨⟨?_, fun ⟨u', v'⟩ hmem => ?_⟩, fun A₂ hA₂ e₂ he₂ => ?_⟩
      · have hloc_eq : Ω_step.locals = Ω.locals := by
          dsimp only [Ω_step, SymState.setAnon]; split <;> rfl
        rw [hloc_eq]; exact hc.1.1
      · have hu' := (Ω_step.getAnon?_eq_some_iff_mem_toList u' v').mpr hmem
        have hu_eq : Ω_step.getAnon? u' = (Ω.setAnon u (.borrowMut ℓ₀ (SymVal.mkSym σ ty₀))).getAnon? u' := by
          dsimp only [Ω_step, SymState.getAnon?]; split <;> rfl
        rw [hu_eq] at hu'
        by_cases huu : u = u'
        · subst huu; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
          dsimp only [valLoanMutCompat]; exact hmk_compat σ ty₀ ℓ τ₂
        · rw [SymState.getAnon?_setAnon_ne _ _ huu] at hu'
          exact hc.1.2 (u', v') ((Ω.getAnon?_eq_some_iff_mem_toList u' v').mp hu')
      · obtain ⟨B₂, hB₂, _, hsub₂⟩ := hback A₂ hA₂
        rcases hsub₂ e₂ he₂ with he_b | rfl
        · exact hc.2 B₂ hB₂ e₂ he_b
        · simp
    · rcases hty with ⟨x, vx, hx, hvx⟩ | ⟨u', vu, hu', hvu⟩ | ⟨A₂, hA₂, e₂, he₂, hs⟩
      · have hx₀ : Ω.getLocal? x = some (.live vx) := by
          dsimp only [Ω_step, SymState.getLocal?, SymState.setAnon] at hx
          split at hx <;> exact hx
        exact Or.inl ⟨x, vx, hx₀, hvx⟩
      · have hu' := hu'
        have hu_eq : Ω_step.getAnon? u' = (Ω.setAnon u (.borrowMut ℓ₀ (SymVal.mkSym σ ty₀))).getAnon? u' := by
          dsimp only [Ω_step, SymState.getAnon?]; split <;> rfl
        rw [hu_eq] at hu'
        by_cases huu : u = u'
        · subst huu; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
          cases hvu with | borrowMut h1 => exact absurd h1 (hmk_noLoan σ ty₀ ℓ ty)
        · rw [SymState.getAnon?_setAnon_ne _ _ huu] at hu'
          exact Or.inr (Or.inl ⟨u', vu, hu', hvu⟩)
      · obtain ⟨B₂, hB₂, hsub₂, _⟩ := hback A₂ hA₂
        rcases hs with hm1 | ⟨ℓ', v', hm2⟩ | ⟨ℓ', v', hm3⟩
        · exact Or.inr (Or.inr ⟨B₂, hB₂, e₂, hsub₂ e₂ he₂ (Or.inr (Or.inl ⟨ℓ, ty, hm1⟩)), Or.inl hm1⟩)
        · exact Or.inr (Or.inr ⟨B₂, hB₂, e₂, hsub₂ e₂ he₂ (Or.inl ⟨ℓ', v', hm2.1⟩), Or.inr (Or.inl ⟨ℓ', v', hm2⟩)⟩)
        · exact Or.inr (Or.inr ⟨B₂, hB₂, e₂, hsub₂ e₂ he₂ (Or.inr (Or.inr ⟨ℓ', v', hm3.1⟩)), Or.inr (Or.inr ⟨ℓ', v', hm3⟩)⟩)
  | projBorrows hanc _ hentries _ _ _ _ ih | symProjBorrow hanc _ hentries _ _ _ _ ih =>
    refine ih fun A₁ hA₁ e₁ he₁ ℓ v he hv => ?_
    obtain ⟨B₁, hB₁, hsub₁⟩ := dagEnd_updateAbsEntries_mem_entry hanc ‹_› hentries hA₁
    obtain ⟨τ₂, hpt, hc, hwf_sl, hm⟩ := hmut B₁ hB₁ e₁ (hsub₁ e₁ he₁) ℓ v he hv
    refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hm ty ?_⟩
    · unfold loanMutEraseTyCompat at hc ⊢
      simp only [Bool.and_eq_true, List.all_eq_true] at hc ⊢
      refine ⟨⟨hc.1.1, hc.1.2⟩, fun A₂ hA₂ e₂ he₂ => ?_⟩
      obtain ⟨B₂, hB₂, hsub₂⟩ := dagEnd_updateAbsEntries_mem_entry hanc ‹_› hentries hA₂
      exact hc.2 B₂ hB₂ e₂ (hsub₂ e₂ he₂)
    · rcases hty with ⟨x, vx, hx, hvx⟩ | ⟨u', vu, hu', hvu⟩ | ⟨A₂, hA₂, e₂, he₂, hs⟩
      · exact Or.inl ⟨x, vx, hx, hvx⟩
      · exact Or.inr (Or.inl ⟨u', vu, hu', hvu⟩)
      · obtain ⟨B₂, hB₂, hsub₂⟩ := dagEnd_updateAbsEntries_mem_entry hanc ‹_› hentries hA₂
        exact Or.inr (Or.inr ⟨B₂, hB₂, e₂, hsub₂ e₂ he₂, hs⟩)

theorem dagEnd_projSlotTyCoherent_release {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁)
    (hcoh : ProjSlotTyCoherent Ω₀) : ProjSlotTyCoherent Ω₁ := by
  induction hrel with
  | nil _ => exact hcoh
  | @borrowShr Ω _ ℓ₀ ty₀ _ _ _ u _ _ ih =>
    refine ih fun σ r τ₁ τ₂ h1 h2 => ?_
    have hback : ∀ τ, SymStateProjTyAt (Ω.setAnon u (.borrowShr ℓ₀ ty₀)) σ r τ → SymStateProjTyAt Ω σ r τ := by
      intro τ hp; rcases hp with ⟨A, hA, e, he, hm⟩ | ⟨hb, hreg⟩
      · exact Or.inl ⟨A, hA, e, he, hm⟩
      · refine Or.inr ⟨?_, hreg⟩
        rcases hb with ⟨x, v, hx, hv⟩ | ⟨u', v, hu', hv⟩ | ⟨A, hA, e, he, hs⟩
        · exact Or.inl ⟨x, v, hx, hv⟩
        · by_cases huu : u = u'
          · subst huu; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'; cases hv
          · rw [SymState.getAnon?_setAnon_ne _ _ huu] at hu'
            exact Or.inr (Or.inl ⟨u', v, hu', hv⟩)
        · exact Or.inr (Or.inr ⟨A, hA, e, he, hs⟩)
    exact hcoh σ r τ₁ τ₂ (hback τ₁ h1) (hback τ₂ h2)
  | @borrowMut Ω _ ℓ₀ v' ty₀ _ _ _ u σ₀ _ _ _ _ hfreshSym _ _ _ ih =>
    refine ih fun σ r τ₁ τ₂ h1 h2 heq => ?_
    let Ω_step :=
      let Ω₁ := Ω.setAnon u (.borrowMut ℓ₀ (SymVal.mkSym σ₀ ty₀))
      if ty₀.hasBorrows then { Ω₁ with abs := depositChildProjLoans aid σ₀ ty₀ Ω₁.abs } else Ω₁
    have hsplit_pt : ∀ τ, SymStateProjTyAt Ω_step σ r τ →
        SymStateProjTyAt Ω σ r τ ∨ (σ = σ₀ ∧ τ = ty₀) := by
      intro τ hp; rcases hp with ⟨A, hA, e, he, hm⟩ | ⟨hb, hreg⟩
      · by_cases htb : ty₀.hasBorrows = true
        · simp only [Ω_step, htb, ↓reduceIte, dagEnd_depositChildProjLoans_eq, List.mem_map, SymState.setAnon] at hA
          rcases hA with ⟨B, hB, rfl⟩
          rcases dagEnd_depositOne_mem_entry he with h | rfl
          · exact Or.inl (Or.inl ⟨B, hB, e, h, hm⟩)
          · rcases hm with ⟨rfl, _, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
        · simp only [Ω_step, htb, Bool.false_eq_true, ↓reduceIte, SymState.setAnon] at hA
          exact Or.inl (Or.inl ⟨A, hA, e, he, hm⟩)
      · rcases hb with ⟨x, v, hx, hv⟩ | ⟨u', v, hu', hv⟩ | ⟨A, hA, e, he, hs⟩
        · have hx₀ : Ω.getLocal? x = some (.live v) := by
            by_cases htb : ty₀.hasBorrows = true <;> simpa [Ω_step, htb, SymState.getLocal?, SymState.setAnon] using hx
          exact Or.inl (Or.inr ⟨Or.inl ⟨x, v, hx₀, hv⟩, hreg⟩)
        · have hu_eq : Ω_step.getAnon? u' = (Ω.setAnon u (.borrowMut ℓ₀ (SymVal.mkSym σ₀ ty₀))).getAnon? u' := by
            dsimp only [Ω_step, SymState.getAnon?]; split <;> rfl
          rw [hu_eq] at hu'
          by_cases huu : u = u'
          · subst huu; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
            cases hv with | borrowMut hv' => exact Or.inr (dagEnd_symValContainsSymBTy_mkSym hv')
          · rw [SymState.getAnon?_setAnon_ne _ _ huu] at hu'
            exact Or.inl (Or.inr ⟨Or.inr (Or.inl ⟨u', v, hu', hv⟩), hreg⟩)
        · by_cases htb : ty₀.hasBorrows = true
          · simp only [Ω_step, htb, ↓reduceIte, dagEnd_depositChildProjLoans_eq, List.mem_map, SymState.setAnon] at hA
            rcases hA with ⟨B, hB, rfl⟩
            rcases dagEnd_depositOne_mem_entry he with h | rfl
            · exact Or.inl (Or.inr ⟨Or.inr (Or.inr ⟨B, hB, e, h, hs⟩), hreg⟩)
            · rcases hs with ⟨_, _, hcon, _⟩ | ⟨_, _, hcon, _⟩ <;> cases hcon
          · simp only [Ω_step, htb, Bool.false_eq_true, ↓reduceIte, SymState.setAnon] at hA
            exact Or.inl (Or.inr ⟨Or.inr (Or.inr ⟨A, hA, e, he, hs⟩), hreg⟩)
    rcases hsplit_pt τ₁ h1 with h1₀ | ⟨rfl, rfl⟩
    · rcases hsplit_pt τ₂ h2 with h2₀ | ⟨rfl, rfl⟩
      · exact hcoh σ r τ₁ τ₂ h1₀ h2₀ heq
      · exact absurd h1₀ (dagEnd_not_symStateProjTyAt_of_symFresh hfreshSym r τ₁)
    · rcases hsplit_pt τ₂ h2 with h2₀ | ⟨_, rfl⟩
      · exact absurd h2₀ (dagEnd_not_symStateProjTyAt_of_symFresh hfreshSym r τ₂)
      · rfl
  | @projBorrows Ω₀ _ _ _ _ _ _ _ _ _ ancId _ pre suf hanc huniq hentries _ _ _ _ ih
  | @symProjBorrow Ω₀ _ _ _ _ _ _ _ _ _ ancId _ pre suf hanc huniq hentries _ _ _ _ ih =>
    refine ih fun σ r τ₁ τ₂ h1 h2 => ?_
    have hback : ∀ τ, SymStateProjTyAt (Ω₀.updateAbsEntries ancId (pre ++ suf)) σ r τ → SymStateProjTyAt Ω₀ σ r τ := by
      intro τ hp; rcases hp with ⟨A, hA, e, he, hm⟩ | ⟨hb, hreg⟩
      · obtain ⟨B, hB, hsub⟩ := dagEnd_updateAbsEntries_mem_entry hanc huniq hentries hA
        exact Or.inl ⟨B, hB, e, hsub e he, hm⟩
      · refine Or.inr ⟨?_, hreg⟩
        rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hs⟩
        · exact Or.inl ⟨x, v, hx, hv⟩
        · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
        · obtain ⟨B, hB, hsub⟩ := dagEnd_updateAbsEntries_mem_entry hanc huniq hentries hA
          exact Or.inr (Or.inr ⟨B, hB, e, hsub e he, hs⟩)
    exact hcoh σ r τ₁ τ₂ (hback τ₁ h1) (hback τ₂ h2)

theorem dagEnd_zip_dropAt_mem (pre suf : List AbsProjEntry) (e_rm : AbsProjEntry) (fs : List AbsEntryFrac)
    (hlen : (pre ++ [e_rm] ++ suf).length = fs.length) :
    ∀ p ∈ (pre ++ suf).zip (dagEndDropAt pre.length fs), p ∈ (pre ++ [e_rm] ++ suf).zip fs := by
  have hlen1 : pre.length ≤ fs.length := by
    rw [← hlen, List.length_append, List.length_append, List.length_singleton]; omega
  have hlen_take : (fs.take pre.length).length = pre.length := List.length_take_of_le hlen1
  have hlen_drop : (fs.drop pre.length).length = 1 + suf.length := by
    rw [List.length_drop, ← hlen, List.length_append, List.length_append, List.length_singleton]; omega
  cases hd : fs.drop pre.length with
  | nil => rw [hd, List.length_nil] at hlen_drop; omega
  | cons f_mid fss =>
    have hf_eq : fs = fs.take pre.length ++ (f_mid :: fss) := by rw [← hd, List.take_append_drop]
    have hd1 : fs.drop (pre.length + 1) = fss := by
      have h1 : fs.drop (pre.length + 1) = (fs.drop pre.length).drop 1 := by simp [List.drop_drop]
      rw [h1, hd]; rfl
    have hdrop_eq : dagEndDropAt pre.length fs = fs.take pre.length ++ fss := by
      dsimp only [dagEndDropAt]; rw [hd1]
    have hes_eq : pre ++ [e_rm] ++ suf = pre ++ (e_rm :: suf) := by simp [List.append_assoc]
    have h1 : (pre ++ suf).zip (dagEndDropAt pre.length fs) =
        pre.zip (fs.take pre.length) ++ suf.zip fss := by
      rw [hdrop_eq, List.zip_append hlen_take.symm]
    have h2 : (pre ++ [e_rm] ++ suf).zip fs =
        pre.zip (fs.take pre.length) ++ (e_rm :: suf).zip (f_mid :: fss) := by
      conv => lhs; rw [hes_eq, hf_eq]
      exact List.zip_append hlen_take.symm
    rw [h1, h2, List.zip_cons_cons]
    intro p hp
    rcases List.mem_append.mp hp with hp_pre | hp_suf
    · exact List.mem_append_left _ hp_pre
    · exact List.mem_append_right _ (.tail _ hp_suf)

theorem dagEnd_zip_filter_dropAt_of_false
    (pred : AbsProjEntry → Bool)
    (pre suf : List AbsProjEntry) (e_rm : AbsProjEntry) (fs : List AbsEntryFrac)
    (hlen : (pre ++ [e_rm] ++ suf).length = fs.length)
    (hpred : pred e_rm = false) :
    ((pre ++ suf).zip (dagEndDropAt pre.length fs)).filter (fun (e, _) => pred e) =
      ((pre ++ [e_rm] ++ suf).zip fs).filter (fun (e, _) => pred e) := by
  have hlen1 : pre.length ≤ fs.length := by
    rw [← hlen, List.length_append, List.length_append, List.length_singleton]; omega
  have hlen_take : (fs.take pre.length).length = pre.length := List.length_take_of_le hlen1
  have hlen_drop : (fs.drop pre.length).length = 1 + suf.length := by
    rw [List.length_drop, ← hlen, List.length_append, List.length_append, List.length_singleton]; omega
  cases hd : fs.drop pre.length with
  | nil => rw [hd, List.length_nil] at hlen_drop; omega
  | cons f_mid fss =>
    have hf_eq : fs = fs.take pre.length ++ (f_mid :: fss) := by rw [← hd, List.take_append_drop]
    have hd1 : fs.drop (pre.length + 1) = fss := by
      have h1 : fs.drop (pre.length + 1) = (fs.drop pre.length).drop 1 := by simp [List.drop_drop]
      rw [h1, hd]; rfl
    have hdrop_eq : dagEndDropAt pre.length fs = fs.take pre.length ++ fss := by
      dsimp only [dagEndDropAt]; rw [hd1]
    have hes_eq : pre ++ [e_rm] ++ suf = pre ++ (e_rm :: suf) := by simp [List.append_assoc]
    conv => lhs; rw [hdrop_eq]
    conv => rhs; rw [hes_eq, hf_eq]
    rw [List.zip_append hlen_take.symm, List.zip_append hlen_take.symm, List.zip_cons_cons,
      List.filter_append, List.filter_append, List.filter_cons]
    simp [hpred]

theorem dagEnd_zip_filter_dropAt
    (pre suf : List AbsProjEntry) (e_rm : AbsProjEntry) (fs : List AbsEntryFrac)
    (hlen : (pre ++ [e_rm] ++ suf).length = fs.length)
    (hact : e_rm.isActiveLoan = true) :
    ((pre ++ suf).zip (dagEndDropAt pre.length fs)).filter (fun (e, _) => !e.isActiveLoan) =
      ((pre ++ [e_rm] ++ suf).zip fs).filter (fun (e, _) => !e.isActiveLoan) :=
  dagEnd_zip_filter_dropAt_of_false (fun e => !e.isActiveLoan) pre suf e_rm fs hlen (by simp [hact])

theorem dagEnd_release_header_pres {env : HiTypeEnv T GF Eff pc}
    {ctx : PolyTyCtx Eff krate fd} {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {allowNested : Bool} {aid : AbsId} {Ω Ω_proj Ω_mid : SymState}
    {A : RegionAbs} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {ex : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)}
    {env_exec env₁ env₂ : SymExecEnv ctx}
    (hA_mem : A ∈ Ω.abs) (hAid : A.id = aid)
    (hrel : ReleaseAbsEntriesSyms allowNested aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hex_map : ex.map (fun x => (x.1, x.2.1, x.2.2.1)) = projLinks)
    (hlist_proj : DagEndProjLinkList ex (Ω.removeAbs aid) Ω_proj)
    (hex_mem : ∀ x ∈ ex, ∃ e ∈ A.entries,
      e = .projBorrows x.2.1 x.2.2.2.1 x.2.2.2.2.1 ∨
      e = .symProj x.2.1 x.2.2.2.1 x.2.2.2.2.1 false)
    (hmasks : ∀ x ∈ ex, projMaskMatch x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 x.2.2.1 = true)
    (hcoh : ProjSlotTyCoherent Ω) (hmut : MutLoanSlotTyCoherent env L U Ω)
    (hfr : ∀ aid', Ω.AbsIdFresh aid' → env_exec.backs aid' = fun _ => pure (SlotValMap.empty ctx))
    (hio : ∀ ℓ ∈ Ω.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins)
    (henv1 : ∀ bid, env₁.backs bid = (env_exec.removeBack aid).backs bid)
    (hio2 : env₂.innerOrigin = env_exec.innerOrigin) (hused2 : env₂.usedOrigins = env_exec.usedOrigins)
    (hbacks2 : ∀ bid, bid ∉ (ex.map fun x => (x.1, x.2.1, x.2.2.1)).map Prod.fst → env₂.backs bid = env₁.backs bid) :
    (∀ x ∈ ex, ∀ r ∈ x.2.2.1, x.2.2.2.1.giveBackSlotTy? [r] = x.2.2.2.2.2.giveBackSlotTy? [r]) ∧
    ProjSlotTyCoherent Ω_mid ∧ MutLoanSlotTyCoherent env L U Ω_mid ∧
    (∀ bid, Ω_mid.AbsIdFresh bid → env₂.backs bid = fun _ => pure (SlotValMap.empty ctx)) ∧
    (∀ ℓ ∈ Ω_mid.allLoans, env₂.innerOrigin ℓ ∈ env₂.usedOrigins) ∧
    (∀ B ∈ Ω_mid.abs, ∃ B₀ ∈ Ω.abs, B₀.id = B.id) := by
  have ⟨hrel_id, hpl_in⟩ := dagEnd_releaseAbs_map_id hrel
  refine ⟨fun x hx r hr => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he, heo⟩ := hex_mem x hx
    have hrR := List.contains_iff_mem.mp ((projMaskMatch_R_eq (hmasks x hx) r).symm ▸ List.contains_iff_mem.mpr hr)
    have h1 : SymStateProjTyAt Ω x.2.1 r x.2.2.2.1 := by
      rcases heo with rfl | rfl <;> exact Or.inl ⟨A, hA_mem, _, he, rfl, hrR, rfl⟩
    have h2 : SymStateProjTyAt Ω x.2.1 r x.2.2.2.2.2 := by
      rcases dagEndProjLinkList_mem_projTy hlist_proj x hx r hr with ⟨B, hB, e', he', hm'⟩ | ⟨hb, hreg⟩
      · exact Or.inl ⟨B, (List.mem_filter.mp hB).1, e', he', hm'⟩
      · refine Or.inr ⟨?_, hreg⟩
        rcases hb with h | h | ⟨B, hB, e', he', hs⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨B, (List.mem_filter.mp hB).1, e', he', hs⟩)
    have heq_ty : x.2.2.2.1.eqUpToRegions x.2.2.2.2.2 = true := by
      have hm := hmasks x hx
      simp only [projMaskMatch, Bool.and_eq_true] at hm; exact hm.1.1.1
    exact hcoh x.2.1 r x.2.2.2.1 x.2.2.2.2.2 h1 h2 heq_ty
  · refine dagEnd_projSlotTyCoherent_release hrel fun σ r τ₁ τ₂ h1 h2 => ?_
    have hup : ∀ τ, SymStateProjTyAt (Ω.removeAbs aid) σ r τ → SymStateProjTyAt Ω σ r τ := by
      intro τ hp; rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
      · exact Or.inl ⟨B, (List.mem_filter.mp hB).1, e, he, hm⟩
      · refine Or.inr ⟨?_, hreg⟩
        rcases hb with h | h | ⟨B, hB, e, he, hs⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨B, (List.mem_filter.mp hB).1, e, he, hs⟩)
    exact hcoh σ r τ₁ τ₂ (hup τ₁ h1) (hup τ₂ h2)
  · refine dagEnd_mutLoanSlotTyCoherent_release hrel fun A₁ hA₁ e₁ he₁ ℓ v he hv => ?_
    obtain ⟨τ₂, hpt, hc, hwf_sl, hm⟩ := hmut A₁ (List.mem_filter.mp hA₁).1 e₁ he₁ ℓ v he hv
    refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hm ty ?_⟩
    · unfold loanMutEraseTyCompat at hc ⊢
      simp only [Bool.and_eq_true, List.all_eq_true] at hc ⊢
      exact ⟨hc.1, fun A₂ hA₂ => hc.2 A₂ (List.mem_filter.mp hA₂).1⟩
    · rcases hty with h | h | ⟨A₂, hA₂, hrest⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨A₂, (List.mem_filter.mp hA₂).1, hrest⟩)
  · intro bid hfb
    have hnot_ex : bid ∉ (ex.map fun x => (x.1, x.2.1, x.2.2.1)).map Prod.fst := by
      intro hm; rw [List.map_map] at hm; simp only [Function.comp_def, List.mem_map] at hm
      rcases hm with ⟨x, hx, rfl⟩
      obtain ⟨B, hB, hid⟩ := hpl_in (x.1, x.2.1, x.2.2.1) (hex_map ▸ List.mem_map_of_mem hx)
      have hmem_id : x.1 ∈ Ω_mid.abs.map RegionAbs.id := by rw [hrel_id]; exact List.mem_map.mpr ⟨B, hB, hid⟩
      rw [List.mem_map] at hmem_id; rcases hmem_id with ⟨B', hB', hid'⟩; exact hfb ⟨B', hB', hid'⟩
    rw [hbacks2 bid hnot_ex, henv1 bid]
    by_cases hba : bid = aid
    · subst hba; simp [SymExecEnv.removeBack, SymExecEnv.insertBack]
    · have hfr_orig : Ω.AbsIdFresh bid := by
        rintro ⟨B, hB, hid⟩
        have hB_rem : B ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr (hid.symm ▸ hba)⟩
        have hmem_id : bid ∈ Ω_mid.abs.map RegionAbs.id := by rw [hrel_id]; exact List.mem_map.mpr ⟨B, hB_rem, hid⟩
        rw [List.mem_map] at hmem_id; rcases hmem_id with ⟨B', hB', hid'⟩; exact hfb ⟨B', hB', hid'⟩
      simp [SymExecEnv.removeBack, SymExecEnv.insertBack, hba, hfr bid hfr_orig]
  · intro ℓ hℓ
    have hsub_rem : ∀ ℓ₀ ∈ (Ω.removeAbs aid).allLoans, ℓ₀ ∈ Ω.allLoans := fun ℓ₀ hℓ₀ => by
      rw [mem_allLoans_iff_containsLoan] at hℓ₀ ⊢
      rcases hℓ₀ with h | h | h | ⟨B, hB, hBc⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨B, (List.mem_filter.mp hB).1, hBc⟩))
    have hes_mem : ∀ e ∈ A.entries, ∀ ℓ₀, e.containsLoan ℓ₀ = true → ℓ₀ ∈ Ω.allLoans :=
      fun e he ℓ₀ hce => (mem_allLoans_iff_containsLoan Ω ℓ₀).mpr
        (Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, he, hce⟩⟩)))
    rw [hio2, hused2]; exact hio ℓ (dagEnd_allLoans_subset_release hrel hsub_rem hes_mem ℓ hℓ)
  · intro B hB
    have hm : B.id ∈ (Ω.removeAbs aid).abs.map RegionAbs.id := by rw [← hrel_id]; exact List.mem_map_of_mem hB
    rw [List.mem_map] at hm; rcases hm with ⟨B₀, hB₀, hid₀⟩
    exact ⟨B₀, (List.mem_filter.mp hB₀).1, hid₀⟩

theorem dagEndProjLinkList_mem_id_parents
    {ex : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)}
    {Ω₁ Ω₂ : SymState} (h : DagEndProjLinkList ex Ω₁ Ω₂) :
    (∀ P ∈ Ω₂.abs, ∃ P₀ ∈ Ω₁.abs, P₀.id = P.id ∧ P₀.parents = P.parents ∧ P₀.regions = P.regions) ∧
    (∀ P₀ ∈ Ω₁.abs, ∃ P ∈ Ω₂.abs, P.id = P₀.id ∧ P.parents = P₀.parents ∧ P.regions = P₀.regions) := by
  induction h with
  | nil _ => exact ⟨fun P hP => ⟨P, hP, rfl, rfl, rfl⟩, fun P hP => ⟨P, hP, rfl, rfl, rfl⟩⟩
  | @cons Ωa Ωb ancId _ _ _ _ _ _ _ pre suf _ _ _ _ _ _ _ ih =>
    have hfwd : ∀ P ∈ (Ωa.updateAbsEntries ancId (pre ++ suf)).abs,
        ∃ P₀ ∈ Ωa.abs, P₀.id = P.id ∧ P₀.parents = P.parents ∧ P₀.regions = P.regions := by
      intro P hP
      simp only [SymState.updateAbsEntries, List.mem_map] at hP
      rcases hP with ⟨B, hB, rfl⟩
      exact ⟨B, hB, by split <;> rfl, by split <;> rfl, by split <;> rfl⟩
    have hbwd : ∀ P₀ ∈ Ωa.abs,
        ∃ P ∈ (Ωa.updateAbsEntries ancId (pre ++ suf)).abs,
          P.id = P₀.id ∧ P.parents = P₀.parents ∧ P.regions = P₀.regions := by
      intro P₀ hP₀
      refine ⟨if P₀.id == ancId then { P₀ with entries := pre ++ suf } else P₀,
        List.mem_map.mpr ⟨P₀, hP₀, rfl⟩, by split <;> rfl, by split <;> rfl, by split <;> rfl⟩
    refine ⟨fun P hP => ?_, fun P₀ hP₀ => ?_⟩
    · obtain ⟨P₁, hP₁, hid₁, hpar₁, hreg₁⟩ := ih.1 P hP
      obtain ⟨P₀, hP₀, hid₀, hpar₀, hreg₀⟩ := hfwd P₁ hP₁
      exact ⟨P₀, hP₀, hid₀.trans hid₁, hpar₀.trans hpar₁, hreg₀.trans hreg₁⟩
    · obtain ⟨P₁, hP₁, hid₁, hpar₁, hreg₁⟩ := hbwd P₀ hP₀
      obtain ⟨P, hP, hid, hpar, hreg⟩ := ih.2 P₁ hP₁
      exact ⟨P, hP, hid.trans hid₁, hpar.trans hpar₁, hreg.trans hreg₁⟩

theorem dagEndProjLinkList_all_mask
    {ex : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)}
    {Ω₁ Ω₂ : SymState} (h : DagEndProjLinkList ex Ω₁ Ω₂) :
    ∀ x ∈ ex, projMaskMatch x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 x.2.2.1 = true := by
  induction h with
  | nil _ => intro _ hx; cases hx
  | cons _ _ _ _ hmask _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · exact hmask
    · exact ih x htl

theorem dagEnd_abs_eq_of_id_eq {xs : List RegionAbs} (hnd : (xs.map RegionAbs.id).Nodup) :
    ∀ {a b : RegionAbs}, a ∈ xs → b ∈ xs → a.id = b.id → a = b := by
  induction xs with
  | nil => intro _ _ ha; cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    intro a b ha hb hab
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exfalso; exact hnd.1 ⟨b, hb', hab.symm⟩
    · exfalso; exact hnd.1 ⟨a, ha', hab⟩
    · exact ih hnd.2 ha' hb' hab

theorem dagEnd_applyProjList_fold
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} (m_out : SlotValMap ctx)
    (hsc_e : EdgeResScoped ectx) (hsc_h : ∀ e ∈ edges, HandoffEdgeScoped e) :
    ∀ {ex : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)}
      {Ω_cur Ω_proj : SymState} {env_cur : SymExecEnv ctx} {F_cur : AbsId → List AbsEntryFrac},
      DagEndProjLinkList ex Ω_cur Ω_proj →
      (Ω_cur.abs.map RegionAbs.id).Nodup →
      (∀ B ∈ Ω_cur.abs, B.entries.length = (F_cur B.id).length) →
      (ex ≠ [] → ∀ B ∈ Ω_cur.abs, ∀ e ∈ B.entries, e.regions.Nodup) →
      (ex ≠ [] → ∀ B ∈ Ω_cur.abs, B.entries.Pairwise fun e₁ e₂ =>
        e₁.isActiveLoan = true → e₂.isActiveLoan = true →
        ∀ σ, e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions) →
      (∀ x ∈ ex, ∀ r ∈ x.2.2.1, x.2.2.2.1.giveBackSlotTy? [r] = x.2.2.2.2.2.giveBackSlotTy? [r]) →
      ([∗list] x ∈ ex, WireSlotBag env ctx bridge L γt slotRes U
        (x.2.2.2.2.1.filterMap fun r => (x.2.2.2.1.giveBackSlotTy? [r]).map fun τ_s => (.proj x.2.1 r, τ_s)) m_out) -∗
      ([∗list] B ∈ Ω_cur.abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_cur edges B (F_cur B.id)) -∗
      ∃ F_proj : AbsId → List AbsEntryFrac,
        ⌜(∀ B ∈ Ω_proj.abs, B.entries.length = (F_proj B.id).length) ∧
         (∀ B ∈ Ω_proj.abs, ∀ B₀ ∈ Ω_cur.abs, B.id = B₀.id →
           (B.entries.zip (F_proj B.id)).filter (fun (e, _) => !e.isActiveLoan) =
             (B₀.entries.zip (F_cur B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) ∧
         (∀ B ∈ Ω_proj.abs, ∀ B₀ ∈ Ω_cur.abs, B.id = B₀.id →
           (B.entries.zip (F_proj B.id)).filter (fun (e, _) => e.isLoanShr) =
             (B₀.entries.zip (F_cur B₀.id)).filter (fun (e, _) => e.isLoanShr)) ∧
         (∀ B ∈ Ω_proj.abs, ∀ B₀ ∈ Ω_cur.abs, B.id = B₀.id →
           ∀ p ∈ B.entries.zip (F_proj B.id), p.1.isActiveLoan = true →
             p ∈ B₀.entries.zip (F_cur B₀.id) ∨ p.2 = .none)⌝ ∗
        ([∗list] B ∈ Ω_proj.abs,
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx
            ((ex.map fun x => (x.1, x.2.1, x.2.2.1)).foldl (fun eAcc (ancId, σ, R') =>
              let m_proj : SlotValMap ctx := fun
                | .proj σ' r => if σ' == σ && R'.contains r then m_out (.proj σ' r) else none
                | _ => none
              eAcc.partialApplyMap ancId m_proj) env_cur)
            edges B (F_proj B.id))
  | [], Ω_cur, _, env_cur, F_cur, .nil _, hnd_id, hF, _, _, _ => by
    iintro _ Hlist
    iexists F_cur
    isplitr
    · ipureintro
      refine ⟨hF,
        (fun B hB B₀ hB₀ hid => by rw [dagEnd_abs_eq_of_id_eq hnd_id hB hB₀ hid]),
        (fun B hB B₀ hB₀ hid => by rw [dagEnd_abs_eq_of_id_eq hnd_id hB hB₀ hid]),
        (fun B hB B₀ hB₀ hid p hp _ => Or.inl (by rwa [dagEnd_abs_eq_of_id_eq hnd_id hB hB₀ hid] at hp))⟩
    simp only [List.map_nil, List.foldl_nil]
    iexact Hlist
  | (ancId, σ, R', ty, R, ty') :: rest, Ω_cur, Ω_proj, env_cur, F_cur,
      @DagEndProjLinkList.cons _ _ _ _ _ _ _ _ _ A_anc pre suf e_rm
        hanc huniq hentries hin_eq hmask hrest, hnd_id, hF, hR_nd, hdisj, hcoh => by
    have hR_nd₀ := hR_nd (fun h => by cases h)
    have hdisj₀ := hdisj (fun h => by cases h)
    let m_proj : SlotValMap ctx := fun
      | .proj σ' r => if σ' == σ && R'.contains r then m_out (.proj σ' r) else none
      | _ => none
    have hA_mem := dagEnd_findAbs?_mem hanc
    have hA_id := dagEnd_findAbs?_id hanc
    have hperm_split := cntPerm_cons_removeAbs_of_findAbs? hanc huniq
    have hout_nil : ∀ {e : AbsProjEntry},
        (e = .projLoans σ ty' R' ∨ e = .symProj σ ty' R' true) → absOutKeysOfEntry e = [] := by
      rintro e (rfl | rfl) <;> rfl
    have hnone_pre_suf : ∀ p ∈ (pre ++ suf).flatMap absInKeysOfEntry, m_proj p.1 = none := by
      intro p hp
      rw [List.mem_flatMap] at hp
      rcases hp with ⟨e, he, hpe⟩
      have hdisj_anc := hdisj₀ _ hA_mem
      rw [hentries, List.append_assoc] at hdisj_anc
      have hpw := List.pairwise_append.mp hdisj_anc
      have hnot_mem_R' : ∀ r ∈ e.regions, e.isActiveLoan = true → e.symId? = some σ → r ∉ R' := by
        intro r hr ha hs hmR'
        have hdisj_er : e.regions.Disjoint R' := by
          rcases List.mem_append.mp he with hpre | hsuf
          · have h1 := hpw.2.2 e hpre e_rm (.head _) ha (by rcases hin_eq with rfl | rfl <;> rfl)
              σ hs (by rcases hin_eq with rfl | rfl <;> rfl)
            rcases hin_eq with rfl | rfl <;> exact h1
          · have h1 := (List.pairwise_cons.mp hpw.2.1).1 e hsuf
              (by rcases hin_eq with rfl | rfl <;> rfl) ha σ
              (by rcases hin_eq with rfl | rfl <;> rfl) hs
            have h1' : R'.Disjoint e.regions := by rcases hin_eq with rfl | rfl <;> exact h1
            exact fun _ hr_m hm_m => h1' hm_m hr_m
        exact hdisj_er hr hmR'
      cases e with
      | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projBorrows _ _ _ =>
        simp [absInKeysOfEntry] at hpe
        try (rcases hpe with rfl; rfl)
      | projLoans σ₀ τ₀ rs₀ =>
        simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
        rcases hpe with ⟨r, hr, _, _, rfl⟩
        dsimp only [m_proj]
        by_cases hσeq : σ₀ = σ
        · subst hσeq; have hnot_r : r ∉ R' := hnot_mem_R' r hr rfl rfl; simp [hnot_r]
        · simp [beq_false_of_ne hσeq]
      | symProj σ₀ τ₀ rs₀ il =>
        cases il with
        | false => simp [absInKeysOfEntry] at hpe
        | true =>
          simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
          rcases hpe with ⟨r, hr, _, _, rfl⟩
          dsimp only [m_proj]
          by_cases hσeq : σ₀ = σ
          · subst hσeq; have hnot_r : r ∉ R' := hnot_mem_R' r hr rfl rfl; simp [hnot_r]
          · simp [beq_false_of_ne hσeq]
    have hnone_wires : ∀ p ∈ ectx.inWiresOf A_anc.id, m_proj p.1 = none := fun p hp => by
      simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> rfl
    have hnone_edge : ∀ p c k, m_proj (.edge p c k) = none := fun _ _ _ => rfl
    let Ω₁ := Ω_cur.updateAbsEntries ancId (pre ++ suf)
    let F₁ : AbsId → List AbsEntryFrac := fun bid =>
      if bid == ancId then dagEndDropAt pre.length (F_cur ancId) else F_cur bid
    have hnd_id₁ : (Ω₁.abs.map RegionAbs.id).Nodup := by
      dsimp only [Ω₁]
      rw [SymState.updateAbsEntries_eq_updateAbs,
        SymState.abs_map_id_updateAbs (Ω := Ω_cur) (f := RegionAbs.withEntries (pre ++ suf)) (fun _ _ => rfl)]
      exact hnd_id
    have hF₁ : ∀ B ∈ Ω₁.abs, B.entries.length = (F₁ B.id).length := by
      intro B hB
      rcases List.mem_cons.mp ((cntPerm_updateAbsEntries_of_findAbs? (pre ++ suf) hanc huniq).subset hB) with rfl | hrem
      · simp only [F₁, hA_id, beq_self_eq_true, ↓reduceIte]
        have hlt : pre.length < (F_cur ancId).length := by
          have := hF A_anc hA_mem
          rw [hA_id, hentries, List.length_append, List.length_append, List.length_singleton] at this
          omega
        rw [dagEndDropAt_length pre.length (F_cur ancId) hlt]
        have := hF A_anc hA_mem
        rw [hA_id, hentries] at this; simp only [List.length_append, List.length_singleton] at this ⊢; omega
      · have hne : B.id ≠ ancId := fun he => by
          have hb := (List.mem_filter.mp hrem).2; simp [he] at hb
        simp only [F₁, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact hF B (List.mem_filter.mp hrem).1
    have hR_nd₁ : ∀ B ∈ Ω₁.abs, ∀ e ∈ B.entries, e.regions.Nodup := by
      intro B hB e he
      rcases List.mem_cons.mp ((cntPerm_updateAbsEntries_of_findAbs? (pre ++ suf) hanc huniq).subset hB) with rfl | hrem
      · exact hR_nd₀ A_anc hA_mem e (by
          rw [hentries]; rcases List.mem_append.mp he with h | h
          · exact List.mem_append_left _ (List.mem_append_left _ h)
          · exact List.mem_append_right _ h)
      · exact hR_nd₀ B (List.mem_filter.mp hrem).1 e he
    have hdisj₁ : ∀ B ∈ Ω₁.abs, B.entries.Pairwise fun e₁ e₂ =>
        e₁.isActiveLoan = true → e₂.isActiveLoan = true →
        ∀ σ, e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions := by
      intro B hB
      rcases List.mem_cons.mp ((cntPerm_updateAbsEntries_of_findAbs? (pre ++ suf) hanc huniq).subset hB) with rfl | hrem
      · have hsub : (pre ++ suf).Sublist A_anc.entries := by
          rw [hentries, List.append_assoc]
          exact (List.sublist_cons_self _ _).append_left pre
        exact (hdisj₀ A_anc hA_mem).sublist hsub
      · exact hdisj₀ B (List.mem_filter.mp hrem).1
    have hR'_nd_cur : R'.Nodup := by
      have hnd_e := hR_nd₀ A_anc hA_mem e_rm (by rw [hentries]; simp)
      rcases hin_eq with rfl | rfl <;> exact hnd_e
    have hR_sub : ∀ r ∈ R', r ∈ R := fun r hr =>
      List.contains_iff_mem.mp ((projMaskMatch_R_eq hmask r).symm ▸ List.contains_iff_mem.mpr hr)
    iintro Hbags Hlist
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hbags with ⟨Hbag_hd, Hbags_tl⟩
    icases (BigSepL.bigSepL_perm (PROP := IProp GF) hperm_split).1 $$ Hlist with ⟨HA_anc, Hrem⟩
    have hfix_entry : WireSlotBag env ctx bridge L γt slotRes U
          (R.filterMap fun r => (ty.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) m_out ⊢@{IProp GF}
        InterpAbsInEntry env ctx bridge L γt slotRes U m_proj e_rm := by
      iintro Hb
      have hbag_proj : WireSlotBag env ctx bridge L γt slotRes U
            (R.filterMap fun r => (ty.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) m_out ⊢@{IProp GF}
          WireSlotBag env ctx bridge L γt slotRes U
            (R.filterMap fun r => (ty.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) m_proj := by
        refine (WireSlotBag_congr_map fun p hp => ?_).1
        rw [List.mem_filterMap] at hp; rcases hp with ⟨r, hr, hp_eq⟩
        simp only [Option.map_eq_some_iff] at hp_eq; rcases hp_eq with ⟨τ_s, _, rfl⟩
        have hr_mem : r ∈ R' := List.contains_iff_mem.mp ((projMaskMatch_R_eq hmask r).symm.trans (List.contains_iff_mem.mpr hr))
        simp [m_proj, hr_mem]
      ihave Hb_proj := hbag_proj $$ Hb
      ihave Hb_sub := dagEnd_wireSlotBag_projSubset env ctx bridge L γt slotRes (U := U) σ m_proj
        R' R ty' ty hR'_nd_cur hR_sub (hcoh _ (.head _)) $$ Hb_proj
      have hR'_eq : InterpAbsInEntry env ctx bridge L γt slotRes U m_proj e_rm ⊣⊢@{IProp GF}
          WireSlotBag env ctx bridge L γt slotRes U
            (R'.filterMap fun r => (ty'.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) m_proj := by
        have h1 := InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (U := U) m_proj [e_rm]
        unfold InterpAbsInEntries at h1
        have hkeys : ([e_rm]).flatMap absInKeysOfEntry =
            R'.filterMap fun r => (ty'.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s) := by
          rcases hin_eq with rfl | rfl <;> simp [absInKeysOfEntry]
        rw [hkeys] at h1
        exact (((BigSepL.bigSepL_cons (PROP := IProp GF)
          (Φ := fun _ e => InterpAbsInEntry env ctx bridge L γt slotRes U m_proj e)).trans
          (BI.sep_congr .rfl (BigSepL.bigSepL_nil (PROP := IProp GF)))).trans BI.sep_emp).symm.trans h1
      iapply hR'_eq.2; iexact Hb_sub
    ihave Hentry_fix := hfix_entry $$ Hbag_hd
    ihave HA_anc' := dagEnd_partialApplyMap m_proj hentries (hout_nil hin_eq) hsc_e hsc_h
      hnone_pre_suf hnone_wires hnone_edge $$ Hentry_fix [HA_anc]
    · irevert HA_anc; rw [hA_id]; iintro HA_anc; iexact HA_anc
    have hrem_congr :
        ([∗list] B ∈ (Ω_cur.removeAbs ancId).abs,
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_cur edges B (F_cur B.id)) ⊢@{IProp GF}
        ([∗list] B ∈ (Ω_cur.removeAbs ancId).abs,
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx
            (env_cur.partialApplyMap ancId m_proj) edges B (F₁ B.id)) := by
      refine dagEnd_bigSepL_mono fun B hB => ?_
      have hne : B.id ≠ ancId := fun he => by have hb := (List.mem_filter.mp hB).2; simp [he] at hb
      simp only [F₁, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact OwnAbsDagEntry_congr_back
        (by simp [SymExecEnv.partialApplyMap, SymExecEnv.insertBack, hne])
    ihave Hrem' := hrem_congr $$ Hrem
    have Hrem_upd_ent :
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx
            (env_cur.partialApplyMap A_anc.id m_proj) edges { A_anc with entries := pre ++ suf }
            (dagEndDropAt pre.length (F_cur ancId)) -∗
        ([∗list] B ∈ (Ω_cur.removeAbs ancId).abs,
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx
            (env_cur.partialApplyMap ancId m_proj) edges B (F₁ B.id)) -∗
        ([∗list] B ∈ (Ω_cur.updateAbsEntries ancId (pre ++ suf)).abs,
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx
            (env_cur.partialApplyMap ancId m_proj) edges B (F₁ B.id)) := by
      iintro Hha Hrm
      iapply (BigSepL.bigSepL_perm (PROP := IProp GF)
        (cntPerm_updateAbsEntries_of_findAbs? (pre ++ suf) hanc huniq)).2
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
      isplitl [Hha]
      · have hF₁_eq : F₁ { A_anc with entries := pre ++ suf }.id = dagEndDropAt pre.length (F_cur ancId) := by
          simp [F₁, hA_id]
        rw [hF₁_eq]; irevert Hha; rw [hA_id]; iintro Hha; iexact Hha
      · iexact Hrm
    ihave Hrem_upd := Hrem_upd_ent $$ HA_anc' Hrem'
    simp only [List.map_cons, List.foldl_cons]
    icases dagEnd_applyProjList_fold m_out hsc_e hsc_h hrest hnd_id₁ hF₁ (fun _ => hR_nd₁) (fun _ => hdisj₁)
        (fun x hx => hcoh x (.tail _ hx)) $$ Hbags_tl Hrem_upd with ⟨%F_proj, %⟨hF_p, hzip_p, hshr_p, hact_p⟩, Hout_p⟩
    iexists F_proj
    isplitr
    · ipureintro
      refine ⟨hF_p, fun B hB B₀ hB₀ hid => ?_, fun B hB B₀ hB₀ hid => ?_, fun B hB B₀ hB₀ hid p hp hp_act => ?_⟩
      · obtain ⟨B₁, hB₁, hid₁, _, _⟩ := (dagEndProjLinkList_mem_id_parents hrest).1 B hB
        rw [hzip_p B hB B₁ hB₁ hid₁.symm]
        rcases List.mem_cons.mp ((cntPerm_updateAbsEntries_of_findAbs? (pre ++ suf) hanc huniq).subset hB₁) with
          rfl | hrem
        · have hB₀_eq : B₀ = A_anc :=
            dagEnd_abs_eq_of_id_eq hnd_id hB₀ hA_mem (hid.symm.trans hid₁.symm)
          subst hB₀_eq
          have hact : e_rm.isActiveLoan = true := by rcases hin_eq with rfl | rfl <;> rfl
          have hlen_ent : (pre ++ [e_rm] ++ suf).length = (F_cur ancId).length := by
            rw [← hentries, ← hA_id]; exact hF B₀ hB₀
          simp only [F₁, hA_id, beq_self_eq_true, ↓reduceIte]
          rw [hentries]
          exact dagEnd_zip_filter_dropAt pre suf e_rm (F_cur ancId) hlen_ent hact
        · have hne : B₁.id ≠ ancId := fun he => by have hb := (List.mem_filter.mp hrem).2; simp [he] at hb
          have hB₀_eq : B₀ = B₁ := dagEnd_abs_eq_of_id_eq hnd_id hB₀ (List.mem_filter.mp hrem).1 (hid.symm.trans hid₁.symm)
          subst hB₀_eq
          simp only [F₁, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      · obtain ⟨B₁, hB₁, hid₁, _, _⟩ := (dagEndProjLinkList_mem_id_parents hrest).1 B hB
        rw [hshr_p B hB B₁ hB₁ hid₁.symm]
        rcases List.mem_cons.mp ((cntPerm_updateAbsEntries_of_findAbs? (pre ++ suf) hanc huniq).subset hB₁) with
          rfl | hrem
        · have hB₀_eq : B₀ = A_anc :=
            dagEnd_abs_eq_of_id_eq hnd_id hB₀ hA_mem (hid.symm.trans hid₁.symm)
          subst hB₀_eq
          have hnot_shr : e_rm.isLoanShr = false := by rcases hin_eq with rfl | rfl <;> rfl
          have hlen_ent : (pre ++ [e_rm] ++ suf).length = (F_cur ancId).length := by
            rw [← hentries, ← hA_id]; exact hF B₀ hB₀
          simp only [F₁, hA_id, beq_self_eq_true, ↓reduceIte]
          rw [hentries]
          exact dagEnd_zip_filter_dropAt_of_false AbsProjEntry.isLoanShr pre suf e_rm (F_cur ancId) hlen_ent hnot_shr
        · have hne : B₁.id ≠ ancId := fun he => by have hb := (List.mem_filter.mp hrem).2; simp [he] at hb
          have hB₀_eq : B₀ = B₁ := dagEnd_abs_eq_of_id_eq hnd_id hB₀ (List.mem_filter.mp hrem).1 (hid.symm.trans hid₁.symm)
          subst hB₀_eq
          simp only [F₁, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      · obtain ⟨B₁, hB₁, hid₁, _, _⟩ := (dagEndProjLinkList_mem_id_parents hrest).1 B hB
        rcases hact_p B hB B₁ hB₁ hid₁.symm p hp hp_act with hp₁ | hnone
        · rcases List.mem_cons.mp ((cntPerm_updateAbsEntries_of_findAbs? (pre ++ suf) hanc huniq).subset hB₁) with
            rfl | hrem
          · have hB₀_eq : B₀ = A_anc :=
              dagEnd_abs_eq_of_id_eq hnd_id hB₀ hA_mem (hid.symm.trans hid₁.symm)
            subst hB₀_eq
            have hlen_ent : (pre ++ [e_rm] ++ suf).length = (F_cur ancId).length := by
              rw [← hentries, ← hA_id]; exact hF B₀ hB₀
            simp only [F₁, hA_id, beq_self_eq_true, ↓reduceIte] at hp₁
            rw [hentries, hA_id]
            exact Or.inl (dagEnd_zip_dropAt_mem pre suf e_rm (F_cur ancId) hlen_ent p hp₁)
          · have hne : B₁.id ≠ ancId := fun he => by have hb := (List.mem_filter.mp hrem).2; simp [he] at hb
            have hB₀_eq : B₀ = B₁ := dagEnd_abs_eq_of_id_eq hnd_id hB₀ (List.mem_filter.mp hrem).1 (hid.symm.trans hid₁.symm)
            subst hB₀_eq
            simp only [F₁, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hp₁
            exact Or.inl hp₁
        · exact Or.inr hnone
    · iexact Hout_p

theorem dagEnd_unwrap_entry
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs : List AbsEntryFrac} :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊢@{IProp GF}
      ∃ held : IProp GF,
        held ∗
        InterpAbsDagWand env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx
          A fs (env_exec.backs A.id) held (edgesExtraIn edges A.id) (edgesExtraOut edges A.id) := .rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagEnd_wf_after_endAbs
    {ctx : PolyTyCtx Eff krate fd} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)}
    {Ω Ω_proj Ω_fin : SymState} {aid : AbsId} {A : RegionAbs}
    {ex : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)}
    (hA_mem : A ∈ Ω.abs) (hAid : A.id = aid) (hpar_nil : A.parents = [])
    (hwf_c : EdgeResCtxWF Ω ectx) (hwf_e : HandoffEdgesWF Ω edges)
    (hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup)
    (hlist_proj : DagEndProjLinkList ex (Ω.removeAbs aid) Ω_proj)
    (hfin_eq : Ω_fin.abs = (Ω_proj.abs.map (RegionAbs.removeParent aid)) ∨
               (Ω_fin.abs = Ω_proj.abs ∧ ∀ C ∈ Ω.abs, aid ∉ C.parents)) :
    EdgeResCtxWF Ω_fin (ectx.clearAbs aid) ∧
    HandoffEdgesWF Ω_fin (edges.filter (fun e => e.prodId != aid)) := by
  have ⟨hfwd_mem, hbwd_mem⟩ := dagEndProjLinkList_mem_id_parents hlist_proj
  have hproj_id : Ω_proj.abs.map RegionAbs.id = (Ω.removeAbs aid).abs.map RegionAbs.id := by
    clear hfin_eq hwf_c hwf_e hfwd_mem hbwd_mem
    generalize Ω.removeAbs aid = Ω_r at hlist_proj
    induction hlist_proj with
    | nil _ => rfl
    | @cons Ωa Ωb ancId _ _ _ _ _ _ _ pre suf _ _ _ _ _ _ _ ih =>
      rw [ih, SymState.updateAbsEntries_eq_updateAbs,
        SymState.abs_map_id_updateAbs (Ω := Ωa) (f := RegionAbs.withEntries (pre ++ suf)) (fun _ _ => rfl)]
  have hmap_fin : ∀ P ∈ Ω_fin.abs, P.id ≠ aid ∧ ∃ P₀ ∈ Ω.abs, P₀.id = P.id ∧
      (∀ p, p ∈ P.parents ↔ p ∈ P₀.parents ∧ p ≠ aid) := by
    intro P hP
    rcases hfin_eq with hrm | ⟨hndep, hnoW⟩
    · rw [hrm, List.mem_map] at hP
      rcases hP with ⟨Q, hQ, rfl⟩
      obtain ⟨P₀, hP₀, hid₀, hpar₀, _⟩ := hfwd_mem Q hQ
      have hne : P₀.id ≠ aid := fun he => by have hb := (List.mem_filter.mp hP₀).2; simp [he] at hb
      refine ⟨hid₀ ▸ hne, P₀, (List.mem_filter.mp hP₀).1, hid₀, fun p => ?_⟩
      simp [RegionAbs.removeParent, hpar₀]
    · rw [hndep] at hP
      obtain ⟨P₀, hP₀, hid₀, hpar₀, _⟩ := hfwd_mem P hP
      have hne : P₀.id ≠ aid := fun he => by have hb := (List.mem_filter.mp hP₀).2; simp [he] at hb
      refine ⟨hid₀ ▸ hne, P₀, (List.mem_filter.mp hP₀).1, hid₀, fun p => ?_⟩
      exact ⟨fun hp => ⟨hpar₀.symm ▸ hp, fun heq => hnoW P₀ (List.mem_filter.mp hP₀).1 (heq ▸ hpar₀.symm ▸ hp)⟩,
        fun ⟨hp, _⟩ => hpar₀ ▸ hp⟩
  have hmap_to : ∀ P₀ ∈ Ω.abs, P₀.id ≠ aid → ∃ P ∈ Ω_fin.abs, P.id = P₀.id ∧
      (∀ p, p ∈ P.parents ↔ p ∈ P₀.parents ∧ p ≠ aid) := by
    intro P₀ hP₀ hne
    obtain ⟨Q, hQ, hid, hpar, _⟩ := hbwd_mem P₀ (List.mem_filter.mpr ⟨hP₀, bne_iff_ne.mpr hne⟩)
    rcases hfin_eq with hrm | ⟨hndep, hnoW⟩
    · refine ⟨Q.removeParent aid, hrm ▸ List.mem_map_of_mem hQ, hid, fun p => ?_⟩
      simp [RegionAbs.removeParent, hpar]
    · refine ⟨Q, hndep ▸ hQ, hid, fun p => ?_⟩
      exact ⟨fun hp => ⟨hpar.symm ▸ hp, fun heq => hnoW P₀ hP₀ (heq ▸ hpar.symm ▸ hp)⟩,
        fun ⟨hp, _⟩ => hpar ▸ hp⟩
  have hcons_filt : ∀ {bid}, bid ≠ aid →
      (∃ B₀ ∈ Ω.abs, B₀.id = bid) →
      (ectx.clearAbs aid).consumers bid = ectx.consumers bid := by
    intro bid hne ⟨B₀, hB₀, hid₀⟩
    dsimp only [EdgeResCtx.clearAbs]
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    refine List.filter_eq_self.mpr fun cid hcid => bne_iff_ne.mpr fun hcaid => ?_
    rw [hcaid] at hcid
    obtain ⟨C₀, hC₀, hc₀, hmem⟩ := ((hwf_c.2.2.1 B₀ hB₀).2 aid).mp (hid₀ ▸ hcid)
    have hCA := hwf_c.abs_unique hC₀ hA_mem (hc₀.trans hAid.symm)
    subst hCA; rw [hpar_nil] at hmem; cases hmem
  have hin_ne : ∀ {bid}, bid ≠ aid → (ectx.clearAbs aid).inWiresOf bid = ectx.inWiresOf bid := by
    intro bid hne; simp [EdgeResCtx.inWiresOf, EdgeResCtx.clearAbs, hne]
  have hout_ne : ∀ {bid}, bid ≠ aid → (ectx.clearAbs aid).outWiresOf bid = ectx.outWiresOf bid := by
    intro bid hne; simp [EdgeResCtx.outWiresOf, EdgeResCtx.clearAbs, hne]
  have hret_ne : ∀ {bid}, bid ≠ aid → (ectx.clearAbs aid).retiredWires bid = ectx.retiredWires bid := by
    intro bid hne; simp [EdgeResCtx.clearAbs, hne]
  have hwf_c' : EdgeResCtxWF Ω_fin (ectx.clearAbs aid) := by
    have hnd_fin : (Ω_fin.abs.map RegionAbs.id).Nodup := by
      rcases hfin_eq with hrm | ⟨hndep, _⟩
      · rw [hrm, List.map_map]; simpa [Function.comp_def, hproj_id] using hnd_rem
      · rw [hndep, hproj_id]; exact hnd_rem
    refine ⟨hnd_fin, hwf_c.2.1, fun P hP => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨hne_p, P₀, hP₀, hid₀, _⟩ := hmap_fin P hP
      have ⟨hnd_p, hiff_p⟩ := hwf_c.2.2.1 P₀ hP₀
      rw [hcons_filt hne_p ⟨P₀, hP₀, hid₀⟩]
      refine ⟨hid₀ ▸ hnd_p, fun cid => ?_⟩
      rw [← hid₀]; refine (hiff_p cid).trans ⟨?_, ?_⟩
      · rintro ⟨C₀, hC₀, hcid, hmem⟩
        have hne_c : C₀.id ≠ aid := fun he => by
          have hCA := hwf_c.abs_unique hC₀ hA_mem (he.trans hAid.symm)
          subst hCA; rw [hpar_nil] at hmem; cases hmem
        obtain ⟨C, hC, hid_c, hpar_c⟩ := hmap_to C₀ hC₀ hne_c
        exact ⟨C, hC, hid_c.trans hcid, (hpar_c P₀.id).mpr ⟨hmem, fun heq =>
          absurd (hid₀.symm.trans heq) hne_p⟩⟩
      · rintro ⟨C, hC, hcid, hmem⟩
        obtain ⟨_, C₀, hC₀, hid_c, hpar_c⟩ := hmap_fin C hC
        exact ⟨C₀, hC₀, hid_c.trans hcid, ((hpar_c P₀.id).mp hmem).1⟩
    · intro P hP k hk
      obtain ⟨hne_p, P₀, hP₀, hid₀, _⟩ := hmap_fin P hP
      rw [hret_ne hne_p] at hk
      have ⟨hkt, hkd_in, hkd_out⟩ := hwf_c.2.2.2.1 P₀ hP₀ k (hid₀ ▸ hk)
      refine ⟨hkt, fun B hB p hp => ?_, fun B hB p hp => ?_⟩
      · obtain ⟨hne_b, B₀, hB₀, hidB₀, _⟩ := hmap_fin B hB
        rw [hin_ne hne_b] at hp
        exact hkd_in B₀ hB₀ p (hidB₀ ▸ hp)
      · obtain ⟨hne_b, B₀, hB₀, hidB₀, _⟩ := hmap_fin B hB
        rw [hout_ne hne_b] at hp
        exact hkd_out B₀ hB₀ p (hidB₀ ▸ hp)
    · rw [List.map_flatMap]
      refine dagEnd_flatMap_nodup_of_sublist RegionAbs.id (fun A => ((ectx.clearAbs aid).inWiresOf A.id).map Prod.fst)
          (fun A => (ectx.inWiresOf A.id).map Prod.fst) Ω_fin.abs Ω.abs hnd_fin (fun P hP => ?_) ?_
      · obtain ⟨hne_p, P₀, hP₀, hid₀, _⟩ := hmap_fin P hP
        rw [hin_ne hne_p]
        exact ⟨P₀, hP₀, hid₀, hid₀ ▸ List.Sublist.refl _⟩
      · rw [← List.map_flatMap]; exact hwf_c.2.2.2.2.1
    · rw [List.map_flatMap]
      refine dagEnd_flatMap_nodup_of_sublist RegionAbs.id (fun A => ((ectx.clearAbs aid).outWiresOf A.id).map Prod.fst)
          (fun A => (ectx.outWiresOf A.id).map Prod.fst) Ω_fin.abs Ω.abs hnd_fin (fun P hP => ?_) ?_
      · obtain ⟨hne_p, P₀, hP₀, hid₀, _⟩ := hmap_fin P hP
        rw [hout_ne hne_p]
        exact ⟨P₀, hP₀, hid₀, hid₀ ▸ List.Sublist.refl _⟩
      · rw [← List.map_flatMap]; exact hwf_c.2.2.2.2.2.1
    · intro A₁ hA₁ B₁ hB₁ p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hne_1, A₀, hA₀, hidA₀, _⟩ := hmap_fin A₁ hA₁
      obtain ⟨hne_2, B₀, hB₀, hidB₀, _⟩ := hmap_fin B₁ hB₁
      rw [hin_ne hne_1] at hp₁; rw [hout_ne hne_2] at hp₂
      exact hwf_c.2.2.2.2.2.2.1 A₀ hA₀ B₀ hB₀ p₁ (hidA₀ ▸ hp₁) p₂ (hidB₀ ▸ hp₂) heq
    · intro bid hfb
      by_cases hba : bid = aid
      · subst hba; exact ectx.clearAbs_isClearedAt_self bid
      · have hfb_orig : Ω.AbsIdFresh bid := fun ⟨P₀, hP₀, hid₀⟩ => by
          obtain ⟨P, hP, hid, _⟩ := hmap_to P₀ hP₀ (hid₀ ▸ hba)
          exact hfb ⟨P, hP, hid.trans hid₀⟩
        have hc := hwf_c.fresh_isClearedAt bid hfb_orig
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [EdgeResCtx.clearAbs]; simp [hba, hc.1]
        · dsimp only [EdgeResCtx.clearAbs]; simp [hba, hc.2.1]
        · dsimp only [EdgeResCtx.clearAbs]; simp [hba, hc.2.2.1]
        · dsimp only [EdgeResCtx.clearAbs]; simp [hba, hc.2.2.2.1]
        · dsimp only [EdgeResCtx.clearAbs]; simp [hba, hc.2.2.2.2.1]
        · dsimp only [EdgeResCtx.clearAbs]; simp [hba, hc.2.2.2.2.2]
  have hwf_e' : HandoffEdgesWF Ω_fin (edges.filter (fun e => e.prodId != aid)) := fun e he => by
    have hfm := List.mem_filter.mp he
    have hne_p : e.prodId ≠ aid := bne_iff_ne.mp hfm.2
    obtain ⟨hs, ⟨P₀, hP₀, hp⟩, ⟨C₀, hC₀, hc, hmem⟩⟩ := hwf_e e hfm.1
    have hne_c : C₀.id ≠ aid := fun heq => by
      have hCA := hwf_c.abs_unique hC₀ hA_mem (heq.trans hAid.symm)
      subst hCA; rw [hpar_nil] at hmem; cases hmem
    obtain ⟨P, hP, hid_p, _⟩ := hmap_to P₀ hP₀ (hp ▸ hne_p)
    obtain ⟨C, hC, hid_c, hpar_c⟩ := hmap_to C₀ hC₀ hne_c
    exact ⟨hs, ⟨P, hP, hid_p.trans hp⟩,
      ⟨C, hC, hid_c.trans hc, (hpar_c e.prodId).mpr ⟨hmem, hne_p⟩⟩⟩
  exact ⟨hwf_c', hwf_e'⟩


theorem dagEnd_perm_filter {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => .refl []
  | x :: xs => by
    have ih := dagEnd_perm_filter p xs
    by_cases hp : p x = true
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact .cons x ih
    · have hpf : p x = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons x ih).trans List.perm_middle.symm

theorem dagEndProjLinkList_map_id
    {ex : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)}
    {Ω₁ Ω₂ : SymState} (h : DagEndProjLinkList ex Ω₁ Ω₂) :
    Ω₂.abs.map RegionAbs.id = Ω₁.abs.map RegionAbs.id := by
  induction h with
  | nil _ => rfl
  | @cons Ωa Ωb ancId _ _ _ _ _ _ _ pre suf _ _ _ _ _ _ _ ih =>
    rw [ih, SymState.updateAbsEntries_eq_updateAbs,
      SymState.abs_map_id_updateAbs (Ω := Ωa) (f := RegionAbs.withEntries (pre ++ suf)) (fun _ _ => rfl)]

theorem dagEndProjLinkList_filter_parents (aid : AbsId)
    {ex : List (AbsId × SymId × List RegionVar × SymTy × List RegionVar × SymTy)}
    {Ω₁ Ω₂ : SymState} (h : DagEndProjLinkList ex Ω₁ Ω₂) :
    (Ω₂.abs.filter (fun C => C.parents.contains aid)).map RegionAbs.id =
      (Ω₁.abs.filter (fun C => C.parents.contains aid)).map RegionAbs.id := by
  induction h with
  | nil _ => rfl
  | @cons Ωa Ωb ancId _ _ _ _ _ _ _ pre suf _ _ _ _ _ _ _ ih =>
    rw [ih]
    dsimp only [SymState.updateAbsEntries]
    generalize Ωa.abs = xs
    induction xs with
    | nil => rfl
    | cons B Bs ihb =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h1 : B.id == ancId
      · simp only [h1, ↓reduceIte]
        by_cases h2 : B.parents.contains aid = true
        · simp only [h2, ↓reduceIte, List.map_cons, ihb]
        · have h2f : B.parents.contains aid = false := Bool.eq_false_iff.mpr h2
          simp only [h2f, Bool.false_eq_true, ↓reduceIte, ihb]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : B.parents.contains aid = true
        · simp only [h2, ↓reduceIte, List.map_cons, ihb]
        · have h2f : B.parents.contains aid = false := Bool.eq_false_iff.mpr h2
          simp only [h2f, Bool.false_eq_true, ↓reduceIte, ihb]


end DagEndFire

end Aeneas.IrisWP