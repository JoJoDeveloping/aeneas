/-
  Phase-2 Soundness Helpers for `ReorgOneWithEnv.endAbsFlat` (`M51` Part 2b,
  `Aeneas.IrisWP.ReorgSoundEndAbsFlat`).

  Imports `ReorgSoundEndAbsFlatStep` (which supplies `LedgerDeposits`, `EndAbsFlatFireStep`,
  and `EndAbsFlatPhase2StepHelpers` from `ReorgSoundEndAbsFlatCore` & `OwnStateLedger`):
  - **Section 1**: Free-fraction rebuild, `CallShrWandsBag.remapAbsEntries` / `WandListWf`
      preservation (`reaf_freeFracs_and_bag_pres`), and shared/reserved fraction conservation
      (`reaf_stateShrFracSum_endAbs`).
  - **Section 2**: Top-level `CharonStateInterpBody_endAbsFlat_fire{_withExtPin}`,
      `CharonStateInterp_endAbsFlat_fire{_withExtPin}`, `mkEndAbsFlatHandler_withExtPin`,
      `EndableFlatMutResolvable` (+ step preservation), and `mkEndAbsFlatHandler_of_endable_withExtPin`.
  - **Section 3**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.ReorgSoundEndAbsFlatStep

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl TraitRef VariantDecl FieldDecl)
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Free-Fraction Rebuild, Bag Remap, & State-Sum Conservation -/

section EndAbsFlatPhase2Helpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem reaf_eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α), xs.eraseDups.Nodup := by
  intro xs
  have haux : ∀ (n : Nat) (ys : List α), ys.length ≤ n → ys.eraseDups.Nodup := by
    intro n; induction n with
    | zero =>
      intro ys hle
      cases ys with
      | nil => simp [List.eraseDups]
      | cons _ _ => simp at hle
    | succ n ih =>
      intro ys hle; cases ys with
      | nil => simp [List.eraseDups]
      | cons y ys =>
        rw [List.eraseDups_cons, List.nodup_cons]
        have hlen_f : (ys.filter (fun z => !(z == y))).length ≤ n := by
          have := List.length_filter_le (fun z => !(z == y)) ys
          simp only [List.length_cons] at hle; omega
        refine ⟨fun hm => ?_, ih _ hlen_f⟩
        have hf := (List.mem_filter.mp (List.mem_eraseDups.mp hm)).2
        simp at hf
  exact haux xs.length xs Nat.le.refl

private theorem reaf_absEntries_mem_zip_iff {es : List AbsProjEntry} {fs : List AbsEntryFrac}
    (hl : es.length = fs.length) (i : Nat) (e : AbsProjEntry) (f : AbsEntryFrac) :
    (es.zip fs)[i]? = some (e, f) ↔ es[i]? = some e ∧ fs[i]? = some f := by
  induction es generalizing fs i with
  | nil => cases fs with | nil => simp | cons _ _ => simp at hl
  | cons e₀ es ih => cases fs with | nil => simp at hl | cons f₀ fs =>
    simp only [List.length_cons, Nat.succ.injEq] at hl
    cases i with | zero => simp [Prod.ext_iff] | succ i' =>
      simp only [List.zip_cons_cons, List.getElem?_cons_succ]; exact ih hl i'

private theorem reaf_zip_map_fst {α β : Type _} :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length → (xs.zip ys).map Prod.fst = xs
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by simp only [List.length_cons, Nat.succ.injEq] at h; simp [reaf_zip_map_fst xs ys h]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

private theorem reaf_filter_zip_map_fst {α β : Type _} (pred : α → Bool) :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      ((xs.zip ys).filter fun p => pred p.1).map Prod.fst = xs.filter pred
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.zip_cons_cons, List.filter_cons]
    split <;> simp [reaf_filter_zip_map_fst pred xs ys h]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

private def reafBuildFreeFracs :
    List (AbsProjEntry × AbsEntryFrac) → List AbsEntryFrac → List AbsEntryFrac
  | [], _ => []
  | (e, f) :: ps, frees =>
    if !e.isActiveLoan then
      match frees with
      | f_free :: frees' => f_free :: reafBuildFreeFracs ps frees'
      | [] => f :: reafBuildFreeFracs ps []
    else f :: reafBuildFreeFracs ps frees

private theorem reaf_buildFreeFracs_aux :
    ∀ (ps q : List (AbsProjEntry × AbsEntryFrac)),
      (ps.filter (fun p => !p.1.isActiveLoan)).map Prod.fst = q.map Prod.fst →
      (∀ p ∈ q, p.1.isActiveLoan = false) →
      let es := ps.map Prod.fst
      let fs_out := reafBuildFreeFracs ps (q.map Prod.snd)
      fs_out.length = ps.length ∧
      (es.zip fs_out).filter (fun p => !p.1.isActiveLoan) = q ∧
      (es.zip fs_out).filter (fun p => p.1.isLoanShr) = ps.filter (fun p => p.1.isLoanShr) ∧
      (∀ p ∈ es.zip fs_out, p.1.isActiveLoan = true → p ∈ ps)
  | [], q, hm, _ => by
    simp only [List.filter_nil, List.map_nil] at hm
    cases q with | cons _ _ => simp at hm | nil => simp [reafBuildFreeFracs]
  | (e, f) :: ps, q, hm, hq => by
    dsimp only at *
    cases hna : e.isActiveLoan with
    | false =>
      simp only [List.filter_cons, hna, Bool.not_false, ↓reduceIte, List.map_cons] at hm
      cases q with
      | nil => simp at hm
      | cons q0 q' =>
        simp only [List.map_cons, List.cons.injEq] at hm
        have he_ns : e.isLoanShr = false := by
          cases e <;> simp [AbsProjEntry.isActiveLoan, AbsProjEntry.isLoanShr] at hna ⊢
        have ih := reaf_buildFreeFracs_aux ps q' hm.2 (fun z hz => hq z (.tail _ hz))
        rcases ih with ⟨ih1, ih2, ih3, ih4⟩
        simp only [reafBuildFreeFracs, hna, Bool.not_false, ↓reduceIte, List.map_cons,
          List.zip_cons_cons, List.length_cons, ih1, List.filter_cons, he_ns, Bool.false_eq_true]
        refine ⟨trivial, ?_, ih3, fun p hp ha => ?_⟩
        · have heq_q0 : (e, q0.2) = q0 := Prod.ext hm.1 rfl
          rw [heq_q0, ih2]
        · rcases List.mem_cons.mp hp with rfl | htl
          · simp [hna] at ha
          · exact .tail _ (ih4 p htl ha)
    | true =>
      simp only [List.filter_cons, hna, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
      have ih := reaf_buildFreeFracs_aux ps q hm hq
      rcases ih with ⟨ih1, ih2, ih3, ih4⟩
      simp only [reafBuildFreeFracs, hna, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.zip_cons_cons, List.length_cons, ih1, List.filter_cons, ih2]
      refine ⟨trivial, trivial, ?_, fun p hp ha => ?_⟩
      · cases e.isLoanShr <;> simp [ih3]
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact .head _
        · exact .tail _ (ih4 p htl ha)

private def reafCountNonAct : List AbsProjEntry → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | e :: es, i + 1 => (if !e.isActiveLoan then 1 else 0) + reafCountNonAct es i

private def reafNthNonActIdx : List AbsProjEntry → Nat → Nat
  | [], _ => 0
  | e :: es, k =>
    if !e.isActiveLoan then
      match k with | 0 => 0 | k' + 1 => 1 + reafNthNonActIdx es k'
    else 1 + reafNthNonActIdx es k

private theorem reaf_countNonAct_spec :
    ∀ (ps : List (AbsProjEntry × AbsEntryFrac)) (i : Nat) (e : AbsProjEntry) (f : AbsEntryFrac),
      ps[i]? = some (e, f) → e.isActiveLoan = false →
      (ps.filter (fun p => !p.1.isActiveLoan))[reafCountNonAct (ps.map Prod.fst) i]? = some (e, f) ∧
      reafNthNonActIdx (ps.map Prod.fst) (reafCountNonAct (ps.map Prod.fst) i) = i
  | [], _, _, _, h, _ => by simp at h
  | (e₀, f₀) :: ps, 0, e, f, h, hna => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [reafCountNonAct, reafNthNonActIdx, hna]
  | (e₀, f₀) :: ps, i + 1, e, f, h, hna => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨ih1, ih2⟩ := reaf_countNonAct_spec ps i e f h hna
    simp only [List.map_cons, reafCountNonAct, List.filter_cons]
    cases h0 : e₀.isActiveLoan with
    | false =>
      simp only [h0, Bool.not_false, ↓reduceIte, Nat.one_add, List.getElem?_cons_succ, reafNthNonActIdx]
      exact ⟨ih1, by omega⟩
    | true =>
      simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, reafNthNonActIdx]
      exact ⟨ih1, by omega⟩

private theorem reaf_nthNonActIdx_spec :
    ∀ (ps : List (AbsProjEntry × AbsEntryFrac)) (k : Nat) (e : AbsProjEntry) (f : AbsEntryFrac),
      (ps.filter (fun p => !p.1.isActiveLoan))[k]? = some (e, f) →
      ps[reafNthNonActIdx (ps.map Prod.fst) k]? = some (e, f) ∧
      e.isActiveLoan = false ∧
      reafCountNonAct (ps.map Prod.fst) (reafNthNonActIdx (ps.map Prod.fst) k) = k
  | [], _, _, _, h => by simp at h
  | (e₀, f₀) :: ps, k, e, f, h => by
    simp only [List.map_cons, List.filter_cons, reafNthNonActIdx] at h ⊢
    cases h0 : e₀.isActiveLoan with
    | false =>
      simp only [h0, Bool.not_false, ↓reduceIte] at h ⊢
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [reafCountNonAct, h0]
      | succ k' =>
        simp only [List.getElem?_cons_succ] at h
        obtain ⟨ih1, ih2, ih3⟩ := reaf_nthNonActIdx_spec ps k' e f h
        dsimp only; rw [Nat.one_add]
        simp only [List.getElem?_cons_succ, reafCountNonAct, h0, Bool.not_false, ↓reduceIte]
        exact ⟨ih1, ih2, by omega⟩
    | true =>
      simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨ih1, ih2, ih3⟩ := reaf_nthNonActIdx_spec ps k e f h
      rw [Nat.one_add]
      simp only [List.getElem?_cons_succ, reafCountNonAct, h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ⟨ih1, ih2, ih3⟩

private def reafMapIdxForAbs (Ω_rem : SymState) (B : RegionAbs) (i₀ : Nat) : Nat :=
  match Ω_rem.findAbs? B.id with
  | some B₀ => reafNthNonActIdx B.entries (reafCountNonAct B₀.entries i₀)
  | none => i₀

private def reafRemapBagList {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (Ω_rem : SymState) : List RegionAbs → CallShrWandsBag T GF Eff pc S L γt → CallShrWandsBag T GF Eff pc S L γt
  | [], bag => bag
  | B :: Bs, bag => reafRemapBagList Ω_rem Bs (bag.remapAbsEntries B.id (reafMapIdxForAbs Ω_rem B))

private theorem reaf_remapBagList_props {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (Ω_rem : SymState) :
    ∀ (Bs : List RegionAbs), (Bs.map RegionAbs.id).Nodup →
    ∀ (bag : CallShrWandsBag T GF Eff pc S L γt),
      let bag' := reafRemapBagList Ω_rem Bs bag
      (bag.inv ⊢@{IProp GF} bag'.inv) ∧
      bag'.subpins = bag.subpins ∧
      bag'.relays = bag.relays ∧
      bag'.addrPins = bag.addrPins ∧
      (∀ ℓ_r, bag'.cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r) ∧
      bag'.wands.map (·.ownerAid) = bag.wands.map (·.ownerAid) ∧
      bag'.wands.map (·.retLoans) = bag.wands.map (·.retLoans) ∧
      bag'.wands.map (·.retCollected) = bag.wands.map (·.retCollected) ∧
      (∀ w ∈ bag'.wands, ∃ w₀ ∈ bag.wands, w.ownerAid = w₀.ownerAid ∧
        w.retLoans = w₀.retLoans ∧ w.retCollected = w₀.retCollected ∧
        w.parkedIn = w₀.parkedIn.map fun p =>
          if !p.isCancelled && (Bs.any fun B => B.id == p.aid) then
            match Bs.find? (fun B => B.id == p.aid) with
            | some B => { p with idx := reafMapIdxForAbs Ω_rem B p.idx }
            | none => p
          else p) ∧
      (∀ w ∈ bag.wands, ∃ w' ∈ bag'.wands, w'.ownerAid = w.ownerAid ∧
        w'.retLoans = w.retLoans ∧ w'.retCollected = w.retCollected ∧
        w'.parkedIn = w.parkedIn.map fun p =>
          if !p.isCancelled && (Bs.any fun B => B.id == p.aid) then
            match Bs.find? (fun B => B.id == p.aid) with
            | some B => { p with idx := reafMapIdxForAbs Ω_rem B p.idx }
            | none => p
          else p) := by
  intro Bs hnd; induction Bs with
  | nil =>
    intro bag
    exact ⟨.rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl,
      fun w hw => ⟨w, hw, rfl, rfl, rfl, by simp⟩,
      fun w hw => ⟨w, hw, rfl, rfl, rfl, by simp⟩⟩
  | cons B Bs ih =>
    intro bag
    rw [List.map_cons, List.nodup_cons] at hnd
    let bag₁ := bag.remapAbsEntries B.id (reafMapIdxForAbs Ω_rem B)
    obtain ⟨hinv, hsp, hrel, hadd, hcanc, hown, hret, hcol, hw_rev, hw_fwd⟩ := ih hnd.2 bag₁
    have hmap_p : ∀ p : CallParkedBorrow,
        (if !p.isCancelled && ((B :: Bs).any fun X => X.id == p.aid) then
           match (B :: Bs).find? (fun X => X.id == p.aid) with
           | some X => { p with idx := reafMapIdxForAbs Ω_rem X p.idx }
           | none => p
         else p) =
        let p₁ := if !p.isCancelled && (p.aid == B.id) then { p with idx := reafMapIdxForAbs Ω_rem B p.idx } else p
        if !p₁.isCancelled && (Bs.any fun X => X.id == p₁.aid) then
          match Bs.find? (fun X => X.id == p₁.aid) with
          | some X => { p₁ with idx := reafMapIdxForAbs Ω_rem X p₁.idx }
          | none => p₁
        else p₁ := fun p => by
      by_cases hnc : p.isCancelled = true
      · simp [hnc]
      · have hcf : p.isCancelled = false := Bool.eq_false_iff.mpr hnc
        simp only [hcf, Bool.not_false, Bool.true_and, List.any_cons, List.find?_cons]
        by_cases hb : p.aid = B.id
        · have hb1 : (B.id == p.aid) = true := beq_iff_eq.mpr hb.symm
          have hb2 : (p.aid == B.id) = true := beq_iff_eq.mpr hb
          have hnin : (Bs.any fun X => X.id == p.aid) = false := by
            simp only [List.any_eq_false]; intro X hX heq
            exact hnd.1 (hb ▸ (beq_iff_eq.mp heq) ▸ List.mem_map_of_mem hX)
          simp [hb1, hb2, hnin]
        · have hb1 : (B.id == p.aid) = false := beq_false_of_ne (Ne.symm hb)
          have hb2 : (p.aid == B.id) = false := beq_false_of_ne hb
          simp only [hb1, hb2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          by_cases hany : (Bs.any fun X => X.id == p.aid) = true
          · cases Bs.find? (fun X => X.id == p.aid) <;> simp [hcf, hany]
          · have hanyf : (Bs.any fun X => X.id == p.aid) = false := Bool.eq_false_iff.mpr hany
            simp [hcf, hanyf]
    refine ⟨(bag.remapAbsEntries_inv B.id (reafMapIdxForAbs Ω_rem B)).2.trans hinv,
      hsp, hrel, hadd, fun ℓ => (hcanc ℓ).trans (bag.remapAbsEntries_cancelledFracSym B.id (reafMapIdxForAbs Ω_rem B) ℓ),
      hown.trans (by simp only [bag₁, CallShrWandsBag.remapAbsEntries, List.map_map]; rfl),
      hret.trans (by simp only [bag₁, CallShrWandsBag.remapAbsEntries, List.map_map]; rfl),
      hcol.trans (by simp only [bag₁, CallShrWandsBag.remapAbsEntries, List.map_map]; rfl),
      fun w hwm => ?_, fun w₀ hw₀ => ?_⟩
    · obtain ⟨w₁, hw₁, ho1, hr1, hc1, hp1⟩ := hw_rev w hwm
      simp only [bag₁, CallShrWandsBag.remapAbsEntries, List.mem_map] at hw₁
      rcases hw₁ with ⟨w₀, hw₀, rfl⟩
      refine ⟨w₀, hw₀, ho1, hr1, hc1, ?_⟩
      rw [hp1, List.map_map]; apply List.map_congr_left; intro p _; exact (hmap_p p).symm
    · have hw1_mem : ({ w₀ with
          parkedIn := w₀.parkedIn.map fun p =>
            if !p.isCancelled && (p.aid == B.id) then { p with idx := reafMapIdxForAbs Ω_rem B p.idx } else p
          hinTokens := _ } : CallShrRegionWand T GF Eff pc S L γt) ∈ bag₁.wands :=
        List.mem_map_of_mem hw₀
      obtain ⟨w', hw', ho1, hr1, hc1, hp1⟩ := hw_fwd _ hw1_mem
      refine ⟨w', hw', ho1, hr1, hc1, ?_⟩
      rw [hp1, List.map_map]; apply List.map_congr_left; intro p _; exact (hmap_p p).symm

private theorem reaf_forall2_refl {α : Type _} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) : ∀ xs : List α, List.Forall₂ R xs xs
  | [] => .nil
  | x :: xs => .cons (hrefl x) (reaf_forall2_refl hrefl xs)

private theorem reaf_forall2_map_right {α : Type _} {R : α → α → Prop} (f : α → α)
    (hf : ∀ x, R x (f x)) : ∀ xs : List α, List.Forall₂ R xs (xs.map f)
  | [] => .nil
  | x :: xs => .cons (hf x) (reaf_forall2_map_right f hf xs)

private theorem reaf_forall2_trans {α : Type _} {R : α → α → Prop}
    (htr : ∀ a b c, R a b → R b c → R a c) :
    ∀ {xs ys zs : List α}, List.Forall₂ R xs ys → List.Forall₂ R ys zs → List.Forall₂ R xs zs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2 => .cons (htr _ _ _ h1 h2) (reaf_forall2_trans htr t1 t2)

private theorem reaf_remapBagList_forall₂ {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (Ω_rem : SymState) :
    ∀ (Bs : List RegionAbs) (bag : CallShrWandsBag T GF Eff pc S L γt),
      List.Forall₂ (fun w w' =>
        w'.ownerAid = w.ownerAid ∧ w'.retLoans = w.retLoans ∧ w'.retCollected = w.retCollected ∧
        (w'.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) =
          (w.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)))
        bag.wands (reafRemapBagList Ω_rem Bs bag).wands
  | [], bag => reaf_forall2_refl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) bag.wands
  | B :: Bs, bag => by
    let bag₁ := bag.remapAbsEntries B.id (reafMapIdxForAbs Ω_rem B)
    have h1 : List.Forall₂ (fun w w' =>
        w'.ownerAid = w.ownerAid ∧ w'.retLoans = w.retLoans ∧ w'.retCollected = w.retCollected ∧
        (w'.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) =
          (w.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)))
        bag.wands bag₁.wands := by
      dsimp only [bag₁, CallShrWandsBag.remapAbsEntries]
      refine reaf_forall2_map_right _ (fun w => ⟨rfl, rfl, rfl, ?_⟩) bag.wands
      rw [List.map_map]; apply List.map_congr_left; intro p _
      dsimp only [Function.comp_def]; split <;> rfl
    exact reaf_forall2_trans
      (fun _ _ _ h12 h23 =>
        ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1,
         h23.2.2.2.trans h12.2.2.2⟩)
      h1 (reaf_remapBagList_forall₂ Ω_rem Bs bag₁)

private theorem reaf_wandListWf_endAbs
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hwf_Ω : PartialStateWF krate Ω)
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hid_map : Ω'.abs.map RegionAbs.id = (Ω.removeAbs aid).abs.map RegionAbs.id)
    (hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup)
    (relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)) :
    ∀ {ws ws' : List (CallShrRegionWand T GF Eff pc S L γt)},
      CallShrWandsBag.WandListWf Ω ws relays →
      (∀ w ∈ ws, w.ownerAid ≠ aid) →
      List.Forall₂ (fun w w' =>
        w'.ownerAid = w.ownerAid ∧ w'.retLoans = w.retLoans ∧ w'.retCollected = w.retCollected ∧
        (w'.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) =
          (w.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in))) ws ws' →
      CallShrWandsBag.WandListWf Ω' ws' relays
  | [], [], _, _, .nil => trivial
  | w :: ws, w' :: ws', hwf, hne, .cons ⟨ho, hr, hc, hpk⟩ htl => by
    have ⟨_, _, _, _, _, _, _, _, _, habs_rel, _⟩ := reaf_release_spec hrel
    dsimp only [SymState.removeAbs] at habs_rel
    have hmem_fwd : ∀ {p : CallParkedBorrow}, p ∈ w'.parkedIn →
        ∃ p₀ ∈ w.parkedIn, p.isCancelled = p₀.isCancelled ∧ p.aid = p₀.aid ∧ p.ℓ_in = p₀.ℓ_in := by
      intro p hp
      have hm := List.mem_map_of_mem (f := fun p : CallParkedBorrow => (p.isCancelled, p.aid, p.ℓ_in)) hp
      rw [hpk, List.mem_map] at hm; rcases hm with ⟨p₀, hp₀, heq⟩
      exact ⟨p₀, hp₀, congrArg Prod.fst heq.symm, congrArg (fun x => x.2.1) heq.symm, congrArg (fun x => x.2.2) heq.symm⟩
    have htl_mem_full : ∀ u' ∈ ws', ∃ u ∈ ws,
        u'.ownerAid = u.ownerAid ∧ u'.retLoans = u.retLoans ∧ u'.retCollected = u.retCollected ∧
        (u'.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) =
          (u.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) := by
      intro u' hu'
      have aux : ∀ {xs ys : List (CallShrRegionWand T GF Eff pc S L γt)},
          List.Forall₂ (fun w w' =>
            w'.ownerAid = w.ownerAid ∧ w'.retLoans = w.retLoans ∧ w'.retCollected = w.retCollected ∧
            (w'.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) =
              (w.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in))) xs ys →
          ∀ y ∈ ys, ∃ x ∈ xs,
            y.ownerAid = x.ownerAid ∧ y.retLoans = x.retLoans ∧ y.retCollected = x.retCollected ∧
            (y.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) =
              (x.parkedIn.map fun p => (p.isCancelled, p.aid, p.ℓ_in)) := by
        intro xs ys hfa; induction hfa with
        | nil => intro _ h; cases h
        | cons hr_h _ ih =>
          intro y hy; rcases List.mem_cons.mp hy with rfl | htl
          · exact ⟨_, .head _, hr_h⟩
          · obtain ⟨x, hx, h⟩ := ih y htl; exact ⟨x, .tail _ hx, h⟩
      exact aux htl u' hu'
    refine ⟨by rw [hr]; exact hwf.1, ?_, ?_, ?_, ?_, by rw [hc]; exact hwf.2.2.2.2.2.1,
      by rw [hr, hc]; exact hwf.2.2.2.2.2.2.1, ?_,
      reaf_wandListWf_endAbs hwf_Ω hA huniq hrel hid_map hnd_rem relays hwf.2.2.2.2.2.2.2.2
        (fun u hu => hne u (.tail _ hu)) htl⟩
    · intro p hp u' hu' q hq
      obtain ⟨u, hu, _, hur, _, _⟩ := htl_mem_full u' hu'
      exact hwf.2.1 p (hr ▸ hp) u hu q (hur ▸ hq)
    · intro p hp
      refine ⟨fun q hq => ?_, fun u' hu' q hq => ?_⟩
      · obtain ⟨q₀, hq₀, _, _, hℓ⟩ := hmem_fwd hq
        rw [hℓ]; exact (hwf.2.2.1 p (hr ▸ hp)).1 q₀ hq₀
      · obtain ⟨u, hu, _, _, _, hup⟩ := htl_mem_full u' hu'
        have hm := List.mem_map_of_mem (f := fun p : CallParkedBorrow => (p.isCancelled, p.aid, p.ℓ_in)) hq
        rw [hup, List.mem_map] at hm; rcases hm with ⟨q₀, hq₀, heq⟩
        have hq_eq : q.ℓ_in = q₀.ℓ_in := (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
        rw [hq_eq]
        exact (hwf.2.2.1 p (hr ▸ hp)).2 u hu q₀ hq₀
    · intro p hp hnc
      obtain ⟨p₀, hp₀, hc0, ha0, _⟩ := hmem_fwd hp
      rw [ha0, ho]; exact hwf.2.2.2.1 p₀ hp₀ (hc0 ▸ hnc)
    · intro q hq hqc
      obtain ⟨q₀, hq₀, hc0, _, hℓ⟩ := hmem_fwd hq
      obtain ⟨hsrc, hown⟩ := hwf.2.2.2.2.1 q₀ hq₀ (hc0 ▸ hqc)
      refine ⟨hsrc.elim (fun ⟨B₀, hB₀, hid0, sn, hsn⟩ => ?_) (fun ⟨r, hr_r, h1⟩ => Or.inr ⟨r, hr_r, h1.trans hℓ.symm⟩),
        fun u' hu' pr hpr hnc heq => ?_⟩
      · left
        have hne_aid : B₀.id ≠ aid := fun h => hne w (.head _) (hid0.symm.trans h)
        have hB₀_rem : B₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB₀, bne_iff_ne.mpr hne_aid⟩
        rcases List.mem_map.mp (by rw [hid_map]; exact List.mem_map_of_mem hB₀_rem) with ⟨B, hB, hid⟩
        obtain ⟨B₁, hB₁, hid₁, _, _, _, _, _, hls₁, _⟩ := habs_rel B hB
        have hB₁_eq : B₁ = B₀ := dagEnd_abs_eq_of_id_eq hnd_rem hB₁ hB₀_rem (hid₁.symm.trans hid)
        rw [hB₁_eq] at hls₁
        exact ⟨B, hB, hid.trans (hid0.trans ho.symm), sn, (hls₁ q.ℓ_in sn).mpr (by rw [hℓ]; exact hsn)⟩
      · obtain ⟨u, hu, huo, hur, huc, _⟩ := htl_mem_full u' hu'
        exact huo.trans ((hown u hu pr (hur ▸ hpr) (huc ▸ hnc) (heq.trans hℓ)).trans ho.symm)
    · intro p hp hnc
      rcases hwf.2.2.2.2.2.2.2.1 p (hr ▸ hp) (hc ▸ hnc) with ⟨B₀, hB₀, hid0, sn, hsn⟩ | hrel_r
      · left
        have hne_aid : B₀.id ≠ aid := fun h => hne w (.head _) (hid0.symm.trans h)
        have hB₀_rem : B₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB₀, bne_iff_ne.mpr hne_aid⟩
        have hm : B₀.id ∈ Ω'.abs.map RegionAbs.id := by rw [hid_map]; exact List.mem_map_of_mem hB₀_rem
        rw [List.mem_map] at hm; rcases hm with ⟨B, hB, hid⟩
        obtain ⟨B₁, hB₁, hid₁, _, _, _, _, _, hls₁, _⟩ := habs_rel B hB
        have hB₁_eq : B₁ = B₀ := dagEnd_abs_eq_of_id_eq hnd_rem hB₁ hB₀_rem (hid₁.symm.trans hid)
        rw [hB₁_eq] at hls₁
        exact ⟨B, hB, hid.trans (hid0.trans ho.symm), sn, (hls₁ p.1 sn).mpr hsn⟩
      · right; exact hrel_r

private theorem reaf_freeFracs_and_bag_pres
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {F_abs F_abs' F_abs_free_u : AbsId → List AbsEntryFrac}
    {snaps : List SymVal} {complSyms : List SymId}
    (bag_u : CallShrWandsBag T GF Eff pc S L γt)
    (hwf_Ω : PartialStateWF krate Ω)
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hA_mem : A ∈ Ω.abs)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hid_map : Ω'.abs.map RegionAbs.id = (Ω.removeAbs aid).abs.map RegionAbs.id)
    (hF_len : ∀ B ∈ Ω'.abs, B.entries.length = (F_abs' B.id).length)
    (hzip_non : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan))
    (hzip_shr : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr))
    (hzip_act : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
        p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none)
    (hno_aid : ∀ w ∈ bag_u.wands, w.ownerAid ≠ aid)
    (hno_park_aid : ∀ w ∈ bag_u.wands, ∀ p ∈ w.parkedIn, p.isCancelled = false → p.aid ≠ aid)
    (hcoh_u : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free_u bag_u)
    (hpin_all : AllShrRefLoansPinned Ω' Γ_symB S L snaps complSyms) :
    let F_abs_free' : AbsId → List AbsEntryFrac := fun id =>
      match Ω'.findAbs? id, (Ω.removeAbs aid).findAbs? id with
      | some B, some B₀ =>
        reafBuildFreeFracs (B.entries.zip (F_abs' B.id))
          (((B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun p => !p.1.isActiveLoan)).map Prod.snd)
      | _, _ => F_abs' id
    let bag_fin := reafRemapBagList (Ω.removeAbs aid) Ω'.abs bag_u
    InterpAbsShrDagEager env L Γ Γ_symB S γt (fun _ => []) F_abs_free_u (Ω.removeAbs aid) -∗
    bag_u.inv -∗
    ⌜bag_fin.subpins = bag_u.subpins ∧
      bag_fin.relays = bag_u.relays ∧
      bag_fin.addrPins = bag_u.addrPins ∧
      (∀ ℓ_r, bag_fin.cancelledFracSym ℓ_r = bag_u.cancelledFracSym ℓ_r) ∧
      (∀ w ∈ bag_fin.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true) ∧
      (∀ w ∈ bag_fin.wands, ∃ w₀ ∈ bag_u.wands, w.retCollected = w₀.retCollected) ∧
      CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag_fin⌝ ∗
    InterpAbsShrDagEager env L Γ Γ_symB S γt (fun _ => []) F_abs_free' Ω' ∗
    bag_fin.inv := by
  have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup :=
    (List.nodup_cons.mp ((cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hwf_Ω.allUniqueAbs)).2
  have hnd_Ω' : (Ω'.abs.map RegionAbs.id).Nodup := hid_map ▸ hnd_rem
  have hfind_nodup : ∀ (xs : List RegionAbs), (xs.map RegionAbs.id).Nodup →
      ∀ X ∈ xs, xs.find? (fun Y => Y.id == X.id) = some X := by
    intro xs; induction xs with
    | nil => intro _ _ h; cases h
    | cons Y Ys ih =>
      intro hnd X hX; rw [List.map_cons, List.nodup_cons] at hnd; rw [List.find?_cons]
      rcases List.mem_cons.mp hX with rfl | htl
      · simp
      · have hne : (Y.id == X.id) = false := beq_false_of_ne fun h => hnd.1 (h ▸ List.mem_map_of_mem htl)
        simp [hne, ih hnd.2 X htl]
  have hfind_rem : ∀ B₀ ∈ (Ω.removeAbs aid).abs, (Ω.removeAbs aid).findAbs? B₀.id = some B₀ :=
    fun B₀ hB₀ => hfind_nodup (Ω.removeAbs aid).abs hnd_rem B₀ hB₀
  have hfind_Ω' : ∀ B ∈ Ω'.abs, Ω'.findAbs? B.id = some B :=
    fun B hB => hfind_nodup Ω'.abs hnd_Ω' B hB
  have hmatch_rem : ∀ B ∈ Ω'.abs, ∃ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id := fun B hB => by
    have hm : B.id ∈ (Ω.removeAbs aid).abs.map RegionAbs.id := by rw [← hid_map]; exact List.mem_map_of_mem hB
    rw [List.mem_map] at hm; rcases hm with ⟨B₀, hB₀, hid⟩; exact ⟨B₀, hB₀, hid.symm⟩
  have hzip_non' : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun p => !p.1.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun p => !p.1.isActiveLoan) :=
    fun B hB B₀ hB₀ hid => by
      simpa only [show (fun ((e, _) : AbsProjEntry × AbsEntryFrac) => !e.isActiveLoan) =
        (fun p => !p.1.isActiveLoan) from funext fun ⟨_, _⟩ => rfl] using hzip_non B hB B₀ hB₀ hid
  obtain ⟨hpk_in, ⟨hnd_rel, hrel_prop⟩, hloop_u, hwl_u⟩ := hcoh_u
  let F_abs_free' : AbsId → List AbsEntryFrac := fun id =>
    match Ω'.findAbs? id, (Ω.removeAbs aid).findAbs? id with
    | some B, some B₀ =>
      reafBuildFreeFracs (B.entries.zip (F_abs' B.id))
        (((B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun p => !p.1.isActiveLoan)).map Prod.snd)
    | _, _ => F_abs' id
  let bag_fin := reafRemapBagList (Ω.removeAbs aid) Ω'.abs bag_u
  have hB_aux : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (F_abs_free' B.id).length = B.entries.length ∧
      (B.entries.zip (F_abs_free' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun (e, _) => !e.isActiveLoan) ∧
      (B.entries.zip (F_abs_free' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun (e, _) => e.isLoanShr) ∧
      (∀ p ∈ B.entries.zip (F_abs_free' B.id), p.1.isActiveLoan = true →
        p ∈ B₀.entries.zip (F_abs_free_u B₀.id) ∨ p.2 = .none) := fun B hB B₀ hB₀ hid => by
    have hB₀_Ω : B₀ ∈ Ω.abs := (List.mem_filter.mp hB₀).1
    obtain ⟨_, hF₀, hFu₀, hB₀_loop⟩ := hloop_u B₀ hB₀_Ω
    have hFB := hF_len B hB
    have hfind1 := hfind_Ω' B hB
    have hfind2 := hfind_rem B₀ hB₀
    have hFree_eq : F_abs_free' B.id = reafBuildFreeFracs (B.entries.zip (F_abs' B.id))
        (((B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun p => !p.1.isActiveLoan)).map Prod.snd) := by
      dsimp only [F_abs_free']
      rw [hfind1, show (Ω.removeAbs aid).findAbs? B.id = some B₀ from by rw [hid]; exact hfind2]
    let ps := B.entries.zip (F_abs' B.id)
    let q := (B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun p => !p.1.isActiveLoan)
    have hps_fst : ps.map Prod.fst = B.entries := reaf_zip_map_fst B.entries (F_abs' B.id) hFB
    have hq_fst : q.map Prod.fst = B₀.entries.filter (fun e => !e.isActiveLoan) :=
      reaf_filter_zip_map_fst (fun e => !e.isActiveLoan) B₀.entries (F_abs_free_u B₀.id) hFu₀.symm
    have hm_fst : (ps.filter (fun p => !p.1.isActiveLoan)).map Prod.fst = q.map Prod.fst := by
      have h1 := congrArg (List.map Prod.fst) (hzip_non' B hB B₀ hB₀ hid)
      rwa [reaf_filter_zip_map_fst (fun e => !e.isActiveLoan) B₀.entries (F_abs B₀.id) hF₀.symm, ← hq_fst] at h1
    have ⟨hb1, hb2, hb3, hb4⟩ := reaf_buildFreeFracs_aux ps q hm_fst fun p hp =>
      by simpa using (List.mem_filter.mp hp).2
    rw [hps_fst] at hb2 hb3 hb4
    have hact_eq : ∀ p ∈ B₀.entries.zip (F_abs B₀.id), p.1.isActiveLoan = true → p ∈ B₀.entries.zip (F_abs_free_u B₀.id) := by
      intro ⟨e₀, f₀⟩ hmem ha₀
      obtain ⟨idx, hlt, heq_i⟩ := List.mem_iff_getElem.mp hmem
      have hget : (B₀.entries.zip (F_abs B₀.id))[idx]? = some (e₀, f₀) := by rw [List.getElem?_eq_getElem hlt, heq_i]
      rw [reaf_absEntries_mem_zip_iff hF₀.symm] at hget
      have hfree_eq : (F_abs_free_u B₀.id)[idx]? = (F_abs B₀.id)[idx]? := by
        have hbl := hB₀_loop idx e₀ hget.1
        cases e₀ with
        | borrowShr _ _ => simp [AbsProjEntry.isActiveLoan] at ha₀
        | _ => exact hbl
      have hget_f : (B₀.entries.zip (F_abs_free_u B₀.id))[idx]? = some (e₀, f₀) :=
        (reaf_absEntries_mem_zip_iff hFu₀.symm idx e₀ f₀).mpr ⟨hget.1, hfree_eq.trans hget.2⟩
      exact List.mem_of_getElem? hget_f
    refine ⟨?_, ?_, ?_, fun p hp ha => ?_⟩
    · rw [hFree_eq, hb1, List.length_zip, hFB, Nat.min_self]
    · rw [hFree_eq, hb2]
    · have hfn_ls : (fun ((e, _) : AbsProjEntry × AbsEntryFrac) => e.isLoanShr) = (fun p => p.1.isLoanShr) :=
        funext fun ⟨_, _⟩ => rfl
      rw [hfn_ls, hFree_eq, hb3, ← hfn_ls, hzip_shr B hB B₀ hB₀ hid, hfn_ls]
      clear hb1 hb2 hb3 hb4
      have hzip_f_eq : ∀ (fs₁ fs₂ : List AbsEntryFrac),
          B₀.entries.length = fs₁.length → B₀.entries.length = fs₂.length →
          (∀ (idx : Nat) (e : AbsProjEntry), B₀.entries[idx]? = some e → e.isLoanShr = true → fs₁[idx]? = fs₂[idx]?) →
          (B₀.entries.zip fs₁).filter (fun p => p.1.isLoanShr) = (B₀.entries.zip fs₂).filter (fun p => p.1.isLoanShr) := by
        intro fs₁ fs₂ hl1 hl2 heq
        suffices ∀ (k : Nat) (es' : List AbsProjEntry) (a b : List AbsEntryFrac),
            es'.length = a.length → es'.length = b.length →
            (∀ (i : Nat) (e : AbsProjEntry), es'[i]? = some e → e.isLoanShr = true → a[i]? = b[i]?) →
            (es'.zip a).filter (fun p => p.1.isLoanShr) = (es'.zip b).filter (fun p => p.1.isLoanShr) from
          this 0 B₀.entries fs₁ fs₂ hl1 hl2 heq
        intro k es'; induction es' with
        | nil => intro a b ha hb _; cases a <;> cases b <;> simp at ha hb ⊢
        | cons e es ih =>
          intro a b ha hb he; cases a with | nil => simp at ha | cons x xs => cases b with | nil => simp at hb | cons y ys =>
            simp only [List.length_cons, Nat.succ.injEq] at ha hb
            have ih' := ih xs ys ha hb fun i e' h1 h2 => he (i + 1) e' (by simpa using h1) h2
            simp only [List.zip_cons_cons, List.filter_cons]
            by_cases hls : e.isLoanShr = true
            · have hxy := he 0 e rfl hls; simp only [List.getElem?_cons_zero, Option.some.injEq] at hxy; subst hxy
              simp [hls, ih']
            · simp [hls, ih']
      exact hzip_f_eq (F_abs B₀.id) (F_abs_free_u B₀.id) hF₀.symm hFu₀.symm fun idx e he hls => by
        have hbl := hB₀_loop idx e he; cases e with | borrowShr _ _ => simp [AbsProjEntry.isLoanShr] at hls | _ => exact hbl.symm
    · rw [hFree_eq] at hp
      rcases hzip_act B hB B₀ hB₀ hid p (hb4 p hp ha) ha with hm | hn
      · exact Or.inl (hact_eq p hm ha)
      · exact Or.inr hn
  obtain ⟨hinv_rb, hsp_rb, hrel_rb, hadd_rb, hcanc_rb, hown_rb, hret_rb, hcol_rb, hw_rev_rb, hw_fwd_rb⟩ :=
    reaf_remapBagList_props (Ω.removeAbs aid) Ω'.abs hnd_Ω' bag_u
  have hfa₂ := reaf_remapBagList_forall₂ (Ω.removeAbs aid) Ω'.abs bag_u
  have hwl' := reaf_wandListWf_endAbs hwf_Ω hA huniq hrel hid_map hnd_rem bag_u.relays hwl_u hno_aid hfa₂
  have hidx_bij : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      ∀ (i₀ : Nat) (e₀ : AbsProjEntry), B₀.entries[i₀]? = some e₀ → e₀.isActiveLoan = false →
        let i := reafMapIdxForAbs (Ω.removeAbs aid) B i₀
        B.entries[i]? = some e₀ ∧
        (F_abs' B.id)[i]? = (F_abs B₀.id)[i₀]? ∧
        (F_abs_free' B.id)[i]? = (F_abs_free_u B₀.id)[i₀]? ∧
        (∀ i₀' e₀', B₀.entries[i₀']? = some e₀' → e₀'.isActiveLoan = false →
          reafMapIdxForAbs (Ω.removeAbs aid) B i₀' = i → i₀' = i₀) := by
    intro B hB B₀ hB₀ hid i₀ e₀ hget₀ hna₀
    have hB₀_Ω : B₀ ∈ Ω.abs := (List.mem_filter.mp hB₀).1
    obtain ⟨_, hF₀, hFu₀, _⟩ := hloop_u B₀ hB₀_Ω
    have hFB := hF_len B hB
    have ⟨hFu', hnon_free, _, _⟩ := hB_aux B hB B₀ hB₀ hid
    have hnon_free' : (B.entries.zip (F_abs_free' B.id)).filter (fun p => !p.1.isActiveLoan) =
        (B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun p => !p.1.isActiveLoan) := by
      simpa only [show (fun ((e, _) : AbsProjEntry × AbsEntryFrac) => !e.isActiveLoan) =
        (fun p => !p.1.isActiveLoan) from funext fun ⟨_, _⟩ => rfl] using hnon_free
    have hget_zip₀ : (B₀.entries.zip (F_abs B₀.id))[i₀]? = some (e₀, (F_abs B₀.id)[i₀]'(hF₀.symm ▸ (List.getElem?_eq_some_iff.mp hget₀).1)) :=
      (reaf_absEntries_mem_zip_iff hF₀.symm i₀ e₀ _).mpr ⟨hget₀, List.getElem?_eq_getElem _⟩
    have ⟨hc_k, hr_i0⟩ := reaf_countNonAct_spec (B₀.entries.zip (F_abs B₀.id)) i₀ e₀ _ hget_zip₀ hna₀
    rw [reaf_zip_map_fst B₀.entries (F_abs B₀.id) hF₀.symm, ← hzip_non' B hB B₀ hB₀ hid] at hc_k
    obtain ⟨hn_g, hn_na, hn_c⟩ := reaf_nthNonActIdx_spec (B.entries.zip (F_abs' B.id)) _ e₀ _ hc_k
    rw [reaf_zip_map_fst B.entries (F_abs' B.id) hFB] at hn_g hn_c
    have hmap_eq : reafMapIdxForAbs (Ω.removeAbs aid) B i₀ = reafNthNonActIdx B.entries (reafCountNonAct B₀.entries i₀) := by
      dsimp only [reafMapIdxForAbs]
      rw [show (Ω.removeAbs aid).findAbs? B.id = some B₀ from by rw [hid]; exact hfind_rem B₀ hB₀]
    have hg_pair := (reaf_absEntries_mem_zip_iff hFB _ e₀ _).mp hn_g
    have hget_zip_free₀ : (B₀.entries.zip (F_abs_free_u B₀.id))[i₀]? =
        some (e₀, (F_abs_free_u B₀.id)[i₀]'(hFu₀.symm ▸ (List.getElem?_eq_some_iff.mp hget₀).1)) :=
      (reaf_absEntries_mem_zip_iff hFu₀.symm i₀ e₀ _).mpr ⟨hget₀, List.getElem?_eq_getElem _⟩
    have ⟨hc_kf, _⟩ := reaf_countNonAct_spec (B₀.entries.zip (F_abs_free_u B₀.id)) i₀ e₀ _ hget_zip_free₀ hna₀
    rw [reaf_zip_map_fst B₀.entries (F_abs_free_u B₀.id) hFu₀.symm, ← hnon_free'] at hc_kf
    obtain ⟨hn_gf, _, _⟩ := reaf_nthNonActIdx_spec (B.entries.zip (F_abs_free' B.id)) _ e₀ _ hc_kf
    rw [reaf_zip_map_fst B.entries (F_abs_free' B.id) hFu'.symm] at hn_gf
    have hg_pair_f := (reaf_absEntries_mem_zip_iff hFu'.symm _ e₀ _).mp hn_gf
    refine ⟨by rw [hmap_eq]; exact hg_pair.1,
      by rw [hmap_eq]; exact hg_pair.2.trans (List.getElem?_eq_getElem _).symm,
      by rw [hmap_eq]; exact hg_pair_f.2.trans (List.getElem?_eq_getElem _).symm, fun i₀' e₀' hg₀' hna₀' heq_m => ?_⟩
    have hmap_eq' : reafMapIdxForAbs (Ω.removeAbs aid) B i₀' = reafNthNonActIdx B.entries (reafCountNonAct B₀.entries i₀') := by
      dsimp only [reafMapIdxForAbs]
      rw [show (Ω.removeAbs aid).findAbs? B.id = some B₀ from by rw [hid]; exact hfind_rem B₀ hB₀]
    rw [hmap_eq, hmap_eq'] at heq_m
    have hget_zip₀' : (B₀.entries.zip (F_abs B₀.id))[i₀']? = some (e₀', (F_abs B₀.id)[i₀']'(hF₀.symm ▸ (List.getElem?_eq_some_iff.mp hg₀').1)) :=
      (reaf_absEntries_mem_zip_iff hF₀.symm i₀' e₀' _).mpr ⟨hg₀', List.getElem?_eq_getElem _⟩
    have ⟨hc_k', hr_i0'⟩ := reaf_countNonAct_spec (B₀.entries.zip (F_abs B₀.id)) i₀' e₀' _ hget_zip₀' hna₀'
    rw [reaf_zip_map_fst B₀.entries (F_abs B₀.id) hF₀.symm, ← hzip_non' B hB B₀ hB₀ hid] at hc_k'
    obtain ⟨_, _, hn_c'⟩ := reaf_nthNonActIdx_spec (B.entries.zip (F_abs' B.id)) _ e₀' _ hc_k'
    rw [reaf_zip_map_fst B.entries (F_abs' B.id) hFB] at hn_c'
    rw [reaf_zip_map_fst B₀.entries (F_abs B₀.id) hF₀.symm] at hr_i0 hr_i0'
    have hcnt_eq : reafCountNonAct B₀.entries i₀' = reafCountNonAct B₀.entries i₀ := by
      rw [← hn_c', heq_m, hn_c]
    rw [← hr_i0', hcnt_eq, hr_i0]
  have hpk_in' : ∀ w ∈ bag_fin.wands, ∀ p ∈ w.parkedIn, p.isCancelled = false →
      ∃ B ∈ Ω'.abs, B.id = p.aid ∧ ∃ ty, B.entries[p.idx]? = some (.borrowShr p.ℓ_in ty) := by
    intro w hw p hp hnc
    obtain ⟨w₀, hw₀, _, _, _, hpk_w⟩ := hw_rev_rb w hw
    rw [hpk_w, List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
    have hnc0 : p₀.isCancelled = false := Bool.eq_false_iff.mpr fun h => by simp [h] at hnc
    have haid_ne : p₀.aid ≠ aid := hno_park_aid w₀ hw₀ p₀ hp₀ hnc0
    obtain ⟨B₀, hB₀, hid₀, ty, hget₀⟩ := hpk_in w₀ hw₀ p₀ hp₀ hnc0
    have hB₀_rem : B₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB₀, bne_iff_ne.mpr (hid₀ ▸ haid_ne)⟩
    have hm : B₀.id ∈ Ω'.abs.map RegionAbs.id := by rw [hid_map]; exact List.mem_map_of_mem hB₀_rem
    rw [List.mem_map] at hm; rcases hm with ⟨B, hB, hidB⟩
    have hany : (Ω'.abs.any fun X => X.id == p₀.aid) = true := List.any_eq_true.mpr ⟨B, hB, beq_iff_eq.mpr (hidB.trans hid₀)⟩
    have hfind_B : Ω'.abs.find? (fun X => X.id == p₀.aid) = some B := by
      have := hfind_Ω' B hB; dsimp only [SymState.findAbs?] at this; rwa [hidB, hid₀] at this
    simp only [hnc0, Bool.not_false, hany, Bool.and_self, ↓reduceIte, hfind_B]
    have ⟨hgB, _, _, _⟩ := hidx_bij B hB B₀ hB₀_rem hidB p₀.idx (.borrowShr p₀.ℓ_in ty) hget₀ rfl
    exact ⟨B, hB, hidB.trans hid₀, ty, hgB⟩
  have hcoh_fin : CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag_fin := by
    refine ⟨hpk_in', ⟨by rw [hrel_rb]; exact hnd_rel, fun r hr => ?_⟩, fun B hB => ?_, hrel_rb.symm ▸ hwl'⟩
    · rw [hrel_rb] at hr; obtain ⟨hnl, hsum⟩ := hrel_prop r hr
      refine ⟨fun h => hnl ((mem_allLoans_iff_containsLoan Ω r.ℓ_root).mp
        (reaf_allLoans_subset_endAbs hA_mem hrel r.ℓ_root ((mem_allLoans_iff_containsLoan Ω' r.ℓ_root).mpr h))), ?_⟩
      rwa [hcanc_rb r.ℓ_root]
    · obtain ⟨B₀, hB₀, hid⟩ := hmatch_rem B hB
      have hB₀_Ω : B₀ ∈ Ω.abs := (List.mem_filter.mp hB₀).1
      obtain ⟨hnp₀, hF₀, hFu₀, hB₀_loop⟩ := hloop_u B₀ hB₀_Ω
      have ⟨hFu', _, _, _⟩ := hB_aux B hB B₀ hB₀ hid
      refine ⟨?_, (hF_len B hB).symm, hFu', fun idx e he => ?_⟩
      · intro f hf
        obtain ⟨idx, hlt, heq_i⟩ := List.mem_iff_getElem.mp hf
        have hlen := (hF_len B hB).symm ▸ hlt
        let e₀ := B.entries[idx]'hlen
        have he₀ : B.entries[idx]? = some e₀ := List.getElem?_eq_getElem hlen
        by_cases hact : e₀.isActiveLoan = true
        · have hmem_p : (e₀, f) ∈ B.entries.zip (F_abs' B.id) := by
            have hg := (reaf_absEntries_mem_zip_iff (hF_len B hB) idx e₀ f).mpr
              ⟨he₀, by rw [List.getElem?_eq_getElem hlt, heq_i]⟩
            exact List.mem_of_getElem? hg
          rcases hzip_act B hB B₀ hB₀ hid (e₀, f) hmem_p hact with hm | rfl
          · exact hnp₀ f (List.of_mem_zip hm).2
          · intro h; cases h
        · have hna : !e₀.isActiveLoan = true := by simp [hact]
          have hmem_p : (e₀, f) ∈ (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) := by
            have hg := (reaf_absEntries_mem_zip_iff (hF_len B hB) idx e₀ f).mpr
              ⟨he₀, by rw [List.getElem?_eq_getElem hlt, heq_i]⟩
            exact List.mem_filter.mpr ⟨List.mem_of_getElem? hg, hna⟩
          rw [hzip_non B hB B₀ hB₀ hid, List.mem_filter] at hmem_p
          exact hnp₀ f (List.of_mem_zip hmem_p.1).2
      · have hfind_B : Ω'.abs.find? (fun X => X.id == B.id) = some B := hfind_Ω' B hB
        by_cases hbs : ∃ ℓ_in ty_in, e = .borrowShr ℓ_in ty_in
        · rcases hbs with ⟨ℓ_in, ty_in, rfl⟩
          dsimp only
          have hFB := hF_len B hB
          have hget_zip : (B.entries.zip (F_abs' B.id))[idx]? =
              some (.borrowShr ℓ_in ty_in, (F_abs' B.id)[idx]'(hFB ▸ (List.getElem?_eq_some_iff.mp he).1)) :=
            (reaf_absEntries_mem_zip_iff hFB idx (.borrowShr ℓ_in ty_in) _).mpr ⟨he, List.getElem?_eq_getElem _⟩
          have ⟨hc_k, hr_idx⟩ := reaf_countNonAct_spec (B.entries.zip (F_abs' B.id)) idx (.borrowShr ℓ_in ty_in) _ hget_zip rfl
          rw [reaf_zip_map_fst B.entries (F_abs' B.id) hFB] at hc_k hr_idx
          rw [hzip_non' B hB B₀ hB₀ hid] at hc_k
          obtain ⟨hn_g0, _, _⟩ := reaf_nthNonActIdx_spec (B₀.entries.zip (F_abs B₀.id)) _ (.borrowShr ℓ_in ty_in) _ hc_k
          rw [reaf_zip_map_fst B₀.entries (F_abs B₀.id) hF₀.symm] at hn_g0
          let idx₀ := reafNthNonActIdx B₀.entries (reafCountNonAct B.entries idx)
          have hget₀ := ((reaf_absEntries_mem_zip_iff hF₀.symm idx₀ (.borrowShr ℓ_in ty_in) _).mp hn_g0).1
          have ⟨hgB, hF_eq, hFu_eq, hinj⟩ := hidx_bij B hB B₀ hB₀ hid idx₀ (.borrowShr ℓ_in ty_in) hget₀ rfl
          have hmap_idx : reafMapIdxForAbs (Ω.removeAbs aid) B idx₀ = idx := by
            have hc0 := (reaf_nthNonActIdx_spec (B₀.entries.zip (F_abs B₀.id)) (reafCountNonAct B.entries idx) _ _ hc_k).2.2
            rw [reaf_zip_map_fst B₀.entries (F_abs B₀.id) hF₀.symm] at hc0
            dsimp only [reafMapIdxForAbs, idx₀]
            rw [show (Ω.removeAbs aid).findAbs? B.id = some B₀ from by rw [hid]; exact hfind_rem B₀ hB₀]
            dsimp only; rw [hc0, hr_idx]
          have hpark_eq : bag_fin.parkedActiveFracAt B.id idx = bag_u.parkedActiveFracAt B₀.id idx₀ := by
            have aux_ne : ∀ {S₀ : ShrLoanPin T GF Eff pc} {L₀ : LLBC.Loan → LLBC.Loan} {γt₀ : LLBCThreadId}
                (b : CallShrWandsBag T GF Eff pc S₀ L₀ γt₀) (aid_x bid_x : AbsId) (mf : Nat → Nat) (ix : Nat),
                bid_x ≠ aid_x → (b.remapAbsEntries aid_x mf).parkedActiveFracAt bid_x ix = b.parkedActiveFracAt bid_x ix := by
              intro S₀ L₀ γt₀ b ax bx mf ix hne; unfold CallShrWandsBag.parkedActiveFracAt CallShrWandsBag.remapAbsEntries
              congr 1; induction b.wands with | nil => rfl | cons w ws ih =>
                simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
                rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]
                by_cases hc : p.isCancelled = true
                · simp [hc]
                · have hcf : p.isCancelled = false := Bool.eq_false_iff.mpr hc
                  by_cases ha : p.aid = ax
                  · simp [hcf, ha, beq_false_of_ne hne.symm]
                  · simp [hcf, ha]
            have aux_self : ∀ {S₀ : ShrLoanPin T GF Eff pc} {L₀ : LLBC.Loan → LLBC.Loan} {γt₀ : LLBCThreadId}
                (b : CallShrWandsBag T GF Eff pc S₀ L₀ γt₀) (ax : AbsId) (mf : Nat → Nat) (ix₀ : Nat),
                (∀ w ∈ b.wands, ∀ p ∈ w.parkedIn, p.isCancelled = false → p.aid = ax → (mf p.idx == mf ix₀) = (p.idx == ix₀)) →
                (b.remapAbsEntries ax mf).parkedActiveFracAt ax (mf ix₀) = b.parkedActiveFracAt ax ix₀ := by
              intro S₀ L₀ γt₀ b ax mf ix₀ hinj_m; unfold CallShrWandsBag.parkedActiveFracAt CallShrWandsBag.remapAbsEntries
              dsimp only; rw [List.flatMap_map]; dsimp only [Function.comp_def]
              congr 1
              suffices ∀ (ws : List (CallShrRegionWand T GF Eff pc S₀ L₀ γt₀)),
                  (∀ w ∈ ws, ∀ p ∈ w.parkedIn, p.isCancelled = false → p.aid = ax → (mf p.idx == mf ix₀) = (p.idx == ix₀)) →
                  (ws.flatMap fun w =>
                    (w.parkedIn.map fun p : CallParkedBorrow =>
                      if !p.isCancelled && p.aid == ax then { p with idx := mf p.idx } else p).map fun p =>
                      if !p.isCancelled && p.aid == ax && p.idx == mf ix₀ then p.q_in.val else 0) =
                  (ws.flatMap fun w => w.parkedIn.map fun p =>
                    if !p.isCancelled && p.aid == ax && p.idx == ix₀ then p.q_in.val else 0) from
                this b.wands hinj_m
              intro ws; induction ws with | nil => intro _; rfl | cons w ws ih =>
                intro hinj_w
                simp only [List.flatMap_cons, ih (fun u hu => hinj_w u (.tail _ hu))]; congr 1
                rw [List.map_map]; apply List.map_congr_left; intro p hp; dsimp only [Function.comp_def]
                by_cases hc : p.isCancelled = true
                · simp [hc]
                · have hcf : p.isCancelled = false := Bool.eq_false_iff.mpr hc
                  by_cases ha : p.aid = ax
                  · simp [hcf, ha, hinj_w w (.head _) p hp hcf ha]
                  · simp [hcf, ha]
            have aux_list : ∀ (Bs : List RegionAbs), (Bs.map RegionAbs.id).Nodup → B ∈ Bs →
                ∀ (b : CallShrWandsBag T GF Eff pc S L γt),
                (∀ w ∈ b.wands, ∀ p ∈ w.parkedIn, p.isCancelled = false → p.aid = B.id →
                  (reafMapIdxForAbs (Ω.removeAbs aid) B p.idx == idx) = (p.idx == idx₀)) →
                (reafRemapBagList (Ω.removeAbs aid) Bs b).parkedActiveFracAt B.id idx = b.parkedActiveFracAt B.id idx₀ := by
              intro Bs hnb hBm; induction Bs with | nil => cases hBm | cons X Xs ihX =>
                intro b hb_inj; rw [List.map_cons, List.nodup_cons] at hnb
                dsimp only [reafRemapBagList]
                rcases List.mem_cons.mp hBm with rfl | htl
                · have hne_rest : ∀ (Ys : List RegionAbs) (b₀ : CallShrWandsBag T GF Eff pc S L γt),
                      (∀ Y ∈ Ys, Y.id ≠ B.id) → (reafRemapBagList (Ω.removeAbs aid) Ys b₀).parkedActiveFracAt B.id idx = b₀.parkedActiveFracAt B.id idx := by
                    intro Ys b₀ hyn; induction Ys generalizing b₀ with | nil => rfl | cons Y Ys ihY =>
                      exact (ihY _ fun z hz => hyn z (.tail _ hz)).trans (aux_ne b₀ Y.id B.id _ idx (hyn Y (.head _)).symm)
                  rw [hne_rest Xs _ fun z hz he => hnb.1 (he ▸ List.mem_map_of_mem hz), ← hmap_idx]
                  exact aux_self b B.id (reafMapIdxForAbs (Ω.removeAbs aid) B) idx₀ fun w hw p hp hcf ha => by
                    rw [hmap_idx]; exact hb_inj w hw p hp hcf ha
                · have hneX : B.id ≠ X.id := fun he => hnb.1 (he ▸ List.mem_map_of_mem htl)
                  refine (ihX hnb.2 htl _ fun w hw p hp hcf ha => ?_).trans (aux_ne b X.id B.id _ idx₀ hneX)
                  simp only [CallShrWandsBag.remapAbsEntries, List.mem_map] at hw
                  rcases hw with ⟨w₀, hw₀, rfl⟩; simp only [List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
                  by_cases hcp : p₀.isCancelled = true
                  · simp [hcp] at hcf
                  · have hcf0 : p₀.isCancelled = false := Bool.eq_false_iff.mpr hcp
                    have hne_p : p₀.aid ≠ X.id := fun hpx => by
                      simp [hcf0, hpx] at ha; exact hneX ha.symm
                    simp [hcf0, beq_false_of_ne hne_p] at ha ⊢
                    exact hb_inj w₀ hw₀ p₀ hp₀ hcf0 ha
            rw [← hid]; refine aux_list Ω'.abs hnd_Ω' hB bag_u fun w hw p hp hcf ha => ?_
            obtain ⟨B₁, hB₁, hid₁, ty₁, hget₁⟩ := hpk_in w hw p hp hcf
            have hne_aid := hno_park_aid w hw p hp hcf
            have hB₁_rem : B₁ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB₁, bne_iff_ne.mpr (hid₁ ▸ hne_aid)⟩
            have hB₁_eq : B₁ = B₀ := dagEnd_abs_eq_of_id_eq hnd_rem hB₁_rem hB₀ (hid₁.trans (ha.trans hid))
            subst hB₁_eq; rw [← hmap_idx]
            by_cases hi : p.idx = idx₀
            · simp [hi]
            · have hne_m : reafMapIdxForAbs (Ω.removeAbs aid) B p.idx ≠ reafMapIdxForAbs (Ω.removeAbs aid) B idx₀ := fun h =>
                hi (hinj p.idx (.borrowShr p.ℓ_in ty₁) hget₁ rfl h)
              simp [beq_false_of_ne hi, beq_false_of_ne hne_m]
          refine ⟨fun w hw p hp hnc he1 he2 => ?_, ?_⟩
          · obtain ⟨w₀, hw₀, _, _, _, hpk_w⟩ := hw_rev_rb w hw
            rw [hpk_w, List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
            have hnc0 : p₀.isCancelled = false := Bool.eq_false_iff.mpr fun h => by simp [h] at hnc
            have haid_ne : p₀.aid ≠ aid := hno_park_aid w₀ hw₀ p₀ hp₀ hnc0
            obtain ⟨B₁, hB₁, hid₁, ty₁, hget₁⟩ := hpk_in w₀ hw₀ p₀ hp₀ hnc0
            have hB₁_rem : B₁ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB₁, bne_iff_ne.mpr (hid₁ ▸ haid_ne)⟩
            have heq_aid : p₀.aid = B₀.id := by
              have h0 : p₀.aid = B.id := by
                revert he1; simp only [hnc0, Bool.not_false, Bool.true_and]
                split
                · cases Ω'.abs.find? (fun X => X.id == p₀.aid) <;> exact id
                · exact id
              exact h0.trans hid
            have hB₁_eq : B₁ = B₀ := dagEnd_abs_eq_of_id_eq hnd_rem hB₁_rem hB₀ (hid₁.trans heq_aid)
            subst hB₁_eq
            have hfd_B : Ω'.abs.find? (fun X => X.id == p₀.aid) = some B := by
              have := hfind_Ω' B hB; dsimp only [SymState.findAbs?] at this; rwa [heq_aid, ← hid]
            have hany : (Ω'.abs.any fun X => X.id == p₀.aid) = true :=
              List.any_eq_true.mpr ⟨B, hB, beq_iff_eq.mpr (hid.trans heq_aid.symm)⟩
            simp only [hnc0, Bool.not_false, hany, Bool.and_self, ↓reduceIte, hfd_B] at he2 ⊢
            have hi_eq : p₀.idx = idx₀ := hinj p₀.idx (.borrowShr p₀.ℓ_in ty₁) hget₁ rfl (he2.trans hmap_idx.symm)
            exact (hB₀_loop idx₀ (.borrowShr ℓ_in ty_in) hget₀).1 w₀ hw₀ p₀ hp₀ hnc0 heq_aid hi_eq
          · rw [hmap_idx] at hF_eq hFu_eq
            rw [hpark_eq, hF_eq, hFu_eq]
            exact (hB₀_loop idx₀ (.borrowShr ℓ_in ty_in) hget₀).2
        · cases hact : e.isActiveLoan with
          | false =>
            have hFB := hF_len B hB
            have hget_zip : (B.entries.zip (F_abs' B.id))[idx]? =
                some (e, (F_abs' B.id)[idx]'(hFB ▸ (List.getElem?_eq_some_iff.mp he).1)) :=
              (reaf_absEntries_mem_zip_iff hFB idx e _).mpr ⟨he, List.getElem?_eq_getElem _⟩
            have ⟨hc_k, hr_idx⟩ := reaf_countNonAct_spec (B.entries.zip (F_abs' B.id)) idx e _ hget_zip hact
            rw [reaf_zip_map_fst B.entries (F_abs' B.id) hFB] at hc_k hr_idx
            rw [hzip_non' B hB B₀ hB₀ hid] at hc_k
            obtain ⟨hn_g0, _, hc0⟩ := reaf_nthNonActIdx_spec (B₀.entries.zip (F_abs B₀.id)) _ e _ hc_k
            rw [reaf_zip_map_fst B₀.entries (F_abs B₀.id) hF₀.symm] at hn_g0 hc0
            let idx₀ := reafNthNonActIdx B₀.entries (reafCountNonAct B.entries idx)
            have hget₀ := ((reaf_absEntries_mem_zip_iff hF₀.symm idx₀ e _).mp hn_g0).1
            have ⟨_, hF_eq, hFu_eq, _⟩ := hidx_bij B hB B₀ hB₀ hid idx₀ e hget₀ hact
            have hmap_idx : reafMapIdxForAbs (Ω.removeAbs aid) B idx₀ = idx := by
              dsimp only [reafMapIdxForAbs, idx₀]
              rw [show (Ω.removeAbs aid).findAbs? B.id = some B₀ from by rw [hid]; exact hfind_rem B₀ hB₀]
              dsimp only; rw [hc0, hr_idx]
            have h0 := hB₀_loop idx₀ e hget₀
            have heq_f : (F_abs_free' B.id)[idx]? = (F_abs' B.id)[idx]? := by
              rw [← hmap_idx, hFu_eq, hF_eq]
              cases e with
              | borrowShr ℓ' ty' => exact False.elim (hbs ⟨ℓ', ty', rfl⟩)
              | _ => exact h0
            cases e with
            | borrowShr ℓ' ty' => exact False.elim (hbs ⟨ℓ', ty', rfl⟩)
            | _ => exact heq_f
          | true =>
            have hFree_eq : F_abs_free' B.id = reafBuildFreeFracs (B.entries.zip (F_abs' B.id))
                (((B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun p => !p.1.isActiveLoan)).map Prod.snd) := by
              dsimp only [F_abs_free']
              rw [hfind_Ω' B hB, show (Ω.removeAbs aid).findAbs? B.id = some B₀ from by rw [hid]; exact hfind_rem B₀ hB₀]
            have aux_act : ∀ (ps : List (AbsProjEntry × AbsEntryFrac)) (frees : List AbsEntryFrac) (i : Nat)
                (e₀ : AbsProjEntry) (f₀ : AbsEntryFrac),
                ps[i]? = some (e₀, f₀) → e₀.isActiveLoan = true → (reafBuildFreeFracs ps frees)[i]? = some f₀ := by
              intro ps; induction ps with | nil => intro _ _ _ _ h; cases h | cons p ps ih =>
                intro frees i e₀ f₀ h hp; cases i with
                | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; cases h
                          simp [reafBuildFreeFracs, hp]
                | succ i' =>
                  simp only [List.getElem?_cons_succ] at h
                  dsimp only [reafBuildFreeFracs]; split
                  · cases frees <;> simp [ih _ i' e₀ f₀ h hp]
                  · simp [ih _ i' e₀ f₀ h hp]
            have hFB := hF_len B hB
            have hlt_f : idx < (F_abs' B.id).length := hFB ▸ (List.getElem?_eq_some_iff.mp he).1
            have hg_zip : (B.entries.zip (F_abs' B.id))[idx]? = some (e, (F_abs' B.id)[idx]) :=
              (reaf_absEntries_mem_zip_iff hFB idx e _).mpr ⟨he, List.getElem?_eq_getElem hlt_f⟩
            have heq_f := aux_act _ (((B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun p => !p.1.isActiveLoan)).map Prod.snd) idx e _ hg_zip hact
            have heq_fin : (F_abs_free' B.id)[idx]? = (F_abs' B.id)[idx]? := by
              rw [hFree_eq, heq_f, List.getElem?_eq_getElem hlt_f]
            cases e with | borrowShr _ _ => simp [AbsProjEntry.isActiveLoan] at hact | _ => exact heq_fin
  have hpark_pin : ∀ w ∈ bag_fin.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true := fun w hw p hp => by
    by_cases hc : p.isCancelled = false
    · obtain ⟨B, hB, _, ty, hget⟩ := hpk_in' w hw p hp hc
      exact hpin_all.2.2.1 B hB (.borrowShr p.ℓ_in ty) (List.mem_of_getElem? hget) p.ℓ_in
        (Or.inr (by simp [AbsProjEntry.containsBorrowShrRes]))
    · have hct : p.isCancelled = true := (Bool.not_eq_false _).mp hc
      have aux_wl : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)),
          CallShrWandsBag.WandListWf Ω' ws bag_fin.relays →
          ∀ u ∈ ws, ∀ q ∈ u.parkedIn, q.isCancelled = true → (S.get? (L q.ℓ_in)).isSome = true := by
        intro ws hwl_s u hu q hq hqc; induction ws with | nil => cases hu | cons x xs ih =>
          rcases List.mem_cons.mp hu with rfl | htl
          · rcases (hwl_s.2.2.2.2.1 q hq hqc).1 with ⟨B, hB, _, sn, hsn⟩ | ⟨r, _, hr1⟩
            · exact hpin_all.2.2.1 B hB (.loanShr q.ℓ_in sn) hsn q.ℓ_in (Or.inl (by simp [AbsProjEntry.containsLoanShr]))
            · rw [← hr1, r.hL, r.hS]; rfl
          · exact ih hwl_s.2.2.2.2.2.2.2.2 htl
      exact aux_wl bag_fin.wands (hrel_rb.symm ▸ hwl') w hw p hp hct
  iintro HshrDag Hbag
  isplitr
  · ipureintro; exact ⟨hsp_rb, hrel_rb, hadd_rb, hcanc_rb, hpark_pin,
      (fun w hw => let ⟨w₀, hw₀, _, _, hrc, _⟩ := hw_rev_rb w hw; ⟨w₀, hw₀, hrc⟩), hcoh_fin⟩
  isplitl [HshrDag]
  · iapply (reaf_interpAbsShrDagEager_endAbs_step hid_map (fun B₀ hB₀ => (hloop_u B₀ (List.mem_filter.mp hB₀).1).2.2.1.symm)
      (fun B hB => (hB_aux B hB (hmatch_rem B hB).choose (hmatch_rem B hB).choose_spec.1 (hmatch_rem B hB).choose_spec.2).1.symm)
      (fun B hB B₀ hB₀ hid => (hB_aux B hB B₀ hB₀ hid).2.1)
      (fun B hB B₀ hB₀ hid => (hB_aux B hB B₀ hB₀ hid).2.2.1)
      (fun B hB B₀ hB₀ hid => (hB_aux B hB B₀ hB₀ hid).2.2.2))
    iexact HshrDag
  · iapply hinv_rb; iexact Hbag

private theorem reaf_stateShrFracSum_endAbs
    (ownsSnap : LLBC.Loan → Bool) (krate : Crate) (Γ_symB : SymBValEnv)
    (L₀ : LLBC.Loan → LLBC.Loan) (F_loc : LocalId → BorShrFracMap)
    (F_anon F_anon' : LLBC.Unnamed → BorShrFracMap) (F_abs F_abs' : AbsId → List AbsEntryFrac)
    (complSyms : List SymId) {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {newAnons : List (LLBC.Unnamed × ReafAnonKind)} {F_na : LLBC.Unnamed → BorShrFracMap}
    {shrPairs : List (AbsProjEntry × AbsEntryFrac)}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hid_map : Ω'.abs.map RegionAbs.id = (Ω.removeAbs aid).abs.map RegionAbs.id)
    (hF_rem : ∀ B₀ ∈ (Ω.removeAbs aid).abs, B₀.entries.length = (F_abs B₀.id).length)
    (hF'_len : ∀ B ∈ Ω'.abs, B.entries.length = (F_abs' B.id).length)
    (hzip_non : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan))
    (hzip_shr : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr))
    (hperm_na : Ω'.anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω.anons.toList))
    (hF_anon_old : ∀ u v, Ω.getAnon? u = some v → F_anon' u = F_anon u)
    (hF_anon_new : ∀ p ∈ newAnons, F_anon' p.1 = F_na p.1)
    (hsum_na : ∀ ℓ_v,
      (newAnons.map fun p => valShrFracSum ownsSnap L₀ (F_na p.1) ℓ_v p.2.val).sum =
        (shrPairs.map (fun p => match p.1, p.2 with
          | .borrowShr ℓ _, .shr q => if L₀ ℓ == ℓ_v then q.val else 0
          | _, _ => 0)).sum)
    (hzero_na : ∀ ℓ_v,
      (newAnons.map fun p => valSymBShrFracSum ownsSnap Γ_symB L₀ ℓ_v p.2.val).sum = 0 ∧
      (newAnons.map fun p => valResFracSum ownsSnap L₀ (F_na p.1) ℓ_v p.2.val).sum = 0)
    (hsum_A : ∀ ℓ_v,
      absEntriesSymBShrFracSum ownsSnap Γ_symB L₀ A.entries (F_abs A.id) ℓ_v = 0 ∧
      absEntriesResFracSum ownsSnap L₀ A.entries (F_abs A.id) ℓ_v = 0 ∧
      absEntriesShrFracSum ownsSnap L₀ A.entries (F_abs A.id) ℓ_v =
        (shrPairs.map (fun p => match p.1, p.2 with
          | .borrowShr ℓ _, .shr q => if L₀ ℓ == ℓ_v then q.val else 0
          | _, _ => 0)).sum) :
    ∀ ℓ_v : LLBC.Loan,
      (stateShrFracSumPhys ownsSnap krate Ω' Γ_symB L₀ F_loc F_anon' F_abs' ℓ_v complSyms +
        absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_v A.entries =
       stateShrFracSumPhys ownsSnap krate Ω Γ_symB L₀ F_loc F_anon F_abs ℓ_v complSyms) ∧
      stateResOnlyFracSum ownsSnap Ω' L₀ F_loc F_anon' F_abs' ℓ_v =
        stateResOnlyFracSum ownsSnap Ω L₀ F_loc F_anon F_abs ℓ_v := by
  have hloc := (reaf_release_spec hrel).1
  dsimp only [SymState.removeAbs] at hloc
  have hperm_abs := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  have hlist_eq : ∀ {α : Type _} (xs : List α) (f : α → Rat) (g : α → Rat),
      (∀ x ∈ xs, f x = g x) → (xs.map f).sum = (xs.map g).sum := fun _ _ _ h => reaf_rat_sum_eq _ _ _ h
  have hadd_sum : ∀ {α : Type _} (xs : List α) (f g : α → Rat),
      (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := fun xs f g => by
    induction xs with | nil => exact (Rat.add_zero 0).symm | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]; grind
  have habs_list_eq : ∀ (f' f : RegionAbs → Rat),
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id → f' B = f B₀) →
      (Ω'.abs.map f').sum = ((Ω.removeAbs aid).abs.map f).sum := fun f' f hfg => by
    have aux : ∀ (xs ys : List RegionAbs), xs.map RegionAbs.id = ys.map RegionAbs.id →
        (∀ B ∈ xs, ∀ B₀ ∈ ys, B.id = B₀.id → f' B = f B₀) → (xs.map f').sum = (ys.map f).sum := by
      intro xs; induction xs with
      | nil =>
        intro ys hm _
        cases ys with
        | nil => rfl
        | cons _ _ => simp at hm
      | cons B xs ih =>
        intro ys hm h; cases ys with | nil => simp at hm | cons B₀ ys =>
          simp only [List.map_cons, List.cons.injEq] at hm
          simp only [List.map_cons, List.sum_cons, h B (.head _) B₀ (.head _) hm.1,
            ih ys hm.2 fun X hX Y hY hid => h X (.tail _ hX) Y (.tail _ hY) hid]
    exact aux Ω'.abs (Ω.removeAbs aid).abs hid_map hfg
  intro ℓ_v
  have han_phys :
      (Ω'.anons.toList.map fun (u, v) =>
        valShrFracSum ownsSnap L₀ (F_anon' u) ℓ_v v + valSymBShrFracSum ownsSnap Γ_symB L₀ ℓ_v v).sum =
      (newAnons.map fun p => valShrFracSum ownsSnap L₀ (F_na p.1) ℓ_v p.2.val).sum +
      (Ω.anons.toList.map fun (u, v) =>
        valShrFracSum ownsSnap L₀ (F_anon u) ℓ_v v + valSymBShrFracSum ownsSnap Γ_symB L₀ ℓ_v v).sum := by
    rw [reaf_perm_sum_eq _ hperm_na, List.map_append, List.sum_append]
    congr 1
    · rw [List.map_map]; dsimp only [Function.comp_def]
      rw [hadd_sum, (hzero_na ℓ_v).1, Rat.add_zero]
      exact hlist_eq newAnons _ _ fun p hp => by rw [hF_anon_new p hp]
    · exact hlist_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => by
        dsimp only; rw [hF_anon_old u v ((Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm)]
  have han_res :
      (Ω'.anons.toList.map fun (u, v) => valResFracSum ownsSnap L₀ (F_anon' u) ℓ_v v).sum =
      (Ω.anons.toList.map fun (u, v) => valResFracSum ownsSnap L₀ (F_anon u) ℓ_v v).sum := by
    rw [reaf_perm_sum_eq _ hperm_na, List.map_append, List.sum_append, List.map_map]
    have h0 : (newAnons.map ((fun (p : LLBC.Unnamed × SymVal) =>
        valResFracSum ownsSnap L₀ (F_anon' p.1) ℓ_v p.2) ∘ fun p => (p.1, p.2.val))).sum = 0 := by
      rw [← (hzero_na ℓ_v).2]
      exact hlist_eq newAnons _ _ fun p hp => by dsimp only [Function.comp_def]; rw [hF_anon_new p hp]
    rw [h0, Rat.zero_add]
    exact hlist_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => by
      dsimp only; rw [hF_anon_old u v ((Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm)]
  have habs_phys :
      (Ω'.abs.map fun B =>
        absEntriesShrFracSum ownsSnap L₀ B.entries (F_abs' B.id) ℓ_v +
        absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_v B.entries +
        absEntriesSymBShrFracSum ownsSnap Γ_symB L₀ B.entries (F_abs' B.id) ℓ_v).sum =
      ((Ω.removeAbs aid).abs.map fun B₀ =>
        absEntriesShrFracSum ownsSnap L₀ B₀.entries (F_abs B₀.id) ℓ_v +
        absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_v B₀.entries +
        absEntriesSymBShrFracSum ownsSnap Γ_symB L₀ B₀.entries (F_abs B₀.id) ℓ_v).sum :=
    habs_list_eq _ _ fun B hB B₀ hB₀ hid => by
      have he := reaf_abs_sums_eq_of_zip_filter ownsSnap krate Γ_symB L₀ ℓ_v
        (hF'_len B hB) (hF_rem B₀ hB₀) (hzip_non B hB B₀ hB₀ hid) (hzip_shr B hB B₀ hB₀ hid)
      rw [he.1, he.2.1, he.2.2.1]
  have habs_res :
      (Ω'.abs.map fun B => absEntriesResFracSum ownsSnap L₀ B.entries (F_abs' B.id) ℓ_v).sum =
      ((Ω.removeAbs aid).abs.map fun B₀ => absEntriesResFracSum ownsSnap L₀ B₀.entries (F_abs B₀.id) ℓ_v).sum :=
    habs_list_eq _ _ fun B hB B₀ hB₀ hid =>
      (reaf_abs_sums_eq_of_zip_filter ownsSnap krate Γ_symB L₀ ℓ_v
        (hF'_len B hB) (hF_rem B₀ hB₀) (hzip_non B hB B₀ hB₀ hid) (hzip_shr B hB B₀ hB₀ hid)).2.2.2
  have hperm_abs_phys := reaf_perm_sum_eq (fun B =>
      absEntriesShrFracSum ownsSnap L₀ B.entries (F_abs B.id) ℓ_v +
      absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_v B.entries +
      absEntriesSymBShrFracSum ownsSnap Γ_symB L₀ B.entries (F_abs B.id) ℓ_v) hperm_abs
  have hperm_abs_res := reaf_perm_sum_eq (fun B =>
      absEntriesResFracSum ownsSnap L₀ B.entries (F_abs B.id) ℓ_v) hperm_abs
  simp only [List.map_cons, List.sum_cons] at hperm_abs_phys hperm_abs_res
  refine ⟨?_, ?_⟩
  · unfold stateShrFracSumPhys
    rw [hloc, han_phys, habs_phys, hperm_abs_phys, (hsum_na ℓ_v), (hsum_A ℓ_v).2.2, (hsum_A ℓ_v).1]
    grind
  · unfold stateResOnlyFracSum
    rw [hloc, han_res, habs_res, hperm_abs_res, (hsum_A ℓ_v).2.1]
    grind

/-! ## Section 2: Top-Level `endAbsFlat` Soundness & Handler Builder -/

/-- Phase-2 `CharonStateInterpBody` soundness for flat abstraction ending
    (`ReorgOneWithEnv.endAbsFlat`), parameterized over `extPin`. -/
theorem CharonStateInterpBody_endAbsFlat_fire_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {TermPost : TerminationInfo → IProp GF}
    {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hres_out :
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      ∀ p ∈ outSyms, Nonempty (sc.ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true))
    (hfresh_retired_syms : ∀ p ∈ outSyms,
      ∀ σ₀ e, wit.Γ_symB.get? σ₀ = some e →
        e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀)
    (hextPin_pres : ∀ F_abs' : AbsId → List AbsEntryFrac,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      (∀ id, wit.shrReqs id = []) →
      (∀ B ∈ Ω'.abs, B.entries.length = (F_abs' B.id).length) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
          (B₀.entries.zip (wit.F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
          (B₀.entries.zip (wit.F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
          p ∈ B₀.entries.zip (wit.F_abs B₀.id) ∨ p.2 = .none) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U wit.edges (wit.ectx.clearAbs aid) F_abs' wit.shrReqs wit.extShrRetired) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (execEndAbsBack sc.ctx aid outSyms projLinks [] env_exec) Ψ -∗
    |={⊤}=> ∃ (env' : SymExecEnv sc.ctx) (wit' : CharonStateWit sc γt Ω' env'),
      NaPool γt (↑unsyncN) ∗
      CharonStateInterpBody sc γt γf fr Ω' env' wit' extPin ∗
      Ψ env' := by
  iintro Hbody Hpool Hwp
  iunfold CharonStateInterpBody at Hbody
  icases Hbody with ⟨%hwf, %hcoh, %hinj,
    %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hAid : A.id = aid := dagEnd_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := dagEnd_findAbs?_mem hA
  have hcan := (RegionAbs.canEndNow_iff A).mp hcanEnd
  have hnl : ∀ e ∈ A.entries, e.isActiveLoan = false := (RegionAbs.hasNoLoans_iff A).mp hcan.2.1
  have hnoLoan : ∀ ℓ snap, .loanShr ℓ snap ∉ A.entries := fun ℓ snap hm =>
    absurd (hnl _ hm) (by simp [AbsProjEntry.isActiveLoan])
  obtain ⟨hloc, hstat, _, hnd_sym, _, hcl_es, hno_loc, hno_an, hid_map, habs_rel, _⟩ := reaf_release_spec hrel
  dsimp only [SymState.removeAbs] at hloc hstat hno_loc hno_an hid_map habs_rel
  obtain ⟨newAnons, hnd_na, hnone_na, hperm_na, _, hfm_na, hfilt_shr⟩ := reaf_release_borShr_filterMap hrel
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' :=
    hwf.reorgOne (.endAbsFlat hA huniq hcanEnd hnoWaiter hrel.to_release)
  have hnoInWires : wit.ectx.inWiresOf aid = [] :=
    hAid ▸ hwire.inWiresOf_nil_of_canEnd_parents_nil hA_mem hcan.1 hcan.2.2
  icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
  have hF_rem : ∀ B₀ ∈ (Ω.removeAbs aid).abs, B₀.entries.length = (wit.F_abs B₀.id).length :=
    fun B₀ hB₀ => hF_len B₀ (List.mem_filter.mp hB₀).1
  -- Step 1: Fire `InterpAbsDag_endAbsFlat_fire`
  imod (InterpAbsDag_endAbsFlat_fire hA huniq hcanEnd hnoWaiter hrel hnd_sym hnoInWires
      (fun _ => reaf_absEntries_mask_nodup_of_stateWF hwf)
      (fun _ => reaf_absEntries_proj_key_disj_of_stateWF hwf)) $$ Hdag Hpool Hwp with
    ⟨%Γ', %env', %F_abs', %⟨henv_vals, hstat_Γ, henv_io, henv_uo, hΓ'_other, _, hF'_len, hzip_non, hzip_shr, hzip_act, hnoSym_abs⟩,
     Hpool', Hdag', HoutSyms, Hψ⟩
  -- Step 2: Unpark `wit.callShrBag`, split `InterpAbsShrDagEager` at `aid`, unpark `A`, remap `F_abs_free'` & `bag_fin`
  have hΓB_free : ∀ σ, wit.Γ_symB_free.get? σ = wit.Γ_symB.get? σ := fun σ =>
    (hsymBFree.2.2 σ).1 fun s hs => by rw [hsymBFree.1] at hs; cases hs
  ihave HshrDag_sb := (InterpAbsShrDagEager_congr_ctx wit.Γ wit.Γ wit.Γ_symB_free wit.Γ_symB wit.S wit.S
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ σ _ => hΓB_free σ)
    (fun _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun _ _ _ _ _ _ => rfl)).1 $$ HshrDag
  imod (wit.callShrBag.unparkAbs_of_noLoanShr hA huniq hnoLoan hfAbsFree) $$ [Hbag Hpool'] with
    ⟨%bag_u, %parkedAct, %⟨hsp_u, hadd_u, hsub_u, hno_aid_u, hno_park_u, hp_ok, hp_sum, hcanc_u, hcoh_u, hrel_u⟩, Hpool_u, Hbag_u, Hact⟩
  · iframe Hbag Hpool'
  icases (reaf_interpAbsShrDagEager_removeAbs hA huniq (wit.shrReqsNil aid)) $$ HshrDag_sb with ⟨HA_shr0, HshrDag_rem⟩
  ihave HA_shr_full : InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt A.entries (wit.F_abs A.id) $$ [HA_shr0 Hact]
  · iapply (OwnAbsShrEntryEager.unpark_to_entriesF hA_mem hfAbsFree
      (fun p hp => let ⟨h1, h2, h3⟩ := hp_ok p hp; ⟨h1, h2.trans hAid.symm, h3⟩) (hAid ▸ hp_sum))
    isplitr [Hact]
    · rw [hAid]; iapply reaf_interpAbsEntriesF_to_ownAbsShrEntryEager_nil; iexact HA_shr0
    · iexact Hact
  have hshr_rem_eq : (fun id => if id == aid then [] else wit.shrReqs id) = (fun _ => ([] : List (LLBC.Loan × Qp))) :=
    funext fun id => by rw [wit.shrReqsNil id]; split <;> rfl
  let F_abs_free_u : AbsId → List AbsEntryFrac := fun id => if id == aid then wit.F_abs aid else wit.F_abs_free id
  ihave hshr_dag_u : InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (fun _ => []) F_abs_free_u (Ω.removeAbs aid) $$ [HshrDag_rem]
  · irevert HshrDag_rem; rw [hshr_rem_eq]; unfold InterpAbsShrDagEager
    iintro ⟨%hp, Hl⟩
    isplitr
    · ipureintro; exact hp
    iapply (BigSepL.bigSepL_mono fun {_} {B} hm => ?_) $$ Hl
    have hne : B.id ≠ aid := bne_iff_ne.mp (List.mem_filter.mp (List.mem_of_getElem? hm)).2
    simp only [F_abs_free_u, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact .rfl
  let F_abs_free' : AbsId → List AbsEntryFrac := fun id =>
    match Ω'.findAbs? id, (Ω.removeAbs aid).findAbs? id with
    | some B, some B₀ => reafBuildFreeFracs (B.entries.zip (F_abs' B.id))
        (((B₀.entries.zip (F_abs_free_u B₀.id)).filter (fun p => !p.1.isActiveLoan)).map Prod.snd)
    | _, _ => F_abs' id
  let bag_fin := reafRemapBagList (Ω.removeAbs aid) Ω'.abs bag_u
  have hpin_all_init := reaf_allShrRefLoansPinned_pres hA_mem hrel rfl hpin_all
  icases (reaf_freeFracs_and_bag_pres bag_u hwf.partialWF hA huniq hA_mem hrel hid_map hF'_len
      hzip_non hzip_shr hzip_act hno_aid_u hno_park_u hcoh_u hpin_all_init) $$ hshr_dag_u Hbag_u with
    ⟨%⟨hsp_rb, hrel_rb, hadd_rb, hcanc_rb, hpark_pin_fin, hret_col_fin, hcoh_fin⟩, HshrDag_free', Hbag_fin⟩
  -- Step 3: Build `Γ_fin` and extract raw `.borrowMut` payloads from `HoutSyms`
  icases reaf_extract_outSyms_hi sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U Γ'
      outSyms wit.Γ hnd_sym (hres_out hwf hextPin) $$ HoutSyms with ⟨%Γ_fin, %⟨hΓ_fin_other, hΓ_fin_out⟩, Hout_hi⟩
  -- Step 4: Extract `A`'s `.projBorrows` pin tokens & `.borrowShr` tokens from `HA_shr_full`
  let pbSum : LLBC.Loan → Rat := fun ℓ_p => absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p A.entries
  let posLoc : List LLBC.Loan := (wit.ledger.entries.map (·.ℓ_phys)).filter (fun ℓ_p => decide (0 < pbSum ℓ_p))
  let posAbs : List LLBC.Loan := ((wit.absLedger.entries.map (·.ℓ_phys)).filter (fun ℓ_p => decide (0 < pbSum ℓ_p))).eraseDups
  have hnd_posLoc : posLoc.Nodup := by
    have hinj_e : ∀ e₁ ∈ wit.ledger.entries, ∀ e₂ ∈ wit.ledger.entries, e₁.ℓ_phys = e₂.ℓ_phys → e₁ = e₂ := by
      intro e₁ he1 e₂ he2 heq
      have hreq := hinj.rootInj e₁.ℓ_root e₂.ℓ_root (Or.inl e₁.hostedShr) (Or.inl e₂.hostedShr) (e₁.hL.trans (heq.trans e₂.hL.symm))
      suffices haux : ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω wit.F_loc wit.F_anon wit.F_abs wit.complSyms)),
          (xs.map (·.ℓ_root)).Nodup → e₁ ∈ xs → e₂ ∈ xs → e₁ = e₂ from
        haux wit.ledger.entries wit.ledger.nodupRoot he1 he2
      intro xs; induction xs with | nil => intro _ h1 _; cases h1 | cons x xs ih =>
        intro hr h1 h2; rw [List.map_cons, List.nodup_cons] at hr
        rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
        · rfl
        · exact absurd (hreq ▸ List.mem_map_of_mem h2') hr.1
        · exact absurd (hreq.symm ▸ List.mem_map_of_mem h1') hr.1
        · exact ih hr.2 h1' h2'
    have hnd_all : ∀ xs : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω wit.F_loc wit.F_anon wit.F_abs wit.complSyms),
        (∀ e₁ ∈ xs, ∀ e₂ ∈ xs, e₁.ℓ_phys = e₂.ℓ_phys → e₁ = e₂) → (xs.map (·.ℓ_root)).Nodup → (xs.map (·.ℓ_phys)).Nodup := by
      intro xs; induction xs with | nil => exact fun _ _ => .nil | cons x xs ih =>
        intro hi hr; rw [List.map_cons, List.nodup_cons] at hr ⊢
        refine ⟨fun hm => ?_, ih (fun a ha b hb => hi a (.tail _ ha) b (.tail _ hb)) hr.2⟩
        rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
        have hxy := hi x (.head _) y (.tail _ hy) heq.symm; subst hxy
        exact hr.1 (List.mem_map_of_mem hy)
    exact (hnd_all wit.ledger.entries hinj_e wit.ledger.nodupRoot).filter _
  have hdisj_pos : ∀ ℓ₁ ∈ posLoc, ∀ ℓ₂ ∈ posAbs, ℓ₁ ≠ ℓ₂ := fun ℓ₁ h1 ℓ₂ h2 heq_l => by
    subst heq_l
    rcases List.mem_map.mp (List.mem_filter.mp h1).1 with ⟨e₁, _, rfl⟩
    rcases List.mem_map.mp (List.mem_filter.mp (List.mem_eraseDups.mp h2)).1 with ⟨e₂, _, heq⟩
    obtain ⟨B, hB, _, sn, hsn⟩ := e₂.hosted
    have hne := hinj.symAbsPhysDisj e₁.ℓ_root e₂.ℓ_root e₁.hostedShr ⟨B, hB, sn, hsn⟩
    rw [e₁.hL, e₂.hL] at hne; exact hne heq.symm
  have hnd_pos : (posLoc ++ posAbs).Nodup := List.nodup_append.mpr ⟨hnd_posLoc, reaf_eraseDups_nodup _, hdisj_pos⟩
  irevert HA_shr_full; rw [hAid]; iintro HA_shr_full
  icases reaf_absEntries_sums_A_flat sc.env wit.L wit.Γ wit.Γ_symB wit.S γt A.entries (wit.F_abs aid) hnl hcl_es $$ HA_shr_full with ⟨%hA_sums, HA_shr'⟩
  icases reaf_absProjBorrows_extract_optPinToks sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (posLoc ++ posAbs) hnd_pos A.entries (wit.F_abs aid) $$ HA_shr' with ⟨Hpins_all, HborShrs⟩
  -- Step 5: Finalize `outSyms`, allocate `newAnons` into `OwnAnonSlots`, `OwnAnonPolyVals`, & `AnonMutPayloads`
  have hborShr_congr :
      ([∗list] p ∈ (A.entries.zip (wit.F_abs aid)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
          InterpAbsEntryF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt p.1 p.2) ⊢@{IProp GF}
      ([∗list] p ∈ (A.entries.zip (wit.F_abs aid)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
          InterpAbsEntryF sc.env wit.L Γ_fin wit.Γ_symB wit.S γt p.1 p.2) := by
    apply BigSepL.bigSepL_mono; intro _ ⟨e, f⟩ hm
    have hmf := (List.mem_filter.mp (List.mem_of_getElem? hm)).2
    cases e <;> simp at hmf ⊢; exact .rfl
  ihave HborShrs' := hborShr_congr $$ HborShrs
  have hbr_flat : ∀ p ∈ outSyms, ∃ a_l1 : sc.ctx.carrier p.2.2,
      env'.vals p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.2.2 a_l1 :=
    fun p hp => let ⟨_, _, _, a_l1, _, hg, _, hbr⟩ := hΓ_fin_out p hp; ⟨a_l1, by rw [henv_vals]; exact hg, hbr⟩
  ihave Hout_vals := reaf_finalize_outSyms_ownVal sc wit.L Γ_fin wit.Γ_symB wit.S γt wit.slotRes wit.U
    Ω' env' wit.placePin outSyms (hres_out hwf hextPin) hbr_flat $$ Hout_hi
  have hzip_sp : ∀ p ∈ (A.entries.zip (wit.F_abs aid)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
      ∃ ℓ ty, p.1 = .borrowShr ℓ ty := fun ⟨e, _⟩ hp => by
    have hm := (List.mem_filter.mp hp).2; cases e <;> simp at hm; exact ⟨_, _, rfl⟩
  have hzip_np : ∀ p ∈ (A.entries.zip (wit.F_abs aid)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
      p.2 ≠ .parked := fun ⟨_, f⟩ hp =>
    (hAid ▸ (hfAbsFree.2.2.1 A hA_mem).1) f (List.of_mem_zip (List.mem_filter.mp hp).1).2
  have hzip_fm :
      newAnons.filterMap (fun p => match p.2 with | .borShr ℓ ty => some (ℓ, ty) | .borMut _ _ _ => none) =
      ((A.entries.zip (wit.F_abs aid)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false)).filterMap
        (fun p => match p.1 with | .borrowShr ℓ ty => some (ℓ, ty) | _ => none) := by
    refine hfilt_shr.trans ?_
    have aux : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac), es.length = fs.length →
        es.filterMap (fun e => match e with | .borrowShr ℓ ty => some (ℓ, ty) | _ => none) =
        ((es.zip fs).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false)).filterMap
          (fun p => match p.1 with | .borrowShr ℓ ty => some (ℓ, ty) | _ => none) := fun es => by
      induction es with | nil => intro _ _; simp | cons e es ih =>
        intro fs hl; cases fs with | nil => simp at hl | cons f fs =>
          simp only [List.length_cons, Nat.succ.injEq] at hl; cases e <;> simp [List.zip_cons_cons, ih fs hl]
    exact aux A.entries (wit.F_abs aid) (hAid ▸ hF_len A hA_mem)
  icases reaf_newAnons_interp_and_sums_modeA newAnons _ outSyms hnd_na hzip_sp hzip_np hfm_na hzip_fm
      $$ HborShrs' Hout_vals with ⟨%F_na, %llbc_na, %⟨hna_shr_sum, hna_zero⟩, Hna_vals⟩
  icases (dagEnd_bigSepL_sep newAnons _ _).2 $$ Hna_vals with ⟨Hna_toks, Hna_pays⟩
  have hΓ_an : ∀ u v, Ω.getAnon? u = some v → ∀ σ, v.containsSym σ = true → wit.Γ.get? σ = Γ_fin.get? σ :=
    fun u v hu σ hs => (hΓ_fin_other σ fun p hp heq => hno_an p hp ⟨u, v, hu, heq ▸ hs⟩).symm
  have hsnB_all : ∀ σ eb, wit.Γ_symB.get? σ = some eb →
      ∀ σ', (eb.valSym.containsSym σ' = true ∨ eb.inner.containsPlainSym σ' = true) →
        Γ_fin.get? σ' = wit.Γ.get? σ' :=
    fun σ eb hget σ' hcs' => hΓ_fin_other σ' fun p hp heq => by
      subst heq; rcases hcs' with h1 | h2
      · exact absurd (hfresh_retired_syms p hp σ eb hget).1 (by rw [h1]; simp)
      · obtain ⟨τ₀, hty⟩ := reaf_symBInner_containsPlainSymTy_of_containsPlainSym h2
        exact absurd hty ((hfresh_retired_syms p hp σ eb hget).2 τ₀)
  ihave Han_Γ := (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon Ω (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
    hΓ_an (fun _ _ _ _ _ => rfl)
    (fun _ _ _ σ e _ hget => ⟨fun _ _ => rfl, fun σ' hc => (hsnB_all σ e hget σ' hc).symm, fun _ _ => rfl⟩)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1 $$ Han
  icases reaf_alloc_newAnons_ownAnonSlots sc.env wit.L Γ_fin wit.Γ_symB wit.S γt F_na llbc_na
      newAnons Ω Ω' wit.anonTy? wit.F_anon wit.llbcAnon hnd_na hnone_na hloc hstat hperm_na
      $$ Hna_toks Han_Γ with ⟨%anonTy'?, %F_anon', %llbcAnon', %⟨_, hna_old, hna_new⟩, Han'⟩
  let anonApp'? : LLBC.Unnamed → Option TyApp := fun u => if newAnons.any (fun p => p.1 == u) then none else wit.anonApp? u
  have ht_old : ∀ u v, Ω.getAnon? u = some v →
      anonTy'? u = wit.anonTy? u ∧ anonApp'? u = wit.anonApp? u ∧ llbcAnon' u = wit.llbcAnon u := fun u v hu => by
    have hnone_u : newAnons.any (fun p => p.1 == u) = false := List.any_eq_false.mpr fun p hp heq => by
      have h := hnone_na p hp
      dsimp only [SymState.removeAbs, SymState.getAnon?] at h hu
      rw [beq_iff_eq.mp heq, hu] at h; cases h
    exact ⟨(hna_old u v hu).1, by simp [anonApp'?, hnone_u], (hna_old u v hu).2.2⟩
  have ht_new : ∀ p ∈ newAnons, anonTy'? p.1 = some p.2.ty ∧ anonApp'? p.1 = none ∧ llbcAnon' p.1 = llbc_na p.1 := fun p hp => by
    have hany_p : newAnons.any (fun q => q.1 == p.1) = true :=
      List.any_eq_true.mpr ⟨p, hp, beq_self_eq_true p.1⟩
    exact ⟨(hna_new p hp).1, by simp [anonApp'?, hany_p], (hna_new p hp).2.2⟩
  ihave Hpoly' := (reaf_ownAnonPolyVals_alloc_newAnons sc.env γt (Ω := Ω) hperm_na ht_old
    (fun p hp => ⟨(ht_new p hp).1, (ht_new p hp).2.1⟩)) $$ Hpoly
  have hsn_clean_mem := reaf_sn_clean_mem hwf.partialWF hA huniq hnl hrel hnoSym_abs
  have hsn_clean_exec : ∀ snap : SymVal, (∃ (ℓ : LLBC.Loan) (t : SymReadTarget),
      t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ τ, snap.containsSym σ = true → env'.vals σ τ = env_exec.vals σ τ := fun snap hex σ τ hcs => by
    rw [henv_vals]; exact hΓ'_other σ τ (hsn_clean_mem snap hex σ hcs)
  ihave HanonMut' := reaf_alloc_newAnons_anonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
    sc.opaqueAdts sc.sglobSig wit.placePin hwf.partialWF hwf'.partialWF hA hnl hrel henv_io
    (fun σ τ hne => by rw [henv_vals]; exact hΓ'_other σ τ hne) (henv_vals.symm ▸ hstat_Γ) hno_an
    hsn_clean_exec hperm_na ht_old ht_new $$ Hna_pays HanonMut
  -- Step 6: `SymEnvCoherence`, `SymBLeafCoherent`, conservation, & `RootShrShadowed`
  let vals_symB' : SymValEnv sc.ctx :=
    { sym := fun s τ => if outSyms.any (fun p => p.2.1 == s) then Γ' s τ else wit.vals_symB s τ
      stat := wit.vals_symB.stat }
  have hvalsB_other : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → vals_symB' σ τ = wit.vals_symB σ τ := fun σ τ hne => by
    have hf : outSyms.any (fun p => p.2.1 == σ) = false :=
      List.any_eq_false.mpr fun p hp heq => hne p hp (beq_iff_eq.mp heq)
    simp [vals_symB', hf]
  have hΓ_fin_out_coh : ∀ p ∈ outSyms, ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? p.2.2 = some H)
      (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier p.2.2),
      Γ_fin.Binds p.2.1 H a_hi ∧ Γ' p.2.1 p.2.2 = some a_l1 ∧ sc.bridge.rel p.2.2 H hres a_l1 a_hi :=
    fun p hp => let ⟨H, hres, a_hi, a_l1, hb, hg, hrel_c, _⟩ := hΓ_fin_out p hp; ⟨H, hres, a_hi, a_l1, hb, hg, hrel_c⟩
  have hcoh' := reaf_symEnvCoherence_pres (vals_symB := wit.vals_symB) (vals_symB' := vals_symB')
    hwf.partialWF hwf'.partialWF hA huniq hnl hrel
    henv_vals hstat_Γ hΓ'_other hΓ_fin_other hΓ_fin_out_coh hnoSym_abs hfresh_retired_syms rfl hvalsB_other hcoh
  have hsbLeaf' := reaf_symBLeafCoherent_pres (vals_symB := wit.vals_symB) (vals_symB' := vals_symB')
    hrel henv_vals hstat_Γ hΓ'_other hΓ_fin_other
    rfl hvalsB_other (fun s τ hhit => by change (if _ then _ else _) = _; simp [hhit]) hfresh_retired_syms hsbLeaf
  have hcons_phys : ∀ ℓ_v,
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω' wit.Γ_symB wit.L wit.F_loc F_anon' F_abs' ℓ_v wit.complSyms +
        pbSum ℓ_v =
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms :=
    fun ℓ_v => (reaf_stateShrFracSum_endAbs wit.S.ownsSnapFn sc.env.krate wit.Γ_symB wit.L wit.F_loc
      wit.F_anon F_anon' wit.F_abs F_abs' wit.complSyms hA huniq hrel hid_map hF_rem hF'_len hzip_non hzip_shr
      hperm_na (fun u v hu => (hna_old u v hu).2.1) (fun p hp => (hna_new p hp).2.1)
      (hna_shr_sum wit.S.ownsSnapFn wit.L) (hna_zero wit.S.ownsSnapFn wit.L) (fun ℓ => hAid ▸ hA_sums wit.S.ownsSnapFn wit.L ℓ) ℓ_v).1
  have hsym_res := reaf_stateShrFracSum_endAbs (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate wit.Γ_symB id
    wit.F_loc wit.F_anon F_anon' wit.F_abs F_abs' wit.complSyms hA huniq hrel hid_map hF_rem hF'_len hzip_non hzip_shr
    hperm_na (fun u v hu => (hna_old u v hu).2.1) (fun p hp => (hna_new p hp).2.1)
    (hna_shr_sum (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id) (hna_zero (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id)
    (fun ℓ => hAid ▸ hA_sums (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ)
  have hsh_pres := reaf_rootShrShadowed_pres hwf.partialWF hA huniq hnl hrel hid_map hF_rem hF'_len hzip_non hzip_shr
    (fun ℓ_v => (hsym_res ℓ_v).1) (fun ℓ_v => (hsym_res ℓ_v).2) newAnons hperm_na
  -- Step 7: Deposit pin tokens into `wit.ledger` & `wit.absLedger`
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hpins_all with ⟨Hpins_loc, Hpins_abs⟩
  have hpb_nn : ∀ ℓ_p, 0 ≤ pbSum ℓ_p := fun ℓ_p => by
    unfold pbSum absProjBorrowsShrFracSum
    refine reaf_rat_sum_nonneg _ _ fun e _ => ?_
    cases e with
    | projBorrows σ _ R =>
      dsimp only
      cases wit.Γ_symB.get? σ with
      | none => exact Rat.le_refl
      | some entry =>
        exact Rat.add_nonneg (typedValShrFracSum_nonneg sc.env.krate wit.L R ℓ_p _ _ _)
          (symBInnerFracSum_nonneg sc.env.krate wit.L R ℓ_p entry)
    | _ => exact Rat.le_refl
  have hΓ_led : ∀ e ∈ wit.ledger.entries, ∀ σ, e.snap.containsSym σ = true → Γ_fin.get? σ = wit.Γ.get? σ :=
    fun e he σ hcs => hΓ_fin_other σ fun p hp heq =>
      let ⟨h, hr⟩ := e.hosted; hsn_clean_mem e.snap ⟨e.ℓ_root, .symHole h, rfl, hr⟩ σ hcs p hp heq
  have hhost_led : ∀ ℓ_r snap, (∃ h : SymHole, h.read? Ω = some (.loanShr ℓ_r snap)) →
      ∃ h' : SymHole, h'.read? Ω' = some (.loanShr ℓ_r snap) := fun ℓ_r snap ⟨h, hr⟩ => by
    cases h with
    | localHole x C => exact ⟨.localHole x C, by simpa [SymHole.read?, SymState.getLocal?, hloc] using hr⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      have hu' : Ω'.getAnon? u = some _ := (Ω'.getAnon?_eq_some_iff_mem_toList u _).mpr
        (hperm_na.symm.subset (List.mem_append_right _ (((Ω.removeAbs aid).getAnon?_eq_some_iff_mem_toList u _).mp hu)))
      exact ⟨.anonHole u C, by simpa [SymHole.read?, hu'] using hr⟩
  have hhost_led_rev : ∀ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r → SymHoleHostedLoanShr Ω ℓ_r := fun ℓ_r ⟨h, sn, hr⟩ => by
    cases h with
    | localHole x C => exact ⟨.localHole x C, sn, by simpa [SymHole.read?, SymState.getLocal?, ← hloc] using hr⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hr; cases hu : Ω'.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u _).mp hu)) with hna | hold
      · rcases List.mem_map.mp hna with ⟨⟨_, k₀⟩, _, heq⟩; cases heq
        have hc := reaf_containsLoanShr_of_extract C k₀.val sn hr
        rw [reaf_val_containsLoanShr_bor] at hc; cases hc
      · exact ⟨.anonHole u C, sn, by simpa [SymHole.read?, (Ω.getAnon?_eq_some_iff_mem_toList u _).mpr hold] using hr⟩
  iunfold LocalShrLoanLedger.inv at Hled
  icases reaf_ledger_deposit_list pbSum hpb_nn hcons_phys hsh_pres hhost_led hsnB_all wit.ledger.entries hΓ_led
      $$ Hpins_loc Hled with ⟨%xs_led, %⟨hmr_led, hms_led, hcov_led⟩, Hled'⟩
  let ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L Γ_fin wit.Γ_symB wit.S γt Ω' wit.F_loc F_anon' F_abs' wit.complSyms :=
    { entries := xs_led, nodupRoot := by rw [hmr_led]; exact wit.ledger.nodupRoot
      covers := fun ℓ_r hr =>
        let ⟨e, he, heq_r⟩ := wit.ledger.covers ℓ_r (hhost_led_rev ℓ_r hr)
        let ⟨e', he', heq'⟩ := List.mem_map.mp (by rw [hmr_led]; exact List.mem_map_of_mem he)
        ⟨e', he', heq'.trans heq_r⟩ }
  have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup :=
    (List.nodup_cons.mp ((cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hwf.partialWF.allUniqueAbs)).2
  have hhost_abs : ∀ e_aid ℓ_r, (∃ B₀ ∈ Ω.abs, B₀.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ B₀.entries) →
      ∃ B' ∈ Ω'.abs, B'.id = e_aid ∧ ∃ sn, .loanShr ℓ_r sn ∈ B'.entries := fun e_aid ℓ_r ⟨B₀, hB₀, hid0, sn, hsn⟩ => by
    have hne : B₀.id ≠ aid := fun he => absurd (hnl _ ((hwf.partialWF.abs_eq_of_findAbs? hA hB₀ he) ▸ hsn)) (by simp [AbsProjEntry.isActiveLoan])
    have hB₀_rem : B₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB₀, bne_iff_ne.mpr hne⟩
    have hm : B₀.id ∈ Ω'.abs.map RegionAbs.id := by rw [hid_map]; exact List.mem_map_of_mem hB₀_rem
    rcases List.mem_map.mp hm with ⟨B', hB', hidB'⟩
    obtain ⟨B₁, hB₁, hid₁, _, _, _, _, _, hls₁, _⟩ := habs_rel B' hB'
    have hB₁_eq : B₁ = B₀ := dagEnd_abs_eq_of_id_eq hnd_rem hB₁ hB₀_rem (hid₁.symm.trans hidB')
    exact ⟨B', hB', hidB'.trans hid0, sn, (hB₁_eq ▸ hls₁ ℓ_r sn).mpr hsn⟩
  have hcanc_sym : ∀ ℓ_r, AbsHostedLoanShr Ω ℓ_r → bag_fin.cancelledFracSym ℓ_r = wit.callShrBag.cancelledFracSym ℓ_r :=
    fun ℓ_r ⟨B, hB, sn, hsn⟩ => (hcanc_rb ℓ_r).trans (hcanc_u ℓ_r
      (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.loanShr ℓ_r sn, hsn, by simp [AbsProjEntry.containsLoan]⟩⟩))))
  have hcov_pos_abs : ∀ e ∈ wit.absLedger.entries,
      0 < absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB id e.ℓ_root A.entries → e.ℓ_phys ∈ posAbs := fun e he hpos => by
    have hle := reaf_absProjBorrowsShrFracSum_roots_le sc.env.krate wit.Γ_symB wit.L e.ℓ_phys A.entries
      [e.ℓ_root] (by simp) (by simp [e.hL])
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero] at hle
    exact List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨List.mem_map_of_mem he,
      decide_eq_true (by have _ := hpos; have _ := hle; grind)⟩)
  icases reaf_absLedger_pbSum_deposit (shrReqs' := wit.shrReqs) A.entries wit.absLedger posAbs (reaf_eraseDups_nodup _) hcov_pos_abs
      hcanc_sym (fun ℓ_r => (hsym_res ℓ_r).1) hhost_abs
      (fun _ _ _ _ _ _ _ _ q hq => by simp [shrReqsLookup] at hq)
      (fun ℓ_r ⟨B', hB', sn, hsn⟩ => let ⟨B₀, hB₀, _, _, _, _, hsub, _⟩ := habs_rel B' hB'
        ⟨B₀, (List.mem_filter.mp hB₀).1, sn, hsub _ hsn⟩) $$ Hpins_abs HabsLed with
    ⟨%absLedger', %hcov_abs, HabsLed'⟩
  -- Step 8: Transport remaining conjuncts & repack `wit'`
  have hinj' := reaf_extRootLoanMapInj_pres hA_mem hrel hinj
  have hwire' : CharonWireCoherent Ω' env'.innerOrigin (wit.ectx.clearAbs aid) := by
    rw [henv_io]; exact reaf_wireCoherent_pres hwf.partialWF hwf'.partialWF hA huniq hnoWaiter hcan.2.2 hrel hwire
  have hpin_all' := reaf_allShrRefLoansPinned_pres hA_mem hrel hms_led hpin_all
  have huns' := reaf_unsizeReadyInv_pres hA_mem hrel huns
  have hqret' : ∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true := fun e' he' =>
    let ⟨e, he, _, _, _, _, _, _, _, _, hq⟩ := hcov_led e' he'; hq (hqret e he)
  have hlocSide' : wit.localShrSide.Covers ledger' (some bag_fin.addrPins) :=
    (hlocSide.to_none.transport_ledger fun e' he' =>
      let ⟨e, he, a1, a2, a3, a4, a5, a6, a7, a8, _⟩ := hcov_led e' he'
      ⟨e, he, a1, a2, a3, a4, a5, a6, a7, a8⟩).of_addrPins
      (by rw [hadd_rb, hadd_u]; exact hlocSide.2)
  have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some bag_fin.addrPins) :=
    AbsShrSidecar.Covers.of_addrPins (fun p hp => by
      rcases List.mem_map.mp hp with ⟨e', he', rfl⟩
      obtain ⟨e, he, h1, h2, h3, h4⟩ := hcov_abs e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ :=
        habsSide.lookup (List.mem_map_of_mem (f := fun x => (x.aid, x.ℓ_root, x.ℓ_phys, x.pin)) he)
      exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩)
      (by rw [hadd_rb, hadd_u]; exact habsSide.2)
  have hsymBFree' : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free bag_fin :=
    ⟨hsp_rb.trans (hsp_u.trans hsymBFree.1), by rw [hsp_rb, hsp_u]; exact hsymBFree.2.1,
     fun σ => by rw [hsp_rb, hsp_u]; exact hsymBFree.2.2 σ⟩
  have hextPin' := hextPin_pres F_abs' hwf wit.shrReqsNil hF'_len hzip_non hzip_shr hzip_act hextPin
  ihave Hloc' := reaf_ownLocalSlots_pres sc.env wit.L wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
    sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc hrel hΓ_fin_other hfresh_retired_syms $$ Hloc
  ihave Hbdp' := reaf_boxDerefPtrCoherence_pres sc.env fr sc.localPty? wit.llbcLoc hrel
    (fun u v hu => (hna_old u v hu).2.2) $$ Hbdp
  iunfold InterpAbsDag at Hdag'
  icases Hdag' with ⟨%hdag'_pure, Hdag_list⟩
  have hdag_repack : ([∗list] B ∈ Ω'.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs
        wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U (wit.ectx.clearAbs aid) env' wit.edges B (F_abs' B.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ_fin wit.Γ_symB wit.S γt
        wit.slotRes wit.U (wit.ectx.clearAbs aid) wit.edges F_abs' Ω' env' := by
    iintro Hl
    iapply (InterpAbsDag_congr_ctx wit.Γ Γ_fin wit.Γ_symB wit.Γ_symB wit.S wit.S (fun _ _ => rfl) hdag'_pure.2.2.2.2.2.1)
    unfold InterpAbsDag; isplitr
    · ipureintro; exact hdag'_pure
    · iexact Hl
  ihave Hdag'' := hdag_repack $$ Hdag_list
  have hΓ_abs : ∀ B ∈ Ω'.abs, ∀ e ∈ B.entries, ∀ σ, e.containsSym σ = true → wit.Γ.get? σ = Γ_fin.get? σ :=
    fun B hB e he σ hs => (hΓ_fin_other σ fun p hp heq => by subst heq; exact absurd (hnoSym_abs B hB e he p hp) (by rw [hs]; simp)).symm
  have hSymB_ext_abs : ∀ B ∈ Ω'.abs, ∀ e ∈ B.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      wit.Γ_symB.get? σ = some entry →
      (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → wit.L ℓ = wit.L ℓ) ∧
      (∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) →
        wit.Γ.get? σ' = Γ_fin.get? σ') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨
          entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
        wit.S.get? (wit.L ℓ) = wit.S.get? (wit.L ℓ)) := fun _ _ _ _ σ entry _ hget =>
    ⟨fun _ _ => rfl, fun σ' hcs' => (hΓ_fin_other σ' fun p hp heq => by
      subst heq; rcases hcs' with h1 | h2
      · exact absurd (hfresh_retired_syms p hp σ entry hget).1 (by rw [h1]; simp)
      · obtain ⟨τ₀, hty⟩ := reaf_symBInner_containsPlainSymTy_of_containsPlainSym h2
        exact absurd hty ((hfresh_retired_syms p hp σ entry hget).2 τ₀)).symm, fun _ _ => rfl⟩
  irevert HshrDag_free'
  rw [show (fun _ : AbsId => ([] : List (LLBC.Loan × Qp))) = wit.shrReqs from (funext wit.shrReqsNil).symm]
  iintro HshrDag_free'
  ihave HshrDag' := (InterpAbsShrDagEager_congr_ctx wit.Γ Γ_fin wit.Γ_symB wit.Γ_symB_free wit.S wit.S
    (fun _ _ => rfl) hΓ_abs (fun _ _ _ _ σ _ => (hΓB_free σ).symm) hSymB_ext_abs
    (fun _ _ _ _ _ _ => rfl)).1 $$ HshrDag_free'
  have hst_cv : (Ω'.crateStaticView sc.sglobSig).staticLoans = (Ω.crateStaticView sc.sglobSig).staticLoans := by
    dsimp only [SymState.crateStaticView]; rw [hstat]
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by simpa [SymState.getStaticLoan?, hst_cv] using wit.statRes.inView x hx
      covers := fun ℓ symTy hs => wit.statRes.covers ℓ symTy (by simpa [SymState.getStaticLoan?, hst_cv] using hs) }
  obtain ⟨dynStatRes', hdyn_ent⟩ := reaf_dynStaticShrLoanReserve_pres wit.dynStatRes hstat (henv_vals.symm ▸ hstat_Γ)
  ihave Hdyn' := hdyn_ent $$ Hdyn
  let wit' : CharonStateWit sc γt Ω' env' :=
    { wit with
      Γ := Γ_fin, vals_symB := vals_symB', anonTy? := anonTy'?, anonApp? := anonApp'?
      F_anon := F_anon', F_abs := F_abs', llbcAnon := llbcAnon', ectx := wit.ectx.clearAbs aid
      ledger := ledger', callShrBag := bag_fin
      callShrBagRetPinned := fun w hw p hp =>
        let ⟨w₀, hw₀, hrc⟩ := hret_col_fin w hw; wit.callShrBagRetPinned w₀ (hsub_u w₀ hw₀) p (hrc ▸ hp)
      callShrBagParkedPinned := hpark_pin_fin
      callShrSubpinsPinned := by rw [hsp_rb, hsp_u]; exact wit.callShrSubpinsPinned
      absLedger := absLedger', statRes := statRes', dynStatRes := dynStatRes', F_abs_free := F_abs_free' }
  have hstat_eq : statRes'.inv = wit.statRes.inv := rfl
  imodintro; iexists env', wit'
  isplitl [Hpool_u]; · iexact Hpool_u
  isplitr [Hψ]
  · unfold CharonStateInterpBody
    isplitr; · ipureintro; exact hwf'
    isplitr; · ipureintro; exact hcoh'
    isplitr; · ipureintro; exact hinj'
    isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns', hsbLeaf', hqret', hlocSide', habsSide', hsymBFree', hcoh_fin, hextPin'⟩
    dsimp only [wit', LocalShrLoanLedger.inv, AbsShrLoanLedger.inv, DynStaticShrLoanReserve.inv]
    rw [hstat_eq]
    have hret_step :
        CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx ⊢@{IProp GF}
        CharonExtRetInv bag_fin.relays wit.extShrRetired (wit.ectx.clearAbs aid) :=
      CharonExtRetInv_congr (hrel_rb ▸ hrel_u) (wit.ectx.spWireInv_clearAbs aid)
    iframe Hsglob Hloc' Han' Hpoly' HanonMut' Hbdp' Hdag'' HshrDag' Hbag_fin Hled' HabsLed' Hstat Hdyn' Hcomp Hlb
    iapply hret_step
    iexact Hret
  · iexact Hψ

/-- Default-hook specialization of `CharonStateInterpBody_endAbsFlat_fire_withExtPin`. -/
theorem CharonStateInterpBody_endAbsFlat_fire
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {TermPost : TerminationInfo → IProp GF}
    {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hres_out :
      StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ p ∈ outSyms, Nonempty (sc.ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true))
    (hfresh_retired_syms : ∀ p ∈ outSyms,
      ∀ σ₀ e, wit.Γ_symB.get? σ₀ = some e →
        e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (execEndAbsBack sc.ctx aid outSyms projLinks [] env_exec) Ψ -∗
    |={⊤}=> ∃ (env' : SymExecEnv sc.ctx) (wit' : CharonStateWit sc γt Ω' env'),
      NaPool γt (↑unsyncN) ∗
      CharonStateInterpBody sc γt γf fr Ω' env' wit' ∗
      Ψ env' :=
  CharonStateInterpBody_endAbsFlat_fire_withExtPin sc γt γf fr Ω Ω' env_exec wit hA huniq
    hcanEnd hnoWaiter hrel (fun _ _ _ _ _ _ _ _ _ _ => True) (fun hwf _ => hres_out hwf)
    hfresh_retired_syms (by intros; trivial)

/-- Phase-2 sealed `CharonStateInterp` soundness for flat abstraction ending
    (`ReorgOneWithEnv.endAbsFlat`) with `extPin` preservation, eliminating retired-`.sym`
    side conditions unconditionally via `CharonStateInterpBody_evacuateSyms`. -/
theorem CharonStateInterp_endAbsFlat_fire_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {TermPost : TerminationInfo → IProp GF}
    {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hres_out :
      StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      ∀ p ∈ outSyms, Nonempty (sc.ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true))
    (hextPin_pres : ∀ L S slotRes U edges ectx F_abs shrReqs extRet (F_abs' : AbsId → List AbsEntryFrac),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      (∀ id, shrReqs id = []) →
      (∀ B ∈ Ω'.abs, B.entries.length = (F_abs' B.id).length) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
          p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) →
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin Ω' L S slotRes U edges (ectx.clearAbs aid) F_abs' shrReqs extRet) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (execEndAbsBack sc.ctx aid outSyms projLinks [] env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
      NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr Ω' env' extPin ∗
      Ψ env' := by
  iintro Hcsi Hpool Hwp
  irevert Hpool Hwp
  istop
  refine CharonStateInterp_elim fun wit => ?_
  iintro Hbody Hpool Hwp
  icases CharonStateInterpBody_evacuateSyms sc γt γf fr Ω env_exec wit
      (outSyms.map (fun p => p.2.1)) extPin $$ Hbody with ⟨%wit₀, %⟨hevac, _⟩, Hbody₀⟩
  imod (CharonStateInterpBody_endAbsFlat_fire_withExtPin sc γt γf fr Ω Ω' env_exec wit₀
      hA huniq hcanEnd hnoWaiter hrel extPin
      (fun hwf hext => hres_out hwf wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired hext)
      (fun p hp σ₀ e hg => hevac σ₀ e hg p.2.1 (List.mem_map_of_mem hp))
      (hextPin_pres wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired))
      $$ Hbody₀ Hpool Hwp with ⟨%env', %wit', Hpool', Hbody', Hψ⟩
  imodintro; iexists env'
  isplitl [Hpool']; · iexact Hpool'
  isplitr [Hψ]; · iapply (CharonStateInterp_intro wit'); iexact Hbody'
  · iexact Hψ

/-- Fixed-state default-hook specialization of `CharonStateInterp_endAbsFlat_fire_withExtPin`. -/
theorem CharonStateInterp_endAbsFlat_fire
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {TermPost : TerminationInfo → IProp GF}
    {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (hres_out :
      StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ p ∈ outSyms, Nonempty (sc.ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true)) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (execEndAbsBack sc.ctx aid outSyms projLinks [] env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
      NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr Ω' env' ∗
      Ψ env' :=
  CharonStateInterp_endAbsFlat_fire_withExtPin sc γt γf fr Ω Ω' env_exec hA huniq hcanEnd hnoWaiter
    hrel (fun _ _ _ _ _ _ _ _ _ _ => True)
    (fun hwf _ _ _ _ _ _ _ _ _ _ => hres_out hwf)
    (by intros; trivial)

/-- Concrete `ReorgRemainingLeafHandlers.endAbsFlat_sound` builder (`extHook`-parameterized,
    Option A `[P2-B26-XMOD-1]`, `[P1-B109-2]` receiving `StateWF`, `extHook`, and
    `Nonempty (sc.ctx.carrier p.2.2)`). -/
theorem mkEndAbsFlatHandler_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hres_endAbsFlat : ∀ {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      ∀ p ∈ outSyms, Nonempty (sc.ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true))
    (hextPin_pres : ∀ {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet (F_abs' : AbsId → List AbsEntryFrac),
      (∀ id, shrReqs id = []) →
      (∀ B ∈ Ω'.abs, B.entries.length = (F_abs' B.id).length) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
          p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extHook Ω' L S slotRes U edges (ectx.clearAbs aid) F_abs' shrReqs extRet) :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (execEndAbsBack sc.ctx aid outSyms projLinks [] env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  intro γt γf fr env_exec TermPost Ψ Ω Ω' aid A outSyms projLinks hA huniq hcanEnd hnoWaiter hrel
  unfold LUpd1 LUpd
  iintro Hcsi Hwp Hframe Hpool
  imod (CharonStateInterp_endAbsFlat_fire_withExtPin sc γt γf fr Ω Ω' env_exec hA huniq hcanEnd hnoWaiter hrel
      extHook (fun hwf => hres_endAbsFlat hwf hA huniq hcanEnd hnoWaiter hrel)
      (fun L S sr U ed ec Fa sq er Fa' hwf hsq =>
        hextPin_pres hwf hA huniq hcanEnd hnoWaiter hrel L S sr U ed ec Fa sq er Fa' hsq))
      $$ Hcsi Hpool Hwp with ⟨%env', Hpool', Hcsi', Hψ⟩
  imodintro; iframe Hframe Hpool'
  iexists env'; iframe Hψ Hcsi'

/-! ### Concrete `EndableFlatMutResolvable` State Invariant & `hres_endAbsFlat` Discharge -/

/-- State invariant guaranteeing that every endable abstraction's borrow-free `.borrowMut` pointee
    types with inhabited Layer-1 carriers resolve under `sc.env` (`[P1-B109-1, 2]`).
    Holds vacuously at `InitSymDag` (where every external `A ∈ Ω₀.abs` has `A.canEnd = false`) and
    at `DropGlueEntryInit` (`Ω₀.abs = []`), and is preserved across all symbolic state steps. -/
def EndableFlatMutResolvable (sc : CharonStateCtx T GF Eff pc krate fd) (Ω : SymState) : Prop :=
  ∀ A ∈ Ω.abs, A.canEnd = true →
    ∀ ℓ v ty, .borrowMut ℓ v ∈ A.entries → v.absBorrowMutPointeeTy? = some ty →
    ty.hasBorrows = false → Nonempty (sc.ctx.carrier ty) →
    (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? ty = some H) ∧
    ((∃ e_sl, ovsStripPatternsCore ty = .slice e_sl) → isUnsizedTarget sc.env ty = true)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Every `(ℓ, σ, ty) ∈ outSyms` produced by `ReleaseAbsEntriesSyms` originates from a
    `.borrowMut ℓ v' ∈ es` with `v'.absBorrowMutPointeeTy? = some ty`. -/
theorem releaseAbsEntriesSyms_outSyms_mem_entries
    {allowNested : Bool} {aid : AbsId} {Ω₀ Ω' : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω') :
    ∀ p ∈ outSyms, ∃ v', .borrowMut p.1 v' ∈ es ∧ v'.absBorrowMutPointeeTy? = some p.2.2 := by
  induction hrel with
  | nil _ => intro _ hm; cases hm
  | borrowShr _ _ ih =>
    intro p hp; obtain ⟨v', hmem, hty⟩ := ih p hp
    exact ⟨v', List.mem_cons_of_mem _ hmem, hty⟩
  | borrowMut hty _ _ _ _ _ _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htl
    · exact ⟨_, .head _, hty⟩
    · obtain ⟨v', hmem, hty'⟩ := ih p htl
      exact ⟨v', List.mem_cons_of_mem _ hmem, hty'⟩
  | projBorrows _ _ _ _ _ _ _ ih =>
    intro p hp; obtain ⟨v', hmem, hty⟩ := ih p hp
    exact ⟨v', List.mem_cons_of_mem _ hmem, hty⟩
  | symProjBorrow _ _ _ _ _ _ _ ih =>
    intro p hp; obtain ⟨v', hmem, hty⟩ := ih p hp
    exact ⟨v', List.mem_cons_of_mem _ hmem, hty⟩

/-- `EndableFlatMutResolvable` is preserved by `SymState.removeAbs`. -/
theorem EndableFlatMutResolvable.removeAbs
    {sc : CharonStateCtx T GF Eff pc krate fd} {Ω : SymState} (aid : AbsId)
    (h : EndableFlatMutResolvable sc Ω) :
    EndableFlatMutResolvable sc (Ω.removeAbs aid) :=
  fun A hA => h A (List.mem_filter.mp hA).1

/-- `EndableFlatMutResolvable` is preserved by `SymState.removeParentAll`. -/
theorem EndableFlatMutResolvable.removeParentAll
    {sc : CharonStateCtx T GF Eff pc krate fd} {Ω : SymState} (aid : AbsId)
    (h : EndableFlatMutResolvable sc Ω) :
    EndableFlatMutResolvable sc (Ω.removeParentAll aid) := by
  intro A hA hcan ℓ v ty hbm hpt hnb hne
  obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
  exact h A₀ hA₀ hcan ℓ v ty hbm hpt hnb hne

/-- `EndableFlatMutResolvable` is preserved by `SymState.updateAbsEntries` whenever every
    `.borrowMut` in `entries'` already belongs to `A_anc.entries`. -/
private theorem EndableFlatMutResolvable.updateAbsEntries_sub
    {sc : CharonStateCtx T GF Eff pc krate fd} {Ω : SymState} {ancId : AbsId}
    {A_anc : RegionAbs} {entries' : List AbsProjEntry}
    (hanc : Ω.findAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
    (hsub : ∀ ℓ v, .borrowMut ℓ v ∈ entries' → .borrowMut ℓ v ∈ A_anc.entries)
    (h₀ : EndableFlatMutResolvable sc Ω) :
    EndableFlatMutResolvable sc (Ω.updateAbsEntries ancId entries') := by
  intro A hA hcan ℓ₀ v₀ ty₀ hbm hpt hnb hne
  obtain ⟨A₀, hA₀, heqA⟩ := List.mem_map.mp hA
  by_cases hid : (A₀.id == ancId) = true
  · simp only [hid, ↓reduceIte] at heqA; subst heqA
    have hA_eq : A₀ = A_anc := by
      obtain ⟨hpa, xs, ys, hsplit, _⟩ := List.find?_eq_some_iff_append.mp hanc
      have hu : Ω.abs.countP (fun B => B.id == ancId) ≤ 1 := huniq
      simp only [hsplit, List.countP_append, List.countP_cons, hpa, ↓reduceIte] at hu
      have hx0 : xs.countP (fun B => B.id == ancId) = 0 := by omega
      have hy0 : ys.countP (fun B => B.id == ancId) = 0 := by omega
      rw [hsplit] at hA₀
      rcases List.mem_append.mp hA₀ with hxs | hrest
      · exact False.elim (List.countP_eq_zero.mp hx0 A₀ hxs hid)
      · rcases List.mem_cons.mp hrest with rfl | hys
        · rfl
        · exact False.elim (List.countP_eq_zero.mp hy0 A₀ hys hid)
    subst hA_eq
    exact h₀ A₀ hA₀ hcan ℓ₀ v₀ ty₀ (hsub ℓ₀ v₀ hbm) hpt hnb hne
  · simp only [Bool.not_eq_true] at hid
    simp only [hid, Bool.false_eq_true, ↓reduceIte] at heqA
    subst heqA
    exact h₀ A₀ hA₀ hcan ℓ₀ v₀ ty₀ hbm hpt hnb hne

/-- `EndableFlatMutResolvable` is preserved by `ReleaseAbsEntriesSyms` (for both `allowNested = false`
    and `allowNested = true`). -/
theorem EndableFlatMutResolvable.pres_releaseAbsEntriesSyms
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {allowNested : Bool} {aid : AbsId} {Ω₀ Ω' : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω')
    (h₀ : EndableFlatMutResolvable sc Ω₀) :
    EndableFlatMutResolvable sc Ω' := by
  induction hrel with
  | nil _ => exact h₀
  | borrowShr _ _ ih => exact ih h₀
  | @borrowMut Ω_s _ _ _ ty _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    refine ih fun A hA hcan ℓ₀ v₀ ty₀ hbm hpt hnb hne => ?_
    by_cases htb : ty.hasBorrows = true
    · simp only [htb, ↓reduceIte, depositChildProjLoans] at hA
      obtain ⟨A₀, hA₀, heqA⟩ := List.mem_map.mp hA
      by_cases hpar : A₀.parents.contains aid = true
      · simp only [hpar, ↓reduceIte] at heqA
        split at heqA
        · subst heqA; exact h₀ A₀ hA₀ hcan ℓ₀ v₀ ty₀ hbm hpt hnb hne
        · subst heqA
          rcases List.mem_append.mp hbm with hbm₀ | hpl
          · exact h₀ A₀ hA₀ hcan ℓ₀ v₀ ty₀ hbm₀ hpt hnb hne
          · simp at hpl
      · simp only [Bool.not_eq_true] at hpar
        simp only [hpar, Bool.false_eq_true, ↓reduceIte] at heqA
        subst heqA; exact h₀ A₀ hA₀ hcan ℓ₀ v₀ ty₀ hbm hpt hnb hne
    · simp only [Bool.not_eq_true] at htb
      simp only [htb, Bool.false_eq_true, ↓reduceIte] at hA
      exact h₀ A hA hcan ℓ₀ v₀ ty₀ hbm hpt hnb hne
  | projBorrows hanc huniq hentries _ _ _ _ ih =>
    refine ih (h₀.updateAbsEntries_sub hanc huniq fun ℓ v hm => ?_)
    rw [hentries]
    rcases List.mem_append.mp hm with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  | symProjBorrow hanc huniq hentries _ _ _ _ ih =>
    refine ih (h₀.updateAbsEntries_sub hanc huniq fun ℓ v hm => ?_)
    rw [hentries]
    rcases List.mem_append.mp hm with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs

/-- `EndableFlatMutResolvable` is preserved across `ReorgOneWithEnv.endAbsFlat`. -/
theorem EndableFlatMutResolvable.pres_endAbsFlat
    {sc : CharonStateCtx T GF Eff pc krate fd} {Ω Ω' : SymState}
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    (h : EndableFlatMutResolvable sc Ω) :
    EndableFlatMutResolvable sc Ω' :=
  (h.removeAbs aid).pres_releaseAbsEntriesSyms hrel

/-- `EndableFlatMutResolvable` is preserved across `ReorgOneWithEnv.endAbsDag`. -/
theorem EndableFlatMutResolvable.pres_endAbsDag
    {sc : CharonStateCtx T GF Eff pc krate fd} {Ω Ω_mid : SymState}
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (h : EndableFlatMutResolvable sc Ω) :
    EndableFlatMutResolvable sc (Ω_mid.removeParentAll aid) :=
  ((h.removeAbs aid).pres_releaseAbsEntriesSyms hrel).removeParentAll aid

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem reaf_outSyms_hasBorrows_false_aux
    {allowNested : Bool} {aid : AbsId} {Ω₀ Ω' : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω')
    (hfl : allowNested = false) :
    ∀ p ∈ outSyms, p.2.2.hasBorrows = false := by
  induction hrel with
  | nil _ => intro _ hm; cases hm
  | borrowShr _ _ ih => exact ih
  | borrowMut _ _ hflat _ _ _ _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htl
    · exact hflat hfl
    · exact ih p htl
  | projBorrows _ _ _ _ _ _ _ ih => exact ih
  | symProjBorrow _ _ _ _ _ _ _ ih => exact ih

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Every `(ℓ, σ, ty) ∈ outSyms` produced by `ReleaseAbsEntriesSyms false` satisfies
    `ty.hasBorrows = false`. -/
theorem endAbsFlat_outSyms_hasBorrows_false
    {aid : AbsId} {Ω₀ Ω' : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms false aid Ω₀ es outSyms projLinks Ω') :
    ∀ p ∈ outSyms, p.2.2.hasBorrows = false :=
  reaf_outSyms_hasBorrows_false_aux hrel rfl

/-- Any resolved `.slice e_sl` reports `isUnsizedTarget env (.slice e_sl) = true`
    (zero pattern-equality assumption required). -/
theorem isUnsizedTarget_of_slice
    (env : HiTypeEnv T GF Eff pc) {e_sl : SymTy} {H : HiTyRel T GF Eff pc}
    (hres : env.resolve? (.slice e_sl) = some H) :
    isUnsizedTarget env (.slice e_sl) = true := by
  have hres_sl : resolveSymHiTyRel? env (.slice e_sl) = some H := hres
  rw [resolveSymHiTyRel?.eq_def] at hres_sl
  dsimp only at hres_sl
  cases hre : resolveSymHiTyRel? env e_sl with
  | none => rw [hre] at hres_sl; cases hres_sl
  | some H_elem =>
    rw [hre] at hres_sl; dsimp only at hres_sl
    split at hres_sl
    · rename_i hsz
      injection hres_sl with hHeq
      subst hHeq
      have huns : (sliceHiTyRel H_elem hsz).semInterp.resolvedTy.pointee.layout.isSized = false :=
        (sliceSemBridge_direct pc H_elem.semInterp hsz H_elem.zeroShareSteps).slice_unsized
      have hsem : env.resolveSem? (.slice e_sl) = some (sliceHiTyRel H_elem hsz).semInterp := by
        unfold HiTypeEnv.resolveSem?; rw [hres]; rfl
      unfold isUnsizedTarget; simp [hsem, huns]
    · cases hres_sl

/-- Concrete discharge of `hres_endAbsFlat` directly from `EndableFlatMutResolvable sc Ω`
    (`0` `hres_pat` hypothesis, `[P1-B109-1, 2]` + Batch 115). -/
theorem endAbsFlat_hres_of_endableFlatMutResolvable
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (hendable : ∀ Ω L S slotRes U edges ectx F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndableFlatMutResolvable sc Ω) :
    ∀ {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      ∀ p ∈ outSyms, Nonempty (sc.ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true) := by
  intro Ω _ _ A _ _ hwf hA _ hcanEnd _ hrel L S slotRes U edges ectx F_abs shrReqs extRet hext p hp hne
  have hA_mem : A ∈ Ω.abs := dagEnd_findAbs?_mem hA
  have hcan : A.canEnd = true := ((RegionAbs.canEndNow_iff A).mp hcanEnd).1
  obtain ⟨v', hbm, hpt⟩ := releaseAbsEntriesSyms_outSyms_mem_entries hrel p hp
  have hnb : p.2.2.hasBorrows = false := endAbsFlat_outSyms_hasBorrows_false hrel p hp
  exact hendable Ω L S slotRes U edges ectx F_abs shrReqs extRet hwf hext
    A hA_mem hcan p.1 v' p.2.2 hbm hpt hnb hne

/-- Concrete `ReorgRemainingLeafHandlers.endAbsFlat_sound` builder directly from
    `EndableFlatMutResolvable`, eliminating `hres_endAbsFlat` and `hres_pat` completely. -/
theorem mkEndAbsFlatHandler_of_endable_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (hendable : ∀ Ω L S slotRes U edges ectx F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndableFlatMutResolvable sc Ω)
    (hextPin_pres : ∀ {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet (F_abs' : AbsId → List AbsEntryFrac),
      (∀ id, shrReqs id = []) →
      (∀ B ∈ Ω'.abs, B.entries.length = (F_abs' B.id).length) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
          p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extHook Ω' L S slotRes U edges (ectx.clearAbs aid) F_abs' shrReqs extRet) :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (execEndAbsBack sc.ctx aid outSyms projLinks [] env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  mkEndAbsFlatHandler_withExtPin sc extHook
    (endAbsFlat_hres_of_endableFlatMutResolvable sc extHook hendable) hextPin_pres

/-- Self-contained `endAbsFlat` handler at the minimal hook `fun Ω _ ... => EndableFlatMutResolvable sc Ω`,
    with zero external assumptions (`EndableFlatMutResolvable.pres_endAbsFlat` discharges preservation!). -/
theorem mkEndAbsFlatHandler_endableHook
    (sc : CharonStateCtx T GF Eff pc krate fd) :
    let extHook : CharonExtPinHook T GF sc := fun Ω _ _ _ _ _ _ _ _ _ => EndableFlatMutResolvable sc Ω
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (execEndAbsBack sc.ctx aid outSyms projLinks [] env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  mkEndAbsFlatHandler_of_endable_withExtPin sc
    (fun Ω _ _ _ _ _ _ _ _ _ => EndableFlatMutResolvable sc Ω)
    (fun _ _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ hrel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hext => hext.pres_endAbsFlat hrel)

end EndAbsFlatPhase2Helpers

end Aeneas.IrisWP
