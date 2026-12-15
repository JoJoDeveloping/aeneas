/-
  Phase-2 Pre-Stage DAG Abstraction Merge (`mergeAbs`, `mergeParentChild`, & `_noCancel` lazy variants)
  (`Aeneas.IrisWP.OwnStateMerge`, Milestone `M47` Part 2 / Phase 2).

  Imports `OwnStateMergeCore` (`≤ 3,200` LoC, `0` `sorry`s, `0` banned tokens):
  1. **`[P1-6]`**: Complete Phase-2 `mergeAbs`, `mergeParentChild`, & `_noCancel` exports (both
     `CharonStateInterpBody_*` and sealed `CharonStateInterp_*`, with and without `{extPin}`).
  2. **`[P1-7]`**: Aligned to 20-conjunct / 10-pure-header `CharonStateInterpBody` with
     `InterpAbsShrDagEager ... wit.Γ_symB_free ... wit.F_abs_free`, `wit.callShrBag.inv`,
     `CallShrWandsBag.fAbsFreeCoherent` remapping, and `absShrSide.mergeAbs` (`[P1-11]`).
  3. **`[P1-8]`**: Uses `wit.shrReqsNil` globally and
     uses computable `(hnoCrossWire : noCrossWireMerge Ω A₁ A₂ = true)` +
     `(hnoDualBor : noDualNestedMutBorPostCancel Ω A₁ A₂ = true)`.
  4. **Batch 12 `hbor_proj_eq` sync**: Discharges `InterpAbsDag_merge_aux`'s `hbor_proj_eq`
     directly from `hwf.countingWF.projCov` + `os_symTy_eqUpToRegions_refl`.
-/
import Proofs.Aeneas.IrisWP.OwnStateMergeCore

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

section ZeroUnfoldMerge

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

attribute [local simp] Rat.zero_add Rat.add_zero

/-! ## Section 2: Dual `(F_abs, F_abs_free)` + Index-Map Fractional Decomposition & `CallShrWandsBag` Merge -/

private theorem os_list_split_at_merge {α : Type _} :
    ∀ (xs : List α) (n : Nat) (_hn : n < xs.length),
      xs = xs.take n ++ [xs[n]] ++ xs.drop (n + 1)
  | [], _, hn => by simp at hn
  | x :: xs, 0, _ => by simp
  | x :: xs, n + 1, hn => by
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hn
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (os_list_split_at_merge xs n hn)

private theorem os_hasNoLB_symVal_facts_merge :
    ∀ v : SymVal, v.hasNoLoansOrBorrows = true →
      (∀ σ, v.containsSymB σ = false) ∧ (∀ ℓ_r, ¬ symValContainsBorrowShrLeaf ℓ_r v)
  | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _
  | .bot _, _ | .sym _ _, _ | .ignored _, _ =>
    ⟨fun _ => by simp [SymVal.containsSymB], fun _ h => by cases h⟩
  | .loanMut _ _, h | .borrowMut _ _, h | .loanShr _ _, h
  | .borrowShr _ _, h | .borrowRes _ _, h | .borrowFake _, h | .symB _ _, h => by
    simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at h
  | .box inner, h => by
    have ih := os_hasNoLB_symVal_facts_merge inner (by simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using h)
    exact ⟨fun σ => by simpa [SymVal.containsSymB] using ih.1 σ, fun ℓ_r h => by cases h with | box h' => exact ih.2 ℓ_r h'⟩
  | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
    simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    have hm : ∀ f ∈ fs, f.hasNoLoansOrBorrows = true := fun f hf => by
      simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨Bool.eq_false_iff.mpr (h.1 ⟨f, hf⟩ (List.mem_attach _ _)),
             Bool.eq_false_iff.mpr (h.2 ⟨f, hf⟩ (List.mem_attach _ _))⟩
    refine ⟨fun σ => by
      simp only [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _
      rw [(os_hasNoLB_symVal_facts_merge f (hm f hf)).1 σ]; decide,
      fun ℓ_r hb => by
        first
          | (cases hb with | tuple hmem hsub => exact (os_hasNoLB_symVal_facts_merge _ (hm _ hmem)).2 ℓ_r hsub)
          | (cases hb with | variant hmem hsub => exact (os_hasNoLB_symVal_facts_merge _ (hm _ hmem)).2 ℓ_r hsub)
          | (cases hb with | array hmem hsub => exact (os_hasNoLB_symVal_facts_merge _ (hm _ hmem)).2 ℓ_r hsub)
          | (cases hb with | slice hmem hsub => exact (os_hasNoLB_symVal_facts_merge _ (hm _ hmem)).2 ℓ_r hsub)⟩
termination_by v => sizeOf v

private theorem os_valSymBShrFracSum_zero_of_noLB_merge (ownsSnap : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (v : SymVal)
    (hno : v.hasNoLoansOrBorrows = true) :
    valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v = 0 := by
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ =>
    rw [valSymBShrFracSum.eq_def]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ =>
    simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at hno
  | box inner =>
    rw [valSymBShrFracSum.eq_def]
    exact os_valSymBShrFracSum_zero_of_noLB_merge ownsSnap Γ_symB L ℓ_phys inner
      (by simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hno)
  | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
    simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hno
    rw [valSymBShrFracSum.eq_def]
    have hm : ∀ f ∈ fs, f.hasNoLoansOrBorrows = true := fun f hf => by
      simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨Bool.eq_false_iff.mpr (hno.1 ⟨f, hf⟩ (List.mem_attach _ _)),
             Bool.eq_false_iff.mpr (hno.2 ⟨f, hf⟩ (List.mem_attach _ _))⟩
    have hm0 : ∀ f ∈ fs, valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys f = 0 := fun f hf =>
      os_valSymBShrFracSum_zero_of_noLB_merge ownsSnap Γ_symB L ℓ_phys f (hm f hf)
    suffices ∀ gs : List SymVal, (∀ g ∈ gs, valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys g = 0) →
        valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys gs = 0 from this fs hm0
    intro gs hgs; induction gs with
    | nil => rw [valSymBShrFracSumList.eq_def]
    | cons g gs ihg =>
      rw [valSymBShrFracSumList.eq_def]; dsimp only
      rw [hgs g (.head _), ihg fun z hz => hgs z (.tail _ hz), Rat.add_zero]
termination_by sizeOf v

private theorem os_valResFracSum_zero_of_noLB_merge (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (F : BorShrFracMap) (v : SymVal)
    (hno : v.hasNoLoansOrBorrows = true) :
    valResFracSum ownsSnap L F ℓ_phys v = 0 := by
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ =>
    rw [valResFracSum.eq_def]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ =>
    simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at hno
  | box inner =>
    rw [valResFracSum.eq_def]
    exact os_valResFracSum_zero_of_noLB_merge ownsSnap L ℓ_phys F.atInner inner
      (by simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hno)
  | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
    simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hno
    rw [valResFracSum.eq_def]
    have hm : ∀ f ∈ fs, f.hasNoLoansOrBorrows = true := fun f hf => by
      simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨Bool.eq_false_iff.mpr (hno.1 ⟨f, hf⟩ (List.mem_attach _ _)),
             Bool.eq_false_iff.mpr (hno.2 ⟨f, hf⟩ (List.mem_attach _ _))⟩
    have hm0 : ∀ f ∈ fs, ∀ F' : BorShrFracMap, valResFracSum ownsSnap L F' ℓ_phys f = 0 := fun f hf F' =>
      os_valResFracSum_zero_of_noLB_merge ownsSnap L ℓ_phys F' f (hm f hf)
    suffices ∀ (k : Nat) (gs : List SymVal), (∀ g ∈ gs, ∀ F' : BorShrFracMap, valResFracSum ownsSnap L F' ℓ_phys g = 0) →
        valResFracSumList ownsSnap L F ℓ_phys k gs = 0 from this 0 fs hm0
    intro k gs hgs; induction gs generalizing k with
    | nil => rw [valResFracSumList.eq_def]
    | cons g gs ihg =>
      rw [valResFracSumList.eq_def]; dsimp only
      rw [hgs g (.head _) (F.atIdx k), ihg (k + 1) fun z hz => hgs z (.tail _ hz), Rat.add_zero]
termination_by sizeOf v

private theorem os_absEntriesSymBShrFracSum_append_merge (ownsSnap : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (es₁ es₂ : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac) (h : es₁.length = fs₁.length) :
    absEntriesSymBShrFracSum ownsSnap Γ_symB L (es₁ ++ es₂) (fs₁ ++ fs₂) ℓ_phys =
      absEntriesSymBShrFracSum ownsSnap Γ_symB L es₁ fs₁ ℓ_phys +
      absEntriesSymBShrFracSum ownsSnap Γ_symB L es₂ fs₂ ℓ_phys := by
  induction es₁ generalizing fs₁ with
  | nil => cases fs₁ with | nil => simp [absEntriesSymBShrFracSum] | cons _ _ => simp at h
  | cons e es₁ ih =>
    cases fs₁ with | nil => simp at h | cons f fs₁ =>
      simp only [List.cons_append, absEntriesSymBShrFracSum_cons, ih fs₁ (Nat.succ.inj h)]
      grind

private theorem os_absEntriesResFracSum_append_merge (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (es₁ es₂ : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac) (h : es₁.length = fs₁.length) :
    absEntriesResFracSum ownsSnap L (es₁ ++ es₂) (fs₁ ++ fs₂) ℓ_phys =
      absEntriesResFracSum ownsSnap L es₁ fs₁ ℓ_phys +
      absEntriesResFracSum ownsSnap L es₂ fs₂ ℓ_phys := by
  induction es₁ generalizing fs₁ with
  | nil => cases fs₁ with | nil => simp [absEntriesResFracSum] | cons _ _ => simp at h
  | cons e es₁ ih =>
    cases fs₁ with | nil => simp at h | cons f fs₁ =>
      simp only [List.cons_append, absEntriesResFracSum_cons, ih fs₁ (Nat.succ.inj h)]
      grind

private theorem os_absEntriesShrFracSum_mid (o : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (suf : List AbsProjEntry)
    (fsp : List AbsEntryFrac) (f : AbsEntryFrac) (fss : List AbsEntryFrac)
    (hp : pre.length = fsp.length) :
    absEntriesShrFracSum o L (pre ++ [e] ++ suf) (fsp ++ [f] ++ fss) ℓ_p =
      absEntriesShrFracSum o L (pre ++ suf) (fsp ++ fss) ℓ_p + absEntryFracVal o L ℓ_p e f := by
  rw [absEntriesShrFracSum_append o L (pre ++ [e]) suf (fsp ++ [f]) fss ℓ_p (by simp [hp]),
      absEntriesShrFracSum_append o L pre [e] fsp [f] ℓ_p hp,
      absEntriesShrFracSum_append o L pre suf fsp fss ℓ_p hp,
      absEntriesShrFracSum_cons, absEntriesShrFracSum_nil]
  grind

private theorem os_absEntriesSymBShrFracSum_mid (o : LLBC.Loan → Bool) (ΓB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (suf : List AbsProjEntry)
    (fsp : List AbsEntryFrac) (f : AbsEntryFrac) (fss : List AbsEntryFrac)
    (hp : pre.length = fsp.length) :
    absEntriesSymBShrFracSum o ΓB L (pre ++ [e] ++ suf) (fsp ++ [f] ++ fss) ℓ_p =
      absEntriesSymBShrFracSum o ΓB L (pre ++ suf) (fsp ++ fss) ℓ_p + absEntrySymBShrFracVal o ΓB L ℓ_p e f := by
  rw [os_absEntriesSymBShrFracSum_append_merge o ΓB L ℓ_p (pre ++ [e]) suf (fsp ++ [f]) fss (by simp [hp]),
      os_absEntriesSymBShrFracSum_append_merge o ΓB L ℓ_p pre [e] fsp [f] hp,
      os_absEntriesSymBShrFracSum_append_merge o ΓB L ℓ_p pre suf fsp fss hp,
      absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_nil]
  grind

private theorem os_absEntriesResFracSum_mid (o : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (suf : List AbsProjEntry)
    (fsp : List AbsEntryFrac) (f : AbsEntryFrac) (fss : List AbsEntryFrac)
    (hp : pre.length = fsp.length) :
    absEntriesResFracSum o L (pre ++ [e] ++ suf) (fsp ++ [f] ++ fss) ℓ_p =
      absEntriesResFracSum o L (pre ++ suf) (fsp ++ fss) ℓ_p + absEntryResFracVal o L ℓ_p e f := by
  rw [os_absEntriesResFracSum_append_merge o L ℓ_p (pre ++ [e]) suf (fsp ++ [f]) fss (by simp [hp]),
      os_absEntriesResFracSum_append_merge o L ℓ_p pre [e] fsp [f] hp,
      os_absEntriesResFracSum_append_merge o L ℓ_p pre suf fsp fss hp,
      absEntriesResFracSum_cons, show absEntriesResFracSum o L [] [] ℓ_p = 0 from rfl]
  grind

private theorem os_merge_split_filter_append
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (pred : AbsProjEntry × AbsEntryFrac → Bool)
    (pre suf : List AbsProjEntry) (e : AbsProjEntry)
    (fsp fss : List AbsEntryFrac) (f : AbsEntryFrac)
    (hp : pre.length = fsp.length) (_hs : suf.length = fss.length) :
    ([∗list] p ∈ ((pre ++ [e] ++ suf).zip (fsp ++ [f] ++ fss)).filter pred,
        InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
      (if pred (e, f) then InterpAbsEntryF env L Γ Γ_symB S γt e f else iprop(emp)) ∗
      ([∗list] p ∈ ((pre ++ suf).zip (fsp ++ fss)).filter pred,
        InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) := by
  rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append,
      List.zip_append hp, List.zip_cons_cons,
      List.filter_append, List.filter_cons]
  iintro H
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ H with ⟨Hpre, Hrest⟩
  rw [List.zip_append hp, List.filter_append]
  cases hpr : pred (e, f)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl []; · itrivial
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2; iframe Hpre Hrest
  · simp only [↓reduceIte]
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hrest with ⟨He, Hsuf⟩
    isplitl [He]; · iexact He
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2; iframe Hpre Hsuf

private def osDropIdxAt (k idx : Nat) : Option Nat :=
  if idx < k then some idx else if idx == k then none else some (idx - 1)

private def osUnDropIdx (k j : Nat) : Nat :=
  if j < k then j else j + 1

private theorem osDropIdxAt_inj {k i₁ i₂ j : Nat}
    (h1 : osDropIdxAt k i₁ = some j) (h2 : osDropIdxAt k i₂ = some j) : i₁ = i₂ := by
  dsimp only [osDropIdxAt] at h1 h2
  by_cases ha1 : i₁ < k <;> by_cases ha2 : i₂ < k
  · simp [ha1, ha2] at h1 h2; omega
  · by_cases hb2 : i₂ = k <;> simp [ha1, ha2, hb2] at h1 h2 <;> omega
  · by_cases hb1 : i₁ = k <;> simp [ha1, ha2, hb1] at h1 h2 <;> omega
  · by_cases hb1 : i₁ = k <;> by_cases hb2 : i₂ = k <;> simp [ha1, ha2, hb1, hb2] at h1 h2 <;> omega

private theorem osDropIdxAt_lt {len_p len_s i j : Nat}
    (hd : osDropIdxAt len_p i = some j) (hj : j < len_p + len_s) :
    i < len_p + 1 + len_s := by
  dsimp only [osDropIdxAt] at hd
  by_cases h1 : i < len_p
  · omega
  · by_cases h2 : i = len_p <;> simp [h1, h2] at hd <;> omega

private theorem osUnDropIdx_of_dropIdxAt {k i j : Nat}
    (hd : osDropIdxAt k i = some j) : osUnDropIdx k j = i := by
  dsimp only [osDropIdxAt] at hd; dsimp only [osUnDropIdx]
  by_cases h1 : i < k
  · simp [h1] at hd; subst hd; simp [h1]
  · by_cases h2 : i = k
    · simp [h2] at hd
    · simp [h1, h2] at hd; subst hd; simp [show ¬ (i - 1 < k) by omega]; omega

private theorem osDropIdxAt_getElem? {α : Type _} (pre : List α) (e : α) (suf : List α)
    {i j : Nat} (hd : osDropIdxAt pre.length i = some j) :
    (pre ++ [e] ++ suf)[i]? = (pre ++ suf)[j]? := by
  dsimp only [osDropIdxAt] at hd
  by_cases hlt : i < pre.length
  · simp only [hlt, ↓reduceIte, Option.some.injEq] at hd; subst hd
    rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · simp only [hlt, ↓reduceIte] at hd
    by_cases heq : i = pre.length
    · simp [heq] at hd
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd; subst hd
      have hge2 : pre.length ≤ i - 1 := by omega
      rw [List.append_assoc, List.singleton_append, List.getElem?_append_right (by omega),
          show i - pre.length = (i - 1 - pre.length) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_append_right hge2]

private theorem osDropIdxAt_surj {len_p len_s j : Nat} (hj : j < len_p + len_s) :
    ∃ i, i < len_p + 1 + len_s ∧ osDropIdxAt len_p i = some j := by
  by_cases hlt : j < len_p
  · exact ⟨j, by omega, by simp [osDropIdxAt, hlt]⟩
  · refine ⟨j + 1, by omega, ?_⟩
    simp only [osDropIdxAt, show ¬ (j + 1 < len_p) by omega, ↓reduceIte,
      beq_false_of_ne (by omega : j + 1 ≠ len_p), Bool.false_eq_true, Nat.add_sub_cancel]

private theorem osUnDropIdx_getElem? {α : Type _} (pre : List α) (e : α) (suf : List α) (j : Nat) :
    (pre ++ [e] ++ suf)[osUnDropIdx pre.length j]? = (pre ++ suf)[j]? := by
  dsimp only [osUnDropIdx]
  by_cases hlt : j < pre.length
  · simp only [hlt, ↓reduceIte]
    rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · simp only [hlt, ↓reduceIte]
    rw [List.append_assoc, List.singleton_append, List.getElem?_append_right (by omega),
        show j + 1 - pre.length = (j - pre.length) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by omega)]

private theorem osUnDropIdx_lt {len_p len_s j : Nat} (hj : j < len_p + len_s) :
    osUnDropIdx len_p j < len_p + 1 + len_s := by
  dsimp only [osUnDropIdx]; split <;> omega

private theorem osDropIdxAt_unDropIdx (k j : Nat) :
    osDropIdxAt k (osUnDropIdx k j) = some j := by
  dsimp only [osDropIdxAt, osUnDropIdx]
  by_cases hlt : j < k
  · simp [hlt]
  · simp [hlt, show ¬ (j + 1 < k) by omega, beq_false_of_ne (by omega : j + 1 ≠ k)]

private theorem osDropIdxAt_self_none (k : Nat) :
    osDropIdxAt k k = none := by
  simp [osDropIdxAt]

private theorem os_list_ext_getElem?_eq {α : Type _} :
    ∀ {xs ys : List α}, xs.length = ys.length → (∀ k < xs.length, xs[k]? = ys[k]?) → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, hk => by
    have h0 := hk 0 (Nat.zero_lt_succ _); simp at h0; subst h0
    exact congrArg (x :: ·) (os_list_ext_getElem?_eq (Nat.succ.inj hl) fun k h => hk (k + 1) (Nat.succ_lt_succ h))

/-- Unified dual `(F_abs, F_abs_free)` + index-map fractional decomposition for
    `MergeAbs B₁ A₂ A_merged`, conserving all 4 `Rat` sums on `F_abs`, splitting/merging
    `InterpAbsEntryF` on `F_abs_free`, and returning injective, disjoint index maps `(map₁, map₂)`
    plus cancellation provenance `cancelMap`. -/
private theorem os_merge_cancelled_pure :
    ∀ {B₁ A₂ A_merged : RegionAbs}, MergeAbs B₁ A₂ A_merged →
      ∀ (fs₁ gs₁ fs₂ gs₂ : List AbsEntryFrac),
        B₁.entries.length = fs₁.length → B₁.entries.length = gs₁.length →
        A₂.entries.length = fs₂.length → A₂.entries.length = gs₂.length →
        ∃ (rem₂ : List (AbsProjEntry × AbsEntryFrac))
          (fs_m gs_m fs_c gs_c : List AbsEntryFrac) (cancelled : List AbsProjEntry)
          (map₁ map₂ cancelMap : Nat → Option Nat),
          MergeCancelledEntries B₁ A₂ A_merged cancelled ∧
          A_merged.entries.length = fs_m.length ∧
          A_merged.entries.length = gs_m.length ∧
          cancelled.length = fs_c.length ∧
          cancelled.length = gs_c.length ∧
          (∀ e ∈ cancelled, e.isLoanShr = false) ∧
          (∀ i₁ m, map₁ i₁ = some m →
            i₁ < B₁.entries.length ∧ m < A_merged.entries.length ∧
            A_merged.entries[m]? = B₁.entries[i₁]? ∧
            fs_m[m]? = fs₁[i₁]? ∧ gs_m[m]? = gs₁[i₁]?) ∧
          (∀ i₂ m, map₂ i₂ = some m →
            i₂ < A₂.entries.length ∧ m < A_merged.entries.length ∧
            A_merged.entries[m]? = A₂.entries[i₂]? ∧
            fs_m[m]? = fs₂[i₂]? ∧ gs_m[m]? = gs₂[i₂]?) ∧
          (∀ i₁ i₁' m, map₁ i₁ = some m → map₁ i₁' = some m → i₁ = i₁') ∧
          (∀ i₂ i₂' m, map₂ i₂ = some m → map₂ i₂' = some m → i₂ = i₂') ∧
          (∀ i₁ i₂ m, map₁ i₁ = some m → map₂ i₂ = some m → False) ∧
          (∀ m < A_merged.entries.length, (∃ i₁, map₁ i₁ = some m) ∨ (∃ i₂, map₂ i₂ = some m)) ∧
          (∀ i₁ ℓ_b ty_b, B₁.entries[i₁]? = some (.borrowShr ℓ_b ty_b) → ∃ m, map₁ i₁ = some m) ∧
          (∀ k < cancelled.length, ∃ j < A₂.entries.length, cancelMap k = some j ∧ map₂ j = none ∧
            A₂.entries[j]? = cancelled[k]? ∧ fs_c[k]? = fs₂[j]? ∧ gs_c[k]? = gs₂[j]?) ∧
          (∀ k₁ k₂ j, k₁ < cancelled.length → k₂ < cancelled.length →
            cancelMap k₁ = some j → cancelMap k₂ = some j → k₁ = k₂) ∧
          (∀ j < A₂.entries.length, ∀ ℓ_b ty_b, A₂.entries[j]? = some (.borrowShr ℓ_b ty_b) →
            map₂ j = none → ∃ k < cancelled.length, cancelMap k = some j) ∧
          (∀ ownsSnap L ℓ_phys,
            absEntriesShrFracSum ownsSnap L B₁.entries fs₁ ℓ_phys +
              absEntriesShrFracSum ownsSnap L A₂.entries fs₂ ℓ_phys =
            absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_phys +
              absEntriesShrFracSum ownsSnap L cancelled fs_c ℓ_phys) ∧
          (∀ krate Γ_symB L ℓ_phys,
            absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys B₁.entries +
              absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys A₂.entries =
            absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys A_merged.entries +
              absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys cancelled) ∧
          (∀ ownsSnap Γ_symB L ℓ_phys,
            absEntriesSymBShrFracSum ownsSnap Γ_symB L B₁.entries fs₁ ℓ_phys +
              absEntriesSymBShrFracSum ownsSnap Γ_symB L A₂.entries fs₂ ℓ_phys =
            absEntriesSymBShrFracSum ownsSnap Γ_symB L A_merged.entries fs_m ℓ_phys +
              absEntriesSymBShrFracSum ownsSnap Γ_symB L cancelled fs_c ℓ_phys) ∧
          (∀ ownsSnap L ℓ_phys,
            absEntriesResFracSum ownsSnap L B₁.entries fs₁ ℓ_phys +
              absEntriesResFracSum ownsSnap L A₂.entries fs₂ ℓ_phys =
            absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_phys +
              absEntriesResFracSum ownsSnap L cancelled fs_c ℓ_phys) ∧
          (∀ ℓ_r sn, .loanShr ℓ_r sn ∈ B₁.entries ∨ .loanShr ℓ_r sn ∈ A₂.entries →
            .loanShr ℓ_r sn ∈ A_merged.entries) ∧
          (∀ (env : HiTypeEnv T GF Eff pc) L Γ Γ_symB S γt,
            ([∗list] p ∈ (B₁.entries.zip gs₁).filter (fun p => p.1.isLoanShr), InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ∗
            ([∗list] p ∈ (A₂.entries.zip gs₂).filter (fun p => p.1.isLoanShr), InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
              ([∗list] p ∈ (A_merged.entries.zip gs_m).filter (fun p => p.1.isLoanShr), InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2)) ∧
          (∀ (env : HiTypeEnv T GF Eff pc) L Γ Γ_symB S γt,
            ([∗list] p ∈ (A₂.entries.zip gs₂).filter (fun p => !p.1.isLoanShr), InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
              ([∗list] p ∈ rem₂, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ∗
              InterpAbsEntriesF env L Γ Γ_symB S γt cancelled gs_c) ∧
          (∀ (env : HiTypeEnv T GF Eff pc) L Γ Γ_symB S γt,
            ([∗list] p ∈ (B₁.entries.zip gs₁).filter (fun p => !p.1.isLoanShr), InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ∗
            ([∗list] p ∈ rem₂, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
              ([∗list] p ∈ (A_merged.entries.zip gs_m).filter (fun p => !p.1.isLoanShr), InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2))
  | _, _, _, .union C₁ C₂ newId hne hwaits hnoErased, fs₁, gs₁, fs₂, gs₂, hl₁, gl₁, hl₂, gl₂ => by
    refine ⟨(C₂.entries.zip gs₂).filter (fun p => !p.1.isLoanShr), fs₁ ++ fs₂, gs₁ ++ gs₂, [], [], [],
      (fun i₁ => if i₁ < C₁.entries.length then some i₁ else none),
      (fun i₂ => if i₂ < C₂.entries.length then some (C₁.entries.length + i₂) else none),
      (fun _ => none),
      .union C₁ C₂ newId hne hwaits hnoErased, by simp [hl₁, hl₂], by simp [gl₁, gl₂], rfl, rfl,
      (fun _ h => by cases h),
      (fun i₁ m h => by
        dsimp only at h; split at h <;> cases h; rename_i hlt
        refine ⟨hlt, by simp; omega, ?_, ?_, ?_⟩
        · simp [List.getElem?_append_left hlt]
        · rw [List.getElem?_append_left (hl₁ ▸ hlt)]
        · rw [List.getElem?_append_left (gl₁ ▸ hlt)]),
      (fun i₂ m h => by
        dsimp only at h; split at h <;> cases h; rename_i hlt
        refine ⟨hlt, by simp; omega, ?_, ?_, ?_⟩
        · simp [List.getElem?_append_right (Nat.le_add_right _ _)]
        · rw [List.getElem?_append_right (by omega)]; simp [hl₁]
        · rw [List.getElem?_append_right (by omega)]; simp [gl₁]),
      (fun i₁ i₁' m h1 h2 => by dsimp only at h1 h2; split at h1 <;> split at h2 <;> cases h1 <;> cases h2; rfl),
      (fun i₂ i₂' m h1 h2 => by
        by_cases hlt1 : i₂ < C₂.entries.length <;> by_cases hlt2 : i₂' < C₂.entries.length <;>
          simp [hlt1, hlt2] at h1 h2
        omega),
      (fun i₁ i₂ m h1 h2 => by dsimp only at h1 h2; split at h1 <;> split at h2 <;> cases h1 <;> cases h2; omega),
      (fun m hm => by
        simp only [List.length_append] at hm
        by_cases hlt : m < C₁.entries.length
        · left; exact ⟨m, by simp [hlt]⟩
        · right; exact ⟨m - C₁.entries.length, by simp only [show m - C₁.entries.length < C₂.entries.length by omega, ↓reduceIte]; congr 1; omega⟩),
      (fun i₁ _ _ hi => ⟨i₁, by simp [(List.getElem?_eq_some_iff.mp hi).1]⟩),
      (fun k hk => by cases hk),
      (fun _ _ _ h1 => by cases h1),
      (fun j hj _ _ _ hm => by simp [hj] at hm),
      (fun o L ℓ => by rw [absEntriesShrFracSum_append o L C₁.entries C₂.entries fs₁ fs₂ ℓ hl₁]; simp [absEntriesShrFracSum]),
      (fun kr ΓB L ℓ => by rw [absProjBorrowsShrFracSum_append]; simp [absProjBorrowsShrFracSum]),
      (fun o ΓB L ℓ => by rw [os_absEntriesSymBShrFracSum_append_merge o ΓB L ℓ C₁.entries C₂.entries fs₁ fs₂ hl₁]; simp [absEntriesSymBShrFracSum]),
      (fun o L ℓ => by rw [os_absEntriesResFracSum_append_merge o L ℓ C₁.entries C₂.entries fs₁ fs₂ hl₁]; simp [absEntriesResFracSum]),
      (fun ℓ_r sn h => by simp [List.mem_append]; exact h),
      (fun env L Γ Γ_symB S γt => by
        rw [List.zip_append gl₁, List.filter_append]
        exact (BigSepL.bigSepL_append (PROP := IProp GF)).mpr),
      (fun env L Γ Γ_symB S γt => by
        iintro H2; isplitl [H2]; · iexact H2
        · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial),
      (fun env L Γ Γ_symB S γt => by
        rw [List.zip_append gl₁, List.filter_append]
        exact (BigSepL.bigSepL_append (PROP := IProp GF)).mpr)⟩
  | _, _, _, @MergeAbs.mutCancel C₁ C₂ A ℓ ty v pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ hplain hrest, fs₁, gs₁, fs₂, gs₂, hl₁, gl₁, hl₂, gl₂ => by
    have hn₁ : pre₁.length < fs₁.length := by rw [← hl₁, hes₁]; simp
    have hgn₁ : pre₁.length < gs₁.length := by rw [← gl₁, hes₁]; simp
    have hn₂ : pre₂.length < fs₂.length := by rw [← hl₂, hes₂]; simp
    have hgn₂ : pre₂.length < gs₂.length := by rw [← gl₂, hes₂]; simp
    let fsp₁ := fs₁.take pre₁.length; let f₁ := fs₁[pre₁.length]; let fss₁ := fs₁.drop (pre₁.length + 1)
    let gsp₁ := gs₁.take pre₁.length; let g₁ := gs₁[pre₁.length]; let gss₁ := gs₁.drop (pre₁.length + 1)
    let fsp₂ := fs₂.take pre₂.length; let f₂ := fs₂[pre₂.length]; let fss₂ := fs₂.drop (pre₂.length + 1)
    let gsp₂ := gs₂.take pre₂.length; let g₂ := gs₂[pre₂.length]; let gss₂ := gs₂.drop (pre₂.length + 1)
    have hfs₁ : fs₁ = fsp₁ ++ [f₁] ++ fss₁ := os_list_split_at_merge fs₁ pre₁.length hn₁
    have hgs₁ : gs₁ = gsp₁ ++ [g₁] ++ gss₁ := os_list_split_at_merge gs₁ pre₁.length hgn₁
    have hfs₂ : fs₂ = fsp₂ ++ [f₂] ++ fss₂ := os_list_split_at_merge fs₂ pre₂.length hn₂
    have hgs₂ : gs₂ = gsp₂ ++ [g₂] ++ gss₂ := os_list_split_at_merge gs₂ pre₂.length hgn₂
    have hlp₁ : pre₁.length = fsp₁.length := by simp [fsp₁]; omega
    have hgp₁ : pre₁.length = gsp₁.length := by simp [gsp₁]; omega
    have hlp₂ : pre₂.length = fsp₂.length := by simp [fsp₂]; omega
    have hgp₂ : pre₂.length = gsp₂.length := by simp [gsp₂]; omega
    have hls₁ : suf₁.length = fss₁.length := by
      have hc1 := congrArg List.length hfs₁; have he1 := congrArg List.length hes₁
      simp only [List.length_append, List.length_singleton] at hc1 he1; omega
    have hgs₁_len : suf₁.length = gss₁.length := by
      have hc1 := congrArg List.length hgs₁; have he1 := congrArg List.length hes₁
      simp only [List.length_append, List.length_singleton] at hc1 he1; omega
    have hls₂ : suf₂.length = fss₂.length := by
      have hc2 := congrArg List.length hfs₂; have he2 := congrArg List.length hes₂
      simp only [List.length_append, List.length_singleton] at hc2 he2; omega
    have hgs₂_len : suf₂.length = gss₂.length := by
      have hc2 := congrArg List.length hgs₂; have he2 := congrArg List.length hes₂
      simp only [List.length_append, List.length_singleton] at hc2 he2; omega
    obtain ⟨rem₂, fs_m, gs_m, fs_c, gs_c, cancelled, map₁, map₂, cmap,
        hmc, hlen_m, glen_m, hlen_c, glen_c, hnl_c,
        hm₁, hm₂, hinj₁, hinj₂, hdisj, hsurj, hb1s, hcmap, hcinj, hcsurj,
        hshr_m, hpb_m, hsb_m, hres_m, hls_m, h_l, h_sp2, h_mg⟩ :=
      os_merge_cancelled_pure hrest (fsp₁ ++ fss₁) (gsp₁ ++ gss₁) (fsp₂ ++ fss₂) (gsp₂ ++ gss₂)
        (by simp [hlp₁, hls₁]) (by simp [hgp₁, hgs₁_len]) (by simp [hlp₂, hls₂]) (by simp [hgp₂, hgs₂_len])
    have hz_bm_shr : ∀ o L ℓ_p, absEntryFracVal o L ℓ_p (.borrowMut ℓ v) f₂ = 0 := fun o L ℓ_p => by
      cases f₂ with | none | parked | shr _ => rfl | sub F_in =>
        cases v with | ignored _ => rfl | _ => exact valShrFracSum_zero_of_noLB o L ℓ_p F_in _ hplain
    have hz_bm_sb : ∀ o ΓB L ℓ_p, absEntrySymBShrFracVal o ΓB L ℓ_p (.borrowMut ℓ v) f₂ = 0 := fun o ΓB L ℓ_p => by
      cases f₂ with | none | parked | shr _ => rfl | sub F_in =>
        cases v with | ignored _ => rfl | _ => exact os_valSymBShrFracSum_zero_of_noLB_merge o ΓB L ℓ_p _ hplain
    have hz_bm_res : ∀ o L ℓ_p, absEntryResFracVal o L ℓ_p (.borrowMut ℓ v) f₂ = 0 := fun o L ℓ_p => by
      cases f₂ with | none | parked | shr _ => rfl | sub F_in =>
        cases v with | ignored _ => rfl | _ => exact os_valResFracSum_zero_of_noLB_merge o L ℓ_p F_in _ hplain
    have h1_shr : ∀ o L ℓ_p, absEntriesShrFracSum o L (pre₁ ++ suf₁) (fsp₁ ++ fss₁) ℓ_p = absEntriesShrFracSum o L C₁.entries fs₁ ℓ_p := fun o L ℓ_p => by
      rw [hes₁, hfs₁, os_absEntriesShrFracSum_mid o L ℓ_p pre₁ _ suf₁ fsp₁ f₁ fss₁ hlp₁]
      have hz : absEntryFracVal o L ℓ_p (.loanMut ℓ ty) f₁ = 0 := by cases f₁ <;> rfl
      rw [hz, Rat.add_zero]
    have h2_shr : ∀ o L ℓ_p, absEntriesShrFracSum o L (pre₂ ++ suf₂) (fsp₂ ++ fss₂) ℓ_p = absEntriesShrFracSum o L C₂.entries fs₂ ℓ_p := fun o L ℓ_p => by
      rw [hes₂, hfs₂, os_absEntriesShrFracSum_mid o L ℓ_p pre₂ _ suf₂ fsp₂ f₂ fss₂ hlp₂, hz_bm_shr, Rat.add_zero]
    have h1_sb : ∀ o ΓB L ℓ_p, absEntriesSymBShrFracSum o ΓB L (pre₁ ++ suf₁) (fsp₁ ++ fss₁) ℓ_p = absEntriesSymBShrFracSum o ΓB L C₁.entries fs₁ ℓ_p := fun o ΓB L ℓ_p => by
      rw [hes₁, hfs₁, os_absEntriesSymBShrFracSum_mid o ΓB L ℓ_p pre₁ _ suf₁ fsp₁ f₁ fss₁ hlp₁]
      have hz : absEntrySymBShrFracVal o ΓB L ℓ_p (.loanMut ℓ ty) f₁ = 0 := by cases f₁ <;> rfl
      rw [hz, Rat.add_zero]
    have h2_sb : ∀ o ΓB L ℓ_p, absEntriesSymBShrFracSum o ΓB L (pre₂ ++ suf₂) (fsp₂ ++ fss₂) ℓ_p = absEntriesSymBShrFracSum o ΓB L C₂.entries fs₂ ℓ_p := fun o ΓB L ℓ_p => by
      rw [hes₂, hfs₂, os_absEntriesSymBShrFracSum_mid o ΓB L ℓ_p pre₂ _ suf₂ fsp₂ f₂ fss₂ hlp₂, hz_bm_sb, Rat.add_zero]
    have h1_res : ∀ o L ℓ_p, absEntriesResFracSum o L (pre₁ ++ suf₁) (fsp₁ ++ fss₁) ℓ_p = absEntriesResFracSum o L C₁.entries fs₁ ℓ_p := fun o L ℓ_p => by
      rw [hes₁, hfs₁, os_absEntriesResFracSum_mid o L ℓ_p pre₁ _ suf₁ fsp₁ f₁ fss₁ hlp₁]
      have hz : absEntryResFracVal o L ℓ_p (.loanMut ℓ ty) f₁ = 0 := by cases f₁ <;> rfl
      rw [hz, Rat.add_zero]
    have h2_res : ∀ o L ℓ_p, absEntriesResFracSum o L (pre₂ ++ suf₂) (fsp₂ ++ fss₂) ℓ_p = absEntriesResFracSum o L C₂.entries fs₂ ℓ_p := fun o L ℓ_p => by
      rw [hes₂, hfs₂, os_absEntriesResFracSum_mid o L ℓ_p pre₂ _ suf₂ fsp₂ f₂ fss₂ hlp₂, hz_bm_res, Rat.add_zero]
    have h1_pb : ∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p (pre₁ ++ suf₁) = absProjBorrowsShrFracSum kr ΓB L ℓ_p C₁.entries := fun kr ΓB L ℓ_p => by
      rw [hes₁, absProjBorrowsShrFracSum_append, absProjBorrowsShrFracSum_append, absProjBorrowsShrFracSum_append]
      have hz : absProjBorrowsShrFracSum kr ΓB L ℓ_p [.loanMut ℓ ty] = 0 := by simp [absProjBorrowsShrFracSum]
      rw [hz, Rat.add_zero]
    have h2_pb : ∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p (pre₂ ++ suf₂) = absProjBorrowsShrFracSum kr ΓB L ℓ_p C₂.entries := fun kr ΓB L ℓ_p => by
      rw [hes₂, absProjBorrowsShrFracSum_append, absProjBorrowsShrFracSum_append, absProjBorrowsShrFracSum_append]
      have hz : absProjBorrowsShrFracSum kr ΓB L ℓ_p [.borrowMut ℓ v] = 0 := by simp [absProjBorrowsShrFracSum]
      rw [hz, Rat.add_zero]
    refine ⟨(.borrowMut ℓ v, g₂) :: rem₂, fs_m, gs_m, fs_c, gs_c, cancelled,
      (fun i => (osDropIdxAt pre₁.length i).bind map₁),
      (fun i => (osDropIdxAt pre₂.length i).bind map₂),
      (fun k => (cmap k).map (osUnDropIdx pre₂.length)),
      .mutCancel hes₁ hes₂ hplain hmc, hlen_m, glen_m, hlen_c, glen_c, hnl_c,
      (fun i₁ m h => by
        rw [Option.bind_eq_some_iff] at h; rcases h with ⟨j₁, hj₁, hm⟩
        obtain ⟨hj_lt, hm_lt, he, hf, hg⟩ := hm₁ j₁ m hm
        refine ⟨by rw [hes₁]; simp only [List.length_append, List.length_singleton]; exact osDropIdxAt_lt hj₁ (by simpa using hj_lt), hm_lt,
          by rw [hes₁, osDropIdxAt_getElem? pre₁ _ suf₁ hj₁, he],
          by rw [hfs₁, osDropIdxAt_getElem? fsp₁ f₁ fss₁ (hlp₁ ▸ hj₁), hf],
          by rw [hgs₁, osDropIdxAt_getElem? gsp₁ g₁ gss₁ (hgp₁ ▸ hj₁), hg]⟩),
      (fun i₂ m h => by
        rw [Option.bind_eq_some_iff] at h; rcases h with ⟨j₂, hj₂, hm⟩
        obtain ⟨hj_lt, hm_lt, he, hf, hg⟩ := hm₂ j₂ m hm
        refine ⟨by rw [hes₂]; simp only [List.length_append, List.length_singleton]; exact osDropIdxAt_lt hj₂ (by simpa using hj_lt), hm_lt,
          by rw [hes₂, osDropIdxAt_getElem? pre₂ _ suf₂ hj₂, he],
          by rw [hfs₂, osDropIdxAt_getElem? fsp₂ f₂ fss₂ (hlp₂ ▸ hj₂), hf],
          by rw [hgs₂, osDropIdxAt_getElem? gsp₂ g₂ gss₂ (hgp₂ ▸ hj₂), hg]⟩),
      (fun i₁ i₁' m h1 h2 => by
        rw [Option.bind_eq_some_iff] at h1 h2; rcases h1 with ⟨j₁, hj₁, hm1⟩; rcases h2 with ⟨j₁', hj₁', hm1'⟩
        have := hinj₁ j₁ j₁' m hm1 hm1'; subst this; exact osDropIdxAt_inj hj₁ hj₁'),
      (fun i₂ i₂' m h1 h2 => by
        rw [Option.bind_eq_some_iff] at h1 h2; rcases h1 with ⟨j₂, hj₂, hm2⟩; rcases h2 with ⟨j₂', hj₂', hm2'⟩
        have := hinj₂ j₂ j₂' m hm2 hm2'; subst this; exact osDropIdxAt_inj hj₂ hj₂'),
      (fun i₁ i₂ m h1 h2 => by
        rw [Option.bind_eq_some_iff] at h1 h2; rcases h1 with ⟨j₁, _, hm1⟩; rcases h2 with ⟨j₂, _, hm2⟩
        exact hdisj j₁ j₂ m hm1 hm2),
      (fun m hm => by
        rcases hsurj m hm with ⟨j₁, hj₁⟩ | ⟨j₂, hj₂⟩
        · obtain ⟨hj_lt, _⟩ := hm₁ j₁ m hj₁
          obtain ⟨i₁, _, hi₁⟩ := osDropIdxAt_surj (len_s := suf₁.length) (by simpa using hj_lt)
          exact Or.inl ⟨i₁, by simp [hi₁, hj₁]⟩
        · obtain ⟨hj_lt, _⟩ := hm₂ j₂ m hj₂
          obtain ⟨i₂, _, hi₂⟩ := osDropIdxAt_surj (len_s := suf₂.length) (by simpa using hj_lt)
          exact Or.inr ⟨i₂, by simp [hi₂, hj₂]⟩),
      (fun i₁ ℓ_b ty_b hi => by
        rw [hes₁] at hi
        cases hd : osDropIdxAt pre₁.length i₁ with
        | none =>
          have heq : i₁ = pre₁.length := by
            dsimp only [osDropIdxAt] at hd
            split at hd
            · cases hd
            · split at hd
              · exact beq_iff_eq.mp (by assumption)
              · cases hd
          subst heq; rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hi; simp at hi
        | some j₁ =>
          rw [osDropIdxAt_getElem? pre₁ _ suf₁ hd] at hi
          obtain ⟨m, hm⟩ := hb1s j₁ ℓ_b ty_b hi; exact ⟨m, by simp [hd, hm]⟩),
      (fun k hk => by
        obtain ⟨j, hj, hcj, hm2n, he, hf, hg⟩ := hcmap k hk
        refine ⟨osUnDropIdx pre₂.length j, by rw [hes₂]; simp only [List.length_append, List.length_singleton]; exact osUnDropIdx_lt (by simpa using hj),
          by simp [hcj], by simp [osDropIdxAt_unDropIdx, hm2n],
          by rw [hes₂, osUnDropIdx_getElem?]; exact he,
          by rw [hfs₂, hlp₂, osUnDropIdx_getElem?]; exact hf,
          by rw [hgs₂, hgp₂, osUnDropIdx_getElem?]; exact hg⟩),
      (fun k₁ k₂ j hk₁ hk₂ h1 h2 => by
        dsimp only at h1 h2; rw [Option.map_eq_some_iff] at h1 h2
        rcases h1 with ⟨j₁, hj1, hj1_eq⟩; rcases h2 with ⟨j₂, hj2, hj2_eq⟩
        have heq_u : osUnDropIdx pre₂.length j₁ = osUnDropIdx pre₂.length j₂ := hj1_eq.trans hj2_eq.symm
        have hj_eq : j₁ = j₂ := by
          dsimp only [osUnDropIdx] at heq_u; split at heq_u <;> split at heq_u <;> omega
        exact hcinj k₁ k₂ j₁ hk₁ hk₂ hj1 (hj_eq ▸ hj2)),
      (fun j hj ℓ_b ty_b hget hm => by
        cases hd : osDropIdxAt pre₂.length j with
        | none =>
          have heq : j = pre₂.length := by
            dsimp only [osDropIdxAt] at hd
            split at hd
            · cases hd
            · split at hd
              · exact beq_iff_eq.mp (by assumption)
              · cases hd
          subst heq; rw [hes₂, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hget; simp at hget
        | some j₂ =>
          have hget₂ : (pre₂ ++ suf₂)[j₂]? = some (.borrowShr ℓ_b ty_b) := by
            rw [← osDropIdxAt_getElem? pre₂ _ suf₂ hd, ← hes₂]; exact hget
          have hm₂_none : map₂ j₂ = none := by
            cases hm₂_c : map₂ j₂ with | none => rfl | some m =>
              exfalso; simp [hd, hm₂_c] at hm
          have hj₂_lt : j₂ < (pre₂ ++ suf₂).length := (List.getElem?_eq_some_iff.mp hget₂).1
          obtain ⟨k, hk, hck⟩ := hcsurj j₂ hj₂_lt ℓ_b ty_b hget₂ hm₂_none
          have hud : osUnDropIdx pre₂.length j₂ = j := osUnDropIdx_of_dropIdxAt hd
          exact ⟨k, hk, by simp [hck, hud]⟩),
      fun o L ℓ_p => by rw [← h1_shr o L ℓ_p, ← h2_shr o L ℓ_p]; exact hshr_m o L ℓ_p,
      fun kr ΓB L ℓ_p => by rw [← h1_pb kr ΓB L ℓ_p, ← h2_pb kr ΓB L ℓ_p]; exact hpb_m kr ΓB L ℓ_p,
      fun o ΓB L ℓ_p => by rw [← h1_sb o ΓB L ℓ_p, ← h2_sb o ΓB L ℓ_p]; exact hsb_m o ΓB L ℓ_p,
      fun o L ℓ_p => by rw [← h1_res o L ℓ_p, ← h2_res o L ℓ_p]; exact hres_m o L ℓ_p,
      fun ℓ_r sn h => hls_m ℓ_r sn (by
        rcases h with h | h
        · left; rw [hes₁] at h; simp only [List.mem_append, List.mem_singleton] at h
          rcases h with (h | hc) | h; exact List.mem_append_left _ h; cases hc; exact List.mem_append_right _ h
        · right; rw [hes₂] at h; simp only [List.mem_append, List.mem_singleton] at h
          rcases h with (h | hc) | h; exact List.mem_append_left _ h; cases hc; exact List.mem_append_right _ h),
      fun env L Γ Γ_symB S γt => by
        iintro ⟨H1, H2⟩; iapply (h_l env L Γ Γ_symB S γt)
        isplitl [H1]
        · irevert H1; rw [hes₁, hgs₁]; iintro H1
          icases (os_merge_split_filter_append env L Γ Γ_symB S γt (fun p => p.1.isLoanShr) pre₁ suf₁ (.loanMut ℓ ty) gsp₁ gss₁ g₁ hgp₁ hgs₁_len) $$ H1 with ⟨_, Hr⟩
          iexact Hr
        · irevert H2; rw [hes₂, hgs₂]; iintro H2
          icases (os_merge_split_filter_append env L Γ Γ_symB S γt (fun p => p.1.isLoanShr) pre₂ suf₂ (.borrowMut ℓ v) gsp₂ gss₂ g₂ hgp₂ hgs₂_len) $$ H2 with ⟨_, Hr⟩
          iexact Hr,
      fun env L Γ Γ_symB S γt => by
        iintro H2
        irevert H2; rw [hes₂, hgs₂]; iintro H2
        icases (os_merge_split_filter_append env L Γ Γ_symB S γt (fun p => !p.1.isLoanShr) pre₂ suf₂ (.borrowMut ℓ v) gsp₂ gss₂ g₂ hgp₂ hgs₂_len) $$ H2 with ⟨Hbm, H2'⟩
        have hpr_e : (!(AbsProjEntry.borrowMut ℓ v, g₂).1.isLoanShr) = true := rfl
        irevert Hbm; simp only [hpr_e, ↓reduceIte]; iintro Hbm
        icases h_sp2 env L Γ Γ_symB S γt $$ H2' with ⟨Hrem, Hc⟩
        isplitr [Hc]
        · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hbm Hrem
        · iexact Hc,
      fun env L Γ Γ_symB S γt => by
        iintro ⟨H1, H2⟩
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H2 with ⟨_, Hrem⟩
        iapply (h_mg env L Γ Γ_symB S γt)
        isplitl [H1]
        · irevert H1; rw [hes₁, hgs₁]; iintro H1
          icases (os_merge_split_filter_append env L Γ Γ_symB S γt (fun p => !p.1.isLoanShr) pre₁ suf₁ (.loanMut ℓ ty) gsp₁ gss₁ g₁ hgp₁ hgs₁_len) $$ H1 with ⟨_, Hr⟩
          iexact Hr
        · iexact Hrem⟩
  | _, _, _, @MergeAbs.shrCancel C₁ C₂ A ℓ snap ty pre₂ suf₂ hloan hes₂ hrest, fs₁, gs₁, fs₂, gs₂, hl₁, gl₁, hl₂, gl₂ => by
    have hn₂ : pre₂.length < fs₂.length := by rw [← hl₂, hes₂]; simp
    have hgn₂ : pre₂.length < gs₂.length := by rw [← gl₂, hes₂]; simp
    let fsp₂ := fs₂.take pre₂.length; let f₂ := fs₂[pre₂.length]; let fss₂ := fs₂.drop (pre₂.length + 1)
    let gsp₂ := gs₂.take pre₂.length; let g₂ := gs₂[pre₂.length]; let gss₂ := gs₂.drop (pre₂.length + 1)
    have hfs₂ : fs₂ = fsp₂ ++ [f₂] ++ fss₂ := os_list_split_at_merge fs₂ pre₂.length hn₂
    have hgs₂ : gs₂ = gsp₂ ++ [g₂] ++ gss₂ := os_list_split_at_merge gs₂ pre₂.length hgn₂
    have hlp₂ : pre₂.length = fsp₂.length := by simp [fsp₂]; omega
    have hgp₂ : pre₂.length = gsp₂.length := by simp [gsp₂]; omega
    have hls₂ : suf₂.length = fss₂.length := by
      have hc2 := congrArg List.length hfs₂; have he2 := congrArg List.length hes₂
      simp only [List.length_append, List.length_singleton] at hc2 he2; omega
    have hgs₂_len : suf₂.length = gss₂.length := by
      have hc2 := congrArg List.length hgs₂; have he2 := congrArg List.length hes₂
      simp only [List.length_append, List.length_singleton] at hc2 he2; omega
    obtain ⟨rem₂, fs_m, gs_m, fs_c, gs_c, cancelled, map₁, map₂, cmap,
        hmc, hlen_m, glen_m, hlen_c, glen_c, hnl_c,
        hm₁, hm₂, hinj₁, hinj₂, hdisj, hsurj, hb1s, hcmap, hcinj, hcsurj,
        hshr_m, hpb_m, hsb_m, hres_m, hls_m, h_l, h_sp2, h_mg⟩ :=
      os_merge_cancelled_pure hrest fs₁ gs₁ (fsp₂ ++ fss₂) (gsp₂ ++ gss₂)
        hl₁ gl₁ (by simp [hlp₂, hls₂]) (by simp [hgp₂, hgs₂_len])
    have h2_shr : ∀ o L ℓ_p, absEntriesShrFracSum o L C₂.entries fs₂ ℓ_p =
        absEntryFracVal o L ℓ_p (.borrowShr ℓ ty) f₂ + absEntriesShrFracSum o L (pre₂ ++ suf₂) (fsp₂ ++ fss₂) ℓ_p := fun o L ℓ_p => by
      rw [hes₂, hfs₂, os_absEntriesShrFracSum_mid o L ℓ_p pre₂ _ suf₂ fsp₂ f₂ fss₂ hlp₂]; grind
    have h2_sb : ∀ o ΓB L ℓ_p, absEntriesSymBShrFracSum o ΓB L C₂.entries fs₂ ℓ_p =
        absEntriesSymBShrFracSum o ΓB L (pre₂ ++ suf₂) (fsp₂ ++ fss₂) ℓ_p := fun o ΓB L ℓ_p => by
      rw [hes₂, hfs₂, os_absEntriesSymBShrFracSum_mid o ΓB L ℓ_p pre₂ _ suf₂ fsp₂ f₂ fss₂ hlp₂]
      have hz : absEntrySymBShrFracVal o ΓB L ℓ_p (.borrowShr ℓ ty) f₂ = 0 := by cases f₂ <;> rfl
      rw [hz, Rat.add_zero]
    have h2_res : ∀ o L ℓ_p, absEntriesResFracSum o L C₂.entries fs₂ ℓ_p =
        absEntriesResFracSum o L (pre₂ ++ suf₂) (fsp₂ ++ fss₂) ℓ_p := fun o L ℓ_p => by
      rw [hes₂, hfs₂, os_absEntriesResFracSum_mid o L ℓ_p pre₂ _ suf₂ fsp₂ f₂ fss₂ hlp₂]
      have hz : absEntryResFracVal o L ℓ_p (.borrowShr ℓ ty) f₂ = 0 := by cases f₂ <;> rfl
      rw [hz, Rat.add_zero]
    have h2_pb : ∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p C₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p (pre₂ ++ suf₂) := fun kr ΓB L ℓ_p => by
      rw [hes₂, absProjBorrowsShrFracSum_append, absProjBorrowsShrFracSum_append, absProjBorrowsShrFracSum_append]
      have hz : absProjBorrowsShrFracSum kr ΓB L ℓ_p [.borrowShr ℓ ty] = 0 := by simp [absProjBorrowsShrFracSum]
      rw [hz, Rat.add_zero]
    refine ⟨rem₂, fs_m, gs_m, f₂ :: fs_c, g₂ :: gs_c, .borrowShr ℓ ty :: cancelled,
      map₁, (fun i => (osDropIdxAt pre₂.length i).bind map₂),
      (fun | 0 => some pre₂.length | k' + 1 => (cmap k').map (osUnDropIdx pre₂.length)),
      .shrCancel hloan hes₂ hmc, hlen_m, glen_m, by simp [hlen_c], by simp [glen_c],
      (fun e he => by rcases List.mem_cons.mp he with rfl | htl; rfl; exact hnl_c e htl),
      hm₁,
      (fun i₂ m h => by
        rw [Option.bind_eq_some_iff] at h; rcases h with ⟨j₂, hj₂, hm⟩
        obtain ⟨hj_lt, hm_lt, he, hf, hg⟩ := hm₂ j₂ m hm
        refine ⟨by rw [hes₂]; simp only [List.length_append, List.length_singleton]; exact osDropIdxAt_lt hj₂ (by simpa using hj_lt), hm_lt,
          by rw [hes₂, osDropIdxAt_getElem? pre₂ _ suf₂ hj₂, he],
          by rw [hfs₂, osDropIdxAt_getElem? fsp₂ f₂ fss₂ (hlp₂ ▸ hj₂), hf],
          by rw [hgs₂, osDropIdxAt_getElem? gsp₂ g₂ gss₂ (hgp₂ ▸ hj₂), hg]⟩),
      hinj₁,
      (fun i₂ i₂' m h1 h2 => by
        rw [Option.bind_eq_some_iff] at h1 h2; rcases h1 with ⟨j₂, hj₂, hm2⟩; rcases h2 with ⟨j₂', hj₂', hm2'⟩
        have := hinj₂ j₂ j₂' m hm2 hm2'; subst this; exact osDropIdxAt_inj hj₂ hj₂'),
      (fun i₁ i₂ m h1 h2 => by
        rw [Option.bind_eq_some_iff] at h2; rcases h2 with ⟨j₂, _, hm2⟩
        exact hdisj i₁ j₂ m h1 hm2),
      (fun m hm => by
        rcases hsurj m hm with ⟨i₁, hi₁⟩ | ⟨j₂, hj₂⟩
        · exact Or.inl ⟨i₁, hi₁⟩
        · obtain ⟨hj_lt, _⟩ := hm₂ j₂ m hj₂
          obtain ⟨i₂, _, hi₂⟩ := osDropIdxAt_surj (len_s := suf₂.length) (by simpa using hj_lt)
          exact Or.inr ⟨i₂, by simp [hi₂, hj₂]⟩),
      hb1s,
      (fun k hk => by
        cases k with
        | zero =>
          refine ⟨pre₂.length, by rw [hes₂]; simp, rfl, by simp [osDropIdxAt_self_none], ?_, ?_, ?_⟩
          · rw [hes₂, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
          · rw [hfs₂, List.append_assoc, List.getElem?_append_right (hlp₂ ▸ Nat.le_refl _)]; simp [hlp₂]
          · rw [hgs₂, List.append_assoc, List.getElem?_append_right (hgp₂ ▸ Nat.le_refl _)]; simp [hgp₂]
        | succ k' =>
          obtain ⟨j, hj, hcj, hm2n, he, hf, hg⟩ := hcmap k' (Nat.lt_of_succ_lt_succ (by simpa using hk))
          refine ⟨osUnDropIdx pre₂.length j, by rw [hes₂]; simp only [List.length_append, List.length_singleton]; exact osUnDropIdx_lt (by simpa using hj),
            by simp [hcj], by simp [osDropIdxAt_unDropIdx, hm2n],
            by rw [hes₂, osUnDropIdx_getElem?]; simpa using he,
            by rw [hfs₂, hlp₂, osUnDropIdx_getElem?]; simpa using hf,
            by rw [hgs₂, hgp₂, osUnDropIdx_getElem?]; simpa using hg⟩),
      (fun k₁ k₂ j hk₁ hk₂ h1 h2 => by
        cases k₁ with
        | zero =>
          cases k₂ with | zero => rfl | succ k₂' =>
            dsimp only at h1 h2; rw [Option.map_eq_some_iff] at h2; rcases h2 with ⟨j₂, _, h2eq⟩
            cases h1; exfalso; dsimp only [osUnDropIdx] at h2eq; split at h2eq <;> omega
        | succ k₁' =>
          cases k₂ with
          | zero =>
            dsimp only at h1 h2; rw [Option.map_eq_some_iff] at h1; rcases h1 with ⟨j₁, _, h1eq⟩
            cases h2; exfalso; dsimp only [osUnDropIdx] at h1eq; split at h1eq <;> omega
          | succ k₂' =>
            dsimp only at h1 h2; rw [Option.map_eq_some_iff] at h1 h2
            rcases h1 with ⟨j₁, hj1, h1eq⟩; rcases h2 with ⟨j₂, hj2, h2eq⟩
            have heq_u : osUnDropIdx pre₂.length j₁ = osUnDropIdx pre₂.length j₂ := h1eq.trans h2eq.symm
            have hj_eq : j₁ = j₂ := by dsimp only [osUnDropIdx] at heq_u; split at heq_u <;> split at heq_u <;> omega
            exact congrArg Nat.succ (hcinj k₁' k₂' j₁ (Nat.lt_of_succ_lt_succ (by simpa using hk₁))
              (Nat.lt_of_succ_lt_succ (by simpa using hk₂)) hj1 (hj_eq ▸ hj2))),
      (fun j hj ℓ_b ty_b hget hm => by
        cases hd : osDropIdxAt pre₂.length j with
        | none =>
          have heq : j = pre₂.length := by
            dsimp only [osDropIdxAt] at hd
            split at hd
            · cases hd
            · split at hd
              · exact beq_iff_eq.mp (by assumption)
              · cases hd
          subst heq; exact ⟨0, Nat.zero_lt_succ _, rfl⟩
        | some j₂ =>
          have hget₂ : (pre₂ ++ suf₂)[j₂]? = some (.borrowShr ℓ_b ty_b) := by
            rw [← osDropIdxAt_getElem? pre₂ _ suf₂ hd, ← hes₂]; exact hget
          have hm₂_none : map₂ j₂ = none := by
            cases hm₂_c : map₂ j₂ with | none => rfl | some m =>
              exfalso; simp [hd, hm₂_c] at hm
          have hj₂_lt : j₂ < (pre₂ ++ suf₂).length := (List.getElem?_eq_some_iff.mp hget₂).1
          obtain ⟨k', hk', hck'⟩ := hcsurj j₂ hj₂_lt ℓ_b ty_b hget₂ hm₂_none
          have hud : osUnDropIdx pre₂.length j₂ = j := osUnDropIdx_of_dropIdxAt hd
          exact ⟨k' + 1, Nat.succ_lt_succ (by simpa using hk'), by simp [hck', hud]⟩),
      (fun o L ℓ_p => by rw [h2_shr o L ℓ_p, absEntriesShrFracSum_cons]; have hh := hshr_m o L ℓ_p; grind),
      (fun kr ΓB L ℓ_p => by
        rw [h2_pb kr ΓB L ℓ_p]; have hp0 : absProjBorrowsShrFracSum kr ΓB L ℓ_p (.borrowShr ℓ ty :: cancelled) =
          absProjBorrowsShrFracSum kr ΓB L ℓ_p cancelled := by simp [absProjBorrowsShrFracSum]
        rw [hp0]; exact hpb_m kr ΓB L ℓ_p),
      (fun o ΓB L ℓ_p => by
        rw [h2_sb o ΓB L ℓ_p, absEntriesSymBShrFracSum_cons]
        have hz : absEntrySymBShrFracVal o ΓB L ℓ_p (.borrowShr ℓ ty) f₂ = 0 := by cases f₂ <;> rfl
        rw [hz, Rat.zero_add]; exact hsb_m o ΓB L ℓ_p),
      (fun o L ℓ_p => by
        rw [h2_res o L ℓ_p, absEntriesResFracSum_cons]
        have hz : absEntryResFracVal o L ℓ_p (.borrowShr ℓ ty) f₂ = 0 := by cases f₂ <;> rfl
        rw [hz, Rat.zero_add]; exact hres_m o L ℓ_p),
      (fun ℓ_r sn h => hls_m ℓ_r sn (by
        rcases h with h | h
        · exact Or.inl h
        · right; rw [hes₂] at h; simp only [List.mem_append, List.mem_singleton] at h
          rcases h with (h | hc) | h; exact List.mem_append_left _ h; cases hc; exact List.mem_append_right _ h)),
      (fun env L Γ Γ_symB S γt => by
        iintro ⟨H1, H2⟩; iapply (h_l env L Γ Γ_symB S γt)
        isplitl [H1]; · iexact H1
        · irevert H2; rw [hes₂, hgs₂]; iintro H2
          icases (os_merge_split_filter_append env L Γ Γ_symB S γt (fun p => p.1.isLoanShr) pre₂ suf₂ (.borrowShr ℓ ty) gsp₂ gss₂ g₂ hgp₂ hgs₂_len) $$ H2 with ⟨_, Hr⟩
          iexact Hr),
      (fun env L Γ Γ_symB S γt => by
        iintro H2
        irevert H2; rw [hes₂, hgs₂]; iintro H2
        icases (os_merge_split_filter_append env L Γ Γ_symB S γt (fun p => !p.1.isLoanShr) pre₂ suf₂ (.borrowShr ℓ ty) gsp₂ gss₂ g₂ hgp₂ hgs₂_len) $$ H2 with ⟨Hdrop, H2'⟩
        have hpr_e : (!(AbsProjEntry.borrowShr ℓ ty, g₂).1.isLoanShr) = true := rfl
        irevert Hdrop; simp only [hpr_e, ↓reduceIte]; iintro Hdrop
        icases h_sp2 env L Γ Γ_symB S γt $$ H2' with ⟨Hrem, Hc⟩
        isplitl [Hrem]; · iexact Hrem
        iapply (InterpAbsEntriesF_cons env L Γ Γ_symB S γt (.borrowShr ℓ ty) cancelled g₂ gs_c).mpr
        iframe Hdrop Hc),
      h_mg⟩
  | _, _, _, @MergeAbs.projCancel C₁ C₂ A σ τ₁ τ₂ R₁ R₂ pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ hmatch hrest, fs₁, gs₁, fs₂, gs₂, hl₁, gl₁, hl₂, gl₂ => by
    have hn₁ : pre₁.length < fs₁.length := by rw [← hl₁, hes₁]; simp
    have hgn₁ : pre₁.length < gs₁.length := by rw [← gl₁, hes₁]; simp
    have hn₂ : pre₂.length < fs₂.length := by rw [← hl₂, hes₂]; simp
    have hgn₂ : pre₂.length < gs₂.length := by rw [← gl₂, hes₂]; simp
    let fsp₁ := fs₁.take pre₁.length; let f₁ := fs₁[pre₁.length]; let fss₁ := fs₁.drop (pre₁.length + 1)
    let gsp₁ := gs₁.take pre₁.length; let g₁ := gs₁[pre₁.length]; let gss₁ := gs₁.drop (pre₁.length + 1)
    let fsp₂ := fs₂.take pre₂.length; let f₂ := fs₂[pre₂.length]; let fss₂ := fs₂.drop (pre₂.length + 1)
    let gsp₂ := gs₂.take pre₂.length; let g₂ := gs₂[pre₂.length]; let gss₂ := gs₂.drop (pre₂.length + 1)
    have hfs₁ : fs₁ = fsp₁ ++ [f₁] ++ fss₁ := os_list_split_at_merge fs₁ pre₁.length hn₁
    have hgs₁ : gs₁ = gsp₁ ++ [g₁] ++ gss₁ := os_list_split_at_merge gs₁ pre₁.length hgn₁
    have hfs₂ : fs₂ = fsp₂ ++ [f₂] ++ fss₂ := os_list_split_at_merge fs₂ pre₂.length hn₂
    have hgs₂ : gs₂ = gsp₂ ++ [g₂] ++ gss₂ := os_list_split_at_merge gs₂ pre₂.length hgn₂
    have hlp₁ : pre₁.length = fsp₁.length := by simp [fsp₁]; omega
    have hgp₁ : pre₁.length = gsp₁.length := by simp [gsp₁]; omega
    have hlp₂ : pre₂.length = fsp₂.length := by simp [fsp₂]; omega
    have hgp₂ : pre₂.length = gsp₂.length := by simp [gsp₂]; omega
    have hls₁ : suf₁.length = fss₁.length := by
      have hc1 := congrArg List.length hfs₁; have he1 := congrArg List.length hes₁
      simp only [List.length_append, List.length_singleton] at hc1 he1; omega
    have hgs₁_len : suf₁.length = gss₁.length := by
      have hc1 := congrArg List.length hgs₁; have he1 := congrArg List.length hes₁
      simp only [List.length_append, List.length_singleton] at hc1 he1; omega
    have hls₂ : suf₂.length = fss₂.length := by
      have hc2 := congrArg List.length hfs₂; have he2 := congrArg List.length hes₂
      simp only [List.length_append, List.length_singleton] at hc2 he2; omega
    have hgs₂_len : suf₂.length = gss₂.length := by
      have hc2 := congrArg List.length hgs₂; have he2 := congrArg List.length hes₂
      simp only [List.length_append, List.length_singleton] at hc2 he2; omega
    obtain ⟨rem₂, fs_m, gs_m, fs_c, gs_c, cancelled, map₁, map₂, cmap,
        hmc, hlen_m, glen_m, hlen_c, glen_c, hnl_c,
        hm₁, hm₂, hinj₁, hinj₂, hdisj, hsurj, hb1s, hcmap, hcinj, hcsurj,
        hshr_m, hpb_m, hsb_m, hres_m, hls_m, h_l, h_sp2, h_mg⟩ :=
      os_merge_cancelled_pure hrest (fsp₁ ++ fss₁) (gsp₁ ++ gss₁) (fsp₂ ++ fss₂) (gsp₂ ++ gss₂)
        (by simp [hlp₁, hls₁]) (by simp [hgp₁, hgs₁_len]) (by simp [hlp₂, hls₂]) (by simp [hgp₂, hgs₂_len])
    have h1_shr : ∀ o L ℓ_p, absEntriesShrFracSum o L (pre₁ ++ suf₁) (fsp₁ ++ fss₁) ℓ_p = absEntriesShrFracSum o L C₁.entries fs₁ ℓ_p := fun o L ℓ_p => by
      rw [hes₁, hfs₁, os_absEntriesShrFracSum_mid o L ℓ_p pre₁ _ suf₁ fsp₁ f₁ fss₁ hlp₁]
      have hz : absEntryFracVal o L ℓ_p (.projLoans σ τ₁ R₁) f₁ = 0 := by cases f₁ <;> rfl
      rw [hz, Rat.add_zero]
    have h2_shr : ∀ o L ℓ_p, absEntriesShrFracSum o L (pre₂ ++ suf₂) (fsp₂ ++ fss₂) ℓ_p = absEntriesShrFracSum o L C₂.entries fs₂ ℓ_p := fun o L ℓ_p => by
      rw [hes₂, hfs₂, os_absEntriesShrFracSum_mid o L ℓ_p pre₂ _ suf₂ fsp₂ f₂ fss₂ hlp₂]
      have hz : absEntryFracVal o L ℓ_p (.projBorrows σ τ₂ R₂) f₂ = 0 := by cases f₂ <;> rfl
      rw [hz, Rat.add_zero]
    have h1_sb : ∀ o ΓB L ℓ_p, absEntriesSymBShrFracSum o ΓB L (pre₁ ++ suf₁) (fsp₁ ++ fss₁) ℓ_p = absEntriesSymBShrFracSum o ΓB L C₁.entries fs₁ ℓ_p := fun o ΓB L ℓ_p => by
      rw [hes₁, hfs₁, os_absEntriesSymBShrFracSum_mid o ΓB L ℓ_p pre₁ _ suf₁ fsp₁ f₁ fss₁ hlp₁]
      have hz : absEntrySymBShrFracVal o ΓB L ℓ_p (.projLoans σ τ₁ R₁) f₁ = 0 := by cases f₁ <;> rfl
      rw [hz, Rat.add_zero]
    have h2_sb : ∀ o ΓB L ℓ_p, absEntriesSymBShrFracSum o ΓB L (pre₂ ++ suf₂) (fsp₂ ++ fss₂) ℓ_p = absEntriesSymBShrFracSum o ΓB L C₂.entries fs₂ ℓ_p := fun o ΓB L ℓ_p => by
      rw [hes₂, hfs₂, os_absEntriesSymBShrFracSum_mid o ΓB L ℓ_p pre₂ _ suf₂ fsp₂ f₂ fss₂ hlp₂]
      have hz : absEntrySymBShrFracVal o ΓB L ℓ_p (.projBorrows σ τ₂ R₂) f₂ = 0 := by cases f₂ <;> rfl
      rw [hz, Rat.add_zero]
    have h1_res : ∀ o L ℓ_p, absEntriesResFracSum o L (pre₁ ++ suf₁) (fsp₁ ++ fss₁) ℓ_p = absEntriesResFracSum o L C₁.entries fs₁ ℓ_p := fun o L ℓ_p => by
      rw [hes₁, hfs₁, os_absEntriesResFracSum_mid o L ℓ_p pre₁ _ suf₁ fsp₁ f₁ fss₁ hlp₁]
      have hz : absEntryResFracVal o L ℓ_p (.projLoans σ τ₁ R₁) f₁ = 0 := by cases f₁ <;> rfl
      rw [hz, Rat.add_zero]
    have h2_res : ∀ o L ℓ_p, absEntriesResFracSum o L (pre₂ ++ suf₂) (fsp₂ ++ fss₂) ℓ_p = absEntriesResFracSum o L C₂.entries fs₂ ℓ_p := fun o L ℓ_p => by
      rw [hes₂, hfs₂, os_absEntriesResFracSum_mid o L ℓ_p pre₂ _ suf₂ fsp₂ f₂ fss₂ hlp₂]
      have hz : absEntryResFracVal o L ℓ_p (.projBorrows σ τ₂ R₂) f₂ = 0 := by cases f₂ <;> rfl
      rw [hz, Rat.add_zero]
    have h1_pb : ∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p (pre₁ ++ suf₁) = absProjBorrowsShrFracSum kr ΓB L ℓ_p C₁.entries := fun kr ΓB L ℓ_p => by
      rw [hes₁, absProjBorrowsShrFracSum_append, absProjBorrowsShrFracSum_append, absProjBorrowsShrFracSum_append]
      have hz : absProjBorrowsShrFracSum kr ΓB L ℓ_p [.projLoans σ τ₁ R₁] = 0 := by simp [absProjBorrowsShrFracSum]
      rw [hz, Rat.add_zero]
    have h2_pb : ∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p C₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p [.projBorrows σ τ₂ R₂] + absProjBorrowsShrFracSum kr ΓB L ℓ_p (pre₂ ++ suf₂) := fun kr ΓB L ℓ_p => by
      rw [hes₂, absProjBorrowsShrFracSum_append, absProjBorrowsShrFracSum_append, absProjBorrowsShrFracSum_append]; grind
    refine ⟨rem₂, fs_m, gs_m, f₂ :: fs_c, g₂ :: gs_c, .projBorrows σ τ₂ R₂ :: cancelled,
      (fun i => (osDropIdxAt pre₁.length i).bind map₁),
      (fun i => (osDropIdxAt pre₂.length i).bind map₂),
      (fun | 0 => some pre₂.length | k' + 1 => (cmap k').map (osUnDropIdx pre₂.length)),
      .projCancel hes₁ hes₂ hmatch hmc, hlen_m, glen_m, by simp [hlen_c], by simp [glen_c],
      (fun e he => by rcases List.mem_cons.mp he with rfl | htl; rfl; exact hnl_c e htl),
      (fun i₁ m h => by
        rw [Option.bind_eq_some_iff] at h; rcases h with ⟨j₁, hj₁, hm⟩
        obtain ⟨hj_lt, hm_lt, he, hf, hg⟩ := hm₁ j₁ m hm
        refine ⟨by rw [hes₁]; simp only [List.length_append, List.length_singleton]; exact osDropIdxAt_lt hj₁ (by simpa using hj_lt), hm_lt,
          by rw [hes₁, osDropIdxAt_getElem? pre₁ _ suf₁ hj₁, he],
          by rw [hfs₁, osDropIdxAt_getElem? fsp₁ f₁ fss₁ (hlp₁ ▸ hj₁), hf],
          by rw [hgs₁, osDropIdxAt_getElem? gsp₁ g₁ gss₁ (hgp₁ ▸ hj₁), hg]⟩),
      (fun i₂ m h => by
        rw [Option.bind_eq_some_iff] at h; rcases h with ⟨j₂, hj₂, hm⟩
        obtain ⟨hj_lt, hm_lt, he, hf, hg⟩ := hm₂ j₂ m hm
        refine ⟨by rw [hes₂]; simp only [List.length_append, List.length_singleton]; exact osDropIdxAt_lt hj₂ (by simpa using hj_lt), hm_lt,
          by rw [hes₂, osDropIdxAt_getElem? pre₂ _ suf₂ hj₂, he],
          by rw [hfs₂, osDropIdxAt_getElem? fsp₂ f₂ fss₂ (hlp₂ ▸ hj₂), hf],
          by rw [hgs₂, osDropIdxAt_getElem? gsp₂ g₂ gss₂ (hgp₂ ▸ hj₂), hg]⟩),
      (fun i₁ i₁' m h1 h2 => by
        rw [Option.bind_eq_some_iff] at h1 h2; rcases h1 with ⟨j₁, hj₁, hm1⟩; rcases h2 with ⟨j₁', hj₁', hm1'⟩
        have := hinj₁ j₁ j₁' m hm1 hm1'; subst this; exact osDropIdxAt_inj hj₁ hj₁'),
      (fun i₂ i₂' m h1 h2 => by
        rw [Option.bind_eq_some_iff] at h1 h2; rcases h1 with ⟨j₂, hj₂, hm2⟩; rcases h2 with ⟨j₂', hj₂', hm2'⟩
        have := hinj₂ j₂ j₂' m hm2 hm2'; subst this; exact osDropIdxAt_inj hj₂ hj₂'),
      (fun i₁ i₂ m h1 h2 => by
        rw [Option.bind_eq_some_iff] at h1 h2; rcases h1 with ⟨j₁, _, hm1⟩; rcases h2 with ⟨j₂, _, hm2⟩
        exact hdisj j₁ j₂ m hm1 hm2),
      (fun m hm => by
        rcases hsurj m hm with ⟨j₁, hj₁⟩ | ⟨j₂, hj₂⟩
        · obtain ⟨hj_lt, _⟩ := hm₁ j₁ m hj₁
          obtain ⟨i₁, _, hi₁⟩ := osDropIdxAt_surj (len_s := suf₁.length) (by simpa using hj_lt)
          exact Or.inl ⟨i₁, by simp [hi₁, hj₁]⟩
        · obtain ⟨hj_lt, _⟩ := hm₂ j₂ m hj₂
          obtain ⟨i₂, _, hi₂⟩ := osDropIdxAt_surj (len_s := suf₂.length) (by simpa using hj_lt)
          exact Or.inr ⟨i₂, by simp [hi₂, hj₂]⟩),
      (fun i₁ ℓ_b ty_b hi => by
        rw [hes₁] at hi
        cases hd : osDropIdxAt pre₁.length i₁ with
        | none =>
          have heq : i₁ = pre₁.length := by
            dsimp only [osDropIdxAt] at hd
            split at hd
            · cases hd
            · split at hd
              · exact beq_iff_eq.mp (by assumption)
              · cases hd
          subst heq; rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hi; simp at hi
        | some j₁ =>
          rw [osDropIdxAt_getElem? pre₁ _ suf₁ hd] at hi
          obtain ⟨m, hm⟩ := hb1s j₁ ℓ_b ty_b hi; exact ⟨m, by simp [hd, hm]⟩),
      (fun k hk => by
        cases k with
        | zero =>
          refine ⟨pre₂.length, by rw [hes₂]; simp, rfl, by simp [osDropIdxAt_self_none], ?_, ?_, ?_⟩
          · rw [hes₂, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
          · rw [hfs₂, List.append_assoc, List.getElem?_append_right (hlp₂ ▸ Nat.le_refl _)]; simp [hlp₂]
          · rw [hgs₂, List.append_assoc, List.getElem?_append_right (hgp₂ ▸ Nat.le_refl _)]; simp [hgp₂]
        | succ k' =>
          obtain ⟨j, hj, hcj, hm2n, he, hf, hg⟩ := hcmap k' (Nat.lt_of_succ_lt_succ (by simpa using hk))
          refine ⟨osUnDropIdx pre₂.length j, by rw [hes₂]; simp only [List.length_append, List.length_singleton]; exact osUnDropIdx_lt (by simpa using hj),
            by simp [hcj], by simp [osDropIdxAt_unDropIdx, hm2n],
            by rw [hes₂, osUnDropIdx_getElem?]; simpa using he,
            by rw [hfs₂, hlp₂, osUnDropIdx_getElem?]; simpa using hf,
            by rw [hgs₂, hgp₂, osUnDropIdx_getElem?]; simpa using hg⟩),
      (fun k₁ k₂ j hk₁ hk₂ h1 h2 => by
        cases k₁ with
        | zero =>
          cases k₂ with | zero => rfl | succ k₂' =>
            dsimp only at h1 h2; rw [Option.map_eq_some_iff] at h2; rcases h2 with ⟨j₂, _, h2eq⟩
            cases h1; exfalso; dsimp only [osUnDropIdx] at h2eq; split at h2eq <;> omega
        | succ k₁' =>
          cases k₂ with
          | zero =>
            dsimp only at h1 h2; rw [Option.map_eq_some_iff] at h1; rcases h1 with ⟨j₁, _, h1eq⟩
            cases h2; exfalso; dsimp only [osUnDropIdx] at h1eq; split at h1eq <;> omega
          | succ k₂' =>
            dsimp only at h1 h2; rw [Option.map_eq_some_iff] at h1 h2
            rcases h1 with ⟨j₁, hj1, h1eq⟩; rcases h2 with ⟨j₂, hj2, h2eq⟩
            have heq_u : osUnDropIdx pre₂.length j₁ = osUnDropIdx pre₂.length j₂ := h1eq.trans h2eq.symm
            have hj_eq : j₁ = j₂ := by dsimp only [osUnDropIdx] at heq_u; split at heq_u <;> split at heq_u <;> omega
            exact congrArg Nat.succ (hcinj k₁' k₂' j₁ (Nat.lt_of_succ_lt_succ (by simpa using hk₁))
              (Nat.lt_of_succ_lt_succ (by simpa using hk₂)) hj1 (hj_eq ▸ hj2))),
      (fun j hj ℓ_b ty_b hget hm => by
        cases hd : osDropIdxAt pre₂.length j with
        | none =>
          have heq : j = pre₂.length := by
            dsimp only [osDropIdxAt] at hd
            split at hd
            · cases hd
            · split at hd
              · exact beq_iff_eq.mp (by assumption)
              · cases hd
          subst heq; rw [hes₂, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hget; simp at hget
        | some j₂ =>
          have hget₂ : (pre₂ ++ suf₂)[j₂]? = some (.borrowShr ℓ_b ty_b) := by
            rw [← osDropIdxAt_getElem? pre₂ _ suf₂ hd, ← hes₂]; exact hget
          have hm₂_none : map₂ j₂ = none := by
            cases hm₂_c : map₂ j₂ with | none => rfl | some m => exfalso; simp [hd, hm₂_c] at hm
          have hj₂_lt : j₂ < (pre₂ ++ suf₂).length := (List.getElem?_eq_some_iff.mp hget₂).1
          obtain ⟨k', hk', hck'⟩ := hcsurj j₂ hj₂_lt ℓ_b ty_b hget₂ hm₂_none
          have hud : osUnDropIdx pre₂.length j₂ = j := osUnDropIdx_of_dropIdxAt hd
          exact ⟨k' + 1, Nat.succ_lt_succ (by simpa using hk'), by simp [hck', hud]⟩),
      (fun o L ℓ_p => by
        rw [← h1_shr o L ℓ_p, ← h2_shr o L ℓ_p, absEntriesShrFracSum_cons]
        have hz : absEntryFracVal o L ℓ_p (.projBorrows σ τ₂ R₂) f₂ = 0 := by cases f₂ <;> rfl
        rw [hz, Rat.zero_add]; exact hshr_m o L ℓ_p),
      (fun kr ΓB L ℓ_p => by
        rw [← h1_pb kr ΓB L ℓ_p, h2_pb kr ΓB L ℓ_p]
        have hp_c : absProjBorrowsShrFracSum kr ΓB L ℓ_p (.projBorrows σ τ₂ R₂ :: cancelled) =
            absProjBorrowsShrFracSum kr ΓB L ℓ_p [.projBorrows σ τ₂ R₂] + absProjBorrowsShrFracSum kr ΓB L ℓ_p cancelled := by
          simpa using absProjBorrowsShrFracSum_append kr ΓB L ℓ_p [.projBorrows σ τ₂ R₂] cancelled
        rw [hp_c]; have hp := hpb_m kr ΓB L ℓ_p; grind),
      (fun o ΓB L ℓ_p => by
        rw [← h1_sb o ΓB L ℓ_p, ← h2_sb o ΓB L ℓ_p, absEntriesSymBShrFracSum_cons]
        have hz : absEntrySymBShrFracVal o ΓB L ℓ_p (.projBorrows σ τ₂ R₂) f₂ = 0 := by cases f₂ <;> rfl
        rw [hz, Rat.zero_add]; exact hsb_m o ΓB L ℓ_p),
      (fun o L ℓ_p => by
        rw [← h1_res o L ℓ_p, ← h2_res o L ℓ_p, absEntriesResFracSum_cons]
        have hz : absEntryResFracVal o L ℓ_p (.projBorrows σ τ₂ R₂) f₂ = 0 := by cases f₂ <;> rfl
        rw [hz, Rat.zero_add]; exact hres_m o L ℓ_p),
      (fun ℓ_r sn h => hls_m ℓ_r sn (by
        rcases h with h | h
        · left; rw [hes₁] at h; simp only [List.mem_append, List.mem_singleton] at h
          rcases h with (h | hc) | h; exact List.mem_append_left _ h; cases hc; exact List.mem_append_right _ h
        · right; rw [hes₂] at h; simp only [List.mem_append, List.mem_singleton] at h
          rcases h with (h | hc) | h; exact List.mem_append_left _ h; cases hc; exact List.mem_append_right _ h)),
      (fun env L Γ Γ_symB S γt => by
        iintro ⟨H1, H2⟩; iapply (h_l env L Γ Γ_symB S γt)
        isplitl [H1]
        · irevert H1; rw [hes₁, hgs₁]; iintro H1
          icases (os_merge_split_filter_append env L Γ Γ_symB S γt (fun p => p.1.isLoanShr) pre₁ suf₁ (.projLoans σ τ₁ R₁) gsp₁ gss₁ g₁ hgp₁ hgs₁_len) $$ H1 with ⟨_, Hr⟩
          iexact Hr
        · irevert H2; rw [hes₂, hgs₂]; iintro H2
          icases (os_merge_split_filter_append env L Γ Γ_symB S γt (fun p => p.1.isLoanShr) pre₂ suf₂ (.projBorrows σ τ₂ R₂) gsp₂ gss₂ g₂ hgp₂ hgs₂_len) $$ H2 with ⟨_, Hr⟩
          iexact Hr),
      (fun env L Γ Γ_symB S γt => by
        iintro H2
        irevert H2; rw [hes₂, hgs₂]; iintro H2
        icases (os_merge_split_filter_append env L Γ Γ_symB S γt (fun p => !p.1.isLoanShr) pre₂ suf₂ (.projBorrows σ τ₂ R₂) gsp₂ gss₂ g₂ hgp₂ hgs₂_len) $$ H2 with ⟨Hdrop, H2'⟩
        have hpr_e : (!(AbsProjEntry.projBorrows σ τ₂ R₂, g₂).1.isLoanShr) = true := rfl
        irevert Hdrop; simp only [hpr_e, ↓reduceIte]; iintro Hdrop
        icases h_sp2 env L Γ Γ_symB S γt $$ H2' with ⟨Hrem, Hc⟩
        isplitl [Hrem]; · iexact Hrem
        iapply (InterpAbsEntriesF_cons env L Γ Γ_symB S γt (.projBorrows σ τ₂ R₂) cancelled g₂ gs_c).mpr
        iframe Hdrop Hc),
      (fun env L Γ Γ_symB S γt => by
        iintro ⟨H1, H2⟩
        irevert H1; rw [hes₁, hgs₁]; iintro H1
        icases (os_merge_split_filter_append env L Γ Γ_symB S γt (fun p => !p.1.isLoanShr) pre₁ suf₁ (.projLoans σ τ₁ R₁) gsp₁ gss₁ g₁ hgp₁ hgs₁_len) $$ H1 with ⟨_, H1'⟩
        iapply (h_mg env L Γ Γ_symB S γt); iframe H1' H2)⟩

private theorem os_merge_rem_shrDagEager_upd
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {A₁ A₂ A_merged : RegionAbs} {fs_m : List AbsEntryFrac}
    {wit_reqs₁ wit_reqs₂ : List (LLBC.Loan × Qp)}
    (hne : A₁.id ≠ A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hnd_split : ((wit_reqs₁ ++ wit_reqs₂).map Prod.fst).Nodup ∧
      ∀ p ∈ wit_reqs₁ ++ wit_reqs₂, ∀ B ∈ ((Ω.removeAbs A₁.id).removeAbs A₂.id).abs,
        ∀ q ∈ (fun id => if (id == A₂.id) || (id == A₁.id) then [] else shrReqs id) B.id, p.1 ≠ q.1)
    (hmem_m : ∀ p ∈ wit_reqs₁ ++ wit_reqs₂, ∃ snap, .loanShr p.1 snap ∈ A_merged.entries) :
    let Ω_rem := (Ω.removeAbs A₁.id).removeAbs A₂.id
    let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else F_abs id
    let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
      if id == A_merged.id then wit_reqs₁ ++ wit_reqs₂
      else if (id == A₁.id) || (id == A₂.id) then [] else shrReqs id
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    InterpAbsShrDagEager env L Γ Γ_symB S γt (fun id => if id == A₂.id then [] else if id == A₁.id then [] else shrReqs id) F_abs Ω_rem -∗
    OwnAbsShrEntryEager env L Γ Γ_symB S γt (wit_reqs₁ ++ wit_reqs₂) A_merged fs_m -∗
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs' F_abs' Ω' := by
  intro Ω_rem F_abs' shrReqs' Ω'
  have _ := hne
  have hΩ'_eq : { Ω_rem with abs := Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id) }.pushAbs A_merged = Ω' := by
    dsimp only [Ω', Ω_rem, SymState.rewriteParentAll, SymState.dedupParentsAll, SymState.pushAbs, dagCompose_updRemAbs]
    rw [List.map_map, List.map_map]; rfl
  have hrem_ne12 : ∀ B ∈ Ω_rem.abs, B.id ≠ A₁.id ∧ B.id ≠ A₂.id ∧ B.id ≠ A_merged.id := fun B hB =>
    ⟨(dagCompose_mem_removeAbs2_iff.mp hB).2.1, (dagCompose_mem_removeAbs2_iff.mp hB).2.2, fun h => hfresh ⟨B, hB, h⟩⟩
  iintro Hrem0 HA_m
  have hcongr_rem : InterpAbsShrDagEager env L Γ Γ_symB S γt
      (fun id => if id == A₂.id then [] else if id == A₁.id then [] else shrReqs id) F_abs Ω_rem ⊢@{IProp GF}
      InterpAbsShrDagEager env L Γ Γ_symB S γt
        (fun id => if (id == A₂.id) || (id == A₁.id) then [] else shrReqs id) F_abs'
        { Ω_rem with abs := Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id) } := by
    unfold InterpAbsShrDagEager
    iintro ⟨%⟨hnd, hmem, hfr⟩, Hl⟩
    isplitr
    · ipureintro; refine ⟨?_, ?_, ?_⟩
      · refine Eq.mp (congrArg (fun (l : List (LLBC.Loan × Qp)) => (l.map Prod.fst).Nodup) ?_) hnd
        rw [List.flatMap_map]
        induction Ω_rem.abs with
        | nil => rfl
        | cons A tl ih =>
          simp only [List.flatMap_cons, dagCompose_updRemAbs_id, ih]
          by_cases h2 : A.id = A₂.id <;> by_cases h1 : A.id = A₁.id <;> simp [h1, h2]
      · intro B hB p hp
        simp only [List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
        have ⟨hb1, hb2, _⟩ := hrem_ne12 B₀ hB₀
        simp only [dagCompose_updRemAbs_id, beq_false_of_ne hb1, beq_false_of_ne hb2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hp
        exact hmem B₀ hB₀ p (by simpa [hb1, hb2] using hp)
      · intro bid hfb
        have hfb0 : Ω_rem.AbsIdFresh bid := fun ⟨B₀, hB₀, hid⟩ => hfb ⟨dagCompose_updRemAbs A₁.id A₂.id A_merged.id B₀, List.mem_map_of_mem hB₀, hid⟩
        have := hfr bid hfb0
        by_cases h2 : bid = A₂.id
        · simp [h2]
        · by_cases h1 : bid = A₁.id
          · simp [h1]
          · simpa [beq_false_of_ne h2, beq_false_of_ne h1] using this
    · rw [BigSepL.bigSepL_map]
      iapply (BigSepL.bigSepL_mono (PROP := IProp GF) fun {_ B} hB => by
        have hBm := List.mem_of_getElem? hB
        have ⟨hb1, hb2, hbn⟩ := hrem_ne12 B hBm
        simp only [dagCompose_updRemAbs_id, F_abs',
          beq_false_of_ne hb1, beq_false_of_ne hb2, beq_false_of_ne hbn, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact .rfl) $$ Hl
  ihave Hrem1 := hcongr_rem $$ Hrem0
  have hFm : fs_m = F_abs' A_merged.id := by simp [F_abs']
  irevert HA_m; rw [hFm]; iintro HA_m
  have hshr_fn_eq : (fun id => if id == A_merged.id then wit_reqs₁ ++ wit_reqs₂
      else if (id == A₂.id) || (id == A₁.id) then [] else shrReqs id) = shrReqs' := by
    funext id; dsimp only [shrReqs']
    cases id == A_merged.id <;> cases id == A₂.id <;> cases id == A₁.id <;> rfl
  rw [← hΩ'_eq, ← hshr_fn_eq]
  iapply (InterpAbsShrDagEager_pushAbs (A := A_merged) (fun ⟨B, hB, hid⟩ => by
      simp only [List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩; exact (hrem_ne12 B₀ hB₀).2.2 hid)
    (wit_reqs₁ ++ wit_reqs₂) hnd_split.1
    (fun p hp B hB q hq => by
      simp only [List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
      exact hnd_split.2 p hp B₀ hB₀ q hq)
    hmem_m) $$ Hrem1 HA_m

private theorem os_composeBacks_vals_io {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (env_exec : SymExecEnv ctx) (id₁ id₂ newId : AbsId)
    (childIds parentIds : List AbsId) (keepNonEdge : BackSlotKey → Bool) :
    let env' := env_exec.composeBacks id₁ id₂ newId childIds parentIds keepNonEdge
    env'.vals = env_exec.vals ∧ env'.innerOrigin = env_exec.innerOrigin := by
  have h1 : ∀ (f : AbsId → SlotValMap ctx → SlotValMap ctx) (xs : List AbsId) (e : SymExecEnv ctx),
      (xs.foldl (fun eAcc cid => eAcc.preMapBack cid (f cid)) e).vals = e.vals ∧
      (xs.foldl (fun eAcc cid => eAcc.preMapBack cid (f cid)) e).innerOrigin = e.innerOrigin := by
    intro f xs; induction xs with | nil => intro _; exact ⟨rfl, rfl⟩ | cons _ _ ih => intro _; exact ih _
  have h2 : ∀ (g : AbsId → SlotValMap ctx → SlotValMap ctx) (xs : List AbsId) (e : SymExecEnv ctx),
      (xs.foldl (fun eAcc pid => eAcc.postMapBack pid (g pid)) e).vals = e.vals ∧
      (xs.foldl (fun eAcc pid => eAcc.postMapBack pid (g pid)) e).innerOrigin = e.innerOrigin := by
    intro g xs; induction xs with | nil => intro _; exact ⟨rfl, rfl⟩ | cons _ _ ih => intro _; exact ih _
  dsimp only [SymExecEnv.composeBacks]
  exact ⟨(h2 _ _ _).1.trans (h1 _ _ _).1, (h2 _ _ _).2.trans (h1 _ _ _).2⟩

/-! ## Section 3: Phase-2 Unified Lazy `mergeAbs`, `mergeParentChild`, & Sealed Wrappers -/

private theorem os_merge_hbor_proj_eq_of_wf
    {krate : Crate} {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv}
    {Ω : SymState} {A₁ A₂ : RegionAbs}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hp_all : Ω.abs.Perm (A₁ :: A₂ :: ((Ω.removeAbs A₁.id).removeAbs A₂.id).abs))
    (hA₁_mem : A₁ ∈ Ω.abs) (hA₂_mem : A₂ ∈ Ω.abs) (hne : A₁.id ≠ A₂.id) :
    ∀ σ r τ₁ τ₂,
      (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
        ∃ R, (e = .projBorrows σ τ₁ R ∨ e = .symProj σ τ₁ R false) ∧ r ∈ R) →
      (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
        ∃ R, (e = .projBorrows σ τ₂ R ∨ e = .symProj σ τ₂ R false) ∧ r ∈ R) →
      τ₁.eqUpToRegions τ₂ = true := by
  intro σ r τ₁ τ₂ ⟨X₁, hX₁, e₁, he₁, R₁, ht₁, hr₁⟩ ⟨X₂, hX₂, e₂, he₂, R₂, ht₂, hr₂⟩
  have hX_mem : ∀ X ∈ [A₁, A₂], X ∈ Ω.abs := fun X hX => by
    rcases List.mem_cons.mp hX with rfl | h2
    · exact hA₁_mem
    · rw [List.mem_singleton.mp h2]; exact hA₂_mem
  have hmask := hwf.countingWF.projCov.maskWF X₁ (hX_mem X₁ hX₁) e₁ he₁
  have hr_ne : r ≠ .erased := by
    rcases ht₁ with rfl | rfl <;> exact fun h => hmask.2.2.1 (h ▸ hr₁)
  have hcons := hwf.countingWF.projCov.conservation σ r hr_ne
  dsimp only [ProjRegionConservation, projBorrowRegionCount] at hcons
  rw [cntPerm_sum_map hp_all (RegionAbs.countProjBorrowRegion σ r)] at hcons
  simp only [List.map_cons, List.sum_cons] at hcons
  have hcnt1 : ∀ {τ R e}, (e = .projBorrows σ τ R ∨ e = .symProj σ τ R false) → r ∈ R →
      AbsProjEntry.countProjBorrowRegion σ r e = 1 := fun {τ R e} ht hr => by
    rcases ht with rfl | rfl <;> simp [AbsProjEntry.countProjBorrowRegion, hr]
  have hX_eq : X₁ = X₂ := by
    by_cases h12 : X₁ = X₂
    · exact h12
    · exfalso
      have hc1 : 1 ≤ X₁.countProjBorrowRegion σ r := by
        dsimp only [RegionAbs.countProjBorrowRegion]
        have := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ r) he₁
        rw [hcnt1 ht₁ hr₁] at this; omega
      have hc2 : 1 ≤ X₂.countProjBorrowRegion σ r := by
        dsimp only [RegionAbs.countProjBorrowRegion]
        have := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ r) he₂
        rw [hcnt1 ht₂ hr₂] at this; omega
      rcases List.mem_cons.mp hX₁ with rfl | h1' <;> rcases List.mem_cons.mp hX₂ with rfl | h2'
      · exact h12 rfl
      · rw [List.mem_singleton.mp h2'] at hc2; omega
      · rw [List.mem_singleton.mp h1'] at hc1; omega
      · rw [List.mem_singleton.mp h1', List.mem_singleton.mp h2'] at h12; exact h12 rfl
  subst hX_eq
  have he_eq : e₁ = e₂ := by
    by_cases he : e₁ = e₂
    · exact he
    · exfalso
      have htwo := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := AbsProjEntry.countProjBorrowRegion σ r) he₁ he₂ he
      rw [hcnt1 ht₁ hr₁, hcnt1 ht₂ hr₂] at htwo
      have hle : X₁.countProjBorrowRegion σ r ≤ 1 := by
        rcases List.mem_cons.mp hX₁ with rfl | h1'
        · omega
        · rw [List.mem_singleton.mp h1']; omega
      dsimp only [RegionAbs.countProjBorrowRegion] at hle; omega
  subst he_eq
  have hτ_eq : τ₁ = τ₂ := by
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with h2 | h2 <;> cases h2 <;> rfl
  subst hτ_eq
  exact os_symTy_eqUpToRegions_refl τ₁

private theorem os_mem_zip_iff_getElem? {α β : Type _} {xs : List α} {ys : List β}
    (hl : xs.length = ys.length) {a : α} {b : β} :
    (a, b) ∈ xs.zip ys ↔ ∃ i < xs.length, xs[i]? = some a ∧ ys[i]? = some b := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => simp | cons _ _ => simp at hl
  | cons x xs ih =>
    cases ys with | nil => simp at hl | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, List.length_cons]
      constructor
      · rintro (⟨rfl, rfl⟩ | hm)
        · exact ⟨0, Nat.zero_lt_succ _, rfl, rfl⟩
        · obtain ⟨i, hi, h1, h2⟩ := (ih (Nat.succ.inj hl)).mp hm
          exact ⟨i + 1, Nat.succ_lt_succ hi, h1, h2⟩
      · rintro ⟨i, hi, h1, h2⟩
        cases i with
        | zero => simp at h1 h2; exact Or.inl ⟨h1.symm, h2.symm⟩
        | succ j => exact Or.inr ((ih (Nat.succ.inj hl)).mpr ⟨j, Nat.lt_of_succ_lt_succ hi, h1, h2⟩)

private theorem os_merge_uniqShr_of_wf {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} (hwf : StateWF krate opaqueAdts ext Ω) :
    ∀ A ∈ Ω.abs, ∀ B ∈ Ω.abs, ∀ ℓ sn₁ sn₂,
      .loanShr ℓ sn₁ ∈ A.entries → .loanShr ℓ sn₂ ∈ B.entries → A.id = B.id := by
  intro A hA B hB ℓ sn₁ sn₂ h1 h2
  by_cases heq_ab : A.id = B.id
  · exact heq_ab
  · exfalso
    have hAB : A ≠ B := fun h => heq_ab (congrArg RegionAbs.id h)
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hA
    have hB_pp : B ∈ pre ++ post := by
      rw [hsplit, List.mem_append, List.mem_cons] at hB
      rcases hB with h1' | (rfl | h2')
      · exact List.mem_append_left _ h1'
      · exact absurd rfl hAB
      · exact List.mem_append_right _ h2'
    have hp_abs : Ω.abs.Perm (A :: (pre ++ post)) := by
      rw [hsplit]; exact List.perm_middle
    have hp_shr := cntPerm_flatMap hp_abs shrLoansInAbs
    have hc_le : (Ω.abs.flatMap shrLoansInAbs).count ℓ ≤ 1 := by
      have hu_cnt := (nodup_iff_count_le_one Ω.allLoanDefs).mp hwf.partialWF.uniqueLoanDefs ℓ
      rw [SymState.count_allLoanDefs_eq] at hu_cnt; omega
    rw [hp_shr.count_eq, List.flatMap_cons, List.count_append] at hc_le
    have hc1 : 1 ≤ (shrLoansInAbs A).count ℓ :=
      List.count_pos_iff.mpr ((mem_shrLoansInAbs_iff ℓ A).mpr
        (List.any_eq_true.mpr ⟨.loanShr ℓ sn₁, h1, by simp [AbsProjEntry.containsLoanShr]⟩))
    have hc2 : 1 ≤ ((pre ++ post).flatMap shrLoansInAbs).count ℓ :=
      List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨B, hB_pp, (mem_shrLoansInAbs_iff ℓ B).mpr
        (List.any_eq_true.mpr ⟨.loanShr ℓ sn₂, h2, by simp [AbsProjEntry.containsLoanShr]⟩)⟩)
    omega

private theorem os_merge_shrEntryEager_split
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {A₁ B₁ A₂ A_merged : RegionAbs} {gs₁ gs₂ gs_m gs_c : List AbsEntryFrac}
    {rem₂ : List (AbsProjEntry × AbsEntryFrac)} {cancelled : List AbsProjEntry}
    {reqs₁ reqs₂ : List (LLBC.Loan × Qp)}
    (hB₁_ent : B₁.entries = A₁.entries) (glen_m : A_merged.entries.length = gs_m.length)
    (h1 : reqs₁ = []) (h2 : reqs₂ = [])
    (h_l : (([∗list] p ∈ (B₁.entries.zip gs₁).filter (fun p => p.1.isLoanShr),
              InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ∗
            ([∗list] p ∈ (A₂.entries.zip gs₂).filter (fun p => p.1.isLoanShr),
              InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2)) ⊢@{IProp GF}
           ([∗list] p ∈ (A_merged.entries.zip gs_m).filter (fun p => p.1.isLoanShr),
              InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2))
    (h_sp2 : ([∗list] p ∈ (A₂.entries.zip gs₂).filter (fun p => !p.1.isLoanShr),
              InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
             ([∗list] p ∈ rem₂, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ∗
             InterpAbsEntriesF env L Γ Γ_symB S γt cancelled gs_c)
    (h_mg : (([∗list] p ∈ (B₁.entries.zip gs₁).filter (fun p => !p.1.isLoanShr),
              InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ∗
            ([∗list] p ∈ rem₂, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2)) ⊢@{IProp GF}
           ([∗list] p ∈ (A_merged.entries.zip gs_m).filter (fun p => !p.1.isLoanShr),
              InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2)) :
    OwnAbsShrEntryEager env L Γ Γ_symB S γt reqs₁ A₁ gs₁ ∗
    OwnAbsShrEntryEager env L Γ Γ_symB S γt reqs₂ A₂ gs₂ ⊢@{IProp GF}
      OwnAbsShrEntryEager env L Γ Γ_symB S γt (reqs₁ ++ reqs₂) A_merged gs_m ∗
      InterpAbsEntriesF env L Γ Γ_symB S γt cancelled gs_c := by
  subst h1; subst h2
  dsimp only [List.nil_append]
  unfold OwnAbsShrEntryEager
  iintro ⟨⟨%_, HA1_l, HA1_nl⟩, ⟨%_, HA2_l, HA2_nl⟩⟩
  icases h_sp2 $$ HA2_nl with ⟨Hrem2, HentC⟩
  isplitr [HentC]
  · isplitr; · ipureintro; exact glen_m
    isplitl [HA1_l HA2_l]
    · iapply h_l; rw [hB₁_ent]; iframe HA1_l HA2_l
    · iapply h_mg; rw [hB₁_ent]; iframe HA1_nl Hrem2
  · iexact HentC

private theorem os_merge_f_merged_p
    {A₁ B₁ A₂ A_merged : RegionAbs} {fs₁ fs₂ fs_m gs₁ gs₂ gs_m fs_c gs_c : List AbsEntryFrac}
    {cancelled : List AbsProjEntry} {map₁ map₂ cmap : Nat → Option Nat}
    (hB₁_ent : B₁.entries = A₁.entries)
    (hl1 : B₁.entries.length = fs₁.length) (hl2 : A₂.entries.length = fs₂.length)
    (hlen_m : A_merged.entries.length = fs_m.length)
    (hmc : MergeCancelledEntries B₁ A₂ A_merged cancelled)
    (hm₁ : ∀ i₁ m, map₁ i₁ = some m → i₁ < B₁.entries.length ∧ m < A_merged.entries.length ∧
      A_merged.entries[m]? = B₁.entries[i₁]? ∧ fs_m[m]? = fs₁[i₁]? ∧ gs_m[m]? = gs₁[i₁]?)
    (hm₂ : ∀ i₂ m, map₂ i₂ = some m → i₂ < A₂.entries.length ∧ m < A_merged.entries.length ∧
      A_merged.entries[m]? = A₂.entries[i₂]? ∧ fs_m[m]? = fs₂[i₂]? ∧ gs_m[m]? = gs₂[i₂]?)
    (hb1s : ∀ i₁ ℓ_b ty_b, B₁.entries[i₁]? = some (.borrowShr ℓ_b ty_b) → ∃ m, map₁ i₁ = some m)
    (hcmap : ∀ k < cancelled.length, ∃ j < A₂.entries.length, cmap k = some j ∧ map₂ j = none ∧
      A₂.entries[j]? = cancelled[k]? ∧ fs_c[k]? = fs₂[j]? ∧ gs_c[k]? = gs₂[j]?)
    (hcsurj : ∀ j < A₂.entries.length, ∀ ℓ_b ty_b, A₂.entries[j]? = some (.borrowShr ℓ_b ty_b) →
      map₂ j = none → ∃ k < cancelled.length, cmap k = some j)
    {F_abs' : AbsId → List AbsEntryFrac} (hFm : F_abs' A_merged.id = fs_m) :
    ∀ ℓ₀ τ₀ q₀,
      ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip fs₁ ∨
       ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip fs₂ ∧ ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
      (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id) := by
  intro ℓ₀ τ₀ q₀ hor
  rw [hFm, os_mem_zip_iff_getElem? hlen_m]
  rcases hor with h1 | ⟨h2, hno_ls⟩
  · rw [← hB₁_ent] at h1
    obtain ⟨i₁, _, he₁, hf₁⟩ := (os_mem_zip_iff_getElem? hl1).mp h1
    obtain ⟨m, hm⟩ := hb1s i₁ ℓ₀ τ₀ he₁
    obtain ⟨_, hm_lt, he_m, hf_m, _⟩ := hm₁ i₁ m hm
    exact ⟨m, hm_lt, he_m.trans he₁, hf_m.trans hf₁⟩
  · obtain ⟨i₂, hi₂, he₂, hf₂⟩ := (os_mem_zip_iff_getElem? hl2).mp h2
    cases hm : map₂ i₂ with
    | some m =>
      obtain ⟨_, hm_lt, he_m, hf_m, _⟩ := hm₂ i₂ m hm
      exact ⟨m, hm_lt, he_m.trans he₂, hf_m.trans hf₂⟩
    | none =>
      obtain ⟨k, hk, hck⟩ := hcsurj i₂ hi₂ ℓ₀ τ₀ he₂ hm
      obtain ⟨j, _, hcj, _, he_c, _, _⟩ := hcmap k hk
      have hj : j = i₂ := by rw [hck] at hcj; cases hcj; rfl
      have hm_c : .borrowShr ℓ₀ τ₀ ∈ cancelled :=
        List.mem_of_getElem? (he_c.symm.trans (hj ▸ he₂))
      obtain ⟨sn, hsn⟩ := os_mergeCancelled_shr_loan hmc ℓ₀ τ₀ hm_c
      exact absurd (hB₁_ent ▸ hsn) (hno_ls sn)

private theorem os_interpAbsDag_wf_c
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {Ω : SymState} {env_exec : SymExecEnv ctx} :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ⌜EdgeResCtxWF Ω ectx⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec := by
  unfold InterpAbsDag
  iintro ⟨%h, Hl⟩
  isplitr; · ipureintro; exact h.1
  isplitr; · ipureintro; exact h
  iexact Hl

private theorem os_merge_symState_fields (Ω : SymState) (id₁ id₂ : AbsId) (A_m : RegionAbs) :
    let Ω_rem := (Ω.removeAbs id₁).removeAbs id₂
    let Ω' := ((((Ω_rem.rewriteParentAll A_m.id id₁).rewriteParentAll A_m.id id₂).dedupParentsAll).pushAbs A_m)
    ({ Ω_rem with abs := Ω_rem.abs.map (dagCompose_updRemAbs id₁ id₂ A_m.id) }.pushAbs A_m = Ω') ∧
    Ω'.locals = Ω.locals ∧
    Ω'.anons = Ω.anons ∧
    Ω'.staticLoans = Ω.staticLoans ∧
    (∀ x, Ω'.getLocal? x = Ω.getLocal? x) ∧
    (∀ u, Ω'.getAnon? u = Ω.getAnon? u) ∧
    (∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ) := by
  cases Ω with
  | mk locs ans stats abss =>
    refine ⟨?_, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    dsimp only [SymState.removeAbs, SymState.rewriteParentAll, SymState.dedupParentsAll,
      SymState.pushAbs, dagCompose_updRemAbs]
    rw [List.map_map, List.map_map]; rfl

private theorem os_charonStateInterpBody_unpack
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (extPin : CharonExtPinHook T GF sc) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ ∗
      ⌜SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
          Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans⌝ ∗
      ⌜ExtRootLoanMapInj sc.ext Ω sc.sglob wit.L⌝ ∗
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
        CharonPass6Coh sc γt Ω env_exec wit ∧
        extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired⌝ ∗
      sc.sglob.inv ∗
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
      OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ∗
      BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ∗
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
      CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx wit.opaqueSymBBag := .rfl

private theorem os_charonStateInterpBody_pack
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω₀ Ω' : SymState) (env' : SymExecEnv sc.ctx)
    (wit' : CharonStateWit sc γt Ω' env')
    (extPin : CharonExtPinHook T GF sc)
    (hloc_eq : Ω'.locals = Ω₀.locals) (han_eq : Ω'.anons = Ω₀.anons)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext Ω')
    (hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω' wit'.Γ wit'.Γ_symB wit'.S wit'.L env' wit'.vals_symB wit'.extShrLoans)
    (hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob wit'.L)
    (hpure' : CharonWireCoherent Ω' env'.innerOrigin wit'.ectx ∧
      AllShrRefLoansPinned Ω' wit'.Γ_symB wit'.S wit'.L (wit'.ledger.entries.map (·.snap)) wit'.complSyms ∧
      UnsizeReadyInv sc.ctx wit'.slotRes wit'.L wit'.U Ω' ∧
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω' wit'.Γ wit'.Γ_symB wit'.vals_symB env' ∧
      (∀ e ∈ wit'.ledger.entries, e.q_ret.isSome = true) ∧
      wit'.localShrSide.Covers wit'.ledger (some wit'.callShrBag.addrPins) ∧
      wit'.absShrSide.Covers (wit'.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit'.callShrBag.addrPins) ∧
      CallShrWandsBag.symBFreeCoherent wit'.Γ_symB wit'.Γ_symB_free wit'.callShrBag ∧
      CallShrWandsBag.fAbsFreeCoherent Ω' wit'.F_abs wit'.F_abs_free wit'.callShrBag ∧
      CharonPass6Coh sc γt Ω' env' wit' ∧
      extPin Ω' wit'.L wit'.S wit'.slotRes wit'.U wit'.edges wit'.ectx wit'.F_abs wit'.shrReqs wit'.extShrRetired) :
    sc.sglob.inv -∗
    OwnLocalSlots sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount wit'.F_loc sc.dropRoot? wit'.llbcLoc Ω₀ -∗
    OwnAnonSlots sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S γt
      wit'.anonTy? wit'.F_anon wit'.llbcAnon Ω₀ -∗
    OwnAnonPolyVals sc.env γt wit'.anonTy? wit'.anonApp? wit'.llbcAnon Ω₀ -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit'.L γt wit'.slotRes wit'.U
      sc.opaqueAdts sc.sglobSig wit'.anonTy? wit'.placePin Ω' env' wit'.anonApp? wit'.llbcAnon -∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? wit'.llbcLoc wit'.llbcAnon Ω₀ -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit'.L wit'.Γ wit'.Γ_symB wit'.S γt
      wit'.slotRes wit'.U wit'.ectx wit'.edges wit'.F_abs Ω' env' -∗
    InterpAbsShrDagEager sc.env wit'.L wit'.Γ wit'.Γ_symB_free wit'.S γt wit'.shrReqs wit'.F_abs_free Ω' -∗
    wit'.callShrBag.inv -∗
    wit'.ledger.inv -∗
    wit'.absLedger.inv -∗
    wit'.statRes.inv -∗
    wit'.dynStatRes.inv -∗
    ComplSymsTokBag sc.env.krate wit'.L wit'.Γ_symB wit'.S γt wit'.complSyms -∗
    LoanPlaceBounds T wit'.loanTy? -∗
    CharonExtRetInv wit'.callShrBag.relays wit'.extShrRetired wit'.ectx wit'.opaqueSymBBag -∗
    CharonStateInterpBody sc γt γf fr Ω' env' wit' extPin := by
  iintro Hsglob Hloc Han Hpoly HanonMut' Hbdp Hdag' HshrDag' Hbag' Hled' HabsLed' Hstat' Hdyn' Hcomp Hlb Hret
  unfold CharonStateInterpBody
  isplitr; · ipureintro; exact hwf'
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr; · ipureintro; exact hpure'
  isplitl [Hsglob]; · iexact Hsglob
  isplitl [Hloc]; · unfold OwnLocalSlots; rw [hloc_eq]; iexact Hloc
  isplitl [Han]; · unfold OwnAnonSlots; rw [han_eq]; iexact Han
  isplitl [Hpoly]; · rw [OwnAnonPolyVals_absPerm sc.env γt wit'.anonTy? wit'.anonApp? wit'.llbcAnon han_eq]; iexact Hpoly
  isplitl [HanonMut']; · iexact HanonMut'
  isplitl [Hbdp]; · iapply (os_boxDerefPtrCoherence_congr_loc_an sc.env fr sc.localPty? wit'.llbcLoc wit'.llbcAnon hloc_eq.symm han_eq.symm); iexact Hbdp
  iframe Hdag' HshrDag' Hbag' Hled' HabsLed' Hstat' Hdyn' Hcomp Hlb Hret

/-- Unified lazy abstraction-merge theorem (`mergeAbs` & `mergeParentChild`) with Phase-2
    `[P1-Merge-1..4]`, `[P1-6..12]`, `CallShrWandsBag` remapping, `extPin`, and `absShrSide.mergeAbs`. -/
theorem CharonStateInterpBody_merge_aux_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {A₁ A₂ B₁ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hB₁_id : B₁.id = A₁.id) (hB₁_ent : B₁.entries = A₁.entries)
    (hB₁_reg : B₁.regions = A₁.regions) (hB₁_can : B₁.canEnd = A₁.canEnd)
    (hB₁_par : B₁.parents = A₁.parents ∨ B₁.parents = A₁.parents.filter (· != A₂.id))
    (hmerge : MergeAbs B₁ A₂ A_merged)
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj B₁ A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hparent_safe : A₂.id ∈ A₁.parents → noUnsplitParentNestedFor A₁.regions A₂ = true ∧ A₂.canEnd = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin :
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      ∀ fs_m : List AbsEntryFrac, A_merged.entries.length = fs_m.length →
      let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      (∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = wit.F_abs id) →
      (∀ ℓ₀ τ₀ q₀,
        ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (wit.F_abs A₁.id) ∨
         ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (wit.F_abs A₂.id) ∧
           ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
        (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id)) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U (dagCompose_edges A₁.id A₂.id A_merged.id wit.edges)
        (dagCompose_ectx wit.ectx B₁ A₂ A_merged.id) F_abs' shrReqs' wit.extShrRetired)
    (hreconcile : ∀ (fs_m fs_c gs_c : List AbsEntryFrac) (cancelled : List AbsProjEntry)
        (bag' : CallShrWandsBag T GF Eff pc wit.S wit.L γt),
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      MergeCancelledEntries B₁ A₂ A_merged cancelled →
      A_merged.entries.length = fs_m.length → cancelled.length = fs_c.length → cancelled.length = gs_c.length →
      (∀ e ∈ cancelled, e.isLoanShr = false) →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesShrFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (∀ ownsSnap ℓ_r, absEntriesShrFracSum ownsSnap id B₁.entries (wit.F_abs A₁.id) ℓ_r +
          absEntriesShrFracSum ownsSnap id A₂.entries (wit.F_abs A₂.id) ℓ_r + wit.callShrBag.cancelledFracSym ℓ_r =
        absEntriesShrFracSum ownsSnap id A_merged.entries fs_m ℓ_r +
          absEntriesShrFracSum ownsSnap id cancelled gs_c ℓ_r + bag'.cancelledFracSym ℓ_r) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p B₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p cancelled) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L cancelled fs_c ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesResFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (cancelled = [] → bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym) →
      InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt cancelled gs_c -∗
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms bag'.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
    |={⊤}=> ∃ wit' : CharonStateWit sc γt Ω' env',
      ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
        wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
        wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧
        wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
        wit'.slotRes = wit.slotRes ∧ wit'.loanTy? = wit.loanTy? ∧ wit'.placePin = wit.placePin ∧
        wit'.ectx = dagCompose_ectx wit.ectx B₁ A₂ A_merged.id ∧
        wit'.edges = dagCompose_edges A₁.id A₂.id A_merged.id wit.edges ∧
        (∀ bid, bid ≠ A_merged.id → wit'.F_abs bid = wit.F_abs bid) ∧
        wit'.shrReqs A_merged.id = wit.shrReqs A₁.id ++ wit.shrReqs A₂.id ∧
        (∀ bid, bid ≠ A_merged.id → bid ≠ A₁.id → bid ≠ A₂.id → wit'.shrReqs bid = wit.shrReqs bid) ∧
        wit'.extShrRetired = wit.extShrRetired ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω' env' wit' extPin := by
  intro childIds parentIds env' Ω'
  let Ω_rem := (Ω.removeAbs A₁.id).removeAbs A₂.id
  have hA₁_mem : A₁ ∈ Ω.abs := List.mem_of_find?_eq_some hA₁
  have hA₂_mem : A₂ ∈ Ω.abs := List.mem_of_find?_eq_some hA₂
  obtain ⟨hΩ'_eq0, hloc_eq, han_eq, hstat_eq, hgetLoc, hgetAn, hgetStat⟩ :=
    os_merge_symState_fields Ω A₁.id A₂.id A_merged
  have hΩ'_eq : { Ω_rem with abs := Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id) }.pushAbs A_merged = Ω' :=
    hΩ'_eq0
  iintro Hbody
  icases os_charonStateInterpBody_unpack sc γt γf fr Ω env_exec wit extPin $$ Hbody with
    ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
     Hsglob, Hloc, Han, Hpoly, HanonMut, Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, Hlb, Hret⟩
  have hΓ_free_eq : ∀ σ, wit.Γ_symB_free.get? σ = wit.Γ_symB.get? σ := fun σ =>
    (hsymBFree.2.2 σ).1 fun s hs => by rw [hsymBFree.1] at hs; cases hs
  icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
  icases os_interpAbsDag_wf_c $$ Hdag with ⟨%hwf_c, hdag0⟩
  have hl1 : B₁.entries.length = (wit.F_abs A₁.id).length := hB₁_ent ▸ hF_len A₁ hA₁_mem
  have hl2 : A₂.entries.length = (wit.F_abs A₂.id).length := hF_len A₂ hA₂_mem
  have gl1 : B₁.entries.length = (wit.F_abs_free A₁.id).length :=
    hB₁_ent ▸ (hfAbsFree.2.2.1 A₁ hA₁_mem).2.2.1.symm
  have gl2 : A₂.entries.length = (wit.F_abs_free A₂.id).length := (hfAbsFree.2.2.1 A₂ hA₂_mem).2.2.1.symm
  obtain ⟨rem₂, fs_m, gs_m, fs_c, gs_c, cancelled, map₁, map₂, cmap,
      hmc, hlen_m, glen_m, hlen_c, glen_c, hnl_c,
      hm₁, hm₂, hinj₁, hinj₂, hdisj, hsurj, hb1s, hcmap, hcinj, hcsurj,
      hshr_m, hpb_m, hsb_m, hres_m, hls_m, h_l, h_sp2, h_mg⟩ :=
    os_merge_cancelled_pure (T := T) (GF := GF) (hlc := hlc) (Eff := Eff) (pc := pc)
      hmerge (wit.F_abs A₁.id) (wit.F_abs_free A₁.id)
      (wit.F_abs A₂.id) (wit.F_abs_free A₂.id) hl1 gl1 hl2 gl2
  let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else wit.F_abs id
  let F_abs_free' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then gs_m else wit.F_abs_free id
  let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
    if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
    else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
  have hA2' : (Ω.removeAbs A₁.id).findAbs? A₂.id = some A₂ := by rw [SymState.findAbs?_removeAbs_ne Ω hne.symm]; exact hA₂
  have hp1 := cntPerm_cons_removeAbs_of_findAbs? hA₁ huniq₁
  have huniq2' : (Ω.removeAbs A₁.id).UniqueAbsAt A₂.id := by
    have hpeq := List.Perm.countP_eq (fun B : RegionAbs => B.id == A₂.id) hp1
    simp only [List.countP_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hpeq
    dsimp only [SymState.UniqueAbsAt] at huniq₂ ⊢; omega
  have hp2 := cntPerm_cons_removeAbs_of_findAbs? hA2' huniq2'
  have hp_all : Ω.abs.Perm (A₁ :: A₂ :: Ω_rem.abs) := hp1.trans (.cons A₁ hp2)
  have hbor_proj_eq := os_merge_hbor_proj_eq_of_wf hwf hp_all hA₁_mem hA₂_mem hne
  ihave Hdag' := (InterpAbsDag_merge_aux hA₁ hA₂ hne huniq₁ huniq₂ hfresh hB₁_id hB₁_ent hB₁_par
    hmerge hlen_m hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj hnoDupMut hnoConflict
    hdisj_out1_out2 hbor_proj_eq) $$ hdag0
  icases InterpAbsShrDagEager_removeAbs hA₁ huniq₁ $$ HshrDag with ⟨HA1_shr, Hshr1⟩
  icases InterpAbsShrDagEager_removeAbs hA2' huniq2' $$ Hshr1 with ⟨HA2_shr0, HshrRem⟩
  have hA2_shr_tr : OwnAbsShrEntryEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt
      (if A₂.id == A₁.id then [] else wit.shrReqs A₂.id) A₂ (wit.F_abs_free A₂.id) ⊢@{IProp GF}
      OwnAbsShrEntryEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt
      (wit.shrReqs A₂.id) A₂ (wit.F_abs_free A₂.id) := by
    simp only [beq_false_of_ne hne.symm, Bool.false_eq_true, ↓reduceIte]; exact .rfl
  ihave HA2_shr := hA2_shr_tr $$ HA2_shr0
  have hmerge_eager := os_merge_shrEntryEager_split sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt
    hB₁_ent glen_m (wit.shrReqsNil A₁.id) (wit.shrReqsNil A₂.id)
    (h_l sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt)
    (h_sp2 sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt)
    (h_mg sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt)
  icases hmerge_eager $$ [HA1_shr HA2_shr] with ⟨HA_m, HentC⟩; · iframe HA1_shr HA2_shr
  have hnd_split : ((wit.shrReqs A₁.id ++ wit.shrReqs A₂.id).map Prod.fst).Nodup ∧
      (∀ p ∈ wit.shrReqs A₁.id ++ wit.shrReqs A₂.id, ∀ B ∈ Ω_rem.abs, ∀ q ∈ (fun id => if (id == A₂.id) || (id == A₁.id) then [] else wit.shrReqs id) B.id, p.1 ≠ q.1) := by
    simp
  have hmem_m : ∀ p ∈ wit.shrReqs A₁.id ++ wit.shrReqs A₂.id, ∃ snap, .loanShr p.1 snap ∈ A_merged.entries := by
    simp
  ihave HshrDag' := os_merge_rem_shrDagEager_upd hne hfresh hnd_split hmem_m $$ HshrRem HA_m
  have habs_src : ∀ A' ∈ Ω'.abs, ∀ e ∈ A'.entries, ∃ A ∈ Ω.abs, e ∈ A.entries := fun A' hA' e he => by
    rw [← hΩ'_eq] at hA'; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton, List.mem_map] at hA'
    rcases hA' with ⟨B, hB, rfl⟩ | rfl
    · exact ⟨B, (dagCompose_mem_removeAbs2_iff.mp hB).1, he⟩
    · rcases os_mergeAbs_entries_sub hmerge e he with h1 | h2
      · exact ⟨A₁, hA₁_mem, hB₁_ent ▸ h1⟩
      · exact ⟨A₂, hA₂_mem, h2⟩
  have hloans_sub : ∀ ℓ, Ω'.containsLoan ℓ → Ω.containsLoan ℓ := fun ℓ hl => by
    rcases hl with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hst | ⟨A', hA', hc⟩
    · exact Or.inl ⟨x, v, (hgetLoc x).symm.trans hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, (hgetAn u).symm.trans hu, hv⟩)
    · exact Or.inr (Or.inr (Or.inl (by rw [← hgetStat ℓ]; exact hst)))
    · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc; obtain ⟨A, hA, he0⟩ := habs_src A' hA' e he
      exact Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he0, hce⟩⟩))
  have huniqShr := os_merge_uniqShr_of_wf hwf
  let bag' := wit.callShrBag.mergeAbs A₁.id A₂.id A_merged.id map₁ map₂
  obtain ⟨hfAbsFree', hbag_sym, hbag_nil⟩ := os_callShrBag_mergeAbs_p2 wit.callShrBag
    hA₁ hA₂ hne hwf.partialWF.allUniqueAbs huniqShr hfresh hB₁_ent hmerge hmc hΩ'_eq hloans_sub (fun _ => rfl) (fun _ => rfl)
    hlen_m glen_m hlen_c glen_c hm₁ hm₂ hinj₁ hinj₂ hdisj hsurj hb1s hcmap hcinj hcsurj hfAbsFree
  have hEntC_tr : InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt cancelled gs_c ⊢@{IProp GF}
      InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt cancelled gs_c :=
    (InterpAbsEntriesF_congr_ctx sc.env (es := cancelled) γt gs_c
      (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl)
      (fun _ _ σ _ => hΓ_free_eq σ)
      (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
      (fun _ _ _ _ => rfl)).1
  ihave HentC' := hEntC_tr $$ HentC
  imod (hreconcile fs_m fs_c gs_c cancelled bag' hmc hlen_m hlen_c glen_c hnl_c
      hshr_m
      (fun o ℓ_r => by
        rw [hshr_m o id ℓ_r, Rat.add_assoc, hbag_sym o ℓ_r, ← Rat.add_assoc])
      hpb_m
      hsb_m
      hres_m
      hbag_nil) $$ HentC' Hled HabsLed with
    ⟨%ledger', %absLedger', %⟨hsn_sub, hqret', hlocSide', habs_cov, hled_compat⟩, Hled', HabsLed'⟩
  obtain ⟨henv_vals_r, henv_io_r⟩ := os_composeBacks_vals_io env_exec A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
  have henv_vals : env_exec.vals = env'.vals := henv_vals_r.symm
  have henv_io : env'.innerOrigin = env_exec.innerOrigin := henv_io_r
  have hsb_sub : ∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ := fun σ hc => by
    rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A', hA', hAc⟩
    · exact Or.inl ⟨x, v, (hgetLoc x).symm.trans hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, (hgetAn u).symm.trans hu, hv⟩)
    · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hAc; obtain ⟨A, hA, he0⟩ := habs_src A' hA' e he
      exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he0, hce⟩⟩)
  have hsyms_sub : ∀ s ∈ Ω'.allSyms, s ∈ Ω.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs ⊢
    rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A', hA', hAc⟩
    · exact Or.inl ⟨x, v, (hgetLoc x).symm.trans hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, (hgetAn u).symm.trans hu, hv⟩)
    · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hAc; obtain ⟨A, hA, he0⟩ := habs_src A' hA' e he
      exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he0, hce⟩⟩)
  have hwire' : CharonWireCoherent Ω' env'.innerOrigin (dagCompose_ectx wit.ectx B₁ A₂ A_merged.id) := by
    rw [henv_io]
    exact os_merge_wireCoherent hwf hwf_c hwire hA₁ hA₂ hne huniq₁ huniq₂ hfresh hB₁_id hB₁_ent hB₁_reg hB₁_can hB₁_par
      hmerge hnoUncancMut hnoOrphan
      (by
        have h12 : A₁.id ∉ A₂.parents := hB₁_id ▸ (dagCompose_mergeAbs_props hmerge).2.2.2.2.1
        have h2b : A₂.id ∉ B₁.parents := (dagCompose_mergeAbs_props hmerge).2.2.2.2.2.1
        by_cases hp : A₂.id ∈ A₁.parents
        · have hfil : B₁.parents = A₁.parents.filter (· != A₂.id) := hB₁_par.elim
            (fun h => absurd (h ▸ hp) h2b) id
          exact Or.inr ⟨hp, h12, hfil, (hparent_safe hp).1, (hparent_safe hp).2⟩
        · exact Or.inl ⟨hp, h12⟩)
      hnoCrossWire hnoDualBor
  have habs_shr' := os_merge_findLoanShr_preserve hA₁ hA₂ huniq₁ huniq₂ hB₁_ent hmerge
    hwf'.partialWF.allUniqueAbs hwf'.partialWF.uniqueLoanDefs
  have ⟨hinj', hpin_all', huns'⟩ := os_merge_wire_pin_uns_inj_preserve sc hA₁ hA₂ hB₁_ent hmerge hinj
    (os_allShrRefLoansPinned_mono (Ω₁ := Ω) (Ω₂ := Ω) rfl rfl (fun A hA e he => Or.inl ⟨A, hA, he⟩) (fun _ h => h)
      (fun sn hsn => Or.inl (hsn_sub sn hsn)) hpin_all) huns
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by dsimp only [SymState.crateStaticView]; rw [hstat_eq]; exact wit.statRes.inView x hx
      covers := fun ℓ' τ' hs => by dsimp only [SymState.crateStaticView] at hs; rw [hstat_eq] at hs; exact wit.statRes.covers ℓ' τ' hs }
  obtain ⟨dynStatRes', hDynTrans⟩ := wit.dynStatRes.transport_congr
    (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env'.vals) (Ω₂ := Ω')
    (fun ℓ _ h _ => (hgetStat ℓ).symm.trans h) (fun _ _ _ => rfl) (fun _ e _ => e.hpin)
    (fun _ e _ => by rw [← henv_vals]; exact e.hstat)
    (fun ℓ τ₁ τ₂ h1 h2 => wit.dynStatRes.statUniq ℓ τ₁ τ₂ (by rwa [← henv_vals] at h1) (by rwa [← henv_vals] at h2))
  let absShrSide' := wit.absShrSide.mergeAbs A₁.id A₂.id A_merged.id
  have habsSide' : absShrSide'.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (some bag'.addrPins) :=
    AbsShrSidecar.Covers.mergeAbs habsSide A₁.id A₂.id A_merged.id fun p' hp' => by
      simp only [List.mem_map] at hp'; rcases hp' with ⟨e', he', rfl⟩
      obtain ⟨e, he, haid, hr, hp, hpin⟩ := habs_cov e' he'
      exact ⟨(e.aid, e.ℓ_root, e.ℓ_phys, e.pin), List.mem_map_of_mem he, haid, by simp [hr, hp, hpin]⟩
  have hBagIff := wit.callShrBag.mergeAbs_inv A₁.id A₂.id A_merged.id map₁ map₂
  have hsymBFree' : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free bag' := hsymBFree
  have hbagRet' : ∀ w ∈ bag'.wands, ∀ p ∈ w.retCollected, (wit.S.get? (wit.L p.1)).isSome = true := by
    intro w hw p hp
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    exact wit.callShrBagRetPinned w₀ hw₀ p hp
  have hbagParked' : ∀ w ∈ bag'.wands, ∀ p ∈ w.parkedIn, (wit.S.get? (wit.L p.ℓ_in)).isSome = true := by
    intro w hw p hp
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    split
    · cases map₁ p₀.idx <;> exact wit.callShrBagParkedPinned w₀ hw₀ p₀ hp₀
    · split
      · cases map₂ p₀.idx <;> exact wit.callShrBagParkedPinned w₀ hw₀ p₀ hp₀
      · exact wit.callShrBagParkedPinned w₀ hw₀ p₀ hp₀
  have hbagSub' : ∀ s ∈ bag'.subpins,
      (∀ ℓ, s.e_half.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
      (∀ ℓ, (s.e_half.inner.containsLoanShr ℓ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ = true) →
        (wit.S.get? (wit.L ℓ)).isSome = true) := wit.callShrSubpinsPinned
  have hsbLeaf' := os_symBLeafCoherent_congr_merge henv_vals.symm hsyms_sub hsb_sub hsbLeaf
  have hcoh' := os_symEnvCoherence_congr_p2 hloc_eq.symm han_eq.symm hstat_eq.symm hsb_sub habs_src habs_shr' henv_vals hcoh
  ihave HanonMut' := AnonMutPayloads_congr_eval sc.env sc.ctx sc.bridge γt wit.U
    sc.opaqueAdts sc.sglobSig wit.anonTy?
    (fun _ _ => rfl) (fun _ _ _ => .rfl)
    (fun _ _ _ hev => os_evalSymVal_congr_loc_an_stat_p2 hloc_eq.symm han_eq.symm hstat_eq.symm habs_shr' henv_vals hev)
    (fun _ _ _ => by rw [← henv_vals])
    (fun _ _ _ _ hb => by rwa [← henv_vals] at hb)
    (fun _ _ _ _ => by rw [henv_io])
    han_eq wit.anonApp? wit.llbcAnon $$ HanonMut
  have hsr_nil' : ∀ id, shrReqs' id = [] := fun id => by
    dsimp only [shrReqs']
    split
    · rw [wit.shrReqsNil A₁.id, wit.shrReqsNil A₂.id]; rfl
    · split
      · rfl
      · exact wit.shrReqsNil id
  let wit' : CharonStateWit sc γt Ω' env' :=
    { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB
      S := wit.S, anonTy? := wit.anonTy?, anonApp? := wit.anonApp?
      F_loc := wit.F_loc, F_anon := wit.F_anon, F_abs := F_abs'
      complSyms := wit.complSyms, llbcLoc := wit.llbcLoc, llbcAnon := wit.llbcAnon
      slotRes := wit.slotRes, U := wit.U
      ectx := dagCompose_ectx wit.ectx B₁ A₂ A_merged.id
      edges := dagCompose_edges A₁.id A₂.id A_merged.id wit.edges
      shrReqs := shrReqs', shrReqsNil := hsr_nil'
      loanTy? := wit.loanTy?, ledger := ledger'
      callShrBag := bag', callShrBagRetPinned := hbagRet'
      callShrBagParkedPinned := hbagParked', callShrSubpinsPinned := hbagSub'
      absLedger := absLedger', statRes := statRes', dynStatRes := dynStatRes'
      extShrRetired := wit.extShrRetired, localShrSide := wit.localShrSide
      absShrSide := absShrSide', placePin := wit.placePin, slotResWit := wit.slotResWit
      Γ_symB_free := wit.Γ_symB_free, F_abs_free := F_abs_free'
      extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub
      opaqueSymBBag := wit.opaqueSymBBag }
  have hp6' : CharonPass6Coh sc γt Ω' env' wit' :=
    { slotResWitSome := hp6.slotResWitSome
      ledgerPolyCompat := fun e' he' => by
        obtain ⟨e, he, hτ, hpty⟩ := hled_compat e' he'; rw [hτ, hpty]; exact hp6.ledgerPolyCompat e he
      absShrAligned := fun A' hA' ℓ' snap' hsn' s' hs' hsr' => by
        obtain ⟨A₀, hA₀, hsn₀⟩ := habs_src A' hA' (.loanShr ℓ' snap') hsn'
        dsimp only [wit', absShrSide', AbsShrSidecar.mergeAbs] at hs'
        rw [List.mem_map] at hs'; rcases hs' with ⟨s₀, hs₀, rfl⟩
        have hs₀_root : s₀.ℓ_root = ℓ' := by split at hsr' <;> exact hsr'
        obtain ⟨h1, hno_sb, htop⟩ := hp6.absShrAligned A₀ hA₀ ℓ' snap' hsn₀ s₀ hs₀ hs₀_root
        split <;> exact ⟨h1, hno_sb, htop⟩
      endableFlatMut := fun A' hA' hce' ℓ' v' ty' hm' hpt' hnb' hcar' => by
        rw [← hΩ'_eq] at hA'; simp only [SymState.pushAbs, List.mem_append, List.mem_singleton, List.mem_map] at hA'
        rcases hA' with ⟨B, hB, rfl⟩ | rfl
        · exact hp6.endableFlatMut B (dagCompose_mem_removeAbs2_iff.mp hB).1 hce' ℓ' v' ty' hm' hpt' hnb' hcar'
        · have hce12 : A₁.canEnd = true ∧ A₂.canEnd = true := by
            have h0 := (dagCompose_mergeAbs_props hmerge).2.2.1.symm.trans hce'
            rw [hB₁_can, Bool.and_eq_true] at h0; exact h0
          rcases os_mergeAbs_entries_sub hmerge (.borrowMut ℓ' v') hm' with h1 | h2
          · exact hp6.endableFlatMut A₁ hA₁_mem hce12.1 ℓ' v' ty' (hB₁_ent ▸ h1) hpt' hnb' hcar'
          · exact hp6.endableFlatMut A₂ hA₂_mem hce12.2 ℓ' v' ty' h2 hpt' hnb' hcar'
      opaqueBagCoh := ⟨hp6.opaqueBagCoh.1, fun e he =>
        let ⟨hid, ⟨h, hr⟩, huniq⟩ := hp6.opaqueBagCoh.2 e he
        ⟨hid, ⟨h, by cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_eq, han_eq] using hr⟩,
         fun h' τ' hr' => huniq h' τ' (by cases h' <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, ← hloc_eq, ← han_eq] using hr')⟩⟩ }
  have hF_rem_p : ∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = wit.F_abs id :=
    fun id _ _ hm => by simp [F_abs', hm]
  have hF_merged_p := os_merge_f_merged_p hB₁_ent hl1 hl2 hlen_m hmc hm₁ hm₂ hb1s hcmap hcsurj
    (F_abs' := F_abs') (by simp [F_abs'])
  ihave Hbag' := hBagIff.2 $$ Hbag
  ihave Hdyn' := hDynTrans $$ Hdyn
  have hst_inv : wit.statRes.inv ⊢@{IProp GF} statRes'.inv := .rfl
  ihave Hstat' := hst_inv $$ Hstat
  imodintro; iexists wit'
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (fun bid hne_b => by change F_abs' bid = wit.F_abs bid; simp [F_abs', hne_b]),
      (by change shrReqs' A_merged.id = _; simp [shrReqs']),
      (fun bid _ _ _ => by change shrReqs' bid = wit.shrReqs bid; rw [hsr_nil' bid, wit.shrReqsNil bid]), rfl, rfl⟩
  ihave Hret' := (CharonExtRetInv_congr (relays₁ := wit.callShrBag.relays) (relays₂ := wit'.callShrBag.relays)
    (extRet := wit.extShrRetired) (ectx₁ := wit.ectx) (ectx₂ := wit'.ectx)
    (opaqueBag₁ := wit.opaqueSymBBag) (opaqueBag₂ := wit'.opaqueSymBBag) (fun r hr _ => ⟨r, hr, rfl, rfl, rfl⟩)
    (by unfold EdgeResCtx.spWireInv; dsimp only [wit', dagCompose_ectx]; iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)) $$ Hret
  iapply (os_charonStateInterpBody_pack sc γt γf fr Ω Ω' env' wit' extPin hloc_eq han_eq hwf' hcoh' hinj'
    ⟨hwire', hpin_all', huns', hsbLeaf', hqret', LocalShrSidecar.Covers.of_addrPins hlocSide' hlocSide.2, habsSide', hsymBFree', hfAbsFree', hp6', hExtPin fs_m hlen_m hF_rem_p hF_merged_p hextPin⟩) $$
    Hsglob Hloc Han Hpoly HanonMut' Hbdp Hdag' HshrDag' Hbag' Hled' HabsLed' Hstat' Hdyn' Hcomp Hlb Hret'

/-- Disjoint/sibling DAG merge (`StateRelStepWithEnv.mergeAbs`, `{extPin}`-preserving). -/
theorem CharonStateInterpBody_mergeAbs_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmerge : MergeAbs A₁ A₂ A_merged)
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj A₁ A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin :
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      ∀ fs_m : List AbsEntryFrac, A_merged.entries.length = fs_m.length →
      let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      (∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = wit.F_abs id) →
      (∀ ℓ₀ τ₀ q₀,
        ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (wit.F_abs A₁.id) ∨
         ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (wit.F_abs A₂.id) ∧
           ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
        (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id)) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U (dagCompose_edges A₁.id A₂.id A_merged.id wit.edges)
        (dagCompose_ectx wit.ectx A₁ A₂ A_merged.id) F_abs' shrReqs' wit.extShrRetired)
    (hreconcile : ∀ (fs_m fs_c gs_c : List AbsEntryFrac) (cancelled : List AbsProjEntry)
        (bag' : CallShrWandsBag T GF Eff pc wit.S wit.L γt),
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      MergeCancelledEntries A₁ A₂ A_merged cancelled →
      A_merged.entries.length = fs_m.length → cancelled.length = fs_c.length → cancelled.length = gs_c.length →
      (∀ e ∈ cancelled, e.isLoanShr = false) →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesShrFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (∀ ownsSnap ℓ_r, absEntriesShrFracSum ownsSnap id A₁.entries (wit.F_abs A₁.id) ℓ_r +
          absEntriesShrFracSum ownsSnap id A₂.entries (wit.F_abs A₂.id) ℓ_r + wit.callShrBag.cancelledFracSym ℓ_r =
        absEntriesShrFracSum ownsSnap id A_merged.entries fs_m ℓ_r +
          absEntriesShrFracSum ownsSnap id cancelled gs_c ℓ_r + bag'.cancelledFracSym ℓ_r) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p A₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p cancelled) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L cancelled fs_c ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesResFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (cancelled = [] → bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym) →
      InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt cancelled gs_c -∗
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms bag'.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
    |={⊤}=> ∃ wit' : CharonStateWit sc γt Ω' env',
      ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
        wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
        wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧
        wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
        wit'.slotRes = wit.slotRes ∧ wit'.loanTy? = wit.loanTy? ∧ wit'.placePin = wit.placePin ∧
        wit'.ectx = dagCompose_ectx wit.ectx A₁ A₂ A_merged.id ∧
        wit'.edges = dagCompose_edges A₁.id A₂.id A_merged.id wit.edges ∧
        (∀ bid, bid ≠ A_merged.id → wit'.F_abs bid = wit.F_abs bid) ∧
        wit'.shrReqs A_merged.id = wit.shrReqs A₁.id ++ wit.shrReqs A₂.id ∧
        (∀ bid, bid ≠ A_merged.id → bid ≠ A₁.id → bid ≠ A₂.id → wit'.shrReqs bid = wit.shrReqs bid) ∧
        wit'.extShrRetired = wit.extShrRetired ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω' env' wit' extPin :=
  CharonStateInterpBody_merge_aux_withExtPin sc γt γf fr Ω env_exec wit
    (B₁ := A₁) hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    rfl rfl rfl rfl (Or.inl rfl) hmerge hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj
    hnoDupMut hnoConflict hdisj_out1_out2 hnoOrphan
    (fun h => absurd h (dagCompose_mergeAbs_props hmerge).2.2.2.2.2.1)
    hnoCrossWire hnoDualBor hwf' extPin hExtPin hreconcile

theorem CharonStateInterpBody_mergeAbs
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmerge : MergeAbs A₁ A₂ A_merged)
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj A₁ A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (hreconcile : ∀ (fs_m fs_c gs_c : List AbsEntryFrac) (cancelled : List AbsProjEntry)
        (bag' : CallShrWandsBag T GF Eff pc wit.S wit.L γt),
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      MergeCancelledEntries A₁ A₂ A_merged cancelled →
      A_merged.entries.length = fs_m.length → cancelled.length = fs_c.length → cancelled.length = gs_c.length →
      (∀ e ∈ cancelled, e.isLoanShr = false) →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesShrFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (∀ ownsSnap ℓ_r, absEntriesShrFracSum ownsSnap id A₁.entries (wit.F_abs A₁.id) ℓ_r +
          absEntriesShrFracSum ownsSnap id A₂.entries (wit.F_abs A₂.id) ℓ_r + wit.callShrBag.cancelledFracSym ℓ_r =
        absEntriesShrFracSum ownsSnap id A_merged.entries fs_m ℓ_r +
          absEntriesShrFracSum ownsSnap id cancelled gs_c ℓ_r + bag'.cancelledFracSym ℓ_r) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p A₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p cancelled) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L cancelled fs_c ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesResFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (cancelled = [] → bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym) →
      InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt cancelled gs_c -∗
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms bag'.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit -∗
    |={⊤}=> ∃ wit' : CharonStateWit sc γt Ω' env',
      ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
        wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
        wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧
        wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
        wit'.slotRes = wit.slotRes ∧ wit'.loanTy? = wit.loanTy? ∧ wit'.placePin = wit.placePin ∧
        wit'.ectx = dagCompose_ectx wit.ectx A₁ A₂ A_merged.id ∧
        wit'.edges = dagCompose_edges A₁.id A₂.id A_merged.id wit.edges ∧
        (∀ bid, bid ≠ A_merged.id → wit'.F_abs bid = wit.F_abs bid) ∧
        wit'.shrReqs A_merged.id = wit.shrReqs A₁.id ++ wit.shrReqs A₂.id ∧
        (∀ bid, bid ≠ A_merged.id → bid ≠ A₁.id → bid ≠ A₂.id → wit'.shrReqs bid = wit.shrReqs bid) ∧
        wit'.extShrRetired = wit.extShrRetired ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω' env' wit' :=
  CharonStateInterpBody_mergeAbs_withExtPin sc γt γf fr Ω env_exec wit hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    hmerge hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj hnoDupMut hnoConflict
    hdisj_out1_out2 hnoOrphan hnoCrossWire hnoDualBor hwf'
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ h => h) hreconcile

/-- Parent-child DAG merge (`StateRelStepWithEnv.mergeParentChild`, `{extPin}`-preserving). -/
theorem CharonStateInterpBody_mergeParentChild_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmerge : MergeAbs { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged)
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoNestedParent : noUnsplitParentNestedFor A₁.regions A₂ = true)
    (hparentCanEnd : A₂.canEnd = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin :
      let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      ∀ fs_m : List AbsEntryFrac, A_merged.entries.length = fs_m.length →
      let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      (∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = wit.F_abs id) →
      (∀ ℓ₀ τ₀ q₀,
        ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (wit.F_abs A₁.id) ∨
         ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (wit.F_abs A₂.id) ∧
           ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
        (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id)) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U (dagCompose_edges A₁.id A₂.id A_merged.id wit.edges)
        (dagCompose_ectx wit.ectx B₁ A₂ A_merged.id) F_abs' shrReqs' wit.extShrRetired)
    (hreconcile : ∀ (fs_m fs_c gs_c : List AbsEntryFrac) (cancelled : List AbsProjEntry)
        (bag' : CallShrWandsBag T GF Eff pc wit.S wit.L γt),
      let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      MergeCancelledEntries B₁ A₂ A_merged cancelled →
      A_merged.entries.length = fs_m.length → cancelled.length = fs_c.length → cancelled.length = gs_c.length →
      (∀ e ∈ cancelled, e.isLoanShr = false) →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesShrFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (∀ ownsSnap ℓ_r, absEntriesShrFracSum ownsSnap id B₁.entries (wit.F_abs A₁.id) ℓ_r +
          absEntriesShrFracSum ownsSnap id A₂.entries (wit.F_abs A₂.id) ℓ_r + wit.callShrBag.cancelledFracSym ℓ_r =
        absEntriesShrFracSum ownsSnap id A_merged.entries fs_m ℓ_r +
          absEntriesShrFracSum ownsSnap id cancelled gs_c ℓ_r + bag'.cancelledFracSym ℓ_r) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p B₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p cancelled) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L cancelled fs_c ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesResFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (cancelled = [] → bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym) →
      InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt cancelled gs_c -∗
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms bag'.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
    |={⊤}=> ∃ wit' : CharonStateWit sc γt Ω' env',
      ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
        wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
        wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧
        wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
        wit'.slotRes = wit.slotRes ∧ wit'.loanTy? = wit.loanTy? ∧ wit'.placePin = wit.placePin ∧
        wit'.ectx = dagCompose_ectx wit.ectx B₁ A₂ A_merged.id ∧
        wit'.edges = dagCompose_edges A₁.id A₂.id A_merged.id wit.edges ∧
        (∀ bid, bid ≠ A_merged.id → wit'.F_abs bid = wit.F_abs bid) ∧
        wit'.shrReqs A_merged.id = wit.shrReqs A₁.id ++ wit.shrReqs A₂.id ∧
        (∀ bid, bid ≠ A_merged.id → bid ≠ A₁.id → bid ≠ A₂.id → wit'.shrReqs bid = wit.shrReqs bid) ∧
        wit'.extShrRetired = wit.extShrRetired ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω' env' wit' extPin :=
  CharonStateInterpBody_merge_aux_withExtPin sc γt γf fr Ω env_exec wit
    (B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }) hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    rfl rfl rfl rfl (Or.inr rfl) hmerge hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj
    hnoDupMut hnoConflict hdisj_out1_out2 hnoOrphan (fun _ => ⟨hnoNestedParent, hparentCanEnd⟩)
    hnoCrossWire hnoDualBor hwf' extPin hExtPin hreconcile

theorem CharonStateInterpBody_mergeParentChild
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmerge : MergeAbs { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged)
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoNestedParent : noUnsplitParentNestedFor A₁.regions A₂ = true)
    (hparentCanEnd : A₂.canEnd = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (hreconcile : ∀ (fs_m fs_c gs_c : List AbsEntryFrac) (cancelled : List AbsProjEntry)
        (bag' : CallShrWandsBag T GF Eff pc wit.S wit.L γt),
      let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      MergeCancelledEntries B₁ A₂ A_merged cancelled →
      A_merged.entries.length = fs_m.length → cancelled.length = fs_c.length → cancelled.length = gs_c.length →
      (∀ e ∈ cancelled, e.isLoanShr = false) →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesShrFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (∀ ownsSnap ℓ_r, absEntriesShrFracSum ownsSnap id B₁.entries (wit.F_abs A₁.id) ℓ_r +
          absEntriesShrFracSum ownsSnap id A₂.entries (wit.F_abs A₂.id) ℓ_r + wit.callShrBag.cancelledFracSym ℓ_r =
        absEntriesShrFracSum ownsSnap id A_merged.entries fs_m ℓ_r +
          absEntriesShrFracSum ownsSnap id cancelled gs_c ℓ_r + bag'.cancelledFracSym ℓ_r) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p B₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p cancelled) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L cancelled fs_c ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesResFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (cancelled = [] → bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym) →
      InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt cancelled gs_c -∗
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms bag'.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit -∗
    |={⊤}=> ∃ wit' : CharonStateWit sc γt Ω' env',
      ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
        wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
        wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧
        wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
        wit'.slotRes = wit.slotRes ∧ wit'.loanTy? = wit.loanTy? ∧ wit'.placePin = wit.placePin ∧
        wit'.ectx = dagCompose_ectx wit.ectx B₁ A₂ A_merged.id ∧
        wit'.edges = dagCompose_edges A₁.id A₂.id A_merged.id wit.edges ∧
        (∀ bid, bid ≠ A_merged.id → wit'.F_abs bid = wit.F_abs bid) ∧
        wit'.shrReqs A_merged.id = wit.shrReqs A₁.id ++ wit.shrReqs A₂.id ∧
        (∀ bid, bid ≠ A_merged.id → bid ≠ A₁.id → bid ≠ A₂.id → wit'.shrReqs bid = wit.shrReqs bid) ∧
        wit'.extShrRetired = wit.extShrRetired ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω' env' wit' :=
  CharonStateInterpBody_mergeParentChild_withExtPin sc γt γf fr Ω env_exec wit hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    hmerge hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj hnoDupMut hnoConflict
    hdisj_out1_out2 hnoOrphan hnoNestedParent hparentCanEnd hnoCrossWire hnoDualBor hwf'
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ h => h) hreconcile

/-- No-cancel disjoint/sibling DAG merge (`MergeCancelledEntries A₁ A₂ A_merged []`,
    needing neither `wit.shrReqs A₂.id = []` nor `hno_parked_shrCancel`). -/
theorem CharonStateInterpBody_mergeAbs_noCancel_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmc : MergeCancelledEntries A₁ A₂ A_merged [])
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj A₁ A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin :
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      ∀ fs_m : List AbsEntryFrac, A_merged.entries.length = fs_m.length →
      let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      (∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = wit.F_abs id) →
      (∀ ℓ₀ τ₀ q₀,
        ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (wit.F_abs A₁.id) ∨
         ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (wit.F_abs A₂.id) ∧
           ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
        (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id)) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U (dagCompose_edges A₁.id A₂.id A_merged.id wit.edges)
        (dagCompose_ectx wit.ectx A₁ A₂ A_merged.id) F_abs' shrReqs' wit.extShrRetired)
    (hreconcile : ∀ fs_m : List AbsEntryFrac,
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      A_merged.entries.length = fs_m.length →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p A₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms wit.callShrBag.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
    |={⊤}=> ∃ wit' : CharonStateWit sc γt Ω' env',
      ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
        wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
        wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧
        wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
        wit'.slotRes = wit.slotRes ∧ wit'.loanTy? = wit.loanTy? ∧ wit'.placePin = wit.placePin ∧
        wit'.ectx = dagCompose_ectx wit.ectx A₁ A₂ A_merged.id ∧
        wit'.edges = dagCompose_edges A₁.id A₂.id A_merged.id wit.edges ∧
        (∀ bid, bid ≠ A_merged.id → wit'.F_abs bid = wit.F_abs bid) ∧
        wit'.shrReqs A_merged.id = wit.shrReqs A₁.id ++ wit.shrReqs A₂.id ∧
        (∀ bid, bid ≠ A_merged.id → bid ≠ A₁.id → bid ≠ A₂.id → wit'.shrReqs bid = wit.shrReqs bid) ∧
        wit'.extShrRetired = wit.extShrRetired ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω' env' wit' extPin := by
  have hmerge := os_merge_noCancel_of_mergeCancelled hmc
  exact CharonStateInterpBody_merge_aux_withExtPin sc γt γf fr Ω env_exec wit hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    rfl rfl rfl rfl (Or.inl rfl) hmerge hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj
    hnoDupMut hnoConflict hdisj_out1_out2 hnoOrphan
    (fun h => absurd h (dagCompose_mergeAbs_props hmerge).2.2.2.2.2.1)
    hnoCrossWire hnoDualBor
    hwf' extPin hExtPin fun fs_m fs_c gs_c cancelled bag' hc hlm hlc hlg _ hs1 _ hs2 hs3 hs4 hbc => by
      have hce : cancelled = [] := os_mergeCancelled_nil_unique hmc hc
      subst hce
      have hfe : fs_c = [] := List.length_eq_zero_iff.mp hlc.symm
      have hge : gs_c = [] := List.length_eq_zero_iff.mp hlg.symm
      subst hfe; subst hge
      have hbeq : bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym := hbc rfl
      rw [hbeq]
      simp only [absEntriesShrFracSum, absProjBorrowsShrFracSum, absEntriesSymBShrFracSum, absEntriesResFracSum,
        List.zip_nil_right, List.map_nil, List.sum_nil, Rat.add_zero] at hs1 hs2 hs3 hs4
      iintro _ Hled Habs
      iapply (hreconcile fs_m hlm hs1 hs2 hs3 hs4) $$ Hled Habs

theorem CharonStateInterpBody_mergeAbs_noCancel
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmc : MergeCancelledEntries A₁ A₂ A_merged [])
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj A₁ A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (hreconcile : ∀ fs_m : List AbsEntryFrac,
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      A_merged.entries.length = fs_m.length →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p A₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms wit.callShrBag.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit -∗
    |={⊤}=> ∃ wit' : CharonStateWit sc γt Ω' env',
      ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
        wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
        wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧
        wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
        wit'.slotRes = wit.slotRes ∧ wit'.loanTy? = wit.loanTy? ∧ wit'.placePin = wit.placePin ∧
        wit'.ectx = dagCompose_ectx wit.ectx A₁ A₂ A_merged.id ∧
        wit'.edges = dagCompose_edges A₁.id A₂.id A_merged.id wit.edges ∧
        (∀ bid, bid ≠ A_merged.id → wit'.F_abs bid = wit.F_abs bid) ∧
        wit'.shrReqs A_merged.id = wit.shrReqs A₁.id ++ wit.shrReqs A₂.id ∧
        (∀ bid, bid ≠ A_merged.id → bid ≠ A₁.id → bid ≠ A₂.id → wit'.shrReqs bid = wit.shrReqs bid) ∧
        wit'.extShrRetired = wit.extShrRetired ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω' env' wit' :=
  CharonStateInterpBody_mergeAbs_noCancel_withExtPin sc γt γf fr Ω env_exec wit hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    hmc hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj hnoDupMut hnoConflict
    hdisj_out1_out2 hnoOrphan hnoCrossWire hnoDualBor hwf' (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ h => h) hreconcile

/-- No-cancel parent-child DAG merge (`MergeCancelledEntries { A₁ with parents := ... } A₂ A_merged []`). -/
theorem CharonStateInterpBody_mergeParentChild_noCancel_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmc : MergeCancelledEntries { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged [])
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoNestedParent : noUnsplitParentNestedFor A₁.regions A₂ = true)
    (hparentCanEnd : A₂.canEnd = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin :
      let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      ∀ fs_m : List AbsEntryFrac, A_merged.entries.length = fs_m.length →
      let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      (∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = wit.F_abs id) →
      (∀ ℓ₀ τ₀ q₀,
        ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (wit.F_abs A₁.id) ∨
         ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (wit.F_abs A₂.id) ∧
           ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
        (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id)) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U (dagCompose_edges A₁.id A₂.id A_merged.id wit.edges)
        (dagCompose_ectx wit.ectx B₁ A₂ A_merged.id) F_abs' shrReqs' wit.extShrRetired)
    (hreconcile : ∀ fs_m : List AbsEntryFrac,
      let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      A_merged.entries.length = fs_m.length →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p B₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms wit.callShrBag.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
    |={⊤}=> ∃ wit' : CharonStateWit sc γt Ω' env',
      ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
        wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
        wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧
        wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
        wit'.slotRes = wit.slotRes ∧ wit'.loanTy? = wit.loanTy? ∧ wit'.placePin = wit.placePin ∧
        wit'.ectx = dagCompose_ectx wit.ectx B₁ A₂ A_merged.id ∧
        wit'.edges = dagCompose_edges A₁.id A₂.id A_merged.id wit.edges ∧
        (∀ bid, bid ≠ A_merged.id → wit'.F_abs bid = wit.F_abs bid) ∧
        wit'.shrReqs A_merged.id = wit.shrReqs A₁.id ++ wit.shrReqs A₂.id ∧
        (∀ bid, bid ≠ A_merged.id → bid ≠ A₁.id → bid ≠ A₂.id → wit'.shrReqs bid = wit.shrReqs bid) ∧
        wit'.extShrRetired = wit.extShrRetired ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω' env' wit' extPin := by
  have hmerge := os_merge_noCancel_of_mergeCancelled hmc
  exact CharonStateInterpBody_merge_aux_withExtPin sc γt γf fr Ω env_exec wit
    (B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }) hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    rfl rfl rfl rfl (Or.inr rfl) hmerge hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj
    hnoDupMut hnoConflict hdisj_out1_out2 hnoOrphan (fun _ => ⟨hnoNestedParent, hparentCanEnd⟩)
    hnoCrossWire hnoDualBor
    hwf' extPin hExtPin fun fs_m fs_c gs_c cancelled bag' hc hlm hlc hlg _ hs1 _ hs2 hs3 hs4 hbc => by
      have hce : cancelled = [] := os_mergeCancelled_nil_unique hmc hc
      subst hce
      have hfe : fs_c = [] := List.length_eq_zero_iff.mp hlc.symm
      have hge : gs_c = [] := List.length_eq_zero_iff.mp hlg.symm
      subst hfe; subst hge
      have hbeq : bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym := hbc rfl
      rw [hbeq]
      simp only [absEntriesShrFracSum, absProjBorrowsShrFracSum, absEntriesSymBShrFracSum, absEntriesResFracSum,
        List.zip_nil_right, List.map_nil, List.sum_nil, Rat.add_zero] at hs1 hs2 hs3 hs4
      iintro _ Hled Habs
      iapply (hreconcile fs_m hlm hs1 hs2 hs3 hs4) $$ Hled Habs

theorem CharonStateInterpBody_mergeParentChild_noCancel
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmc : MergeCancelledEntries { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged [])
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoNestedParent : noUnsplitParentNestedFor A₁.regions A₂ = true)
    (hparentCanEnd : A₂.canEnd = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (hreconcile : ∀ fs_m : List AbsEntryFrac,
      let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      A_merged.entries.length = fs_m.length →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p B₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms wit.callShrBag.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit -∗
    |={⊤}=> ∃ wit' : CharonStateWit sc γt Ω' env',
      ⌜wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
        wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
        wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧
        wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
        wit'.slotRes = wit.slotRes ∧ wit'.loanTy? = wit.loanTy? ∧ wit'.placePin = wit.placePin ∧
        wit'.ectx = dagCompose_ectx wit.ectx B₁ A₂ A_merged.id ∧
        wit'.edges = dagCompose_edges A₁.id A₂.id A_merged.id wit.edges ∧
        (∀ bid, bid ≠ A_merged.id → wit'.F_abs bid = wit.F_abs bid) ∧
        wit'.shrReqs A_merged.id = wit.shrReqs A₁.id ++ wit.shrReqs A₂.id ∧
        (∀ bid, bid ≠ A_merged.id → bid ≠ A₁.id → bid ≠ A₂.id → wit'.shrReqs bid = wit.shrReqs bid) ∧
        wit'.extShrRetired = wit.extShrRetired ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω' env' wit' :=
  CharonStateInterpBody_mergeParentChild_noCancel_withExtPin sc γt γf fr Ω env_exec wit hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    hmc hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj hnoDupMut hnoConflict
    hdisj_out1_out2 hnoOrphan hnoNestedParent hparentCanEnd hnoCrossWire hnoDualBor hwf'
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ h => h) hreconcile

/-- Sealed `CharonStateInterp` wrapper for `mergeAbs` (`{extPin}`-preserving). -/
theorem CharonStateInterp_mergeAbs_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmerge : MergeAbs A₁ A₂ A_merged)
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj A₁ A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ wit : CharonStateWit sc γt Ω env_exec,
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      ∀ fs_m : List AbsEntryFrac, A_merged.entries.length = fs_m.length →
      let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      (∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = wit.F_abs id) →
      (∀ ℓ₀ τ₀ q₀,
        ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (wit.F_abs A₁.id) ∨
         ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (wit.F_abs A₂.id) ∧
           ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
        (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id)) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U (dagCompose_edges A₁.id A₂.id A_merged.id wit.edges)
        (dagCompose_ectx wit.ectx A₁ A₂ A_merged.id) F_abs' shrReqs' wit.extShrRetired)
    (hreconcile : ∀ (wit : CharonStateWit sc γt Ω env_exec)
        (fs_m fs_c gs_c : List AbsEntryFrac) (cancelled : List AbsProjEntry)
        (bag' : CallShrWandsBag T GF Eff pc wit.S wit.L γt),
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      MergeCancelledEntries A₁ A₂ A_merged cancelled →
      A_merged.entries.length = fs_m.length → cancelled.length = fs_c.length → cancelled.length = gs_c.length →
      (∀ e ∈ cancelled, e.isLoanShr = false) →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesShrFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (∀ ownsSnap ℓ_r, absEntriesShrFracSum ownsSnap id A₁.entries (wit.F_abs A₁.id) ℓ_r +
          absEntriesShrFracSum ownsSnap id A₂.entries (wit.F_abs A₂.id) ℓ_r + wit.callShrBag.cancelledFracSym ℓ_r =
        absEntriesShrFracSum ownsSnap id A_merged.entries fs_m ℓ_r +
          absEntriesShrFracSum ownsSnap id cancelled gs_c ℓ_r + bag'.cancelledFracSym ℓ_r) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p A₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p cancelled) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L cancelled fs_c ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesResFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (cancelled = [] → bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym) →
      InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt cancelled gs_c -∗
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms bag'.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗
    |={⊤}=> CharonStateInterp sc γt γf fr Ω' env' extPin := by
  intro childIds parentIds env' Ω'
  iintro H
  iapply (CharonStateInterp_elim fun wit => ?_) $$ H
  iintro Hb
  imod (CharonStateInterpBody_mergeAbs_withExtPin sc γt γf fr Ω env_exec wit hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    hmerge hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj hnoDupMut hnoConflict
    hdisj_out1_out2 hnoOrphan hnoCrossWire hnoDualBor hwf' extPin (hExtPin wit)
    (hreconcile wit)) $$ Hb with ⟨%wit', _, Hb'⟩
  imodintro; iapply (CharonStateInterp_intro wit'); iexact Hb'

theorem CharonStateInterp_mergeAbs
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmerge : MergeAbs A₁ A₂ A_merged)
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj A₁ A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (hreconcile : ∀ (wit : CharonStateWit sc γt Ω env_exec)
        (fs_m fs_c gs_c : List AbsEntryFrac) (cancelled : List AbsProjEntry)
        (bag' : CallShrWandsBag T GF Eff pc wit.S wit.L γt),
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      MergeCancelledEntries A₁ A₂ A_merged cancelled →
      A_merged.entries.length = fs_m.length → cancelled.length = fs_c.length → cancelled.length = gs_c.length →
      (∀ e ∈ cancelled, e.isLoanShr = false) →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesShrFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (∀ ownsSnap ℓ_r, absEntriesShrFracSum ownsSnap id A₁.entries (wit.F_abs A₁.id) ℓ_r +
          absEntriesShrFracSum ownsSnap id A₂.entries (wit.F_abs A₂.id) ℓ_r + wit.callShrBag.cancelledFracSym ℓ_r =
        absEntriesShrFracSum ownsSnap id A_merged.entries fs_m ℓ_r +
          absEntriesShrFracSum ownsSnap id cancelled gs_c ℓ_r + bag'.cancelledFracSym ℓ_r) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p A₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p cancelled) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L cancelled fs_c ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesResFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (cancelled = [] → bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym) →
      InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt cancelled gs_c -∗
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms bag'.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    |={⊤}=> CharonStateInterp sc γt γf fr Ω' env' :=
  CharonStateInterp_mergeAbs_withExtPin sc γt γf fr Ω env_exec hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    hmerge hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj hnoDupMut hnoConflict
    hdisj_out1_out2 hnoOrphan hnoCrossWire hnoDualBor hwf'
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ h => h) hreconcile

/-- Sealed `CharonStateInterp` wrapper for `mergeParentChild` (`{extPin}`-preserving). -/
theorem CharonStateInterp_mergeParentChild_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmerge : MergeAbs { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged)
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoNestedParent : noUnsplitParentNestedFor A₁.regions A₂ = true)
    (hparentCanEnd : A₂.canEnd = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ wit : CharonStateWit sc γt Ω env_exec,
      let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      ∀ fs_m : List AbsEntryFrac, A_merged.entries.length = fs_m.length →
      let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      (∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = wit.F_abs id) →
      (∀ ℓ₀ τ₀ q₀,
        ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (wit.F_abs A₁.id) ∨
         ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (wit.F_abs A₂.id) ∧
           ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
        (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id)) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U (dagCompose_edges A₁.id A₂.id A_merged.id wit.edges)
        (dagCompose_ectx wit.ectx B₁ A₂ A_merged.id) F_abs' shrReqs' wit.extShrRetired)
    (hreconcile : ∀ (wit : CharonStateWit sc γt Ω env_exec)
        (fs_m fs_c gs_c : List AbsEntryFrac) (cancelled : List AbsProjEntry)
        (bag' : CallShrWandsBag T GF Eff pc wit.S wit.L γt),
      let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      MergeCancelledEntries B₁ A₂ A_merged cancelled →
      A_merged.entries.length = fs_m.length → cancelled.length = fs_c.length → cancelled.length = gs_c.length →
      (∀ e ∈ cancelled, e.isLoanShr = false) →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesShrFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (∀ ownsSnap ℓ_r, absEntriesShrFracSum ownsSnap id B₁.entries (wit.F_abs A₁.id) ℓ_r +
          absEntriesShrFracSum ownsSnap id A₂.entries (wit.F_abs A₂.id) ℓ_r + wit.callShrBag.cancelledFracSym ℓ_r =
        absEntriesShrFracSum ownsSnap id A_merged.entries fs_m ℓ_r +
          absEntriesShrFracSum ownsSnap id cancelled gs_c ℓ_r + bag'.cancelledFracSym ℓ_r) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p B₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p cancelled) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L cancelled fs_c ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesResFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (cancelled = [] → bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym) →
      InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt cancelled gs_c -∗
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms bag'.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗
    |={⊤}=> CharonStateInterp sc γt γf fr Ω' env' extPin := by
  intro childIds parentIds env' Ω'
  iintro H
  iapply (CharonStateInterp_elim fun wit => ?_) $$ H
  iintro Hb
  imod (CharonStateInterpBody_mergeParentChild_withExtPin sc γt γf fr Ω env_exec wit hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    hmerge hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj hnoDupMut hnoConflict
    hdisj_out1_out2 hnoOrphan hnoNestedParent hparentCanEnd hnoCrossWire hnoDualBor
    hwf' extPin (hExtPin wit) (hreconcile wit)) $$ Hb with ⟨%wit', _, Hb'⟩
  imodintro; iapply (CharonStateInterp_intro wit'); iexact Hb'

theorem CharonStateInterp_mergeParentChild
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmerge : MergeAbs { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged)
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoNestedParent : noUnsplitParentNestedFor A₁.regions A₂ = true)
    (hparentCanEnd : A₂.canEnd = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (hreconcile : ∀ (wit : CharonStateWit sc γt Ω env_exec)
        (fs_m fs_c gs_c : List AbsEntryFrac) (cancelled : List AbsProjEntry)
        (bag' : CallShrWandsBag T GF Eff pc wit.S wit.L γt),
      let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      MergeCancelledEntries B₁ A₂ A_merged cancelled →
      A_merged.entries.length = fs_m.length → cancelled.length = fs_c.length → cancelled.length = gs_c.length →
      (∀ e ∈ cancelled, e.isLoanShr = false) →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesShrFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (∀ ownsSnap ℓ_r, absEntriesShrFracSum ownsSnap id B₁.entries (wit.F_abs A₁.id) ℓ_r +
          absEntriesShrFracSum ownsSnap id A₂.entries (wit.F_abs A₂.id) ℓ_r + wit.callShrBag.cancelledFracSym ℓ_r =
        absEntriesShrFracSum ownsSnap id A_merged.entries fs_m ℓ_r +
          absEntriesShrFracSum ownsSnap id cancelled gs_c ℓ_r + bag'.cancelledFracSym ℓ_r) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p B₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p cancelled) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L cancelled fs_c ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p +
          absEntriesResFracSum ownsSnap L cancelled fs_c ℓ_p) →
      (cancelled = [] → bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym) →
      InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt cancelled gs_c -∗
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms bag'.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    |={⊤}=> CharonStateInterp sc γt γf fr Ω' env' :=
  CharonStateInterp_mergeParentChild_withExtPin sc γt γf fr Ω env_exec hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    hmerge hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj hnoDupMut hnoConflict
    hdisj_out1_out2 hnoOrphan hnoNestedParent hparentCanEnd hnoCrossWire hnoDualBor hwf'
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ h => h) hreconcile

/-- Sealed `CharonStateInterp` wrapper for `mergeAbs_noCancel` (`{extPin}`-preserving). -/
theorem CharonStateInterp_mergeAbs_noCancel_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmc : MergeCancelledEntries A₁ A₂ A_merged [])
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj A₁ A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ wit : CharonStateWit sc γt Ω env_exec,
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      ∀ fs_m : List AbsEntryFrac, A_merged.entries.length = fs_m.length →
      let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      (∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = wit.F_abs id) →
      (∀ ℓ₀ τ₀ q₀,
        ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (wit.F_abs A₁.id) ∨
         ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (wit.F_abs A₂.id) ∧
           ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
        (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id)) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U (dagCompose_edges A₁.id A₂.id A_merged.id wit.edges)
        (dagCompose_ectx wit.ectx A₁ A₂ A_merged.id) F_abs' shrReqs' wit.extShrRetired)
    (hreconcile : ∀ (wit : CharonStateWit sc γt Ω env_exec) (fs_m : List AbsEntryFrac),
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      A_merged.entries.length = fs_m.length →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p A₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms wit.callShrBag.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗
    |={⊤}=> CharonStateInterp sc γt γf fr Ω' env' extPin := by
  intro childIds parentIds env' Ω'
  iintro H
  iapply (CharonStateInterp_elim fun wit => ?_) $$ H
  iintro Hb
  imod (CharonStateInterpBody_mergeAbs_noCancel_withExtPin sc γt γf fr Ω env_exec wit hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    hmc hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj hnoDupMut hnoConflict
    hdisj_out1_out2 hnoOrphan hnoCrossWire hnoDualBor hwf' extPin (hExtPin wit) (hreconcile wit)) $$ Hb with ⟨%wit', _, Hb'⟩
  imodintro; iapply (CharonStateInterp_intro wit'); iexact Hb'

theorem CharonStateInterp_mergeAbs_noCancel
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmc : MergeCancelledEntries A₁ A₂ A_merged [])
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj A₁ A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (hreconcile : ∀ (wit : CharonStateWit sc γt Ω env_exec) (fs_m : List AbsEntryFrac),
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      A_merged.entries.length = fs_m.length →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p A₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L A₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms wit.callShrBag.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    |={⊤}=> CharonStateInterp sc γt γf fr Ω' env' :=
  CharonStateInterp_mergeAbs_noCancel_withExtPin sc γt γf fr Ω env_exec hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    hmc hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj hnoDupMut hnoConflict
    hdisj_out1_out2 hnoOrphan hnoCrossWire hnoDualBor hwf' (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ h => h) hreconcile

/-- Sealed `CharonStateInterp` wrapper for `mergeParentChild_noCancel` (`{extPin}`-preserving). -/
theorem CharonStateInterp_mergeParentChild_noCancel_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmc : MergeCancelledEntries { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged [])
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoNestedParent : noUnsplitParentNestedFor A₁.regions A₂ = true)
    (hparentCanEnd : A₂.canEnd = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ wit : CharonStateWit sc γt Ω env_exec,
      let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      ∀ fs_m : List AbsEntryFrac, A_merged.entries.length = fs_m.length →
      let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      (∀ id, id ≠ A₁.id → id ≠ A₂.id → id ≠ A_merged.id → F_abs' id = wit.F_abs id) →
      (∀ ℓ₀ τ₀ q₀,
        ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (wit.F_abs A₁.id) ∨
         ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (wit.F_abs A₂.id) ∧
           ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
        (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip (F_abs' A_merged.id)) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω' wit.L wit.S wit.slotRes wit.U (dagCompose_edges A₁.id A₂.id A_merged.id wit.edges)
        (dagCompose_ectx wit.ectx B₁ A₂ A_merged.id) F_abs' shrReqs' wit.extShrRetired)
    (hreconcile : ∀ (wit : CharonStateWit sc γt Ω env_exec) (fs_m : List AbsEntryFrac),
      let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      A_merged.entries.length = fs_m.length →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p B₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms wit.callShrBag.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗
    |={⊤}=> CharonStateInterp sc γt γf fr Ω' env' extPin := by
  intro childIds parentIds env' Ω'
  iintro H
  iapply (CharonStateInterp_elim fun wit => ?_) $$ H
  iintro Hb
  imod (CharonStateInterpBody_mergeParentChild_noCancel_withExtPin sc γt γf fr Ω env_exec wit hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    hmc hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj hnoDupMut hnoConflict
    hdisj_out1_out2 hnoOrphan hnoNestedParent hparentCanEnd hnoCrossWire hnoDualBor hwf' extPin (hExtPin wit) (hreconcile wit)) $$ Hb with ⟨%wit', _, Hb'⟩
  imodintro; iapply (CharonStateInterp_intro wit'); iexact Hb'

theorem CharonStateInterp_mergeParentChild_noCancel
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {A₁ A₂ A_merged : RegionAbs}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmc : MergeCancelledEntries { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged [])
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup) (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false → A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hnoOrphan : noOrphanNestedMutCancel Ω A₁ A₂ A_merged = true)
    (hnoNestedParent : noUnsplitParentNestedFor A₁.regions A₂ = true)
    (hparentCanEnd : A₂.canEnd = true)
    (hnoCrossWire : _root_.Aeneas.Sym.noCrossWireMerge Ω A₁ A₂ = true)
    (hnoDualBor : _root_.Aeneas.Sym.noDualNestedMutBorPostCancel Ω A₁ A₂ = true)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext
      (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged))
    (hreconcile : ∀ (wit : CharonStateWit sc γt Ω env_exec) (fs_m : List AbsEntryFrac),
      let B₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }
      let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
      let F_abs' := fun id => if id == A_merged.id then fs_m else wit.F_abs id
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
        if id == A_merged.id then wit.shrReqs A₁.id ++ wit.shrReqs A₂.id
        else if (id == A₁.id) || (id == A₂.id) then [] else wit.shrReqs id
      A_merged.entries.length = fs_m.length →
      (∀ ownsSnap L ℓ_p, absEntriesShrFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesShrFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesShrFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      (∀ kr ΓB L ℓ_p, absProjBorrowsShrFracSum kr ΓB L ℓ_p B₁.entries +
          absProjBorrowsShrFracSum kr ΓB L ℓ_p A₂.entries =
        absProjBorrowsShrFracSum kr ΓB L ℓ_p A_merged.entries) →
      (∀ ownsSnap ΓB L ℓ_p, absEntriesSymBShrFracSum ownsSnap ΓB L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesSymBShrFracSum ownsSnap ΓB L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesSymBShrFracSum ownsSnap ΓB L A_merged.entries fs_m ℓ_p) →
      (∀ ownsSnap L ℓ_p, absEntriesResFracSum ownsSnap L B₁.entries (wit.F_abs A₁.id) ℓ_p +
          absEntriesResFracSum ownsSnap L A₂.entries (wit.F_abs A₂.id) ℓ_p =
        absEntriesResFracSum ownsSnap L A_merged.entries fs_m ℓ_p) →
      wit.ledger.inv -∗ wit.absLedger.inv -∗
      |={⊤}=> ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon F_abs' shrReqs' wit.complSyms wit.callShrBag.cancelledFracSym),
        ⌜(∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         wit.localShrSide.Covers ledger' ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = (if (e.aid == A₁.id) || (e.aid == A₂.id) then A_merged.id else e.aid) ∧
           e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ wit.ledger.entries, e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy)⌝ ∗
        ledger'.inv ∗ absLedger'.inv) :
    let childIds := ((Ω.abs.filter (fun B => B.id != A₁.id && B.id != A₂.id && (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    |={⊤}=> CharonStateInterp sc γt γf fr Ω' env' :=
  CharonStateInterp_mergeParentChild_noCancel_withExtPin sc γt γf fr Ω env_exec hA₁ hA₂ hne huniq₁ huniq₂ hfresh
    hmc hpar_wf hpar_nd hno_self hproj_nd hdisj_cp hnoUncancMut hnoUncancProj hnoDupMut hnoConflict
    hdisj_out1_out2 hnoOrphan hnoNestedParent hparentCanEnd hnoCrossWire hnoDualBor hwf'
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ h => h) hreconcile

end ZeroUnfoldMerge

/-! ## Section 4: Silent Kernel Sanity Canaries -/

section SilentCanaries

private noncomputable example : @CharonStateInterpBody_mergeAbs_withExtPin = @CharonStateInterpBody_mergeAbs_withExtPin := rfl
private noncomputable example : @CharonStateInterpBody_mergeAbs = @CharonStateInterpBody_mergeAbs := rfl
private noncomputable example : @CharonStateInterpBody_mergeParentChild_withExtPin = @CharonStateInterpBody_mergeParentChild_withExtPin := rfl
private noncomputable example : @CharonStateInterpBody_mergeParentChild = @CharonStateInterpBody_mergeParentChild := rfl
private noncomputable example : @CharonStateInterpBody_mergeAbs_noCancel_withExtPin = @CharonStateInterpBody_mergeAbs_noCancel_withExtPin := rfl
private noncomputable example : @CharonStateInterpBody_mergeAbs_noCancel = @CharonStateInterpBody_mergeAbs_noCancel := rfl
private noncomputable example : @CharonStateInterpBody_mergeParentChild_noCancel_withExtPin = @CharonStateInterpBody_mergeParentChild_noCancel_withExtPin := rfl
private noncomputable example : @CharonStateInterpBody_mergeParentChild_noCancel = @CharonStateInterpBody_mergeParentChild_noCancel := rfl
private noncomputable example : @CharonStateInterp_mergeAbs_withExtPin = @CharonStateInterp_mergeAbs_withExtPin := rfl
private noncomputable example : @CharonStateInterp_mergeAbs = @CharonStateInterp_mergeAbs := rfl
private noncomputable example : @CharonStateInterp_mergeParentChild_withExtPin = @CharonStateInterp_mergeParentChild_withExtPin := rfl
private noncomputable example : @CharonStateInterp_mergeParentChild = @CharonStateInterp_mergeParentChild := rfl
private noncomputable example : @CharonStateInterp_mergeAbs_noCancel_withExtPin = @CharonStateInterp_mergeAbs_noCancel_withExtPin := rfl
private noncomputable example : @CharonStateInterp_mergeAbs_noCancel = @CharonStateInterp_mergeAbs_noCancel := rfl
private noncomputable example : @CharonStateInterp_mergeParentChild_noCancel_withExtPin = @CharonStateInterp_mergeParentChild_noCancel_withExtPin := rfl
private noncomputable example : @CharonStateInterp_mergeParentChild_noCancel = @CharonStateInterp_mergeParentChild_noCancel := rfl

end SilentCanaries

end Aeneas.IrisWP
