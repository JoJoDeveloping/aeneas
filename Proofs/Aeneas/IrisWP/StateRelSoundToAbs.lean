/- Phase-2 Soundness of `valToSym` & Shared `ToAbs` Helpers (`Aeneas.IrisWP.StateRelSoundToAbs`, `M53`),
   synced to 20-conjunct `CharonStateInterpBody` (`[P1-SRTA-1,2]`, `[P2-SRSI-1]`, `[P1-3]`, `[P1-B112-2,3,5]`). -/
import Proofs.Aeneas.IrisWP.StateRelSoundToAbsCore
set_option autoImplicit false
set_option relaxedAutoImplicit false
local stepindex Nat
namespace Aeneas.IrisWP
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl TraitRef VariantDecl FieldDecl)
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree
attribute [local simp] Rat.zero_add Rat.add_zero
/-! ## Section 1: Shared Compatibility, Count, Fraction, & `AnonMutPayloads` Helpers -/
section SharedHelpers
variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eraseAnon_setAnon_eq (Ω : SymState) (u : LLBC.Unnamed) (w : SymVal) :
    (Ω.eraseAnon u).setAnon u w = Ω.setAnon u w := by
  refine SymState.ext rfl ?_ rfl rfl
  apply Std.ExtTreeMap.ext_getElem?; intro k; by_cases hk : u = k
  · subst hk; simp [SymState.setAnon]
  · change ((Ω.anons.erase u).insert u _)[k]? = (Ω.anons.insert u _)[k]?
    have hne : ¬ (compare u k = .eq) := fun h => hk (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
    rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_insert]
    simp [hne, Std.ExtTreeMap.getElem?_erase]
def toAbsProjEntryMentionsProj (σ : SymId) (r : RegionVar) (τ : SymTy) : AbsProjEntry → Prop
  | .projLoans σ' τ' rs | .projBorrows σ' τ' rs | .symProj σ' τ' rs _ => σ' = σ ∧ r ∈ rs ∧ τ' = τ
  | _ => False
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem toAbs_count_le_flatMap_of_mem {α : Type _} (f : α → List LLBC.Loan) {x : α} {xs : List α}
    (hx : x ∈ xs) (ℓ : LLBC.Loan) : (f x).count ℓ ≤ (xs.flatMap f).count ℓ := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.flatMap_cons, List.count_append]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h; omega
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem toAbs_extTreeMap_erase_cons_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v : β} (hm : m[k]? = some v) :
    m.toList.Perm ((k, v) :: (m.erase k).toList) := by
  have hnotin : (k, v) ∉ (m.erase k).toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]; simp
  apply cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup m) (List.nodup_cons.mpr ⟨hnotin, cntExtTreeMap_toList_nodup (m.erase k)⟩)
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_cons,
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  constructor
  · intro hk'; by_cases heq : k' = k
    · subst heq; rw [hm] at hk'; cases hk'; exact Or.inl rfl
    · exact Or.inr (by simp [Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm heq, hk'])
  · rintro (heq | hmem); · { cases heq; exact hm }; · { split at hmem; cases hmem; exact hmem }
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem toAbs_extTreeMap_insert_none_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} (v : β) (hnone : m[k]? = none) :
    (m.insert k v).toList.Perm ((k, v) :: m.toList) := by
  have hnotin : (k, v) ∉ m.toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, hnone]; intro h; cases h
  apply cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup (m.insert k v)) (List.nodup_cons.mpr ⟨hnotin, cntExtTreeMap_toList_nodup m⟩)
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
    List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  constructor
  · intro hk'; by_cases heq : k = k'
    · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at hk'; subst hk'; exact Or.inl rfl
    · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
      simp only [hc, ↓reduceIte] at hk'; exact Or.inr hk'
  · rintro (heq | hmem)
    · cases heq; simp [Std.ReflCmp.compare_self]
    · by_cases heq : k = k'
      · subst heq; rw [hnone] at hmem; cases hmem
      · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
        simp [hc, hmem]
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem toAbs_extTreeMap_insert_some_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} (v : β) :
    (m.insert k v).toList.Perm ((k, v) :: (m.erase k).toList) := by
  have hnotin : (k, v) ∉ (m.erase k).toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]; simp
  apply cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup (m.insert k v)) (List.nodup_cons.mpr ⟨hnotin, cntExtTreeMap_toList_nodup (m.erase k)⟩)
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
    List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  by_cases heq : k = k'
  · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and, reduceCtorEq, or_false]; exact eq_comm
  · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
    simp only [hc, ↓reduceIte]; constructor
    · intro h; exact Or.inr h
    · rintro (h | h); · { exact False.elim (heq (Prod.mk.inj h).1.symm) }; · exact h
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem toAbs_isPlain_implies_hasNoSymB : ∀ {v : SymVal}, v.isPlain = true → v.hasNoSymB = true := by
  intro v hp
  have haux : ∀ w : SymVal, w.hasBorrows = false → w.hasNoSymB = true := by
    intro w; induction w using SymVal.ind with
    | symB _ _ => intro h; simp [SymVal.hasBorrows] at h
    | box _ ih | loanShr _ _ ih => intro h; simpa [SymVal.hasNoSymB] using ih (by simpa [SymVal.hasBorrows] using h)
    | borrowMut _ _ => intro h; simp [SymVal.hasBorrows] at h
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro h; simp only [SymVal.hasBorrows, List.any_eq_false] at h
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false]; intro ⟨f, hf⟩ hm
      simp [ih f hf (Bool.eq_false_iff.mpr (h ⟨f, hf⟩ hm))]
    | _ => intro _; simp [SymVal.hasNoSymB]
  exact haux v ((SymVal.hasNoLoansOrBorrows_iff v).mp (SymVal.isPlain_imp_hasNoLoansOrBorrows v hp)).2
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem write?_allLoans_sub {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (hno : ∀ ℓ, w.containsLoan ℓ = false) (ℓ : LLBC.Loan) (hℓ : ℓ ∈ Ω'.allLoans) : ℓ ∈ Ω.allLoans := by
  rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
  have hplug : ∀ C : SymValCtx, (C.plug w).containsLoan ℓ = true → w.containsLoan ℓ = true ∨ (C.plug v_old).containsLoan ℓ = true := fun C hC => by
    rw [← mem_loansInVal_iff, mem_loansInVal_plug] at hC
    rcases hC with hc | hw; · exact Or.inr (by rw [← mem_loansInVal_iff, mem_loansInVal_plug]; exact Or.inl hc)
    · exact Or.inl ((mem_loansInVal_iff ℓ w).mp hw)
  rcases hℓ with h1 | h2 | hstat | ⟨A, hA, hAc⟩
  · rcases write?_hole_sym_rev hread hwrite (·.containsLoan ℓ = true) hplug (Or.inl h1) with hw | hloc | han
    · rw [hno ℓ] at hw; cases hw
    · exact Or.inl hloc
    · exact Or.inr (Or.inl han)
  · rcases write?_hole_sym_rev hread hwrite (·.containsLoan ℓ = true) hplug (Or.inr h2) with hw | hloc | han
    · rw [hno ℓ] at hw; cases hw
    · exact Or.inl hloc
    · exact Or.inr (Or.inl han)
  · exact Or.inr (Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, SymHole.write?_staticLoans_eq hwrite] using hstat)))
  · exact Or.inr (Or.inr (Or.inr ⟨A, SymHole.write?_abs_eq hwrite ▸ hA, hAc⟩))
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
mutual
  private theorem toAbs_noProjLoans_or_symProj_aux {opaqueAdts : List TypeDeclId} {σ : SymId} {τ : SymTy} {r : RegionVar} :
      ∀ {v : SymVal} {As : List RegionAbs}, ToAbs krate opaqueAdts v As →
        ∀ A ∈ As, ∀ e ∈ A.entries,
          toAbsProjEntryMentionsProj σ r τ e → ∃ r', r' ∈ τ.projRegions ∧ e = .projBorrows σ τ [r']
    | _, _, .empty _, _, h, _, _, _ => by cases h
    | _, _, .borrowFake _, _, h, _, _, _ => by cases h
    | _, _, .container _ hinner, A, hA, e, he, hm =>
      toAbsList_noProjLoans_or_symProj_aux hinner A hA e he hm
    | _, _, .box hinner, A, hA, e, he, hm =>
      toAbs_noProjLoans_or_symProj_aux hinner A hA e he hm
    | _, _, .sharedBorrow _ _ _ _ _, A, hA, e, he, hm => by simp at hA; subst hA; simp at he; subst he; cases hm
    | _, _, .sharedLoan _ _ _ _ _ _, A, hA, e, he, hm => by simp at hA; subst hA; simp at he; subst he; cases hm
    | _, _, .mutLoan _ _ _ _ _, A, hA, e, he, hm => by simp at hA; subst hA; simp at he; subst he; cases hm
    | _, _, .mutBorrow _ _ _ hinner _ _ _, A, hA, e, he, hm => by
      simp only [List.mem_singleton] at hA; subst hA; simp only [List.mem_cons] at he
      rcases he with rfl | he
      · cases hm
      · obtain ⟨B, hB, hmb⟩ := List.mem_flatMap.mp he
        exact toAbs_noProjLoans_or_symProj_aux hinner B hB e hmb hm
    | _, _, .symB _ _ _ _ _ _ _, A, hA, e, he, hm => by
      simp only [List.mem_singleton] at hA; subst hA; rw [List.mem_map] at he; rcases he with ⟨r', hr', rfl⟩
      obtain ⟨rfl, _, rfl⟩ := hm; exact ⟨r', hr', rfl⟩
  private theorem toAbsList_noProjLoans_or_symProj_aux {opaqueAdts : List TypeDeclId} {σ : SymId} {τ : SymTy} {r : RegionVar} :
      ∀ {vs : List SymVal} {As : List RegionAbs}, ToAbsList krate opaqueAdts vs As →
        ∀ A ∈ As, ∀ e ∈ A.entries,
          toAbsProjEntryMentionsProj σ r τ e → ∃ r', r' ∈ τ.projRegions ∧ e = .projBorrows σ τ [r']
    | _, _, .nil, _, h => by cases h
    | _, _, .cons hd tl _, A, hA =>
      (List.mem_append.mp hA).elim (toAbs_noProjLoans_or_symProj_aux hd A) (toAbsList_noProjLoans_or_symProj_aux tl A)
end
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem toAbs_noProjLoans_or_symProj {opaqueAdts : List TypeDeclId} {σ : SymId} {τ : SymTy} {r : RegionVar} :
    (∀ {v As}, ToAbs krate opaqueAdts v As → ∀ A ∈ As, ∀ e ∈ A.entries,
      toAbsProjEntryMentionsProj σ r τ e → ∃ r', r' ∈ τ.projRegions ∧ e = .projBorrows σ τ [r']) ∧
    (∀ {vs As}, ToAbsList krate opaqueAdts vs As → ∀ A ∈ As, ∀ e ∈ A.entries,
      toAbsProjEntryMentionsProj σ r τ e → ∃ r', r' ∈ τ.projRegions ∧ e = .projBorrows σ τ [r']) :=
  ⟨fun h => toAbs_noProjLoans_or_symProj_aux h, fun h => toAbsList_noProjLoans_or_symProj_aux h⟩
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem valSymBShrFracSum_insert_eq_of_not_containsSymB (owns : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (σ : SymId) (e_new : SymBValEntry) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) :
    ∀ (w : SymVal), w.containsSymB σ = false →
      valSymBShrFracSum owns (Γ_symB.insert σ e_new) L₀ ℓ_p w = valSymBShrFracSum owns Γ_symB L₀ ℓ_p w := by
  intro w; induction w using SymVal.ind with
  | symB s _ =>
    intro hnw; have hne : s ≠ σ := fun h => by subst h; simp [SymVal.containsSymB] at hnw
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    rw [SymBValEnv.get?_insert_ne _ hne e_new]
  | box _ ih | borrowMut _ _ ih =>
    intro hnw; rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    exact ih (by simpa [SymVal.containsSymB] using hnw)
  | loanShr ℓ snap ih =>
    intro hnw; rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    split
    · rfl
    · exact ih (by simpa [SymVal.containsSymB] using hnw)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro hnw; rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    simp only [SymVal.containsSymB, List.any_eq_false] at hnw
    have hfs : ∀ f ∈ fs, f.containsSymB σ = false := fun f hf => Bool.eq_false_iff.mpr (hnw ⟨f, hf⟩ (List.mem_attach _ _))
    suffices hl : ∀ xs, (∀ f ∈ xs, valSymBShrFracSum owns (Γ_symB.insert σ e_new) L₀ ℓ_p f = valSymBShrFracSum owns Γ_symB L₀ ℓ_p f) →
        valSymBShrFracSumList owns (Γ_symB.insert σ e_new) L₀ ℓ_p xs = valSymBShrFracSumList owns Γ_symB L₀ ℓ_p xs from
      hl fs fun f hf => ih f hf (hfs f hf)
    intro xs hxs; induction xs with
    | nil => rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]
    | cons x xs' ihx =>
      rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only
      rw [hxs x (.head _), ihx fun g hg => hxs g (.tail _ hg)]
  | _ => intro _; rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem absProj_absSymB_eq_of_not_containsSymB (krate : Crate) (owns : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) (σ : SymId) (e_new : SymBValEntry) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan)
    (B : RegionAbs) (fs : List AbsEntryFrac) (hno : ∀ e ∈ B.entries, ovsAbsEntryContainsSymB e σ = false) :
    absProjBorrowsShrFracSum krate (Γ_symB.insert σ e_new) L₀ ℓ_p B.entries =
      absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_p B.entries ∧
    absEntriesSymBShrFracSum owns (Γ_symB.insert σ e_new) L₀ B.entries fs ℓ_p =
      absEntriesSymBShrFracSum owns Γ_symB L₀ B.entries fs ℓ_p := by
  refine ⟨?_, ?_⟩
  · unfold absProjBorrowsShrFracSum; congr 1; apply List.map_congr_left; intro e he; cases e with
    | projBorrows s _ R =>
      have hne : s ≠ σ := fun h => by subst h; have := hno _ he; simp [ovsAbsEntryContainsSymB] at this
      dsimp only; rw [SymBValEnv.get?_insert_ne _ hne e_new]
    | _ => rfl
  · suffices hl : ∀ es fs', (∀ e ∈ es, ovsAbsEntryContainsSymB e σ = false) →
        absEntriesSymBShrFracSum owns (Γ_symB.insert σ e_new) L₀ es fs' ℓ_p =
          absEntriesSymBShrFracSum owns Γ_symB L₀ es fs' ℓ_p from hl _ _ hno
    intro es; induction es with
    | nil => intro fs' _; cases fs' <;> rfl
    | cons e es ihe =>
      intro fs' hes; cases fs' with
      | nil => rfl
      | cons f fs' =>
        rw [absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_cons, ihe fs' fun g hg => hes g (.tail _ hg)]
        congr 1; cases e with
        | borrowMut _ w =>
          have hnw : w.containsSymB σ = false := by simpa [ovsAbsEntryContainsSymB] using hes _ (.head _)
          cases f <;> try rfl
          cases w <;> first | rfl | exact valSymBShrFracSum_insert_eq_of_not_containsSymB owns Γ_symB σ e_new L₀ ℓ_p _ hnw
        | loanShr ℓ w =>
          have hnw : w.containsSymB σ = false := by simpa [ovsAbsEntryContainsSymB] using hes _ (.head _)
          cases f <;> try rfl
          dsimp only [absEntrySymBShrFracVal]; split; rfl
          exact valSymBShrFracSum_insert_eq_of_not_containsSymB owns Γ_symB σ e_new L₀ ℓ_p w hnw
        | _ => cases f <;> rfl
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem list_getElem?_append_mid {α : Type _} (xs : List α) (y : α) (zs : List α) {n : Nat}
    (hn : xs.length = n) : (xs ++ y :: zs)[n]? = some y := by
  subst hn; simp
/-- `[P1-G2-2]` Unrestricted 1-hole focus on `OwnValLoanFrac` (including `.slice` at BOTH `.slice elemTy'` AND `.array elemTy' len` — zero `h.ctx.noSlice = true` premise required!), additionally recording `toAbsCtxSubTy? env.krate C τ = some τ_sub`. -/
theorem OwnValLoanFrac_focus_hole_unrestricted
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C : SymValCtx} {τ : SymTy} {F : BorShrFracMap} {v_hole : SymVal} {v_llbc : LLBCVal}
    (hnb : C.insideBorrowMut = false) (hns : C.insideLoanShr = false) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (v_sub : LLBCVal),
        ⌜toAbsCtxSubTy? env.krate C τ = some τ_sub⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal),
          ⌜OvsCtxPreserves C L L Γ Γ' Γ_symB Γ_symB' S S⌝ -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt F_hole' v_hole' τ_sub v_sub -∗
          OwnValLoanFrac env L Γ' Γ_symB' S γt (F.plugCtx C F_hole') (C.plug v_hole') τ v_llbc) := by
  induction C generalizing τ F v_llbc with
  | hole =>
    iintro H; iexists τ, v_llbc
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole, BorShrFracMap.plugCtx_hole]
    isplitr; · ipureintro; rfl
    isplitl [H]; · iexact H
    iintro %Γ' %Γ_symB' %F_hole' %v_hole' _ H'; iexact H'
  | borrowMut _ _ _ => simp [SymValCtx.insideBorrowMut] at hnb
  | loanShr _ _ _ => simp [SymValCtx.insideLoanShr] at hns
  | box C_i ih =>
    have hnl : ∀ w t ℓ' σ sn, SymVal.box w ≠ .bot t ∧ SymVal.box w ≠ .loanMut ℓ' t ∧ SymVal.box w ≠ .ignored t ∧
        SymVal.box w ≠ .sym σ t ∧ SymVal.box w ≠ .symB σ t ∧ SymVal.box w ≠ .loanShr ℓ' sn := fun _ _ _ _ _ => by simp
    dsimp only [SymValCtx.plug]; refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc (hnl _) τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | box innerTy =>
      iintro H0; cases v_llbc with
      | box p_h inner_v =>
        icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_h inner_v).1 $$ H0 with Hin
        icases ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns) $$ Hin with ⟨%τ_sub, %v_sub, %hsub_ty, Hsub, Hw⟩
        iexists τ_sub, v_sub; simp only [BorShrFracMap.atCtx_box]
        isplitr; · ipureintro; simp [toAbsCtxSubTy?, hs, hsub_ty]
        isplitl [Hsub]; · iexact Hsub
        iintro %Γ' %Γ_symB' %F_h %v_h %hctx Hsub'
        iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ' Γ_symB' S γt _ _ (.box p_h inner_v) (hnl _) τ).2; rw [hs]
        iapply (OwnValLoanFrac_box_iff env L Γ' Γ_symB' S γt (F.plugCtx (.box C_i) F_h) (C_i.plug v_h) innerTy p_h inner_v).2
        have hfg : (F.plugCtx (.box C_i) F_h).atInner = F.atInner.plugCtx C_i F_h := by
          simpa [BorShrFracMap.atInner, BorShrFracMap.plugCtx] using BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 C_i F F_h
        rw [hfg]; iapply Hw $$ %Γ' %Γ_symB' %F_h %v_h [] Hsub'; ipureintro; exact hctx
      | _ => iexfalso; irevert H0; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | tuple pre C_i post ih =>
    have hnl : ∀ xs t ℓ' σ sn, SymVal.tuple xs ≠ .bot t ∧ SymVal.tuple xs ≠ .loanMut ℓ' t ∧ SymVal.tuple xs ≠ .ignored t ∧
        SymVal.tuple xs ≠ .sym σ t ∧ SymVal.tuple xs ≠ .symB σ t ∧ SymVal.tuple xs ≠ .loanShr ℓ' sn := fun _ _ _ _ _ => by simp
    dsimp only [SymValCtx.plug]; refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc (hnl _) τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | tuple τs =>
      iintro H0; cases v_llbc with
      | tuple vs =>
        icases (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) τs vs).1 $$ H0 with ⟨%⟨hl1, hl2⟩, Hlist⟩
        have hn : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        obtain ⟨τ_pre, τ_mid, τ_post, rfl, hτp, _⟩ := ovs_list_split_append (hl1.symm.trans hn)
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        irevert Hmid Hpost; rw [Nat.zero_add]; iintro Hmid Hpost
        icases ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns) $$ Hmid with ⟨%τ_sub, %v_sub, %hsub_ty, Hsub, Hw⟩
        iexists τ_sub, v_sub; simp only [BorShrFracMap.atCtx_tuple]
        isplitr; · ipureintro; simp [toAbsCtxSubTy?, hs, list_getElem?_append_mid τ_pre τ_mid τ_post hτp, hsub_ty]
        isplitl [Hsub]; · iexact Hsub
        iintro %Γ' %Γ_symB' %F_h %v_h %hctx Hsub'
        iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ' Γ_symB' S γt _ _ _ (hnl _) τ).2; rw [hs]
        iapply (OwnValLoanFrac_tuple_iff env L Γ' Γ_symB' S γt _ (pre ++ C_i.plug v_h :: post) _ _).2
        isplitr; · ipureintro; simp at hl1 hl2 ⊢; omega
        have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre (C_i.plug v_h) post τ_pre τ_mid τ_post vs_pre v_mid vs_post C_i F_h hτp hvp (ovs_list_hctx_of_ctx hctx)
        rw [Nat.zero_add] at hplug; dsimp only [BorShrFracMap.plugCtx, symValCtxPath]
        iapply hplug $$ [Hw Hsub'] Hpre Hpost
        dsimp only [BorShrFracMap.plugCtx]
        iapply Hw $$ %Γ' %Γ_symB' %F_h %v_h [] Hsub'; ipureintro; exact ovs_inner_hctx_of_list hctx
      | _ => iexfalso; irevert H0; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | adt id rs ts cs trs =>
      iintro H0; cases v_llbc with
      | tuple vs =>
        cases hst : structFieldSymTys? env.krate id rs ts cs trs with
        | none => iexfalso; irevert H0; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hst]; iintro %hf; cases hf
        | some fTys =>
          icases (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) id rs ts cs trs vs hst).1 $$ H0 with ⟨%⟨hl1, hl2⟩, Hlist⟩
          have hn : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
          obtain ⟨τ_pre, τ_mid, τ_post, rfl, hτp, _⟩ := ovs_list_split_append (hl1.symm.trans hn)
          obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
          icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
          irevert Hmid Hpost; rw [Nat.zero_add]; iintro Hmid Hpost
          icases ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns) $$ Hmid with ⟨%τ_sub, %v_sub, %hsub_ty, Hsub, Hw⟩
          iexists τ_sub, v_sub; simp only [BorShrFracMap.atCtx_tuple]
          isplitr; · ipureintro; simp [toAbsCtxSubTy?, hs, hst, list_getElem?_append_mid τ_pre τ_mid τ_post hτp, hsub_ty]
          isplitl [Hsub]; · iexact Hsub
          iintro %Γ' %Γ_symB' %F_h %v_h %hctx Hsub'
          iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ' Γ_symB' S γt _ _ _ (hnl _) τ).2; rw [hs]
          iapply (OwnValLoanFrac_struct_iff env L Γ' Γ_symB' S γt _ (pre ++ C_i.plug v_h :: post) id rs ts cs trs _ hst).2
          isplitr; · ipureintro; simp at hl1 hl2 ⊢; omega
          have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre (C_i.plug v_h) post τ_pre τ_mid τ_post vs_pre v_mid vs_post C_i F_h hτp hvp (ovs_list_hctx_of_ctx hctx)
          rw [Nat.zero_add] at hplug; dsimp only [BorShrFracMap.plugCtx, symValCtxPath]
          iapply hplug $$ [Hw Hsub'] Hpre Hpost
          dsimp only [BorShrFracMap.plugCtx]
          iapply Hw $$ %Γ' %Γ_symB' %F_h %v_h [] Hsub'; ipureintro; exact ovs_inner_hctx_of_list hctx
      | _ => iexfalso; irevert H0; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | variant tid vid disc pre C_i post ih =>
    have hnl : ∀ xs t ℓ' σ sn, SymVal.variant tid vid disc xs ≠ .bot t ∧ SymVal.variant tid vid disc xs ≠ .loanMut ℓ' t ∧
        SymVal.variant tid vid disc xs ≠ .ignored t ∧ SymVal.variant tid vid disc xs ≠ .sym σ t ∧
        SymVal.variant tid vid disc xs ≠ .symB σ t ∧ SymVal.variant tid vid disc xs ≠ .loanShr ℓ' sn := fun _ _ _ _ _ => by simp
    dsimp only [SymValCtx.plug]; refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc (hnl _) τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | adt tid' rs ts cs trs =>
      iintro H0; cases v_llbc with
      | variant d' vs =>
        by_cases h12 : tid = tid' ∧ disc = d'
        · rcases h12 with ⟨rfl, rfl⟩
          cases hen : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
          | none => iexfalso; irevert H0; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; cases hf
          | some vTys =>
            icases (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs hen).1 $$ H0 with ⟨%⟨hl1, hl2⟩, Hlist⟩
            have hn : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
            obtain ⟨τ_pre, τ_mid, τ_post, rfl, hτp, _⟩ := ovs_list_split_append (hl1.symm.trans hn)
            obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
            icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
            irevert Hmid Hpost; rw [Nat.zero_add]; iintro Hmid Hpost
            icases ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns) $$ Hmid with ⟨%τ_sub, %v_sub, %hsub_ty, Hsub, Hw⟩
            iexists τ_sub, v_sub; simp only [BorShrFracMap.atCtx_variant]
            isplitr; · ipureintro; simp [toAbsCtxSubTy?, hs, hen, list_getElem?_append_mid τ_pre τ_mid τ_post hτp, hsub_ty]
            isplitl [Hsub]; · iexact Hsub
            iintro %Γ' %Γ_symB' %F_h %v_h %hctx Hsub'
            iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ' Γ_symB' S γt _ _ _ (hnl _) τ).2; rw [hs]
            iapply (OwnValLoanFrac_variant_iff env L Γ' Γ_symB' S γt _ tid vid disc (pre ++ C_i.plug v_h :: post) rs ts cs trs _ hen).2
            isplitr; · ipureintro; simp at hl1 hl2 ⊢; omega
            have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre (C_i.plug v_h) post τ_pre τ_mid τ_post vs_pre v_mid vs_post C_i F_h hτp hvp
              (ovs_list_hctx_of_ctx (pre := pre) (C := C_i) (post := post) ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩)
            rw [Nat.zero_add] at hplug; dsimp only [BorShrFracMap.plugCtx, symValCtxPath]
            iapply hplug $$ [Hw Hsub'] Hpre Hpost
            dsimp only [BorShrFracMap.plugCtx]
            iapply Hw $$ %Γ' %Γ_symB' %F_h %v_h [] Hsub'
            ipureintro; exact ovs_inner_hctx_of_list (pre := pre) (C := C_i) (post := post) ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
        · iexfalso; irevert H0; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
          have hbf : ((tid == tid') && (disc == d')) = false := Bool.eq_false_iff.mpr fun h => by
            simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h12 h
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
      | _ => iexfalso; irevert H0; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | array et pre C_i post ih =>
    have hnot := fun t ℓ' σ sn => (⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ :
      SymVal.array et (pre ++ C_i.plug v_hole :: post) ≠ .bot t ∧ SymVal.array et (pre ++ C_i.plug v_hole :: post) ≠ .loanMut ℓ' t ∧
      SymVal.array et (pre ++ C_i.plug v_hole :: post) ≠ .ignored t ∧ SymVal.array et (pre ++ C_i.plug v_hole :: post) ≠ .sym σ t ∧
      SymVal.array et (pre ++ C_i.plug v_hole :: post) ≠ .symB σ t ∧ SymVal.array et (pre ++ C_i.plug v_hole :: post) ≠ .loanShr ℓ' sn)
    dsimp only [SymValCtx.plug]
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc hnot τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | array et' len =>
      iintro H0
      cases v_llbc with
      | array vs =>
        icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et et' (pre ++ C_i.plug v_hole :: post) len vs).1 $$ H0 with ⟨%⟨hl1, hl2⟩, Hlist⟩
        have hn : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
        irevert Hlist; rw [hn, ovs_replicate_split et' pre.length post.length]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          (List.replicate pre.length et') et' (List.replicate post.length et') vs_pre v_mid vs_post (by simp) hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        irevert Hmid Hpost; rw [Nat.zero_add]; iintro Hmid Hpost
        icases ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns) $$ Hmid with
          ⟨%τ_sub, %v_sub, %hsub_ty, Hsub, Hw⟩
        iexists τ_sub, v_sub; simp only [BorShrFracMap.atCtx_array]
        isplitr; · ipureintro; simp [toAbsCtxSubTy?, hs, hsub_ty]
        isplitl [Hsub]; · iexact Hsub
        iintro %Γ' %Γ_symB' %F_h %v_h %hctx Hsub'
        have hnot' := fun t ℓ' σ sn => (⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ :
          SymVal.array et (pre ++ C_i.plug v_h :: post) ≠ .bot t ∧ SymVal.array et (pre ++ C_i.plug v_h :: post) ≠ .loanMut ℓ' t ∧
          SymVal.array et (pre ++ C_i.plug v_h :: post) ≠ .ignored t ∧ SymVal.array et (pre ++ C_i.plug v_h :: post) ≠ .sym σ t ∧
          SymVal.array et (pre ++ C_i.plug v_h :: post) ≠ .symB σ t ∧ SymVal.array et (pre ++ C_i.plug v_h :: post) ≠ .loanShr ℓ' sn)
        iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ' Γ_symB' S γt _ _ _ hnot' τ).2; rw [hs]
        iapply (OwnValLoanFrac_array_iff env L Γ' Γ_symB' S γt _ et et' (pre ++ C_i.plug v_h :: post) len _).2
        have hn' : (pre ++ C_i.plug v_h :: post).length = pre.length + 1 + post.length := by simp; omega
        isplitr; · ipureintro; simp at hl1 hl2 ⊢; omega
        rw [hn', ovs_replicate_split et' pre.length post.length]
        have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre (C_i.plug v_h) post
          (List.replicate pre.length et') et' (List.replicate post.length et') vs_pre v_mid vs_post C_i F_h (by simp) hvp
          (ovs_list_hctx_of_ctx (pre := pre) (C := C_i) (post := post) ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩)
        rw [Nat.zero_add] at hplug; dsimp only [BorShrFracMap.plugCtx, symValCtxPath]
        iapply hplug $$ [Hw Hsub'] Hpre Hpost
        dsimp only [BorShrFracMap.plugCtx]
        iapply Hw $$ %Γ' %Γ_symB' %F_h %v_h [] Hsub'
        ipureintro; exact ovs_inner_hctx_of_list (pre := pre) (C := C_i) (post := post) ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
      | _ => iexfalso; irevert H0; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | slice et pre C_i post ih =>
    have hnot := fun t ℓ' σ sn => (⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ :
      SymVal.slice et (pre ++ C_i.plug v_hole :: post) ≠ .bot t ∧ SymVal.slice et (pre ++ C_i.plug v_hole :: post) ≠ .loanMut ℓ' t ∧
      SymVal.slice et (pre ++ C_i.plug v_hole :: post) ≠ .ignored t ∧ SymVal.slice et (pre ++ C_i.plug v_hole :: post) ≠ .sym σ t ∧
      SymVal.slice et (pre ++ C_i.plug v_hole :: post) ≠ .symB σ t ∧ SymVal.slice et (pre ++ C_i.plug v_hole :: post) ≠ .loanShr ℓ' sn)
    dsimp only [SymValCtx.plug]
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc hnot τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | slice et' =>
      iintro H0
      cases v_llbc with
      | slice vs =>
        icases (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et et' (pre ++ C_i.plug v_hole :: post) vs).1 $$ H0 with ⟨%hl2, Hlist⟩
        have hn : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
        irevert Hlist; rw [hn, ovs_replicate_split et' pre.length post.length]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          (List.replicate pre.length et') et' (List.replicate post.length et') vs_pre v_mid vs_post (by simp) hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        irevert Hmid Hpost; rw [Nat.zero_add]; iintro Hmid Hpost
        icases ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns) $$ Hmid with
          ⟨%τ_sub, %v_sub, %hsub_ty, Hsub, Hw⟩
        iexists τ_sub, v_sub; simp only [BorShrFracMap.atCtx_slice]
        isplitr; · ipureintro; simp [toAbsCtxSubTy?, hs, hsub_ty]
        isplitl [Hsub]; · iexact Hsub
        iintro %Γ' %Γ_symB' %F_h %v_h %hctx Hsub'
        have hnot' := fun t ℓ' σ sn => (⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ :
          SymVal.slice et (pre ++ C_i.plug v_h :: post) ≠ .bot t ∧ SymVal.slice et (pre ++ C_i.plug v_h :: post) ≠ .loanMut ℓ' t ∧
          SymVal.slice et (pre ++ C_i.plug v_h :: post) ≠ .ignored t ∧ SymVal.slice et (pre ++ C_i.plug v_h :: post) ≠ .sym σ t ∧
          SymVal.slice et (pre ++ C_i.plug v_h :: post) ≠ .symB σ t ∧ SymVal.slice et (pre ++ C_i.plug v_h :: post) ≠ .loanShr ℓ' sn)
        iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ' Γ_symB' S γt _ _ _ hnot' τ).2; rw [hs]
        iapply (OwnValLoanFrac_slice_iff env L Γ' Γ_symB' S γt _ et et' (pre ++ C_i.plug v_h :: post) _).2
        have hn' : (pre ++ C_i.plug v_h :: post).length = pre.length + 1 + post.length := by simp; omega
        isplitr; · ipureintro; simp at hl2 ⊢; omega
        rw [hn', ovs_replicate_split et' pre.length post.length]
        have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre (C_i.plug v_h) post
          (List.replicate pre.length et') et' (List.replicate post.length et') vs_pre v_mid vs_post C_i F_h (by simp) hvp
          (ovs_list_hctx_of_ctx (pre := pre) (C := C_i) (post := post) ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩)
        rw [Nat.zero_add] at hplug; dsimp only [BorShrFracMap.plugCtx, symValCtxPath]
        iapply hplug $$ [Hw Hsub'] Hpre Hpost
        dsimp only [BorShrFracMap.plugCtx]
        iapply Hw $$ %Γ' %Γ_symB' %F_h %v_h [] Hsub'
        ipureintro; exact ovs_inner_hctx_of_list (pre := pre) (C := C_i) (post := post) ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
      | _ => iexfalso; irevert H0; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | array et' len =>
      iintro H0
      cases v_llbc with
      | array vs =>
        icases (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F et et' (pre ++ C_i.plug v_hole :: post) len vs).1 $$ H0 with ⟨%⟨hl1, hl2⟩, Hlist⟩
        have hn : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
        irevert Hlist; rw [hn, ovs_replicate_split et' pre.length post.length]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          (List.replicate pre.length et') et' (List.replicate post.length et') vs_pre v_mid vs_post (by simp) hvp).1 $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        irevert Hmid Hpost; rw [Nat.zero_add]; iintro Hmid Hpost
        icases ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns) $$ Hmid with
          ⟨%τ_sub, %v_sub, %hsub_ty, Hsub, Hw⟩
        iexists τ_sub, v_sub; simp only [BorShrFracMap.atCtx_slice]
        isplitr; · ipureintro; simp [toAbsCtxSubTy?, hs, hsub_ty]
        isplitl [Hsub]; · iexact Hsub
        iintro %Γ' %Γ_symB' %F_h %v_h %hctx Hsub'
        have hnot' := fun t ℓ' σ sn => (⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ :
          SymVal.slice et (pre ++ C_i.plug v_h :: post) ≠ .bot t ∧ SymVal.slice et (pre ++ C_i.plug v_h :: post) ≠ .loanMut ℓ' t ∧
          SymVal.slice et (pre ++ C_i.plug v_h :: post) ≠ .ignored t ∧ SymVal.slice et (pre ++ C_i.plug v_h :: post) ≠ .sym σ t ∧
          SymVal.slice et (pre ++ C_i.plug v_h :: post) ≠ .symB σ t ∧ SymVal.slice et (pre ++ C_i.plug v_h :: post) ≠ .loanShr ℓ' sn)
        iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ' Γ_symB' S γt _ _ _ hnot' τ).2; rw [hs]
        iapply (OwnValLoanFrac_slice_at_array_iff env L Γ' Γ_symB' S γt _ et et' (pre ++ C_i.plug v_h :: post) len _).2
        have hn' : (pre ++ C_i.plug v_h :: post).length = pre.length + 1 + post.length := by simp; omega
        isplitr; · ipureintro; simp at hl1 hl2 ⊢; omega
        rw [hn', ovs_replicate_split et' pre.length post.length]
        have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre (C_i.plug v_h) post
          (List.replicate pre.length et') et' (List.replicate post.length et') vs_pre v_mid vs_post C_i F_h (by simp) hvp
          (ovs_list_hctx_of_ctx (pre := pre) (C := C_i) (post := post) ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩)
        rw [Nat.zero_add] at hplug; dsimp only [BorShrFracMap.plugCtx, symValCtxPath]
        iapply hplug $$ [Hw Hsub'] Hpre Hpost
        dsimp only [BorShrFracMap.plugCtx]
        iapply Hw $$ %Γ' %Γ_symB' %F_h %v_h [] Hsub'
        ipureintro; exact ovs_inner_hctx_of_list (pre := pre) (C := C_i) (post := post) ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
      | _ => iexfalso; irevert H0; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
/- Relax `NestedInnerAddrPins` to `placePin' := fun _ => []` across arbitrary `innerOrigin` updates. -/
mutual
  theorem NestedInnerAddrPins_to_empty_placePin
      (krate : Crate) (L io io' : LLBC.Loan → LLBC.Loan)
      (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan) :
      ∀ (nextIdx : RegionVar → Nat) (v : SymVal) (τ : SymTy),
        (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx v τ).2 =
          (NestedInnerAddrPinsStep (GF := GF) krate L io' (fun _ => []) ℓ_outer nextIdx v τ).2 ∧
        ((NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx v τ).1 ⊢@{IProp GF}
          (NestedInnerAddrPinsStep (GF := GF) krate L io' (fun _ => []) ℓ_outer nextIdx v τ).1)
    | nextIdx, v, .pattern τ_in _ => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      exact NestedInnerAddrPins_to_empty_placePin krate L io io' placePin ℓ_outer nextIdx v τ_in
    | nextIdx, v, .box τ_in => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      cases v with
      | box w => exact NestedInnerAddrPins_to_empty_placePin krate L io io' placePin ℓ_outer nextIdx w τ_in
      | _ => exact ⟨rfl, .rfl⟩
    | nextIdx, v, .ref r τ_in rk => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      cases rk with
      | Shared => exact ⟨rfl, .rfl⟩
      | Mut =>
        cases v with
        | borrowMut ℓ_in w_in =>
          dsimp only
          have hhere : (match (placePin (.loanInner (io ℓ_outer) r))[nextIdx r]? with
              | some p_in => iprop((L ℓ_in) ↦addr p_in)
              | none => iprop(∃ p_in : MrPlace, (L ℓ_in) ↦addr p_in)) ⊢@{IProp GF}
              iprop(∃ p_in : MrPlace, (L ℓ_in) ↦addr p_in) := by
            cases (placePin (.loanInner (io ℓ_outer) r))[nextIdx r]? with
            | none => exact .rfl
            | some p_in => iintro Ha; iexists p_in; iexact Ha
          cases τ_in.hasBorrows with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_nil]; refine ⟨by simp, hhere⟩
          | true =>
            simp only [↓reduceIte, List.getElem?_nil]
            obtain ⟨heq_sub, hent_sub⟩ := NestedInnerAddrPins_to_empty_placePin krate L io io' placePin ℓ_outer
              (fun ρ => if ρ == r then nextIdx ρ + 1 else nextIdx ρ) w_in τ_in
            exact ⟨heq_sub, BI.sep_mono hhere hent_sub⟩
        | _ => exact ⟨rfl, .rfl⟩
    | nextIdx, v, .tuple τs => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      cases v with
      | tuple vs => exact NestedInnerAddrPinsList_to_empty_placePin krate L io io' placePin ℓ_outer nextIdx vs τs
      | _ => exact ⟨rfl, .rfl⟩
    | nextIdx, v, .adt id rs ts cs trs => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      cases v with
      | tuple vs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => exact ⟨rfl, .rfl⟩
        | some fTys => exact NestedInnerAddrPinsList_to_empty_placePin krate L io io' placePin ℓ_outer nextIdx vs fTys
      | variant tyId vid disc vs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | none => exact ⟨rfl, .rfl⟩
          | some vTys => exact NestedInnerAddrPinsList_to_empty_placePin krate L io io' placePin ℓ_outer nextIdx vs vTys
        · exact ⟨rfl, .rfl⟩
      | _ => exact ⟨rfl, .rfl⟩
    | nextIdx, v, .array elemTy _ | nextIdx, v, .slice elemTy => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      cases v with
      | array _ es | slice _ es =>
        exact NestedInnerAddrPinsList_to_empty_placePin krate L io io' placePin ℓ_outer nextIdx es (es.map fun _ => elemTy)
      | _ => exact ⟨rfl, .rfl⟩
    | _, _, .scalar _ | _, _, .rawPtr _ _ | _, _, .fnPtr _ _ | _, _, .fnDef _ _
    | _, _, .typeVar _ | _, _, .traitType _ _ | _, _, .never => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact ⟨rfl, .rfl⟩
  termination_by _ v τ => (sizeOf v, sizeOf τ)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)
  theorem NestedInnerAddrPinsList_to_empty_placePin
      (krate : Crate) (L io io' : LLBC.Loan → LLBC.Loan)
      (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan) :
      ∀ (nextIdx : RegionVar → Nat) (vs : List SymVal) (τs : List SymTy),
        (NestedInnerAddrPinsList (GF := GF) krate L io placePin ℓ_outer nextIdx vs τs).2 =
          (NestedInnerAddrPinsList (GF := GF) krate L io' (fun _ => []) ℓ_outer nextIdx vs τs).2 ∧
        ((NestedInnerAddrPinsList (GF := GF) krate L io placePin ℓ_outer nextIdx vs τs).1 ⊢@{IProp GF}
          (NestedInnerAddrPinsList (GF := GF) krate L io' (fun _ => []) ℓ_outer nextIdx vs τs).1)
    | _, [], _ | _, _ :: _, [] => by
      rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; exact ⟨rfl, .rfl⟩
    | nextIdx, v :: vs, τ :: τs => by
      rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]
      obtain ⟨heq1, hent1⟩ := NestedInnerAddrPins_to_empty_placePin krate L io io' placePin ℓ_outer nextIdx v τ
      dsimp only; rw [heq1]
      obtain ⟨heq2, hent2⟩ := NestedInnerAddrPinsList_to_empty_placePin krate L io io' placePin ℓ_outer _ vs τs
      exact ⟨heq2, BI.sep_mono hent1 hent2⟩
  termination_by _ vs _ => (sizeOf vs, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end
/-- Transport `AnonValMutPayloads` across `(Ω₁ → Ω₂, env₁ → env₂, slotRes₁ → slotRes₂, placePin → placePin')` at identical `v_llbc` (`[P1-G2]`: full 3-branch Phase-2 congruence). -/
theorem AnonValMutPayloads_transport_pin
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω₁ Ω₂ : SymState} {env₁ env₂ : SymExecEnv ctx}
    (placePin placePin' : BackSlotKey → List MrPlace)
    (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hpins : ∀ ℓ w τ_in, NestedInnerAddrPins (GF := GF) krate L env₁.innerOrigin placePin ℓ (fun _ => 0) w τ_in ⊢@{IProp GF}
      NestedInnerAddrPins (GF := GF) krate L env₂.innerOrigin placePin' ℓ (fun _ => 0) w τ_in)
    (hsr : ∀ ℓ τ a, slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a)
    (hev : ∀ w τ_in (a_in : ctx.carrier τ_in),
      (∀ s, w.containsSym s = true → v.containsSym s = true) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env₁.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env₂.vals w τ_in a_in)
    (hvals_sym_bwd : ∀ s τ₀, v.containsSym s = true → env₂.vals s τ₀ = env₁.vals s τ₀)
    (hvals_symB_bwd : ∀ σ₀ τ_b a_b, symValContainsSymBTy σ₀ τ_b v →
      env₂.vals σ₀ τ_b = some a_b → env₁.vals σ₀ τ_b = some a_b) :
    AnonValMutPayloads env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig Ω₁ env₁ placePin v τ v_llbc ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig Ω₂ env₂ placePin' v τ v_llbc :=
  AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig (v := v) τ v_llbc
    (fun _ _ => rfl) (fun ℓ τ a _ => hsr ℓ τ a)
    (fun w τ_in a_in hs _ _ => hev w τ_in a_in hs) hvals_sym_bwd hvals_symB_bwd
    (fun ℓ w τ_in _ _ => hpins ℓ w τ_in)
/-- Transport `AnonValMutPayloads` across `(Ω₁ → Ω₂, env₁ → env₂, slotRes₁ → slotRes₂)` at identical `v_llbc`, resetting `placePin` to `fun _ => []` (`[P1-G2]`: full 3-branch Phase-2 congruence). -/
theorem AnonValMutPayloads_transport_emptyPin
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω₁ Ω₂ : SymState} {env₁ env₂ : SymExecEnv ctx}
    (placePin : BackSlotKey → List MrPlace)
    (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hsr : ∀ ℓ τ a, slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a)
    (hev : ∀ w τ_in (a_in : ctx.carrier τ_in),
      (∀ s, w.containsSym s = true → v.containsSym s = true) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env₁.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env₂.vals w τ_in a_in)
    (hvals_sym_bwd : ∀ s τ₀, v.containsSym s = true → env₂.vals s τ₀ = env₁.vals s τ₀)
    (hvals_symB_bwd : ∀ σ₀ τ_b a_b, symValContainsSymBTy σ₀ τ_b v →
      env₂.vals σ₀ τ_b = some a_b → env₁.vals σ₀ τ_b = some a_b) :
    AnonValMutPayloads env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig Ω₁ env₁ placePin v τ v_llbc ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig Ω₂ env₂ (fun _ => []) v τ v_llbc :=
  AnonValMutPayloads_transport_pin env ctx bridge L γt U opaqueAdts sglobSig placePin (fun _ => []) v τ v_llbc
    (fun ℓ w τ_in => (NestedInnerAddrPins_to_empty_placePin krate L env₁.innerOrigin env₂.innerOrigin placePin ℓ (fun _ => 0) w τ_in).2)
    hsr hev hvals_sym_bwd hvals_symB_bwd
/-- Empty `AnonValMutPayloads` introduction for `.sym`, `.symB`, `.bot`, or any non-container non-`.borrowMut` leaf. -/
theorem AnonValMutPayloads_intro_of_leaf
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    (v_llbc : LLBCVal) {v : SymVal}
    (hleaf : (∀ ℓ w, v ≠ .borrowMut ℓ w) ∧ (∀ u, v ≠ .box u) ∧ (∀ fs, v ≠ .tuple fs) ∧
      (∀ a b c fs, v ≠ .variant a b c fs) ∧ (∀ t fs, v ≠ .array t fs) ∧ (∀ t fs, v ≠ .slice t fs)) :
    ∀ τ : SymTy, ⊢@{IProp GF} AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc := by
  intro τ; induction τ with
  | pattern b _ ih => rw [AnonValMutPayloads.eq_def]; exact ih
  | box _ => rw [AnonValMutPayloads.eq_def]; cases v <;> first | exact .rfl | exact False.elim (hleaf.2.1 _ rfl)
  | ref _ _ rk =>
    rw [AnonValMutPayloads.eq_def]; cases rk with
    | Shared => exact .rfl
    | Mut => cases v <;> first | exact .rfl | exact False.elim (hleaf.1 _ _ rfl)
  | tuple _ => rw [AnonValMutPayloads.eq_def]; cases v <;> first | exact .rfl | exact False.elim (hleaf.2.2.1 _ rfl)
  | adt _ _ _ _ _ =>
    rw [AnonValMutPayloads.eq_def]
    cases v <;> first | exact .rfl | exact False.elim (hleaf.2.2.1 _ rfl) | exact False.elim (hleaf.2.2.2.1 _ _ _ _ rfl)
  | array _ _ | slice _ =>
    rw [AnonValMutPayloads.eq_def]
    cases v <;> first | exact .rfl | exact False.elim (hleaf.2.2.2.2.1 _ _ rfl) | exact False.elim (hleaf.2.2.2.2.2 _ _ rfl)
  | _ => rw [AnonValMutPayloads.eq_def]; exact .rfl
/-- Leaf replacement inside a non-`.borrowMut` context `C` at identical `v_llbc` (`valToSym` / `valToSymB`) preserves `AnonValMutPayloads` along `placePin → placePin'`. -/
theorem AnonValMutPayloads_plug_leaf_of_not_insideBorrowMut
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω₁ Ω₂ : SymState} {env₁ env₂ : SymExecEnv ctx}
    (placePin placePin' : BackSlotKey → List MrPlace)
    (hpins : ∀ ℓ w τ_in, NestedInnerAddrPins (GF := GF) krate L env₁.innerOrigin placePin ℓ (fun _ => 0) w τ_in ⊢@{IProp GF}
      NestedInnerAddrPins (GF := GF) krate L env₂.innerOrigin placePin' ℓ (fun _ => 0) w τ_in)
    (v_llbc : LLBCVal)
    {v_old v_new : SymVal}
    (hnew_leaf : (∀ ℓ w, v_new ≠ .borrowMut ℓ w) ∧ (∀ u, v_new ≠ .box u) ∧ (∀ fs, v_new ≠ .tuple fs) ∧
      (∀ a b c fs, v_new ≠ .variant a b c fs) ∧ (∀ t fs, v_new ≠ .array t fs) ∧ (∀ t fs, v_new ≠ .slice t fs))
    (hsr : ∀ ℓ τ a, slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a)
    (hev : ∀ w τ_in (a_in : ctx.carrier τ_in),
      (∀ s, w.containsSym s = true → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env₁.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env₂.vals w τ_in a_in)
    (hvals_sym_bwd : ∀ (f : SymVal) s τ₀, f.containsSym s = true →
      (∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true) → env₂.vals s τ₀ = env₁.vals s τ₀)
    (hvals_symB_bwd : ∀ σ₀ τ_b a_b,
      (∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSymB σ₀ = true) →
      env₂.vals σ₀ τ_b = some a_b → env₁.vals σ₀ τ_b = some a_b) :
    ∀ (C : SymValCtx) (τ : SymTy),
      C.insideBorrowMut = false →
      (∀ s, (C.plug v_old).containsSym s = true → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true) →
      (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b (C.plug v_old) → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSymB σ₀ = true) →
      AnonValMutPayloads env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig Ω₁ env₁ placePin (C.plug v_old) τ v_llbc ⊢@{IProp GF}
        AnonValMutPayloads env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig Ω₂ env₂ placePin' (C.plug v_new) τ v_llbc := by
  have hlist_plug : ∀ (pre post : List SymVal) (τs : List SymTy) (vs_l : List LLBCVal) (C_i : SymValCtx),
      (∀ τ' vl', AnonValMutPayloads env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig Ω₁ env₁ placePin (C_i.plug v_old) τ' vl' ⊢@{IProp GF}
        AnonValMutPayloads env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig Ω₂ env₂ placePin' (C_i.plug v_new) τ' vl') →
      (∀ f ∈ pre ++ post, ∀ s, f.containsSym s = true → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true) →
      (∀ f ∈ pre ++ post, ∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b f → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSymB σ₀ = true) →
      AnonValMutPayloadsList env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig Ω₁ env₁ placePin (pre ++ C_i.plug v_old :: post) τs vs_l ⊢@{IProp GF}
        AnonValMutPayloadsList env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig Ω₂ env₂ placePin' (pre ++ C_i.plug v_new :: post) τs vs_l := by
    intro pre; induction pre with
    | nil =>
      intro post τs vs_l C_i hci hsym hsymB; simp only [List.nil_append] at hsym hsymB ⊢
      cases τs with
      | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
      | cons τ τs =>
        rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
        refine BI.sep_mono (hci τ (vs_l.headD .unit)) ?_
        clear hci; generalize vs_l.tail = vs_t
        induction post generalizing τs vs_t with
        | nil => cases τs <;> rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
        | cons g gs ihg =>
          cases τs with
          | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
          | cons t ts =>
            rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
            exact BI.sep_mono
              (AnonValMutPayloads_transport_pin env ctx bridge L γt U opaqueAdts sglobSig placePin placePin' g t (vs_t.headD .unit) hpins hsr
                (fun w τ_in a_in hws => hev w τ_in a_in fun s hs => hsym g (.head _) s (hws s hs))
                (fun s τ₀ hs => hvals_sym_bwd g s τ₀ hs (hsym g (.head _) s hs))
                (fun σ₀ τ_b a_b hb => hvals_symB_bwd σ₀ τ_b a_b (hsymB g (.head _) σ₀ τ_b hb)))
              (ihg (fun z hz => hsym z (.tail _ hz)) (fun z hz => hsymB z (.tail _ hz)) ts vs_t.tail)
    | cons f pre ihp =>
      intro post τs vs_l C_i hci hsym hsymB; simp only [List.cons_append] at hsym hsymB ⊢
      cases τs with
      | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
      | cons τ τs =>
        rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
        exact BI.sep_mono
          (AnonValMutPayloads_transport_pin env ctx bridge L γt U opaqueAdts sglobSig placePin placePin' f τ (vs_l.headD .unit) hpins hsr
            (fun w τ_in a_in hws => hev w τ_in a_in fun s hs => hsym f (.head _) s (hws s hs))
            (fun s τ₀ hs => hvals_sym_bwd f s τ₀ hs (hsym f (.head _) s hs))
            (fun σ₀ τ_b a_b hb => hvals_symB_bwd σ₀ τ_b a_b (hsymB f (.head _) σ₀ τ_b hb)))
          (ihp post τs vs_l.tail C_i hci (fun g hg => hsym g (.tail _ hg)) (fun g hg => hsymB g (.tail _ hg)))
  intro C; induction C generalizing v_llbc with
  | hole =>
    intro τ _ _ _; simp only [SymValCtx.plug]; iintro _
    iapply AnonValMutPayloads_intro_of_leaf env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig Ω₂ env₂ placePin' v_llbc hnew_leaf τ
  | borrowMut _ _ _ => intro _ hnb; simp [SymValCtx.insideBorrowMut] at hnb
  | loanShr _ _ _ =>
    intro τ _ _ _; simp only [SymValCtx.plug]
    iintro _
    iapply AnonValMutPayloads_intro_of_leaf env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig Ω₂ env₂ placePin' v_llbc
      ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
       (fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩ τ
  | box C_i ih =>
    intro τ hnb hsym hsymB; simp only [SymValCtx.plug]
    induction τ with
    | pattern b _ ihτ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact ihτ
    | box τ_in =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact ih (match v_llbc with | .box _ v' => v' | _ => .unit) τ_in (by simpa [SymValCtx.insideBorrowMut] using hnb)
        (fun s hs => hsym s (by simpa [SymValCtx.plug, SymVal.containsSym] using hs))
        (fun σ₀ τ_b hb => hsymB σ₀ τ_b (.box hb))
    | ref _ _ rk => cases rk <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | tuple pre C_i post ih =>
    intro τ hnb hsym hsymB; simp only [SymValCtx.plug]
    have hmid : ∀ s, (C_i.plug v_old).containsSym s = true → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true := fun s hs =>
      hsym s (by simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, List.mem_append_right _ (.head _), hs⟩)
    have hmidB : ∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b (C_i.plug v_old) → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSymB σ₀ = true := fun σ₀ τ_b hb =>
      hsymB σ₀ τ_b (.tuple (List.mem_append_right _ (.head _)) hb)
    have hpp : ∀ f ∈ pre ++ post, ∀ s, f.containsSym s = true → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true := fun f hf s hs =>
      hsym s (by
        simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        rcases List.mem_append.mp hf with hp | hpo
        · exact ⟨f, List.mem_append_left _ hp, hs⟩
        · exact ⟨f, List.mem_append_right _ (.tail _ hpo), hs⟩)
    have hppB : ∀ f ∈ pre ++ post, ∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b f → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSymB σ₀ = true := fun f hf σ₀ τ_b hb =>
      hsymB σ₀ τ_b ((List.mem_append.mp hf).elim (fun hp => .tuple (List.mem_append_left _ hp) hb) (fun hpo => .tuple (List.mem_append_right _ (.tail _ hpo)) hb))
    induction τ with
    | pattern b _ ihτ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact ihτ
    | tuple τs =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact hlist_plug pre post τs _ C_i (fun τ' vl' => ih vl' τ' (by simpa [SymValCtx.insideBorrowMut] using hnb) hmid hmidB) hpp hppB
    | adt id rs ts cs trs =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
      cases structFieldSymTys? krate id rs ts cs trs with
      | none => exact .rfl
      | some fTys =>
        exact hlist_plug pre post fTys _ C_i (fun τ' vl' => ih vl' τ' (by simpa [SymValCtx.insideBorrowMut] using hnb) hmid hmidB) hpp hppB
    | ref _ _ rk => cases rk <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | variant tid vid disc pre C_i post ih =>
    intro τ hnb hsym hsymB; simp only [SymValCtx.plug]
    have hmid : ∀ s, (C_i.plug v_old).containsSym s = true → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true := fun s hs =>
      hsym s (by simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, List.mem_append_right _ (.head _), hs⟩)
    have hmidB : ∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b (C_i.plug v_old) → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSymB σ₀ = true := fun σ₀ τ_b hb =>
      hsymB σ₀ τ_b (.variant (List.mem_append_right _ (.head _)) hb)
    have hpp : ∀ f ∈ pre ++ post, ∀ s, f.containsSym s = true → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true := fun f hf s hs =>
      hsym s (by
        simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        rcases List.mem_append.mp hf with hp | hpo
        · exact ⟨f, List.mem_append_left _ hp, hs⟩
        · exact ⟨f, List.mem_append_right _ (.tail _ hpo), hs⟩)
    have hppB : ∀ f ∈ pre ++ post, ∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b f → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSymB σ₀ = true := fun f hf σ₀ τ_b hb =>
      hsymB σ₀ τ_b ((List.mem_append.mp hf).elim (fun hp => .variant (List.mem_append_left _ hp) hb) (fun hpo => .variant (List.mem_append_right _ (.tail _ hpo)) hb))
    induction τ with
    | pattern b _ ihτ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact ihτ
    | adt id rs ts cs trs =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
      split
      · cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
        | none => exact .rfl
        | some vTys =>
          exact hlist_plug pre post vTys _ C_i (fun τ' vl' => ih vl' τ' (by simpa [SymValCtx.insideBorrowMut] using hnb) hmid hmidB) hpp hppB
      · exact .rfl
    | ref _ _ rk => cases rk <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | array et pre C_i post ih | slice et pre C_i post ih =>
    intro τ hnb hsym hsymB; simp only [SymValCtx.plug]
    have hmid : ∀ s, (C_i.plug v_old).containsSym s = true → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true := fun s hs =>
      hsym s (by simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, List.mem_append_right _ (.head _), hs⟩)
    have hmidB : ∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b (C_i.plug v_old) → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSymB σ₀ = true := fun σ₀ τ_b hb => by
      first
      | exact hsymB σ₀ τ_b (.array (List.mem_append_right _ (.head _)) hb)
      | exact hsymB σ₀ τ_b (.slice (List.mem_append_right _ (.head _)) hb)
    have hpp : ∀ f ∈ pre ++ post, ∀ s, f.containsSym s = true → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true := fun f hf s hs =>
      hsym s (by
        simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        rcases List.mem_append.mp hf with hp | hpo
        · exact ⟨f, List.mem_append_left _ hp, hs⟩
        · exact ⟨f, List.mem_append_right _ (.tail _ hpo), hs⟩)
    have hppB : ∀ f ∈ pre ++ post, ∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b f → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSymB σ₀ = true := fun f hf σ₀ τ_b hb => by
      rcases List.mem_append.mp hf with hp | hpo
      · first | exact hsymB σ₀ τ_b (.array (List.mem_append_left _ hp) hb) | exact hsymB σ₀ τ_b (.slice (List.mem_append_left _ hp) hb)
      · first | exact hsymB σ₀ τ_b (.array (List.mem_append_right _ (.tail _ hpo)) hb) | exact hsymB σ₀ τ_b (.slice (List.mem_append_right _ (.tail _ hpo)) hb)
    have hlen_map : ∀ elemTy : SymTy,
        ((pre ++ C_i.plug v_old :: post).map fun _ => elemTy) = ((pre ++ C_i.plug v_new :: post).map fun _ => elemTy) := by
      intro elemTy; simp [List.map_const']
    induction τ with
    | pattern b _ ihτ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact ihτ
    | array elemTy _ | slice elemTy =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
      rw [hlen_map elemTy]
      exact hlist_plug pre post _ _ C_i (fun τ' vl' => ih vl' τ' (by simpa [SymValCtx.insideBorrowMut] using hnb) hmid hmidB) hpp hppB
    | ref _ _ rk => cases rk <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
/-- Whole-state `AnonMutPayloads` transport across `Ω₁ → Ω₂` (`Ω₂.anons = Ω₁.anons`, e.g. `.localHole` write or `pushAbsList`). -/
theorem AnonMutPayloads_transport_same_anons
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin placePin' : BackSlotKey → List MrPlace)
    {Ω₁ Ω₂ : SymState} {env₁ env₂ : SymExecEnv ctx}
    (anonApp? : LLBC.Unnamed → Option TyApp) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (han_eq : Ω₂.anons = Ω₁.anons)
    (hpins : ∀ ℓ w τ_in, NestedInnerAddrPins (GF := GF) krate L env₁.innerOrigin placePin ℓ (fun _ => 0) w τ_in ⊢@{IProp GF}
      NestedInnerAddrPins (GF := GF) krate L env₂.innerOrigin placePin' ℓ (fun _ => 0) w τ_in)
    (hsr : ∀ ℓ τ a, slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a)
    (hev : ∀ w τ_in (a_in : ctx.carrier τ_in),
      (∀ s, w.containsSym s = true → ∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env₁.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env₂.vals w τ_in a_in)
    (hvals_sym_bwd : ∀ s τ₀, (∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true) →
      env₂.vals s τ₀ = env₁.vals s τ₀)
    (hvals_symB_bwd : ∀ σ₀ τ_b a_b,
      (∃ u₀ v₀, Ω₁.getAnon? u₀ = some v₀ ∧ symValContainsSymBTy σ₀ τ_b v₀) →
      env₂.vals σ₀ τ_b = some a_b → env₁.vals σ₀ τ_b = some a_b) :
    AnonMutPayloads env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig anonTy? placePin Ω₁ env₁ anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig anonTy? placePin' Ω₂ env₂ anonApp? llbcAnon := by
  unfold AnonMutPayloads; rw [han_eq]
  apply BigSepL.bigSepL_mono; intro _ ⟨u, v⟩ hmem
  have hu := (Ω₁.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
  unfold AnonMutSlot; cases anonTy? u <;> cases anonApp? u <;> try exact .rfl
  exact AnonValMutPayloads_transport_pin env ctx bridge L γt U opaqueAdts sglobSig placePin placePin' v _ (llbcAnon u) hpins hsr
    (fun w τ_in a_in hws => hev w τ_in a_in fun s hs => ⟨u, v, hu, hws s hs⟩)
    (fun s τ₀ hs => hvals_sym_bwd s τ₀ ⟨u, v, hu, hs⟩)
    (fun σ₀ τ_b a_b hb => hvals_symB_bwd σ₀ τ_b a_b ⟨u, v, hu, hb⟩)
/-- Whole-state `AnonMutPayloads` extraction at `u` (`Ω.getAnon? u = some v`), yielding `AnonMutSlot` at `u` and `AnonMutPayloads` on `(Ω.eraseAnon u).pushAbsList As` along `placePin → placePin'`. -/
theorem AnonMutPayloads_extract_and_push
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin placePin' : BackSlotKey → List MrPlace)
    (Ω : SymState) {Ω₂ : SymState} {env₁ env₂ : SymExecEnv ctx}
    (anonApp? : LLBC.Unnamed → Option TyApp) (llbcAnon : LLBC.Unnamed → LLBCVal)
    {u : LLBC.Unnamed} {v : SymVal} (hu : Ω.getAnon? u = some v)
    (han_er : Ω₂.anons = (Ω.eraseAnon u).anons)
    (hpins : ∀ ℓ w τ_in, NestedInnerAddrPins (GF := GF) krate L env₁.innerOrigin placePin ℓ (fun _ => 0) w τ_in ⊢@{IProp GF}
      NestedInnerAddrPins (GF := GF) krate L env₂.innerOrigin placePin' ℓ (fun _ => 0) w τ_in)
    (hsr : ∀ ℓ τ a, slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a)
    (hev : ∀ w τ_in (a_in : ctx.carrier τ_in),
      (∀ s, w.containsSym s = true → ∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env₁.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env₂.vals w τ_in a_in)
    (hvals_sym_bwd : ∀ s τ₀, (∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true) →
      env₂.vals s τ₀ = env₁.vals s τ₀)
    (hvals_symB_bwd : ∀ σ₀ τ_b a_b,
      (∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ symValContainsSymBTy σ₀ τ_b v₀) →
      env₂.vals σ₀ τ_b = some a_b → env₁.vals σ₀ τ_b = some a_b) :
    AnonMutPayloads env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig anonTy? placePin Ω env₁ anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutSlot env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig anonTy? placePin Ω env₁ anonApp? u v (llbcAnon u) ∗
      AnonMutPayloads env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig anonTy? placePin' Ω₂ env₂ anonApp? llbcAnon := by
  unfold AnonMutPayloads; rw [han_er]
  have hperm := toAbs_extTreeMap_erase_cons_perm Ω.anons hu
  refine (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).1.trans ?_
  refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans ?_
  refine BI.sep_mono .rfl (BigSepL.bigSepL_mono fun {_} {p} hm => ?_)
  rcases p with ⟨u', w'⟩
  have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
  simp only [Std.ExtTreeMap.getElem?_erase] at hm'
  by_cases huu : u' = u
  · subst huu; simp at hm'
  · have hu' : Ω.getAnon? u' = some w' := by simpa [SymState.getAnon?, Ne.symm huu] using hm'
    unfold AnonMutSlot; cases anonTy? u' <;> cases anonApp? u' <;> try exact .rfl
    exact AnonValMutPayloads_transport_pin env ctx bridge L γt U opaqueAdts sglobSig placePin placePin' w' _ (llbcAnon u') hpins hsr
      (fun w τ_in a_in hws => hev w τ_in a_in fun s hs => ⟨u', w', hu', hws s hs⟩)
      (fun s τ₀ hs => hvals_sym_bwd s τ₀ ⟨u', w', hu', hs⟩)
      (fun σ₀ τ_b a_b hb => hvals_symB_bwd σ₀ τ_b a_b ⟨u', w', hu', hb⟩)
end SharedHelpers
/-! ### Generalized `valToSym` Context-Plug Helpers (`.borrowMut`, `.loanShr`, `DropGlue`) -/
section ValToSymPlugHelpers
variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
private theorem ovsCtxPreserves_box {C : SymValCtx} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc}
    (h : OvsCtxPreserves (.box C) L L' Γ Γ' Γ_symB Γ_symB' S S') :
    OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S' := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨fun ℓ hl => h1 ℓ (by simpa [loansInCtx, collectInCtx] using hl),
    fun σ hs => h2 σ (by simpa [symsInCtx, collectInCtx] using hs),
    fun σ hs => h3 σ (by simpa [symBsInCtx, collectInCtx] using hs),
    fun σ e hs => h4 σ e (by simpa [symBsInCtx, collectInCtx] using hs),
    fun ℓ ho => h5 ℓ (by simpa [shrLoansInCtx, shrBorrowsInCtx, resBorrowsInCtx, collectInCtx] using ho)⟩
private theorem ovsCtxPreserves_borrowMut {ℓ₀ : LLBC.Loan} {C : SymValCtx} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc}
    (h : OvsCtxPreserves (.borrowMut ℓ₀ C) L L' Γ Γ' Γ_symB Γ_symB' S S') :
    OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S' := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨fun ℓ hl => h1 ℓ (by simp [loansInCtx, collectInCtx, hl]),
    fun σ hs => h2 σ (by simpa [symsInCtx, collectInCtx] using hs),
    fun σ hs => h3 σ (by simpa [symBsInCtx, collectInCtx] using hs),
    fun σ e hs => h4 σ e (by simpa [symBsInCtx, collectInCtx] using hs),
    fun ℓ ho => h5 ℓ (by simpa [shrLoansInCtx, shrBorrowsInCtx, resBorrowsInCtx, collectInCtx] using ho)⟩
private theorem ovsCtxPreserves_loanShr {ℓ₀ : LLBC.Loan} {C : SymValCtx} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc}
    (h : OvsCtxPreserves (.loanShr ℓ₀ C) L L' Γ Γ' Γ_symB Γ_symB' S S') :
    OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S' := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨fun ℓ hl => h1 ℓ (by simp [loansInCtx, collectInCtx, hl]),
    fun σ hs => h2 σ (by simpa [symsInCtx, collectInCtx] using hs),
    fun σ hs => h3 σ (by simpa [symBsInCtx, collectInCtx] using hs),
    fun σ e hs => h4 σ e (by simpa [symBsInCtx, collectInCtx] using hs),
    fun ℓ ho => h5 ℓ (by
      rcases ho with ha | hb | hc
      · exact Or.inl (by simp [shrLoansInCtx, collectInCtx, ha])
      · exact Or.inr (Or.inl (by simpa [shrBorrowsInCtx, collectInCtx] using hb))
      · exact Or.inr (Or.inr (by simpa [resBorrowsInCtx, collectInCtx] using hc)))⟩
private theorem ovsCtxPreserves_container {pre post : List SymVal} {C : SymValCtx}
    {L L' : LLBC.Loan → LLBC.Loan} {Γ Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc}
    {C_outer : SymValCtx}
    (houter : C_outer = .tuple pre C post ∨ (∃ a b c, C_outer = .variant a b c pre C post) ∨
      (∃ t, C_outer = .array t pre C post) ∨ (∃ t, C_outer = .slice t pre C post))
    (h : OvsCtxPreserves C_outer L L' Γ Γ' Γ_symB Γ_symB' S S') :
    OvsListCtxPreserves (pre ++ post) L L' Γ Γ' Γ_symB Γ_symB' S S' ∧
      OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S' := by
  have h_tup : OvsCtxPreserves (.tuple pre C post) L L' Γ Γ' Γ_symB Γ_symB' S S' := by
    rcases houter with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact h
    all_goals
      rcases h with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨fun ℓ hl => h1 ℓ (by simpa [loansInCtx, collectInCtx] using hl),
        fun σ hs => h2 σ (by simpa [symsInCtx, collectInCtx] using hs),
        fun σ hs => h3 σ (by simpa [symBsInCtx, collectInCtx] using hs),
        fun σ e hs => h4 σ e (by simpa [symBsInCtx, collectInCtx] using hs),
        fun ℓ ho => h5 ℓ (by simpa [shrLoansInCtx, shrBorrowsInCtx, resBorrowsInCtx, collectInCtx] using ho)⟩
  exact ⟨ovs_list_hctx_of_ctx h_tup, ovs_inner_hctx_of_list h_tup⟩
private theorem ovs_list_congr_valToSym (env : HiTypeEnv T GF Eff pc)
    {L : LLBC.Loan → LLBC.Loan} {Γ Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} (γt : LLBCThreadId)
    {F : BorShrFracMap} (pre : List SymVal) (v_old v_new : SymVal) (post : List SymVal)
    (τ_pre : List SymTy) (τ_mid : SymTy) (τ_post : List SymTy)
    (vs_pre : List LLBCVal) (v_mid : LLBCVal) (vs_post : List LLBCVal)
    (hτ : τ_pre.length = pre.length) (hv : vs_pre.length = pre.length)
    (hlist : OvsListCtxPreserves (pre ++ post) L L Γ Γ' Γ_symB Γ_symB S S)
    (hmid : OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) v_old τ_mid v_mid ⊢@{IProp GF}
      OwnValLoanFrac env L Γ' Γ_symB S γt (F.atIdx pre.length) v_new τ_mid v_mid) :
    OwnValLoanFracList env L Γ Γ_symB S γt F 0 (pre ++ v_old :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post) ⊢@{IProp GF}
      OwnValLoanFracList env L Γ' Γ_symB S γt F 0 (pre ++ v_new :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post) := by
  refine (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre v_old post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ hv).1.trans ?_
  refine .trans ?_ (ovsOwnValLoanFracList_focus_at0 env L Γ' Γ_symB S γt F pre v_new post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ hv).2
  rcases hlist with ⟨hL, hΓ, hΓB, hExt, hS⟩
  have hc := fun (xs : List SymVal) (hxs : ∀ g ∈ xs, g ∈ pre ++ post) (k₀ : Nat) (τs : List SymTy) (vs : List LLBCVal) =>
    (OwnValLoanFracList_congr_ctx env γt (L₁ := L) (L₂ := L) (Γ₁ := Γ') (Γ₂ := Γ)
      (Γ_symB₁ := Γ_symB) (Γ_symB₂ := Γ_symB) (S₁ := S) (S₂ := S) (F₁ := F) (F₂ := F) k₀ xs τs vs
      (fun g hg => hL g (hxs g hg)) (fun g hg => hΓ g (hxs g hg)) (fun g hg => hΓB g (hxs g hg))
      (fun g hg => hExt g (hxs g hg)) (fun g hg => hS g (hxs g hg)) (fun _ _ _ _ => rfl)).2
  exact BI.sep_mono hmid (BI.sep_mono (hc pre (fun g hg => List.mem_append_left _ hg) 0 τ_pre vs_pre)
    (hc post (fun g hg => List.mem_append_right _ hg) (pre.length + 1) τ_post vs_post))
private theorem ovs_not_leaf_of_container {u : SymVal}
    (h : (∃ w, u = .box w) ∨ (∃ ℓ w, u = .borrowMut ℓ w) ∨ (∃ fs, u = .tuple fs) ∨
      (∃ a b c fs, u = .variant a b c fs) ∨ (∃ et fs, u = .array et fs) ∨ (∃ et fs, u = .slice et fs)) :
    ∀ t ℓ' s sn, u ≠ .bot t ∧ u ≠ .loanMut ℓ' t ∧ u ≠ .ignored t ∧ u ≠ .sym s t ∧ u ≠ .symB s t ∧ u ≠ .loanShr ℓ' sn := by
  intro _ _ _ _; rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
/-- Generalized context-plugging `OwnValLoanFrac` transport for `valToSym` across ALL `SymValCtx` constructors, supporting both typed sub-hole properties `P` and unconstrained `.sym` alpha-renaming (`P := fun _ => True`, `[P1-3]`, `[P1-B112-5]`). -/
theorem OwnValLoanFrac_plug_valToSym_gen
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {v : SymVal} {σ : SymId} {ty : SymTy} {H_τ : HiTyRel T GF Eff pc} {a_hi : H_τ.HiTy}
    {P : SymTy → Prop}
    (hto : ∀ (F_sub : BorShrFracMap) (τ_sub : SymTy) (v_sub : LLBCVal), P τ_sub →
      OwnValLoanFrac env L Γ Γ_symB S γt F_sub v τ_sub v_sub ⊢@{IProp GF}
        OwnValLoanFrac env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F_sub (.sym σ ty) τ_sub v_sub) :
    ∀ (C : SymValCtx) (F : BorShrFracMap) (τ : SymTy) (v_llbc : LLBCVal),
      ((∀ τ_s, P τ_s) ∨ ∃ τ_expect, toAbsCtxSubTy? env.krate C τ = some τ_expect ∧ P τ_expect) →
      OvsCtxPreserves C L L Γ (Γ.insert σ H_τ a_hi) Γ_symB Γ_symB S S →
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v) τ v_llbc ⊢@{IProp GF}
        OwnValLoanFrac env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F (C.plug (.sym σ ty)) τ v_llbc
  | .hole, F, τ, v_llbc, hsub, _ => by
    rcases hsub with hall | ⟨τ_e, hs, hp⟩
    · exact hto F τ v_llbc (hall τ)
    · simp only [toAbsCtxSubTy?, Option.some.injEq] at hs; subst hs; exact hto F τ v_llbc hp
  | .box C_i, F, τ, v_llbc, hsub, hctx => by
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc (ovs_not_leaf_of_container (.inl ⟨_, rfl⟩)) τ).1.trans (.trans ?_
      (ovs_OwnValLoanFrac_stripPatterns env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F _ v_llbc (ovs_not_leaf_of_container (.inl ⟨_, rfl⟩)) τ).2)
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | box innerTy =>
      have hsub_i : (∀ τ_s, P τ_s) ∨ ∃ τ_expect, toAbsCtxSubTy? env.krate C_i innerTy = some τ_expect ∧ P τ_expect :=
        hsub.imp id fun h => by simpa [toAbsCtxSubTy?, hs] using h
      cases v_llbc with
      | box p_h inner_v =>
        exact (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v) innerTy p_h inner_v).1.trans
          ((OwnValLoanFrac_plug_valToSym_gen env L Γ Γ_symB S γt hto C_i F.atInner innerTy inner_v hsub_i (ovsCtxPreserves_box hctx)).trans
            (OwnValLoanFrac_box_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F (C_i.plug (.sym σ ty)) innerTy p_h inner_v).2)
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .borrowMut ℓ C_i, F, τ, v_llbc, hsub, hctx => by
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc (ovs_not_leaf_of_container (.inr (.inl ⟨_, _, rfl⟩))) τ).1.trans (.trans ?_
      (ovs_OwnValLoanFrac_stripPatterns env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F _ v_llbc (ovs_not_leaf_of_container (.inr (.inl ⟨_, _, rfl⟩))) τ).2)
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | ref ρ innerTy rk =>
      cases rk with
      | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | Mut =>
        have hsub_i : (∀ τ_s, P τ_s) ∨ ∃ τ_expect, toAbsCtxSubTy? env.krate C_i innerTy = some τ_expect ∧ P τ_expect :=
          hsub.imp id fun h => by simpa [toAbsCtxSubTy?, hs] using h
        have ih := fun v_in => OwnValLoanFrac_plug_valToSym_gen env L Γ Γ_symB S γt hto C_i F.atInner innerTy v_in hsub_i (ovsCtxPreserves_borrowMut hctx)
        cases huns : isUnsizedTarget env innerTy with
        | false =>
          refine (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v) ρ innerTy v_llbc huns).1.trans
            (.trans ?_ (OwnValLoanFrac_borrowMut_sized_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F ℓ (C_i.plug (.sym σ ty)) ρ innerTy v_llbc huns).2)
          iintro ⟨%v_in, %hv, Hin⟩; iexists v_in; isplitr; · ipureintro; exact hv
          iapply (ih v_in); iexact Hin
        | true =>
          cases hsem : env.resolveSem? innerTy with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [huns, ↓reduceIte, hsem]; iintro %hf; cases hf
          | some I =>
            have hunsized : I.resolvedTy.pointee.layout.isSized = false := by simpa [isUnsizedTarget, hsem] using huns
            refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v) ρ innerTy v_llbc hsem hunsized).1.trans
              (.trans ?_ (OwnValLoanFrac_borrowMut_unsized_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F ℓ (C_i.plug (.sym σ ty)) ρ innerTy v_llbc hsem hunsized).2)
            iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hin⟩
            iexists ℓ_w, p', v_in; isplitr; · ipureintro; exact hv
            isplitr; · iexact Ha
            isplitl [Hdisj]
            · icases Hdisj with (%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %⟨hm1, hm2, hm3, hlen, hm4⟩⟩)
              · ileft; ipureintro; exact heq
              · iright; iexists p_thin, N, arrMiniTy, id, off
                isplitr; · iexact Ht
                isplitr; · iexact Hpm
                ipureintro; refine ⟨hm1, hm2, hm3, ?_, hm4⟩
                cases C_i with
                | slice et pre C'' post => simp only [SymValCtx.plug, List.length_append, List.length_cons] at hlen ⊢; exact hlen
                | _ => simp [SymValCtx.plug]
            isplitl [Hpl]; · iexact Hpl
            · iapply (ih v_in); iexact Hin
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .loanShr ℓ C_i, F, τ, v_llbc, hsub, hctx => by
    have hsub_i : (∀ τ_s, P τ_s) ∨ ∃ τ_expect, toAbsCtxSubTy? env.krate C_i τ = some τ_expect ∧ P τ_expect :=
      hsub.imp id fun h => by simpa [toAbsCtxSubTy?] using h
    have ih := fun u_s => OwnValLoanFrac_plug_valToSym_gen env L Γ Γ_symB S γt hto C_i F.atInner τ u_s hsub_i (ovsCtxPreserves_loanShr hctx)
    cases hp : S.get? (L ℓ) with
    | none =>
      refine (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v) τ v_llbc hp).1.trans
        (.trans ?_ (OwnValLoanFrac_loanShr_unfolded_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F ℓ (C_i.plug (.sym σ ty)) τ v_llbc hp).2)
      iintro ⟨%u_s, %hv, Hin⟩; iexists u_s; isplitr; · ipureintro; exact hv
      iapply (ih u_s); iexact Hin
    | some e =>
      cases hos : e.ownsSnap with
      | true =>
        exact (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v) τ v_llbc hp hos).1.trans
          (OwnValLoanFrac_loanShr_pinned_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F ℓ (C_i.plug (.sym σ ty)) τ v_llbc hp hos).2
      | false =>
        exact (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v) τ v_llbc hp hos).1.trans
          ((BI.sep_mono .rfl (ih e.valLlbc)).trans
            (OwnValLoanFrac_loanShr_compound_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F ℓ (C_i.plug (.sym σ ty)) τ v_llbc hp hos).2)
  | .tuple pre C_i post, F, τ, v_llbc, hsub, hctx => by
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc (ovs_not_leaf_of_container (.inr (.inr (.inl ⟨_, rfl⟩)))) τ).1.trans (.trans ?_
      (ovs_OwnValLoanFrac_stripPatterns env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F _ v_llbc (ovs_not_leaf_of_container (.inr (.inr (.inl ⟨_, rfl⟩)))) τ).2)
    have ⟨hlist_c, hctx_i⟩ := ovsCtxPreserves_container (.inl rfl) hctx
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | tuple τs =>
      cases v_llbc with
      | tuple vs =>
        refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v :: post) τs vs).1.trans ?_
        iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
        have hn : (pre ++ C_i.plug v :: post).length = pre.length + 1 + post.length := by simp; omega
        obtain ⟨τ_pre, τ_mid, τ_post, rfl, hτp, _⟩ := ovs_list_split_append (hl1.symm.trans hn)
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
        have hsub_i : (∀ τ_s, P τ_s) ∨ ∃ τ_expect, toAbsCtxSubTy? env.krate C_i τ_mid = some τ_expect ∧ P τ_expect :=
          hsub.imp id fun h => by simpa [toAbsCtxSubTy?, hs, list_getElem?_append_mid τ_pre τ_mid τ_post hτp] using h
        iapply (OwnValLoanFrac_tuple_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F (pre ++ C_i.plug (.sym σ ty) :: post) _ _).2
        isplitr; · ipureintro; simp at hl1 hl2 ⊢; omega
        iapply (ovs_list_congr_valToSym env γt pre (C_i.plug v) (C_i.plug (.sym σ ty)) post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvp hlist_c
          (OwnValLoanFrac_plug_valToSym_gen env L Γ Γ_symB S γt hto C_i (F.atIdx pre.length) τ_mid v_mid hsub_i hctx_i))
        iexact Hlist
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | adt id rs ts cs trs =>
      cases v_llbc with
      | tuple vs =>
        cases hst : structFieldSymTys? env.krate id rs ts cs trs with
        | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hst]; iintro %hf; cases hf
        | some fTys =>
          refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v :: post) id rs ts cs trs vs hst).1.trans ?_
          iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
          have hn : (pre ++ C_i.plug v :: post).length = pre.length + 1 + post.length := by simp; omega
          obtain ⟨τ_pre, τ_mid, τ_post, rfl, hτp, _⟩ := ovs_list_split_append (hl1.symm.trans hn)
          obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
          have hsub_i : (∀ τ_s, P τ_s) ∨ ∃ τ_expect, toAbsCtxSubTy? env.krate C_i τ_mid = some τ_expect ∧ P τ_expect :=
            hsub.imp _root_.id fun h => by simpa [toAbsCtxSubTy?, hs, hst, list_getElem?_append_mid τ_pre τ_mid τ_post hτp] using h
          iapply (OwnValLoanFrac_struct_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F (pre ++ C_i.plug (.sym σ ty) :: post) id rs ts cs trs _ hst).2
          isplitr; · ipureintro; simp at hl1 hl2 ⊢; omega
          iapply (ovs_list_congr_valToSym env γt pre (C_i.plug v) (C_i.plug (.sym σ ty)) post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvp hlist_c
            (OwnValLoanFrac_plug_valToSym_gen env L Γ Γ_symB S γt hto C_i (F.atIdx pre.length) τ_mid v_mid hsub_i hctx_i))
          iexact Hlist
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .variant tid vid disc pre C_i post, F, τ, v_llbc, hsub, hctx => by
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc (ovs_not_leaf_of_container (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))))) τ).1.trans (.trans ?_
      (ovs_OwnValLoanFrac_stripPatterns env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F _ v_llbc (ovs_not_leaf_of_container (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))))) τ).2)
    have ⟨hlist_c, hctx_i⟩ := ovsCtxPreserves_container (.inr (.inl ⟨tid, vid, disc, rfl⟩)) hctx
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | adt tid' rs ts cs trs =>
      cases v_llbc with
      | variant d' vs =>
        by_cases h12 : tid = tid' ∧ disc = d'
        · rcases h12 with ⟨rfl, rfl⟩
          cases hen : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; cases hf
          | some vTys =>
            refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc (pre ++ C_i.plug v :: post) rs ts cs trs vs hen).1.trans ?_
            iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
            have hn : (pre ++ C_i.plug v :: post).length = pre.length + 1 + post.length := by simp; omega
            obtain ⟨τ_pre, τ_mid, τ_post, rfl, hτp, _⟩ := ovs_list_split_append (hl1.symm.trans hn)
            obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
            have hsub_i : (∀ τ_s, P τ_s) ∨ ∃ τ_expect, toAbsCtxSubTy? env.krate C_i τ_mid = some τ_expect ∧ P τ_expect :=
              hsub.imp id fun h => by simpa [toAbsCtxSubTy?, hs, hen, list_getElem?_append_mid τ_pre τ_mid τ_post hτp] using h
            iapply (OwnValLoanFrac_variant_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F tid vid disc (pre ++ C_i.plug (.sym σ ty) :: post) rs ts cs trs _ hen).2
            isplitr; · ipureintro; simp at hl1 hl2 ⊢; omega
            iapply (ovs_list_congr_valToSym env γt pre (C_i.plug v) (C_i.plug (.sym σ ty)) post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvp hlist_c
              (OwnValLoanFrac_plug_valToSym_gen env L Γ Γ_symB S γt hto C_i (F.atIdx pre.length) τ_mid v_mid hsub_i hctx_i))
            iexact Hlist
        · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
          have hbf : ((tid == tid') && (disc == d')) = false := Bool.eq_false_iff.mpr fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h12 h
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .array et pre C_i post, F, τ, v_llbc, hsub, hctx => by
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc (ovs_not_leaf_of_container (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))) τ).1.trans (.trans ?_
      (ovs_OwnValLoanFrac_stripPatterns env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F _ v_llbc (ovs_not_leaf_of_container (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))) τ).2)
    have ⟨hlist_c, hctx_i⟩ := ovsCtxPreserves_container (.inr (.inr (.inl ⟨et, rfl⟩))) hctx
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | array et' len =>
      have hsub_i : (∀ τ_s, P τ_s) ∨ ∃ τ_expect, toAbsCtxSubTy? env.krate C_i et' = some τ_expect ∧ P τ_expect :=
        hsub.imp id fun h => by simpa [toAbsCtxSubTy?, hs] using h
      cases v_llbc with
      | array vs =>
        refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et et' (pre ++ C_i.plug v :: post) len vs).1.trans ?_
        iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
        have hn : (pre ++ C_i.plug v :: post).length = pre.length + 1 + post.length := by simp; omega
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
        irevert Hlist; rw [hn, ovs_replicate_split et' pre.length post.length]; iintro Hlist
        iapply (OwnValLoanFrac_array_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F et et' (pre ++ C_i.plug (.sym σ ty) :: post) len _).2
        have hn' : (pre ++ C_i.plug (.sym σ ty) :: post).length = pre.length + 1 + post.length := by simp; omega
        isplitr; · ipureintro; simp at hl1 hl2 ⊢; omega
        rw [hn', ovs_replicate_split et' pre.length post.length]
        iapply (ovs_list_congr_valToSym env γt pre (C_i.plug v) (C_i.plug (.sym σ ty)) post _ et' _ vs_pre v_mid vs_post (by simp) hvp hlist_c
          (OwnValLoanFrac_plug_valToSym_gen env L Γ Γ_symB S γt hto C_i (F.atIdx pre.length) et' v_mid hsub_i hctx_i))
        iexact Hlist
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .slice et pre C_i post, F, τ, v_llbc, hsub, hctx => by
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc (ovs_not_leaf_of_container (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))))) τ).1.trans (.trans ?_
      (ovs_OwnValLoanFrac_stripPatterns env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F _ v_llbc (ovs_not_leaf_of_container (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))))) τ).2)
    have ⟨hlist_c, hctx_i⟩ := ovsCtxPreserves_container (.inr (.inr (.inr ⟨et, rfl⟩))) hctx
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | slice et' =>
      have hsub_i : (∀ τ_s, P τ_s) ∨ ∃ τ_expect, toAbsCtxSubTy? env.krate C_i et' = some τ_expect ∧ P τ_expect :=
        hsub.imp id fun h => by simpa [toAbsCtxSubTy?, hs] using h
      cases v_llbc with
      | slice vs =>
        refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et et' (pre ++ C_i.plug v :: post) vs).1.trans ?_
        iintro ⟨%hl2, Hlist⟩
        have hn : (pre ++ C_i.plug v :: post).length = pre.length + 1 + post.length := by simp; omega
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
        irevert Hlist; rw [hn, ovs_replicate_split et' pre.length post.length]; iintro Hlist
        iapply (OwnValLoanFrac_slice_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F et et' (pre ++ C_i.plug (.sym σ ty) :: post) _).2
        have hn' : (pre ++ C_i.plug (.sym σ ty) :: post).length = pre.length + 1 + post.length := by simp; omega
        isplitr; · ipureintro; simp at hl2 ⊢; omega
        rw [hn', ovs_replicate_split et' pre.length post.length]
        iapply (ovs_list_congr_valToSym env γt pre (C_i.plug v) (C_i.plug (.sym σ ty)) post _ et' _ vs_pre v_mid vs_post (by simp) hvp hlist_c
          (OwnValLoanFrac_plug_valToSym_gen env L Γ Γ_symB S γt hto C_i (F.atIdx pre.length) et' v_mid hsub_i hctx_i))
        iexact Hlist
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | array et' len =>
      have hsub_i : (∀ τ_s, P τ_s) ∨ ∃ τ_expect, toAbsCtxSubTy? env.krate C_i et' = some τ_expect ∧ P τ_expect :=
        hsub.imp id fun h => by simpa [toAbsCtxSubTy?, hs] using h
      cases v_llbc with
      | array vs =>
        refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F et et' (pre ++ C_i.plug v :: post) len vs).1.trans ?_
        iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
        have hn : (pre ++ C_i.plug v :: post).length = pre.length + 1 + post.length := by simp; omega
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
        irevert Hlist; rw [hn, ovs_replicate_split et' pre.length post.length]; iintro Hlist
        iapply (OwnValLoanFrac_slice_at_array_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F et et' (pre ++ C_i.plug (.sym σ ty) :: post) len _).2
        have hn' : (pre ++ C_i.plug (.sym σ ty) :: post).length = pre.length + 1 + post.length := by simp; omega
        isplitr; · ipureintro; simp at hl1 hl2 ⊢; omega
        rw [hn', ovs_replicate_split et' pre.length post.length]
        iapply (ovs_list_congr_valToSym env γt pre (C_i.plug v) (C_i.plug (.sym σ ty)) post _ et' _ vs_pre v_mid vs_post (by simp) hvp hlist_c
          (OwnValLoanFrac_plug_valToSym_gen env L Γ Γ_symB S γt hto C_i (F.atIdx pre.length) et' v_mid hsub_i hctx_i))
        iexact Hlist
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
theorem OwnValLoanFrac_plug_valToSym
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {v : SymVal} {σ : SymId} {ty : SymTy} {H_τ : HiTyRel T GF Eff pc} {a_hi : H_τ.HiTy}
    (hto : ∀ (F_sub : BorShrFracMap) (τ_sub : SymTy) (v_sub : LLBCVal),
      ty.eqUpToErasedRegions τ_sub = true →
      ∃ _hres_sub : env.resolve? τ_sub = some H_τ,
        OwnValLoanFrac env L Γ Γ_symB S γt F_sub v τ_sub v_sub ⊢@{IProp GF} H_τ.ownRel γt a_hi v_sub)
    (C : SymValCtx) (F : BorShrFracMap) (τ : SymTy) (v_llbc : LLBCVal)
    (hsub : ∃ τ_expect, toAbsCtxSubTy? env.krate C τ = some τ_expect ∧ ty.eqUpToErasedRegions τ_expect = true)
    (hctx : OvsCtxPreserves C L L Γ (Γ.insert σ H_τ a_hi) Γ_symB Γ_symB S S) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v) τ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F (C.plug (.sym σ ty)) τ v_llbc :=
  OwnValLoanFrac_plug_valToSym_gen env L Γ Γ_symB S γt (P := fun τ_s => ty.eqUpToErasedRegions τ_s = true)
    (fun F_sub τ_sub v_sub heq => let ⟨hres_sub, hrel⟩ := hto F_sub τ_sub v_sub heq
      OwnValLoanFrac_valToSym env L Γ Γ_symB S γt F_sub F_sub v σ ty τ_sub v_sub a_hi hres_sub hrel)
    C F τ v_llbc (Or.inr hsub) hctx
private theorem ovs_list_congr_valToSym_exist (env : HiTypeEnv T GF Eff pc)
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {H_τ : HiTyRel T GF Eff pc} {P : H_τ.HiTy → Prop} {σ : SymId}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} (γt : LLBCThreadId)
    {F : BorShrFracMap} (pre : List SymVal) (v_old v_new : SymVal) (post : List SymVal)
    (τ_pre : List SymTy) (τ_mid : SymTy) (τ_post : List SymTy)
    (vs_pre : List LLBCVal) (v_mid : LLBCVal) (vs_post : List LLBCVal)
    (hτ : τ_pre.length = pre.length) (hv : vs_pre.length = pre.length)
    (hlist : ∀ a_hi : H_τ.HiTy, OvsListCtxPreserves (pre ++ post) L L Γ (Γ.insert σ H_τ a_hi) Γ_symB Γ_symB S S)
    (hmid : OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) v_old τ_mid v_mid ⊢@{IProp GF}
      ∃ a_hi : H_τ.HiTy, ⌜P a_hi⌝ ∗
        OwnValLoanFrac env L (Γ.insert σ H_τ a_hi) Γ_symB S γt (F.atIdx pre.length) v_new τ_mid v_mid) :
    OwnValLoanFracList env L Γ Γ_symB S γt F 0 (pre ++ v_old :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post) ⊢@{IProp GF}
      ∃ a_hi : H_τ.HiTy, ⌜P a_hi⌝ ∗
        OwnValLoanFracList env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F 0 (pre ++ v_new :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post) := by
  refine (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre v_old post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ hv).1.trans ?_
  iintro ⟨Hmid, Hpre, Hpost⟩
  icases hmid $$ Hmid with ⟨%a_hi, %hP, Hmid'⟩
  rcases hlist a_hi with ⟨hL, hΓ, hΓB, hExt, hS⟩
  have hc := fun (xs : List SymVal) (hxs : ∀ g ∈ xs, g ∈ pre ++ post) (k₀ : Nat) (τs : List SymTy) (vs : List LLBCVal) =>
    (OwnValLoanFracList_congr_ctx env γt (L₁ := L) (L₂ := L) (Γ₁ := Γ.insert σ H_τ a_hi) (Γ₂ := Γ)
      (Γ_symB₁ := Γ_symB) (Γ_symB₂ := Γ_symB) (S₁ := S) (S₂ := S) (F₁ := F) (F₂ := F) k₀ xs τs vs
      (fun g hg => hL g (hxs g hg)) (fun g hg => hΓ g (hxs g hg)) (fun g hg => hΓB g (hxs g hg))
      (fun g hg => hExt g (hxs g hg)) (fun g hg => hS g (hxs g hg)) (fun _ _ _ _ => rfl)).2
  iexists a_hi; isplitr; · ipureintro; exact hP
  iapply (ovsOwnValLoanFracList_focus_at0 env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F pre v_new post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ hv).2
  isplitl [Hmid']; · iexact Hmid'
  isplitl [Hpre]
  · iapply (hc pre (fun g hg => List.mem_append_left _ hg) 0 τ_pre vs_pre); iexact Hpre
  · iapply (hc post (fun g hg => List.mem_append_right _ hg) (pre.length + 1) τ_post vs_post); iexact Hpost
/-- Existential-`a_hi` context-plugging `OwnValLoanFrac` transport for `valToSym` when `C.insideLoanShr = false` (`[P1-3]`, covering `.rawPtr` provenance, `.pattern`, and sized/unsized `.borrowMut`). -/
theorem OwnValLoanFrac_plug_valToSym_exist
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {v : SymVal} {σ : SymId} {ty : SymTy}
    {H_τ : HiTyRel T GF Eff pc} {P : H_τ.HiTy → Prop}
    (hto : ∀ (F_sub : BorShrFracMap) (τ_sub : SymTy) (v_sub : LLBCVal),
      ty.eqUpToErasedRegions τ_sub = true →
      ∃ _hres_sub : env.resolve? τ_sub = some H_τ,
        OwnValLoanFrac env L Γ Γ_symB S γt F_sub v τ_sub v_sub ⊢@{IProp GF}
          ∃ a_hi : H_τ.HiTy, ⌜P a_hi⌝ ∗ H_τ.ownRel γt a_hi v_sub) :
    ∀ (C : SymValCtx) (F : BorShrFracMap) (τ : SymTy) (v_llbc : LLBCVal),
      C.insideLoanShr = false →
      (∃ τ_expect, toAbsCtxSubTy? env.krate C τ = some τ_expect ∧ ty.eqUpToErasedRegions τ_expect = true) →
      (∀ a_hi : H_τ.HiTy, OvsCtxPreserves C L L Γ (Γ.insert σ H_τ a_hi) Γ_symB Γ_symB S S) →
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v) τ v_llbc ⊢@{IProp GF}
        ∃ a_hi : H_τ.HiTy, ⌜P a_hi⌝ ∗
          OwnValLoanFrac env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F (C.plug (.sym σ ty)) τ v_llbc
  | .hole, F, τ, v_llbc, _, hsub, _ => by
    rcases hsub with ⟨τ_e, hs, heq⟩; simp only [toAbsCtxSubTy?, Option.some.injEq] at hs; subst hs
    obtain ⟨hres_sub, hrel⟩ := hto F τ v_llbc heq
    refine hrel.trans ?_
    iintro ⟨%a_hi, %hP, Hown⟩
    iexists a_hi; isplitr; · ipureintro; exact hP
    dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; rw [hres_sub]
    iexists a_hi; isplitr; · ipureintro; exact SymValTypedEnv.binds_insert_self Γ σ H_τ a_hi
    iexact Hown
  | .loanShr _ _, _, _, _, hns, _, _ => by simp [SymValCtx.insideLoanShr] at hns
  | .box C_i, F, τ, v_llbc, hns, hsub, hctx => by
    have hnot₁ := ovs_not_leaf_of_container (u := .box (C_i.plug v)) (.inl ⟨_, rfl⟩)
    have hnot₂ := ovs_not_leaf_of_container (u := .box (C_i.plug (.sym σ ty))) (.inl ⟨_, rfl⟩)
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc hnot₁ τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | box innerTy =>
      have hsub_i : ∃ τ_expect, toAbsCtxSubTy? env.krate C_i innerTy = some τ_expect ∧ ty.eqUpToErasedRegions τ_expect = true := by
        simpa [toAbsCtxSubTy?, hs] using hsub
      cases v_llbc with
      | box p_h inner_v =>
        refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v) innerTy p_h inner_v).1.trans ?_
        iintro Hin
        icases (OwnValLoanFrac_plug_valToSym_exist env L Γ Γ_symB S γt hto C_i F.atInner innerTy inner_v
          (by simpa [SymValCtx.insideLoanShr] using hns) hsub_i (fun a_hi => ovsCtxPreserves_box (hctx a_hi))) $$ Hin with
          ⟨%a_hi, %hP, Hin'⟩
        iexists a_hi; isplitr; · ipureintro; exact hP
        dsimp only [SymValCtx.plug]
        iapply (ovs_OwnValLoanFrac_stripPatterns env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F _ (.box p_h inner_v) hnot₂ τ).2
        rw [hs]
        iapply (OwnValLoanFrac_box_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F (C_i.plug (.sym σ ty)) innerTy p_h inner_v).2
        iexact Hin'
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .borrowMut ℓ C_i, F, τ, v_llbc, hns, hsub, hctx => by
    have hnot₁ := ovs_not_leaf_of_container (u := .borrowMut ℓ (C_i.plug v)) (.inr (.inl ⟨_, _, rfl⟩))
    have hnot₂ := ovs_not_leaf_of_container (u := .borrowMut ℓ (C_i.plug (.sym σ ty))) (.inr (.inl ⟨_, _, rfl⟩))
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc hnot₁ τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | ref ρ innerTy rk =>
      cases rk with
      | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | Mut =>
        have hsub_i : ∃ τ_expect, toAbsCtxSubTy? env.krate C_i innerTy = some τ_expect ∧ ty.eqUpToErasedRegions τ_expect = true := by
          simpa [toAbsCtxSubTy?, hs] using hsub
        have ih := fun v_in => OwnValLoanFrac_plug_valToSym_exist env L Γ Γ_symB S γt hto C_i F.atInner innerTy v_in
          (by simpa [SymValCtx.insideLoanShr] using hns) hsub_i (fun a_hi => ovsCtxPreserves_borrowMut (hctx a_hi))
        cases huns : isUnsizedTarget env innerTy with
        | false =>
          refine (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v) ρ innerTy v_llbc huns).1.trans ?_
          iintro ⟨%v_in, %hv, Hin⟩
          icases (ih v_in) $$ Hin with ⟨%a_hi, %hP, Hin'⟩
          iexists a_hi; isplitr; · ipureintro; exact hP
          dsimp only [SymValCtx.plug]
          iapply (ovs_OwnValLoanFrac_stripPatterns env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F _ v_llbc hnot₂ τ).2
          rw [hs]
          iapply (OwnValLoanFrac_borrowMut_sized_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F ℓ (C_i.plug (.sym σ ty)) ρ innerTy v_llbc huns).2
          iexists v_in; isplitr; · ipureintro; exact hv
          iexact Hin'
        | true =>
          cases hsem : env.resolveSem? innerTy with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [huns, ↓reduceIte, hsem]; iintro %hf; cases hf
          | some I =>
            have hunsized : I.resolvedTy.pointee.layout.isSized = false := by simpa [isUnsizedTarget, hsem] using huns
            refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v) ρ innerTy v_llbc hsem hunsized).1.trans ?_
            iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hin⟩
            icases (ih v_in) $$ Hin with ⟨%a_hi, %hP, Hin'⟩
            iexists a_hi; isplitr; · ipureintro; exact hP
            dsimp only [SymValCtx.plug]
            iapply (ovs_OwnValLoanFrac_stripPatterns env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F _ v_llbc hnot₂ τ).2
            rw [hs]
            iapply (OwnValLoanFrac_borrowMut_unsized_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F ℓ (C_i.plug (.sym σ ty)) ρ innerTy v_llbc hsem hunsized).2
            iexists ℓ_w, p', v_in; isplitr; · ipureintro; exact hv
            isplitr; · iexact Ha
            isplitl [Hdisj]
            · icases Hdisj with (%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %⟨hm1, hm2, hm3, hlen, hm4⟩⟩)
              · ileft; ipureintro; exact heq
              · iright; iexists p_thin, N, arrMiniTy, id, off
                isplitr; · iexact Ht
                isplitr; · iexact Hpm
                ipureintro; refine ⟨hm1, hm2, hm3, ?_, hm4⟩
                cases C_i with
                | slice et pre C'' post => simp only [SymValCtx.plug, List.length_append, List.length_cons] at hlen ⊢; exact hlen
                | _ => simp [SymValCtx.plug]
            isplitl [Hpl]; · iexact Hpl
            · iexact Hin'
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .tuple pre C_i post, F, τ, v_llbc, hns, hsub, hctx => by
    have hnot₁ := ovs_not_leaf_of_container (u := .tuple (pre ++ C_i.plug v :: post)) (.inr (.inr (.inl ⟨_, rfl⟩)))
    have hnot₂ := ovs_not_leaf_of_container (u := .tuple (pre ++ C_i.plug (.sym σ ty) :: post)) (.inr (.inr (.inl ⟨_, rfl⟩)))
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc hnot₁ τ).1.trans ?_
    have hlist_c := fun a_hi => (ovsCtxPreserves_container (.inl rfl) (hctx a_hi)).1
    have hctx_i := fun a_hi => (ovsCtxPreserves_container (.inl rfl) (hctx a_hi)).2
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | tuple τs =>
      cases v_llbc with
      | tuple vs =>
        refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v :: post) τs vs).1.trans ?_
        iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
        have hn : (pre ++ C_i.plug v :: post).length = pre.length + 1 + post.length := by simp; omega
        obtain ⟨τ_pre, τ_mid, τ_post, rfl, hτp, _⟩ := ovs_list_split_append (hl1.symm.trans hn)
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
        have hsub_i : ∃ τ_expect, toAbsCtxSubTy? env.krate C_i τ_mid = some τ_expect ∧ ty.eqUpToErasedRegions τ_expect = true := by
          simpa [toAbsCtxSubTy?, hs, list_getElem?_append_mid τ_pre τ_mid τ_post hτp] using hsub
        icases (ovs_list_congr_valToSym_exist env γt pre (C_i.plug v) (C_i.plug (.sym σ ty)) post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvp hlist_c
          (OwnValLoanFrac_plug_valToSym_exist env L Γ Γ_symB S γt hto C_i (F.atIdx pre.length) τ_mid v_mid hns_i hsub_i hctx_i)) $$ Hlist with ⟨%a_hi, %hP, Hlist'⟩
        iexists a_hi; isplitr; · ipureintro; exact hP
        dsimp only [SymValCtx.plug]
        iapply (ovs_OwnValLoanFrac_stripPatterns env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F _ _ hnot₂ τ).2; rw [hs]
        iapply (OwnValLoanFrac_tuple_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F (pre ++ C_i.plug (.sym σ ty) :: post) _ _).2
        isplitr; · ipureintro; simp at hl1 hl2 ⊢; omega
        iexact Hlist'
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | adt id rs ts cs trs =>
      cases v_llbc with
      | tuple vs =>
        cases hst : structFieldSymTys? env.krate id rs ts cs trs with
        | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hst]; iintro %hf; cases hf
        | some fTys =>
          refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v :: post) id rs ts cs trs vs hst).1.trans ?_
          iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
          have hn : (pre ++ C_i.plug v :: post).length = pre.length + 1 + post.length := by simp; omega
          obtain ⟨τ_pre, τ_mid, τ_post, rfl, hτp, _⟩ := ovs_list_split_append (hl1.symm.trans hn)
          obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
          have hsub_i : ∃ τ_expect, toAbsCtxSubTy? env.krate C_i τ_mid = some τ_expect ∧ ty.eqUpToErasedRegions τ_expect = true := by
            simpa [toAbsCtxSubTy?, hs, hst, list_getElem?_append_mid τ_pre τ_mid τ_post hτp] using hsub
          icases (ovs_list_congr_valToSym_exist env γt pre (C_i.plug v) (C_i.plug (.sym σ ty)) post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvp hlist_c
            (OwnValLoanFrac_plug_valToSym_exist env L Γ Γ_symB S γt hto C_i (F.atIdx pre.length) τ_mid v_mid hns_i hsub_i hctx_i)) $$ Hlist with ⟨%a_hi, %hP, Hlist'⟩
          iexists a_hi; isplitr; · ipureintro; exact hP
          dsimp only [SymValCtx.plug]
          iapply (ovs_OwnValLoanFrac_stripPatterns env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F _ _ hnot₂ τ).2; rw [hs]
          iapply (OwnValLoanFrac_struct_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F (pre ++ C_i.plug (.sym σ ty) :: post) id rs ts cs trs _ hst).2
          isplitr; · ipureintro; simp at hl1 hl2 ⊢; omega
          iexact Hlist'
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .variant tid vid disc pre C_i post, F, τ, v_llbc, hns, hsub, hctx => by
    have hnot₁ := ovs_not_leaf_of_container (u := .variant tid vid disc (pre ++ C_i.plug v :: post)) (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))))
    have hnot₂ := ovs_not_leaf_of_container (u := .variant tid vid disc (pre ++ C_i.plug (.sym σ ty) :: post)) (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))))
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc hnot₁ τ).1.trans ?_
    have hlist_c := fun a_hi => (ovsCtxPreserves_container (.inr (.inl ⟨tid, vid, disc, rfl⟩)) (hctx a_hi)).1
    have hctx_i := fun a_hi => (ovsCtxPreserves_container (.inr (.inl ⟨tid, vid, disc, rfl⟩)) (hctx a_hi)).2
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | adt tid' rs ts cs trs =>
      cases v_llbc with
      | variant d' vs =>
        by_cases h12 : tid = tid' ∧ disc = d'
        · rcases h12 with ⟨rfl, rfl⟩
          cases hen : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; cases hf
          | some vTys =>
            refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc (pre ++ C_i.plug v :: post) rs ts cs trs vs hen).1.trans ?_
            iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
            have hn : (pre ++ C_i.plug v :: post).length = pre.length + 1 + post.length := by simp; omega
            obtain ⟨τ_pre, τ_mid, τ_post, rfl, hτp, _⟩ := ovs_list_split_append (hl1.symm.trans hn)
            obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
            have hsub_i : ∃ τ_expect, toAbsCtxSubTy? env.krate C_i τ_mid = some τ_expect ∧ ty.eqUpToErasedRegions τ_expect = true := by
              simpa [toAbsCtxSubTy?, hs, hen, list_getElem?_append_mid τ_pre τ_mid τ_post hτp] using hsub
            icases (ovs_list_congr_valToSym_exist env γt pre (C_i.plug v) (C_i.plug (.sym σ ty)) post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvp hlist_c
              (OwnValLoanFrac_plug_valToSym_exist env L Γ Γ_symB S γt hto C_i (F.atIdx pre.length) τ_mid v_mid hns_i hsub_i hctx_i)) $$ Hlist with ⟨%a_hi, %hP, Hlist'⟩
            iexists a_hi; isplitr; · ipureintro; exact hP
            dsimp only [SymValCtx.plug]
            iapply (ovs_OwnValLoanFrac_stripPatterns env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F _ _ hnot₂ τ).2; rw [hs]
            iapply (OwnValLoanFrac_variant_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F tid vid disc (pre ++ C_i.plug (.sym σ ty) :: post) rs ts cs trs _ hen).2
            isplitr; · ipureintro; simp at hl1 hl2 ⊢; omega
            iexact Hlist'
        · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
          have hbf : ((tid == tid') && (disc == d')) = false := Bool.eq_false_iff.mpr fun h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h12 h
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .array et pre C_i post, F, τ, v_llbc, hns, hsub, hctx => by
    have hnot₁ := ovs_not_leaf_of_container (u := .array et (pre ++ C_i.plug v :: post)) (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))
    have hnot₂ := ovs_not_leaf_of_container (u := .array et (pre ++ C_i.plug (.sym σ ty) :: post)) (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc hnot₁ τ).1.trans ?_
    have hlist_c := fun a_hi => (ovsCtxPreserves_container (.inr (.inr (.inl ⟨et, rfl⟩))) (hctx a_hi)).1
    have hctx_i := fun a_hi => (ovsCtxPreserves_container (.inr (.inr (.inl ⟨et, rfl⟩))) (hctx a_hi)).2
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | array et' len =>
      have hsub_i : ∃ τ_expect, toAbsCtxSubTy? env.krate C_i et' = some τ_expect ∧ ty.eqUpToErasedRegions τ_expect = true := by
        simpa [toAbsCtxSubTy?, hs] using hsub
      cases v_llbc with
      | array vs =>
        refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et et' (pre ++ C_i.plug v :: post) len vs).1.trans ?_
        iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
        have hn : (pre ++ C_i.plug v :: post).length = pre.length + 1 + post.length := by simp; omega
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
        irevert Hlist; rw [hn, ovs_replicate_split et' pre.length post.length]; iintro Hlist
        icases (ovs_list_congr_valToSym_exist env γt pre (C_i.plug v) (C_i.plug (.sym σ ty)) post _ et' _ vs_pre v_mid vs_post (by simp) hvp hlist_c
          (OwnValLoanFrac_plug_valToSym_exist env L Γ Γ_symB S γt hto C_i (F.atIdx pre.length) et' v_mid hns_i hsub_i hctx_i)) $$ Hlist with ⟨%a_hi, %hP, Hlist'⟩
        iexists a_hi; isplitr; · ipureintro; exact hP
        dsimp only [SymValCtx.plug]
        iapply (ovs_OwnValLoanFrac_stripPatterns env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F _ _ hnot₂ τ).2; rw [hs]
        iapply (OwnValLoanFrac_array_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F et et' (pre ++ C_i.plug (.sym σ ty) :: post) len _).2
        have hn' : (pre ++ C_i.plug (.sym σ ty) :: post).length = pre.length + 1 + post.length := by simp; omega
        isplitr; · ipureintro; simp at hl1 hl2 ⊢; omega
        rw [hn', ovs_replicate_split et' pre.length post.length]
        iexact Hlist'
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | .slice et pre C_i post, F, τ, v_llbc, hns, hsub, hctx => by
    have hnot₁ := ovs_not_leaf_of_container (u := .slice et (pre ++ C_i.plug v :: post)) (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))))
    have hnot₂ := ovs_not_leaf_of_container (u := .slice et (pre ++ C_i.plug (.sym σ ty) :: post)) (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))))
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc hnot₁ τ).1.trans ?_
    have hlist_c := fun a_hi => (ovsCtxPreserves_container (.inr (.inr (.inr ⟨et, rfl⟩))) (hctx a_hi)).1
    have hctx_i := fun a_hi => (ovsCtxPreserves_container (.inr (.inr (.inr ⟨et, rfl⟩))) (hctx a_hi)).2
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    cases hs : ovsStripPatterns τ with
    | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
    | slice et' =>
      have hsub_i : ∃ τ_expect, toAbsCtxSubTy? env.krate C_i et' = some τ_expect ∧ ty.eqUpToErasedRegions τ_expect = true := by
        simpa [toAbsCtxSubTy?, hs] using hsub
      cases v_llbc with
      | slice vs =>
        refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et et' (pre ++ C_i.plug v :: post) vs).1.trans ?_
        iintro ⟨%hl2, Hlist⟩
        have hn : (pre ++ C_i.plug v :: post).length = pre.length + 1 + post.length := by simp; omega
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
        irevert Hlist; rw [hn, ovs_replicate_split et' pre.length post.length]; iintro Hlist
        icases (ovs_list_congr_valToSym_exist env γt pre (C_i.plug v) (C_i.plug (.sym σ ty)) post _ et' _ vs_pre v_mid vs_post (by simp) hvp hlist_c
          (OwnValLoanFrac_plug_valToSym_exist env L Γ Γ_symB S γt hto C_i (F.atIdx pre.length) et' v_mid hns_i hsub_i hctx_i)) $$ Hlist with ⟨%a_hi, %hP, Hlist'⟩
        iexists a_hi; isplitr; · ipureintro; exact hP
        dsimp only [SymValCtx.plug]
        iapply (ovs_OwnValLoanFrac_stripPatterns env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F _ _ hnot₂ τ).2; rw [hs]
        iapply (OwnValLoanFrac_slice_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F et et' (pre ++ C_i.plug (.sym σ ty) :: post) _).2
        have hn' : (pre ++ C_i.plug (.sym σ ty) :: post).length = pre.length + 1 + post.length := by simp; omega
        isplitr; · ipureintro; simp at hl2 ⊢; omega
        rw [hn', ovs_replicate_split et' pre.length post.length]
        iexact Hlist'
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | array et' len =>
      have hsub_i : ∃ τ_expect, toAbsCtxSubTy? env.krate C_i et' = some τ_expect ∧ ty.eqUpToErasedRegions τ_expect = true := by
        simpa [toAbsCtxSubTy?, hs] using hsub
      cases v_llbc with
      | array vs =>
        refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F et et' (pre ++ C_i.plug v :: post) len vs).1.trans ?_
        iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
        have hn : (pre ++ C_i.plug v :: post).length = pre.length + 1 + post.length := by simp; omega
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (hl2.trans hn)
        irevert Hlist; rw [hn, ovs_replicate_split et' pre.length post.length]; iintro Hlist
        icases (ovs_list_congr_valToSym_exist env γt pre (C_i.plug v) (C_i.plug (.sym σ ty)) post _ et' _ vs_pre v_mid vs_post (by simp) hvp hlist_c
          (OwnValLoanFrac_plug_valToSym_exist env L Γ Γ_symB S γt hto C_i (F.atIdx pre.length) et' v_mid hns_i hsub_i hctx_i)) $$ Hlist with ⟨%a_hi, %hP, Hlist'⟩
        iexists a_hi; isplitr; · ipureintro; exact hP
        dsimp only [SymValCtx.plug]
        iapply (ovs_OwnValLoanFrac_stripPatterns env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F _ _ hnot₂ τ).2; rw [hs]
        iapply (OwnValLoanFrac_slice_at_array_iff env L (Γ.insert σ H_τ a_hi) Γ_symB S γt F et et' (pre ++ C_i.plug (.sym σ ty) :: post) len _).2
        have hn' : (pre ++ C_i.plug (.sym σ ty) :: post).length = pre.length + 1 + post.length := by simp; omega
        isplitr; · ipureintro; simp at hl1 hl2 ⊢; omega
        rw [hn', ovs_replicate_split et' pre.length post.length]
        iexact Hlist'
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem plug_extract?_loanShr_valToSym_dir (v : SymVal) {w : SymVal}
    (hno_w : ∀ ℓ, w.containsLoanShr ℓ = false) {ℓ : LLBC.Loan} {sn_w : SymVal} :
    ∀ (C C' : SymValCtx),
      C'.extract? (C.plug w) = some (.loanShr ℓ sn_w) →
      (∃ C₀ : SymValCtx, C₀.extract? (C.plug v) = some (.loanShr ℓ sn_w)) ∨
      (∃ C_in : SymValCtx, C = C'.comp (.loanShr ℓ C_in) ∧ sn_w = C_in.plug w ∧
        C'.extract? (C.plug v) = some (.loanShr ℓ (C_in.plug v))) := by
  intro C; induction C with
  | hole =>
    intro C' hex; exfalso
    rw [SymValCtx.plug, SymValCtx.extract?_eq_some_iff] at hex
    have hc := plug_containsLoanShr_true (ℓ := ℓ) (sn := sn_w) C'
    rw [← hex, hno_w ℓ] at hc; cases hc
  | box C₁ ih =>
    intro C' hex; rw [SymValCtx.extract?_eq_some_iff] at hex
    cases C' <;> simp only [SymValCtx.plug] at hex <;> try cases hex
    rename_i C₂; simp only [SymVal.box.injEq] at hex
    rcases ih C₂ (SymValCtx.extract?_eq_some_iff.mpr hex) with ⟨C₀, h1⟩ | ⟨C_in, rfl, hsn, h2⟩
    · exact Or.inl ⟨.box C₀, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h1])⟩
    · exact Or.inr ⟨C_in, rfl, hsn, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h2])⟩
  | borrowMut ℓ' C₁ ih =>
    intro C' hex; rw [SymValCtx.extract?_eq_some_iff] at hex
    cases C' <;> simp only [SymValCtx.plug] at hex <;> try cases hex
    rename_i ℓ₂ C₂; simp only [SymVal.borrowMut.injEq] at hex
    rcases ih C₂ (SymValCtx.extract?_eq_some_iff.mpr hex.2) with ⟨C₀, h1⟩ | ⟨C_in, rfl, hsn, h2⟩
    · exact Or.inl ⟨.borrowMut ℓ' C₀, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h1])⟩
    · exact Or.inr ⟨C_in, by simp [SymValCtx.comp, hex.1], hsn, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, hex.1, SymValCtx.extract?_eq_some_iff.mp h2])⟩
  | loanShr ℓ' C₁ ih =>
    intro C' hex; rw [SymValCtx.extract?_eq_some_iff] at hex
    cases C' with
    | hole =>
      simp only [SymValCtx.plug, SymVal.loanShr.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      exact Or.inr ⟨C₁, rfl, rfl, by simp [SymValCtx.plug, SymValCtx.extract?]⟩
    | loanShr ℓ₂ C₂ =>
      simp only [SymValCtx.plug, SymVal.loanShr.injEq] at hex
      rcases ih C₂ (SymValCtx.extract?_eq_some_iff.mpr hex.2) with ⟨C₀, h1⟩ | ⟨C_in, rfl, hsn, h2⟩
      · exact Or.inl ⟨.loanShr ℓ' C₀, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h1])⟩
      · exact Or.inr ⟨C_in, by simp [SymValCtx.comp, hex.1], hsn, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, hex.1, SymValCtx.extract?_eq_some_iff.mp h2])⟩
    | _ => simp [SymValCtx.plug] at hex
  | tuple pre₁ C₁ post₁ ih =>
    intro C' hex; rw [SymValCtx.extract?_eq_some_iff] at hex
    cases C' <;> simp only [SymValCtx.plug] at hex <;> try cases hex
    rename_i pre₂ C₂ post₂; simp only [SymVal.tuple.injEq] at hex
    rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
    · obtain ⟨post₂', _, hpo, _⟩ := list_append_cons_eq_split hex.symm hlt
      exact Or.inl ⟨.tuple (pre₁ ++ C₁.plug v :: post₂') C₂ post₂, by rw [SymValCtx.extract?_eq_some_iff]; simp [SymValCtx.plug, hpo, List.append_assoc]⟩
    · obtain ⟨hp, htl⟩ := List.append_inj hex heq; obtain ⟨hc, hpo⟩ := List.cons.inj htl; subst hp hpo
      exact (ih C₂ (SymValCtx.extract?_eq_some_iff.mpr hc)).imp
        (fun ⟨C₀, h1⟩ => ⟨.tuple pre₁ C₀ post₁, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h1])⟩)
        fun ⟨C_in, hc1, hsn, h2⟩ => ⟨C_in, by simp [SymValCtx.comp, hc1], hsn, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h2])⟩
    · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hex hgt
      exact Or.inl ⟨.tuple pre₂ C₂ (post₁' ++ C₁.plug v :: post₁), by rw [SymValCtx.extract?_eq_some_iff]; simp only [SymValCtx.plug]; rw [hfn (C₁.plug v)]⟩
  | variant tid vid disc pre₁ C₁ post₁ ih =>
    intro C' hex; rw [SymValCtx.extract?_eq_some_iff] at hex
    cases C' <;> simp only [SymValCtx.plug] at hex <;> try cases hex
    rename_i tid₂ vid₂ disc₂ pre₂ C₂ post₂; simp only [SymVal.variant.injEq] at hex; rcases hex with ⟨rfl, rfl, rfl, hexL⟩
    rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
    · obtain ⟨post₂', _, hpo, _⟩ := list_append_cons_eq_split hexL.symm hlt
      exact Or.inl ⟨.variant tid vid disc (pre₁ ++ C₁.plug v :: post₂') C₂ post₂, by rw [SymValCtx.extract?_eq_some_iff]; simp [SymValCtx.plug, hpo, List.append_assoc]⟩
    · obtain ⟨hp, htl⟩ := List.append_inj hexL heq; obtain ⟨hc, hpo⟩ := List.cons.inj htl; subst hp hpo
      exact (ih C₂ (SymValCtx.extract?_eq_some_iff.mpr hc)).imp
        (fun ⟨C₀, h1⟩ => ⟨.variant tid vid disc pre₁ C₀ post₁, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h1])⟩)
        fun ⟨C_in, hc1, hsn, h2⟩ => ⟨C_in, by simp [SymValCtx.comp, hc1], hsn, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h2])⟩
    · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hexL hgt
      exact Or.inl ⟨.variant tid vid disc pre₂ C₂ (post₁' ++ C₁.plug v :: post₁), by rw [SymValCtx.extract?_eq_some_iff]; simp only [SymValCtx.plug]; rw [hfn (C₁.plug v)]⟩
  | array et pre₁ C₁ post₁ ih =>
    intro C' hex; rw [SymValCtx.extract?_eq_some_iff] at hex
    cases C' <;> simp only [SymValCtx.plug] at hex <;> try cases hex
    rename_i et₂ pre₂ C₂ post₂; simp only [SymVal.array.injEq] at hex; rcases hex with ⟨rfl, hexL⟩
    rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
    · obtain ⟨post₂', _, hpo, _⟩ := list_append_cons_eq_split hexL.symm hlt
      exact Or.inl ⟨.array et (pre₁ ++ C₁.plug v :: post₂') C₂ post₂, by rw [SymValCtx.extract?_eq_some_iff]; simp [SymValCtx.plug, hpo, List.append_assoc]⟩
    · obtain ⟨hp, htl⟩ := List.append_inj hexL heq; obtain ⟨hc, hpo⟩ := List.cons.inj htl; subst hp hpo
      exact (ih C₂ (SymValCtx.extract?_eq_some_iff.mpr hc)).imp
        (fun ⟨C₀, h1⟩ => ⟨.array et pre₁ C₀ post₁, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h1])⟩)
        fun ⟨C_in, hc1, hsn, h2⟩ => ⟨C_in, by simp [SymValCtx.comp, hc1], hsn, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h2])⟩
    · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hexL hgt
      exact Or.inl ⟨.array et pre₂ C₂ (post₁' ++ C₁.plug v :: post₁), by rw [SymValCtx.extract?_eq_some_iff]; simp only [SymValCtx.plug]; rw [hfn (C₁.plug v)]⟩
  | slice et pre₁ C₁ post₁ ih =>
    intro C' hex; rw [SymValCtx.extract?_eq_some_iff] at hex
    cases C' <;> simp only [SymValCtx.plug] at hex <;> try cases hex
    rename_i et₂ pre₂ C₂ post₂; simp only [SymVal.slice.injEq] at hex; rcases hex with ⟨rfl, hexL⟩
    rcases Nat.lt_trichotomy pre₁.length pre₂.length with hlt | heq | hgt
    · obtain ⟨post₂', _, hpo, _⟩ := list_append_cons_eq_split hexL.symm hlt
      exact Or.inl ⟨.slice et (pre₁ ++ C₁.plug v :: post₂') C₂ post₂, by rw [SymValCtx.extract?_eq_some_iff]; simp [SymValCtx.plug, hpo, List.append_assoc]⟩
    · obtain ⟨hp, htl⟩ := List.append_inj hexL heq; obtain ⟨hc, hpo⟩ := List.cons.inj htl; subst hp hpo
      exact (ih C₂ (SymValCtx.extract?_eq_some_iff.mpr hc)).imp
        (fun ⟨C₀, h1⟩ => ⟨.slice et pre₁ C₀ post₁, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h1])⟩)
        fun ⟨C_in, hc1, hsn, h2⟩ => ⟨C_in, by simp [SymValCtx.comp, hc1], hsn, SymValCtx.extract?_eq_some_iff.mpr (by simp [SymValCtx.plug, SymValCtx.extract?_eq_some_iff.mp h2])⟩
    · obtain ⟨post₁', _, _, hfn⟩ := list_append_cons_eq_split hexL hgt
      exact Or.inl ⟨.slice et pre₂ C₂ (post₁' ++ C₁.plug v :: post₁), by rw [SymValCtx.extract?_eq_some_iff]; simp only [SymValCtx.plug]; rw [hfn (C₁.plug v)]⟩
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem write?_preserve_loans_valToSym {Ω Ω' : SymState} {h : SymHole} {v w : SymVal}
    (hread : h.read? Ω = some v) (hwrite : h.write? Ω w = some Ω')
    (hnoShr_v : ∀ ℓ, v.containsLoanShr ℓ = false) (hnoShr_w : ∀ ℓ, w.containsLoanShr ℓ = false)
    (hnoMut_w : ∀ ℓ, w.containsLoanMut ℓ = false) :
    (∀ ℓ sn' (h' : SymHole), h'.read? Ω' = some (.loanShr ℓ sn') →
      ∃ (h₀ : SymHole) (sn₀ : SymVal), h₀.read? Ω = some (.loanShr ℓ sn₀) ∧
        (sn' = sn₀ ∨ ∃ C_in : SymValCtx, h = h'.comp (.loanShr ℓ C_in) ∧ sn₀ = C_in.plug v ∧ sn' = C_in.plug w)) ∧
    (∀ ℓ sn₀ (h₀ : SymHole), h₀.read? Ω = some (.loanShr ℓ sn₀) →
      ∃ (h' : SymHole) (sn' : SymVal), h'.read? Ω' = some (.loanShr ℓ sn') ∧
        (sn' = sn₀ ∨ ∃ C_in : SymValCtx, h = h₀.comp (.loanShr ℓ C_in) ∧ sn₀ = C_in.plug v ∧ sn' = C_in.plug w)) ∧
    (∀ ℓ, SymHoleHostedLoanMut Ω' ℓ → SymHoleHostedLoanMut Ω ℓ) := by
  have hrc := cntWrite?_root_replace hread hwrite
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ sn' h' hr'
    rcases hrc with ⟨x₀, v_root, hh_eq, hx₀, hr_eq, hΩ'⟩ | ⟨u₀, v_root, hh_eq, hu₀, hr_eq, hΩ'⟩ <;> subst hΩ'
    · cases h' with
      | anonHole u C₂ => exact ⟨.anonHole u C₂, sn', hr', Or.inl rfl⟩
      | localHole y C₂ =>
        by_cases hyx : y = x₀
        · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr'
          rcases plug_extract?_loanShr_valToSym_dir v hnoShr_w h.ctx C₂ hr' with ⟨C₀, h1⟩ | ⟨C_in, hce, hsn, h2⟩
          · exact ⟨.localHole y C₀, sn', by simp [SymHole.read?, hx₀, hr_eq, h1], Or.inl rfl⟩
          · exact ⟨.localHole y C₂, C_in.plug v, by simp [SymHole.read?, hx₀, hr_eq, h2], Or.inr ⟨C_in, by rw [hh_eq, hce]; rfl, rfl, hsn⟩⟩
        · exact ⟨.localHole y C₂, sn', by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr', Or.inl rfl⟩
    · cases h' with
      | localHole y C₂ => exact ⟨.localHole y C₂, sn', hr', Or.inl rfl⟩
      | anonHole u C₂ =>
        by_cases huu : u = u₀
        · subst huu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr'
          rcases plug_extract?_loanShr_valToSym_dir v hnoShr_w h.ctx C₂ hr' with ⟨C₀, h1⟩ | ⟨C_in, hce, hsn, h2⟩
          · exact ⟨.anonHole u C₀, sn', by simp [SymHole.read?, hu₀, hr_eq, h1], Or.inl rfl⟩
          · exact ⟨.anonHole u C₂, C_in.plug v, by simp [SymHole.read?, hu₀, hr_eq, h2], Or.inr ⟨C_in, by rw [hh_eq, hce]; rfl, rfl, hsn⟩⟩
        · exact ⟨.anonHole u C₂, sn', by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hr', Or.inl rfl⟩
  · intro ℓ sn₀ h₀ hr₀
    rcases hrc with ⟨x₀, v_root, hh_eq, hx₀, hr_eq, hΩ'⟩ | ⟨u₀, v_root, hh_eq, hu₀, hr_eq, hΩ'⟩ <;> subst hΩ'
    · cases h₀ with
      | anonHole u C₂ => exact ⟨.anonHole u C₂, sn₀, hr₀, Or.inl rfl⟩
      | localHole y C₂ =>
        by_cases hyx : y = x₀
        · subst hyx; simp only [SymHole.read?, hx₀, hr_eq] at hr₀
          rcases plug_extract?_loanShr_valToSym_dir w hnoShr_v h.ctx C₂ hr₀ with ⟨C₀, h1⟩ | ⟨C_in, hce, hsn, h2⟩
          · exact ⟨.localHole y C₀, sn₀, by simp [SymHole.read?, SymState.getLocal?_setLocal_self, h1], Or.inl rfl⟩
          · exact ⟨.localHole y C₂, C_in.plug w, by simp [SymHole.read?, SymState.getLocal?_setLocal_self, h2], Or.inr ⟨C_in, by rw [hh_eq, hce]; rfl, hsn, rfl⟩⟩
        · exact ⟨.localHole y C₂, sn₀, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr₀, Or.inl rfl⟩
    · cases h₀ with
      | localHole y C₂ => exact ⟨.localHole y C₂, sn₀, hr₀, Or.inl rfl⟩
      | anonHole u C₂ =>
        by_cases huu : u = u₀
        · subst huu; simp only [SymHole.read?, hu₀, hr_eq] at hr₀
          rcases plug_extract?_loanShr_valToSym_dir w hnoShr_v h.ctx C₂ hr₀ with ⟨C₀, h1⟩ | ⟨C_in, hce, hsn, h2⟩
          · exact ⟨.anonHole u C₀, sn₀, by simp [SymHole.read?, SymState.getAnon?_setAnon_self, h1], Or.inl rfl⟩
          · exact ⟨.anonHole u C₂, C_in.plug w, by simp [SymHole.read?, SymState.getAnon?_setAnon_self, h2], Or.inr ⟨C_in, by rw [hh_eq, hce]; rfl, hsn, rfl⟩⟩
        · exact ⟨.anonHole u C₂, sn₀, by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hr₀, Or.inl rfl⟩
  · intro ℓ ⟨h', ty', hr'⟩
    rcases hrc with ⟨x₀, v_root, _, hx₀, hr_eq, hΩ'⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩ'⟩ <;> subst hΩ' <;> cases h' with
    | localHole y C₂ =>
      first
      | exact ⟨.localHole y C₂, ty', hr'⟩
      | (by_cases hyx : y = x₀
         · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr'
           obtain ⟨C₀, h0⟩ := plug_extract?_loanMut_of_not_in hnoMut_w h.ctx C₂ v hr'
           exact ⟨.localHole y C₀, ty', by simp [SymHole.read?, hx₀, hr_eq, h0]⟩
         · exact ⟨.localHole y C₂, ty', by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr'⟩)
    | anonHole u C₂ =>
      first
      | exact ⟨.anonHole u C₂, ty', hr'⟩
      | (by_cases huu : u = u₀
         · subst huu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr'
           obtain ⟨C₀, h0⟩ := plug_extract?_loanMut_of_not_in hnoMut_w h.ctx C₂ v hr'
           exact ⟨.anonHole u C₀, ty', by simp [SymHole.read?, hu₀, hr_eq, h0]⟩
         · exact ⟨.anonHole u C₂, ty', by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hr'⟩)
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem insideLoanShr_comp :
    ∀ (C₁ : SymValCtx) (ℓ : LLBC.Loan) (C₂ : SymValCtx), (C₁.comp (.loanShr ℓ C₂)).insideLoanShr = true
  | .hole, _, _ => rfl
  | .loanShr _ _, _, _ => rfl
  | .box C₁, ℓ, C₂ | .borrowMut _ C₁, ℓ, C₂
  | .tuple _ C₁ _, ℓ, C₂ | .variant _ _ _ _ C₁ _, ℓ, C₂
  | .array _ _ C₁ _, ℓ, C₂ | .slice _ _ C₁ _, ℓ, C₂ => by
    simp only [SymValCtx.comp, SymValCtx.insideLoanShr, insideLoanShr_comp C₁ ℓ C₂]
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem symHole_insideLoanShr_comp (h₀ : SymHole) (ℓ : LLBC.Loan) (C₂ : SymValCtx) :
    (h₀.comp (.loanShr ℓ C₂)).insideLoanShr = true := by
  cases h₀ <;> exact insideLoanShr_comp _ ℓ C₂
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem symsInCtx_comp_right {s : SymId} :
    ∀ (C₁ C₂ : SymValCtx), s ∈ symsInCtx C₂ → s ∈ symsInCtx (C₁.comp C₂)
  | .hole, _, hs => hs
  | .box C₁, C₂, hs | .borrowMut _ C₁, C₂, hs | .loanShr _ C₁, C₂, hs => by
    simpa [SymValCtx.comp, symsInCtx, collectInCtx] using symsInCtx_comp_right C₁ C₂ hs
  | .tuple _ C₁ _, C₂, hs | .variant _ _ _ _ C₁ _, C₂, hs
  | .array _ _ C₁ _, C₂, hs | .slice _ _ C₁ _, C₂, hs => by
    simp [SymValCtx.comp, symsInCtx, collectInCtx, symsInCtx_comp_right C₁ C₂ hs]
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symHole_read?_containsSym_mem_allSyms {Ω : SymState} {h : SymHole} {v : SymVal} {s : SymId}
    (hr : h.read? Ω = some v) (hs : v.containsSym s = true) : s ∈ Ω.allSyms := by
  rw [mem_allSyms_iff_containsSym]
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp [hx] at hr
    rename_i sl; cases sl <;> simp at hr; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hr
    exact Or.inl ⟨x, _, hx, by rw [containsSym_plug]; simp [hs]⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp [hu] at hr
    obtain rfl := SymValCtx.extract?_eq_some_iff.mp hr
    exact Or.inr (Or.inl ⟨u, _, hu, by rw [containsSym_plug]; simp [hs]⟩)
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem readTarget_read?_containsSym_mem_allSyms {Ω : SymState} {t : SymReadTarget} {v : SymVal} {s : SymId}
    (hr : t.read? Ω = some v) (hs : v.containsSym s = true) : s ∈ Ω.allSyms := by
  cases t with
  | symHole h => exact symHole_read?_containsSym_mem_allSyms hr hs
  | absHole bid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? bid <;> simp [hfa] at hr; rename_i A
    cases he : A.entries[idx]? <;> simp [he] at hr; rename_i e
    cases hv : e.val? <;> simp [hv] at hr; rename_i w_e
    obtain rfl := SymValCtx.extract?_eq_some_iff.mp hr
    have hcw : (C.plug v).containsSym s = true := by rw [containsSym_plug]; simp [hs]
    have hce : e.containsSym s = true := by
      cases e <;> simp [AbsProjEntry.val?] at hv <;> rw [← hv] at hcw <;> simpa [AbsProjEntry.containsSym, SymVal.containsSym] using hcw
    exact (mem_allSyms_iff_containsSym Ω s).mpr
      (Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, hce⟩⟩))
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.read?] at hr
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symHole_read?_containsSym_fresh {Ω : SymState} {σ s : SymId} {t : SymReadTarget} {v : SymVal}
    (hfresh : Ω.SymFresh σ) (hr : t.read? Ω = some v) (hs : v.containsSym s = true)
    (_ht : t.isHoleTarget = true := by rfl) : s ≠ σ :=
  fun heq => (SymState.SymFresh_iff_not_mem_allSyms Ω σ).mp hfresh (heq ▸ readTarget_read?_containsSym_mem_allSyms hr hs)
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem list_find?_eq_some_of_nodup {α β : Type _} [BEq β] [LawfulBEq β] (key : α → β) :
    ∀ {xs : List α}, (xs.map key).Nodup → ∀ {e : α}, e ∈ xs → xs.find? (fun x => key x == key e) = some e
  | [], _, _, h => by cases h
  | x :: xs, hnd, e, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · simp
    · have hne : key x ≠ key e := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htl)
      simp only [beq_false_of_ne hne]
      exact list_find?_eq_some_of_nodup key hnd.2 htl
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem write?_findLoanShr?_valToSym {Ω Ω' : SymState} {h : SymHole} {v w : SymVal}
    (hu : Ω'.UniqueLoanDefs) (hread : h.read? Ω = some v) (hwrite : h.write? Ω w = some Ω')
    (hnoShr_v : ∀ ℓ, v.containsLoanShr ℓ = false) (hnoShr_w : ∀ ℓ, w.containsLoanShr ℓ = false)
    (hnoMut_w : ∀ ℓ, w.containsLoanMut ℓ = false) :
    ∀ ℓ sn t_loan, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ sn) →
      ∃ t_loan' sn', findLoanShr? Ω' ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧
        t_loan'.read? Ω' = some (.loanShr ℓ sn') ∧
        (sn' = sn ∨ (h.insideLoanShr = true ∧ ∃ C_in : SymValCtx, sn = C_in.plug v ∧ sn' = C_in.plug w)) := by
  have hpres := write?_preserve_loans_valToSym hread hwrite hnoShr_v hnoShr_w hnoMut_w
  intro ℓ sn t_loan hf ht hrd
  cases t_loan with
  | global _ _ | staticLoan _ _ _ => simp [SymReadTarget.isHoleTarget] at ht
  | symHole h₀ =>
    obtain ⟨h₀', sn', hr', hdisj⟩ := hpres.2.1 ℓ sn h₀ hrd
    obtain ⟨t', hf', ht', hrd'⟩ := findLoanShr?_of_symHole_read?_pres hu hr'
    exact ⟨t', sn', hf', ht', hrd', hdisj.imp id fun ⟨C_in, heq, h1, h2⟩ =>
      ⟨heq ▸ symHole_insideLoanShr_comp h₀ ℓ C_in, C_in, h1, h2⟩⟩
  | absHole aid idx C =>
    have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hwrite
    have hrd' : (SymReadTarget.absHole aid idx C).read? Ω' = some (.loanShr ℓ sn) := by
      simpa [SymReadTarget.read?, SymState.findAbs?, habs] using hrd
    have hcnt_abs : 1 ≤ (Ω'.abs.flatMap shrLoansInAbs).count ℓ := by
      simp only [SymReadTarget.read?] at hrd'
      cases hfa : Ω'.findAbs? aid <;> simp [hfa] at hrd'
      rename_i A; cases he : A.entries[idx]? <;> simp [he] at hrd'
      rename_i e; cases hv : e.val? <;> simp [hv] at hrd'
      rename_i w_e; have hA_mem := List.mem_of_find?_eq_some hfa; have he_mem := List.mem_of_getElem? he
      have hc_w : w_e.containsLoanShr ℓ = true := by obtain rfl := SymValCtx.extract?_eq_some_iff.mp hrd'; exact plug_containsLoanShr_true C
      have hc_e : e.containsLoanShr ℓ = true := by
        cases e <;> simp [AbsProjEntry.val?] at hv <;> rw [← hv] at hc_w
        · simpa [AbsProjEntry.containsLoanShr, SymVal.containsLoanShr] using hc_w
        · simpa [AbsProjEntry.containsLoanShr, SymVal.containsLoanShr] using hc_w
      have hpos : 0 < (shrLoansInAbs A).count ℓ :=
        List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨e, he_mem, (mem_shrLoansInAbsEntry_iff ℓ e).mpr hc_e⟩)
      have hle := toAbs_count_le_flatMap_of_mem shrLoansInAbs hA_mem ℓ; omega
    have hat := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω').mp hu ℓ
    have hc_all := SymState.count_allLoanDefs_eq Ω' ℓ
    simp only [SymState.AtMostOneLoanDef] at hat
    have hloc_0 : (Ω'.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ = 0 := by omega
    have han_0 : (Ω'.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ = 0 := by omega
    have hstat : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hwrite
    have hf' : findLoanShr? Ω' ℓ = some (.absHole aid idx C) := by
      unfold findLoanShr? at hf ⊢
      split at hf
      · rename_i _ h0
        rcases List.findSome?_eq_some_iff.mp h0 with ⟨_, ⟨x, sl⟩, _, _, hfx, _⟩
        dsimp only at hfx
        cases hx : Ω.getLocal? x <;> rw [hx] at hfx; · cases hfx
        rename_i sl0; cases sl0 <;> simp at hfx
        rcases hfx with ⟨_, _, rfl⟩; cases hf
      · split at hf
        · rename_i _ _ h0
          rcases List.findSome?_eq_some_iff.mp h0 with ⟨_, ⟨u, v0⟩, _, _, hfu, _⟩
          dsimp only at hfu
          cases hu0 : Ω.getAnon? u <;> rw [hu0] at hfu; · cases hfu
          simp only [Option.map_eq_some_iff] at hfu; rcases hfu with ⟨_, _, rfl⟩; cases hf
        · split
          · rename_i t h0'; exfalso
            rcases List.findSome?_eq_some_iff.mp h0' with ⟨l1, ⟨x, sl⟩, l2, hsp, hfx, _⟩
            dsimp only at hfx
            have hmem : (x, sl) ∈ Ω'.locals.toList := hsp ▸ List.mem_append_right _ (.head _)
            have hx := (Ω'.getLocal?_eq_some_iff_mem_toList x sl).mpr hmem
            rw [hx] at hfx
            cases sl with
            | dead _ => cases hfx
            | live v' =>
              simp only [Option.map_eq_some_iff] at hfx; rcases hfx with ⟨C', hfv, _⟩
              obtain ⟨sn', hsn'⟩ := findLoanShrInVal?_sound ℓ v' C' hfv
              have hcv : v'.containsLoanShr ℓ = true := (SymValCtx.extract?_eq_some_iff.mp hsn') ▸ plug_containsLoanShr_true C'
              have hpos : 0 < (shrLoansInVal v').count ℓ := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v').mpr hcv)
              have hle := toAbs_count_le_flatMap_of_mem (fun p : LocalId × LocalSlot => p.2.shrLoans) hmem ℓ
              have hsl : (LocalSlot.live v').shrLoans = shrLoansInVal v' := rfl
              dsimp only at hle; rw [hsl] at hle; omega
          · split
            · rename_i t h0'; exfalso
              rcases List.findSome?_eq_some_iff.mp h0' with ⟨l1, ⟨u, v'⟩, l2, hsp, hfu, _⟩
              dsimp only at hfu
              have hmem : (u, v') ∈ Ω'.anons.toList := hsp ▸ List.mem_append_right _ (.head _)
              have hu' := (Ω'.getAnon?_eq_some_iff_mem_toList u v').mpr hmem
              rw [hu'] at hfu; simp only [Option.map_eq_some_iff] at hfu; rcases hfu with ⟨C', hfv, _⟩
              obtain ⟨sn', hsn'⟩ := findLoanShrInVal?_sound ℓ v' C' hfv
              have hcv : v'.containsLoanShr ℓ = true := (SymValCtx.extract?_eq_some_iff.mp hsn') ▸ plug_containsLoanShr_true C'
              have hpos : 0 < (shrLoansInVal v').count ℓ := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v').mpr hcv)
              have hle := toAbs_count_le_flatMap_of_mem (fun p : LLBC.Unnamed × SymVal => shrLoansInVal p.2) hmem ℓ
              dsimp only at hle; omega
            · simpa [SymState.findAbs?, SymState.getStaticLoan?, habs, hstat] using hf
    exact ⟨.absHole aid idx C, sn, hf', rfl, hrd', Or.inl rfl⟩
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem EvalSymValTuple_replace_at {opaqueAdts : List TypeDeclId}
    (ctx : PolyTyCtx Eff krate fd) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValEnv ctx) (u₁ u₂ : SymVal) (post : List SymVal)
    (hmid : ∀ τ₀ (a₀ : ctx.carrier τ₀), EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ u₁ τ₀ a₀ →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ u₂ τ₀ a₀) :
    ∀ (p : List SymVal) (τs : List SymTy) {tup : rightProdType (τs.map ctx.carrier)},
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ (p ++ u₁ :: post) τs tup →
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ (p ++ u₂ :: post) τs tup := by
  intro p; induction p with
  | nil =>
    intro τs tup hev; simp only [List.nil_append] at hev ⊢
    generalize hxs : u₁ :: post = xs at hev
    cases hev with
    | nil => cases hxs
    | single ha =>
      simp only [List.cons.injEq] at hxs; rcases hxs with ⟨rfl, rfl⟩
      exact .single (hmid _ _ ha)
    | cons hhd htl =>
      simp only [List.cons.injEq] at hxs; rcases hxs with ⟨rfl, rfl⟩
      exact .cons (hmid _ _ hhd) htl
  | cons x p ih =>
    intro τs tup hev; simp only [List.cons_append] at hev ⊢
    generalize hxs : x :: (p ++ u₁ :: post) = xs at hev
    cases hev with
    | nil => cases hxs
    | single _ => simp only [List.cons.injEq] at hxs; cases p <;> simp at hxs
    | cons hhd htl =>
      simp only [List.cons.injEq] at hxs; rcases hxs with ⟨rfl, htl_eq⟩
      rw [← htl_eq] at htl
      cases hp : p ++ u₂ :: post with
      | nil => cases p <;> simp at hp
      | cons y ys =>
        have htl' := ih _ htl; rw [hp] at htl'; exact .cons hhd htl'
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem EvalSymValList_replace_at {opaqueAdts : List TypeDeclId}
    (ctx : PolyTyCtx Eff krate fd) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValEnv ctx) (u₁ u₂ : SymVal) (post : List SymVal)
    (hmid : ∀ τ₀ (a₀ : ctx.carrier τ₀), EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ u₁ τ₀ a₀ →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ u₂ τ₀ a₀) :
    ∀ (p : List SymVal) {elemTy : SymTy} {elems : List (ctx.carrier elemTy)},
      EvalSymValList krate opaqueAdts ctx sglobSig Ω Γ (p ++ u₁ :: post) elemTy elems →
      EvalSymValList krate opaqueAdts ctx sglobSig Ω Γ (p ++ u₂ :: post) elemTy elems := by
  intro p; induction p with
  | nil =>
    intro elemTy elems hev; simp only [List.nil_append] at hev ⊢
    cases hev with
    | cons hhd htl => exact .cons (hmid _ _ hhd) htl
  | cons x p ih =>
    intro elemTy elems hev; simp only [List.cons_append] at hev ⊢
    cases hev with
    | cons hhd htl => exact .cons hhd (ih htl)
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem EvalSymVal_replace_plain_in_ctx {opaqueAdts : List TypeDeclId}
    (ctx : PolyTyCtx Eff krate fd) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValEnv ctx) {v w : SymVal}
    (hrep : ∀ τ₀ (a₀ : ctx.carrier τ₀), EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ v τ₀ a₀ →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ w τ₀ a₀) :
    ∀ (C : SymValCtx) (τ₀ : SymTy) (a₀ : ctx.carrier τ₀),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ (C.plug v) τ₀ a₀ →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ (C.plug w) τ₀ a₀
  | .hole, τ₀, a₀, hev => hrep τ₀ a₀ hev
  | .box C_i, τ₀, a₀, hev => by
    simp only [SymValCtx.plug] at hev ⊢
    induction τ₀ with
    | pattern base _ ihτ => cases hev with | pattern hbase heq => exact .pattern (ihτ _ hbase) heq
    | box innerTy => cases hev with | box hinner => exact .box (EvalSymVal_replace_plain_in_ctx ctx sglobSig Ω Γ hrep C_i innerTy _ hinner)
    | _ => cases hev
  | .borrowMut _ C_i, τ₀, a₀, hev => by
    simp only [SymValCtx.plug] at hev ⊢
    induction τ₀ with
    | pattern base _ ihτ => cases hev with | pattern hbase heq => exact .pattern (ihτ _ hbase) heq
    | ref _ innerTy rk => cases rk with | Shared => cases hev | Mut => cases hev with
      | borrowMut hinner => exact .borrowMut (EvalSymVal_replace_plain_in_ctx ctx sglobSig Ω Γ hrep C_i innerTy _ hinner)
    | _ => cases hev
  | .loanShr ℓ C_i, τ₀, a₀, hev => by
    simp only [SymValCtx.plug] at hev ⊢
    have aux : ∀ t (a_t : ctx.carrier t), EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ (.loanShr ℓ (C_i.plug v)) t a_t →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ (.loanShr ℓ (C_i.plug w)) t a_t := by
      intro t; induction t with
      | pattern base _ iht =>
        intro _ h0; cases h0 with
        | pattern hb heq => exact .pattern (iht _ hb) heq
        | loanShr hsn => exact .loanShr (EvalSymVal_replace_plain_in_ctx ctx sglobSig Ω Γ hrep C_i _ _ hsn)
      | _ => intro _ h0; cases h0 with | loanShr hsn => exact .loanShr (EvalSymVal_replace_plain_in_ctx ctx sglobSig Ω Γ hrep C_i _ _ hsn)
    exact aux τ₀ a₀ hev
  | .tuple pre C_i post, τ₀, a₀, hev => by
    simp only [SymValCtx.plug] at hev ⊢
    have ih := EvalSymValTuple_replace_at ctx sglobSig Ω Γ _ _ post (EvalSymVal_replace_plain_in_ctx ctx sglobSig Ω Γ hrep C_i) pre
    induction τ₀ with
    | pattern base _ ihτ => cases hev with | pattern hbase heq => exact .pattern (ihτ _ hbase) heq
    | tuple τs => cases hev with | tuple htup heq ha => exact .tuple (ih τs htup) heq ha
    | adt _ _ _ _ _ => cases hev with | structAdt hf htup hp => exact .structAdt hf (ih _ htup) hp
    | _ => cases hev
  | .variant _ _ _ pre C_i post, τ₀, a₀, hev => by
    simp only [SymValCtx.plug] at hev ⊢
    have ih := EvalSymValTuple_replace_at ctx sglobSig Ω Γ _ _ post (EvalSymVal_replace_plain_in_ctx ctx sglobSig Ω Γ hrep C_i) pre
    induction τ₀ with
    | pattern base _ ihτ => cases hev with | pattern hbase heq => exact .pattern (ihτ _ hbase) heq
    | adt _ _ _ _ _ => cases hev with | enumAdt hf htup hp => exact .enumAdt hf (ih _ htup) hp
    | _ => cases hev
  | .array _ pre C_i post, τ₀, a₀, hev => by
    simp only [SymValCtx.plug] at hev ⊢
    have ih := fun {el} {es} => EvalSymValList_replace_at ctx sglobSig Ω Γ _ _ post
      (EvalSymVal_replace_plain_in_ctx ctx sglobSig Ω Γ hrep C_i) pre (elemTy := el) (elems := es)
    induction τ₀ with
    | pattern base _ ihτ => cases hev with | pattern hbase heq => exact .pattern (ihτ _ hbase) heq
    | array _ _ => cases hev with | array hty hlen helems => exact .array hty (by simp at hlen ⊢; exact hlen) (ih helems)
    | slice _ => cases hev with | arrayAsSlice hty helems => exact .arrayAsSlice hty (ih helems)
    | _ => cases hev
  | .slice _ pre C_i post, τ₀, a₀, hev => by
    simp only [SymValCtx.plug] at hev ⊢
    have ih := fun {el} {es} => EvalSymValList_replace_at ctx sglobSig Ω Γ _ _ post
      (EvalSymVal_replace_plain_in_ctx ctx sglobSig Ω Γ hrep C_i) pre (elemTy := el) (elems := es)
    induction τ₀ with
    | pattern base _ ihτ => cases hev with | pattern hbase heq => exact .pattern (ihτ _ hbase) heq
    | slice _ => cases hev with | slice hty helems => exact .slice hty (ih helems)
    | array _ _ => cases hev with | sliceAsArray hty hlen helems => exact .sliceAsArray hty (by simp at hlen ⊢; exact hlen) (ih helems)
    | _ => cases hev
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem EvalSymVal_congr_noBorShr {opaqueAdts : List TypeDeclId}
    (ctx : PolyTyCtx Eff krate fd) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx} (P_sym : SymId → Prop)
    (hΓ : ∀ s, P_sym s → ∀ τ a, Γ₁ s τ = some a → Γ₂ s τ = some a)
    {u : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (heval : EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₁ u τ a)
    (hnoShr : ∀ ℓ, u.containsBorrowShr ℓ = false)
    (hnoRes : ∀ ℓ, u.containsBorrowRes ℓ = false)
    (hus : ∀ s, u.containsSym s = true → P_sym s) :
    EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ u τ a := by
  have hml : ∀ {fs : List SymVal} {f}, f ∈ fs →
      (∀ ℓ, (fs.attach.any fun ⟨x, _⟩ => x.containsBorrowShr ℓ) = false) →
      (∀ ℓ, (fs.attach.any fun ⟨x, _⟩ => x.containsBorrowRes ℓ) = false) →
      (∀ s, (fs.attach.any fun ⟨x, _⟩ => x.containsSym s) = true → P_sym s) →
      (∀ ℓ, f.containsBorrowShr ℓ = false) ∧ (∀ ℓ, f.containsBorrowRes ℓ = false) ∧ (∀ s, f.containsSym s = true → P_sym s) :=
    fun {fs} {f} hf hs hr hu =>
      ⟨fun ℓ => Bool.eq_false_iff.mpr fun hc => (List.any_eq_false.mp (hs ℓ)) ⟨f, hf⟩ (List.mem_attach _ _) hc,
       fun ℓ => Bool.eq_false_iff.mpr fun hc => (List.any_eq_false.mp (hr ℓ)) ⟨f, hf⟩ (List.mem_attach _ _) hc,
       fun s hcs => hu s (List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hcs⟩)⟩
  refine @EvalSymVal.rec Eff krate opaqueAdts fd ctx sglobSig Ω₁ Γ₁
    (fun u τ a _ => (∀ ℓ, u.containsBorrowShr ℓ = false) → (∀ ℓ, u.containsBorrowRes ℓ = false) →
      (∀ s, u.containsSym s = true → P_sym s) → EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ u τ a)
    (fun es el as' _ => (∀ f ∈ es, (∀ ℓ, f.containsBorrowShr ℓ = false) ∧ (∀ ℓ, f.containsBorrowRes ℓ = false) ∧
      (∀ s, f.containsSym s = true → P_sym s)) → EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ Γ₂ es el as')
    (fun vs τs tup _ => (∀ f ∈ vs, (∀ ℓ, f.containsBorrowShr ℓ = false) ∧ (∀ ℓ, f.containsBorrowRes ℓ = false) ∧
      (∀ s, f.containsSym s = true → P_sym s)) → EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ Γ₂ vs τs tup)
    (fun b _ _ _ => .bool b) (fun _ _ _ hu _ _ _ => .uint _ _ _ hu) (fun _ _ _ hi _ _ _ => .sint _ _ _ hi)
    (fun c _ _ _ => .char c) (fun hfp heq _ _ _ => .fnDef hfp heq) (fun hty heq _ _ _ => .boxDerefPtr hty heq)
    (fun hg hty heq _ _ hv => .sym (hΓ _ (hv _ (by simp [SymVal.containsSym])) _ _ hg) hty heq)
    (fun hg hty heq _ _ hv => .symB (hΓ _ (hv _ (by simp [SymVal.containsSym])) _ _ hg) hty heq)
    (fun hg hty heq _ _ hv => .symSliceAsArray (hΓ _ (hv _ (by simp [SymVal.containsSym])) _ _ hg) hty heq)
    (fun hg hty heq _ _ hv => .symBSliceAsArray (hΓ _ (hv _ (by simp [SymVal.containsSym])) _ _ hg) hty heq)
    (fun _ ih hs hr hv => .box (ih (fun ℓ => by simpa [SymVal.containsBorrowShr] using hs ℓ) (fun ℓ => by simpa [SymVal.containsBorrowRes] using hr ℓ) (fun s h => hv s (by simpa [SymVal.containsSym] using h))))
    (fun _ ih hs hr hv => .borrowMut (ih (fun ℓ => by simpa [SymVal.containsBorrowShr] using hs ℓ) (fun ℓ => by simpa [SymVal.containsBorrowRes] using hr ℓ) (fun s h => hv s (by simpa [SymVal.containsSym] using h))))
    (fun {ℓ} {_} {_} {_} {_} {_} {_} _ _ _ _ _ hs _ _ => False.elim (by have := hs ℓ; simp [SymVal.containsBorrowShr] at this))
    (fun {ℓ} {_} {_} {_} {_} {_} {_} _ _ _ _ _ _ hr _ => False.elim (by have := hr ℓ; simp [SymVal.containsBorrowRes] at this))
    (fun {ℓ} {_} {_} {_} {_} {_} _ _ _ _ hs _ _ => False.elim (by have := hs ℓ; simp [SymVal.containsBorrowShr] at this))
    (fun {ℓ} {_} {_} {_} {_} {_} _ _ _ _ _ hs _ _ => False.elim (by have := hs ℓ; simp [SymVal.containsBorrowShr] at this))
    (fun _ ih hs hr hv => .loanShr (ih (fun ℓ => by simpa [SymVal.containsBorrowShr] using hs ℓ) (fun ℓ => by simpa [SymVal.containsBorrowRes] using hr ℓ) (fun s h => hv s (by simpa [SymVal.containsSym] using h))))
    (fun hty hlen _ ih hs hr hv => .array hty hlen (ih fun _ hf => hml hf (fun ℓ => by simpa [SymVal.containsBorrowShr] using hs ℓ) (fun ℓ => by simpa [SymVal.containsBorrowRes] using hr ℓ) (fun s h => hv s (by simpa [SymVal.containsSym] using h))))
    (fun hty _ ih hs hr hv => .slice hty (ih fun _ hf => hml hf (fun ℓ => by simpa [SymVal.containsBorrowShr] using hs ℓ) (fun ℓ => by simpa [SymVal.containsBorrowRes] using hr ℓ) (fun s h => hv s (by simpa [SymVal.containsSym] using h))))
    (fun hty _ ih hs hr hv => .arrayAsSlice hty (ih fun _ hf => hml hf (fun ℓ => by simpa [SymVal.containsBorrowShr] using hs ℓ) (fun ℓ => by simpa [SymVal.containsBorrowRes] using hr ℓ) (fun s h => hv s (by simpa [SymVal.containsSym] using h))))
    (fun hty hlen _ ih hs hr hv => .sliceAsArray hty hlen (ih fun _ hf => hml hf (fun ℓ => by simpa [SymVal.containsBorrowShr] using hs ℓ) (fun ℓ => by simpa [SymVal.containsBorrowRes] using hr ℓ) (fun s h => hv s (by simpa [SymVal.containsSym] using h))))
    (fun _ heq ha ih hs hr hv => .tuple (ih fun _ hf => hml hf (fun ℓ => by simpa [SymVal.containsBorrowShr] using hs ℓ) (fun ℓ => by simpa [SymVal.containsBorrowRes] using hr ℓ) (fun s h => hv s (by simpa [SymVal.containsSym] using h))) heq ha)
    (fun _ heq ih hs hr hv => .pattern (ih hs hr hv) heq)
    (fun hf _ hp ih hs hr hv => .structAdt hf (ih fun _ hf' => hml hf' (fun ℓ => by simpa [SymVal.containsBorrowShr] using hs ℓ) (fun ℓ => by simpa [SymVal.containsBorrowRes] using hr ℓ) (fun s h => hv s (by simpa [SymVal.containsSym] using h))) hp)
    (fun hf _ hp ih hs hr hv => .enumAdt hf (ih fun _ hf' => hml hf' (fun ℓ => by simpa [SymVal.containsBorrowShr] using hs ℓ) (fun ℓ => by simpa [SymVal.containsBorrowRes] using hr ℓ) (fun s h => hv s (by simpa [SymVal.containsSym] using h))) hp)
    (fun _ _ => .nil _)
    (fun _ _ ih1 ih2 hall => .cons (ih1 (hall _ (.head _)).1 (hall _ (.head _)).2.1 (hall _ (.head _)).2.2) (ih2 fun g hg => hall g (.tail _ hg)))
    (fun _ => .nil)
    (fun _ ih hall => .single (ih (hall _ (.head _)).1 (hall _ (.head _)).2.1 (hall _ (.head _)).2.2))
    (fun _ _ ih1 ih2 hall => .cons (ih1 (hall _ (.head _)).1 (hall _ (.head _)).2.1 (hall _ (.head _)).2.2) (ih2 fun g hg => hall g (.tail _ hg)))
    u τ a heval hnoShr hnoRes hus
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem EvalSymVal_valToSym {opaqueAdts : List TypeDeclId}
    (ctx : PolyTyCtx Eff krate fd) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx} (P_sym : SymId → Prop)
    (hΓ : ∀ s, P_sym s → ∀ τ a, Γ₁ s τ = some a → Γ₂ s τ = some a)
    (hΓ_stat : ∀ ℓ ty_s a, Ω.getStaticLoan? ℓ = some ty_s → Γ₁.stat ℓ ty_s = some a → Γ₂.stat ℓ ty_s = some a)
    (hstat_Ω : ∀ ℓ ty_s, (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) →
      Ω.getStaticLoan? ℓ = some ty_s → Ω'.getStaticLoan? ℓ = some ty_s)
    {h : SymHole} {v w : SymVal}
    (_hno_v : ∀ ℓ, v.containsLoanShr ℓ = false)
    (hsn_sym : ∀ ℓ sn t_loan, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ sn) → ∀ s, sn.containsSym s = true → P_sym s)
    (hfind : ∀ ℓ sn t_loan, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ sn) →
      ∃ t_loan' sn', findLoanShr? Ω' ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧
        t_loan'.read? Ω' = some (.loanShr ℓ sn') ∧
        (sn' = sn ∨ (h.insideLoanShr = true ∧ ∃ C_in : SymValCtx, sn = C_in.plug v ∧ sn' = C_in.plug w)))
    (hrep_in_Ω' : h.insideLoanShr = true → ∀ τ₀ (a₀ : ctx.carrier τ₀),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ v τ₀ a₀ →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ w τ₀ a₀)
    {u : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (heval : EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ₁ u τ a)
    (hus : ∀ s, u.containsSym s = true → P_sym s) :
    EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ u τ a := by
  have hm_list : ∀ {fs : List SymVal} {f s},
      f ∈ fs → f.containsSym s = true → (fs.attach.any fun ⟨x, _⟩ => x.containsSym s) = true :=
    fun hf hs => List.any_eq_true.mpr ⟨⟨_, hf⟩, List.mem_attach _ _, hs⟩
  refine @EvalSymVal.rec Eff krate opaqueAdts fd ctx sglobSig Ω Γ₁
    (fun u τ a _ => (∀ s, u.containsSym s = true → P_sym s) → EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ u τ a)
    (fun es el as' _ => (∀ f ∈ es, ∀ s, f.containsSym s = true → P_sym s) → EvalSymValList krate opaqueAdts ctx sglobSig Ω' Γ₂ es el as')
    (fun vs τs tup _ => (∀ f ∈ vs, ∀ s, f.containsSym s = true → P_sym s) → EvalSymValTuple krate opaqueAdts ctx sglobSig Ω' Γ₂ vs τs tup)
    (fun b _ => .bool b) (fun _ _ _ hu _ => .uint _ _ _ hu) (fun _ _ _ hi _ => .sint _ _ _ hi)
    (fun c _ => .char c) (fun hfp heq _ => .fnDef hfp heq) (fun hty heq _ => .boxDerefPtr hty heq)
    (fun hg hty heq hv => .sym (hΓ _ (hv _ (by simp [SymVal.containsSym])) _ _ hg) hty heq)
    (fun hg hty heq hv => .symB (hΓ _ (hv _ (by simp [SymVal.containsSym])) _ _ hg) hty heq)
    (fun hg hty heq hv => .symSliceAsArray (hΓ _ (hv _ (by simp [SymVal.containsSym])) _ _ hg) hty heq)
    (fun hg hty heq hv => .symBSliceAsArray (hΓ _ (hv _ (by simp [SymVal.containsSym])) _ _ hg) hty heq)
    (fun _ ih hv => .box (ih fun s hs => hv s (by simpa [SymVal.containsSym] using hs)))
    (fun _ ih hv => .borrowMut (ih fun s hs => hv s (by simpa [SymVal.containsSym] using hs)))
    (fun hf ht hr _ ih _ => by
      obtain ⟨t', sn', hf', ht', hr', hdisj⟩ := hfind _ _ _ hf ht hr
      have ih' := ih (hsn_sym _ _ _ hf ht hr)
      rcases hdisj with rfl | ⟨hin, C_in, rfl, rfl⟩
      · exact .borrowShrLocal hf' ht' hr' ih'
      · exact .borrowShrLocal hf' ht' hr' (EvalSymVal_replace_plain_in_ctx ctx sglobSig Ω' Γ₂ (hrep_in_Ω' hin) C_in _ _ ih'))
    (fun hf ht hr _ ih _ => by
      obtain ⟨t', sn', hf', ht', hr', hdisj⟩ := hfind _ _ _ hf ht hr
      have ih' := ih (hsn_sym _ _ _ hf ht hr)
      rcases hdisj with rfl | ⟨hin, C_in, rfl, rfl⟩
      · exact .borrowRes hf' ht' hr' ih'
      · exact .borrowRes hf' ht' hr' (EvalSymVal_replace_plain_in_ctx ctx sglobSig Ω' Γ₂ (hrep_in_Ω' hin) C_in _ _ ih'))
    (fun hs hl hty heq _ => .borrowShrStatic hs hl hty heq)
    (fun hs hnot hget hty heq _ => .borrowShrDynStatic (hstat_Ω _ _ hnot hs) hnot (hΓ_stat _ _ _ hs hget) hty heq)
    (fun _ ih hv => .loanShr (ih fun s hs => hv s (by simpa [SymVal.containsSym] using hs)))
    (fun hty hlen _ ih hv => .array hty hlen (ih fun _ hf _ hs => hv _ (by simp only [SymVal.containsSym]; exact hm_list hf hs)))
    (fun hty _ ih hv => .slice hty (ih fun _ hf _ hs => hv _ (by simp only [SymVal.containsSym]; exact hm_list hf hs)))
    (fun hty _ ih hv => .arrayAsSlice hty (ih fun _ hf _ hs => hv _ (by simp only [SymVal.containsSym]; exact hm_list hf hs)))
    (fun hty hlen _ ih hv => .sliceAsArray hty hlen (ih fun _ hf _ hs => hv _ (by simp only [SymVal.containsSym]; exact hm_list hf hs)))
    (fun _ heq ha ih hv => .tuple (ih fun _ hf _ hs => hv _ (by simp only [SymVal.containsSym]; exact hm_list hf hs)) heq ha)
    (fun _ heq ih hv => .pattern (ih hv) heq)
    (fun hf _ hp ih hv => .structAdt hf (ih fun _ hf' _ hs => hv _ (by simp only [SymVal.containsSym]; exact hm_list hf' hs)) hp)
    (fun hf _ hp ih hv => .enumAdt hf (ih fun _ hf' _ hs => hv _ (by simp only [SymVal.containsSym]; exact hm_list hf' hs)) hp)
    (fun _ _ => .nil _)
    (fun _ _ ih1 ih2 hv => .cons (ih1 (hv _ (.head _))) (ih2 fun g hg => hv g (.tail _ hg)))
    (fun _ => .nil) (fun _ ih hv => .single (ih (hv _ (.head _))))
    (fun _ _ ih1 ih2 hv => .cons (ih1 (hv _ (.head _))) (ih2 fun g hg => hv g (.tail _ hg)))
    u τ a heval hus
theorem AnonMutPayloads_update_setAnon
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin placePin' : BackSlotKey → List MrPlace)
    (Ω : SymState) {env₁ env₂ : SymExecEnv ctx}
    (anonApp? : LLBC.Unnamed → Option TyApp) (llbcAnon : LLBC.Unnamed → LLBCVal)
    {u : LLBC.Unnamed} {v_old v_new : SymVal} (hu : Ω.getAnon? u = some v_old)
    (hhead : AnonMutSlot env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig anonTy? placePin Ω env₁ anonApp? u v_old (llbcAnon u) ⊢@{IProp GF}
      AnonMutSlot env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig anonTy? placePin' (Ω.setAnon u v_new) env₂ anonApp? u v_new (llbcAnon u))
    (hpins : ∀ ℓ w τ_in, NestedInnerAddrPins (GF := GF) krate L env₁.innerOrigin placePin ℓ (fun _ => 0) w τ_in ⊢@{IProp GF}
      NestedInnerAddrPins (GF := GF) krate L env₂.innerOrigin placePin' ℓ (fun _ => 0) w τ_in)
    (hsr : ∀ ℓ τ a, slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a)
    (hev : ∀ w τ_in (a_in : ctx.carrier τ_in),
      (∀ s, w.containsSym s = true → ∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env₁.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω.setAnon u v_new) env₂.vals w τ_in a_in)
    (hvals_sym_bwd : ∀ s τ₀, (∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true) →
      env₂.vals s τ₀ = env₁.vals s τ₀)
    (hvals_symB_bwd : ∀ σ₀ τ_b a_b,
      (∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ symValContainsSymBTy σ₀ τ_b v₀) →
      env₂.vals σ₀ τ_b = some a_b → env₁.vals σ₀ τ_b = some a_b) :
    AnonMutPayloads env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig anonTy? placePin Ω env₁ anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig anonTy? placePin' (Ω.setAnon u v_new) env₂ anonApp? llbcAnon := by
  have hset_er : (Ω.eraseAnon u).setAnon u v_new = Ω.setAnon u v_new := eraseAnon_setAnon_eq Ω u v_new
  unfold AnonMutPayloads
  have hperm₁ := toAbs_extTreeMap_erase_cons_perm Ω.anons hu
  have hperm₂ := toAbs_extTreeMap_insert_none_perm (Ω.eraseAnon u).anons v_new (SymState.getAnon?_eraseAnon_self Ω u)
  refine (BigSepL.bigSepL_perm (PROP := IProp GF) hperm₁).1.trans ?_
  refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans ?_
  rw [← hset_er]
  refine .trans ?_ (BigSepL.bigSepL_perm (PROP := IProp GF) hperm₂).2
  rw [hset_er]
  refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2
  refine BI.sep_mono hhead (BigSepL.bigSepL_mono fun {_} {p} hm => ?_)
  rcases p with ⟨u', w'⟩
  have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
  simp only [Std.ExtTreeMap.getElem?_erase] at hm'
  by_cases huu : u' = u
  · subst huu; simp at hm'
  · have hu' : Ω.getAnon? u' = some w' := by simpa [SymState.getAnon?, Ne.symm huu] using hm'
    unfold AnonMutSlot; cases anonTy? u' <;> cases anonApp? u' <;> try exact .rfl
    exact AnonValMutPayloads_transport_pin env ctx bridge L γt U opaqueAdts sglobSig placePin placePin' w' _ (llbcAnon u') hpins hsr
      (fun w τ_in a_in hws => hev w τ_in a_in fun s hs => ⟨u', w', hu', hws s hs⟩)
      (fun s τ₀ hs => hvals_sym_bwd s τ₀ ⟨u', w', hu', hs⟩)
      (fun σ₀ τ_b a_b hb => hvals_symB_bwd σ₀ τ_b a_b ⟨u', w', hu', hb⟩)
end ValToSymPlugHelpers
/-! ## Section 2: `StateRelStepWithEnv.valToSym` & `StateRelStepWithEnv.valToSymB` Soundness -/
section ValToSymAndSymBSound
variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
theorem DropGlueRootSlot_elim_of_not_borrowMut_not_bot
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (F_1 : BorShrFracMap)
    (cfg : DropGlueRootSlotCfg env) {v : SymVal}
    (hnb : ∀ ℓ w, v ≠ .borrowMut ℓ w) (hnbot : ∀ t, v ≠ .bot t) :
    DropGlueRootSlot env L Γ Γ_symB S γt γf fr F_1 cfg (.live v) ⊢@{IProp GF} ⌜False⌝ := by
  unfold DropGlueRootSlot
  cases v with
  | borrowMut ℓ w => exact absurd rfl (hnb ℓ w)
  | bot t => exact absurd rfl (hnbot t)
  | _ => iintro ⟨_, _, %hf⟩; ipureintro; exact hf
theorem valToSym_transport_localLedger
    {env : HiTypeEnv T GF Eff pc} {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc} {Γ_symB₁ Γ_symB₂ : SymBValEnv}
    {S₁ S₂ : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {Ω₁ Ω₂ : SymState}
    {F_loc₁ F_loc₂ : LocalId → BorShrFracMap} {F_anon₁ F_anon₂ : LLBC.Unnamed → BorShrFracMap}
    {F_abs₁ F_abs₂ : AbsId → List AbsEntryFrac} {cs₁ cs₂ : List SymId}
    (l : LocalShrLoanLedger T GF Eff pc env L₁ Γ₁ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ cs₁)
    (tr : ∀ e ∈ l.entries, LocalShrLoanLedgerEntry T GF Eff pc env L₂ Γ₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂)
    (hroot : ∀ e he, (tr e he).ℓ_root = e.ℓ_root)
    (hret : ∀ e he, (tr e he).retTok = e.retTok)
    (hcov : ∀ ℓ_r, SymHoleHostedLoanShr Ω₂ ℓ_r → SymHoleHostedLoanShr Ω₁ ℓ_r) :
    ∃ l' : LocalShrLoanLedger T GF Eff pc env L₂ Γ₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂,
      (l.inv ⊢@{IProp GF} l'.inv) ∧
      (∀ e' ∈ l'.entries, ∃ e, ∃ he : e ∈ l.entries, e' = tr e he) := by
  let entries' := l.entries.attach.map fun p => tr p.1 p.2
  have hmap : entries'.map (·.ℓ_root) = l.entries.map (·.ℓ_root) := by
    dsimp only [entries']; rw [List.map_map]
    suffices h : ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc env L₁ Γ₁ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ cs₁))
        (tx : ∀ e ∈ xs, LocalShrLoanLedgerEntry T GF Eff pc env L₂ Γ₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂),
        (∀ e he, (tx e he).ℓ_root = e.ℓ_root) →
        (xs.attach.map fun p => (tx p.1 p.2).ℓ_root) = xs.map (·.ℓ_root) from h l.entries tr hroot
    intro xs; induction xs with | nil => intro _ _; rfl | cons e es ih =>
      intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr e (.head _)]
      exact congrArg _ (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx)))
  have hinv : l.inv ⊢@{IProp GF} ([∗list] e ∈ entries', e.retTok) := by
    unfold LocalShrLoanLedger.inv; dsimp only [entries']
    suffices h : ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc env L₁ Γ₁ Γ_symB₁ S₁ γt Ω₁ F_loc₁ F_anon₁ F_abs₁ cs₁))
        (tx : ∀ e ∈ xs, LocalShrLoanLedgerEntry T GF Eff pc env L₂ Γ₂ Γ_symB₂ S₂ γt Ω₂ F_loc₂ F_anon₂ F_abs₂ cs₂),
        (∀ e he, (tx e he).retTok = e.retTok) →
        ([∗list] e ∈ xs, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ (xs.attach.map fun p => tx p.1 p.2), e.retTok) from
      h l.entries tr hret
    intro xs; induction xs with | nil => intro _ _; exact .rfl | cons e es ih =>
      intro tx hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
      iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨He, Hes⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [He]; · rw [hr e (.head _)]; iexact He
      · iapply (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hr x (.tail _ hx))); iexact Hes
  have hcov' : ∀ ℓ_r, SymHoleHostedLoanShr Ω₂ ℓ_r → ∃ e ∈ entries', e.ℓ_root = ℓ_r := fun ℓ_r hr => by
    obtain ⟨e, he, rfl⟩ := l.covers ℓ_r (hcov ℓ_r hr)
    exact ⟨tr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, hroot e he⟩
  refine ⟨{ entries := entries', nodupRoot := hmap ▸ l.nodupRoot, covers := hcov' }, hinv, fun e' he' => ?_⟩
  simp only [entries', List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
  rcases he' with ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
private def symTyPatDepth : SymTy → Nat
  | .pattern b _ => symTyPatDepth b + 1
  | _ => 0
private theorem symTyPatDepth_eraseAllRegions : ∀ t : SymTy, symTyPatDepth t.eraseAllRegions = symTyPatDepth t
  | .pattern b _ => by
    unfold SymTy.eraseAllRegions; rw [SymTy.substRegion]; dsimp only [symTyPatDepth]
    exact congrArg (· + 1) (symTyPatDepth_eraseAllRegions b)
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => by
    unfold SymTy.eraseAllRegions; rw [SymTy.substRegion]; try rfl
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem evalSymVal_sym_alpha_transfer {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {vals : SymValEnv ctx}
    {σ_cur : SymId} {ty : SymTy}
    (hno_sl_arr : ∀ el len, ty = .slice el → vals σ_cur (.array el len) = none) :
    ∀ (τ : SymTy) (a : ctx.carrier τ),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω vals (.sym σ_cur ty) τ a →
      ∃ a_cur : ctx.carrier ty, vals σ_cur ty = some a_cur ∧ symTyPatDepth ty ≤ symTyPatDepth τ ∧
        (ty = τ → HEq a a_cur) ∧
        ∀ (Ω' : SymState) (σ' : SymId) (vals' : SymValEnv ctx), vals' σ' ty = some a_cur →
          EvalSymVal krate opaqueAdts ctx sglobSig Ω' vals' (.sym σ' ty) τ a := by
  intro τ; induction τ with
  | pattern base pat ih =>
    intro a hev; cases hev with
    | sym hget heqTy heq =>
      have hd : symTyPatDepth ty = symTyPatDepth (.pattern base pat) := by
        rw [← symTyPatDepth_eraseAllRegions ty, (eqUpToErasedRegions_iff _ _).mp heqTy, symTyPatDepth_eraseAllRegions]
      exact ⟨_, hget, Nat.le_of_eq hd, fun hEq => by subst hEq; rfl, fun _ _ _ hg' => .sym hg' heqTy heq⟩
    | pattern hbase heq =>
      obtain ⟨a_cur, hget, hd, _, hreb⟩ := ih _ hbase
      have hlt : symTyPatDepth ty < symTyPatDepth (.pattern base pat) := Nat.lt_succ_of_le hd
      exact ⟨a_cur, hget, Nat.le_of_lt hlt, fun hEq => by subst hEq; exact absurd hlt (Nat.lt_irrefl _),
        fun Ω' σ' vals' hg' => .pattern (hreb Ω' σ' vals' hg') heq⟩
  | array el len =>
    intro a hev; cases hev with
    | sym hget heqTy heq =>
      have hd : symTyPatDepth ty = 0 := by
        rw [← symTyPatDepth_eraseAllRegions ty, (eqUpToErasedRegions_iff _ _).mp heqTy, symTyPatDepth_eraseAllRegions]; rfl
      exact ⟨_, hget, Nat.le_of_eq hd, fun hEq => by subst hEq; rfl, fun _ _ _ hg' => .sym hg' heqTy heq⟩
    | symSliceAsArray hget _ _ =>
      exfalso; rw [hno_sl_arr _ len rfl] at hget; cases hget
  | scalar _ | tuple _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _ | rawPtr _ _
  | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
    intro a hev; cases hev with
    | sym hget heqTy heq =>
      have hd : symTyPatDepth ty = 0 := by
        rw [← symTyPatDepth_eraseAllRegions ty, (eqUpToErasedRegions_iff _ _).mp heqTy, symTyPatDepth_eraseAllRegions]; rfl
      exact ⟨_, hget, Nat.le_of_eq hd, fun hEq => by subst hEq; rfl, fun _ _ _ hg' => .sym hg' heqTy heq⟩
/-- Static `FunDecl` local-table coherence with `sc.localTy?` and `sc.dropRoot?` (`[P1-B112-2,3]`). -/
structure CharonFunStaticHoleWf (sc : CharonStateCtx T GF Eff pc krate fd) : Prop where
  body_ok :
    match fd.body with
    | none => True
    | some body =>
      (∀ (x : LocalId) l (τ_fd τ_x : SymTy),
        body.locals.find? (·.index == x) = some l →
        (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel l.ty).map (·.substRegion RegionVar.normalizeSig) = some τ_fd →
        (x ≠ 1 ∨ sc.dropRoot? = none) → sc.localTy? x = some τ_x → τ_x = τ_fd) ∧
      (∀ l (τ_fd : SymTy) (cfg : DropGlueRootSlotCfg sc.env),
        body.locals.find? (·.index == 1) = some l →
        (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel l.ty).map (·.substRegion RegionVar.normalizeSig) = some τ_fd →
        sc.dropRoot? = some cfg → τ_fd.stripPatterns = .rawPtr cfg.innerSymTy .Mut)
/-- Typed hole focus side-condition for `valToSym` (`[P1-3]`, `[P1-B112-2,3,5]`): asserts that at the active root of `h`, `toAbsCtxSubTy?` extracts a sub-type `τ_sub` matching `ty` up to erased regions (`ty.eqUpToErasedRegions τ_sub = true`), with zero `loanShr_ok`. -/
structure ValToSymHoleTyped (sc : CharonStateCtx T GF Eff pc krate fd)
    {γt : LLBCThreadId} {env_exec : SymExecEnv sc.ctx}
    (Ω : SymState) (wit : CharonStateWit sc γt Ω env_exec) (h : SymHole) (ty : SymTy) : Prop where
  local_ok :
    ∀ (x : LocalId) (C : SymValCtx) (τ_x : SymTy),
      h = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) → sc.localTy? x = some τ_x →
      (∀ ℓ C_in innerTy, C = .borrowMut ℓ C_in → ovsStripPatterns τ_x ≠ .rawPtr innerTy .Mut) →
      ∃ τ_sub, toAbsCtxSubTy? sc.env.krate C τ_x = some τ_sub ∧ ty.eqUpToErasedRegions τ_sub = true
  dropRoot_ok :
    ∀ (ℓ : LLBC.Loan) (C_in : SymValCtx) (cfg : DropGlueRootSlotCfg sc.env),
      h = .localHole 1 (.borrowMut ℓ C_in) → sc.dropRoot? = some cfg →
      ∃ τ_sub, toAbsCtxSubTy? sc.env.krate C_in cfg.innerSymTy = some τ_sub ∧ ty.eqUpToErasedRegions τ_sub = true
  anon_ok :
    ∀ (u : LLBC.Unnamed) (C : SymValCtx) (τ_u : SymTy),
      h = .anonHole u C → wit.anonTy? u = some τ_u →
      ∃ τ_sub, toAbsCtxSubTy? sc.env.krate C τ_u = some τ_sub ∧ ty.eqUpToErasedRegions τ_sub = true
/-- Derive `ValToSymHoleTyped` unconditionally from `CharonFunStaticHoleWf` and 5-arg `fdHoleMatchesStaticTy` (`[P1-B112-2,3,5]`). -/
theorem ValToSymHoleTyped.of_fdHoleMatchesStaticTy
    {sc : CharonStateCtx T GF Eff pc krate fd} (hstat : CharonFunStaticHoleWf sc)
    {γt : LLBCThreadId} {env_exec : SymExecEnv sc.ctx}
    {Ω : SymState} (wit : CharonStateWit sc γt Ω env_exec) {h : SymHole} {ty : SymTy}
    (hmatch : fdHoleMatchesStaticTy krate sc.ctx.aliasFuel fd h ty = true) :
    ValToSymHoleTyped sc Ω wit h ty where
  local_ok x C τ_x hh hndg hty_x hnot_raw := by
    subst hh; unfold fdHoleMatchesStaticTy at hmatch; have hbo := hstat.body_ok
    cases hbody : fd.body <;> simp only [hbody] at hmatch hbo; · cases hmatch
    rename_i body; cases hfl : body.locals.find? (·.index == x) <;> simp only [hfl] at hmatch; · cases hmatch
    rename_i l; cases hτ : (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel l.ty).map (·.substRegion RegionVar.normalizeSig) <;>
      simp only [hτ] at hmatch; · cases hmatch
    rename_i τ_fd; obtain rfl : τ_x = τ_fd := hbo.1 x l τ_fd τ_x hfl hτ hndg hty_x
    have hsub_ok : ∃ τ_sub, fdValCtxSubTy? krate C τ_x = some τ_sub ∧ ty.eqUpToErasedRegions τ_sub = true := by
      have hfin : (match fdValCtxSubTy? krate C τ_x with | some τ_sub => ty.eqUpToErasedRegions τ_sub | none => false) = true →
          ∃ τ_sub, fdValCtxSubTy? krate C τ_x = some τ_sub ∧ ty.eqUpToErasedRegions τ_sub = true := fun hm => by
        cases hsub : fdValCtxSubTy? krate C τ_x <;> simp [hsub] at hm; exact ⟨_, rfl, hm⟩
      cases hx1 : (x == 1)
      · simp only [hx1] at hmatch; exact hfin hmatch
      · cases hsp : τ_x.stripPatterns <;> try (simp only [hx1, hsp] at hmatch; exact hfin hmatch)
        rename_i innerTy rk; cases rk with
        | Shared => simp only [hx1, hsp] at hmatch; exact hfin hmatch
        | Mut =>
          cases hC : C with
          | borrowMut ℓ C_in =>
            exact False.elim (hnot_raw ℓ C_in innerTy hC (stripPatterns_eq_ovsStripPatterns τ_x ▸ hsp))
          | _ => rw [hC] at hfin; simp only [hx1, hsp, hC] at hmatch; exact hfin hmatch
    obtain ⟨τ_sub, hsub, hm⟩ := hsub_ok
    exact ⟨τ_sub, sc.henv_krate.symm ▸ fdValCtxSubTy?_imp_toAbsCtxSubTy? hsub, hm⟩
  dropRoot_ok ℓ C_in cfg hh hcfg := by
    subst hh; unfold fdHoleMatchesStaticTy at hmatch; have hbo := hstat.body_ok
    cases hbody : fd.body <;> simp only [hbody] at hmatch hbo; · cases hmatch
    rename_i body; cases hfl : body.locals.find? (·.index == 1) <;> simp only [hfl] at hmatch; · cases hmatch
    rename_i l; cases hτ : (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel l.ty).map (·.substRegion RegionVar.normalizeSig) <;>
      simp only [hτ] at hmatch; · cases hmatch
    rename_i τ_fd; simp only [beq_self_eq_true, hbo.2 l τ_fd cfg hfl hτ hcfg] at hmatch
    cases hsub : fdValCtxSubTy? krate C_in cfg.innerSymTy <;> simp only [hsub] at hmatch; · cases hmatch
    exact ⟨_, sc.henv_krate.symm ▸ fdValCtxSubTy?_imp_toAbsCtxSubTy? hsub, hmatch⟩
  anon_ok _ _ _ hh _ := by subst hh; unfold fdHoleMatchesStaticTy at hmatch; cases hbody : fd.body <;> simp [hbody] at hmatch
private theorem OwnValLoanFrac_borrowMut_not_rawPtr
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (C : SymValCtx) (v : SymVal) (τ_x : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v) τ_x v_llbc ⊢@{IProp GF}
      ⌜∀ ℓ C_in innerTy, C = .borrowMut ℓ C_in → ovsStripPatterns τ_x ≠ .rawPtr innerTy .Mut⌝ ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v) τ_x v_llbc := by
  by_cases hr : ∃ ℓ C_in innerTy, C = .borrowMut ℓ C_in ∧ ovsStripPatterns τ_x = .rawPtr innerTy .Mut
  · rcases hr with ⟨ℓ, C_in, innerTy, rfl, hsp⟩
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc
      (ovs_not_leaf_of_container (.inr (.inl ⟨_, _, rfl⟩))) τ_x).1.trans ?_
    rw [hsp]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · iintro H; isplitr; { ipureintro; exact fun ℓ C_in innerTy hc hs => hr ⟨ℓ, C_in, innerTy, hc, hs⟩ }; iexact H
private theorem OwnLocalSlots_erase_insert_sym
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (F_loc : LocalId → BorShrFracMap) (llbcLoc : LocalId → LLBCVal)
    (Ω : SymState) (σ : SymId) (H_τ : HiTyRel T GF Eff pc) (a_hi : H_τ.HiTy) (x₀ : LocalId)
    (hσ_not_slot : ∀ y (s : LocalSlot), Ω.getLocal? y = some s → s.containsSym σ = false)
    (hfr_sb_or : ∀ σ₀ e₀, Γ_symB.get? σ₀ = some e₀ →
      ¬ (e₀.valSym.containsSym σ = true ∨ e₀.inner.containsPlainSym σ = true)) :
    iprop([∗list] p ∈ (Ω.locals.erase x₀).toList, OwnLocalSlot sc.env L Γ Γ_symB S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc p.1 p.2) ⊢@{IProp GF}
    iprop([∗list] p ∈ (Ω.locals.erase x₀).toList, OwnLocalSlot sc.env L (Γ.insert σ H_τ a_hi) Γ_symB S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc sc.dropRoot? llbcLoc p.1 p.2) := by
  apply BigSepL.bigSepL_mono; intro _ ⟨y, s⟩ hm
  have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
  rw [Std.ExtTreeMap.getElem?_erase] at hm'
  by_cases hyx : y = x₀
  · subst hyx; simp at hm'
  · have hy : Ω.getLocal? y = some s := by simpa [SymState.getLocal?, Ne.symm hyx] using hm'
    exact (OwnLocalSlot_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? llbcLoc y s
      (fun _ _ _ => rfl) (fun _ _ => rfl)
      (fun σ' hs' => SymValTypedEnv.get?_insert_ne _ (fun heq => by subst heq; rw [hσ_not_slot y s hy] at hs'; cases hs') H_τ a_hi)
      (fun _ _ _ _ => rfl)
      (fun σ₀ e₀ _ _ _ hgB => ⟨fun _ _ => rfl, fun σ' hs' => SymValTypedEnv.get?_insert_ne _ (fun heq => by subst heq; exact hfr_sb_or σ₀ e₀ hgB hs') H_τ a_hi, fun _ _ => rfl⟩)
      (fun _ _ _ _ => rfl) (fun _ _ => rfl)).2
/-- Soundness of `StateRelStepWithEnv.valToSym` against 20-conjunct Phase-2 `CharonStateInterp`. -/
theorem CharonStateInterp_valToSym_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hread : h.read? Ω = some v) (hnoLB : v.hasNoLoansOrBorrows = true)
    (hplain : v.isPlain = true) (hnoBorTy : ty.hasBorrows = false)
    (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true) (hfresh : Ω.SymFresh σ)
    (hwrite : h.write? Ω (.sym σ ty) = some Ω')
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v ty a)
    (hpbr : ∀ wit : CharonStateWit sc γt Ω env_exec, StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      (∀ σ₀ e₀, wit.Γ_symB.get? σ₀ = some e₀ → e₀.valSym.containsSym σ = false) → PlainValBridge krate sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglobSig Ω wit.Γ wit.Γ_symB wit.L wit.S γt env_exec h v σ ty)
    (hsub_ty : ∀ wit : CharonStateWit sc γt Ω env_exec, ValToSymHoleTyped sc Ω wit h ty)
    (hnotInShr_or_sym : h.insideLoanShr = false ∨
      ∃ σ_cur, v = .sym σ_cur ty ∧ ∀ el len, ty = .slice el → env_exec.vals σ_cur (.array el len) = none)
    (hbdp : ∀ (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal),
      BoxDerefTargetPreserved llbcLoc llbcLoc llbcAnon llbcAnon Ω Ω')
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired,
        extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
        extPin Ω' L S slotRes U edges ectx F_abs shrReqs extShrRetired)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match valOf env_exec with | some a => pure (env_exec.insertVal σ ty a) | none => Aeneas.ITree.ub "missing valToSym value") Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env' extPin ∗ Ψ env' := by
  iintro Hinterp Hpool Hwp
  icases (CharonStateInterp_evacuateComplSym sc γt γf fr Ω env_exec hfresh extPin) $$ Hinterp with ⟨%wit₀, %hnot_comp0, Hbody₀⟩
  icases (CharonStateInterpBody_evacuateSyms sc γt γf fr Ω env_exec wit₀ [σ] extPin) $$ Hbody₀ with
    ⟨%wit, %⟨hevac_sb, _, _, _, _, _, _, _, _, _, hcomp_eq, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, Hbody⟩
  have hnot_comp : σ ∉ wit.complSyms := hcomp_eq ▸ hnot_comp0
  have hfr_sb : ∀ σ₀ e₀, wit.Γ_symB.get? σ₀ = some e₀ →
      e₀.valSym.containsSym σ = false ∧ ∀ τ₀, ¬ e₀.inner.ContainsPlainSymTy σ τ₀ :=
    fun σ₀ e₀ hg => hevac_sb σ₀ e₀ hg σ (.head _)
  have hfr_sb_or : ∀ σ₀ e₀, wit.Γ_symB.get? σ₀ = some e₀ →
      ¬ (e₀.valSym.containsSym σ = true ∨ e₀.inner.containsPlainSym σ = true) := fun σ₀ e₀ hg hor => by
    have hval_ty : ∀ w : SymVal, w.hasNoSymB = true → w.containsSym σ = true → ∃ τ₀, symValContainsSymTy σ τ₀ w := by
      intro w; induction w using SymVal.ind with
      | sym s τ₀ => intro _ hs; simp only [SymVal.containsSym, beq_iff_eq] at hs; subst hs; exact ⟨τ₀, .sym⟩
      | symB _ _ => intro hns; simp [SymVal.hasNoSymB] at hns
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        intro hns hs; obtain ⟨τ₀, ht⟩ := ih (by simpa [SymVal.hasNoSymB] using hns) (by simpa [SymVal.containsSym] using hs)
        exact ⟨τ₀, by first | exact .box ht | exact .borrowMut ht | exact .loanShr ht⟩
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        intro hns hs; have hns' := ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hns)
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hs
        rcases hs with ⟨f, hf, hsf⟩; obtain ⟨τ₀, ht⟩ := ih f hf (hns' f hf) hsf
        exact ⟨τ₀, by first | exact .tuple hf ht | exact .variant hf ht | exact .array hf ht | exact .slice hf ht⟩
      | _ => intro _ hs; simp [SymVal.containsSym] at hs
    have hsnap_ty : ∀ s : SymBInnerSnap, s.containsPlainSym σ = true → ∃ τ₀, s.ContainsPlainSymTy σ τ₀ := by
      intro s; induction s using SymBInnerSnap.ind with
      | none => intro hs; simp at hs
      | shr v_in _ sub hns _ _ ih =>
        intro hs; simp only [SymBInnerSnap.containsPlainSym, Bool.or_eq_true] at hs
        rcases hs with hv | hsub
        · obtain ⟨τ₀, ht⟩ := hval_ty v_in hns hv
          exact ⟨τ₀, by unfold SymBInnerSnap.ContainsPlainSymTy; rw [SymBInnerContainsSymTy]; exact Or.inl ht⟩
        · obtain ⟨τ₀, ht⟩ := ih hsub
          exact ⟨τ₀, by unfold SymBInnerSnap.ContainsPlainSymTy; rw [SymBInnerContainsSymTy]; exact Or.inr ht⟩
      | fields ss ih =>
        intro hs; simp only [SymBInnerSnap.containsPlainSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hs
        rcases hs with ⟨s', hs', hc'⟩; obtain ⟨τ₀, ht⟩ := ih s' hs' hc'
        exact ⟨τ₀, by unfold SymBInnerSnap.ContainsPlainSymTy; rw [SymBInnerContainsSymTy]; exact ⟨s', hs', ht⟩⟩
    rcases hor with h1 | h2
    · rw [(hfr_sb σ₀ e₀ hg).1] at h1; cases h1
    · obtain ⟨τ₀, hcp⟩ := hsnap_ty e₀.inner h2
      exact (hfr_sb σ₀ e₀ hg).2 τ₀ hcp
  unfold CharonStateInterpBody
  icases Hbody with ⟨%hwf, %hcoh, %hinj,
    %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have pbr := hpbr wit hwf hcoh (fun σ₀ e₀ hg => (hfr_sb σ₀ e₀ hg).1)
  have hbdp_w := hbdp wit.llbcLoc wit.llbcAnon
  obtain ⟨a_l1, ha_ev⟩ := pbr.eval_exists
  rw [(hval env_exec a_l1).mpr ha_ev, Aeneas.ITree.wpWith_pure] at *; imod Hwp with Hψ
  let env' := env_exec.insertVal σ ty a_l1
  let vals_symB' := wit.vals_symB.syncAndInsert env_exec.vals σ ty a_l1
  have hwf_rel : StateRelStepRel krate sc.opaqueAdts Ω (.valToSym h σ ty) Ω' :=
    .valToSym hread hnoLB hplain hnoBorTy hty hfresh hwrite
  have hwf' := StateWF.stateRelStep hwf hwf_rel
  have hno_v := SymVal.hasNoLoansOrBorrows_true_imp v hnoLB
  have hnoShr_v : ∀ ℓ, v.containsLoanShr ℓ = false := fun ℓ => Bool.eq_false_iff.mpr fun hc => by
    rw [← mem_shrLoansInVal_iff, hno_v.2.1] at hc; cases hc
  have hnoBM_v : ∀ ℓ, v.containsBorrowMut ℓ = false := fun ℓ => Bool.eq_false_iff.mpr fun hc => by
    rw [← mem_mutBorrowsInVal_iff, hno_v.2.2.1] at hc; cases hc
  have hno_sym : ∀ ℓ, (SymVal.sym σ ty).containsLoanShr ℓ = false ∧ (SymVal.sym σ ty).containsLoanMut ℓ = false ∧
      (SymVal.sym σ ty).containsBorrowShr ℓ = false ∧ (SymVal.sym σ ty).containsBorrowRes ℓ = false ∧
      (SymVal.sym σ ty).containsLoan ℓ = false ∧ (SymVal.sym σ ty).containsBorrowMut ℓ = false :=
    fun _ => ⟨by simp [SymVal.containsLoanShr], by simp [SymVal.containsLoanMut],
      by simp [SymVal.containsBorrowShr], by simp [SymVal.containsBorrowRes],
      by simp [SymVal.containsLoan], by simp [SymVal.containsBorrowMut]⟩
  have hpres_loans := write?_preserve_loans_valToSym hread hwrite hnoShr_v (fun ℓ => (hno_sym ℓ).1) (fun ℓ => (hno_sym ℓ).2.1)
  have hpres_shr_res := write?_shrLeaf_and_res_rev hread hwrite (fun ℓ => (hno_sym ℓ).2.2.1) (fun ℓ => (hno_sym ℓ).2.2.2.1)
  have hfind_pres := write?_findLoanShr?_valToSym hwf'.partialWF.uniqueLoanDefs hread hwrite hnoShr_v (fun ℓ => (hno_sym ℓ).1) (fun ℓ => (hno_sym ℓ).2.1)
  have hsn_sym : ∀ ℓ sn t_loan, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ sn) → ∀ s, sn.containsSym s = true → s ≠ σ :=
    fun _ _ _ _ ht hrd _ hs => symHole_read?_containsSym_fresh hfresh hrd (by simpa [SymVal.containsSym] using hs) ht
  have hvals_ne : ∀ s, s ≠ σ → ∀ τ' a', env_exec.vals s τ' = some a' → env'.vals s τ' = some a' :=
    fun s hs τ' a' hg => by simpa [env', SymExecEnv.insertVal, SymValEnv.insert_ne _ ty τ' a_l1 (Or.inl hs)] using hg
  have hfr_c : ¬ ((∃ x w, Ω.getLocal? x = some (.live w) ∧ w.containsSym σ = true) ∨
      (∃ u w, Ω.getAnon? u = some w ∧ w.containsSym σ = true) ∨
      (∃ A ∈ Ω.abs, (A.entries.any fun e => e.containsSym σ) = true)) :=
    fun hc => (SymState.SymFresh_iff_not_mem_allSyms Ω σ).mp hfresh ((mem_allSyms_iff_containsSym Ω σ).mpr hc)
  have hσ_not_ctx : σ ∉ symsInCtx h.ctx := fun hm => hfr_c (by
    rcases cntWrite?_root_replace hread hwrite with ⟨x₀, _, _, hx₀, hr_eq, _⟩ | ⟨u₀, _, _, hu₀, hr_eq, _⟩
    · exact Or.inl ⟨x₀, _, hx₀, hr_eq ▸ containsSym_plug_of_mem_symsInCtx v hm⟩
    · exact Or.inr (Or.inl ⟨u₀, _, hu₀, hr_eq ▸ containsSym_plug_of_mem_symsInCtx v hm⟩))
  have hσ_not_slot : ∀ y (s : LocalSlot), Ω.getLocal? y = some s → s.containsSym σ = false := fun y s hy =>
    Bool.eq_false_iff.mpr fun hc => hfr_c (by cases s with | dead _ => cases hc | live w => exact Or.inl ⟨y, w, hy, hc⟩)
  have hσ_not_anon : ∀ u' w, Ω.getAnon? u' = some w → w.containsSym σ = false := fun u' w hu =>
    Bool.eq_false_iff.mpr fun hc => hfr_c (Or.inr (Or.inl ⟨u', w, hu, hc⟩))
  have hσ_not_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsSym σ = false := fun A hA e he =>
    Bool.eq_false_iff.mpr fun hc => hfr_c (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩))
  have hstatic_eq : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hwrite
  have hσ_not_v : v.containsSym σ = false := Bool.eq_false_iff.mpr fun hc =>
    symHole_read?_containsSym_fresh hfresh (t := .symHole h) hread hc rfl rfl
  have hno_res_v : ∀ ℓ', v.containsBorrowRes ℓ' = false := fun ℓ' => Bool.eq_false_iff.mpr fun hc => by
    rw [← mem_resBorrowsInVal_iff, hno_v.2.2.2.2.1] at hc; cases hc
  have hnoBShr_v : ∀ ℓ', v.containsBorrowShr ℓ' = false := fun ℓ' => Bool.eq_false_iff.mpr fun hc => by
    rw [← mem_shrBorrowsInVal_iff, hno_v.2.2.2.1] at hc; cases hc
  have hsub_w := hsub_ty wit
  have hrep_in_Ω' : h.insideLoanShr = true →
      ∀ (Ω_ev : SymState) τ₀ (a₀ : sc.ctx.carrier τ₀),
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_ev env'.vals v τ₀ a₀ →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_ev env'.vals (.sym σ ty) τ₀ a₀ := fun hin Ω_ev τ₀ a₀ hev_v => by
    rcases hnotInShr_or_sym with hfalse | ⟨σ_cur, hv_eq, hno_sl_arr⟩
    · rw [hfalse] at hin; cases hin
    · subst hv_eq
      have hv_in_Ω : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (.sym σ_cur ty) τ₀ a₀ :=
        EvalSymVal_congr_noBorShr sc.ctx sc.sglobSig (· ≠ σ)
          (fun s hs τ' a' hg => by simpa [env', SymExecEnv.insertVal, SymValEnv.insert_ne _ ty τ' a_l1 (Or.inl hs)] using hg)
          hev_v hnoBShr_v hno_res_v (fun s hs heq => by subst heq; rw [hσ_not_v] at hs; cases hs)
      obtain ⟨a_cur, hget_cur, _, hself, _⟩ := evalSymVal_sym_alpha_transfer hno_sl_arr ty a_l1 ha_ev
      obtain ⟨a_cur', hget_cur', _, _, hreb⟩ := evalSymVal_sym_alpha_transfer hno_sl_arr τ₀ a₀ hv_in_Ω
      have ha_eq : a_cur' = a_l1 := Option.some.inj (hget_cur'.symm.trans ((eq_of_heq (hself rfl)) ▸ hget_cur))
      exact hreb Ω_ev σ env'.vals (by rw [ha_eq]; simp [env', SymExecEnv.insertVal])
  obtain ⟨H_τ, hres_ty, hbr_disj⟩ := pbr.to_ownRel a_l1 ha_ev
  have hvals_anon_bwd : ∀ s τ₀, (∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true) →
      env'.vals s τ₀ = env_exec.vals s τ₀ := fun s τ₀ ⟨u₀, v₀, hu₀, hs₀⟩ => by
    have hne : s ≠ σ := fun heq => by subst heq; rw [hσ_not_anon u₀ v₀ hu₀] at hs₀; cases hs₀
    simp [env', SymExecEnv.insertVal, SymValEnv.insert_ne _ ty τ₀ a_l1 (Or.inl hne)]
  have hvalsB_anon_bwd : ∀ σ₀ τ_b a_b,
      (∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ v₀.containsSymB σ₀ = true) →
      env'.vals σ₀ τ_b = some a_b → env_exec.vals σ₀ τ_b = some a_b := fun σ₀ τ_b a_b ⟨u₀, v₀, hu₀, hb₀⟩ hg => by
    have hne : σ₀ ≠ σ := fun heq => by
      subst heq; have hcs := os_val_containsSym_of_containsSymB v₀ hb₀
      rw [hσ_not_anon u₀ v₀ hu₀] at hcs; cases hcs
    simpa [env', SymExecEnv.insertVal, SymValEnv.insert_ne _ ty τ_b a_l1 (Or.inl hne)] using hg
  have hvalsB_ty_bwd : ∀ σ₀ τ_b a_b,
      (∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ symValContainsSymBTy σ₀ τ_b v₀) →
      env'.vals σ₀ τ_b = some a_b → env_exec.vals σ₀ τ_b = some a_b := fun σ₀ τ_b a_b ⟨u₀, v₀, hu₀, hb₀⟩ =>
    hvalsB_anon_bwd σ₀ τ_b a_b ⟨u₀, v₀, hu₀, os_containsSymB_of_symValContains hb₀⟩
  have hctx_of_notin : ∀ (a_hi : H_τ.HiTy) (C_i : SymValCtx), σ ∉ symsInCtx C_i →
      OvsCtxPreserves C_i wit.L wit.L wit.Γ (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.Γ_symB wit.S wit.S := fun a_hi C_i hnc =>
    ⟨fun _ _ => rfl, fun s hs => SymValTypedEnv.get?_insert_ne _ (fun heq => by subst heq; exact hnc hs) H_τ a_hi,
     fun _ _ => rfl, fun σ₀ e₀ _ hgB =>
      ⟨fun _ _ => rfl, fun s' hs' => SymValTypedEnv.get?_insert_ne _ (fun heq => by subst heq; exact hfr_sb_or σ₀ e₀ hgB hs') H_τ a_hi, fun _ _ => rfl⟩,
     fun _ _ => rfl⟩
  have hplug_root : ∀ (C_i : SymValCtx) (F₀ : BorShrFracMap) (τ₀ : SymTy) (v_llbc : LLBCVal),
      (h.insideLoanShr = false → C_i.insideLoanShr = false) →
      (∃ τ_expect, toAbsCtxSubTy? sc.env.krate C_i τ₀ = some τ_expect ∧ ty.eqUpToErasedRegions τ_expect = true) →
      σ ∉ symsInCtx C_i →
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F₀ (C_i.plug v) τ₀ v_llbc ⊢@{IProp GF}
        ∃ a_hi : H_τ.HiTy, ⌜sc.bridge.rel ty H_τ hres_ty a_l1 a_hi ∧
          (h.insideLoanShr = true → ∀ (F_s : BorShrFracMap) (τ_s : SymTy) (v_s : LLBCVal),
            OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s v τ_s v_s ⊢@{IProp GF}
              OwnValLoanFrac sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt F_s (.sym σ ty) τ_s v_s)⌝ ∗
          OwnValLoanFrac sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt F₀ (C_i.plug (.sym σ ty)) τ₀ v_llbc :=
    fun C_i F₀ τ₀ v_llbc hcin hsub_i hnc => by
      rcases hbr_disj with ⟨hnotIn, hown_ex⟩ | ⟨a_hi, hbr_rel, hown_all⟩
      · refine (OwnValLoanFrac_plug_valToSym_exist sc.env wit.L wit.Γ wit.Γ_symB wit.S γt hown_ex C_i F₀ τ₀ v_llbc
          (hcin hnotIn) hsub_i (fun a => hctx_of_notin a C_i hnc)).trans ?_
        iintro ⟨%a_hi, %hrel, Hfr⟩; iexists a_hi; isplitr
        · ipureintro; exact ⟨hrel, fun ht => by rw [hnotIn] at ht; cases ht⟩
        · iexact Hfr
      · iintro Hfr; iexists a_hi; isplitr
        · ipureintro; exact ⟨hbr_rel, fun _ => hown_all⟩
        · iapply (OwnValLoanFrac_plug_valToSym_gen sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (P := fun _ => True)
            (fun F_s τ_s v_s _ => hown_all F_s τ_s v_s) C_i F₀ τ₀ v_llbc (Or.inl fun _ => trivial) (hctx_of_notin a_hi C_i hnc))
          iexact Hfr
  have hev_an : ∀ (w : SymVal) (τ_in : SymTy) (a_in : sc.ctx.carrier τ_in),
      (∀ s, w.containsSym s = true → ∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ v₀.containsSym s = true) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w τ_in a_in := fun _ _ _ hsym he1 =>
    EvalSymVal_valToSym sc.ctx sc.sglobSig (· ≠ σ) (fun _ hs => hvals_ne _ hs) (fun _ _ _ _ h => h)
      (fun ℓ ty_s _ hst => by simpa [SymState.getStaticLoan?, hstatic_eq] using hst)
      (h := h) hnoShr_v hsn_sym hfind_pres (fun h_inShr τ₀ a₀ hev0 => hrep_in_Ω' h_inShr Ω' τ₀ a₀ hev0) he1
      fun s hs heq => by subst heq; obtain ⟨u₀, v₀, hu₀, hs₀⟩ := hsym s hs; rw [hσ_not_anon u₀ v₀ hu₀] at hs₀; cases hs₀
  have hloc_rest_step : ∀ (a_hi : H_τ.HiTy) (x₀ : LocalId),
      iprop([∗list] p ∈ (Ω.locals.erase x₀).toList, OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc p.1 p.2) ⊢@{IProp GF}
      iprop([∗list] p ∈ (Ω.locals.erase x₀).toList, OwnLocalSlot sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc p.1 p.2) :=
    fun a_hi x₀ => OwnLocalSlots_erase_insert_sym sc γt γf fr wit.L wit.Γ wit.Γ_symB wit.S wit.F_loc wit.llbcLoc Ω σ H_τ a_hi x₀ hσ_not_slot hfr_sb_or
  have han_poly_mut_step : ∀ (a_hi : H_τ.HiTy), Ω'.anons = Ω.anons →
      iprop(OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
        OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon) ⊢@{IProp GF}
      iprop(OwnAnonSlots sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω' ∗
        OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω' ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env' wit.anonApp? wit.llbcAnon) :=
    fun a_hi han_eq => by
      iintro ⟨Ha, Hp, Hm⟩
      isplitl [Ha]
      · rw [show OwnAnonSlots sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω' =
            OwnAnonSlots sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω by
          unfold OwnAnonSlots; rw [han_eq]]
        iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon Ω (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
          (fun u' w hu' σ' hs' => SymValTypedEnv.get?_insert_ne _ (fun heq => by subst heq; rw [hσ_not_anon u' w hu'] at hs'; cases hs') H_τ a_hi)
          (fun _ _ _ _ _ => rfl)
          (fun _ _ _ σ₀ e₀ _ hgB => ⟨fun _ _ => rfl, fun σ' hs' => SymValTypedEnv.get?_insert_ne _ (fun heq => by subst heq; exact hfr_sb_or σ₀ e₀ hgB hs') H_τ a_hi, fun _ _ => rfl⟩)
          (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).2; iexact Ha
      isplitl [Hp]; · rw [OwnAnonPolyVals_absPerm sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon han_eq]; iexact Hp
      · iapply (AnonMutPayloads_transport_same_anons sc.env sc.ctx sc.bridge wit.L γt (slotRes₁ := wit.slotRes) (slotRes₂ := wit.slotRes) wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin wit.placePin (Ω₁ := Ω) (Ω₂ := Ω') (env₁ := env_exec) (env₂ := env') wit.anonApp? wit.llbcAnon han_eq (fun _ _ _ => .rfl) (fun _ _ _ => .rfl) hev_an hvals_anon_bwd hvalsB_ty_bwd)
        iexact Hm
  have hslot_step :
      iprop(OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
        OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon) ⊢@{IProp GF}
      ∃ a_hi : H_τ.HiTy, ⌜sc.bridge.rel ty H_τ hres_ty a_l1 a_hi ∧
          (h.insideLoanShr = true → ∀ (F_s : BorShrFracMap) (τ_s : SymTy) (v_s : LLBCVal),
            OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s v τ_s v_s ⊢@{IProp GF}
              OwnValLoanFrac sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt F_s (.sym σ ty) τ_s v_s)⌝ ∗
        OwnLocalSlots sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω' ∗
        OwnAnonSlots sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω' ∗
        OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω' ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env' wit.anonApp? wit.llbcAnon := by
    iintro ⟨Hloc', Han', Hpoly', HanonMut'⟩
    rcases cntWrite?_root_replace hread hwrite with ⟨x, v_root, hhx, hx, hr_eq, hΩ'⟩ | ⟨u, v_root, hhu, hu, hr_eq, hΩ'⟩ <;> subst hΩ'
    · cases h with
      | anonHole _ _ => cases hhx
      | localHole x' C_loc =>
      simp only [SymHole.localHole.injEq, SymHole.ctx] at hhx hr_eq hσ_not_ctx; rcases hhx with ⟨hxeq, _⟩; subst x'
      rw [show (SymHole.localHole x C_loc).ctx = C_loc from rfl] at han_poly_mut_step ⊢
      icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).1 $$ Hloc' with ⟨Hx, Hloc_rest⟩
      by_cases hdg : x = 1 ∧ sc.dropRoot?.isSome = true
      · obtain ⟨rfl, hdr⟩ := hdg
        cases hcfg : sc.dropRoot? with
        | none => rw [hcfg] at hdr; cases hdr
        | some cfg =>
          irevert Hx; rw [OwnLocalSlot_dropRoot_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc cfg wit.llbcLoc (.live v_root), hr_eq]
          iintro ⟨%hll1, Hdg⟩
          cases hctx : C_loc with
          | hole =>
            irevert Hdg; rw [show SymValCtx.hole.plug v = v from rfl]; iintro Hdg
            iexfalso
            iapply (DropGlueRootSlot_elim_of_not_borrowMut_not_bot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr (wit.F_loc 1) cfg (v := v)
              (fun ℓ' w' heq => by subst heq; simp [SymVal.isPlain] at hplain)
              (fun t heq => by subst heq; simp [SymVal.isPlain] at hplain))
            iexact Hdg
          | borrowMut ℓ C_in =>
            rw [hctx] at hσ_not_ctx han_poly_mut_step hplug_root; rw [hcfg] at hloc_rest_step
            rw [show (SymValCtx.borrowMut ℓ C_in).plug (.sym σ ty) = .borrowMut ℓ (C_in.plug (.sym σ ty)) from rfl] at han_poly_mut_step ⊢
            irevert Hdg; rw [show (SymValCtx.borrowMut ℓ C_in).plug v = .borrowMut ℓ (C_in.plug v) from rfl]; iintro Hdg
            have hσ_in : σ ∉ symsInCtx C_in := fun hm => hσ_not_ctx (by simpa [symsInCtx, collectInCtx] using hm)
            icases (DropGlueRootSlot_live_borrowMut_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr (wit.F_loc 1) cfg ℓ (C_in.plug v)).1 $$ Hdg with
              ⟨Hphys, #Haddr, %hℓ_eq, %v_in_llbc, Hpl_t, Hfr_t⟩
            icases (hplug_root C_in (wit.F_loc 1) cfg.innerSymTy v_in_llbc
              (by simp [SymHole.insideLoanShr, SymHole.ctx, SymValCtx.insideLoanShr])
              (hsub_w.dropRoot_ok ℓ C_in cfg (congrArg (SymHole.localHole 1) hctx) hcfg) hσ_in) $$ Hfr_t with
              ⟨%a_hi, %ha_spec, Hfr_t'⟩
            ihave Hdg' := (DropGlueRootSlot_live_borrowMut_iff sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt γf fr (wit.F_loc 1) cfg ℓ (C_in.plug (.sym σ ty))).2 $$ [Hphys Hpl_t Hfr_t']
            · isplitl [Hphys]; · iexact Hphys
              isplitr; · iexact Haddr
              isplitr; · ipureintro; exact hℓ_eq
              iexists v_in_llbc; iframe Hpl_t Hfr_t'
            ihave Hloc_rest' := (hloc_rest_step a_hi 1) $$ Hloc_rest
            ihave Hloc_fin := (OwnLocalSlots_update_of_erased sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc (some cfg) wit.llbcLoc Ω (.live (.borrowMut ℓ (C_in.plug (.sym σ ty)))) hx).1 $$ [Hdg' Hloc_rest']
            · isplitl [Hdg']
              · rw [OwnLocalSlot_dropRoot_eq]; isplitr
                · ipureintro; exact hll1
                · iexact Hdg'
              · iexact Hloc_rest'
            ihave ⟨Han_fin, Hpoly_fin, HanonMut_fin⟩ := (han_poly_mut_step a_hi rfl) $$ [Han' Hpoly' HanonMut']
            · iframe Han' Hpoly' HanonMut'
            iexists a_hi; isplitr; · ipureintro; exact ha_spec
            iframe Hloc_fin Han_fin Hpoly_fin HanonMut_fin
          | box C_in | loanShr _ C_in | tuple _ C_in _ | variant _ _ _ _ C_in _ | array _ _ C_in _ | slice _ _ C_in _ =>
            irevert Hdg; unfold DropGlueRootSlot; dsimp only [SymValCtx.plug]; iintro ⟨_, _, %hf⟩; cases hf
      · have hndg_x : x ≠ 1 ∨ sc.dropRoot? = none := by
          by_cases hx1 : x = 1; · subst hx1; right; cases hdr : sc.dropRoot? with | none => rfl | some cfg => exact absurd ⟨rfl, by simp [hdr]⟩ hdg
          · exact Or.inl hx1
        cases hty_x : sc.localTy? x with
        | none => irevert Hx; unfold OwnLocalSlot; simp only [hdg, ↓reduceIte, hty_x]; iintro %hf; cases hf
        | some τ_x =>
          cases hpty_x : sc.localPty? x with
          | none => irevert Hx; unfold OwnLocalSlot; simp only [hdg, ↓reduceIte, hty_x, hpty_x]; iintro %hf; cases hf
          | some pty_x =>
            irevert Hx; rw [OwnLocalSlot_live_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.argCount wit.F_loc wit.llbcLoc hndg_x hty_x hpty_x _, hr_eq]
            iintro ⟨%aid_loc, %ba, %sz, %al, %rty, %hmeta, #Hpl, Hown, Hfrac⟩
            icases (OwnValLoanFrac_borrowMut_not_rawPtr sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_loc x) C_loc v τ_x (wit.llbcLoc x)) $$ Hfrac with ⟨%hnot_raw, Hfrac⟩
            icases (hplug_root C_loc (wit.F_loc x) τ_x (wit.llbcLoc x) id (hsub_w.local_ok x C_loc τ_x rfl hndg_x hty_x hnot_raw) hσ_not_ctx) $$ Hfrac with
              ⟨%a_hi, %ha_spec, Hfrac_new⟩
            ihave Hloc_rest' := (hloc_rest_step a_hi x) $$ Hloc_rest
            ihave Hloc_fin := (OwnLocalSlots_update_of_erased sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω (.live (C_loc.plug (.sym σ ty))) hx).1 $$ [Hown Hfrac_new Hloc_rest']
            · isplitl [Hown Hfrac_new]
              · rw [OwnLocalSlot_live_eq sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt γf fr sc.argCount wit.F_loc wit.llbcLoc hndg_x hty_x hpty_x _]
                iexists aid_loc, ba, sz, al, rty
                isplitr; · ipureintro; exact hmeta
                isplitr; · iexact Hpl
                iframe Hown Hfrac_new
              · iexact Hloc_rest'
            ihave ⟨Han_fin, Hpoly_fin, HanonMut_fin⟩ := (han_poly_mut_step a_hi rfl) $$ [Han' Hpoly' HanonMut']
            · iframe Han' Hpoly' HanonMut'
            iexists a_hi; isplitr; · ipureintro; exact ha_spec
            iframe Hloc_fin Han_fin Hpoly_fin HanonMut_fin
    · cases h with
      | localHole _ _ => cases hhu
      | anonHole u' C_an =>
      simp only [SymHole.anonHole.injEq, SymHole.ctx] at hhu hr_eq hσ_not_ctx; rcases hhu with ⟨hueq, _⟩; subst u'
      rw [show (SymHole.anonHole u C_an).ctx = C_an from rfl]
      icases (OwnAnonSlots_extract sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu).1 $$ Han' with ⟨Hu, Han_rest⟩
      cases hτu : wit.anonTy? u with
      | none => irevert Hu; unfold OwnAnonSlot; rw [hτu]; iintro %hf; cases hf
      | some τ_u =>
        irevert Hu; rw [OwnAnonSlot_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.F_anon wit.llbcAnon hτu _, hr_eq]; iintro Hu
        icases (hplug_root C_an (wit.F_anon u) τ_u (wit.llbcAnon u) id (hsub_w.anon_ok u C_an τ_u rfl hτu) hσ_not_ctx) $$ Hu with
          ⟨%a_hi, %ha_spec, Hfrac_new⟩
        iexists a_hi; isplitr; · ipureintro; exact ha_spec
        isplitl [Hloc']
        · rw [show OwnLocalSlots sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (Ω.setAnon u (C_an.plug (.sym σ ty))) =
              OwnLocalSlots sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω from rfl]
          iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc Ω
            (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
            (fun y s hy σ' hs' => SymValTypedEnv.get?_insert_ne _ (fun heq => by subst heq; rw [hσ_not_slot y s hy] at hs'; cases hs') H_τ a_hi)
            (fun _ _ _ _ _ => rfl)
            (fun _ _ _ σ₀ e₀ _ hgB => ⟨fun _ _ => rfl, fun σ' hs' => SymValTypedEnv.get?_insert_ne _ (fun heq => by subst heq; exact hfr_sb_or σ₀ e₀ hgB hs') H_τ a_hi, fun _ _ => rfl⟩)
            (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).2; iexact Hloc'
        isplitl [Hfrac_new Han_rest]
        · rw [← eraseAnon_setAnon_eq Ω u _]
          iapply (OwnAnonSlots_alloc sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.eraseAnon u) _ (SymState.getAnon?_eraseAnon_self Ω u)).mpr
          isplitl [Hfrac_new]; · rw [OwnAnonSlot_eq sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt wit.F_anon wit.llbcAnon hτu _]; iexact Hfrac_new
          have han_rest_step :
              OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.eraseAnon u) ⊢@{IProp GF}
              OwnAnonSlots sc.env wit.L (wit.Γ.insert σ H_τ a_hi) wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.eraseAnon u) := by
            unfold OwnAnonSlots; apply BigSepL.bigSepL_mono; intro _ ⟨u', w⟩ hm
            have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
            dsimp only [SymState.eraseAnon] at hm'; rw [Std.ExtTreeMap.getElem?_erase] at hm'
            by_cases huu : u' = u; · subst huu; simp at hm'
            · have hu' : Ω.getAnon? u' = some w := by simpa [SymState.getAnon?, Ne.symm huu] using hm'
              exact (OwnAnonSlot_congr_ctx sc.env γt wit.llbcAnon u' w rfl (fun _ _ => rfl)
                (fun σ' hs' => SymValTypedEnv.get?_insert_ne _ (fun heq => by subst heq; rw [hσ_not_anon u' w hu'] at hs'; cases hs') H_τ a_hi)
                (fun _ _ => rfl)
                (fun σ₀ e₀ _ hgB => ⟨fun _ _ => rfl, fun σ' hs' => SymValTypedEnv.get?_insert_ne _ (fun heq => by subst heq; exact hfr_sb_or σ₀ e₀ hgB hs') H_τ a_hi, fun _ _ => rfl⟩)
                (fun _ _ => rfl) (fun _ _ => rfl)).2
          iapply han_rest_step; iexact Han_rest
        isplitl [Hpoly']
        · icases (OwnAnonPolyVals_extract sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu).1 $$ Hpoly' with ⟨Hpu, Hprest⟩
          rw [← eraseAnon_setAnon_eq Ω u _]
          iapply (OwnAnonPolyVals_insert_fresh sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon (Ω.eraseAnon u) _ (SymState.getAnon?_eraseAnon_self Ω u)).2
          irevert Hpu; unfold OwnAnonPolySlot; iintro Hpu; iframe Hpu Hprest
        · have hhead_mut :
              AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? u v_root (wit.llbcAnon u) ⊢@{IProp GF}
              AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin (Ω.setAnon u (C_an.plug (.sym σ ty))) env' wit.anonApp? u (C_an.plug (.sym σ ty)) (wit.llbcAnon u) := by
            unfold AnonMutSlot; rw [hτu]
            cases wit.anonApp? u with
            | some _ => exact .rfl
            | none =>
              rw [hr_eq]
              cases hbm_c : C_an.insideBorrowMut with
              | false =>
                exact AnonValMutPayloads_plug_leaf_of_not_insideBorrowMut sc.env sc.ctx sc.bridge wit.L γt
                  (slotRes₁ := wit.slotRes) (slotRes₂ := wit.slotRes) wit.U sc.opaqueAdts sc.sglobSig
                  (Ω₁ := Ω) (Ω₂ := Ω.setAnon u (C_an.plug (.sym σ ty))) (env₁ := env_exec) (env₂ := env')
                  wit.placePin wit.placePin (fun _ _ _ => .rfl) (wit.llbcAnon u) (v_old := v) (v_new := .sym σ ty)
                  ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
                   (fun _ _ _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                  (fun _ _ _ => .rfl) hev_an (fun _ s τ₀ _ => hvals_anon_bwd s τ₀) hvalsB_anon_bwd C_an τ_u hbm_c
                  (fun s hs => ⟨u, v_root, hu, hr_eq ▸ hs⟩)
                  (fun σ₀ τ_b hb => ⟨u, v_root, hu, hr_eq ▸ os_containsSymB_of_symValContains hb⟩)
              | true =>
                exact pbr.anon_mut_borrow_plug u C_an wit.slotRes wit.U wit.placePin τ_u (wit.llbcAnon u) a_l1
                  rfl hbm_c (hr_eq ▸ hu) ha_ev
          iapply (AnonMutPayloads_update_setAnon sc.env sc.ctx sc.bridge wit.L γt wit.U sc.opaqueAdts sc.sglobSig
            wit.anonTy? wit.placePin wit.placePin Ω wit.anonApp? wit.llbcAnon hu hhead_mut
            (fun _ _ _ => .rfl) (fun _ _ _ => .rfl) hev_an hvals_anon_bwd hvalsB_ty_bwd)
          iexact HanonMut'
  icases hslot_step $$ [Hloc Han Hpoly HanonMut] with ⟨%a_hi, %⟨hbr_rel, hown_inShr⟩, Hloc', Han', Hpoly', HanonMut'⟩
  · iframe Hloc Han Hpoly HanonMut
  let Γ' := wit.Γ.insert σ H_τ a_hi
  have habs_eq : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hwrite
  have hsub_symB : ∀ σ₀, Ω'.containsSymB σ₀ → Ω.containsSymB σ₀ := fun σ₀ hc => by
    rcases hc with ⟨y, w', hy, hs⟩ | ⟨u', w', hu', hs⟩ | ⟨A, hA, hAc⟩
    · rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩ'⟩ | ⟨u₀, _, _, _, _, hΩ'⟩ <;> subst hΩ'
      · by_cases hyx : y = x₀
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          exact Or.inl ⟨y, v_root, hx₀, hr_eq ▸ containsSymB_plug_rev (by simp [SymVal.containsSymB]) h.ctx hs⟩
        · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, w', hy, hs⟩
      · exact Or.inl ⟨y, w', hy, hs⟩
    · rcases cntWrite?_root_replace hread hwrite with ⟨x₀, _, _, _, _, hΩ'⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩ'⟩ <;> subst hΩ'
      · exact Or.inr (Or.inl ⟨u', w', hu', hs⟩)
      · by_cases huu : u' = u₀
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          exact Or.inr (Or.inl ⟨u', v_root, hu₀, hr_eq ▸ containsSymB_plug_rev (by simp [SymVal.containsSymB]) h.ctx hs⟩)
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact Or.inr (Or.inl ⟨u', w', hu', hs⟩)
    · exact Or.inr (Or.inr ⟨A, habs_eq ▸ hA, hAc⟩)
  have hΩ'_allSyms : ∀ s ∈ Ω'.allSyms, s = σ ∨ s ∈ Ω.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs ⊢
    rcases hs with ⟨y, w', hy, hc⟩ | ⟨u', w', hu', hc⟩ | ⟨A, hA, hAc⟩
    · rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩ'⟩ | ⟨_, _, _, _, _, hΩ'⟩ <;> subst hΩ'
      · by_cases hyx : y = x₀
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          rw [containsSym_plug] at hc; simp only [Bool.or_eq_true, decide_eq_true_eq] at hc; rcases hc with hm | hs0
          · exact Or.inr (Or.inl ⟨y, v_root, hx₀, hr_eq ▸ containsSym_plug_of_mem_symsInCtx v hm⟩)
          · simp only [SymVal.containsSym, beq_iff_eq] at hs0; exact Or.inl hs0
        · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inr (Or.inl ⟨y, w', hy, hc⟩)
      · exact Or.inr (Or.inl ⟨y, w', hy, hc⟩)
    · rcases cntWrite?_root_replace hread hwrite with ⟨_, _, _, _, _, hΩ'⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩ'⟩ <;> subst hΩ'
      · exact Or.inr (Or.inr (Or.inl ⟨u', w', hu', hc⟩))
      · by_cases huu : u' = u₀
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          rw [containsSym_plug] at hc; simp only [Bool.or_eq_true, decide_eq_true_eq] at hc; rcases hc with hm | hs0
          · exact Or.inr (Or.inr (Or.inl ⟨u', v_root, hu₀, hr_eq ▸ containsSym_plug_of_mem_symsInCtx v hm⟩))
          · simp only [SymVal.containsSym, beq_iff_eq] at hs0; exact Or.inl hs0
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact Or.inr (Or.inr (Or.inl ⟨u', w', hu', hc⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨A, habs_eq ▸ hA, hAc⟩))
  have hsbLeaf_pre : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω Γ' wit.Γ_symB wit.vals_symB env_exec := by
    refine ⟨hsbLeaf.1, hsbLeaf.2.1, fun σ₀ e hσ₀ hg => ?_⟩
    have h0 := hsbLeaf.2.2 σ₀ e hσ₀ hg
    have hf0 := hfr_sb σ₀ e hg
    have hl : ∀ {s τ₀}, s ≠ σ → SymBindingCoherent sc.env sc.ctx sc.bridge wit.Γ wit.vals_symB s τ₀ →
        SymBindingCoherent sc.env sc.ctx sc.bridge Γ' wit.vals_symB s τ₀ := fun {s τ₀} hne hbc => by
      rcases hbc with ⟨H₀, hr₀, ah₀, al₀, hb, hv, hrel⟩ | ⟨el, len, H₀, hr₀, ah₀, asl, aarr, rfl, hb, hsl, harr, hl1, hc1, hrel⟩
      · exact Or.inl ⟨H₀, hr₀, ah₀, al₀, (SymValTypedEnv.binds_insert_ne _ hne H_τ a_hi).mpr hb, hv, hrel⟩
      · exact Or.inr ⟨el, len, H₀, hr₀, ah₀, asl, aarr, rfl, (SymValTypedEnv.binds_insert_ne _ hne H_τ a_hi).mpr hb, hsl, harr, hl1, hc1, hrel⟩
    exact ⟨fun s τ₀ hs => hl (fun heq => by subst heq; have hc := symValContainsSymTy_containsSym hs; rw [hf0.1] at hc; cases hc) (h0.1 s τ₀ hs),
           fun s τ₀ hs => hl (fun heq => by subst heq; exact absurd hs (hf0.2 τ₀)) (h0.2 s τ₀ hs)⟩
  have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω' Γ' wit.Γ_symB vals_symB' env' :=
    SymBLeafCoherent_syncAndInsert_evacuated hsbLeaf_pre hsub_symB
      (fun σ₀ e _ hg => hfr_sb σ₀ e hg) hΩ'_allSyms (fun ℓ t hst => by simpa [SymState.getStaticLoan?, hstatic_eq] using hst)
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω' Γ' wit.Γ_symB wit.S wit.L env' vals_symB' wit.extShrLoans := by
    have hfind_pres_ghost : ∀ ℓ snap t_loan,
        findLoanShr? (Ω.withGhostStaticLoans wit.extShrLoans) ℓ = some t_loan →
        t_loan.isHoleTarget = true →
        t_loan.read? (Ω.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap) →
        ∃ t_loan' sn', findLoanShr? (Ω'.withGhostStaticLoans wit.extShrLoans) ℓ = some t_loan' ∧
          t_loan'.isHoleTarget = true ∧
          t_loan'.read? (Ω'.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ sn') ∧
          (sn' = snap ∨ (h.insideLoanShr = true ∧ ∃ C_in : SymValCtx, snap = C_in.plug v ∧ sn' = C_in.plug (.sym σ ty))) := by
      intro ℓ snap t_loan hfl ht hrd
      rw [SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff _ _ _ ht] at hfl
      rw [SymState.withGhostStaticLoans_readTarget_read? _ _ ht] at hrd
      obtain ⟨t', sn', hfl', ht', hrd', hdisj⟩ := hfind_pres ℓ snap t_loan hfl ht hrd
      exact ⟨t', sn', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff _ _ _ ht').mpr hfl', ht',
        (SymState.withGhostStaticLoans_readTarget_read? _ _ ht').trans hrd', hdisj⟩
    have hsn_sym_ghost : ∀ ℓ sn t_loan,
        findLoanShr? (Ω.withGhostStaticLoans wit.extShrLoans) ℓ = some t_loan →
        t_loan.isHoleTarget = true →
        t_loan.read? (Ω.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ sn) →
        ∀ s', sn.containsSym s' = true → s' ≠ σ := by
      intro ℓ sn t_loan hfl ht hrd s' hs'
      rw [SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff _ _ _ ht] at hfl
      rw [SymState.withGhostStaticLoans_readTarget_read? _ _ ht] at hrd
      exact hsn_sym ℓ sn t_loan hfl ht hrd s' hs'
    have hvals_sb_eq : ∀ u₀ τ₀ a₀,
        (∀ ℓ, u₀.containsBorrowShr ℓ = false) → (∀ ℓ, u₀.containsBorrowRes ℓ = false) →
        (∀ s', u₀.containsSym s' = true → s' = σ ∨ s' ∈ Ω.allSyms) →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) env'.vals u₀ τ₀ a₀ →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' u₀ τ₀ a₀ :=
      fun u₀ τ₀ a₀ hnoS hnoR hmem hev0 =>
        EvalSymVal_congr_noBorShr sc.ctx sc.sglobSig (fun s' => s' = σ ∨ s' ∈ Ω.allSyms)
          (fun s' hs' τ' a' hg => by
            rcases hs' with rfl | hm
            · by_cases hτ : τ' = ty
              · subst hτ; simp only [env', SymExecEnv.insertVal, SymValEnv.insert_self] at hg; cases hg
                simp [vals_symB', SymValEnv.syncAndInsert, SymValEnv.insert_self]
              · have hg' : env_exec.vals s' τ' = some a' := by
                  simpa [env', SymExecEnv.insertVal, SymValEnv.insert_ne _ ty τ' a_l1 (Or.inr hτ)] using hg
                simp only [vals_symB', SymValEnv.syncAndInsert, SymValEnv.insert_ne _ ty τ' a_l1 (Or.inr hτ)]
                simp [hg']
            · by_cases hne : s' = σ
              · subst hne; by_cases hτ : τ' = ty
                · subst hτ; simp only [env', SymExecEnv.insertVal, SymValEnv.insert_self] at hg; cases hg
                  simp [vals_symB', SymValEnv.syncAndInsert, SymValEnv.insert_self]
                · have hg' : env_exec.vals s' τ' = some a' := by
                    simpa [env', SymExecEnv.insertVal, SymValEnv.insert_ne _ ty τ' a_l1 (Or.inr hτ)] using hg
                  simp only [vals_symB', SymValEnv.syncAndInsert, SymValEnv.insert_ne _ ty τ' a_l1 (Or.inr hτ)]
                  simp [hg']
              · have hg' : env_exec.vals s' τ' = some a' := by
                  simpa [env', SymExecEnv.insertVal, SymValEnv.insert_ne _ ty τ' a_l1 (Or.inl hne)] using hg
                simp only [vals_symB', SymValEnv.syncAndInsert, SymValEnv.insert_ne _ ty τ' a_l1 (Or.inl hne)]
                simp [beq_false_of_ne hne, hsbLeaf.1 s' hm τ', hg'])
          hev0 hnoS hnoR hmem
    have hvals_sb_bwd : ∀ u₀ τ₀ a₀,
        (∀ ℓ, u₀.containsBorrowShr ℓ = false) → (∀ ℓ, u₀.containsBorrowRes ℓ = false) →
        (∀ s', u₀.containsSym s' = true → s' ≠ σ ∧ s' ∈ Ω.allSyms) →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' u₀ τ₀ a₀ →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) env'.vals u₀ τ₀ a₀ :=
      fun u₀ τ₀ a₀ hnoS hnoR hmem hev0 =>
        EvalSymVal_congr_noBorShr sc.ctx sc.sglobSig (fun s' => s' ≠ σ ∧ s' ∈ Ω.allSyms)
          (fun s' ⟨hne, hm⟩ τ' a' hg => by
            simp only [vals_symB', SymValEnv.syncAndInsert, SymValEnv.insert_ne _ ty τ' a_l1 (Or.inl hne)] at hg
            simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hsbLeaf.1 s' hm τ'] at hg
            exact hvals_ne s' hne τ' a' hg)
          hev0 hnoS hnoR hmem
    have hrep_in_ghost : h.insideLoanShr = true → ∀ τ₀ (a₀ : sc.ctx.carrier τ₀),
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' v τ₀ a₀ →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' (.sym σ ty) τ₀ a₀ :=
      fun hin τ₀ a₀ hv =>
        hvals_sb_eq (.sym σ ty) τ₀ a₀ (fun ℓ => (hno_sym ℓ).2.2.1) (fun ℓ => (hno_sym ℓ).2.2.2.1)
          (fun s' hs => Or.inl (by simpa [SymVal.containsSym] using hs))
          (hrep_in_Ω' hin (Ω'.withGhostStaticLoans wit.extShrLoans) τ₀ a₀
            (hvals_sb_bwd v τ₀ a₀ hnoBShr_v hno_res_v
              (fun s' hs => ⟨(fun heq => by subst heq; rw [hσ_not_v] at hs; cases hs),
                symHole_read?_containsSym_mem_allSyms hread hs⟩) hv))
    have hev_ghost : ∀ {w : SymVal} {t₀ : SymTy} {a₀ : sc.ctx.carrier t₀},
        (∀ s', w.containsSym s' = true → s' ≠ σ) →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB w t₀ a₀ →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' w t₀ a₀ := fun hns hev =>
      EvalSymVal_valToSym sc.ctx sc.sglobSig (Γ₁ := wit.vals_symB) (Γ₂ := vals_symB') (· ≠ σ)
        (fun s' hs' τ₀ a₀ hg₀ => by
          simp only [vals_symB', SymValEnv.syncAndInsert, SymValEnv.insert_ne _ ty τ₀ a_l1 (Or.inl hs'),
            beq_false_of_ne hs', Bool.false_eq_true, ↓reduceIte]; exact hg₀)
        (fun _ _ _ _ h => h)
        (fun ℓ ty_s _ hst => by
          cases h0 : Ω.getStaticLoan? ℓ with
          | some ty₀ =>
            have h0' : (Ω.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ = some ty₀ :=
              SymState.withGhostStaticLoans_getStaticLoan?_preserved Ω wit.extShrLoans h0
            rw [h0'] at hst; cases hst
            exact SymState.withGhostStaticLoans_getStaticLoan?_preserved Ω' wit.extShrLoans (by simpa [SymState.getStaticLoan?, hstatic_eq] using h0)
          | none =>
            cases hext0 : wit.extShrLoans[ℓ]? with
            | none =>
              rw [SymState.withGhostStaticLoans_getStaticLoan?_none Ω wit.extShrLoans h0 hext0] at hst; cases hst
            | some ty₀ =>
              have h1 := SymState.withGhostStaticLoans_getStaticLoan?_of_mem Ω wit.extShrLoans h0 hext0
              rw [h1] at hst; cases hst
              exact SymState.withGhostStaticLoans_getStaticLoan?_of_mem Ω' wit.extShrLoans
                (by simpa [SymState.getStaticLoan?, hstatic_eq] using h0) hext0)
        hnoShr_v hsn_sym_ghost hfind_pres_ghost hrep_in_ghost hev hns
    have hev_exec : ∀ {w : SymVal} {t₀ : SymTy} {a₀ : sc.ctx.carrier t₀},
        (∀ s', w.containsSym s' = true → s' ≠ σ) →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w t₀ a₀ →
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals w t₀ a₀ := fun hns hev =>
      EvalSymVal_valToSym sc.ctx sc.sglobSig (· ≠ σ) (fun _ hs => hvals_ne _ hs) (fun _ _ _ _ h => h)
        (fun ℓ ty_s _ hst => by simpa [SymState.getStaticLoan?, hstatic_eq] using hst)
        hnoShr_v hsn_sym hfind_pres (fun hin τ₀ a₀ hv => hrep_in_Ω' hin Ω' τ₀ a₀ hv) hev hns
    refine { staticSigValid := fun gid entry hg => by simpa [StaticGlobalSigValid, SymState.getStaticLoan?, hstatic_eq] using hcoh.staticSigValid gid entry hg
             staticLoansWf := by simpa [SymState.getStaticLoan?, hstatic_eq] using hcoh.staticLoansWf
             symCoherent := fun s τ' hc => ?_, symBCoherent := fun s τ' hc => ?_
             symBPlainSymCoherent := fun σ₀ e s τ₀ hc hg hs =>
               hs.elim ((hsbLeaf'.2.2 σ₀ e hc hg).1 s τ₀) ((hsbLeaf'.2.2 σ₀ e hc hg).2 s τ₀)
             symBInnerCoherent := fun σ₀ e hσ₀ hg =>
               SymBInnerCoherent_congr (· ≠ σ) (fun _ _ _ hns hev => hev_ghost hns hev) e.inner e.valSym e.origTy
                 (fun s hs heq => by subst heq; exact hfr_sb_or σ₀ e hg (Or.inr hs))
                 (hcoh.symBInnerCoherent σ₀ e (hsub_symB σ₀ hσ₀) hg)
             pinCoherent := ?_, sglobCoherent := hcoh.sglobCoherent,
             shrLoanSnapEval := ?_, resLoanSnapEval := ?_ }
    · rcases write?_symStateContainsEnvSymTy_rev hread hwrite (fun s τ' hs => by cases hs; rfl) s τ' hc with heq | hc0
      · injection heq with hs hτ; subst hs hτ
        exact Or.inl ⟨H_τ, hres_ty, a_hi, a_l1, SymValTypedEnv.binds_insert_self _ σ H_τ a_hi, by simp [env', SymExecEnv.insertVal], hbr_rel⟩
      · have hne : s ≠ σ := fun hEq => hfr_c (by
          subst hEq
          rcases hc0 with ⟨y, w, hy, hw⟩ | ⟨u', w, hu', hw⟩ | ⟨A, hA, ⟨ℓ, w, hm, hw⟩ | ⟨ℓ, sn, hm, hw⟩⟩
          · exact Or.inl ⟨y, w, hy, symValContainsSymTy_containsSym hw⟩
          · exact Or.inr (Or.inl ⟨u', w, hu', symValContainsSymTy_containsSym hw⟩)
          · exact Or.inr (Or.inr ⟨A, habs_eq ▸ hA, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym, SymVal.containsSym] using symValContainsSymTy_containsSym hw⟩⟩)
          · exact Or.inr (Or.inr ⟨A, habs_eq ▸ hA, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym, SymVal.containsSym] using symValContainsSymTy_containsSym hw⟩⟩))
        have hc0' : SymStateContainsEnvSymTy Ω s τ' := by
          rcases hc0 with h1 | h2 | ⟨A, hA, h3⟩; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr ⟨A, habs_eq ▸ hA, h3⟩)
        rcases hcoh.symCoherent s τ' hc0' with ⟨H₀, hr₀, ah₀, al₀, hb, hg, hr⟩ | ⟨el, len, H₀, hr₀, ah₀, asl, aarr, hτ, hb, hg1, hg2, hl, hc_eq, hr⟩
        · exact Or.inl ⟨H₀, hr₀, ah₀, al₀, (SymValTypedEnv.binds_insert_ne _ hne H_τ a_hi).mpr hb, hvals_ne s hne _ _ hg, hr⟩
        · exact Or.inr ⟨el, len, H₀, hr₀, ah₀, asl, aarr, hτ, (SymValTypedEnv.binds_insert_ne _ hne H_τ a_hi).mpr hb, hvals_ne s hne _ _ hg1, hvals_ne s hne _ _ hg2, hl, hc_eq, hr⟩
    · rcases write?_symStateContainsEnvSymBTy_rev hread hwrite (fun _ _ hs => by cases hs) s τ' hc with heq | hc0
      · cases heq
      · have hc0' : SymStateContainsEnvSymBTy Ω s τ' := by
          rcases hc0 with h1 | h2 | ⟨A, hA, h3⟩; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr ⟨A, habs_eq ▸ hA, h3⟩)
        have hne : s ≠ σ := fun hEq => hfr_c (by
          subst hEq
          rcases hc0' with ⟨y, w, hy, hw⟩ | ⟨u', w, hu', hw⟩ | ⟨A, hA, ⟨ℓ, w, hm, hw⟩ | ⟨ℓ, sn, hm, hw⟩⟩
          · exact Or.inl ⟨y, w, hy, symValContainsSymBTy_containsSym hw⟩
          · exact Or.inr (Or.inl ⟨u', w, hu', symValContainsSymBTy_containsSym hw⟩)
          · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym, SymVal.containsSym] using symValContainsSymBTy_containsSym hw⟩⟩)
          · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hm, by simpa [AbsProjEntry.containsSym, SymVal.containsSym] using symValContainsSymBTy_containsSym hw⟩⟩))
        have hev_sb : ∀ {e : SymBValEntry} {t₀ : SymTy} {a₀ : sc.ctx.carrier t₀}, wit.Γ_symB.get? s = some e →
            EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB e.valSym t₀ a₀ →
            EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) vals_symB' e.valSym t₀ a₀ := fun hgB hev =>
          hev_ghost (fun s' hs' heq' => by subst heq'; rw [(hfr_sb s _ hgB).1] at hs'; cases hs') hev
        rcases hcoh.symBCoherent s τ' hc0' with
          ⟨e, al, heq, hgB, heqo, hgv, hev⟩ | ⟨el, len, e, asl, aarr, heq, rfl, heqo, hgB, hsl, harr, hlen, hca, hev⟩
        · exact Or.inl ⟨e, al, heq, hgB, heqo, hvals_ne s hne _ _ hgv, hev_sb hgB hev⟩
        · exact Or.inr ⟨el, len, e, asl, aarr, heq, rfl, heqo, hgB, hvals_ne s hne _ _ hsl, hvals_ne s hne _ _ harr, hlen, hca, hev_sb hgB hev⟩
    · intro ℓ_root snap H₀ ah₀ w₀ u₀ ⟨h', hh'⟩ hpin
      obtain ⟨h₀, sn₀, hh₀, hdisj⟩ := hpres_loans.1 ℓ_root snap h' hh'
      obtain ⟨τ_s, hres_s, a_s, hbr_s, hev_s⟩ := hcoh.pinCoherent ℓ_root sn₀ H₀ ah₀ w₀ u₀ ⟨h₀, hh₀⟩ hpin
      have hsn_s : ∀ s, sn₀.containsSym s = true → s ≠ σ := fun _ hs heq => by
        subst heq; exact symHole_read?_containsSym_fresh hfresh (t := .symHole h₀) hh₀ (by simpa [SymVal.containsSym] using hs) rfl rfl
      have hev_sn₀ := hev_exec hsn_s hev_s
      rcases hdisj with rfl | ⟨C_in, heq_h, rfl, rfl⟩
      · exact ⟨τ_s, hres_s, a_s, hbr_s, hev_sn₀⟩
      · have hin : h.insideLoanShr = true := heq_h ▸ symHole_insideLoanShr_comp h' ℓ_root C_in
        exact ⟨τ_s, hres_s, a_s, hbr_s,
          EvalSymVal_replace_plain_in_ctx sc.ctx sc.sglobSig Ω' env'.vals (hrep_in_Ω' hin Ω') C_in _ _ hev_sn₀⟩
    · intro ℓ ty_b τ hc' heq hcar
      have hshrTy := (write?_shrTy_and_resTy_rev hread hwrite (fun _ _ h => by cases h) (fun _ _ h => by cases h)).1 ℓ ty_b
      have hc0 : (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
          (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
          (∃ A ∈ Ω.abs, (.borrowShr ℓ ty_b ∈ A.entries) ∨
            (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
            (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ ty_b v)) := by
        rcases hc' with h1 | h2 | ⟨A, hA, h3⟩
        · exact (hshrTy (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl)
        · exact (hshrTy (Or.inr h2)).elim Or.inl (Or.inr ∘ Or.inl)
        · exact Or.inr (Or.inr ⟨A, habs_eq ▸ hA, h3⟩)
      rcases hcoh.shrLoanSnapEval ℓ ty_b τ hc0 heq hcar with ⟨t_loan, snap, hfl, ht, hrd, a_snap, hev⟩ | hst | ⟨ty_s, a_st, hst, hnot, hget, heq_reg, hcar'⟩
      · obtain ⟨t', sn', hfl', ht', hrd', hdisj⟩ := hfind_pres ℓ snap t_loan hfl ht hrd
        have hev₀ := hev_exec (hsn_sym ℓ snap t_loan hfl ht hrd) hev
        rcases hdisj with rfl | ⟨hin, C_in, rfl, rfl⟩
        · exact Or.inl ⟨t', sn', hfl', ht', hrd', a_snap, hev₀⟩
        · exact Or.inl ⟨t', C_in.plug (.sym σ ty), hfl', ht', hrd', a_snap,
            EvalSymVal_replace_plain_in_ctx sc.ctx sc.sglobSig Ω' env'.vals (hrep_in_Ω' hin Ω') C_in _ _ hev₀⟩
      · exact Or.inr (Or.inl hst)
      · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, hstatic_eq] using hst, hnot, hget, heq_reg, hcar'⟩)
    · intro ℓ ty_b τ hc' heq hcar
      have hc0 := (write?_shrTy_and_resTy_rev hread hwrite (fun _ _ h => by cases h) (fun _ _ h => by cases h)).2 ℓ ty_b hc'
      obtain ⟨t_loan, snap, hfl, ht, hrd, a_snap, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ hc0 heq hcar
      obtain ⟨t', sn', hfl', ht', hrd', hdisj⟩ := hfind_pres ℓ snap t_loan hfl ht hrd
      have hev₀ := hev_exec (hsn_sym ℓ snap t_loan hfl ht hrd) hev
      rcases hdisj with rfl | ⟨hin, C_in, rfl, rfl⟩
      · exact ⟨t', sn', hfl', ht', hrd', a_snap, hev₀⟩
      · exact ⟨t', C_in.plug (.sym σ ty), hfl', ht', hrd', a_snap,
          EvalSymVal_replace_plain_in_ctx sc.ctx sc.sglobSig Ω' env'.vals (hrep_in_Ω' hin Ω') C_in _ _ hev₀⟩
  have hslot_sums : ∀ o L₀ ℓ_phys,
      stateShrFracSumPhys o sc.env.krate Ω' wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms =
        stateShrFracSumPhys o sc.env.krate Ω wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms ∧
      stateResOnlyFracSum o Ω' L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_phys =
        stateResOnlyFracSum o Ω L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_phys := fun o L₀ ℓ_phys => by
    have hvz : ∀ F₀, valShrFracSum o L₀ F₀ ℓ_phys v = 0 ∧ valSymBShrFracSum o wit.Γ_symB L₀ ℓ_phys v = 0 ∧ valResFracSum o L₀ F₀ ℓ_phys v = 0 :=
      fun F₀ => ⟨valShrFracSum_zero_of_isPlain o L₀ F₀ ℓ_phys v hplain,
        symValHasNoSymB_valSymBShrFracSum_zero o wit.Γ_symB L₀ ℓ_phys v (toAbs_isPlain_implies_hasNoSymB hplain),
        valResFracSum_zero_of_isPlain o L₀ ℓ_phys F₀ v hplain⟩
    have hpe : ∀ (C : SymValCtx) F₀,
        valShrFracSum o L₀ F₀ ℓ_phys (C.plug (.sym σ ty)) = valShrFracSum o L₀ F₀ ℓ_phys (C.plug v) ∧
        valSymBShrFracSum o wit.Γ_symB L₀ ℓ_phys (C.plug (.sym σ ty)) = valSymBShrFracSum o wit.Γ_symB L₀ ℓ_phys (C.plug v) ∧
        valResFracSum o L₀ F₀ ℓ_phys (C.plug (.sym σ ty)) = valResFracSum o L₀ F₀ ℓ_phys (C.plug v) := fun C F₀ =>
      ⟨plug_valShrFracSum_eq C F₀ fun F' => by rw [(hvz F').1, valShrFracSum.eq_def],
       plug_valSymBShrFracSum_eq C (by rw [(hvz .empty).2.1, valSymBShrFracSum.eq_def]),
       plug_valResFracSum_eq C F₀ fun F' => by rw [(hvz F').2.2, valResFracSum.eq_def]⟩
    rcases cntWrite?_root_replace hread hwrite with ⟨x, v_root, _, hx, hr_eq, hΩ'⟩ | ⟨u, v_root, _, hu, hr_eq, hΩ'⟩ <;> subst hΩ'
    · have hp := hpe h.ctx (wit.F_loc x)
      let fl : LocalId × LocalSlot → Rat := fun p => match p.2 with | .dead _ => 0 | .live w => valShrFracSum o L₀ (wit.F_loc p.1) ℓ_phys w + valSymBShrFracSum o wit.Γ_symB L₀ ℓ_phys w
      let fr : LocalId × LocalSlot → Rat := fun p => match p.2 with | .dead _ => 0 | .live w => valResFracSum o L₀ (wit.F_loc p.1) ℓ_phys w
      have hfl : ((Ω.locals.insert x (.live (h.ctx.plug (.sym σ ty)))).toList.map fl).sum = (Ω.locals.toList.map fl).sum := by
        rw [os_rat_perm_sum_eq ((toAbs_extTreeMap_insert_some_perm Ω.locals (k := x) (.live (h.ctx.plug (.sym σ ty)))).map fl), os_rat_perm_sum_eq ((toAbs_extTreeMap_erase_cons_perm Ω.locals hx).map fl)]
        simp only [List.map_cons, List.sum_cons, fl, hr_eq, hp.1, hp.2.1]
      have hfr : ((Ω.locals.insert x (.live (h.ctx.plug (.sym σ ty)))).toList.map fr).sum = (Ω.locals.toList.map fr).sum := by
        rw [os_rat_perm_sum_eq ((toAbs_extTreeMap_insert_some_perm Ω.locals (k := x) (.live (h.ctx.plug (.sym σ ty)))).map fr), os_rat_perm_sum_eq ((toAbs_extTreeMap_erase_cons_perm Ω.locals hx).map fr)]
        simp only [List.map_cons, List.sum_cons, fr, hr_eq, hp.2.2]
      exact ⟨by unfold stateShrFracSumPhys; dsimp only [SymState.setLocal]; exact congrArg (· + _ + _ + _) hfl,
             by unfold stateResOnlyFracSum; dsimp only [SymState.setLocal]; exact congrArg (· + _ + _) hfr⟩
    · have hp := hpe h.ctx (wit.F_anon u)
      let fa : LLBC.Unnamed × SymVal → Rat := fun p => valShrFracSum o L₀ (wit.F_anon p.1) ℓ_phys p.2 + valSymBShrFracSum o wit.Γ_symB L₀ ℓ_phys p.2
      let fr : LLBC.Unnamed × SymVal → Rat := fun p => valResFracSum o L₀ (wit.F_anon p.1) ℓ_phys p.2
      exact ⟨by unfold stateShrFracSumPhys; rw [← eraseAnon_setAnon_eq Ω u (h.ctx.plug (.sym σ ty))]; dsimp only [SymState.setAnon, SymState.eraseAnon]
                rw [os_rat_perm_sum_eq ((toAbs_extTreeMap_insert_none_perm (Ω.anons.erase u) (h.ctx.plug (.sym σ ty)) (SymState.getAnon?_eraseAnon_self Ω u)).map fa), os_rat_perm_sum_eq ((toAbs_extTreeMap_erase_cons_perm Ω.anons hu).map fa)]
                simp only [List.map_cons, List.sum_cons, fa, hr_eq, hp.1, hp.2.1],
             by unfold stateResOnlyFracSum; rw [← eraseAnon_setAnon_eq Ω u (h.ctx.plug (.sym σ ty))]; dsimp only [SymState.setAnon, SymState.eraseAnon]
                rw [os_rat_perm_sum_eq ((toAbs_extTreeMap_insert_none_perm (Ω.anons.erase u) (h.ctx.plug (.sym σ ty)) (SymState.getAnon?_eraseAnon_self Ω u)).map fr), os_rat_perm_sum_eq ((toAbs_extTreeMap_erase_cons_perm Ω.anons hu).map fr)]
                simp only [List.map_cons, List.sum_cons, fr, hr_eq, hp.2.2]⟩
  have hbshr_fwd : ∀ ℓ, SymStateContainsBorrowShr Ω ℓ → SymStateContainsBorrowShr Ω' ℓ := fun ℓ hb => by
    rcases hb with ⟨y, w, hy, hleaf⟩ | ⟨u', w, hu', hleaf⟩ | ⟨B, hB, e', he', hm⟩
    · rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩ'⟩ | ⟨_, _, _, _, _, hΩ'⟩ <;> subst hΩ'
      · by_cases hyx : y = x₀
        · subst hyx; simp only [hx₀, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          exact Or.inl ⟨y, _, SymState.getLocal?_setLocal_self .., symValContainsBorrowShrLeaf_plug_rev (hnoBShr_v ℓ) h.ctx (.sym σ ty) (hr_eq ▸ hleaf)⟩
        · exact Or.inl ⟨y, w, by simp [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx), hy], hleaf⟩
      · exact Or.inl ⟨y, w, hy, hleaf⟩
    · rcases cntWrite?_root_replace hread hwrite with ⟨_, _, _, _, _, hΩ'⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩ'⟩ <;> subst hΩ'
      · exact Or.inr (Or.inl ⟨u', w, hu', hleaf⟩)
      · by_cases huu : u' = u₀
        · subst huu; simp only [hu₀, Option.some.injEq] at hu'; subst hu'
          exact Or.inr (Or.inl ⟨u', _, SymState.getAnon?_setAnon_self .., symValContainsBorrowShrLeaf_plug_rev (hnoBShr_v ℓ) h.ctx (.sym σ ty) (hr_eq ▸ hleaf)⟩)
        · exact Or.inr (Or.inl ⟨u', w, by simp [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu), hu'], hleaf⟩)
    · exact Or.inr (Or.inr ⟨B, habs_eq.symm ▸ hB, e', he', hm⟩)
  have hps_ex : ∀ e ∈ wit.ledger.entries,
      ∃ (h' : SymHole) (sn' : SymVal), h'.read? Ω' = some (.loanShr e.ℓ_root sn') ∧
        (sn' = e.snap ∨ ∃ C_in : SymValCtx, h = e.hosted.choose.comp (.loanShr e.ℓ_root C_in) ∧
          e.snap = C_in.plug v ∧ sn' = C_in.plug (.sym σ ty)) := fun e _ =>
    hpres_loans.2.1 e.ℓ_root e.snap e.hosted.choose e.hosted.choose_spec
  let tr_led : ∀ e ∈ wit.ledger.entries, LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L Γ' wit.Γ_symB wit.S γt Ω' wit.F_loc wit.F_anon wit.F_abs wit.complSyms := fun e he =>
    let h_new : SymHole := (hps_ex e he).choose
    let sn' : SymVal := (hps_ex e he).choose_spec.choose
    have hps_spec := (hps_ex e he).choose_spec.choose_spec
    have hsn_nσ : e.snap.containsSym σ = false := Bool.eq_false_iff.mpr fun hc =>
      symHole_read?_containsSym_fresh hfresh (t := .symHole e.hosted.choose) e.hosted.choose_spec
        (by simpa [SymVal.containsSym] using hc) rfl rfl
    { ℓ_root := e.ℓ_root, snap := sn', τ_snap := e.τ_snap, polyTy := e.polyTy, place := e.place, ℓ_phys := e.ℓ_phys,
      pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap, ownSnapRel := e.ownSnapRel,
      hosted := ⟨h_new, hps_spec.1⟩, hL := e.hL, hS := e.hS,
      hsum := by rw [(hslot_sums wit.S.ownsSnapFn wit.L e.ℓ_phys).1]; exact e.hsum,
      hshadow := by
        rcases e.hshadow with ⟨⟨hs1, hs2, hs3, hs4⟩, ⟨ha1, ha2⟩⟩
        have hsb_plug : ∀ (C_i : SymValCtx), valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (C_i.plug (.sym σ ty)) =
            valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys (C_i.plug v) := fun C_i =>
          plug_valSymBShrFracSum_eq C_i (by rw [symValHasNoSymB_valSymBShrFracSum_zero _ _ _ _ v (toAbs_isPlain_implies_hasNoSymB hplain), valSymBShrFracSum.eq_def])
        refine ⟨⟨fun y w' hy => ?_, fun u' w' hu' => ?_, fun B hB => (hs3 B (habs_eq ▸ hB)).imp_right (hbshr_fwd e.ℓ_root), hs4.imp_right (hbshr_fwd e.ℓ_root)⟩,
          ⟨fun ℓ_v hne hLv => by unfold stateShrFracSumSym; rw [(hslot_sums (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ_v).1]; exact (ha1 ℓ_v hne hLv).imp_right (hbshr_fwd e.ℓ_root),
           fun ℓ_v hne hLv => by rw [(hslot_sums (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ_v).2]; exact ha2 ℓ_v hne hLv⟩⟩
        · rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩ'⟩ | ⟨_, _, _, _, _, hΩ'⟩ <;> subst hΩ'
          · by_cases hyx : y = x₀
            · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
              rw [hsb_plug, ← hr_eq]; exact (hs1 y v_root hx₀).imp_right (hbshr_fwd e.ℓ_root)
            · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact (hs1 y w' hy).imp_right (hbshr_fwd e.ℓ_root)
          · exact (hs1 y w' hy).imp_right (hbshr_fwd e.ℓ_root)
        · rcases cntWrite?_root_replace hread hwrite with ⟨_, _, _, _, _, hΩ'⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩ'⟩ <;> subst hΩ'
          · exact (hs2 u' w' hu').imp_right (hbshr_fwd e.ℓ_root)
          · by_cases huu : u' = u₀
            · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
              rw [hsb_plug, ← hr_eq]; exact (hs2 u' v_root hu₀).imp_right (hbshr_fwd e.ℓ_root)
            · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact (hs2 u' w' hu').imp_right (hbshr_fwd e.ℓ_root),
      unshareWand := e.unshareWand,
      ownSnapToFrac := fun v' => by
        dsimp only [sn']
        rcases hps_spec.2 with h_eq | ⟨C_in, heq_h, he_plug, hsn_plug⟩
        · rw [h_eq]; exact (e.ownSnapToFrac v').trans (OwnValLoanFrac_congr_ctx sc.env γt (fun _ _ => rfl)
            (fun s hs => (SymValTypedEnv.get?_insert_ne _ (fun heq => by subst heq; rw [hsn_nσ] at hs; cases hs) H_τ a_hi).symm)
            (fun _ _ => rfl)
            (fun σ₀ e₀ _ hgB => ⟨fun _ _ => rfl, fun s' hs' => (SymValTypedEnv.get?_insert_ne _ (fun heq => by subst heq; exact hfr_sb_or σ₀ e₀ hgB hs') H_τ a_hi).symm, fun _ _ => rfl⟩)
            (fun _ _ => rfl) (fun _ _ => rfl)).1
        · rw [hsn_plug]
          have hin_led : h.insideLoanShr = true := heq_h ▸ symHole_insideLoanShr_comp e.hosted.choose e.ℓ_root C_in
          have hσ_in : σ ∉ symsInCtx C_in := fun hm => hσ_not_ctx (by
            have hctx_eq : h.ctx = e.hosted.choose.ctx.comp (.loanShr e.ℓ_root C_in) := by rw [heq_h]; cases e.hosted.choose <;> rfl
            rw [hctx_eq]; exact symsInCtx_comp_right e.hosted.choose.ctx (.loanShr e.ℓ_root C_in) (by simpa [symsInCtx, collectInCtx] using hm))
          exact (e.ownSnapToFrac v').trans (by
            rw [he_plug]; exact OwnValLoanFrac_plug_valToSym_gen sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (P := fun _ => True)
              (fun F_s τ_s v_s _ => hown_inShr hin_led F_s τ_s v_s) C_in e.F_snap e.τ_snap v'
              (Or.inl fun _ => trivial) (hctx_of_notin a_hi C_in hσ_in)) }
  obtain ⟨ledger', hLed', hled_ent⟩ := valToSym_transport_localLedger wit.ledger tr_led (fun _ _ => rfl)
    (fun _ _ => by dsimp only [tr_led, LocalShrLoanLedgerEntry.retTok])
    (fun ℓ ⟨h', sn, hh'⟩ => let ⟨h₀, sn₀, hh₀, _⟩ := hpres_loans.1 ℓ sn h' hh'; ⟨h₀, sn₀, hh₀⟩)
  obtain ⟨absLedger', hAbsLed', habs_ent⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω')
    (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs) (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms)
    (fun ℓ ⟨A, hA, sn, hsn⟩ => ⟨A, habs_eq ▸ hA, sn, hsn⟩)
    (fun e _ => e.hL) (fun e _ => e.hS) (fun e _ _ => let ⟨A, hA, h1, h2⟩ := e.hosted; ⟨A, habs_eq.symm ▸ hA, h1, h2⟩)
    (fun e _ A hA hid hcan q hq => e.hq_tot A (habs_eq ▸ hA) hid hcan q hq)
    (fun e _ => by unfold stateShrFracSumSym; rw [(hslot_sums (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id e.ℓ_root).1])
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => by simpa [SymState.crateStaticView, SymState.getStaticLoan?, hstatic_eq] using wit.statRes.inView x hx
      covers := fun ℓ τ hst => wit.statRes.covers ℓ τ (by simpa [SymState.crateStaticView, SymState.getStaticLoan?, hstatic_eq] using hst) }
  obtain ⟨dynStatRes', hDyn'⟩ := wit.dynStatRes.transport_congr
    (S₂ := wit.S) (L₂ := wit.L) (vals₂ := env'.vals) (Ω₂ := Ω')
    (fun _ _ hst _ => by simpa [SymState.getStaticLoan?, hstatic_eq] using hst)
    (fun _ _ _ => rfl) (fun _ d _ => d.hpin)
    (fun p d _ => by simpa [env', SymExecEnv.insertVal] using d.hstat) (fun ℓ τ₁ τ₂ h1 h2 => wit.dynStatRes.statUniq ℓ τ₁ τ₂ h1 h2)
  have hsubNonStat : ∀ ℓ,
      (SymHoleHostedLoanShr Ω' ℓ ∨ SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInState sc.ext Ω' ℓ) →
      (SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState sc.ext Ω ℓ) := fun ℓ hns => by
    rcases hns with ⟨h', sn, hh'⟩ | ⟨h', t, hh'⟩ | ⟨hext, hbm⟩
    · obtain ⟨h₀, sn₀, hh₀, _⟩ := hpres_loans.1 ℓ sn h' hh'; exact Or.inl ⟨h₀, sn₀, hh₀⟩
    · exact Or.inr (Or.inl (hpres_loans.2.2 ℓ ⟨h', t, hh'⟩))
    · exact Or.inr (Or.inr ⟨hext, write?_containsBorrowMut_rev hread hwrite (fun ℓ' => (hno_sym ℓ').2.2.2.2.2) ℓ hbm⟩)
  have hsubRoot : ∀ ℓ, IsExtPhysicalRootLoan sc.ext Ω' sc.sglob ℓ → IsExtPhysicalRootLoan sc.ext Ω sc.sglob ℓ := fun ℓ hr => by
    rcases hr with h1 | ⟨eg, heg, rfl, hst⟩ | h3 | h4
    · exact (hsubNonStat ℓ (Or.inl h1)).elim Or.inl (·.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
    · exact Or.inr (Or.inl ⟨eg, heg, rfl, by simpa [SymState.getStaticLoan?, hstatic_eq] using hst⟩)
    · exact (hsubNonStat ℓ (Or.inr (Or.inl h3))).elim Or.inl (·.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
    · exact (hsubNonStat ℓ (Or.inr (Or.inr h4))).elim Or.inl (·.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
  have hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob wit.L :=
    hinj.mono (fun _ _ _ hst => by simpa [SymState.getStaticLoan?, hstatic_eq] using hst) hsubRoot hsubNonStat
      (fun ℓ ⟨h', sn, hh'⟩ => let ⟨h₀, sn₀, hh₀, _⟩ := hpres_loans.1 ℓ sn h' hh'; ⟨h₀, sn₀, hh₀⟩)
      (fun _ ⟨A, hA, sn, hsn⟩ => ⟨A, habs_eq ▸ hA, sn, hsn⟩)
  have hwire' : CharonWireCoherent Ω' env'.innerOrigin wit.ectx :=
    CharonWireCoherent_of_abs_eq habs_eq hwire
  have hloans_sub := write?_allLoans_sub hread hwrite (fun ℓ => (hno_sym ℓ).2.2.2.2.1)
  have hmut_sub := write?_hasLoanMutAt_rev hread hwrite (fun _ _ hm => by cases hm)
  have hls_plug : ∀ (C_p : SymValCtx) ℓ, (C_p.plug (.sym σ ty)).containsLoanShr ℓ = true → (C_p.plug v).containsLoanShr ℓ = true :=
    fun C_p ℓ hs => by
      rw [← mem_shrLoansInVal_iff, mem_shrLoansInVal_plug] at hs ⊢
      rcases hs with hc | hw; exact Or.inl hc; rw [mem_shrLoansInVal_iff, (hno_sym ℓ).1] at hw; cases hw
  have hbr_plug : ∀ (C_p : SymValCtx) ℓ, (C_p.plug (.sym σ ty)).containsBorrowShrRes ℓ = true → (C_p.plug v).containsBorrowShrRes ℓ = true :=
    fun C_p ℓ hr => by
      rw [← mem_shrOrResBorrowsInVal_iff] at hr ⊢
      rcases hr with h1 | h2
      · rw [mem_shrBorrowsInVal_plug] at h1
        rcases h1 with hc | hw; exact Or.inl ((mem_shrBorrowsInVal_plug C_p v ℓ).mpr (Or.inl hc))
        rw [mem_shrBorrowsInVal_iff, (hno_sym ℓ).2.2.1] at hw; cases hw
      · rw [mem_resBorrowsInVal_plug] at h2
        rcases h2 with hc | hw; exact Or.inr ((mem_resBorrowsInVal_plug C_p v ℓ).mpr (Or.inl hc))
        rw [mem_resBorrowsInVal_iff, (hno_sym ℓ).2.2.2.1] at hw; cases hw
  have hpin_all' : AllShrRefLoansPinned Ω' wit.Γ_symB wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms := by
    refine ⟨?_, ?_, fun A hA => hpin_all.2.2.1 A (habs_eq ▸ hA),
      fun σ' e' hc' => hpin_all.2.2.2.1 σ' e' (hc'.imp (hsub_symB σ') id),
      fun sn' hsn' ℓ hlr => ?_⟩
    · rcases cntWrite?_root_replace hread hwrite with ⟨x₀, v_root, _, hx₀, hr_eq, hΩ'⟩ | ⟨_, _, _, _, _, hΩ'⟩ <;> subst hΩ'
      · intro y w' hy ℓ hlr; by_cases hyx : y = x₀
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          exact hpin_all.1 y v_root hx₀ ℓ (hr_eq ▸ hlr.imp (hls_plug h.ctx ℓ) (hbr_plug h.ctx ℓ))
        · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact hpin_all.1 y w' hy ℓ hlr
      · exact hpin_all.1
    · rcases cntWrite?_root_replace hread hwrite with ⟨_, _, _, _, _, hΩ'⟩ | ⟨u₀, v_root, _, hu₀, hr_eq, hΩ'⟩ <;> subst hΩ'
      · exact hpin_all.2.1
      · intro u' w' hu' ℓ hlr; by_cases huu : u' = u₀
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          exact hpin_all.2.1 u' v_root hu₀ ℓ (hr_eq ▸ hlr.imp (hls_plug h.ctx ℓ) (hbr_plug h.ctx ℓ))
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact hpin_all.2.1 u' w' hu' ℓ hlr
    · rw [List.mem_map] at hsn'; rcases hsn' with ⟨e', he', rfl⟩
      obtain ⟨e, he, rfl⟩ := hled_ent e' he'
      dsimp only [tr_led] at hlr
      rcases (hps_ex e he).choose_spec.choose_spec.2 with h_eq | ⟨C_in, _, he_plug, hsn_plug⟩
      · exact hpin_all.2.2.2.2 e.snap (List.mem_map_of_mem he) ℓ (h_eq ▸ hlr)
      · rw [hsn_plug] at hlr
        exact hpin_all.2.2.2.2 e.snap (List.mem_map_of_mem he) ℓ (he_plug ▸ hlr.imp (hls_plug C_in ℓ) (hbr_plug C_in ℓ))
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω' :=
    ⟨fun ℓ e₁ e₂ len ⟨hℓ, ℓ_a, ea, la, hma, hL⟩ => huns.1 ℓ e₁ e₂ len ⟨hloans_sub ℓ hℓ, ℓ_a, ea, la, hmut_sub ℓ_a _ hma, hL⟩,
     fun ℓ_a ea la hma hU A hA => huns.2.1 ℓ_a ea la (hmut_sub ℓ_a _ hma) hU A (habs_eq ▸ hA),
     fun ℓ ea la n hma => huns.2.2.1 ℓ ea la n (hmut_sub ℓ _ hma),
     fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 => huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ (hmut_sub ℓ₁ _ h1) (hmut_sub ℓ₂ _ h2)⟩
  have hsub_sbTy : ∀ s₀ t₀, SymStateHasSymBTy Ω' s₀ t₀ → SymStateHasSymBTy Ω s₀ t₀ := fun s₀ t₀ h0 => by
    have hc1 : SymStateContainsEnvSymBTy Ω' s₀ t₀ := by
      rcases h0 with h1 | h2 | ⟨B, hB, _, hm, ⟨ℓ, w, rfl, hw⟩ | ⟨ℓ, s, rfl, hw⟩⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨B, hB, Or.inl ⟨ℓ, w, hm, hw⟩⟩)
      · exact Or.inr (Or.inr ⟨B, hB, Or.inr ⟨ℓ, s, hm, hw⟩⟩)
    rcases write?_symStateContainsEnvSymBTy_rev hread hwrite (fun _ _ hs => by cases hs) s₀ t₀ hc1 with heq | hc0
    · cases heq
    · rcases hc0 with h1 | h2 | ⟨B, hB, ⟨ℓ, w, hm, hw⟩ | ⟨ℓ, s, hm, hw⟩⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨B, hB, _, hm, Or.inl ⟨ℓ, w, rfl, hw⟩⟩)
      · exact Or.inr (Or.inr ⟨B, hB, _, hm, Or.inr ⟨ℓ, s, rfl, hw⟩⟩)
  have hdag_step :
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω' env' := by
    unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, Hlist⟩
    isplitr
    · ipureintro
      refine ⟨by simpa [EdgeResCtxWF, SymState.AbsIdFresh, SymState.containsAbsId, habs_eq] using hwf_c,
        by simpa [HandoffEdgesWF, habs_eq] using hwf_e, hEnv,
        fun s₀ r τ₁ τ₂ hp₁ hp₂ => hcoh_d s₀ r τ₁ τ₂
          (hp₁.imp (fun ⟨B, hB, hr⟩ => ⟨B, habs_eq ▸ hB, hr⟩) (fun ⟨hb, hr⟩ => ⟨hsub_sbTy s₀ τ₁ hb, hr⟩))
          (hp₂.imp (fun ⟨B, hB, hr⟩ => ⟨B, habs_eq ▸ hB, hr⟩) (fun ⟨hb, hr⟩ => ⟨hsub_sbTy s₀ τ₂ hb, hr⟩)),
        fun A₁ hA₁ e₁ he₁ ℓ w_bm he_eq hnlb =>
          let ⟨τ₂, hpt, hcmp, hsl, hlm⟩ := hmut_d A₁ (habs_eq ▸ hA₁) e₁ he₁ ℓ w_bm he_eq hnlb
          ⟨τ₂, hpt, write?_loanMutEraseTyCompat_fwd hread hwrite (fun _ _ => rfl) ℓ τ₂ hcmp, hsl,
            fun ty' hma' => hlm ty' (hmut_sub ℓ ty' hma')⟩,
        ⟨fun k τ₁ τ₂ hact => hsr_d.1 k τ₁ τ₂ (fun ℓ hk => hloans_sub ℓ (hact ℓ hk)),
         fun ℓ e₁ e₂ len hl => hsr_d.2 ℓ e₁ e₂ len (hloans_sub ℓ hl)⟩,
        fun aid ha => hfr_d aid (by simpa [SymState.AbsIdFresh, SymState.containsAbsId, habs_eq] using ha),
        fun ℓ hl => hio_d ℓ (hloans_sub ℓ hl),
        fun A hA => hwu_d A (habs_eq ▸ hA), fun A hA => hru_d A (habs_eq ▸ hA)⟩
    · rw [habs_eq]
      iapply (BigSepL.bigSepL_mono (PROP := IProp GF) fun {_} {A} _ =>
        (OwnAbsDagEntry_congr_ctx (L₁ := wit.L) (L₂ := wit.L) (Γ₁ := wit.Γ) (Γ₂ := Γ')
          (Γ_symB₁ := wit.Γ_symB) (Γ_symB₂ := wit.Γ_symB) (S₁ := wit.S) (S₂ := wit.S)
          (U₁ := wit.U) (U₂ := wit.U) (env_exec := env_exec)
          (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)).1.trans
        (OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env') rfl))
      iexact Hlist
  have hshr_step :
      InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ⊢@{IProp GF}
      InterpAbsShrDagEager sc.env wit.L Γ' wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω' := by
    unfold InterpAbsShrDagEager; iintro ⟨%⟨h1, h2, h3⟩, Hlist⟩
    isplitr; · ipureintro; exact ⟨habs_eq ▸ h1, fun A hA => h2 A (habs_eq ▸ hA),
      fun aid ha => h3 aid (by simpa [SymState.AbsIdFresh, SymState.containsAbsId, habs_eq] using ha)⟩
    rw [habs_eq]
    iapply (BigSepL.bigSepL_mono (PROP := IProp GF) fun {_} {A} hm =>
      have hA := List.mem_of_getElem? hm
      (OwnAbsShrEntryEager_congr_ctx sc.env γt (wit.shrReqs A.id) A (wit.F_abs_free A.id)
        (fun _ _ _ _ => rfl)
        (fun e he σ' hs' => (SymValTypedEnv.get?_insert_ne _ (fun heq => by subst heq; rw [hσ_not_abs A hA e he] at hs'; cases hs') H_τ a_hi).symm)
        (fun _ _ _ _ => rfl)
        (fun _ _ σ₀ e₀ _ hgBf =>
          have hgB : wit.Γ_symB.get? σ₀ = some e₀ :=
            (hsymBFree.2.2 σ₀).1 (fun _ hs => by rw [hsymBFree.1] at hs; cases hs) ▸ hgBf
          ⟨fun _ _ => rfl,
            fun σ' hs' => (SymValTypedEnv.get?_insert_ne _ (fun heq => by subst heq; exact hfr_sb_or σ₀ e₀ hgB hs') H_τ a_hi).symm,
            fun _ _ => rfl⟩)
        (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).1)
    iexact Hlist
  ihave #Hbdp' := (BoxDerefPtrCoherence_write_nonBox sc.env sc.localPty? hwrite
    (by rw [boxDerefPtrPlacesInVal.eq_def]) hbdp_w.1
    fun bp hb inner p_heap inner_v hm hres hrd hll hraw =>
      let ⟨i', iv', h1, h2, h3, h4, h5⟩ := hbdp_w.2 bp hb inner p_heap inner_v hm hres hrd hll hraw
      ⟨i', iv', h1, h2, h3, h4, fun _ _ _ => ⟨rfl, rfl⟩, h5⟩) $$ Hbdp
  ihave Hdag' := hdag_step $$ Hdag; ihave Hshr' := hshr_step $$ HshrDag
  ihave Hled_n := hLed' $$ Hled; ihave Habs_n := hAbsLed' $$ HabsLed
  ihave Hstat_n := (show wit.statRes.inv ⊢@{IProp GF} statRes'.inv from .rfl) $$ Hstat
  ihave Hdyn_n := hDyn' $$ Hdyn
  let localShrSide' : LocalShrSidecar T GF Eff pc sc.env γt :=
    { entries := wit.localShrSide.entries.map fun s =>
        { s with snap := (ledger'.entries.find? (fun x => x.ℓ_root == s.ℓ_root)).map (·.snap) |>.getD s.snap }
      nodupRoot := by simpa [List.map_map, Function.comp_def] using wit.localShrSide.nodupRoot }
  have hlocSide' : localShrSide'.Covers ledger' (some wit.callShrBag.addrPins) :=
    ⟨fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_ent e' he'
      obtain ⟨s, hs, s1, s2, s3, s4, _, s6, s7, s8⟩ := hlocSide.lookup he
      refine ⟨{ s with snap := (ledger'.entries.find? (fun x => x.ℓ_root == s.ℓ_root)).map (·.snap) |>.getD s.snap },
        List.mem_map_of_mem hs, s1, s2, s3, s4, ?_, s6, s7, s8⟩
      have hfd := list_find?_eq_some_of_nodup (fun x => x.ℓ_root) ledger'.nodupRoot he'
      dsimp only; rw [show s.ℓ_root = (tr_led e he).ℓ_root from s1, hfd]; rfl,
     fun s' hs' => by rw [List.mem_map] at hs'; rcases hs' with ⟨s, hs, rfl⟩; simpa using hlocSide.mem_addrPins hs⟩
  have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) :=
    ⟨fun p hp => by
      simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
      obtain ⟨e, he, a1, a2, a3, a4, _⟩ := habs_ent e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, s1.trans a1.symm, s2.trans a2.symm, s3.trans a3.symm, s4.trans a4.symm⟩,
     fun _ hs _ hq => habsSide.mem_addrPins hs hq⟩
  have hfAbsFree' : CallShrWandsBag.fAbsFreeCoherent Ω' wit.F_abs wit.F_abs_free wit.callShrBag :=
    CallShrWandsBag_fAbsFreeCoherent_of_abs_eq hfAbsFree habs_eq
      (fun ℓ hl => by rw [← mem_allLoans_iff_containsLoan] at hl ⊢; exact hloans_sub ℓ hl)
  let wit' : CharonStateWit sc γt Ω' env' :=
    { L := wit.L, Γ := Γ', Γ_symB := wit.Γ_symB, vals_symB := vals_symB', S := wit.S
      anonTy? := wit.anonTy?, anonApp? := wit.anonApp?, F_loc := wit.F_loc, F_anon := wit.F_anon, F_abs := wit.F_abs
      complSyms := wit.complSyms, llbcLoc := wit.llbcLoc, llbcAnon := wit.llbcAnon
      slotRes := wit.slotRes, U := wit.U, ectx := wit.ectx, edges := wit.edges
      shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?
      ledger := ledger', absLedger := absLedger', statRes := statRes', dynStatRes := dynStatRes'
      extShrRetired := wit.extShrRetired, localShrSide := localShrSide', absShrSide := wit.absShrSide
      placePin := wit.placePin, slotResWit := wit.slotResWit
      Γ_symB_free := wit.Γ_symB_free, F_abs_free := wit.F_abs_free, callShrBag := wit.callShrBag
      callShrBagRetPinned := wit.callShrBagRetPinned, callShrBagParkedPinned := wit.callShrBagParkedPinned
      callShrSubpinsPinned := wit.callShrSubpinsPinned
      extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub
      opaqueSymBBag := wit.opaqueSymBBag }
  have hp6' : CharonPass6Coh sc γt Ω' env' wit' :=
    { slotResWitSome := hp6.slotResWitSome
      ledgerPolyCompat := fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_ent e' he'; exact hp6.ledgerPolyCompat e he
      absShrAligned := fun B hB ℓ sn hsn s hs hsr => by
        have hB₀ : B ∈ Ω.abs := habs_eq ▸ hB
        obtain ⟨h1, hno_sb, htop⟩ := hp6.absShrAligned B hB₀ ℓ sn hsn s hs hsr
        refine ⟨h1, hno_sb, fun ht => ?_⟩
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := htop ht
        refine ⟨c1, c2, c3, c4, fun σ' hσ' => ?_, c6, c7⟩
        have hne : σ' ≠ σ := fun heq => by
          subst heq
          have h0 := hσ_not_abs B hB₀ (.loanShr ℓ sn) hsn
          simp only [AbsProjEntry.containsSym] at h0
          rw [h0] at hσ'; cases hσ'
        exact (SymValTypedEnv.get?_insert_ne _ hne H_τ a_hi).trans (c5 σ' hσ')
      endableFlatMut := fun B hB => hp6.endableFlatMut B (habs_eq ▸ hB)
      opaqueBagCoh := opaqueSymBBagCoherent_of_write_disj hread hwrite
        (fun e _ => symValHasNoSymB_containsSymB_false v (toAbs_isPlain_implies_hasNoSymB hplain) e.σ)
        (fun _ _ => by simp [SymVal.containsSymB])
        hp6.opaqueBagCoh }
  imodintro; iexists env'; iframe Hpool Hψ
  iapply (CharonStateInterp_intro wit'); unfold CharonStateInterpBody
  isplitr; · ipureintro; exact hwf'
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns', hsbLeaf',
    fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_ent e' he'; exact hqret e he,
    hlocSide', habsSide', hsymBFree, hfAbsFree', hp6',
    hExtPin hwf wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired hextPin⟩
  iframe Hsglob Hloc' Han' Hpoly' HanonMut' Hbdp' Hdag' Hshr' Hbag Hled_n Habs_n Hstat_n Hdyn_n Hcomp Hlb Hret
/-- Default-`extPin` corollary of `CharonStateInterp_valToSym_withExtPin`. -/
theorem CharonStateInterp_valToSym
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hread : h.read? Ω = some v) (hnoLB : v.hasNoLoansOrBorrows = true)
    (hplain : v.isPlain = true) (hnoBorTy : ty.hasBorrows = false)
    (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true) (hfresh : Ω.SymFresh σ)
    (hwrite : h.write? Ω (.sym σ ty) = some Ω')
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v ty a)
    (hpbr : ∀ wit : CharonStateWit sc γt Ω env_exec, StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      (∀ σ₀ e₀, wit.Γ_symB.get? σ₀ = some e₀ → e₀.valSym.containsSym σ = false) → PlainValBridge krate sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglobSig Ω wit.Γ wit.Γ_symB wit.L wit.S γt env_exec h v σ ty)
    (hsub_ty : ∀ wit : CharonStateWit sc γt Ω env_exec, ValToSymHoleTyped sc Ω wit h ty)
    (hnotInShr_or_sym : h.insideLoanShr = false ∨
      ∃ σ_cur, v = .sym σ_cur ty ∧ ∀ el len, ty = .slice el → env_exec.vals σ_cur (.array el len) = none)
    (hbdp : ∀ (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal),
      BoxDerefTargetPreserved llbcLoc llbcLoc llbcAnon llbcAnon Ω Ω')
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match valOf env_exec with | some a => pure (env_exec.insertVal σ ty a) | none => Aeneas.ITree.ub "missing valToSym value") Ψ -∗
    |={⊤}=> ∃ env', NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env' ∗ Ψ env' :=
  CharonStateInterp_valToSym_withExtPin sc γt γf fr Ω Ω' env_exec valOf
    hread hnoLB hplain hnoBorTy hty hfresh hwrite hval hpbr hsub_ty hnotInShr_or_sym hbdp
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ h => h) TermPost Ψ
end ValToSymAndSymBSound
/-! ## Section 2B: Concrete `ToAbsEnvCoherent` & `PlainValBridge` Constructor (`[P1-3]`) -/
section ConcretePlainValBridge
variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
/-- Static `HiTypeEnv` / `HiCarrierBridge` coherence properties shared by `valToSym`, `valToSymB`, `anonToAbs`, and `borToAbs` (`OwnValReorgAux` laws). -/
structure ToAbsEnvCoherent (sc : CharonStateCtx T GF Eff pc krate fd) : Type 2 where
  adtCoh : AdtCodecBridgeCoh sc.opaqueAdts sc.env sc.ctx sc.bridge
  hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → sc.env.resolve? τ₁ = sc.env.resolve? τ₂
  hEraseSem : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → sc.env.resolveSem? τ₁ = sc.env.resolveSem? τ₂
  hEraseCoh : ∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true)
    (hcar : sc.ctx.carrier τ₁ = sc.ctx.carrier τ₂) (H : HiTyRel T GF Eff pc)
    (h₁ : sc.env.resolve? τ₁ = some H) (h₂ : sc.env.resolve? τ₂ = some H)
    (a₁ : sc.ctx.carrier τ₁) (b : H.HiTy),
    sc.bridge.rel τ₁ H h₁ a₁ b → sc.bridge.rel τ₂ H h₂ (cast hcar a₁) b
  hPatternTy : ∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
    sc.env.resolve? base = some H_b → sc.env.resolve? (.pattern base pat) = some H_p →
    H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty
  hTupResolves : ∀ elems H, elems ≠ [] → sc.env.resolve? (.tuple elems) = some H →
    ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
      (br : TupleSemBridge pc fs tupSem),
      H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env elems fs
  hStructResolves : ∀ id rs ts cs trs fieldTys H,
    structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (none, fieldTys) →
    sc.env.resolve? (.adt id rs ts cs trs) = some H →
    ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
      (br : TupleSemBridge pc fs tupSem),
      structFieldSymTys? sc.env.krate id rs ts cs trs = some fieldTys ∧
      H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env fieldTys fs
  hEnumResolves : ∀ id vid disc rs ts cs trs vd fieldTys H,
    enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid (some disc) sc.ctx.aliasFuel = some (vd, fieldTys) →
    sc.env.resolve? (.adt id rs ts cs trs) = some H →
    ∃ (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
      (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length),
      (vars[vidFin]).disc = disc ∧
      enumVariantFieldSymTys? sc.env.krate id vid disc rs ts cs trs = some fieldTys ∧
      H = enumHiTyRelWithSem vars hne enumSem br ∧ FieldHiListResolved sc.env fieldTys (vars[vidFin]).fields
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem plug_symValContainsSymTy {σ₀ : SymId} {τ₀ : SymTy} {v : SymVal}
    (hs : symValContainsSymTy σ₀ τ₀ v) : ∀ C : SymValCtx, symValContainsSymTy σ₀ τ₀ (C.plug v)
  | .hole => hs
  | .box C => .box (plug_symValContainsSymTy hs C)
  | .borrowMut _ C => .borrowMut (plug_symValContainsSymTy hs C)
  | .loanShr _ C => .loanShr (plug_symValContainsSymTy hs C)
  | .tuple pre C post => .tuple (List.mem_append_right pre (.head post)) (plug_symValContainsSymTy hs C)
  | .variant _ _ _ pre C post => .variant (List.mem_append_right pre (.head post)) (plug_symValContainsSymTy hs C)
  | .array _ pre C post => .array (List.mem_append_right pre (.head post)) (plug_symValContainsSymTy hs C)
  | .slice _ pre C post => .slice (List.mem_append_right pre (.head post)) (plug_symValContainsSymTy hs C)
omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem symHole_read?_containsEnvSymTy {Ω : SymState} {h : SymHole} {v : SymVal}
    (hr : h.read? Ω = some v) {σ₀ : SymId} {τ₀ : SymTy} (hs : symValContainsSymTy σ₀ τ₀ v) :
    SymStateContainsEnvSymTy Ω σ₀ τ₀ := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp [hx] at hr
    rename_i sl; cases sl <;> simp at hr; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hr
    exact Or.inl ⟨x, _, hx, plug_symValContainsSymTy hs C⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp [hu] at hr
    obtain rfl := SymValCtx.extract?_eq_some_iff.mp hr
    exact Or.inr (Or.inl ⟨u, _, hu, plug_symValContainsSymTy hs C⟩)
private theorem binds_insert_of_binds_same
    (Γ : SymValTypedEnv T GF Eff pc) {σ_cur σ : SymId}
    {H₁ H₂ : HiTyRel T GF Eff pc} {a₁ : H₁.HiTy} {a₂ : H₂.HiTy}
    (h₁ : Γ.Binds σ_cur H₁ a₁) (h₂ : Γ.Binds σ_cur H₂ a₂) :
    (Γ.insert σ H₁ a₁).Binds σ H₂ a₂ := by
  rcases h₁ with ⟨b₁, hb₁, hH₁, hv₁⟩; rcases h₂ with ⟨b₂, hb₂, hH₂, hv₂⟩
  cases Option.some.inj (hb₁.symm.trans hb₂)
  cases hH₁; cases hH₂; cases hv₁; cases hv₂
  exact SymValTypedEnv.binds_insert_self Γ σ _ _
/-- Concrete `PlainValBridge` constructor (`[P1-3]`, `[P1-B112-5]`) proved directly from `OwnValLoanFrac_eqUpToErasedRegions_iff` and `OwnValLoanFrac_evalSymVal_to_hiOwnRel`. -/
theorem mkPlainValBridge
    (sc : CharonStateCtx T GF Eff pc krate fd) (henv : ToAbsEnvCoherent sc)
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv sc.ctx} {vals_symB : SymValEnv sc.ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare} (γt : LLBCThreadId)
    (coh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy} {H_τ : HiTyRel T GF Eff pc}
    (hread : h.read? Ω = some v) (hplain : v.isPlain = true)
    (hnbd : boxDerefPtrPlacesInVal v = []) (hres_ty : sc.env.resolve? ty = some H_τ)
    (heval_ex : ∃ a_l1 : sc.ctx.carrier ty, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v ty a_l1)
    (hnotInShr_or_sym : h.insideLoanShr = false ∨
      ∃ σ_cur, v = .sym σ_cur ty ∧ ∀ el len, ty = .slice el → env_exec.vals σ_cur (.array el len) = none)
    (hanon_plug : ∀ u C slotRes U placePin τ_u v_llbc a_l1,
      h = .anonHole u C → C.insideBorrowMut = true → Ω.getAnon? u = some (C.plug v) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v ty a_l1 →
      AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin (C.plug v) τ_u v_llbc ⊢@{IProp GF}
        AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
          (Ω.setAnon u (C.plug (.sym σ ty))) (env_exec.insertVal σ ty a_l1) placePin (C.plug (.sym σ ty)) τ_u v_llbc) :
    PlainValBridge krate sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglobSig Ω Γ Γ_symB L S γt env_exec h v σ ty where
  eval_exists := heval_ex
  to_ownRel a_l1 ha_ev := by
    refine ⟨H_τ, hres_ty, ?_⟩
    rcases hnotInShr_or_sym with hnotIn | ⟨σ_cur, rfl, hno_sl_arr⟩
    · refine Or.inl ⟨hnotIn, fun F τ_sub v_sub heq => ⟨(henv.hEraseRes heq).symm.trans hres_ty, ?_⟩⟩
      exact (OwnValLoanFrac_eqUpToErasedRegions_iff sc.env L Γ Γ_symB S γt henv.hEraseRes henv.hEraseSem F v ty τ_sub v_sub heq).mpr.trans
        (OwnValLoanFrac_evalSymVal_to_hiOwnRel sc.opaqueAdts sc.env sc.ctx sc.bridge henv.adtCoh sc.sglob sc.sglobSig
          Ω Γ Γ_symB S L env_exec γt coh henv.hEraseRes henv.hEraseCoh henv.hPatternTy henv.hTupResolves
          henv.hStructResolves henv.hEnumResolves ha_ev hplain hnbd (fun σ₀ τ₀ hs => symHole_read?_containsEnvSymTy hread hs)
          F v_sub hres_ty)
    · have hc : SymStateContainsEnvSymTy Ω σ_cur ty := symHole_read?_containsEnvSymTy hread .sym
      rcases coh.symCoherent σ_cur ty hc with
        ⟨H₀, hr₀, a_hi₀, a_l1₀, hbinds, hg₀, hrel₀⟩ |
        ⟨el, len, _, _, _, _, a_arr, hτ_sl, _, _, hg_arr, _, _, _⟩
      · have hH : H₀ = H_τ := Option.some.inj (hr₀.symm.trans hres_ty); cases hH
        obtain ⟨a_cur, hget_cur, _, hself, _⟩ := evalSymVal_sym_alpha_transfer hno_sl_arr ty a_l1 ha_ev
        have ha_eq : a_l1₀ = a_l1 := Option.some.inj (hg₀.symm.trans ((eq_of_heq (hself rfl)) ▸ hget_cur)); cases ha_eq
        refine Or.inr ⟨a_hi₀, hrel₀, fun F τ_sub v_sub => ?_⟩
        unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
        cases sc.env.resolve? τ_sub with
        | none => exact .rfl
        | some H_sub =>
          iintro ⟨%a', %hb', Hown⟩; iexists a'
          isplitr; · ipureintro; exact binds_insert_of_binds_same Γ hbinds hb'
          · iexact Hown
      · exact absurd hg_arr (by rw [hno_sl_arr el len hτ_sl]; intro h; cases h)
  anon_mut_borrow_plug := hanon_plug
/-- Zero-obligation `PlainValBridge` constructor when `h.isLocal = true ∨ h.insideBorrowMut = false` (covering all `SolveStateRel`-emitted `valToSym` steps and all local holes). -/
theorem mkPlainValBridge_of_notAnonBorrowMut
    (sc : CharonStateCtx T GF Eff pc krate fd) (henv : ToAbsEnvCoherent sc)
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv sc.ctx} {vals_symB : SymValEnv sc.ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare} (γt : LLBCThreadId)
    (coh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy} {H_τ : HiTyRel T GF Eff pc}
    (hread : h.read? Ω = some v) (hplain : v.isPlain = true)
    (hnbd : boxDerefPtrPlacesInVal v = []) (hres_ty : sc.env.resolve? ty = some H_τ)
    (heval_ex : ∃ a_l1 : sc.ctx.carrier ty, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v ty a_l1)
    (hnotInShr_or_sym : h.insideLoanShr = false ∨
      ∃ σ_cur, v = .sym σ_cur ty ∧ ∀ el len, ty = .slice el → env_exec.vals σ_cur (.array el len) = none)
    (hnbm : h.isLocal = true ∨ h.insideBorrowMut = false) :
    PlainValBridge krate sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglobSig Ω Γ Γ_symB L S γt env_exec h v σ ty :=
  mkPlainValBridge sc henv γt coh hread hplain hnbd hres_ty heval_ex hnotInShr_or_sym
    fun _ _ _ _ _ _ _ _ hh hbm => False.elim (by
      rcases hnbm with hl | hnb
      · simp [hh, SymHole.isLocal] at hl
      · simp [hh, SymHole.insideBorrowMut, SymHole.ctx, hbm] at hnb)
end ConcretePlainValBridge
section StateRelSoundToAbsCanaries
private noncomputable example := @CharonStateInterp_valToSym_withExtPin
private noncomputable example := @CharonStateInterp_valToSym
private noncomputable example := @mkPlainValBridge
private noncomputable example := @mkPlainValBridge_of_notAnonBorrowMut
end StateRelSoundToAbsCanaries
end Aeneas.IrisWP
