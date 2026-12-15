import Proofs.Aeneas.Sym.StateWF.BasicWF
import Proofs.Aeneas.Sym.DagAndSig

/-!
# Borrow-to-Loan Backing, Multiplicity Conservation, & Projector Coverage Core (`Aeneas.Sym.StateWF.CountingWFCore`)

Core definitions, counting bridges, and storage/basic preservation primitives for `M23`
(`Proofs.Aeneas.Sym.StateWF.CountingWF`), split for `<= 3,500`-LoC module modularity:
1. List, `ExtTreeMap`, `SymVal`, & `SymHole` counting bridges.
2. Borrow-to-loan backing & multiplicity conservation (`ShrBorrowsBacked`, `MutBorrowsBacked`,
   `MutLoanConservation`).
3. Symbolic projector region-mask coverage (`AbsEntryMaskWF`, `ProjMaskWF`, `ProjRegionConservation`,
   `ProjCoverageWF`, and `valToAbsEntries?` bridges).
4. `CountingWF` & `StateWF` bundles plus generic count-preservation, plain-write, and
   `storageLive`/`killLocal`/`allocAnonAt`/`storageDead`/`moveToAnon`/`eraseAnon` lemmas.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym

open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg

/-! ## Section 1: List, `ExtTreeMap`, `SymVal`, & Hole Counting Bridges -/

section CountingBridges

/-! ### 1.1 Generic `ExtTreeMap` & `List` Sum/Perm Bridges -/

theorem cntSum_extTreeMap_insert {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) (cnt : β → Nat) (k : α) (v_new : β) :
    ((m.insert k v_new).toList.map fun p => cnt p.2).sum +
      (match m[k]? with | some v_old => cnt v_old | none => 0) =
    (m.toList.map fun p => cnt p.2).sum + cnt v_new := by
  classical
  have h := count_flatMap_extTreeMap_insert m (fun b => List.replicate (cnt b) ()) k v_new ()
  have hconv : ∀ (l : List (α × β)),
      (l.flatMap fun p => List.replicate (cnt p.2) ()).count () = (l.map fun p => cnt p.2).sum := by
    intro l
    rw [count_flatMap_eq_sum]
    congr 1
    apply List.map_congr_left
    intro p _
    simp
  rw [hconv, hconv] at h
  simp only [List.count_replicate, beq_self_eq_true, ↓reduceIte] at h
  cases hk : m[k]? with
  | none => simp only [hk] at h ⊢; exact h
  | some v_old => simp only [hk] at h ⊢; exact h

theorem cntSum_extTreeMap_erase {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) (cnt : β → Nat) (k : α) :
    ((m.erase k).toList.map fun p => cnt p.2).sum +
      (match m[k]? with | some v_old => cnt v_old | none => 0) =
    (m.toList.map fun p => cnt p.2).sum := by
  classical
  have h := count_flatMap_extTreeMap_erase m (fun b => List.replicate (cnt b) ()) k ()
  have hconv : ∀ (l : List (α × β)),
      (l.flatMap fun p => List.replicate (cnt p.2) ()).count () = (l.map fun p => cnt p.2).sum := by
    intro l
    rw [count_flatMap_eq_sum]
    congr 1
    apply List.map_congr_left
    intro p _
    simp
  rw [hconv, hconv] at h
  cases hk : m[k]? with
  | none => simp only [hk] at h ⊢; exact h
  | some v_old => simp only [hk, List.count_replicate, beq_self_eq_true, ↓reduceIte] at h ⊢; exact h

theorem cntExtTreeMap_empty_toList {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] :
    (∅ : Std.ExtTreeMap α β cmp).toList = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_empty] at hp; cases hp

theorem cntExtTreeMap_toList_pairwise_ne {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (m : Std.ExtTreeMap α β cmp) :
    m.toList.Pairwise (fun p₁ p₂ => p₁.1 ≠ p₂.1) :=
  m.distinct_keys_toList.imp fun hne heq => hne (Std.LawfulEqCmp.compare_eq_iff_eq.mpr heq)

theorem cntExtTreeMap_toList_nodup {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (m : Std.ExtTreeMap α β cmp) :
    m.toList.Nodup :=
  (cntExtTreeMap_toList_pairwise_ne m).imp fun hne heq => hne (congrArg Prod.fst heq)

theorem cntPerm_of_nodup_iff {α : Type} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact .nil | cons y _ => exact absurd ((hiff y).mpr (.head _)) (by simp)
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem ((hiff x).mp (.head _))
    have hmid : (pre ++ x :: post).Perm (x :: (pre ++ post)) := List.perm_middle
    have hy_cons := List.nodup_cons.mp (hmid.nodup_iff.mp hy)
    refine (List.Perm.cons x (ih hx.2 hy_cons.2 fun a => ?_)).trans hmid.symm
    have h1 := hiff a; simp only [List.mem_cons, List.mem_append] at h1 ⊢
    constructor
    · intro ha; have hne : a ≠ x := fun he => hx.1 (he ▸ ha)
      rcases h1.mp (Or.inr ha) with hp | (rfl | hpost)
      · exact Or.inl hp
      · exact absurd rfl hne
      · exact Or.inr hpost
    · intro ha; have hne : a ≠ x := fun he => hy_cons.1 (he ▸ List.mem_append.mpr ha)
      have hm : a ∈ pre ++ x :: post := by simp [List.mem_append, List.mem_cons]; exact ha.elim Or.inl (fun h => Or.inr (Or.inr h))
      rcases h1.mpr (by simpa only [List.mem_append, List.mem_cons] using hm) with rfl | hrest
      · exact absurd rfl hne
      · exact hrest

theorem cntExtTreeMap_map_toList_perm {α β γ : Type} [DecidableEq α] [DecidableEq γ]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) (f : β → γ) :
    (m.map (fun _ v => f v)).toList.Perm (m.toList.map fun p => (p.1, f p.2)) := by
  have hnd1 := cntExtTreeMap_toList_nodup (m.map (fun _ v => f v))
  have hnd2 : (m.toList.map fun p : α × β => (p.1, f p.2)).Nodup := by
    have hpw := cntExtTreeMap_toList_pairwise_ne m
    generalize m.toList = ps at hpw
    induction ps with
    | nil => exact .nil
    | cons p ps ih =>
      rw [List.pairwise_cons] at hpw
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hpw.2⟩
      obtain ⟨q, hq, heq⟩ := List.mem_map.mp hm
      exact hpw.1 q hq (congrArg Prod.fst heq).symm
  apply cntPerm_of_nodup_iff hnd1 hnd2
  intro ⟨k, w⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_map,
    Option.map_eq_some_iff, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(k, v), (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hv, rfl⟩
  · rintro ⟨⟨k', v⟩, hm, heq⟩
    injection heq with hk hw
    subst hk hw
    exact ⟨v, (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mp hm, rfl⟩

theorem cntPerm_flatMap {α β : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → List β) :
    (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact .append_left (f x) ih
  | swap _ _ l => simp only [List.flatMap_cons, ← List.append_assoc]; exact .append_right (l.flatMap f) List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem cntPerm_sum_map {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → Nat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap x y l => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem cntPerm_cons_removeAbs_aux :
    ∀ (abs : List RegionAbs) (aid : AbsId) (A : RegionAbs),
      abs.find? (fun B => B.id == aid) = some A →
      abs.countP (fun B => B.id == aid) ≤ 1 →
      abs.Perm (A :: abs.filter (fun B => B.id != aid))
  | [], _, _, hfind, _ => by simp at hfind
  | B :: Bs, aid, A, hfind, huniq => by
    simp only [List.find?_cons] at hfind
    simp only [List.countP_cons] at huniq
    by_cases hB : (B.id == aid) = true
    · simp only [hB, ↓reduceIte, Option.some.injEq] at hfind huniq
      subst hfind
      have haid : B.id = aid := beq_iff_eq.mp hB
      have hzero : Bs.countP (fun C => C.id == aid) = 0 := by omega
      have hfilt : Bs.filter (fun C => C.id != aid) = Bs := by
        apply List.filter_eq_self.mpr
        intro C hC
        have hc : C.id ≠ aid := fun he => by
          have hpos := List.countP_pos_iff (p := fun C : RegionAbs => C.id == aid) |>.mpr ⟨C, hC, beq_iff_eq.mpr he⟩
          omega
        simp [hc]
      simp [haid, hfilt]
    · have hBf : (B.id == aid) = false := Bool.eq_false_iff.mpr hB
      have hneid : B.id ≠ aid := fun he => hB (beq_iff_eq.mpr he)
      simp only [hBf] at hfind
      simp only [hBf, Bool.false_eq_true, ↓reduceIte] at huniq
      simp only [List.filter_cons, bne_iff_ne.mpr hneid, ↓reduceIte]
      exact (List.Perm.cons B (cntPerm_cons_removeAbs_aux Bs aid A hfind huniq)).trans (List.Perm.swap A B _)

private theorem cntPerm_updateAbsEntries_aux :
    ∀ (abs : List RegionAbs) (aid : AbsId) (A : RegionAbs) (es' : List AbsProjEntry),
      abs.find? (fun B => B.id == aid) = some A →
      abs.countP (fun B => B.id == aid) ≤ 1 →
      (abs.map fun B => if B.id == aid then { B with entries := es' } else B).Perm
        ({ A with entries := es' } :: abs.filter (fun B => B.id != aid))
  | [], _, _, _, hfind, _ => by simp at hfind
  | B :: Bs, aid, A, es', hfind, huniq => by
    simp only [List.find?_cons] at hfind
    simp only [List.countP_cons] at huniq
    by_cases hB : (B.id == aid) = true
    · simp only [hB, ↓reduceIte, Option.some.injEq] at hfind huniq
      subst hfind
      have haid : B.id = aid := beq_iff_eq.mp hB
      have hzero : Bs.countP (fun C => C.id == aid) = 0 := by omega
      have hnone : ∀ C ∈ Bs, C.id ≠ aid := fun C hC he => by
        have hpos := List.countP_pos_iff (p := fun C : RegionAbs => C.id == aid) |>.mpr ⟨C, hC, beq_iff_eq.mpr he⟩
        omega
      have hmap : (Bs.map fun C => if C.id == aid then { C with entries := es' } else C) = Bs := by
        have aux : ∀ l : List RegionAbs, (∀ C ∈ l, C.id ≠ aid) →
            (l.map fun C => if C.id == aid then { C with entries := es' } else C) = l := by
          intro l hl
          induction l with
          | nil => rfl
          | cons C Cs ih =>
            simp only [List.map_cons, beq_false_of_ne (hl C (.head _)), Bool.false_eq_true, ↓reduceIte,
              ih (fun D hD => hl D (.tail _ hD))]
        exact aux Bs hnone
      have hfilt : Bs.filter (fun C => C.id != aid) = Bs := by
        apply List.filter_eq_self.mpr
        intro C hC
        simp [hnone C hC]
      simp only [List.map_cons, haid, beq_self_eq_true, ↓reduceIte, hmap, List.filter_cons,
        bne_self_eq_false, Bool.false_eq_true, hfilt]
      exact List.Perm.refl _
    · have hBf : (B.id == aid) = false := Bool.eq_false_iff.mpr hB
      have hneid : B.id ≠ aid := fun he => hB (beq_iff_eq.mpr he)
      simp only [hBf] at hfind
      simp only [hBf, Bool.false_eq_true, ↓reduceIte] at huniq
      rw [List.map_cons, List.filter_cons]; simp only [hBf, Bool.false_eq_true, ↓reduceIte, bne_iff_ne.mpr hneid]
      exact (List.Perm.cons B (cntPerm_updateAbsEntries_aux Bs aid A es' hfind huniq)).trans (List.Perm.swap _ B _)

theorem cntPerm_cons_removeAbs_of_findAbs? {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hfind : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    Ω.abs.Perm (A :: (Ω.removeAbs aid).abs) :=
  cntPerm_cons_removeAbs_aux Ω.abs aid A hfind huniq

theorem cntPerm_updateAbsEntries_of_findAbs? {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (es' : List AbsProjEntry) (hfind : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    (Ω.updateAbsEntries aid es').abs.Perm ({ A with entries := es' } :: (Ω.removeAbs aid).abs) :=
  cntPerm_updateAbsEntries_aux Ω.abs aid A es' hfind huniq

/-! ### 1.2 Complete Occurrence Lists & `count` Bridges (`allMutLoans`, `allShrLoans`, `allShrResBorrows`) -/

/-- All reserved borrow identifiers occurring in a `LocalSlot`. -/
def LocalSlot.resBorrows : LocalSlot → List LLBC.Loan
  | .dead _ => []
  | .live v => resBorrowsInVal v

/-- All shared and reserved borrow identifiers occurring across `Ω`. -/
def SymState.allShrResBorrows (Ω : SymState) : List LLBC.Loan :=
  Ω.locals.toList.flatMap (fun (_, s) => s.shrBorrows ++ s.resBorrows) ++
  Ω.anons.toList.flatMap (fun (_, v) => shrBorrowsInVal v ++ resBorrowsInVal v) ++
  Ω.abs.flatMap (fun A => shrBorrowsInAbs A ++ resBorrowsInAbs A)

theorem mem_allShrResBorrows_iff_containsBorrowShrRes (Ω : SymState) (ℓ : LLBC.Loan) :
    ℓ ∈ Ω.allShrResBorrows ↔ Ω.containsBorrowShrRes ℓ := by
  simp only [SymState.allShrResBorrows, SymState.containsBorrowShrRes, List.mem_append,
    List.mem_flatMap, SymState.getLocal?_eq_some_iff_mem_toList,
    SymState.getAnon?_eq_some_iff_mem_toList]
  constructor
  · rintro ((⟨⟨x, s⟩, hm, hmem⟩ | ⟨⟨u, v⟩, hm, hmem⟩) | ⟨A, hA, hmem⟩)
    · cases s with
      | dead _ => simp [LocalSlot.shrBorrows, LocalSlot.resBorrows] at hmem
      | live v => exact Or.inl ⟨x, v, hm, (mem_shrOrResBorrowsInVal_iff ℓ v).mp hmem⟩
    · exact Or.inr (Or.inl ⟨u, v, hm, (mem_shrOrResBorrowsInVal_iff ℓ v).mp hmem⟩)
    · simp only [shrBorrowsInAbs, resBorrowsInAbs, List.mem_flatMap] at hmem
      refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ?_⟩)
      rcases hmem with ⟨e, he, hmem'⟩ | ⟨e, he, hmem'⟩
      · exact ⟨e, he, (mem_shrOrResBorrowsInAbsEntry_iff ℓ e).mp (Or.inl hmem')⟩
      · exact ⟨e, he, (mem_shrOrResBorrowsInAbsEntry_iff ℓ e).mp (Or.inr hmem')⟩
  · rintro (⟨x, v, hm, hc⟩ | ⟨u, v, hm, hc⟩ | ⟨A, hA, hc⟩)
    · exact Or.inl (Or.inl ⟨(x, .live v), hm, (mem_shrOrResBorrowsInVal_iff ℓ v).mpr hc⟩)
    · exact Or.inl (Or.inr ⟨(u, v), hm, (mem_shrOrResBorrowsInVal_iff ℓ v).mpr hc⟩)
    · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc
      obtain ⟨e, he, hce⟩ := hc
      refine Or.inr ⟨A, hA, ?_⟩
      rcases (mem_shrOrResBorrowsInAbsEntry_iff ℓ e).mpr hce with h1 | h2
      · exact Or.inl (List.mem_flatMap.mpr ⟨e, he, h1⟩)
      · exact Or.inr (List.mem_flatMap.mpr ⟨e, he, h2⟩)

theorem count_mutLoansInVal_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    (mutLoansInVal (C.plug v)).count ℓ = (mutLoansInCtx C).count ℓ + (mutLoansInVal v).count ℓ := by
  rw [(mutLoansInVal_plug_perm C v).count_eq, List.count_append]

theorem count_shrLoansInVal_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    (shrLoansInVal (C.plug v)).count ℓ = (shrLoansInCtx C).count ℓ + (shrLoansInVal v).count ℓ := by
  rw [(shrLoansInVal_plug_perm C v).count_eq, List.count_append]

theorem count_resBorrowsInVal_plug (C : SymValCtx) (v : SymVal) (ℓ : LLBC.Loan) :
    (resBorrowsInVal (C.plug v)).count ℓ = (resBorrowsInCtx C).count ℓ + (resBorrowsInVal v).count ℓ := by
  rw [(resBorrowsInVal_plug_perm C v).count_eq, List.count_append]

theorem count_symBsInVal_plug (C : SymValCtx) (v : SymVal) (σ : SymId) :
    (symBsInVal (C.plug v)).count σ = (symBsInCtx C).count σ + (symBsInVal v).count σ := by
  rw [(symBsInVal_plug_perm C v).count_eq, List.count_append]

theorem count_allMutLoans_eq (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.allMutLoans.count ℓ =
      (Ω.locals.toList.flatMap (fun p => p.2.mutLoans)).count ℓ +
      (Ω.anons.toList.flatMap (fun p => mutLoansInVal p.2)).count ℓ +
      (Ω.abs.flatMap mutLoansInAbs).count ℓ := by
  simp only [SymState.allMutLoans, List.count_append]

theorem count_allShrLoans_eq (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.allShrLoans.count ℓ =
      (Ω.locals.toList.flatMap (fun p => p.2.shrLoans)).count ℓ +
      (Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ +
      (Ω.staticLoans.toList.map Prod.fst).count ℓ +
      (Ω.abs.flatMap shrLoansInAbs).count ℓ := by
  simp only [SymState.allShrLoans, List.count_append]

theorem count_allShrResBorrows_eq (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.allShrResBorrows.count ℓ =
      (Ω.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ +
      (Ω.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ +
      (Ω.abs.flatMap (fun A => shrBorrowsInAbs A ++ resBorrowsInAbs A)).count ℓ := by
  simp only [SymState.allShrResBorrows, List.count_append]

theorem SymVal.hasLoans_false_iff (v : SymVal) :
    v.hasLoans = false ↔ mutLoansInVal v = [] ∧ shrLoansInVal v = [] := by
  constructor
  · intro h
    have hnd : ∀ ℓ, v.containsLoanMut ℓ = false ∧ v.containsLoanShr ℓ = false := by
      intro ℓ
      induction v using SymVal.ind with
      | loanMut _ _ | loanShr _ _ => simp [SymVal.hasLoans] at h
      | box _ ih | borrowMut _ _ ih =>
        simp only [SymVal.hasLoans] at h
        simpa [SymVal.containsLoanMut, SymVal.containsLoanShr] using ih h
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
        simp only [SymVal.containsLoanMut, SymVal.containsLoanShr, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        exact ⟨fun ⟨f, hf⟩ => (ih f hf (h ⟨f, hf⟩)).1, fun ⟨f, hf⟩ => (ih f hf (h ⟨f, hf⟩)).2⟩
      | _ => simp [SymVal.containsLoanMut, SymVal.containsLoanShr]
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun ℓ hm => ?_, List.eq_nil_iff_forall_not_mem.mpr fun ℓ hm => ?_⟩
    · rw [mem_mutLoansInVal_iff, (hnd ℓ).1] at hm; cases hm
    · rw [mem_shrLoansInVal_iff, (hnd ℓ).2] at hm; cases hm
  · rintro ⟨hm, hs⟩
    induction v using SymVal.ind with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      simp [SymVal.hasLoans]
    | loanMut ℓ ty =>
      have : ℓ ∈ mutLoansInVal (.loanMut ℓ ty) := (mem_mutLoansInVal_iff ℓ (.loanMut ℓ ty)).mpr (by simp [SymVal.containsLoanMut])
      rw [hm] at this; cases this
    | loanShr ℓ snap =>
      have : ℓ ∈ shrLoansInVal (.loanShr ℓ snap) := (mem_shrLoansInVal_iff ℓ _).mpr (by simp [SymVal.containsLoanShr])
      rw [hs] at this; cases this
    | box inner ih =>
      simp only [mutLoansInVal, collectInVal_box] at hm
      simp only [shrLoansInVal, collectInVal_box] at hs
      simpa [SymVal.hasLoans] using ih hm hs
    | borrowMut ℓ inner ih =>
      simp only [mutLoansInVal, collectInVal_borrowMut] at hm
      simp only [shrLoansInVal, collectInVal_borrowMut] at hs
      simpa [SymVal.hasLoans] using ih hm hs
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [mutLoansInVal, shrLoansInVal, collectInVal_tuple, collectInVal_variant,
        collectInVal_array, collectInVal_slice, List.flatMap_eq_nil_iff] at hm hs
      simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
      intro ⟨f, hf⟩
      exact ih f hf (hm f hf) (hs f hf)

theorem SymVal.hasBorrows_false_imp (v : SymVal) (h : v.hasBorrows = false) :
    mutBorrowsInVal v = [] ∧ shrBorrowsInVal v = [] ∧ resBorrowsInVal v = [] ∧ symBsInVal v = [] := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [mutBorrowsInVal, shrBorrowsInVal, resBorrowsInVal, symBsInVal, collectInVal]
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ =>
    simp [SymVal.hasBorrows] at h
  | loanShr _ _ ih =>
    simp only [SymVal.hasBorrows] at h
    obtain ⟨h1, h2, h3, h4⟩ := ih h
    simp [mutBorrowsInVal, shrBorrowsInVal, resBorrowsInVal, symBsInVal, collectInVal_loanShr, h1, h2, h3, h4]
  | box _ ih =>
    simp only [SymVal.hasBorrows] at h
    obtain ⟨h1, h2, h3, h4⟩ := ih h
    simp [mutBorrowsInVal, shrBorrowsInVal, resBorrowsInVal, symBsInVal, collectInVal_box, h1, h2, h3, h4]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [mutBorrowsInVal, shrBorrowsInVal, resBorrowsInVal, symBsInVal,
      collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      List.flatMap_eq_nil_iff]
    refine ⟨fun f hf => (ih f hf (h ⟨f, hf⟩)).1,
            fun f hf => (ih f hf (h ⟨f, hf⟩)).2.1,
            fun f hf => (ih f hf (h ⟨f, hf⟩)).2.2.1,
            fun f hf => (ih f hf (h ⟨f, hf⟩)).2.2.2⟩

theorem SymVal.hasResBorrow_false_imp (v : SymVal) (h : v.hasResBorrow = false) :
    resBorrowsInVal v = [] := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp [resBorrowsInVal, collectInVal]
  | borrowRes _ _ => simp [SymVal.hasResBorrow] at h
  | box _ ih => simpa [resBorrowsInVal, collectInVal_box] using ih (by simpa [SymVal.hasResBorrow] using h)
  | borrowMut _ _ ih => simpa [resBorrowsInVal, collectInVal_borrowMut] using ih (by simpa [SymVal.hasResBorrow] using h)
  | loanShr _ _ ih => simpa [resBorrowsInVal, collectInVal_loanShr] using ih (by simpa [SymVal.hasResBorrow] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [resBorrowsInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      List.flatMap_eq_nil_iff]
    exact fun f hf => ih f hf (h ⟨f, hf⟩)

theorem SymVal.hasNoLoansOrBorrows_true_imp (v : SymVal) (h : v.hasNoLoansOrBorrows = true) :
    mutLoansInVal v = [] ∧ shrLoansInVal v = [] ∧ mutBorrowsInVal v = [] ∧
    shrBorrowsInVal v = [] ∧ resBorrowsInVal v = [] ∧ symBsInVal v = [] := by
  rw [SymVal.hasNoLoansOrBorrows_iff] at h
  obtain ⟨hl1, hl2⟩ := (SymVal.hasLoans_false_iff v).mp h.1
  obtain ⟨hb1, hb2, hb3, hb4⟩ := SymVal.hasBorrows_false_imp v h.2
  exact ⟨hl1, hl2, hb1, hb2, hb3, hb4⟩

/-! ### 1.3 `SymHole.write?` Balance & Disjoint-Context Helpers -/

theorem cntWrite?_root_replace {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω') :
    (∃ x v_root, h = .localHole x h.ctx ∧ Ω.getLocal? x = some (.live v_root) ∧
      v_root = h.ctx.plug v_old ∧ Ω' = Ω.setLocal x (.live (h.ctx.plug w))) ∨
    (∃ u v_root, h = .anonHole u h.ctx ∧ Ω.getAnon? u = some v_root ∧
      v_root = h.ctx.plug v_old ∧ Ω' = Ω.setAnon u (h.ctx.plug w)) := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hread
    cases hx : Ω.getLocal? x <;> simp only [hx] at hread <;> try contradiction
    rename_i slot; cases slot <;> simp only at hread <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hread; simp only [SymHole.write?, hx] at hwrite
    split at hwrite <;> try contradiction
    injection hwrite with hEq; exact Or.inl ⟨x, _, rfl, hx, hread, hEq.symm⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hread
    cases hu : Ω.getAnon? u <;> simp only [hu] at hread <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hread; simp only [SymHole.write?, hu] at hwrite
    split at hwrite <;> try contradiction
    injection hwrite with hEq; exact Or.inr ⟨u, _, rfl, hu, hread, hEq.symm⟩

theorem cntWrite?_hole_count_bal {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (fs : LocalSlot → List Nat) (fv : SymVal → List Nat) (a : Nat)
    (hlive : ∀ v, fs (.live v) = fv v)
    (hplug : ∀ (C : SymValCtx) v,
      (fv (C.plug v)).count a + (fv v_old).count a = (fv (C.plug v_old)).count a + (fv v).count a) :
    (Ω'.locals.toList.flatMap (fun p => fs p.2)).count a +
      (Ω'.anons.toList.flatMap (fun p => fv p.2)).count a + (fv v_old).count a =
    (Ω.locals.toList.flatMap (fun p => fs p.2)).count a +
      (Ω.anons.toList.flatMap (fun p => fv p.2)).count a + (fv w).count a := by
  rcases cntWrite?_root_replace hread hwrite with
    ⟨x, _, _, hx, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
  · have hins := count_flatMap_extTreeMap_insert Ω.locals fs x (.live (h.ctx.plug w)) a
    simp only [SymState.setLocal, SymState.getLocal?] at hx hins ⊢
    rw [hx] at hins; dsimp only at hins; rw [hlive, hlive] at hins; have := hplug h.ctx w; omega
  · have hins := count_flatMap_extTreeMap_insert Ω.anons fv u (h.ctx.plug w) a
    simp only [SymState.setAnon, SymState.getAnon?] at hu hins ⊢
    rw [hu] at hins; dsimp only at hins; have := hplug h.ctx w; omega

theorem cntWrite?_hole_sum_bal {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (fs : LocalSlot → Nat) (fv : SymVal → Nat) (hlive : ∀ v, fs (.live v) = fv v)
    (hplug : ∀ (C : SymValCtx) v, fv (C.plug v) + fv v_old = fv (C.plug v_old) + fv v) :
    (Ω'.locals.toList.map (fun p => fs p.2)).sum +
      (Ω'.anons.toList.map (fun p => fv p.2)).sum + fv v_old =
    (Ω.locals.toList.map (fun p => fs p.2)).sum +
      (Ω.anons.toList.map (fun p => fv p.2)).sum + fv w := by
  rcases cntWrite?_root_replace hread hwrite with
    ⟨x, _, _, hx, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
  · have hins := cntSum_extTreeMap_insert Ω.locals fs x (.live (h.ctx.plug w))
    simp only [SymState.setLocal, SymState.getLocal?] at hx hins ⊢
    rw [hx] at hins; dsimp only at hins; rw [hlive, hlive] at hins; have := hplug h.ctx w; omega
  · have hins := cntSum_extTreeMap_insert Ω.anons fv u (h.ctx.plug w)
    simp only [SymState.setAnon, SymState.getAnon?] at hu hins ⊢
    rw [hu] at hins; dsimp only at hins; have := hplug h.ctx w; omega

private theorem cntList_append_cons_eq_cases {α : Type} :
    ∀ {pre₁ pre₂ post₁ post₂ : List α} {a b : α},
      pre₁ ++ a :: post₁ = pre₂ ++ b :: post₂ →
      (pre₁ = pre₂ ∧ a = b ∧ post₁ = post₂) ∨
      (∃ k, pre₂ = pre₁ ++ a :: k ∧ post₁ = k ++ b :: post₂) ∨
      (∃ k, pre₁ = pre₂ ++ b :: k ∧ post₂ = k ++ a :: post₁)
  | [], [], post₁, post₂, a, b, h => by
    simp only [List.nil_append, List.cons.injEq] at h
    exact Or.inl ⟨rfl, h.1, h.2⟩
  | [], y :: pre₂, post₁, post₂, a, b, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact Or.inr (Or.inl ⟨pre₂, by simp [h.1], h.2⟩)
  | x :: pre₁, [], post₁, post₂, a, b, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact Or.inr (Or.inr ⟨pre₁, by simp [h.1], h.2.symm⟩)
  | x :: pre₁, y :: pre₂, post₁, post₂, a, b, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases cntList_append_cons_eq_cases h.2 with ⟨rfl, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
    · exact Or.inl ⟨by rw [h.1], rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨k, by simp [h.1], rfl⟩)
    · exact Or.inr (Or.inr ⟨k, by simp [h.1], rfl⟩)

private theorem cntList_extract?_helper {pre₁ pre₂ post₁ post₂ : List SymVal}
    {v₁' v₂' w' m : SymVal}
    (heq : pre₁ ++ v₁' :: post₁ = pre₂ ++ v₂' :: post₂)
    (hm : pre₂ ++ w' :: post₂ = pre₁ ++ m :: post₁) :
    (pre₁ = pre₂ ∧ v₁' = v₂' ∧ post₁ = post₂) ∨ w' = v₂' := by
  rcases cntList_append_cons_eq_cases heq with ⟨rfl, h1, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  · exact Or.inl ⟨rfl, h1, rfl⟩
  · right
    simp only [List.append_assoc, List.cons_append] at hm
    have hc := List.append_cancel_left hm
    have hc' := (List.cons.inj hc).2
    exact (List.cons.inj (List.append_cancel_left hc')).1
  · right
    simp only [List.append_assoc, List.cons_append] at hm
    exact (List.cons.inj (List.append_cancel_left hm)).1

private theorem cntExtract?_disjoint_preserved_aux {C₁ C₂ : SymValCtx} {v₁ v₂ w : SymVal}
    (heq : C₁.plug v₁ = C₂.plug v₂)
    (hnot1in2 : ∀ (C : SymValCtx), C ≠ .hole → C.extract? v₂ = some v₁ → False)
    (hnot2in1 : ∀ (C : SymValCtx), C ≠ .hole → C.extract? v₁ = some v₂ → False)
    (hne : v₁ ≠ v₂)
    (hsome : (C₁.extract? (C₂.plug w)).isSome = true) :
    C₁.extract? (C₂.plug w) = some v₁ := by
  induction C₁ generalizing C₂ with
  | hole =>
    simp only [SymValCtx.plug] at heq
    cases C₂ with
    | hole => simp only [SymValCtx.plug] at heq; exact absurd heq hne
    | _ => exfalso; exact hnot2in1 _ (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq)
  | tuple pre₁ C₁ post₁ ih =>
    cases C₂ with
    | hole =>
      simp only [SymValCtx.plug] at heq
      exfalso; exact hnot1in2 (.tuple pre₁ C₁ post₁) (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq.symm)
    | tuple pre₂ C₂ post₂ =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
      rw [SymValCtx.extract?_eq_some_iff] at hm
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at hm
      rcases cntList_extract?_helper heq hm with ⟨rfl, hinner, rfl⟩ | hwv
      · have hsome' : (C₁.extract? (C₂.plug w)).isSome = true := by
          simp only [SymValCtx.extract?, SymValCtx.plug, matchListAround?_plug, Option.bind_some] at hsome; exact hsome
        simp [SymValCtx.extract?, SymValCtx.plug, ih hinner hsome']
      · have hroot : SymVal.tuple (pre₂ ++ C₂.plug w :: post₂) = SymVal.tuple (pre₂ ++ C₂.plug v₂ :: post₂) := by rw [hwv]
        change (SymValCtx.tuple pre₁ C₁ post₁).extract? (SymVal.tuple (pre₂ ++ C₂.plug w :: post₂)) = some v₁
        rw [hroot, ← heq]; exact SymValCtx.extract?_plug (.tuple pre₁ C₁ post₁) v₁
    | _ => simp [SymValCtx.plug] at heq
  | variant t₁ v₁' d₁ pre₁ C₁ post₁ ih =>
    cases C₂ with
    | hole =>
      simp only [SymValCtx.plug] at heq
      exfalso; exact hnot1in2 (.variant t₁ v₁' d₁ pre₁ C₁ post₁) (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq.symm)
    | variant t₂ v₂' d₂ pre₂ C₂ post₂ =>
      simp only [SymValCtx.plug, SymVal.variant.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, heq⟩
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
      rw [SymValCtx.extract?_eq_some_iff] at hm
      simp only [SymValCtx.plug, SymVal.variant.injEq] at hm
      rcases hm with ⟨_, _, _, hm2⟩
      rcases cntList_extract?_helper heq hm2 with ⟨rfl, hinner, rfl⟩ | hwv
      · have hsome' : (C₁.extract? (C₂.plug w)).isSome = true := by
          simp only [SymValCtx.extract?, SymValCtx.plug, beq_self_eq_true, matchListAround?_plug, Option.bind_some] at hsome
          simpa using hsome
        simp [SymValCtx.extract?, SymValCtx.plug, ih hinner hsome']
      · have hroot : SymVal.variant t₁ v₁' d₁ (pre₂ ++ C₂.plug w :: post₂) =
            SymVal.variant t₁ v₁' d₁ (pre₂ ++ C₂.plug v₂ :: post₂) := by rw [hwv]
        change (SymValCtx.variant t₁ v₁' d₁ pre₁ C₁ post₁).extract?
          (SymVal.variant t₁ v₁' d₁ (pre₂ ++ C₂.plug w :: post₂)) = some v₁
        rw [hroot, ← heq]; exact SymValCtx.extract?_plug (.variant t₁ v₁' d₁ pre₁ C₁ post₁) v₁
    | _ => simp [SymValCtx.plug] at heq
  | array et₁ pre₁ C₁ post₁ ih =>
    cases C₂ with
    | hole =>
      simp only [SymValCtx.plug] at heq
      exfalso; exact hnot1in2 (.array et₁ pre₁ C₁ post₁) (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq.symm)
    | array et₂ pre₂ C₂ post₂ =>
      simp only [SymValCtx.plug, SymVal.array.injEq] at heq
      rcases heq with ⟨rfl, heq⟩
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
      rw [SymValCtx.extract?_eq_some_iff] at hm
      simp only [SymValCtx.plug, SymVal.array.injEq] at hm
      rcases cntList_extract?_helper heq hm.2 with ⟨rfl, hinner, rfl⟩ | hwv
      · have hsome' : (C₁.extract? (C₂.plug w)).isSome = true := by
          simp only [SymValCtx.extract?, SymValCtx.plug, beq_self_eq_true,
            ↓reduceIte, matchListAround?_plug, Option.bind_some] at hsome; exact hsome
        simp [SymValCtx.extract?, SymValCtx.plug, ih hinner hsome']
      · have hroot : SymVal.array et₁ (pre₂ ++ C₂.plug w :: post₂) =
            SymVal.array et₁ (pre₂ ++ C₂.plug v₂ :: post₂) := by rw [hwv]
        change (SymValCtx.array et₁ pre₁ C₁ post₁).extract?
          (SymVal.array et₁ (pre₂ ++ C₂.plug w :: post₂)) = some v₁
        rw [hroot, ← heq]; exact SymValCtx.extract?_plug (.array et₁ pre₁ C₁ post₁) v₁
    | _ => simp [SymValCtx.plug] at heq
  | slice et₁ pre₁ C₁ post₁ ih =>
    cases C₂ with
    | hole =>
      simp only [SymValCtx.plug] at heq
      exfalso; exact hnot1in2 (.slice et₁ pre₁ C₁ post₁) (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq.symm)
    | slice et₂ pre₂ C₂ post₂ =>
      simp only [SymValCtx.plug, SymVal.slice.injEq] at heq
      rcases heq with ⟨rfl, heq⟩
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
      rw [SymValCtx.extract?_eq_some_iff] at hm
      simp only [SymValCtx.plug, SymVal.slice.injEq] at hm
      rcases cntList_extract?_helper heq hm.2 with ⟨rfl, hinner, rfl⟩ | hwv
      · have hsome' : (C₁.extract? (C₂.plug w)).isSome = true := by
          simp only [SymValCtx.extract?, SymValCtx.plug, beq_self_eq_true,
            ↓reduceIte, matchListAround?_plug, Option.bind_some] at hsome; exact hsome
        simp [SymValCtx.extract?, SymValCtx.plug, ih hinner hsome']
      · have hroot : SymVal.slice et₁ (pre₂ ++ C₂.plug w :: post₂) =
            SymVal.slice et₁ (pre₂ ++ C₂.plug v₂ :: post₂) := by rw [hwv]
        change (SymValCtx.slice et₁ pre₁ C₁ post₁).extract?
          (SymVal.slice et₁ (pre₂ ++ C₂.plug w :: post₂)) = some v₁
        rw [hroot, ← heq]; exact SymValCtx.extract?_plug (.slice et₁ pre₁ C₁ post₁) v₁
    | _ => simp [SymValCtx.plug] at heq
  | box C₁ ih =>
    cases C₂ with
    | hole =>
      simp only [SymValCtx.plug] at heq
      exfalso; exact hnot1in2 (.box C₁) (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq.symm)
    | box C₂ =>
      simp only [SymValCtx.plug, SymVal.box.injEq] at heq
      simp only [SymValCtx.extract?, SymValCtx.plug] at hsome ⊢; exact ih heq hsome
    | _ => simp [SymValCtx.plug] at heq
  | borrowMut ℓ₁ C₁ ih =>
    cases C₂ with
    | hole =>
      simp only [SymValCtx.plug] at heq
      exfalso; exact hnot1in2 (.borrowMut ℓ₁ C₁) (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq.symm)
    | borrowMut ℓ₂ C₂ =>
      simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq
      rcases heq with ⟨rfl, heq⟩
      simp only [SymValCtx.extract?, SymValCtx.plug, beq_self_eq_true, ↓reduceIte] at hsome ⊢; exact ih heq hsome
    | _ => simp [SymValCtx.plug] at heq
  | loanShr ℓ₁ C₁ ih =>
    cases C₂ with
    | hole =>
      simp only [SymValCtx.plug] at heq
      exfalso; exact hnot1in2 (.loanShr ℓ₁ C₁) (by intro h; cases h) (SymValCtx.extract?_eq_some_iff.mpr heq.symm)
    | loanShr ℓ₂ C₂ =>
      simp only [SymValCtx.plug, SymVal.loanShr.injEq] at heq
      rcases heq with ⟨rfl, heq⟩
      simp only [SymValCtx.extract?, SymValCtx.plug, beq_self_eq_true, ↓reduceIte] at hsome ⊢; exact ih heq hsome
    | _ => simp [SymValCtx.plug] at heq

private theorem cntSymHole_read?_disjoint_preserved {Ω Ω₁ : SymState}
    {h₁ h₂ : SymHole} {v₁ v₂ w : SymVal}
    (hr1 : h₁.read? Ω = some v₁) (hr2 : h₂.read? Ω = some v₂)
    (hw2 : h₂.write? Ω w = some Ω₁)
    (hnot1in2 : ∀ (C : SymValCtx), C ≠ .hole → C.extract? v₂ = some v₁ → False)
    (hnot2in1 : ∀ (C : SymValCtx), C ≠ .hole → C.extract? v₁ = some v₂ → False)
    (hne : v₁ ≠ v₂)
    (hsome : (h₁.read? Ω₁).isSome = true) :
    h₁.read? Ω₁ = some v₁ := by
  rcases cntWrite?_root_replace hr2 hw2 with ⟨x₂, v_r, hh2, hx2, heq2, hΩ₁⟩ | ⟨u₂, v_r, hh2, hu2, heq2, hΩ₁⟩
  · have hw2' : (SymHole.localHole x₂ h₂.ctx).write? Ω w = some Ω₁ := hh2 ▸ hw2
    cases h₁ with
    | anonHole u₁ C₁ =>
      exact (SymHole.read?_write?_anon_of_local hw2').trans hr1
    | localHole x₁ C₁ =>
      by_cases hxx : x₁ = x₂
      · subst hxx hΩ₁
        simp only [SymHole.read?, hx2] at hr1
        rw [SymValCtx.extract?_eq_some_iff] at hr1
        simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hsome ⊢
        exact cntExtract?_disjoint_preserved_aux (hr1.symm.trans heq2) hnot1in2 hnot2in1 hne hsome
      · exact (SymHole.read?_write?_ne_local (Ne.symm hxx) hw2').trans hr1
  · have hw2' : (SymHole.anonHole u₂ h₂.ctx).write? Ω w = some Ω₁ := hh2 ▸ hw2
    cases h₁ with
    | localHole x₁ C₁ =>
      exact (SymHole.read?_write?_local_of_anon hw2').trans hr1
    | anonHole u₁ C₁ =>
      by_cases huu : u₁ = u₂
      · subst huu hΩ₁
        simp only [SymHole.read?, hu2] at hr1
        rw [SymValCtx.extract?_eq_some_iff] at hr1
        simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hsome ⊢
        exact cntExtract?_disjoint_preserved_aux (hr1.symm.trans heq2) hnot1in2 hnot2in1 hne hsome
      · exact (SymHole.read?_write?_ne_anon (Ne.symm huu) hw2').trans hr1

theorem SymLoanTarget.read?_loanMut_write?_borrowMut {Ω Ω₁ Ω' : SymState}
    {h_loan : SymLoanTarget} {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in w_bot w_in : SymVal}
    (hloan : h_loan.read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hnoLoans : v_in.hasLoans = false)
    (hw1 : h_bor.write? Ω w_bot = some Ω₁)
    (hw2 : h_loan.replaceWithVal? Ω₁ w_in = some Ω') :
    h_loan.read? Ω₁ = some (.loanMut ℓ ty) := by
  cases h_loan with
  | absHole aid idx C =>
    simp only [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hw1] at hloan ⊢
    exact hloan
  | symHole h_l =>
    simp only [SymLoanTarget.replaceWithVal?] at hw2
    obtain ⟨_, hsome⟩ := SymHole.read?_isSome_of_write? hw2
    refine cntSymHole_read?_disjoint_preserved hloan hbor hw1 ?_ ?_ (by intro h; cases h) (by simp [hsome])
    · intro C _ hex
      rw [SymValCtx.extract?_eq_some_iff] at hex
      have hc : (SymVal.borrowMut ℓ v_in).containsLoanMut ℓ = true := by
        rw [← mem_mutLoansInVal_iff, hex, mem_mutLoansInVal_plug]
        exact Or.inr (by rw [mem_mutLoansInVal_iff]; simp [SymVal.containsLoanMut])
      have hl : (SymVal.borrowMut ℓ v_in).hasLoans = false := by simpa [SymVal.hasLoans] using hnoLoans
      have hfalse := (SymVal.hasLoans_false_iff (.borrowMut ℓ v_in)).mp hl
      have : ℓ ∈ mutLoansInVal (.borrowMut ℓ v_in) := (mem_mutLoansInVal_iff ℓ _).mpr hc
      rw [hfalse.1] at this; cases this
    · intro C hne hex
      cases C with
      | hole => exact hne rfl
      | _ => simp [SymValCtx.extract?] at hex

theorem SymHole.read?_loanShr_write?_borrowRes {Ω Ω₁ Ω' : SymState}
    {h_loan h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v w_bot w_in : SymVal}
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
    (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty))
    (hnoRes : v.hasResBorrow = false)
    (hw1 : h_bor.write? Ω w_bot = some Ω₁)
    (hw2 : h_loan.write? Ω₁ w_in = some Ω') :
    h_loan.read? Ω₁ = some (.loanShr ℓ v) := by
  obtain ⟨_, hsome⟩ := SymHole.read?_isSome_of_write? hw2
  refine cntSymHole_read?_disjoint_preserved hloan hbor hw1 ?_ ?_ (by intro h; cases h) (by simp [hsome])
  · intro C hne hex
    cases C with
    | hole => exact hne rfl
    | _ => simp [SymValCtx.extract?] at hex
  · intro C _ hex
    rw [SymValCtx.extract?_eq_some_iff] at hex
    have hc : (SymVal.loanShr ℓ v).containsBorrowRes ℓ = true := by
      rw [← mem_resBorrowsInVal_iff, hex, mem_resBorrowsInVal_plug]
      exact Or.inr (by rw [mem_resBorrowsInVal_iff]; simp [SymVal.containsBorrowRes])
    have hres : (SymVal.loanShr ℓ v).hasResBorrow = false := by simpa [SymVal.hasResBorrow] using hnoRes
    have hnil := SymVal.hasResBorrow_false_imp (.loanShr ℓ v) hres
    have hm := (mem_resBorrowsInVal_iff ℓ _).mpr hc
    rw [hnil] at hm; cases hm

end CountingBridges

/-! ## Section 2: `ExtSigEnv`, Borrow-to-Loan Backing, & Multiplicity Conservation -/

section BorrowLoanConservation

/-- External caller signature witnesses for `InitSymDag`:
    - `mutLoans`: external `.borrowMut ℓ_ext (.ignored _)` loans in `canEnd = false` signature abstractions;
    - `shrLoans`: external `.borrowShr ℓ_ext _` loans in `canEnd = false` signature abstractions;
    - `projs`: external `(σ_ext, ρ)` pairs for `.projBorrows σ_ext τ R` (`ρ ∈ R`) in `canEnd = false` signature abstractions. -/
structure ExtSigEnv where
  mutLoans : List LLBC.Loan := []
  shrLoans : List LLBC.Loan := []
  projs    : List (SymId × RegionVar) := []
  deriving DecidableEq, Repr, Inhabited

/-- Every `.borrowShr ℓ _` and `.borrowRes ℓ _` in `locals`, `anons`, or `canEnd = true` `abs`
    is backed by a `.loanShr ℓ` / static loan; external caller shared borrows `extShrLoans`
    live exclusively inside `canEnd = false` abstractions. -/
structure ShrBorrowsBacked (extShrLoans : List LLBC.Loan) (Ω : SymState) : Prop where
  extShrNodup       : extShrLoans.Nodup
  extShrDisjMut     : ∀ ℓ ∈ extShrLoans, ¬ Ω.containsLoanMut ℓ
  extShrDisjShr     : ∀ ℓ ∈ extShrLoans, ¬ Ω.containsLoanShr ℓ
  extShrInNonEndAbs : ∀ ℓ ∈ extShrLoans,
    ∃ A ∈ Ω.abs, A.canEnd = false ∧ A.containsBorrowShrRes ℓ = true
  extShrNotOutside  : ∀ ℓ ∈ extShrLoans,
    ¬ (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsBorrowShrRes ℓ = true) ∧
    ¬ (∃ u v, Ω.getAnon? u = some v ∧ v.containsBorrowShrRes ℓ = true) ∧
    ¬ (∃ A ∈ Ω.abs, A.canEnd = true ∧ A.containsBorrowShrRes ℓ = true)
  backed            : ∀ ℓ : LLBC.Loan, Ω.containsBorrowShrRes ℓ → Ω.containsLoanShr ℓ ∨ ℓ ∈ extShrLoans

theorem cntLocalShrResCount_eq_zero_iff (Ω : SymState) (ℓ : LLBC.Loan) :
    (Ω.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ = 0 ↔
    ¬ (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsBorrowShrRes ℓ = true) := by
  rw [List.count_eq_zero, List.mem_flatMap]
  constructor
  · rintro h ⟨x, v, hx, hv⟩
    apply h
    refine ⟨(x, .live v), (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx, ?_⟩
    simpa [LocalSlot.shrBorrows, LocalSlot.resBorrows, List.mem_append, mem_shrOrResBorrowsInVal_iff] using hv
  · rintro h ⟨⟨x, s⟩, hm, hmem⟩
    cases s with
    | dead _ => simp [LocalSlot.shrBorrows, LocalSlot.resBorrows] at hmem
    | live v =>
      apply h
      refine ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm, ?_⟩
      simpa [LocalSlot.shrBorrows, LocalSlot.resBorrows, List.mem_append, mem_shrOrResBorrowsInVal_iff] using hmem

theorem cntAnonShrResCount_eq_zero_iff (Ω : SymState) (ℓ : LLBC.Loan) :
    (Ω.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ = 0 ↔
    ¬ (∃ u v, Ω.getAnon? u = some v ∧ v.containsBorrowShrRes ℓ = true) := by
  rw [List.count_eq_zero, List.mem_flatMap]
  constructor
  · rintro h ⟨u, v, hu, hv⟩
    apply h
    refine ⟨(u, v), (Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu, ?_⟩
    simpa [List.mem_append, mem_shrOrResBorrowsInVal_iff] using hv
  · rintro h ⟨⟨u, v⟩, hm, hmem⟩
    apply h
    refine ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm, ?_⟩
    simpa [List.mem_append, mem_shrOrResBorrowsInVal_iff] using hmem

theorem shrBorrowsBacked_backed_iff_count (extShrLoans : List LLBC.Loan) (Ω : SymState) :
    (∀ ℓ : LLBC.Loan, Ω.containsBorrowShrRes ℓ → Ω.containsLoanShr ℓ ∨ ℓ ∈ extShrLoans) ↔
    ∀ ℓ : LLBC.Loan, 1 ≤ Ω.allShrResBorrows.count ℓ → 1 ≤ Ω.allShrLoans.count ℓ + extShrLoans.count ℓ := by
  refine forall_congr' fun ℓ => ?_
  rw [← mem_allShrResBorrows_iff_containsBorrowShrRes, ← mem_allShrLoans_iff_containsLoanShr,
    ← List.count_pos_iff, ← List.count_pos_iff]
  constructor
  · intro h h1
    rcases h (Nat.lt_of_lt_of_le Nat.zero_lt_one h1) with hs | he
    · omega
    · have := List.count_pos_iff.mpr he; omega
  · intro h h1
    have hsum := h (Nat.succ_le_of_lt h1)
    by_cases he : ℓ ∈ extShrLoans
    · exact Or.inr he
    · have hc0 : extShrLoans.count ℓ = 0 := List.count_eq_zero.mpr he
      exact Or.inl (by omega)

namespace ShrBorrowsBacked

theorem backed_local {extShrLoans : List LLBC.Loan} {Ω : SymState}
    (hsb : ShrBorrowsBacked extShrLoans Ω) {x : LocalId} {v : SymVal} {ℓ : LLBC.Loan}
    (hx : Ω.getLocal? x = some (.live v)) (hv : v.containsBorrowShrRes ℓ = true) :
    Ω.containsLoanShr ℓ := by
  rcases hsb.backed ℓ (Or.inl ⟨x, v, hx, hv⟩) with hl | he
  · exact hl
  · exact False.elim ((hsb.extShrNotOutside ℓ he).1 ⟨x, v, hx, hv⟩)

theorem backed_anon {extShrLoans : List LLBC.Loan} {Ω : SymState}
    (hsb : ShrBorrowsBacked extShrLoans Ω) {u : LLBC.Unnamed} {v : SymVal} {ℓ : LLBC.Loan}
    (hu : Ω.getAnon? u = some v) (hv : v.containsBorrowShrRes ℓ = true) :
    Ω.containsLoanShr ℓ := by
  rcases hsb.backed ℓ (Or.inr (Or.inl ⟨u, v, hu, hv⟩)) with hl | he
  · exact hl
  · exact False.elim ((hsb.extShrNotOutside ℓ he).2.1 ⟨u, v, hu, hv⟩)

theorem backed_canEndAbs {extShrLoans : List LLBC.Loan} {Ω : SymState}
    (hsb : ShrBorrowsBacked extShrLoans Ω) {A : RegionAbs} {ℓ : LLBC.Loan}
    (hA : A ∈ Ω.abs) (hcan : A.canEnd = true) (hc : A.containsBorrowShrRes ℓ = true) :
    Ω.containsLoanShr ℓ := by
  rcases hsb.backed ℓ (Or.inr (Or.inr ⟨A, hA, hc⟩)) with hl | he
  · exact hl
  · exact False.elim ((hsb.extShrNotOutside ℓ he).2.2 ⟨A, hA, hcan, hc⟩)

end ShrBorrowsBacked

/-- Every `.borrowMut ℓ _` in `Ω` is backed by an internal `.loanMut ℓ _` or an external
    caller loan `ℓ ∈ extLoans`. -/
def MutBorrowsBacked (extLoans : List LLBC.Loan) (Ω : SymState) : Prop :=
  ∀ ℓ : LLBC.Loan, Ω.containsBorrowMut ℓ → Ω.containsLoanMut ℓ ∨ ℓ ∈ extLoans

/-- Value-position mutable borrows outside `Ω.abs` are backed by internal `.loanMut`s. -/
def LocalAnonMutBorrowsBacked (Ω : SymState) : Prop :=
  ∀ ℓ : LLBC.Loan,
    ((∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsBorrowMut ℓ = true) ∨
     (∃ u v, Ω.getAnon? u = some v ∧ v.containsBorrowMut ℓ = true)) →
    Ω.containsLoanMut ℓ

/-- Multiplicity of `.borrowMut ℓ _` across `Ω`. -/
def mutBorrowCount (Ω : SymState) (ℓ : LLBC.Loan) : Nat :=
  Ω.allMutBorrows.count ℓ

/-- Multiplicity of internal `.loanMut ℓ _` across `Ω` plus external signature loans `extLoans`. -/
def mutLoanCount (Ω : SymState) (extLoans : List LLBC.Loan) (ℓ : LLBC.Loan) : Nat :=
  Ω.allMutLoans.count ℓ + extLoans.count ℓ

/-- Exact multiplicity conservation between `.borrowMut`s and `.loanMut`s (`Ω.allMutLoans ++ extLoans`):
    - `extLoans.Nodup`,
    - `extLoans` is disjoint from `Ω.allMutLoans` and `Ω.allShrLoans`,
    - `mutBorrowCount Ω ℓ = mutLoanCount Ω extLoans ℓ` for all `ℓ`, and
    - `mutLoanCount Ω extLoans ℓ ≤ 1` for all `ℓ`. -/
structure MutLoanConservation (extLoans : List LLBC.Loan) (Ω : SymState) : Prop where
  extNodup    : extLoans.Nodup
  extDisjMut  : ∀ ℓ ∈ extLoans, ¬ Ω.containsLoanMut ℓ
  extDisjShr  : ∀ ℓ ∈ extLoans, ¬ Ω.containsLoanShr ℓ
  countEq     : ∀ ℓ : LLBC.Loan, mutBorrowCount Ω ℓ = mutLoanCount Ω extLoans ℓ
  loanCountLe : ∀ ℓ : LLBC.Loan, mutLoanCount Ω extLoans ℓ ≤ 1

namespace MutLoanConservation

theorem of_uniqueLoanDefs {extLoans : List LLBC.Loan} {Ω : SymState}
    (huniq : Ω.UniqueLoanDefs) (hextNd : extLoans.Nodup)
    (hdisjM : ∀ ℓ ∈ extLoans, ¬ Ω.containsLoanMut ℓ)
    (hdisjS : ∀ ℓ ∈ extLoans, ¬ Ω.containsLoanShr ℓ)
    (hcount : ∀ ℓ : LLBC.Loan, mutBorrowCount Ω ℓ = mutLoanCount Ω extLoans ℓ) :
    MutLoanConservation extLoans Ω where
  extNodup := hextNd
  extDisjMut := hdisjM
  extDisjShr := hdisjS
  countEq := hcount
  loanCountLe ℓ := by
    dsimp only [mutLoanCount]
    have h1 := (nodup_iff_count_le_one Ω.allLoanDefs).mp huniq ℓ
    simp only [SymState.allLoanDefs, List.count_append] at h1
    have h2 := (nodup_iff_count_le_one extLoans).mp hextNd ℓ
    by_cases hm : ℓ ∈ extLoans
    · have hc0 : Ω.allMutLoans.count ℓ = 0 :=
        List.count_eq_zero.mpr (mt (mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (hdisjM ℓ hm))
      omega
    · have hc0 : extLoans.count ℓ = 0 := List.count_eq_zero.mpr hm
      omega

theorem mutBorrowsBacked {extLoans : List LLBC.Loan} {Ω : SymState}
    (h : MutLoanConservation extLoans Ω) : MutBorrowsBacked extLoans Ω := by
  intro ℓ hb
  rw [← mem_allMutBorrows_iff_containsBorrowMut] at hb
  have hpos := List.count_pos_iff.mpr hb
  have heq := h.countEq ℓ
  dsimp only [mutBorrowCount, mutLoanCount] at heq
  rw [← mem_allMutLoans_iff_containsLoanMut]
  by_cases hm : ℓ ∈ extLoans
  · exact Or.inr hm
  · have hc0 : extLoans.count ℓ = 0 := List.count_eq_zero.mpr hm
    exact Or.inl (List.count_pos_iff.mp (by omega))

theorem internalLoan_unique_borrow {extLoans : List LLBC.Loan} {Ω : SymState}
    (h : MutLoanConservation extLoans Ω) {ℓ : LLBC.Loan} (hl : Ω.containsLoanMut ℓ) :
    Ω.allMutBorrows.count ℓ = 1 := by
  rw [← mem_allMutLoans_iff_containsLoanMut] at hl
  have hpos := List.count_pos_iff.mpr hl
  have heq := h.countEq ℓ
  have hle := h.loanCountLe ℓ
  dsimp only [mutBorrowCount, mutLoanCount] at heq hle
  omega

theorem extLoan_unique_borrow {extLoans : List LLBC.Loan} {Ω : SymState}
    (h : MutLoanConservation extLoans Ω) {ℓ : LLBC.Loan} (hl : ℓ ∈ extLoans) :
    Ω.allMutBorrows.count ℓ = 1 := by
  have hpos := List.count_pos_iff.mpr hl
  have heq := h.countEq ℓ
  have hle := h.loanCountLe ℓ
  dsimp only [mutBorrowCount, mutLoanCount] at heq hle
  omega

theorem allMutLoans_nodup {extLoans : List LLBC.Loan} {Ω : SymState}
    (h : MutLoanConservation extLoans Ω) : Ω.allMutLoans.Nodup := by
  rw [nodup_iff_count_le_one]
  intro ℓ
  have hle := h.loanCountLe ℓ
  dsimp only [mutLoanCount] at hle
  omega

theorem allMutLoans_disjoint_extLoans {extLoans : List LLBC.Loan} {Ω : SymState}
    (h : MutLoanConservation extLoans Ω) : ∀ ℓ ∈ Ω.allMutLoans, ℓ ∉ extLoans := by
  intro ℓ hm he
  exact h.extDisjMut ℓ he ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp hm)

theorem uniqueBorrowMut {extLoans : List LLBC.Loan} {Ω : SymState}
    (h : MutLoanConservation extLoans Ω) : Ω.UniqueBorrowMut := by
  rw [SymState.uniqueBorrowMut_iff_nodup_allMutBorrows, nodup_iff_count_le_one]
  intro ℓ
  have heq := h.countEq ℓ
  have hle := h.loanCountLe ℓ
  dsimp only [mutBorrowCount, mutLoanCount] at heq hle
  omega

theorem loanFresh_not_mem_extLoans {extLoans : List LLBC.Loan} {Ω : SymState}
    (h : MutLoanConservation extLoans Ω) {ℓ : LLBC.Loan} (hf : Ω.LoanFresh ℓ) :
    ℓ ∉ extLoans := by
  intro hm
  have hc := h.extLoan_unique_borrow hm
  have hb : ℓ ∈ Ω.allMutBorrows := List.count_pos_iff.mp (by omega)
  exact hf (SymState.containsLoan_of_containsBorrowMut ((mem_allMutBorrows_iff_containsBorrowMut Ω ℓ).mp hb))

theorem extLoan_not_containsLoan_except_borrowMut {extMutLoans extShrLoans : List LLBC.Loan} {Ω : SymState}
    (hsb : ShrBorrowsBacked extShrLoans Ω) (h : MutLoanConservation extMutLoans Ω)
    (hdisjMS : ∀ ℓ ∈ extMutLoans, ℓ ∉ extShrLoans) {ℓ : LLBC.Loan} (hl : ℓ ∈ extMutLoans) :
    ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsBorrowShrRes ℓ ∧ Ω.containsBorrowMut ℓ := by
  refine ⟨h.extDisjMut ℓ hl, h.extDisjShr ℓ hl, fun hbs => ?_, ?_⟩
  · rcases hsb.backed ℓ hbs with hs | hse
    · exact h.extDisjShr ℓ hl hs
    · exact hdisjMS ℓ hl hse
  · rw [← mem_allMutBorrows_iff_containsBorrowMut]
    have hc := h.extLoan_unique_borrow hl
    exact List.count_pos_iff.mp (by omega)

theorem loanFresh_after_cancel_or_endMut {extMutLoans extShrLoans : List LLBC.Loan} {Ω Ω' : SymState}
    (hsb : ShrBorrowsBacked extShrLoans Ω) (hcons : MutLoanConservation extMutLoans Ω) (hnm : Ω.NoMixedLoans)
    {ℓ : LLBC.Loan} (hlBefore : Ω.containsLoanMut ℓ)
    (hdropLoan : Ω'.allMutLoans.count ℓ + 1 = Ω.allMutLoans.count ℓ)
    (hdropBor : Ω'.allMutBorrows.count ℓ + 1 = Ω.allMutBorrows.count ℓ)
    (hnoNewShr : Ω'.containsLoanShr ℓ → Ω.containsLoanShr ℓ)
    (hnoNewShrRes : Ω'.containsBorrowShrRes ℓ → Ω.containsBorrowShrRes ℓ) :
    Ω'.LoanFresh ℓ := by
  have hle1 := hcons.loanCountLe ℓ
  dsimp only [mutLoanCount] at hle1
  have hnotMut : ¬ Ω'.containsLoanMut ℓ := by
    rw [← mem_allMutLoans_iff_containsLoanMut]; intro hm; have := List.count_pos_iff.mpr hm; omega
  have hnotBor : ¬ Ω'.containsBorrowMut ℓ := by
    have hb1 := hcons.internalLoan_unique_borrow hlBefore
    rw [← mem_allMutBorrows_iff_containsBorrowMut]; intro hm; have := List.count_pos_iff.mpr hm; omega
  have hnotShr : ¬ Ω'.containsLoanShr ℓ := by
    intro hs
    exact (hnm ℓ (hnoNewShr hs)).1 hlBefore
  have hnotShrRes : ¬ Ω'.containsBorrowShrRes ℓ := by
    intro hbs
    rcases hsb.backed ℓ (hnoNewShrRes hbs) with hs | hse
    · exact (hnm ℓ hs).1 hlBefore
    · exact hsb.extShrDisjMut ℓ hse hlBefore
  rw [SymState.LoanFresh, SymState.containsLoan_iff_five]
  rintro (h | h | h | h)
  · exact hnotMut h
  · exact hnotShr h
  · exact hnotBor h
  · exact hnotShrRes h

end MutLoanConservation

end BorrowLoanConservation

/-! ## Section 3: Symbolic Projector Region-Mask Coverage (`ProjCoverageWF`) -/

section ProjectorCoverage

/-- Well-formedness of region masks on symbolic projector entries:
    non-empty, duplicate-free, `.erased`-free, and contained in the projected type `τ`. -/
def AbsEntryMaskWF : AbsProjEntry → Prop
  | .projLoans _ τ R | .projBorrows _ τ R | .symProj _ τ R _ =>
    R ≠ [] ∧ R.Nodup ∧ .erased ∉ R ∧ ∀ ρ ∈ R, τ.containsRegion ρ = true
  | _ => True

@[simp] theorem AbsEntryMaskWF.loanMut (ℓ : LLBC.Loan) (ty : SymTy) : AbsEntryMaskWF (.loanMut ℓ ty) := trivial
@[simp] theorem AbsEntryMaskWF.borrowMut (ℓ : LLBC.Loan) (v : SymVal) : AbsEntryMaskWF (.borrowMut ℓ v) := trivial
@[simp] theorem AbsEntryMaskWF.loanShr (ℓ : LLBC.Loan) (s : SymVal) : AbsEntryMaskWF (.loanShr ℓ s) := trivial
@[simp] theorem AbsEntryMaskWF.borrowShr (ℓ : LLBC.Loan) (ty : SymTy) : AbsEntryMaskWF (.borrowShr ℓ ty) := trivial

/-- All projector entries across `Ω.abs` satisfy `AbsEntryMaskWF`. -/
def ProjMaskWF (Ω : SymState) : Prop :=
  ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, AbsEntryMaskWF e

/-- Loan-side count for `(σ, ρ)` across an abstraction entry (`.projLoans` and `.symProj ... true`). -/
def AbsProjEntry.countProjLoanRegion (σ : SymId) (ρ : RegionVar) : AbsProjEntry → Nat
  | .projLoans σ' _ R | .symProj σ' _ R true => if σ' == σ && R.contains ρ then 1 else 0
  | _ => 0

def RegionAbs.countProjLoanRegion (σ : SymId) (ρ : RegionVar) (A : RegionAbs) : Nat :=
  (A.entries.map (AbsProjEntry.countProjLoanRegion σ ρ)).sum

/-- Total loan-side projector count for `(σ, ρ)` across `Ω.abs`. -/
def projLoanRegionCount (Ω : SymState) (σ : SymId) (ρ : RegionVar) : Nat :=
  (Ω.abs.map (RegionAbs.countProjLoanRegion σ ρ)).sum

/-- Value-position `.symB σ τ` occurrence count for `(σ, ρ)` with `ρ ≠ .erased ∧ τ.containsRegion ρ`. -/
def SymVal.countSymBRegion (σ : SymId) (ρ : RegionVar) : SymVal → Nat
  | .symB σ' τ => if σ' == σ && ρ != .erased && τ.containsRegion ρ then 1 else 0
  | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.countSymBRegion σ ρ
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    (fs.attach.map fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.countSymBRegion σ ρ).sum
  | _ => 0
termination_by v => sizeOf v

/-- Context-position `.symB σ τ` occurrence count for `(σ, ρ)`. -/
def SymValCtx.countSymBRegion (σ : SymId) (ρ : RegionVar) : SymValCtx → Nat
  | .hole => 0
  | .tuple pre C post | .variant _ _ _ pre C post | .array _ pre C post | .slice _ pre C post =>
    (pre.map (SymVal.countSymBRegion σ ρ)).sum + C.countSymBRegion σ ρ +
    (post.map (SymVal.countSymBRegion σ ρ)).sum
  | .box C | .borrowMut _ C | .loanShr _ C => C.countSymBRegion σ ρ

def LocalSlot.countSymBRegion (σ : SymId) (ρ : RegionVar) : LocalSlot → Nat
  | .dead _ => 0
  | .live v => v.countSymBRegion σ ρ

/-- Borrow-side count for `(σ, ρ)` across an abstraction entry (`.projBorrows`,
    `.symProj ... false`, and value-position `.symB` inside `.borrowMut` / `.loanShr`). -/
def AbsProjEntry.countProjBorrowRegion (σ : SymId) (ρ : RegionVar) : AbsProjEntry → Nat
  | .projBorrows σ' _ R | .symProj σ' _ R false => if σ' == σ && R.contains ρ then 1 else 0
  | .borrowMut _ v | .loanShr _ v => v.countSymBRegion σ ρ
  | _ => 0

def RegionAbs.countProjBorrowRegion (σ : SymId) (ρ : RegionVar) (A : RegionAbs) : Nat :=
  (A.entries.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum

/-- Total borrow-side projector/symbolic-borrow count for `(σ, ρ)` across `Ω`. -/
def projBorrowRegionCount (Ω : SymState) (σ : SymId) (ρ : RegionVar) : Nat :=
  (Ω.locals.toList.map fun p => p.2.countSymBRegion σ ρ).sum +
  (Ω.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum +
  (Ω.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum

theorem SymVal.countSymBRegion_plug (σ : SymId) (ρ : RegionVar) (C : SymValCtx) (v : SymVal) :
    (C.plug v).countSymBRegion σ ρ = C.countSymBRegion σ ρ + v.countSymBRegion σ ρ := by
  induction C with
  | hole => simp [SymValCtx.plug, SymValCtx.countSymBRegion]
  | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
    simp only [SymValCtx.plug, SymValCtx.countSymBRegion]
    rw [SymVal.countSymBRegion.eq_def]
    simp only [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons, ih]
    omega
  | box C ih | borrowMut _ C ih | loanShr _ C ih =>
    simp only [SymValCtx.plug, SymValCtx.countSymBRegion]
    rw [SymVal.countSymBRegion.eq_def]
    exact ih

theorem cntList_sum_eq_zero_of_all {α : Type} {xs : List α} {f : α → Nat}
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x (.head _)
    have := ih (fun y hy => h y (.tail _ hy))
    omega

theorem SymVal.countSymBRegion_eq_zero_of_erased (σ : SymId) (v : SymVal) :
    v.countSymBRegion σ .erased = 0 := by
  induction v using SymVal.ind with
  | symB _ _ => simp [SymVal.countSymBRegion]
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih =>
    rw [SymVal.countSymBRegion.eq_def]; exact ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.countSymBRegion.eq_def]
    simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
    exact cntList_sum_eq_zero_of_all ih
  | _ => simp [SymVal.countSymBRegion]

theorem SymVal.countSymBRegion_eq_zero_of_containsSymB_false {σ : SymId} {ρ : RegionVar} {v : SymVal}
    (h : v.containsSymB σ = false) : v.countSymBRegion σ ρ = 0 := by
  induction v using SymVal.ind with
  | symB σ' _ =>
    simp only [SymVal.containsSymB] at h
    have hne : σ' ≠ σ := fun he => by subst he; simp at h
    rw [SymVal.countSymBRegion.eq_def]; simp [beq_false_of_ne hne]
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih =>
    simp only [SymVal.containsSymB] at h
    rw [SymVal.countSymBRegion.eq_def]; exact ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsSymB, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    rw [SymVal.countSymBRegion.eq_def]
    simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
    exact cntList_sum_eq_zero_of_all (fun f hf => ih f hf (h ⟨f, hf⟩))
  | _ => simp [SymVal.countSymBRegion]

theorem SymVal.countSymBRegion_eq_zero_of_hasBorrows_false {σ : SymId} {ρ : RegionVar} {v : SymVal}
    (h : v.hasBorrows = false) : v.countSymBRegion σ ρ = 0 := by
  apply SymVal.countSymBRegion_eq_zero_of_containsSymB_false
  cases hc : v.containsSymB σ with
  | false => rfl
  | true =>
    exfalso
    have hm := (mem_symBsInVal_iff σ v).mpr hc
    rw [(SymVal.hasBorrows_false_imp v h).2.2.2] at hm
    cases hm

theorem SymVal.countSymBRegion_pos_of_symB {σ : SymId} {ρ : RegionVar} {v : SymVal}
    (C : SymValCtx) {τ : SymTy} (hread : C.extract? v = some (.symB σ τ))
    (hne : ρ ≠ .erased) (hreg : τ.containsRegion ρ = true) :
    1 ≤ v.countSymBRegion σ ρ := by
  rw [SymValCtx.extract?_eq_some_iff] at hread
  subst hread
  rw [SymVal.countSymBRegion_plug]
  have h1 : (SymVal.symB σ τ).countSymBRegion σ ρ = 1 := by
    simp [SymVal.countSymBRegion, hne, hreg]
  omega

theorem cntContainsSym_of_containsSymB {σ : SymId} {v : SymVal}
    (h : v.containsSymB σ = true) : v.containsSym σ = true := by
  induction v using SymVal.ind with
  | symB _ _ => simpa [SymVal.containsSym, SymVal.containsSymB] using h
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih =>
    simp only [SymVal.containsSymB] at h; simp [SymVal.containsSym, ih h]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsSymB, SymVal.containsSym, List.any_eq_true, List.mem_attach,
      true_and, Subtype.exists] at h ⊢
    obtain ⟨f, hf, hcf⟩ := h
    exact ⟨f, hf, ih f hf hcf⟩
  | _ => simp [SymVal.containsSymB] at h

theorem projLoanRegionCount_eq_zero_of_symFresh {Ω : SymState} {σ : SymId} (ρ : RegionVar)
    (hf : Ω.SymFresh σ) : projLoanRegionCount Ω σ ρ = 0 := by
  apply cntList_sum_eq_zero_of_all
  intro A hA
  apply cntList_sum_eq_zero_of_all
  intro e he
  have hns : e.containsSym σ = false := by
    cases hc : e.containsSym σ with
    | false => rfl
    | true => exact absurd (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)) hf
  cases e with
  | projLoans σ' _ _ =>
    simp only [AbsProjEntry.containsSym] at hns
    have hne : σ' ≠ σ := fun he => by subst he; simp at hns
    simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hne]
  | symProj σ' _ _ isLoan =>
    cases isLoan with
    | false => rfl
    | true =>
      simp only [AbsProjEntry.containsSym] at hns
      have hne : σ' ≠ σ := fun he => by subst he; simp at hns
      simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hne]
  | _ => rfl

theorem projBorrowRegionCount_eq_zero_of_symFresh {Ω : SymState} {σ : SymId} (ρ : RegionVar)
    (hf : Ω.SymFresh σ) : projBorrowRegionCount Ω σ ρ = 0 := by
  have hloc : (Ω.locals.toList.map fun p => p.2.countSymBRegion σ ρ).sum = 0 := by
    apply cntList_sum_eq_zero_of_all
    rintro ⟨x, s⟩ hm
    cases s with
    | dead _ => rfl
    | live v =>
      apply SymVal.countSymBRegion_eq_zero_of_containsSymB_false
      cases hc : v.containsSymB σ with
      | false => rfl
      | true =>
        exact absurd (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x _).mpr hm,
          cntContainsSym_of_containsSymB hc⟩) hf
  have han : (Ω.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum = 0 := by
    apply cntList_sum_eq_zero_of_all
    rintro ⟨u, v⟩ hm
    apply SymVal.countSymBRegion_eq_zero_of_containsSymB_false
    cases hc : v.containsSymB σ with
    | false => rfl
    | true =>
      exact absurd (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u _).mpr hm,
        cntContainsSym_of_containsSymB hc⟩)) hf
  have habs : (Ω.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum = 0 := by
    apply cntList_sum_eq_zero_of_all
    intro A hA
    apply cntList_sum_eq_zero_of_all
    intro e he
    have hns : AbsProjEntry.containsSym σ e = false := by
      cases hc : AbsProjEntry.containsSym σ e with
      | false => rfl
      | true => exact absurd (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)) hf
    cases e with
    | projBorrows σ' _ _ =>
      simp only [AbsProjEntry.containsSym] at hns
      have hne : σ' ≠ σ := fun he => by subst he; simp at hns
      simp [AbsProjEntry.countProjBorrowRegion, beq_false_of_ne hne]
    | symProj σ' _ _ isLoan =>
      cases isLoan with
      | true => rfl
      | false =>
        simp only [AbsProjEntry.containsSym] at hns
        have hne : σ' ≠ σ := fun he => by subst he; simp at hns
        simp [AbsProjEntry.countProjBorrowRegion, beq_false_of_ne hne]
    | borrowMut ℓ v =>
      apply SymVal.countSymBRegion_eq_zero_of_containsSymB_false
      cases hc : v.containsSymB σ with
      | false => rfl
      | true =>
        have hc' : AbsProjEntry.containsSym σ (.borrowMut ℓ v) = true := cntContainsSym_of_containsSymB hc
        rw [hc'] at hns; cases hns
    | loanShr ℓ v =>
      apply SymVal.countSymBRegion_eq_zero_of_containsSymB_false
      cases hc : v.containsSymB σ with
      | false => rfl
      | true =>
        have hc' : AbsProjEntry.containsSym σ (.loanShr ℓ v) = true := cntContainsSym_of_containsSymB hc
        rw [hc'] at hns; cases hns
    | _ => rfl
  simp only [projBorrowRegionCount, hloc, han, habs]

/-- Exact per-`(σ, ρ)` conservation law between projector loan-side entries (plus external
    caller projectors `extProjs`) and borrow-side entries / `.symB` values across all
    non-erased regions `ρ ≠ .erased`. -/
def ProjRegionConservation (extProjs : List (SymId × RegionVar)) (Ω : SymState) : Prop :=
  ∀ (σ : SymId) (ρ : RegionVar), ρ ≠ .erased →
    let totalLoan := projLoanRegionCount Ω σ ρ + extProjs.count (σ, ρ)
    projBorrowRegionCount Ω σ ρ = totalLoan ∧ totalLoan ≤ 1

/-- Symbolic projector coverage invariant combining mask well-formedness (`ProjMaskWF`),
    external caller projector accounting (`extProjs` in `canEnd = false` abstractions),
    and exact per-`(σ, ρ)` region conservation (`ProjRegionConservation`). -/
structure ProjCoverageWF (extProjs : List (SymId × RegionVar)) (Ω : SymState) : Prop where
  maskWF           : ProjMaskWF Ω
  extProjNodup     : extProjs.Nodup
  extProjNoErased  : ∀ p ∈ extProjs, p.2 ≠ .erased
  extProjDisjLoan  : ∀ p ∈ extProjs, projLoanRegionCount Ω p.1 p.2 = 0
  extProjInNonEndAbs : ∀ p ∈ extProjs,
    ∃ A ∈ Ω.abs, A.canEnd = false ∧ ∃ τ R, .projBorrows p.1 τ R ∈ A.entries ∧ p.2 ∈ R
  conservation     : ProjRegionConservation extProjs Ω

namespace ProjCoverageWF

theorem cntLe_sum_of_mem {α : Type} {xs : List α} {f : α → Nat} {x : α} (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · omega
    · have := ih htl; omega

theorem cntTwo_le_sum_of_mem_ne {α : Type} {xs : List α} {f : α → Nat} {x y : α}
    (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    f x + f y ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hx
  | cons a ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hxtl
    · rcases List.mem_cons.mp hy with rfl | hytl
      · exact absurd rfl hne
      · have := cntLe_sum_of_mem (f := f) hytl; omega
    · rcases List.mem_cons.mp hy with rfl | hytl
      · have := cntLe_sum_of_mem (f := f) hxtl; omega
      · have := ih hxtl hytl; omega

theorem cntExists_pos_of_sum_pos {α : Type} {xs : List α} {f : α → Nat}
    (h : 1 ≤ (xs.map f).sum) : ∃ x ∈ xs, 1 ≤ f x := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hx : 1 ≤ f x
    · exact ⟨x, .head _, hx⟩
    · obtain ⟨y, hy, hfy⟩ := ih (by omega); exact ⟨y, .tail _ hy, hfy⟩

theorem exists_projLoan_of_pos {Ω : SymState} {σ : SymId} {ρ : RegionVar}
    (hpos : 1 ≤ projLoanRegionCount Ω σ ρ) :
    ∃ A ∈ Ω.abs, ∃ e ∈ A.entries,
      (∃ τ R, e = .projLoans σ τ R ∧ ρ ∈ R) ∨
      (∃ τ R, e = .symProj σ τ R true ∧ ρ ∈ R) := by
  obtain ⟨A, hA, hAp⟩ := cntExists_pos_of_sum_pos hpos
  obtain ⟨e, he, hep⟩ := cntExists_pos_of_sum_pos hAp
  refine ⟨A, hA, e, he, ?_⟩
  cases e with
  | projLoans σ' τ R =>
    simp only [AbsProjEntry.countProjLoanRegion] at hep
    split at hep <;> try omega
    rename_i hc; rw [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
    obtain ⟨rfl, hρR⟩ := hc
    exact Or.inl ⟨τ, R, rfl, hρR⟩
  | symProj σ' τ R isLoan =>
    cases isLoan
    · simp [AbsProjEntry.countProjLoanRegion] at hep
    · simp only [AbsProjEntry.countProjLoanRegion] at hep
      split at hep <;> try omega
      rename_i hc; rw [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
      obtain ⟨rfl, hρR⟩ := hc
      exact Or.inr ⟨τ, R, rfl, hρR⟩
  | _ => simp [AbsProjEntry.countProjLoanRegion] at hep

theorem exists_projBorrowOrSymB_of_pos {Ω : SymState} {σ : SymId} {ρ : RegionVar}
    (hpos : 1 ≤ projBorrowRegionCount Ω σ ρ) :
    (∃ x v, Ω.getLocal? x = some (.live v) ∧ 1 ≤ v.countSymBRegion σ ρ) ∨
    (∃ u v, Ω.getAnon? u = some v ∧ 1 ≤ v.countSymBRegion σ ρ) ∨
    (∃ A ∈ Ω.abs, ∃ e ∈ A.entries,
      (∃ τ R, e = .projBorrows σ τ R ∧ ρ ∈ R) ∨
      (∃ τ R, e = .symProj σ τ R false ∧ ρ ∈ R) ∨
      (∃ ℓ v, e = .borrowMut ℓ v ∧ 1 ≤ v.countSymBRegion σ ρ) ∨
      (∃ ℓ v, e = .loanShr ℓ v ∧ 1 ≤ v.countSymBRegion σ ρ)) := by
  dsimp only [projBorrowRegionCount] at hpos
  by_cases h1 : 1 ≤ (Ω.locals.toList.map fun p => p.2.countSymBRegion σ ρ).sum
  · obtain ⟨⟨x, s⟩, hm, hs⟩ := cntExists_pos_of_sum_pos h1
    cases s with
    | dead _ => simp [LocalSlot.countSymBRegion] at hs
    | live v => exact Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x _).mpr hm, hs⟩
  · by_cases h2 : 1 ≤ (Ω.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum
    · obtain ⟨⟨u, v⟩, hm, hv⟩ := cntExists_pos_of_sum_pos h2
      exact Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u _).mpr hm, hv⟩)
    · have h3 : 1 ≤ (Ω.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum := by omega
      obtain ⟨A, hA, hAp⟩ := cntExists_pos_of_sum_pos h3
      obtain ⟨e, he, hep⟩ := cntExists_pos_of_sum_pos hAp
      refine Or.inr (Or.inr ⟨A, hA, e, he, ?_⟩)
      cases e with
      | projBorrows σ' τ R =>
        simp only [AbsProjEntry.countProjBorrowRegion] at hep
        split at hep <;> try omega
        rename_i hc; rw [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
        obtain ⟨rfl, hρR⟩ := hc
        exact Or.inl ⟨τ, R, rfl, hρR⟩
      | symProj σ' τ R isLoan =>
        cases isLoan
        · simp only [AbsProjEntry.countProjBorrowRegion] at hep
          split at hep <;> try omega
          rename_i hc; rw [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
          obtain ⟨rfl, hρR⟩ := hc
          exact Or.inr (Or.inl ⟨τ, R, rfl, hρR⟩)
        · simp [AbsProjEntry.countProjBorrowRegion] at hep
      | borrowMut ℓ v => exact Or.inr (Or.inr (Or.inl ⟨ℓ, v, rfl, hep⟩))
      | loanShr ℓ v => exact Or.inr (Or.inr (Or.inr ⟨ℓ, v, rfl, hep⟩))
      | _ => simp [AbsProjEntry.countProjBorrowRegion] at hep

theorem symB_local_region_covered {extProjs : List (SymId × RegionVar)} {Ω : SymState}
    (hcov : ProjCoverageWF extProjs Ω)
    {x : LocalId} {v : SymVal} {C : SymValCtx} {σ : SymId} {τ : SymTy} {ρ : RegionVar}
    (hx : Ω.getLocal? x = some (.live v)) (hex : C.extract? v = some (.symB σ τ))
    (hne : ρ ≠ .erased) (hreg : τ.containsRegion ρ = true) :
    ∃ A ∈ Ω.abs, ∃ e ∈ A.entries,
      (∃ τ' R, e = .projLoans σ τ' R ∧ ρ ∈ R) ∨
      (∃ τ' R, e = .symProj σ τ' R true ∧ ρ ∈ R) := by
  have h1 : 1 ≤ v.countSymBRegion σ ρ := SymVal.countSymBRegion_pos_of_symB C hex hne hreg
  have hloc : 1 ≤ (Ω.locals.toList.map fun p => p.2.countSymBRegion σ ρ).sum := by
    have hm := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx
    have hle := cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.countSymBRegion σ ρ) hm
    change v.countSymBRegion σ ρ ≤ _ at hle; omega
  have hcons := hcov.conservation σ ρ hne
  have hnotExt : (σ, ρ) ∉ extProjs := by
    intro hm
    obtain ⟨A, hA, _, τ', R, heA, hρR⟩ := hcov.extProjInNonEndAbs (σ, ρ) hm
    dsimp only at heA hρR
    have hleA : 1 ≤ A.countProjBorrowRegion σ ρ := by
      have hle := cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ ρ) heA
      have he1 : AbsProjEntry.countProjBorrowRegion σ ρ (.projBorrows σ τ' R) = 1 := by
        simp [AbsProjEntry.countProjBorrowRegion, hρR]
      dsimp only [RegionAbs.countProjBorrowRegion]; rw [he1] at hle; exact hle
    have habs : 1 ≤ (Ω.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum := by
      have := cntLe_sum_of_mem (f := RegionAbs.countProjBorrowRegion σ ρ) hA
      omega
    dsimp only [ProjRegionConservation, projBorrowRegionCount] at hcons
    omega
  have hc0 : extProjs.count (σ, ρ) = 0 := List.count_eq_zero.mpr hnotExt
  dsimp only [ProjRegionConservation, projBorrowRegionCount] at hcons
  exact exists_projLoan_of_pos (by omega)

theorem symB_anon_region_covered {extProjs : List (SymId × RegionVar)} {Ω : SymState}
    (hcov : ProjCoverageWF extProjs Ω)
    {u : LLBC.Unnamed} {v : SymVal} {C : SymValCtx} {σ : SymId} {τ : SymTy} {ρ : RegionVar}
    (hu : Ω.getAnon? u = some v) (hex : C.extract? v = some (.symB σ τ))
    (hne : ρ ≠ .erased) (hreg : τ.containsRegion ρ = true) :
    ∃ A ∈ Ω.abs, ∃ e ∈ A.entries,
      (∃ τ' R, e = .projLoans σ τ' R ∧ ρ ∈ R) ∨
      (∃ τ' R, e = .symProj σ τ' R true ∧ ρ ∈ R) := by
  have h1 : 1 ≤ v.countSymBRegion σ ρ := SymVal.countSymBRegion_pos_of_symB C hex hne hreg
  have han : 1 ≤ (Ω.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum := by
    have hm := (Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu
    have hle := cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => p.2.countSymBRegion σ ρ) hm
    dsimp only at hle; omega
  have hcons := hcov.conservation σ ρ hne
  have hnotExt : (σ, ρ) ∉ extProjs := by
    intro hm
    obtain ⟨A, hA, _, τ', R, heA, hρR⟩ := hcov.extProjInNonEndAbs (σ, ρ) hm
    dsimp only at heA hρR
    have hleA : 1 ≤ A.countProjBorrowRegion σ ρ := by
      have hle := cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ ρ) heA
      have he1 : AbsProjEntry.countProjBorrowRegion σ ρ (.projBorrows σ τ' R) = 1 := by
        simp [AbsProjEntry.countProjBorrowRegion, hρR]
      dsimp only [RegionAbs.countProjBorrowRegion]; rw [he1] at hle; exact hle
    have habs : 1 ≤ (Ω.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum := by
      have := cntLe_sum_of_mem (f := RegionAbs.countProjBorrowRegion σ ρ) hA
      omega
    dsimp only [ProjRegionConservation, projBorrowRegionCount] at hcons
    omega
  have hc0 : extProjs.count (σ, ρ) = 0 := List.count_eq_zero.mpr hnotExt
  dsimp only [ProjRegionConservation, projBorrowRegionCount] at hcons
  exact exists_projLoan_of_pos (by omega)

theorem projLoans_region_covered {extProjs : List (SymId × RegionVar)} {Ω : SymState}
    (hcov : ProjCoverageWF extProjs Ω)
    {A : RegionAbs} (hA : A ∈ Ω.abs) {σ : SymId} {τ : SymTy} {R : List RegionVar}
    (he : .projLoans σ τ R ∈ A.entries) {ρ : RegionVar} (hρ : ρ ∈ R) :
    ρ ≠ .erased ∧ 1 ≤ projBorrowRegionCount Ω σ ρ := by
  have hmask := hcov.maskWF A hA (.projLoans σ τ R) he
  have hne : ρ ≠ .erased := fun h => hmask.2.2.1 (h ▸ hρ)
  have hleA : 1 ≤ A.countProjLoanRegion σ ρ := by
    have hle := cntLe_sum_of_mem (f := AbsProjEntry.countProjLoanRegion σ ρ) he
    have h1 : AbsProjEntry.countProjLoanRegion σ ρ (.projLoans σ τ R) = 1 := by
      simp [AbsProjEntry.countProjLoanRegion, hρ]
    dsimp only [RegionAbs.countProjLoanRegion]
    omega
  have hleΩ : 1 ≤ projLoanRegionCount Ω σ ρ := by
    have := cntLe_sum_of_mem (f := RegionAbs.countProjLoanRegion σ ρ) hA
    dsimp only [projLoanRegionCount] at this ⊢; omega
  have hcons := hcov.conservation σ ρ hne
  exact ⟨hne, by omega⟩

theorem projBorrows_region_covered {extProjs : List (SymId × RegionVar)} {Ω : SymState}
    (hcov : ProjCoverageWF extProjs Ω)
    {A : RegionAbs} (hA : A ∈ Ω.abs) {σ : SymId} {τ : SymTy} {R : List RegionVar}
    (he : .projBorrows σ τ R ∈ A.entries) {ρ : RegionVar} (hρ : ρ ∈ R) :
    ρ ≠ .erased ∧ (1 ≤ projLoanRegionCount Ω σ ρ ∨ (σ, ρ) ∈ extProjs) := by
  have hmask := hcov.maskWF A hA (.projBorrows σ τ R) he
  have hne : ρ ≠ .erased := fun h => hmask.2.2.1 (h ▸ hρ)
  have hleA : 1 ≤ A.countProjBorrowRegion σ ρ := by
    have hle := cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ ρ) he
    have h1 : AbsProjEntry.countProjBorrowRegion σ ρ (.projBorrows σ τ R) = 1 := by
      simp [AbsProjEntry.countProjBorrowRegion, hρ]
    dsimp only [RegionAbs.countProjBorrowRegion]
    omega
  have hleΩ : 1 ≤ projBorrowRegionCount Ω σ ρ := by
    have := cntLe_sum_of_mem (f := RegionAbs.countProjBorrowRegion σ ρ) hA
    dsimp only [projBorrowRegionCount] at this ⊢; omega
  have hcons := hcov.conservation σ ρ hne
  by_cases hm : (σ, ρ) ∈ extProjs
  · exact ⟨hne, Or.inr hm⟩
  · have hc0 : extProjs.count (σ, ρ) = 0 := List.count_eq_zero.mpr hm
    exact ⟨hne, Or.inl (by omega)⟩

theorem projBorrows_canEnd_region_covered {extProjs : List (SymId × RegionVar)} {Ω : SymState}
    (hcov : ProjCoverageWF extProjs Ω)
    {A : RegionAbs} (hA : A ∈ Ω.abs) (hcan : A.canEnd = true) {σ : SymId} {τ : SymTy} {R : List RegionVar}
    (he : .projBorrows σ τ R ∈ A.entries) {ρ : RegionVar} (hρ : ρ ∈ R) :
    ρ ≠ .erased ∧ 1 ≤ projLoanRegionCount Ω σ ρ := by
  obtain ⟨hne, h⟩ := projBorrows_region_covered hcov hA he hρ
  rcases h with hl | hm
  · exact ⟨hne, hl⟩
  · exfalso
    obtain ⟨B, hB, hBcan, τ', R', heB, hρB⟩ := hcov.extProjInNonEndAbs (σ, ρ) hm
    dsimp only at heB hρB
    have hneAB : A ≠ B := fun heq => by subst heq; rw [hcan] at hBcan; cases hBcan
    have hA1 : 1 ≤ A.countProjBorrowRegion σ ρ := by
      have hle := cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ ρ) he
      have h1 : AbsProjEntry.countProjBorrowRegion σ ρ (.projBorrows σ τ R) = 1 := by
        simp [AbsProjEntry.countProjBorrowRegion, hρ]
      dsimp only [RegionAbs.countProjBorrowRegion]; rw [h1] at hle; exact hle
    have hB1 : 1 ≤ B.countProjBorrowRegion σ ρ := by
      have hle := cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ ρ) heB
      have h1 : AbsProjEntry.countProjBorrowRegion σ ρ (.projBorrows σ τ' R') = 1 := by
        simp [AbsProjEntry.countProjBorrowRegion, hρB]
      dsimp only [RegionAbs.countProjBorrowRegion]; rw [h1] at hle; exact hle
    have htwo := cntTwo_le_sum_of_mem_ne (f := RegionAbs.countProjBorrowRegion σ ρ) hA hB hneAB
    have hcons := hcov.conservation σ ρ hne
    dsimp only [ProjRegionConservation, projBorrowRegionCount] at hcons
    omega

end ProjCoverageWF

/-! ### 3.1 `valToAbsEntries?` Count & Mask Bridge -/

theorem cntNoDup_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : Nat) (xs : List α), xs.length ≤ n → xs.eraseDups.Nodup
  | 0, [], _ => by simp [List.eraseDups]
  | 0, _ :: _, hlen => by simp at hlen
  | n + 1, [], _ => by simp [List.eraseDups]
  | n + 1, x :: xs, hlen => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, cntNoDup_eraseDups n (xs.filter (· != x)) (by
      have hle : (xs.filter (· != x)).length ≤ xs.length := List.length_filter_le _ _
      simp at hlen; omega)⟩
    have hf := (List.mem_filter.mp (List.mem_eraseDups.mp hm)).2
    simp at hf

private theorem cntValListToAbsEntries?_counts
    {fs : List SymVal} {es : List AbsProjEntry}
    (hrec : ∀ f ∈ fs, ∀ es_f, valToAbsEntries? f = some es_f →
      (∀ ℓ, (es_f.flatMap mutLoansInAbsEntry).count ℓ = (mutLoansInVal f).count ℓ) ∧
      (∀ ℓ, (es_f.flatMap mutBorrowsInAbsEntry).count ℓ = (mutBorrowsInVal f).count ℓ) ∧
      (∀ ℓ, (es_f.flatMap shrLoansInAbsEntry).count ℓ = (shrLoansInVal f).count ℓ) ∧
      (∀ ℓ, (es_f.flatMap shrBorrowsInAbsEntry).count ℓ = (shrBorrowsInVal f).count ℓ) ∧
      (∀ ℓ, (es_f.flatMap resBorrowsInAbsEntry).count ℓ = (resBorrowsInVal f).count ℓ) ∧
      (∀ σ ρ, (es_f.map (AbsProjEntry.countProjLoanRegion σ ρ)).sum = 0) ∧
      (∀ σ ρ, ρ ≠ .erased → (es_f.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum = f.countSymBRegion σ ρ))
    (h : valListToAbsEntries? fs = some es) :
    (∀ ℓ, (es.flatMap mutLoansInAbsEntry).count ℓ = (fs.flatMap mutLoansInVal).count ℓ) ∧
    (∀ ℓ, (es.flatMap mutBorrowsInAbsEntry).count ℓ = (fs.flatMap mutBorrowsInVal).count ℓ) ∧
    (∀ ℓ, (es.flatMap shrLoansInAbsEntry).count ℓ = (fs.flatMap shrLoansInVal).count ℓ) ∧
    (∀ ℓ, (es.flatMap shrBorrowsInAbsEntry).count ℓ = (fs.flatMap shrBorrowsInVal).count ℓ) ∧
    (∀ ℓ, (es.flatMap resBorrowsInAbsEntry).count ℓ = (fs.flatMap resBorrowsInVal).count ℓ) ∧
    (∀ σ ρ, (es.map (AbsProjEntry.countProjLoanRegion σ ρ)).sum = 0) ∧
    (∀ σ ρ, ρ ≠ .erased →
      (es.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum = (fs.map (·.countSymBRegion σ ρ)).sum) := by
  induction fs generalizing es with
  | nil =>
    rw [valListToAbsEntries?] at h
    injection h with heq; subst heq; simp
  | cons f rest ih =>
    rw [valListToAbsEntries?] at h
    cases hf : valToAbsEntries? f with
    | none => simp [hf] at h
    | some es_f =>
      rw [hf] at h
      cases hr : valListToAbsEntries? rest with
      | none => simp [hr] at h
      | some es_r =>
        rw [hr] at h
        dsimp only [bind, pure, Option.bind] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrec f (.head _) es_f hf
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := ih (fun z hz => hrec z (.tail _ hz)) hr
        refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun σ ρ => ?_, fun σ ρ hne => ?_⟩
        · simp [List.flatMap_append, List.count_append, h1 ℓ, r1 ℓ]
        · simp [List.flatMap_append, List.count_append, h2 ℓ, r2 ℓ]
        · simp [List.flatMap_append, List.count_append, h3 ℓ, r3 ℓ]
        · simp [List.flatMap_append, List.count_append, h4 ℓ, r4 ℓ]
        · simp [List.flatMap_append, List.count_append, h5 ℓ, r5 ℓ]
        · simp [List.map_append, List.sum_append, h6 σ ρ, r6 σ ρ]
        · simp [List.map_append, List.sum_append, h7 σ ρ hne, r7 σ ρ hne]

theorem valToAbsEntries?_counts (v : SymVal) (es : List AbsProjEntry)
    (h : valToAbsEntries? v = some es) :
    (∀ ℓ, (es.flatMap mutLoansInAbsEntry).count ℓ = (mutLoansInVal v).count ℓ) ∧
    (∀ ℓ, (es.flatMap mutBorrowsInAbsEntry).count ℓ = (mutBorrowsInVal v).count ℓ) ∧
    (∀ ℓ, (es.flatMap shrLoansInAbsEntry).count ℓ = (shrLoansInVal v).count ℓ) ∧
    (∀ ℓ, (es.flatMap shrBorrowsInAbsEntry).count ℓ = (shrBorrowsInVal v).count ℓ) ∧
    (∀ ℓ, (es.flatMap resBorrowsInAbsEntry).count ℓ = (resBorrowsInVal v).count ℓ) ∧
    (∀ σ ρ, (es.map (AbsProjEntry.countProjLoanRegion σ ρ)).sum = 0) ∧
    (∀ σ ρ, ρ ≠ .erased → (es.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum = v.countSymBRegion σ ρ) := by
  induction v using SymVal.ind generalizing es with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ | borrowFake _ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ => rfl, fun _ _ _ => ?_⟩
    · simp [mutLoansInVal, collectInVal]
    · simp [mutBorrowsInVal, collectInVal]
    · simp [shrLoansInVal, collectInVal]
    · simp [shrBorrowsInVal, collectInVal]
    · simp [resBorrowsInVal, collectInVal]
    · simp [SymVal.countSymBRegion]
  | borrowRes _ _ => rw [valToAbsEntries?] at h; cases h
  | loanMut ℓ₀ ty₀ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'
    refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩
    · simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal]
    · simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal]
    · simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal]
    · simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal]
    · simp [resBorrowsInAbsEntry, resBorrowsInVal, collectInVal]
    · simp [AbsProjEntry.countProjLoanRegion]
    · simp [AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion]
  | borrowMut ℓ₀ val₀ _ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'
    refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun _ _ => ?_, fun σ ρ _ => ?_⟩
    · simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal_borrowMut]
    · simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal_borrowMut]
    · simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal_borrowMut]
    · simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal_borrowMut]
    · simp [resBorrowsInAbsEntry, resBorrowsInVal, collectInVal_borrowMut]
    · simp [AbsProjEntry.countProjLoanRegion]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, AbsProjEntry.countProjBorrowRegion]
      conv => rhs; rw [SymVal.countSymBRegion.eq_def]
  | loanShr ℓ₀ snap₀ _ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'
    refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun _ _ => ?_, fun σ ρ _ => ?_⟩
    · simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal_loanShr]
    · simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal_loanShr]
    · simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal_loanShr]
    · simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal_loanShr]
    · simp [resBorrowsInAbsEntry, resBorrowsInVal, collectInVal_loanShr]
    · simp [AbsProjEntry.countProjLoanRegion]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, AbsProjEntry.countProjBorrowRegion]
      conv => rhs; rw [SymVal.countSymBRegion.eq_def]
  | borrowShr ℓ₀ ty₀ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'
    refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩
    · simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal]
    · simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal]
    · simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal]
    · simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal]
    · simp [resBorrowsInAbsEntry, resBorrowsInVal, collectInVal]
    · simp [AbsProjEntry.countProjLoanRegion]
    · simp [AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion]
  | symB σ₀ ty₀ =>
    rw [valToAbsEntries?] at h
    split at h
    · rename_i hEmpty
      injection h with h'; subst h'
      refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun _ _ => ?_, fun σ ρ hne => ?_⟩
      · simp [mutLoansInVal, collectInVal]
      · simp [mutBorrowsInVal, collectInVal]
      · simp [shrLoansInVal, collectInVal]
      · simp [shrBorrowsInVal, collectInVal]
      · simp [resBorrowsInVal, collectInVal]
      · simp
      · simp only [List.map_nil, List.sum_nil]
        symm; rw [SymVal.countSymBRegion.eq_def]; simp only [bne_iff_ne.mpr hne]
        by_cases hcon : ty₀.containsRegion ρ = true
        · exfalso
          have hm : ρ ∈ ty₀.allRegions.eraseDups.filter (· != .erased) :=
            List.mem_filter.mpr ⟨List.mem_eraseDups.mpr ((SymTy.containsRegion_iff_mem_allRegions _ _).mp hcon), bne_iff_ne.mpr hne⟩
          rw [List.isEmpty_iff.mp hEmpty] at hm; cases hm
        · simp [Bool.eq_false_iff.mpr hcon]
    · injection h with h'; subst h'
      refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun _ _ => ?_, fun σ ρ hne => ?_⟩
      · simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal]
      · simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal]
      · simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal]
      · simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal]
      · simp [resBorrowsInAbsEntry, resBorrowsInVal, collectInVal]
      · simp [AbsProjEntry.countProjLoanRegion]
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
          AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion]
        have hc : (ty₀.allRegions.eraseDups.filter (· != .erased)).contains ρ = ty₀.containsRegion ρ := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.contains_eq_mem, List.mem_filter, List.mem_eraseDups, bne_iff_ne, ne_eq,
            SymTy.containsRegion, hne, not_false_eq_true, and_true]
        rw [hc, bne_iff_ne.mpr hne]; simp
  | box inner ih =>
    rw [valToAbsEntries?] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih es h
    refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, h6, fun σ ρ hne => ?_⟩
    · simp [mutLoansInVal, collectInVal_box, h1 ℓ]
    · simp [mutBorrowsInVal, collectInVal_box, h2 ℓ]
    · simp [shrLoansInVal, collectInVal_box, h3 ℓ]
    · simp [shrBorrowsInVal, collectInVal_box, h4 ℓ]
    · simp [resBorrowsInVal, collectInVal_box, h5 ℓ]
    · rw [h7 σ ρ hne]; conv => rhs; rw [SymVal.countSymBRegion.eq_def]
  | tuple fs ih =>
    rw [valToAbsEntries?] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := cntValListToAbsEntries?_counts ih h
    refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, h6, fun σ ρ hne => ?_⟩
    · simp [mutLoansInVal, collectInVal_tuple, h1 ℓ]
    · simp [mutBorrowsInVal, collectInVal_tuple, h2 ℓ]
    · simp [shrLoansInVal, collectInVal_tuple, h3 ℓ]
    · simp [shrBorrowsInVal, collectInVal_tuple, h4 ℓ]
    · simp [resBorrowsInVal, collectInVal_tuple, h5 ℓ]
    · rw [h7 σ ρ hne]; rw [SymVal.countSymBRegion.eq_def]; simp
  | variant _ _ _ fs ih =>
    rw [valToAbsEntries?] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := cntValListToAbsEntries?_counts ih h
    refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, h6, fun σ ρ hne => ?_⟩
    · simp [mutLoansInVal, collectInVal_variant, h1 ℓ]
    · simp [mutBorrowsInVal, collectInVal_variant, h2 ℓ]
    · simp [shrLoansInVal, collectInVal_variant, h3 ℓ]
    · simp [shrBorrowsInVal, collectInVal_variant, h4 ℓ]
    · simp [resBorrowsInVal, collectInVal_variant, h5 ℓ]
    · rw [h7 σ ρ hne]; rw [SymVal.countSymBRegion.eq_def]; simp
  | array _ fs ih =>
    rw [valToAbsEntries?] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := cntValListToAbsEntries?_counts ih h
    refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, h6, fun σ ρ hne => ?_⟩
    · simp [mutLoansInVal, collectInVal_array, h1 ℓ]
    · simp [mutBorrowsInVal, collectInVal_array, h2 ℓ]
    · simp [shrLoansInVal, collectInVal_array, h3 ℓ]
    · simp [shrBorrowsInVal, collectInVal_array, h4 ℓ]
    · simp [resBorrowsInVal, collectInVal_array, h5 ℓ]
    · rw [h7 σ ρ hne]; rw [SymVal.countSymBRegion.eq_def]; simp
  | slice _ fs ih =>
    rw [valToAbsEntries?] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := cntValListToAbsEntries?_counts ih h
    refine ⟨fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_, h6, fun σ ρ hne => ?_⟩
    · simp [mutLoansInVal, collectInVal_slice, h1 ℓ]
    · simp [mutBorrowsInVal, collectInVal_slice, h2 ℓ]
    · simp [shrLoansInVal, collectInVal_slice, h3 ℓ]
    · simp [shrBorrowsInVal, collectInVal_slice, h4 ℓ]
    · simp [resBorrowsInVal, collectInVal_slice, h5 ℓ]
    · rw [h7 σ ρ hne]; rw [SymVal.countSymBRegion.eq_def]; simp

private theorem cntValListToAbsEntries?_maskWF
    {fs : List SymVal} {es : List AbsProjEntry}
    (hrec : ∀ f ∈ fs, ∀ es_f, valToAbsEntries? f = some es_f → ∀ e ∈ es_f, AbsEntryMaskWF e)
    (h : valListToAbsEntries? fs = some es) :
    ∀ e ∈ es, AbsEntryMaskWF e := by
  induction fs generalizing es with
  | nil => rw [valListToAbsEntries?] at h; injection h with h'; subst h'; intro _ hm; cases hm
  | cons f rest ih =>
    rw [valListToAbsEntries?] at h
    cases hf : valToAbsEntries? f with
    | none => simp [hf] at h
    | some es_f =>
      rw [hf] at h
      cases hr : valListToAbsEntries? rest with
      | none => simp [hr] at h
      | some es_r =>
        rw [hr] at h
        dsimp only [bind, pure, Option.bind] at h
        simp only [Option.some.injEq] at h
        subst h
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hrec f (.head _) es_f hf e h1
        · exact ih (fun z hz => hrec z (.tail _ hz)) hr e h2

theorem valToAbsEntries?_maskWF {v : SymVal} {es : List AbsProjEntry}
    (h : valToAbsEntries? v = some es)
    (hhasReg : v.hasBorrows = false ∨ ∀ σ τ, (∃ C : SymValCtx, C.extract? v = some (.symB σ τ)) →
      ∃ ρ ∈ τ.allRegions, ρ ≠ .erased) :
    ∀ e ∈ es, AbsEntryMaskWF e := by
  induction v using SymVal.ind generalizing es with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ | borrowFake _ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'; intro _ hm; cases hm
  | borrowRes _ _ => rw [valToAbsEntries?] at h; cases h
  | loanMut _ _ | borrowMut _ _ _ | loanShr _ _ _ | borrowShr _ _ =>
    rw [valToAbsEntries?] at h; injection h with h'; subst h'
    intro e he; simp only [List.mem_singleton] at he; subst he; simp [AbsEntryMaskWF]
  | symB σ₀ ty₀ =>
    rw [valToAbsEntries?] at h
    split at h
    · injection h with h'; subst h'; intro _ hm; cases hm
    · rename_i hnotEmpty
      injection h with h'; subst h'
      intro e he; simp only [List.mem_singleton] at he; subst he
      refine ⟨by simpa using hnotEmpty, (cntNoDup_eraseDups _ _ (Nat.le_refl _)).filter _, ?_, ?_⟩
      · intro hm; simp at hm
      · intro ρ hρ
        rw [SymTy.containsRegion_iff_mem_allRegions]
        exact List.mem_eraseDups.mp (List.mem_filter.mp hρ).1
  | box inner ih =>
    rw [valToAbsEntries?] at h
    refine ih h ?_
    rcases hhasReg with hb | hsome
    · exact Or.inl (by simpa [SymVal.hasBorrows] using hb)
    · exact Or.inr fun σ τ ⟨C, hC⟩ => hsome σ τ ⟨.box C, by simpa [SymValCtx.extract?] using hC⟩
  | tuple fs ih =>
    rw [valToAbsEntries?] at h
    refine cntValListToAbsEntries?_maskWF (fun f hf es_f hf' => ih f hf hf' ?_) h
    rcases hhasReg with hb | hsome
    · exact Or.inl (by
        simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb
        exact hb ⟨f, hf⟩)
    · exact Or.inr fun σ τ ⟨C, hC⟩ => by
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
        exact hsome σ τ ⟨.tuple pre C post, by simpa [SymValCtx.extract?] using hC⟩
  | variant tid vid disc fs ih =>
    rw [valToAbsEntries?] at h
    refine cntValListToAbsEntries?_maskWF (fun f hf es_f hf' => ih f hf hf' ?_) h
    rcases hhasReg with hb | hsome
    · exact Or.inl (by
        simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb
        exact hb ⟨f, hf⟩)
    · exact Or.inr fun σ τ ⟨C, hC⟩ => by
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
        exact hsome σ τ ⟨.variant tid vid disc pre C post, by simpa [SymValCtx.extract?] using hC⟩
  | array et fs ih =>
    rw [valToAbsEntries?] at h
    refine cntValListToAbsEntries?_maskWF (fun f hf es_f hf' => ih f hf hf' ?_) h
    rcases hhasReg with hb | hsome
    · exact Or.inl (by
        simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb
        exact hb ⟨f, hf⟩)
    · exact Or.inr fun σ τ ⟨C, hC⟩ => by
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
        exact hsome σ τ ⟨.array et pre C post, by simpa [SymValCtx.extract?] using hC⟩
  | slice et fs ih =>
    rw [valToAbsEntries?] at h
    refine cntValListToAbsEntries?_maskWF (fun f hf es_f hf' => ih f hf hf' ?_) h
    rcases hhasReg with hb | hsome
    · exact Or.inl (by
        simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb
        exact hb ⟨f, hf⟩)
    · exact Or.inr fun σ τ ⟨C, hC⟩ => by
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
        exact hsome σ τ ⟨.slice et pre C post, by simpa [SymValCtx.extract?] using hC⟩

end ProjectorCoverage

/-! ## Section 4: `CountingWF` & `StateWF` Bundle + Generic Storage Preservation -/

section CountingAndStateWF

/-- Complete counting, backing, and projector-coverage invariant for `SymState`:
    1. `shrBacked`: every `.borrowShr` and `.borrowRes` outside `canEnd = false` external
       abstractions is backed by a `.loanShr` / static loan; external `ext.shrLoans` live
       exclusively in `canEnd = false` abstractions;
    2. `mutCons`: exact multiplicity conservation `mutBorrowCount Ω ℓ = mutLoanCount Ω ext.mutLoans ℓ`;
    3. `projCov`: projector mask WF and exact per-`(σ, ρ)` loan/borrow region conservation
       accounting for `ext.projs` in `canEnd = false` abstractions;
    4. `extMutShrDisj`: external mutable and shared loan IDs are disjoint. -/
structure CountingWF (ext : ExtSigEnv) (Ω : SymState) : Prop where
  shrBacked     : ShrBorrowsBacked ext.shrLoans Ω
  mutCons       : MutLoanConservation ext.mutLoans Ω
  projCov       : ProjCoverageWF ext.projs Ω
  extMutShrDisj : ∀ ℓ ∈ ext.mutLoans, ℓ ∉ ext.shrLoans

/-- Complete symbolic state well-formedness bundle (`PartialStateWF` + `CountingWF`). -/
structure StateWF (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (ext : ExtSigEnv) (Ω : SymState) : Prop where
  partialWF  : PartialStateWF krate Ω
  countingWF : CountingWF ext Ω

namespace CountingWF

theorem empty : CountingWF {} SymState.empty where
  shrBacked :=
    { extShrNodup := .nil
      extShrDisjMut := fun _ h => by cases h
      extShrDisjShr := fun _ h => by cases h
      extShrInNonEndAbs := fun _ h => by cases h
      extShrNotOutside := fun _ h => by cases h
      backed := fun _ h => by rcases h with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩ <;> simp_all }
  mutCons :=
    { extNodup := .nil
      extDisjMut := fun _ h => by cases h
      extDisjShr := fun _ h => by cases h
      countEq := fun _ => by
        simp [mutBorrowCount, mutLoanCount, SymState.allMutBorrows, SymState.allMutLoans,
          SymState.empty, cntExtTreeMap_empty_toList]
      loanCountLe := fun _ => by
        simp [mutLoanCount, SymState.allMutLoans, SymState.empty, cntExtTreeMap_empty_toList] }
  projCov :=
    { maskWF := fun _ h => by cases h
      extProjNodup := .nil
      extProjNoErased := fun _ h => by cases h
      extProjDisjLoan := fun _ h => by cases h
      extProjInNonEndAbs := fun _ h => by cases h
      conservation := fun σ ρ _ => by
        simp [projLoanRegionCount, projBorrowRegionCount, SymState.empty, cntExtTreeMap_empty_toList] }
  extMutShrDisj := fun _ h => by cases h

theorem uniqueBorrowMut {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) : Ω.UniqueBorrowMut :=
  hc.mutCons.uniqueBorrowMut

theorem mutBorrowsBacked {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) : MutBorrowsBacked ext.mutLoans Ω :=
  hc.mutCons.mutBorrowsBacked

end CountingWF

theorem StateWF.empty (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    StateWF krate opaqueAdts {} SymState.empty :=
  ⟨PartialStateWF.empty krate, CountingWF.empty⟩

/-! ### 4.1 Generic Count-Preservation, Hole-Write, & Storage Operation Preservation -/

theorem cntCountingWF_of_counts {ext : ExtSigEnv} {Ω Ω' : SymState}
    (hc : CountingWF ext Ω)
    (hML : ∀ ℓ, Ω'.allMutLoans.count ℓ = Ω.allMutLoans.count ℓ)
    (hMB : ∀ ℓ, Ω'.allMutBorrows.count ℓ = Ω.allMutBorrows.count ℓ)
    (hSL_le : ∀ ℓ, Ω'.allShrLoans.count ℓ ≤ Ω.allShrLoans.count ℓ)
    (hSB : ∀ ℓ, 1 ≤ Ω'.allShrResBorrows.count ℓ → 1 ≤ Ω'.allShrLoans.count ℓ + ext.shrLoans.count ℓ)
    (hExtShrIn : ∀ ℓ ∈ ext.shrLoans, ∃ A ∈ Ω'.abs, A.canEnd = false ∧ A.containsBorrowShrRes ℓ = true)
    (hExtShrOut : ∀ ℓ ∈ ext.shrLoans,
      ¬ (∃ x v, Ω'.getLocal? x = some (.live v) ∧ v.containsBorrowShrRes ℓ = true) ∧
      ¬ (∃ u v, Ω'.getAnon? u = some v ∧ v.containsBorrowShrRes ℓ = true) ∧
      ¬ (∃ A ∈ Ω'.abs, A.canEnd = true ∧ A.containsBorrowShrRes ℓ = true))
    (hmwf : ProjMaskWF Ω')
    (hPL : ∀ σ ρ, ρ ≠ .erased → projLoanRegionCount Ω' σ ρ = projLoanRegionCount Ω σ ρ)
    (hPB : ∀ σ ρ, ρ ≠ .erased → projBorrowRegionCount Ω' σ ρ = projBorrowRegionCount Ω σ ρ)
    (hExtProjIn : ∀ p ∈ ext.projs,
      ∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ τ R, .projBorrows p.1 τ R ∈ A.entries ∧ p.2 ∈ R) :
    CountingWF ext Ω' where
  shrBacked :=
    { extShrNodup := hc.shrBacked.extShrNodup
      extShrDisjMut := fun ℓ hl hm => by
        have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω' ℓ).mpr hm)
        rw [hML ℓ] at hp
        exact hc.shrBacked.extShrDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp hp))
      extShrDisjShr := fun ℓ hl hs => by
        have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ).mpr hs)
        have hle := hSL_le ℓ
        exact hc.shrBacked.extShrDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp (by omega)))
      extShrInNonEndAbs := hExtShrIn
      extShrNotOutside := hExtShrOut
      backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω').mpr hSB }
  mutCons :=
    { extNodup := hc.mutCons.extNodup
      extDisjMut := fun ℓ hl hm => by
        have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω' ℓ).mpr hm)
        rw [hML ℓ] at hp
        exact hc.mutCons.extDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp hp))
      extDisjShr := fun ℓ hl hs => by
        have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ).mpr hs)
        have hle := hSL_le ℓ
        exact hc.mutCons.extDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp (by omega)))
      countEq := fun ℓ => by
        dsimp only [mutBorrowCount, mutLoanCount]
        rw [hMB ℓ, hML ℓ]; exact hc.mutCons.countEq ℓ
      loanCountLe := fun ℓ => by
        dsimp only [mutLoanCount]; rw [hML ℓ]; exact hc.mutCons.loanCountLe ℓ }
  projCov :=
    { maskWF := hmwf
      extProjNodup := hc.projCov.extProjNodup
      extProjNoErased := hc.projCov.extProjNoErased
      extProjDisjLoan := fun p hp => by
        rw [hPL p.1 p.2 (hc.projCov.extProjNoErased p hp)]
        exact hc.projCov.extProjDisjLoan p hp
      extProjInNonEndAbs := hExtProjIn
      conservation := fun σ ρ hne => by
        dsimp only [ProjRegionConservation]
        rw [hPL σ ρ hne, hPB σ ρ hne]; exact hc.projCov.conservation σ ρ hne }
  extMutShrDisj := hc.extMutShrDisj

theorem cntCountingWF_of_counts_abs_eq {ext : ExtSigEnv} {Ω Ω' : SymState}
    (hc : CountingWF ext Ω)
    (habs : Ω'.abs = Ω.abs)
    (hML : ∀ ℓ, Ω'.allMutLoans.count ℓ = Ω.allMutLoans.count ℓ)
    (hMB : ∀ ℓ, Ω'.allMutBorrows.count ℓ = Ω.allMutBorrows.count ℓ)
    (hSL_le : ∀ ℓ, Ω'.allShrLoans.count ℓ ≤ Ω.allShrLoans.count ℓ)
    (hSB : ∀ ℓ, 1 ≤ Ω'.allShrResBorrows.count ℓ → 1 ≤ Ω'.allShrLoans.count ℓ + ext.shrLoans.count ℓ)
    (hLoc0 : ∀ ℓ ∈ ext.shrLoans, (Ω'.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ = 0)
    (hAn0 : ∀ ℓ ∈ ext.shrLoans, (Ω'.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ = 0)
    (hPL : ∀ σ ρ, ρ ≠ .erased → projLoanRegionCount Ω' σ ρ = projLoanRegionCount Ω σ ρ)
    (hPB : ∀ σ ρ, ρ ≠ .erased → projBorrowRegionCount Ω' σ ρ = projBorrowRegionCount Ω σ ρ) :
    CountingWF ext Ω' :=
  cntCountingWF_of_counts hc hML hMB hSL_le hSB
    (fun ℓ hl => by simpa [habs] using hc.shrBacked.extShrInNonEndAbs ℓ hl)
    (fun ℓ hl =>
      ⟨(cntLocalShrResCount_eq_zero_iff Ω' ℓ).mp (hLoc0 ℓ hl),
       (cntAnonShrResCount_eq_zero_iff Ω' ℓ).mp (hAn0 ℓ hl),
       by simpa [habs] using (hc.shrBacked.extShrNotOutside ℓ hl).2.2⟩)
    (fun A hA => hc.projCov.maskWF A (habs ▸ hA))
    hPL hPB
    (fun p hp => by simpa [habs] using hc.projCov.extProjInNonEndAbs p hp)

theorem cntShrBacked_of_hole_write? {extShrLoans : List LLBC.Loan} {Ω Ω' : SymState}
    {h : SymHole} {v_old w : SymVal}
    (hsb : ShrBorrowsBacked extShrLoans Ω) (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (hshr : ∀ ℓ, (shrLoansInVal v_old).count ℓ ≤ (shrLoansInVal w).count ℓ)
    (hmut_le : ∀ ℓ ∈ extShrLoans, (mutLoansInVal w).count ℓ ≤ (mutLoansInVal v_old).count ℓ)
    (hshr_ext : ∀ ℓ ∈ extShrLoans, (shrLoansInVal w).count ℓ ≤ (shrLoansInVal v_old).count ℓ)
    (hbor : ∀ ℓ, (shrBorrowsInVal w ++ resBorrowsInVal w).count ℓ ≤
        (shrBorrowsInVal v_old ++ resBorrowsInVal v_old).count ℓ ∨
      Ω'.containsLoanShr ℓ)
    (hnoExtBor : ∀ ℓ ∈ extShrLoans,
      (shrBorrowsInVal w ++ resBorrowsInVal w).count ℓ ≤
      (shrBorrowsInVal v_old ++ resBorrowsInVal v_old).count ℓ) :
    ShrBorrowsBacked extShrLoans Ω' := by
  have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hwrite
  have hstat : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hwrite
  refine
    { extShrNodup := hsb.extShrNodup
      extShrDisjMut := fun ℓ hl hm => by
        have hbal := cntWrite?_hole_count_bal hread hwrite LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
          (fun C v => by have h1 := count_mutLoansInVal_plug C v ℓ; have h2 := count_mutLoansInVal_plug C v_old ℓ; omega)
        have hc := count_allMutLoans_eq Ω ℓ
        have hc' := count_allMutLoans_eq Ω' ℓ
        have hm' := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω' ℓ).mpr hm)
        have := hmut_le ℓ hl
        rw [habs] at hc'
        exact hsb.extShrDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp (by omega)))
      extShrDisjShr := fun ℓ hl hs => by
        have hbal := cntWrite?_hole_count_bal hread hwrite LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
          (fun C v => by have h1 := count_shrLoansInVal_plug C v ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; omega)
        have hc := count_allShrLoans_eq Ω ℓ
        have hc' := count_allShrLoans_eq Ω' ℓ
        have hs' := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ).mpr hs)
        have := hshr_ext ℓ hl
        rw [habs, hstat] at hc'
        exact hsb.extShrDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp (by omega)))
      extShrInNonEndAbs := fun ℓ hl => by simpa [habs] using hsb.extShrInNonEndAbs ℓ hl
      extShrNotOutside := fun ℓ hl => by
        have hbal := cntWrite?_hole_count_bal hread hwrite
          (fun s => s.shrBorrows ++ s.resBorrows) (fun v => shrBorrowsInVal v ++ resBorrowsInVal v) ℓ
          (fun _ => rfl) (fun C v => by
            have h1 := count_shrBorrowsInVal_plug C v ℓ
            have h2 := count_resBorrowsInVal_plug C v ℓ
            have h3 := count_shrBorrowsInVal_plug C v_old ℓ
            have h4 := count_resBorrowsInVal_plug C v_old ℓ
            simp only [List.count_append] at *; omega)
        have hloc0 := (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hsb.extShrNotOutside ℓ hl).1
        have han0 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hsb.extShrNotOutside ℓ hl).2.1
        have hle := hnoExtBor ℓ hl
        refine ⟨(cntLocalShrResCount_eq_zero_iff Ω' ℓ).mp (by omega),
                (cntAnonShrResCount_eq_zero_iff Ω' ℓ).mp (by omega),
                by simpa [habs] using (hsb.extShrNotOutside ℓ hl).2.2⟩
      backed := (shrBorrowsBacked_backed_iff_count extShrLoans Ω').mpr fun ℓ hpos => by
        have hbalB := cntWrite?_hole_count_bal hread hwrite
          (fun s => s.shrBorrows ++ s.resBorrows) (fun v => shrBorrowsInVal v ++ resBorrowsInVal v) ℓ
          (fun _ => rfl) (fun C v => by
            have h1 := count_shrBorrowsInVal_plug C v ℓ
            have h2 := count_resBorrowsInVal_plug C v ℓ
            have h3 := count_shrBorrowsInVal_plug C v_old ℓ
            have h4 := count_resBorrowsInVal_plug C v_old ℓ
            simp only [List.count_append] at *; omega)
        have hbalS := cntWrite?_hole_count_bal hread hwrite LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
          (fun C v => by have h1 := count_shrLoansInVal_plug C v ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; omega)
        have heqB := count_allShrResBorrows_eq Ω ℓ
        have heqB' := count_allShrResBorrows_eq Ω' ℓ
        have heqS := count_allShrLoans_eq Ω ℓ
        have heqS' := count_allShrLoans_eq Ω' ℓ
        rcases hbor ℓ with hle | hbacked
        · have hposΩ : 1 ≤ Ω.allShrResBorrows.count ℓ := by rw [habs] at heqB'; omega
          have hSΩ := (shrBorrowsBacked_backed_iff_count extShrLoans Ω).mp hsb.backed ℓ hposΩ
          have := hshr ℓ
          rw [habs, hstat] at heqS'; omega
        · have h1 := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ).mpr hbacked)
          omega }

theorem cntMutCons_of_hole_write? {extLoans : List LLBC.Loan} {Ω Ω' : SymState}
    {h : SymHole} {v_old w : SymVal}
    (hmc : MutLoanConservation extLoans Ω) (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (hmutL : ∀ ℓ, (mutLoansInVal w).count ℓ = (mutLoansInVal v_old).count ℓ)
    (hmutB : ∀ ℓ, (mutBorrowsInVal w).count ℓ = (mutBorrowsInVal v_old).count ℓ)
    (hshrL : ∀ ℓ, ℓ ∈ extLoans → (shrLoansInVal w).count ℓ ≤ (shrLoansInVal v_old).count ℓ) :
    MutLoanConservation extLoans Ω' := by
  have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hwrite
  have hstat : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hwrite
  have hL_eq : ∀ ℓ, Ω'.allMutLoans.count ℓ = Ω.allMutLoans.count ℓ := fun ℓ => by
    have hbal := cntWrite?_hole_count_bal hread hwrite LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
      (fun C v => by have h1 := count_mutLoansInVal_plug C v ℓ; have h2 := count_mutLoansInVal_plug C v_old ℓ; omega)
    have hc := count_allMutLoans_eq Ω ℓ
    have hc' := count_allMutLoans_eq Ω' ℓ
    have := hmutL ℓ
    rw [habs] at hc'; omega
  have hB_eq : ∀ ℓ, Ω'.allMutBorrows.count ℓ = Ω.allMutBorrows.count ℓ := fun ℓ => by
    have hbal := cntWrite?_hole_count_bal hread hwrite LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
      (fun C v => by have h1 := count_mutBorrowsInVal_plug C v ℓ; have h2 := count_mutBorrowsInVal_plug C v_old ℓ; omega)
    have hc := SymState.count_allMutBorrows_eq Ω ℓ
    have hc' := SymState.count_allMutBorrows_eq Ω' ℓ
    have := hmutB ℓ
    rw [habs] at hc'; omega
  refine
    { extNodup := hmc.extNodup
      extDisjMut := fun ℓ hl hm => by
        rw [← mem_allMutLoans_iff_containsLoanMut] at hm
        have hp := List.count_pos_iff.mpr hm
        rw [hL_eq ℓ] at hp
        exact hmc.extDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp hp))
      extDisjShr := fun ℓ hl hs => by
        rw [← mem_allShrLoans_iff_containsLoanShr] at hs
        have hp := List.count_pos_iff.mpr hs
        have hbal := cntWrite?_hole_count_bal hread hwrite LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
          (fun C v => by have h1 := count_shrLoansInVal_plug C v ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; omega)
        have hc := count_allShrLoans_eq Ω ℓ
        have hc' := count_allShrLoans_eq Ω' ℓ
        have := hshrL ℓ hl
        rw [habs, hstat] at hc'
        exact hmc.extDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp (by omega)))
      countEq := fun ℓ => by dsimp only [mutBorrowCount, mutLoanCount]; rw [hB_eq ℓ, hL_eq ℓ]; exact hmc.countEq ℓ
      loanCountLe := fun ℓ => by dsimp only [mutLoanCount]; rw [hL_eq ℓ]; exact hmc.loanCountLe ℓ }

theorem cntProjCov_of_hole_write? {extProjs : List (SymId × RegionVar)} {Ω Ω' : SymState}
    {h : SymHole} {v_old w : SymVal}
    (hpc : ProjCoverageWF extProjs Ω) (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (hsymB : ∀ σ ρ, ρ ≠ .erased → w.countSymBRegion σ ρ = v_old.countSymBRegion σ ρ) :
    ProjCoverageWF extProjs Ω' := by
  have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hwrite
  refine
    { maskWF := fun A hA => hpc.maskWF A (habs ▸ hA)
      extProjNodup := hpc.extProjNodup
      extProjNoErased := hpc.extProjNoErased
      extProjDisjLoan := fun p hp => by
        simpa [projLoanRegionCount, habs] using hpc.extProjDisjLoan p hp
      extProjInNonEndAbs := fun p hp => by
        simpa [habs] using hpc.extProjInNonEndAbs p hp
      conservation := fun σ ρ hne => by
        have hbal := cntWrite?_hole_sum_bal hread hwrite
          (LocalSlot.countSymBRegion σ ρ) (SymVal.countSymBRegion σ ρ) (fun _ => rfl)
          (fun C v => by
            have h1 := SymVal.countSymBRegion_plug σ ρ C v
            have h2 := SymVal.countSymBRegion_plug σ ρ C v_old
            omega)
        have hl : projLoanRegionCount Ω' σ ρ = projLoanRegionCount Ω σ ρ := by simp [projLoanRegionCount, habs]
        have hb : projBorrowRegionCount Ω' σ ρ = projBorrowRegionCount Ω σ ρ := by
          dsimp only [projBorrowRegionCount]; rw [habs]; rw [hsymB σ ρ hne] at hbal; omega
        dsimp only [ProjRegionConservation] at *
        rw [hl, hb]; exact hpc.conservation σ ρ hne }

theorem CountingWF_write?_plain {ext : ExtSigEnv} {Ω Ω' : SymState}
    {h : SymHole} {v_old w : SymVal}
    (hc : CountingWF ext Ω) (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (hnoLoansOld : v_old.hasLoans = false) (hnoBorOld : v_old.hasBorrows = false)
    (hnoLoansNew : w.hasLoans = false) (hnoBorNew : w.hasBorrows = false) :
    CountingWF ext Ω' := by
  have hlO := (SymVal.hasLoans_false_iff v_old).mp hnoLoansOld
  have hbO := SymVal.hasBorrows_false_imp v_old hnoBorOld
  have hlN := (SymVal.hasLoans_false_iff w).mp hnoLoansNew
  have hbN := SymVal.hasBorrows_false_imp w hnoBorNew
  exact
    { shrBacked := cntShrBacked_of_hole_write? hc.shrBacked hread hwrite
        (fun ℓ => by simp [hlO.2, hlN.2])
        (fun ℓ _ => by simp [hlO.1, hlN.1])
        (fun ℓ _ => by simp [hlO.2, hlN.2])
        (fun ℓ => Or.inl (by simp [hbO.2.1, hbO.2.2.1, hbN.2.1, hbN.2.2.1]))
        (fun ℓ _ => by simp [hbO.2.1, hbO.2.2.1, hbN.2.1, hbN.2.2.1])
      mutCons := cntMutCons_of_hole_write? hc.mutCons hread hwrite
        (fun ℓ => by simp [hlO.1, hlN.1])
        (fun ℓ => by simp [hbO.1, hbN.1])
        (fun ℓ _ => by simp [hlO.2, hlN.2])
      projCov := cntProjCov_of_hole_write? hc.projCov hread hwrite
        (fun σ ρ _ => by
          rw [SymVal.countSymBRegion_eq_zero_of_hasBorrows_false hnoBorOld,
              SymVal.countSymBRegion_eq_zero_of_hasBorrows_false hnoBorNew])
      extMutShrDisj := hc.extMutShrDisj }

theorem CountingWF.setLocal_plain {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {x : LocalId} {s : LocalSlot}
    (hold : ∀ s₀, Ω.getLocal? x = some s₀ →
      s₀.mutLoans = [] ∧ s₀.shrLoans = [] ∧ s₀.mutBorrows = [] ∧
      s₀.shrBorrows = [] ∧ s₀.resBorrows = [] ∧ ∀ σ ρ, s₀.countSymBRegion σ ρ = 0)
    (hnew : s.mutLoans = [] ∧ s.shrLoans = [] ∧ s.mutBorrows = [] ∧
      s.shrBorrows = [] ∧ s.resBorrows = [] ∧ ∀ σ ρ, s.countSymBRegion σ ρ = 0) :
    CountingWF ext (Ω.setLocal x s) := by
  have hloc_count : ∀ (f : LocalSlot → List Nat) (a : Nat),
      (∀ s₀, Ω.getLocal? x = some s₀ → f s₀ = []) → f s = [] →
      ((Ω.setLocal x s).locals.toList.flatMap (fun p => f p.2)).count a =
      (Ω.locals.toList.flatMap (fun p => f p.2)).count a := by
    intro f a h0 hn
    have hins := count_flatMap_extTreeMap_insert Ω.locals f x s a
    change ((Ω.locals.insert x s).toList.flatMap (fun p => f p.2)).count a = _
    cases hx : Ω.locals[x]? with
    | none => simp [hx, hn] at hins; omega
    | some s₀ => simp [hx, h0 s₀ hx, hn] at hins; omega
  have hloc_srb : ∀ ℓ,
      ((Ω.setLocal x s).locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ =
      (Ω.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ := fun ℓ =>
    hloc_count (fun slot => slot.shrBorrows ++ slot.resBorrows) ℓ
      (fun s₀ hx => by simp [(hold s₀ hx).2.2.2.1, (hold s₀ hx).2.2.2.2.1])
      (by simp [hnew.2.2.2.1, hnew.2.2.2.2.1])
  have hSL : ∀ ℓ, (Ω.setLocal x s).allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq]
    have h1 := hloc_count LocalSlot.shrLoans ℓ (fun s₀ hx => (hold s₀ hx).2.1) hnew.2.1
    simp only [SymState.setLocal_abs]; exact congrArg (· + _ + _ + _) h1
  refine cntCountingWF_of_counts_abs_eq hc rfl
    (fun ℓ => by
      rw [count_allMutLoans_eq, count_allMutLoans_eq]
      have h1 := hloc_count LocalSlot.mutLoans ℓ (fun s₀ hx => (hold s₀ hx).1) hnew.1
      simp only [SymState.setLocal_abs]; exact congrArg (· + _ + _) h1)
    (fun ℓ => by
      rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
      have h1 := hloc_count LocalSlot.mutBorrows ℓ (fun s₀ hx => (hold s₀ hx).2.2.1) hnew.2.2.1
      simp only [SymState.setLocal_abs]; exact congrArg (· + _ + _) h1)
    (fun ℓ => by rw [hSL ℓ])
    (fun ℓ hpos => by
      rw [hSL ℓ]
      have hSRB : (Ω.setLocal x s).allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := by
        rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq]
        have h1 := hloc_srb ℓ
        simp only [SymState.setLocal_abs]; exact congrArg (· + _ + _) h1
      rw [hSRB] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos)
    (fun ℓ hl => by
      rw [hloc_srb ℓ]
      exact (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).1)
    (fun ℓ hl => by
      exact (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).2.1)
    (fun _ _ _ => rfl)
    (fun σ ρ _ => by
      dsimp only [projBorrowRegionCount]
      have hins := cntSum_extTreeMap_insert Ω.locals (LocalSlot.countSymBRegion σ ρ) x s
      simp only [SymState.setLocal] at hins ⊢
      cases hx : Ω.locals[x]? with
      | none =>
        rw [hx, hnew.2.2.2.2.2 σ ρ] at hins; dsimp only at hins; omega
      | some s₀ =>
        rw [hx] at hins; dsimp only at hins
        rw [(hold s₀ hx).2.2.2.2.2 σ ρ, hnew.2.2.2.2.2 σ ρ] at hins; omega)

theorem CountingWF.storageLive {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) (x : LocalId) (ty : SymTy)
    (hold : ∀ s₀, Ω.getLocal? x = some s₀ →
      s₀.mutLoans = [] ∧ s₀.shrLoans = [] ∧ s₀.mutBorrows = [] ∧
      s₀.shrBorrows = [] ∧ s₀.resBorrows = [] ∧ ∀ σ ρ, s₀.countSymBRegion σ ρ = 0) :
    CountingWF ext (Ω.storageLive x ty) :=
  hc.setLocal_plain hold ⟨by simp [LocalSlot.mutLoans, mutLoansInVal, collectInVal],
    by simp [LocalSlot.shrLoans, shrLoansInVal, collectInVal],
    by simp [LocalSlot.mutBorrows, mutBorrowsInVal, collectInVal],
    by simp [LocalSlot.shrBorrows, shrBorrowsInVal, collectInVal],
    by simp [LocalSlot.resBorrows, resBorrowsInVal, collectInVal],
    fun _ _ => by simp [LocalSlot.countSymBRegion, SymVal.countSymBRegion]⟩

theorem CountingWF.storageLiveLocal? {ext : ExtSigEnv} {Ω Ω' : SymState} {x : LocalId}
    (hc : CountingWF ext Ω) (h : Ω.storageLiveLocal? x = some Ω') :
    CountingWF ext Ω' := by
  simp only [SymState.storageLiveLocal?] at h
  cases hx : Ω.getLocal? x <;> simp only [hx] at h <;> try contradiction
  rename_i slot; cases slot <;> simp only at h <;> try contradiction
  injection h with hEq; subst hEq
  exact hc.storageLive x _ fun s₀ hs => by
    rw [hx] at hs; cases hs
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem CountingWF.killLocal {ext : ExtSigEnv} {Ω Ω' : SymState}
    {x : LocalId} {ty : SymTy}
    (hc : CountingWF ext Ω) (h : Ω.killLocal x ty = some Ω') :
    CountingWF ext Ω' := by
  obtain ⟨v, hx, hp, rfl⟩ := SymState.killLocal_spec h
  have hnl := SymVal.isPlainOrBot_imp_hasLoans_false v hp
  have hnb := SymVal.isPlainOrBot_imp_hasBorrows_false v hp
  have hl := (SymVal.hasLoans_false_iff v).mp hnl
  have hb := SymVal.hasBorrows_false_imp v hnb
  exact hc.setLocal_plain
    (fun s₀ hs => by
      rw [hx] at hs; cases hs
      exact ⟨hl.1, hl.2, hb.1, hb.2.1, hb.2.2.1, fun _ _ => SymVal.countSymBRegion_eq_zero_of_hasBorrows_false hnb⟩)
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem cntAllocAnonAt_count_eq {Ω : SymState} {x : LocalId} {u : LLBC.Unnamed}
    {v_old v_bot : SymVal} (hx : Ω.getLocal? x = some (.live v_old)) (hu : Ω.anons[u]? = none)
    (fs : LocalSlot → List Nat) (fv : SymVal → List Nat) (a : Nat)
    (hlive : ∀ v, fs (.live v) = fv v) (hbot : fv v_bot = []) :
    (((Ω.setAnon u v_old).setLocal x (.live v_bot)).locals.toList.flatMap (fun p => fs p.2)).count a +
    (((Ω.setAnon u v_old).setLocal x (.live v_bot)).anons.toList.flatMap (fun p => fv p.2)).count a =
    (Ω.locals.toList.flatMap (fun p => fs p.2)).count a +
    (Ω.anons.toList.flatMap (fun p => fv p.2)).count a := by
  have hinsL := count_flatMap_extTreeMap_insert Ω.locals fs x (.live v_bot) a
  have hinsA := count_flatMap_extTreeMap_insert Ω.anons fv u v_old a
  simp only [SymState.getLocal?] at hx
  rw [hx] at hinsL; dsimp only at hinsL; rw [hlive, hlive, hbot, List.count_nil] at hinsL
  rw [hu] at hinsA; dsimp only at hinsA
  change ((Ω.locals.insert x (.live v_bot)).toList.flatMap (fun p => fs p.2)).count a +
    ((Ω.anons.insert u v_old).toList.flatMap (fun p => fv p.2)).count a = _
  omega

theorem CountingWF.allocAnonAt {ext : ExtSigEnv} {Ω Ω' : SymState}
    {x : LocalId} {u : LLBC.Unnamed} {ty : SymTy}
    (hc : CountingWF ext Ω) (h : Ω.allocAnonAt x u ty = some Ω') :
    CountingWF ext Ω' := by
  obtain ⟨v, hx, _, _, hfr, rfl⟩ := SymState.allocAnonAt_spec h
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfr
  have hsrb_eq : ∀ ℓ,
      (((Ω.setAnon u v).setLocal x (.live (.bot ty))).locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ +
      (((Ω.setAnon u v).setLocal x (.live (.bot ty))).anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ =
      (Ω.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ +
      (Ω.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ := fun ℓ =>
    cntAllocAnonAt_count_eq (v_bot := .bot ty) hx hfr
      (fun s => s.shrBorrows ++ s.resBorrows) (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ
      (fun _ => rfl) (by simp [shrBorrowsInVal, resBorrowsInVal, collectInVal])
  have hSL : ∀ ℓ, ((Ω.setAnon u v).setLocal x (.live (.bot ty))).allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq]
    have hb := cntAllocAnonAt_count_eq (v_bot := .bot ty) hx hfr LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
      (by simp [shrLoansInVal, collectInVal])
    change _ + _ + _ + _ = _ + _ + _ + _; rw [hb]; rfl
  refine cntCountingWF_of_counts_abs_eq hc rfl
    (fun ℓ => by
      rw [count_allMutLoans_eq, count_allMutLoans_eq]
      have hb := cntAllocAnonAt_count_eq (v_bot := .bot ty) hx hfr LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
        (by simp [mutLoansInVal, collectInVal])
      change _ + _ + _ = _ + _ + _; rw [hb]; rfl)
    (fun ℓ => by
      rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
      have hb := cntAllocAnonAt_count_eq (v_bot := .bot ty) hx hfr LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
        (by simp [mutBorrowsInVal, collectInVal])
      change _ + _ + _ = _ + _ + _; rw [hb]; rfl)
    (fun ℓ => by rw [hSL ℓ])
    (fun ℓ hpos => by
      rw [hSL ℓ]
      have hSRB : ((Ω.setAnon u v).setLocal x (.live (.bot ty))).allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := by
        rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq]
        have hb := hsrb_eq ℓ
        change _ + _ + _ = _ + _ + _; rw [hb]; rfl
      rw [hSRB] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos)
    (fun ℓ hl => by
      have h0 := (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).1
      have h1 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).2.1
      have hb := hsrb_eq ℓ; omega)
    (fun ℓ hl => by
      have h0 := (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).1
      have h1 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).2.1
      have hb := hsrb_eq ℓ; omega)
    (fun _ _ _ => rfl)
    (fun σ ρ _ => by
      dsimp only [projBorrowRegionCount]
      have hinsL := cntSum_extTreeMap_insert Ω.locals (LocalSlot.countSymBRegion σ ρ) x (.live (.bot ty))
      have hinsA := cntSum_extTreeMap_insert Ω.anons (SymVal.countSymBRegion σ ρ) u v
      simp only [SymState.getLocal?] at hx
      rw [hx] at hinsL; dsimp only at hinsL
      rw [show LocalSlot.countSymBRegion σ ρ (.live v) = v.countSymBRegion σ ρ from rfl,
          show LocalSlot.countSymBRegion σ ρ (.live (.bot ty)) = 0 from by simp [LocalSlot.countSymBRegion, SymVal.countSymBRegion]] at hinsL
      rw [hfr] at hinsA; dsimp only at hinsA
      simp only [SymState.setLocal, SymState.setAnon]
      omega)

theorem CountingWF.allocAnon {ext : ExtSigEnv} {Ω Ω' : SymState}
    {x : LocalId} {u : LLBC.Unnamed} {ty : SymTy}
    (hc : CountingWF ext Ω) (h : Ω.allocAnon x ty = some (u, Ω')) :
    CountingWF ext Ω' := by
  simp only [SymState.allocAnon, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨Ω₁, ha, rfl, rfl⟩; exact hc.allocAnonAt ha

theorem CountingWF.storageDead {ext : ExtSigEnv} {Ω Ω' : SymState}
    {x : LocalId} {ty : SymTy}
    (hc : CountingWF ext Ω) (h : Ω.storageDead x ty = some Ω') :
    CountingWF ext Ω' := by
  unfold SymState.storageDead at h
  cases hx : Ω.getLocal? x with
  | none => simp [hx] at h
  | some slot =>
    cases slot with
    | dead _ => simp only [hx, Option.some.injEq] at h; subst h; exact hc
    | live v =>
      simp only [hx] at h
      by_cases hp : v.isPlainOrBot = true
      · simp only [hp, ↓reduceIte] at h; exact hc.killLocal h
      · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h
        rcases h with ⟨⟨u, Ω₁⟩, ha, hk⟩; exact (hc.allocAnon ha).killLocal hk

theorem StateWF.storageLive {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState}
    (hwf : StateWF krate opaqueAdts ext Ω) (x : LocalId) (ty : SymTy)
    (hold : ∀ s₀, Ω.getLocal? x = some s₀ →
      s₀.syms = [] ∧ s₀.mutLoans = [] ∧ s₀.shrLoans = [] ∧ s₀.mutBorrows = [] ∧
      s₀.shrBorrows = [] ∧ s₀.resBorrows = [] ∧ ∀ σ ρ, s₀.countSymBRegion σ ρ = 0) :
    StateWF krate opaqueAdts ext (Ω.storageLive x ty) :=
  ⟨hwf.partialWF.storageLive x ty fun s₀ hx =>
      let h := hold s₀ hx; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
   hwf.countingWF.storageLive x ty fun s₀ hx =>
      let h := hold s₀ hx; ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

theorem StateWF.storageLiveLocal? {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {x : LocalId}
    (hwf : StateWF krate opaqueAdts ext Ω) (h : Ω.storageLiveLocal? x = some Ω') :
    StateWF krate opaqueAdts ext Ω' :=
  ⟨hwf.partialWF.storageLiveLocal? h, hwf.countingWF.storageLiveLocal? h⟩

theorem StateWF.killLocal {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {x : LocalId} {ty : SymTy}
    (hwf : StateWF krate opaqueAdts ext Ω) (h : Ω.killLocal x ty = some Ω') :
    StateWF krate opaqueAdts ext Ω' :=
  ⟨hwf.partialWF.killLocal h, hwf.countingWF.killLocal h⟩

theorem StateWF.allocAnonAt {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {x : LocalId} {u : LLBC.Unnamed} {ty : SymTy}
    (hwf : StateWF krate opaqueAdts ext Ω) (h : Ω.allocAnonAt x u ty = some Ω') :
    StateWF krate opaqueAdts ext Ω' :=
  ⟨hwf.partialWF.allocAnonAt h, hwf.countingWF.allocAnonAt h⟩

theorem StateWF.allocAnon {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {x : LocalId} {u : LLBC.Unnamed} {ty : SymTy}
    (hwf : StateWF krate opaqueAdts ext Ω) (h : Ω.allocAnon x ty = some (u, Ω')) :
    StateWF krate opaqueAdts ext Ω' :=
  ⟨hwf.partialWF.allocAnon h, hwf.countingWF.allocAnon h⟩

theorem StateWF.storageDead {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {x : LocalId} {ty : SymTy}
    (hwf : StateWF krate opaqueAdts ext Ω) (h : Ω.storageDead x ty = some Ω') :
    StateWF krate opaqueAdts ext Ω' :=
  ⟨hwf.partialWF.storageDead h, hwf.countingWF.storageDead h⟩

theorem CountingWF.moveToAnon {ext : ExtSigEnv} {Ω Ω₁ : SymState}
    {h : SymHole} {v : SymVal} {u : LLBC.Unnamed} {ty : SymTy}
    (hc : CountingWF ext Ω) (hread : h.read? Ω = some v)
    (hfresh : Ω.AnonFresh u) (hwrite : h.write? Ω (.bot ty) = some Ω₁) :
    CountingWF ext (Ω₁.setAnon u v) := by
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfresh
  have han1 : Ω₁.anons[u]? = none := by
    rcases cntWrite?_root_replace hread hwrite with ⟨_, _, _, _, _, rfl⟩ | ⟨u', _, _, hu', _, rfl⟩
    · exact hfresh
    · have hne : u ≠ u' := fun he => by subst he; simp only [SymState.getAnon?] at hu'; rw [hu'] at hfresh; cases hfresh
      change (Ω.anons.insert u' _)[u]? = none
      rw [Std.ExtTreeMap.getElem?_insert]
      split
      · exact absurd (Std.LawfulEqCmp.eq_of_compare ‹_›).symm hne
      · exact hfresh
  have habs1 : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hwrite
  have hstat1 : Ω₁.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hwrite
  have hcount_move : ∀ (fs : LocalSlot → List Nat) (fv : SymVal → List Nat) (a : Nat),
      (∀ w, fs (.live w) = fv w) → fv (.bot ty) = [] →
      (∀ (C : SymValCtx) (w : SymVal),
        (fv (C.plug w)).count a + (fv v).count a = (fv (C.plug v)).count a + (fv w).count a) →
      ((Ω₁.setAnon u v).locals.toList.flatMap (fun p => fs p.2)).count a +
        ((Ω₁.setAnon u v).anons.toList.flatMap (fun p => fv p.2)).count a =
      (Ω.locals.toList.flatMap (fun p => fs p.2)).count a +
        (Ω.anons.toList.flatMap (fun p => fv p.2)).count a := by
    intro fs fv a hlive hbot hplug
    have hbal := cntWrite?_hole_count_bal hread hwrite fs fv a hlive hplug
    have hinsA := count_flatMap_extTreeMap_insert Ω₁.anons fv u v a
    rw [han1] at hinsA; dsimp only at hinsA
    rw [hbot, List.count_nil] at hbal
    simp only [SymState.setAnon]; omega
  have hsrb_move : ∀ ℓ,
      ((Ω₁.setAnon u v).locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ +
      ((Ω₁.setAnon u v).anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ =
      (Ω.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ +
      (Ω.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ := fun ℓ =>
    hcount_move (fun s => s.shrBorrows ++ s.resBorrows) (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ
      (fun _ => rfl) (by simp [shrBorrowsInVal, resBorrowsInVal, collectInVal])
      (fun C w => by
        have h1 := count_shrBorrowsInVal_plug C w ℓ; have h2 := count_resBorrowsInVal_plug C w ℓ
        have h3 := count_shrBorrowsInVal_plug C v ℓ; have h4 := count_resBorrowsInVal_plug C v ℓ
        simp only [List.count_append] at *; omega)
  have hSL : ∀ ℓ, (Ω₁.setAnon u v).allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq]
    have hm := hcount_move LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl) (by simp [shrLoansInVal, collectInVal])
      (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v ℓ; omega)
    simp only [SymState.setAnon_abs, habs1]; change _ + _ + _ + _ = _ + _ + _ + _
    rw [show (Ω₁.setAnon u v).staticLoans = Ω.staticLoans from hstat1]; omega
  refine cntCountingWF_of_counts_abs_eq hc habs1
    (fun ℓ => by
      rw [count_allMutLoans_eq, count_allMutLoans_eq]
      have hm := hcount_move LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl) (by simp [mutLoansInVal, collectInVal])
        (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C v ℓ; omega)
      simp only [SymState.setAnon_abs, habs1]; omega)
    (fun ℓ => by
      rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
      have hm := hcount_move LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl) (by simp [mutBorrowsInVal, collectInVal])
        (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v ℓ; omega)
      simp only [SymState.setAnon_abs, habs1]; omega)
    (fun ℓ => by rw [hSL ℓ])
    (fun ℓ hpos => by
      rw [hSL ℓ]
      have hSRB : (Ω₁.setAnon u v).allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := by
        rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq]
        have hm := hsrb_move ℓ
        simp only [SymState.setAnon_abs, habs1]; omega
      rw [hSRB] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos)
    (fun ℓ hl => by
      have h0 := (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).1
      have h1 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).2.1
      have hm := hsrb_move ℓ; omega)
    (fun ℓ hl => by
      have h0 := (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).1
      have h1 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).2.1
      have hm := hsrb_move ℓ; omega)
    (fun σ ρ _ => by simp [projLoanRegionCount, habs1])
    (fun σ ρ _ => by
      dsimp only [projBorrowRegionCount]
      have hbal := cntWrite?_hole_sum_bal hread hwrite
        (LocalSlot.countSymBRegion σ ρ) (SymVal.countSymBRegion σ ρ) (fun _ => rfl)
        (fun C w => by
          have h1 := SymVal.countSymBRegion_plug σ ρ C w
          have h2 := SymVal.countSymBRegion_plug σ ρ C v; omega)
      have hinsA := cntSum_extTreeMap_insert Ω₁.anons (SymVal.countSymBRegion σ ρ) u v
      rw [han1] at hinsA; dsimp only at hinsA
      rw [show (SymVal.bot ty).countSymBRegion σ ρ = 0 from by simp [SymVal.countSymBRegion]] at hbal
      simp only [SymState.setAnon, habs1]; omega)

theorem CountingWF.eraseAnon {ext : ExtSigEnv} {Ω : SymState}
    (hc : CountingWF ext Ω) {u : LLBC.Unnamed} {v : SymVal}
    (hu : Ω.getAnon? u = some v) (hnoLB : v.hasNoLoansOrBorrows = true) :
    CountingWF ext (Ω.eraseAnon u) := by
  obtain ⟨hl1, hl2, hb1, hb2, hb3, _⟩ := SymVal.hasNoLoansOrBorrows_true_imp v hnoLB
  have hnb := (SymVal.hasNoLoansOrBorrows_iff v).mp hnoLB |>.2
  have han_count : ∀ (fv : SymVal → List Nat) (a : Nat), fv v = [] →
      ((Ω.eraseAnon u).anons.toList.flatMap (fun p => fv p.2)).count a =
      (Ω.anons.toList.flatMap (fun p => fv p.2)).count a := fun fv a hnil => by
    have her := count_flatMap_extTreeMap_erase Ω.anons fv u a
    simp only [SymState.getAnon?] at hu; rw [hu] at her; dsimp only at her; rw [hnil, List.count_nil] at her
    simp only [SymState.eraseAnon]; omega
  have hSL : ∀ ℓ, (Ω.eraseAnon u).allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, han_count shrLoansInVal ℓ hl2]; rfl
  refine cntCountingWF_of_counts_abs_eq hc rfl
    (fun ℓ => by rw [count_allMutLoans_eq, count_allMutLoans_eq, han_count mutLoansInVal ℓ hl1]; rfl)
    (fun ℓ => by rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, han_count mutBorrowsInVal ℓ hb1]; rfl)
    (fun ℓ => by rw [hSL ℓ])
    (fun ℓ hpos => by
      rw [hSL ℓ]
      have hSRB : (Ω.eraseAnon u).allShrResBorrows.count ℓ = Ω.allShrResBorrows.count ℓ := by
        rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq,
          han_count (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ (by simp [hb2, hb3])]; rfl
      rw [hSRB] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos)
    (fun ℓ hl => (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).1)
    (fun ℓ hl => by
      rw [han_count (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ (by simp [hb2, hb3])]
      exact (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hc.shrBacked.extShrNotOutside ℓ hl).2.1)
    (fun _ _ _ => rfl)
    (fun σ ρ _ => by
      dsimp only [projBorrowRegionCount]
      have her := cntSum_extTreeMap_erase Ω.anons (SymVal.countSymBRegion σ ρ) u
      simp only [SymState.getAnon?] at hu
      rw [hu] at her; dsimp only at her
      rw [SymVal.countSymBRegion_eq_zero_of_hasBorrows_false hnb] at her
      simp only [SymState.eraseAnon]; omega)

end CountingAndStateWF

end Aeneas.Sym
