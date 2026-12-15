/-
  Core Helpers for Flat Abstraction Ending Soundness (`ReorgOneWithEnv.endAbsFlat`, `M51` Part 1):
  (`Aeneas.IrisWP.ReorgSoundEndAbsFlatCore`).

  Imports ONLY `OwnStateDagEnd` and `Sym.StateWF.ReorgWF` (zero dependency on `OwnStateLedger`).

  Sections:
  1. Pure `ReleaseAbsEntriesSyms false` structural, `ProjCoverageWF`, `findLoanShr?`,
     and `EvalSymVal` preservation laws.
  2. `reafOptPinTok` shared-token extraction from `typedValShrTokBag` / `InterpAbsEntriesF`,
     `reaf_absEntries_sums_A_flat`, `reaf_release_borShr_filterMap`, and
     `reaf_newAnons_interp_and_sums_aux`.
  3. Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.OwnStateDagEnd
import Proofs.Aeneas.Sym.StateWF.ReorgWF

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl TraitRef VariantDecl FieldDecl)
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Pure `ReleaseAbsEntriesSyms false`, `ProjCoverageWF`, `findLoanShr?`, & `EvalSymVal` Laws -/

section PureReleaseEndAbsFlat

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Entry descriptor tracking each fresh anonymous value produced by `ReleaseAbsEntriesSyms false`. -/
inductive ReafAnonKind where
  | borShr (ℓ : LLBC.Loan) (ty : SymTy)
  | borMut (ℓ : LLBC.Loan) (σ : SymId) (ty : SymTy)

def ReafAnonKind.val : ReafAnonKind → SymVal
  | .borShr ℓ ty => .borrowShr ℓ ty
  | .borMut ℓ σ ty => .borrowMut ℓ (.sym σ ty)

def ReafAnonKind.ty : ReafAnonKind → SymTy
  | .borShr _ ty => .ref .erased ty .Shared
  | .borMut _ _ ty => .ref .erased ty .Mut

private theorem reaf_allSyms_local_mem {Ω : SymState} {x : LocalId} {v : SymVal} {σ : SymId}
    (hx : Ω.getLocal? x = some (.live v)) (hc : v.containsSym σ = true) : σ ∈ Ω.allSyms :=
  (mem_allSyms_iff_containsSym Ω σ).mpr (Or.inl ⟨x, v, hx, hc⟩)

private theorem reaf_allSyms_anon_mem {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal} {σ : SymId}
    (hu : Ω.getAnon? u = some v) (hc : v.containsSym σ = true) : σ ∈ Ω.allSyms :=
  (mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inl ⟨u, v, hu, hc⟩))

theorem reaf_containsSym_symValContainsSymTy {σ : SymId} {τ' : SymTy} {v : SymVal}
    (h : symValContainsSymTy σ τ' v) : v.containsSym σ = true := by
  induction h with
  | sym => simp [SymVal.containsSym]
  | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨_, hm, ih⟩

theorem reaf_containsSym_symValContainsSymBTy {σ : SymId} {τ' : SymTy} {v : SymVal}
    (h : symValContainsSymBTy σ τ' v) : v.containsSym σ = true := by
  induction h with
  | symB => simp [SymVal.containsSym]
  | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨_, hm, ih⟩

private theorem reaf_containsBorrowShrLeaf_imp_res {ℓ : LLBC.Loan} :
    ∀ {v : SymVal}, symValContainsBorrowShrLeaf ℓ v → v.containsBorrowShrRes ℓ = true
  | _, .borrowShr => by simp [SymVal.containsBorrowShrRes]
  | _, .box h | _, .borrowMut h | _, .loanShr h => by
    simpa [SymVal.containsBorrowShrRes] using reaf_containsBorrowShrLeaf_imp_res h
  | _, .tuple hm h | _, .variant hm h | _, .array hm h | _, .slice hm h => by
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨_, hm, reaf_containsBorrowShrLeaf_imp_res h⟩

theorem reaf_containsLoanShr_false_of_hasLoans_false {v : SymVal}
    (h : v.hasLoans = false) (ℓ : LLBC.Loan) : v.containsLoanShr ℓ = false := by
  induction v using SymVal.ind with
  | loanShr _ _ _ => simp [SymVal.hasLoans] at h
  | box _ ih | borrowMut _ _ ih =>
    simp [SymVal.hasLoans] at h; simpa [SymVal.containsLoanShr] using ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.hasLoans, List.any_eq_false] at h
    rw [SymVal.containsLoanShr, List.any_eq_false]; intro ⟨f, hf⟩ _
    dsimp only
    have hih := ih f hf (Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht))
    simp [hih]
  | _ => simp [SymVal.containsLoanShr]

theorem reaf_setAnon_anons_perm (Ω₀ : SymState) (u : LLBC.Unnamed) (v : SymVal)
    (hnone : Ω₀.getAnon? u = none) :
    (Ω₀.setAnon u v).anons.toList.Perm ((u, v) :: Ω₀.anons.toList) := by
  have hnd1 := cntExtTreeMap_toList_nodup (Ω₀.setAnon u v).anons
  have hnd_orig := cntExtTreeMap_toList_nodup Ω₀.anons
  have hnin : (u, v) ∉ Ω₀.anons.toList := by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
    change Ω₀.getAnon? u = some v → False
    rw [hnone]; intro h; cases h
  apply cntPerm_of_nodup_iff hnd1 (List.nodup_cons.mpr ⟨hnin, hnd_orig⟩)
  intro ⟨k, w⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_cons,
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  change (Ω₀.setAnon u v).getAnon? k = some w ↔ (k, w) = (u, v) ∨ Ω₀.getAnon? k = some w
  by_cases hku : k = u
  · subst hku
    rw [SymState.getAnon?_setAnon_self, hnone]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    exact ⟨fun h => Or.inl h.symm, fun h => by rcases h with h | h; exact h.symm; cases h⟩
  · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hku)]
    simp only [Prod.mk.injEq, hku, false_and, false_or]

/-- Inductive summary of `ReleaseAbsEntriesSyms false aid Ω₀ es outSyms projLinks Ω'`. -/
theorem reaf_release_spec :
    ∀ {aid : AbsId} {Ω₀ Ω' : SymState} {es : List AbsProjEntry}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      ReleaseAbsEntriesSyms false aid Ω₀ es outSyms projLinks Ω' →
      Ω'.locals = Ω₀.locals ∧
      Ω'.staticLoans = Ω₀.staticLoans ∧
      (∀ u v, Ω₀.getAnon? u = some v → Ω'.getAnon? u = some v) ∧
      (outSyms.map (fun p => p.2.1)).Nodup ∧
      (∀ p ∈ outSyms, p.2.2.hasBorrows = false) ∧
      (∀ ℓ v, .borrowMut ℓ v ∈ es → v.hasLoans = false ∧ v.hasBorrows = false) ∧
      (∀ p ∈ outSyms, ¬ ∃ x v, Ω₀.getLocal? x = some (.live v) ∧ v.containsSym p.2.1 = true) ∧
      (∀ p ∈ outSyms, ¬ ∃ u v, Ω₀.getAnon? u = some v ∧ v.containsSym p.2.1 = true) ∧
      (Ω'.abs.map RegionAbs.id = Ω₀.abs.map RegionAbs.id) ∧
      (∀ B ∈ Ω'.abs, ∃ B₀ ∈ Ω₀.abs, B.id = B₀.id ∧ B.regions = B₀.regions ∧ B.parents = B₀.parents ∧
        B.canEnd = B₀.canEnd ∧ (∀ e ∈ B.entries, e ∈ B₀.entries) ∧
        (∀ ℓ ty, .loanMut ℓ ty ∈ B.entries ↔ .loanMut ℓ ty ∈ B₀.entries) ∧
        (∀ ℓ snap, .loanShr ℓ snap ∈ B.entries ↔ .loanShr ℓ snap ∈ B₀.entries) ∧
        (∀ ℓ v, .borrowMut ℓ v ∈ B.entries ↔ .borrowMut ℓ v ∈ B₀.entries)) ∧
      ∃ newAnons : List (LLBC.Unnamed × ReafAnonKind),
        (newAnons.map Prod.fst).Nodup ∧
        (∀ p ∈ newAnons, Ω₀.getAnon? p.1 = none) ∧
        Ω'.anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω₀.anons.toList) ∧
        (∀ p ∈ newAnons, match p.2 with
          | .borShr ℓ ty => .borrowShr ℓ ty ∈ es
          | .borMut ℓ σ ty => (ℓ, σ, ty) ∈ outSyms ∧ ty.hasBorrows = false) ∧
        (newAnons.filterMap (fun p => match p.2 with | .borMut ℓ σ ty => some (ℓ, σ, ty) | .borShr _ _ => none) = outSyms)
  | _, Ω₀, _, [], [], [], .nil _ =>
    ⟨rfl, rfl, (fun _ _ h => h), .nil, (fun _ h => by cases h),
     (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), rfl,
     (fun B hB => ⟨B, hB, rfl, rfl, rfl, rfl, (fun _ h => h), (fun _ _ => .rfl), (fun _ _ => .rfl), (fun _ _ => .rfl)⟩),
     [], .nil, (fun _ h => by cases h), by simp, (fun _ h => by cases h), rfl⟩
  | aid, Ω₀, Ω', .borrowShr ℓ ty :: es, outSyms, projLinks, .borrowShr (u := u) hfresh hrest => by
    have ih := reaf_release_spec hrest
    rcases ih with ⟨hloc, hstat, han_pres, hnd_sym, hnoB, hcl_es, hno_loc, hno_an, hid_map, habs_rel,
      newAnons, hnd_na, hnone_na, hperm, hmem_na, hfilt⟩
    have hnone_u : Ω₀.getAnon? u = none := hfresh
    have hperm_set := reaf_setAnon_anons_perm Ω₀ u (.borrowShr ℓ ty) hnone_u
    refine ⟨hloc, hstat, fun u' v' hu' => han_pres u' v' ?_, hnd_sym, hnoB, ?_, ?_, ?_, hid_map, habs_rel,
      (u, .borShr ℓ ty) :: newAnons, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hEq : u' = u
      · subst hEq; rw [hnone_u] at hu'; cases hu'
      · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hEq)]; exact hu'
    · intro ℓ₀ v₀ hm; rcases List.mem_cons.mp hm with hc | htl
      · cases hc
      · exact hcl_es ℓ₀ v₀ htl
    · intro p hp; exact hno_loc p hp
    · intro p hp ⟨w, v, hw, hcv⟩
      apply hno_an p hp
      by_cases hwu : w = u
      · subst hwu; rw [hnone_u] at hw; cases hw
      · refine ⟨w, v, ?_, hcv⟩; rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hwu)]; exact hw
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, hnd_na⟩
      rw [List.mem_map] at hm; rcases hm with ⟨q, hq, heq⟩
      have hq_none := hnone_na q hq
      have hqu : q.1 = u := heq
      rw [hqu, SymState.getAnon?_setAnon_self] at hq_none; cases hq_none
    · intro q hq; rcases List.mem_cons.mp hq with rfl | htl
      · exact hnone_u
      · have h1 := hnone_na q htl
        by_cases hqu : q.1 = u
        · rw [hqu, SymState.getAnon?_setAnon_self] at h1; cases h1
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hqu)] at h1; exact h1
    · refine hperm.trans ?_
      rw [List.map_cons]
      have hp' := hperm_set.append_left (newAnons.map fun p => (p.1, p.2.val))
      have hm := List.perm_middle (a := (u, SymVal.borrowShr ℓ ty))
        (l₁ := newAnons.map fun p => (p.1, p.2.val)) (l₂ := Ω₀.anons.toList)
      exact hp'.trans hm
    · intro q hq; rcases List.mem_cons.mp hq with rfl | htl
      · simp
      · have hm := hmem_na q htl
        cases hk : q.2 with
        | borShr ℓ' ty' => rw [hk] at hm; exact .tail _ hm
        | borMut ℓ' σ' ty' => rw [hk] at hm; exact hm
    · simp only [List.filterMap_cons, hfilt]
  | aid, Ω₀, Ω', .borrowMut ℓ v' :: es, (_, σ, ty) :: outSyms, projLinks,
      .borrowMut (u := u) hty hclean hflat hfreshAnon hfreshSym _hgtSym hcover hrest => by
    have hty_nb : ty.hasBorrows = false := hflat rfl
    simp only [hty_nb, Bool.false_eq_true, ↓reduceIte, SymVal.mkSym] at hrest
    have ih := reaf_release_spec hrest
    rcases ih with ⟨hloc, hstat, han_pres, hnd_sym, hnoB, hcl_es, hno_loc, hno_an, hid_map, habs_rel,
      newAnons, hnd_na, hnone_na, hperm, hmem_na, hfilt⟩
    have hnone_u : Ω₀.getAnon? u = none := hfreshAnon
    have hnotin_tl : ∀ q ∈ outSyms, q.2.1 ≠ σ := fun q hq heq => by
      have hm := hno_an q hq
      apply hm; refine ⟨u, .borrowMut ℓ (.sym σ ty), ?_, ?_⟩
      · exact SymState.getAnon?_setAnon_self Ω₀ u _
      · simp [SymVal.containsSym, heq]
    have hno_loc_hd : ¬ ∃ x v, Ω₀.getLocal? x = some (.live v) ∧ v.containsSym σ = true := by
      rintro ⟨x, v, hx, hcv⟩
      exact hfreshSym (Or.inl ⟨x, v, hx, hcv⟩)
    have hno_an_hd : ¬ ∃ w v, Ω₀.getAnon? w = some v ∧ v.containsSym σ = true := by
      rintro ⟨w, v, hw, hcv⟩
      exact hfreshSym (Or.inr (Or.inl ⟨w, v, hw, hcv⟩))
    have hperm_set := reaf_setAnon_anons_perm Ω₀ u (.borrowMut ℓ (.sym σ ty)) hnone_u
    refine ⟨hloc, hstat, fun u' v' hu' => han_pres u' v' ?_, ?_, ?_, ?_, ?_, ?_, hid_map, habs_rel,
      (u, .borMut ℓ σ ty) :: newAnons, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hEq : u' = u
      · subst hEq; rw [hnone_u] at hu'; cases hu'
      · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hEq)]; exact hu'
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, hnd_sym⟩
      rw [List.mem_map] at hm; rcases hm with ⟨q, hq, heq⟩
      exact hnotin_tl q hq heq
    · intro p hp; rcases List.mem_cons.mp hp with rfl | htl
      · exact hty_nb
      · exact hnoB p htl
    · intro ℓ₀ v₀ hm; rcases List.mem_cons.mp hm with hc | htl
      · cases hc; exact hclean
      · exact hcl_es ℓ₀ v₀ htl
    · intro p hp; rcases List.mem_cons.mp hp with rfl | htl
      · exact hno_loc_hd
      · exact hno_loc p htl
    · intro p hp; rcases List.mem_cons.mp hp with rfl | htl
      · exact hno_an_hd
      · intro ⟨w, v, hw, hcv⟩
        apply hno_an p htl
        by_cases hwu : w = u
        · subst hwu; rw [hnone_u] at hw; cases hw
        · refine ⟨w, v, ?_, hcv⟩; rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hwu)]; exact hw
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, hnd_na⟩
      rw [List.mem_map] at hm; rcases hm with ⟨q, hq, heq⟩
      have hq_none := hnone_na q hq
      have hqu : q.1 = u := heq
      rw [hqu, SymState.getAnon?_setAnon_self] at hq_none; cases hq_none
    · intro q hq; rcases List.mem_cons.mp hq with rfl | htl
      · exact hnone_u
      · have h1 := hnone_na q htl
        by_cases hqu : q.1 = u
        · rw [hqu, SymState.getAnon?_setAnon_self] at h1; cases h1
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hqu)] at h1; exact h1
    · refine hperm.trans ?_
      rw [List.map_cons]
      have hp' := hperm_set.append_left (newAnons.map fun p => (p.1, p.2.val))
      have hm := List.perm_middle (a := (u, SymVal.borrowMut ℓ (.sym σ ty)))
        (l₁ := newAnons.map fun p => (p.1, p.2.val)) (l₂ := Ω₀.anons.toList)
      exact hp'.trans hm
    · intro q hq; rcases List.mem_cons.mp hq with rfl | htl
      · exact ⟨.head _, hty_nb⟩
      · have hm := hmem_na q htl
        cases hk : q.2 with
        | borShr ℓ₀ ty₀ => rw [hk] at hm; exact .tail _ hm
        | borMut ℓ₀ σ₀ ty₀ => rw [hk] at hm; exact ⟨.tail _ hm.1, hm.2⟩
    · simp only [List.filterMap_cons, hfilt]
  | aid, Ω₀, Ω', .projBorrows σ ty R :: es, outSyms, (ancId, _, R') :: projLinks,
      .projBorrows (A_anc := A_anc) (pre := pre) (suf := suf) hanc huniq hentries hus hul hmask hrest => by
    have ih := reaf_release_spec hrest
    rcases ih with ⟨hloc, hstat, han_pres, hnd_sym, hnoB, hcl_es, hno_loc, hno_an, hid_map, habs_rel,
      newAnons, hnd_na, hnone_na, hperm, hmem_na, hfilt⟩
    have hupd_map : (Ω₀.updateAbsEntries ancId (pre ++ suf)).abs.map RegionAbs.id = Ω₀.abs.map RegionAbs.id := by
      simp only [SymState.updateAbsEntries, List.map_map, Function.comp_def]
      apply List.map_congr_left; intro B _; split <;> rfl
    refine ⟨hloc, hstat, han_pres, hnd_sym, hnoB, fun ℓ₀ v₀ hm => ?_, hno_loc, hno_an,
      hid_map.trans hupd_map, fun B hB => ?_, newAnons, hnd_na, hnone_na, hperm, fun q hq => ?_, hfilt⟩
    · rcases List.mem_cons.mp hm with hc | htl
      · cases hc
      · exact hcl_es ℓ₀ v₀ htl
    · obtain ⟨B₁, hB₁, hid₁, hreg₁, hpar₁, hcan₁, hsub₁, hlm₁, hls₁, hbm₁⟩ := habs_rel B hB
      simp only [SymState.updateAbsEntries, List.mem_map] at hB₁
      rcases hB₁ with ⟨B₀, hB₀, rfl⟩
      by_cases heq : (B₀.id == ancId) = true
      · simp only [heq, ↓reduceIte] at hid₁ hreg₁ hpar₁ hcan₁ hsub₁ hlm₁ hls₁ hbm₁
        have hB₀_eq : B₀ = A_anc := by
          have hb := beq_iff_eq.mp heq
          have hp := (cntPerm_cons_removeAbs_of_findAbs? hanc huniq).subset hB₀
          rcases List.mem_cons.mp hp with rfl | hrem
          · rfl
          · exfalso; have hne := (List.mem_filter.mp hrem).2; rw [hb] at hne; simp at hne
        rw [hB₀_eq] at hid₁ hreg₁ hpar₁ hcan₁
        refine ⟨A_anc, dagEnd_findAbs?_mem hanc, hid₁, hreg₁, hpar₁, hcan₁, ?_, ?_, ?_, ?_⟩
        · intro e he
          have he₁ := hsub₁ e he; rw [hentries]
          rcases List.mem_append.mp he₁ with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_left _ h1)
          · exact List.mem_append_right _ h2
        · intro ℓ₁ ty₁; rw [hlm₁, hentries]; simp [List.mem_append]
        · intro ℓ₁ snap₁; rw [hls₁, hentries]; simp [List.mem_append]
        · intro ℓ₁ v₁; rw [hbm₁, hentries]; simp [List.mem_append]
      · have hbf : (B₀.id == ancId) = false := Bool.eq_false_iff.mpr heq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hid₁ hreg₁ hpar₁ hcan₁ hsub₁ hlm₁ hls₁ hbm₁
        exact ⟨B₀, hB₀, hid₁, hreg₁, hpar₁, hcan₁, hsub₁, hlm₁, hls₁, hbm₁⟩
    · have hm := hmem_na q hq
      cases hk : q.2 with
      | borShr ℓ₀ ty₀ => rw [hk] at hm; exact .tail _ hm
      | borMut ℓ₀ σ₀ ty₀ => rw [hk] at hm; exact hm
  | aid, Ω₀, Ω', .symProj σ ty R false :: es, outSyms, (ancId, _, R') :: projLinks,
      .symProjBorrow (A_anc := A_anc) (pre := pre) (suf := suf) hanc huniq hentries hus hul hmask hrest => by
    have ih := reaf_release_spec hrest
    rcases ih with ⟨hloc, hstat, han_pres, hnd_sym, hnoB, hcl_es, hno_loc, hno_an, hid_map, habs_rel,
      newAnons, hnd_na, hnone_na, hperm, hmem_na, hfilt⟩
    have hupd_map : (Ω₀.updateAbsEntries ancId (pre ++ suf)).abs.map RegionAbs.id = Ω₀.abs.map RegionAbs.id := by
      simp only [SymState.updateAbsEntries, List.map_map, Function.comp_def]
      apply List.map_congr_left; intro B _; split <;> rfl
    refine ⟨hloc, hstat, han_pres, hnd_sym, hnoB, fun ℓ₀ v₀ hm => ?_, hno_loc, hno_an,
      hid_map.trans hupd_map, fun B hB => ?_, newAnons, hnd_na, hnone_na, hperm, fun q hq => ?_, hfilt⟩
    · rcases List.mem_cons.mp hm with hc | htl
      · cases hc
      · exact hcl_es ℓ₀ v₀ htl
    · obtain ⟨B₁, hB₁, hid₁, hreg₁, hpar₁, hcan₁, hsub₁, hlm₁, hls₁, hbm₁⟩ := habs_rel B hB
      simp only [SymState.updateAbsEntries, List.mem_map] at hB₁
      rcases hB₁ with ⟨B₀, hB₀, rfl⟩
      by_cases heq : (B₀.id == ancId) = true
      · simp only [heq, ↓reduceIte] at hid₁ hreg₁ hpar₁ hcan₁ hsub₁ hlm₁ hls₁ hbm₁
        have hB₀_eq : B₀ = A_anc := by
          have hb := beq_iff_eq.mp heq
          have hp := (cntPerm_cons_removeAbs_of_findAbs? hanc huniq).subset hB₀
          rcases List.mem_cons.mp hp with rfl | hrem
          · rfl
          · exfalso; have hne := (List.mem_filter.mp hrem).2; rw [hb] at hne; simp at hne
        rw [hB₀_eq] at hid₁ hreg₁ hpar₁ hcan₁
        refine ⟨A_anc, dagEnd_findAbs?_mem hanc, hid₁, hreg₁, hpar₁, hcan₁, ?_, ?_, ?_, ?_⟩
        · intro e he
          have he₁ := hsub₁ e he; rw [hentries]
          rcases List.mem_append.mp he₁ with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_left _ h1)
          · exact List.mem_append_right _ h2
        · intro ℓ₁ ty₁; rw [hlm₁, hentries]; simp [List.mem_append]
        · intro ℓ₁ snap₁; rw [hls₁, hentries]; simp [List.mem_append]
        · intro ℓ₁ v₁; rw [hbm₁, hentries]; simp [List.mem_append]
      · have hbf : (B₀.id == ancId) = false := Bool.eq_false_iff.mpr heq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hid₁ hreg₁ hpar₁ hcan₁ hsub₁ hlm₁ hls₁ hbm₁
        exact ⟨B₀, hB₀, hid₁, hreg₁, hpar₁, hcan₁, hsub₁, hlm₁, hls₁, hbm₁⟩
    · have hm := hmem_na q hq
      cases hk : q.2 with
      | borShr ℓ₀ ty₀ => rw [hk] at hm; exact .tail _ hm
      | borMut ℓ₀ σ₀ ty₀ => rw [hk] at hm; exact hm

theorem reaf_absEntries_mask_nodup_of_stateWF {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState}
    (hwf : StateWF krate opaqueAdts ext Ω) {aid : AbsId} :
    ∀ B ∈ (Ω.removeAbs aid).abs, ∀ e ∈ B.entries, e.regions.Nodup := by
  intro B hB e he
  have hmask := hwf.countingWF.projCov.maskWF B (List.mem_filter.mp hB).1 e he
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => exact hmask.2.1
  | _ => simp [AbsProjEntry.regions]

private theorem reaf_proj_key_disj_aux :
    ∀ (es : List AbsProjEntry),
      (∀ e ∈ es, AbsEntryMaskWF e) →
      (∀ σ ρ, ρ ≠ .erased → (es.map (AbsProjEntry.countProjLoanRegion σ ρ)).sum ≤ 1) →
      es.Pairwise fun e₁ e₂ =>
        e₁.isActiveLoan = true → e₂.isActiveLoan = true →
        ∀ σ, e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions
  | [], _, _ => .nil
  | e₁ :: es, hmask, hsum => by
    rw [List.pairwise_cons]
    refine ⟨?_, reaf_proj_key_disj_aux es (fun e he => hmask e (.tail _ he)) (fun σ ρ hne => by
      have hs := hsum σ ρ hne
      simp only [List.map_cons, List.sum_cons] at hs
      omega)⟩
    intro e₂ he₂ ha1 ha2 σ hs1 hs2 ρ hρ1 hρ2
    have hm1 := hmask e₁ (.head _)
    have hc1 : e₁.countProjLoanRegion σ ρ = 1 := by
      cases e₁ with
      | projLoans σ' _ R =>
        simp only [AbsProjEntry.symId?, Option.some.injEq] at hs1; subst hs1
        simp only [AbsProjEntry.regions] at hρ1
        simp [AbsProjEntry.countProjLoanRegion, hρ1]
      | symProj σ' _ R b =>
        cases b
        · simp [AbsProjEntry.isActiveLoan] at ha1
        · simp only [AbsProjEntry.symId?, Option.some.injEq] at hs1; subst hs1
          simp only [AbsProjEntry.regions] at hρ1
          simp [AbsProjEntry.countProjLoanRegion, hρ1]
      | borrowShr _ _ | borrowMut _ _ | projBorrows _ _ _ =>
        simp [AbsProjEntry.isActiveLoan] at ha1
      | loanMut _ _ | loanShr _ _ => simp [AbsProjEntry.symId?] at hs1
    have hne_er : ρ ≠ .erased := by
      cases e₁ with
      | projLoans _ _ _ => exact fun heq => hm1.2.2.1 (heq ▸ hρ1)
      | symProj _ _ _ b =>
        cases b
        · simp [AbsProjEntry.isActiveLoan] at ha1
        · exact fun heq => hm1.2.2.1 (heq ▸ hρ1)
      | borrowShr _ _ | borrowMut _ _ | projBorrows _ _ _ =>
        simp [AbsProjEntry.isActiveLoan] at ha1
      | loanMut _ _ | loanShr _ _ => simp [AbsProjEntry.symId?] at hs1
    have hc2 : e₂.countProjLoanRegion σ ρ = 1 := by
      cases e₂ with
      | projLoans σ' _ R =>
        simp only [AbsProjEntry.symId?, Option.some.injEq] at hs2; subst hs2
        simp only [AbsProjEntry.regions] at hρ2
        simp [AbsProjEntry.countProjLoanRegion, hρ2]
      | symProj σ' _ R b =>
        cases b
        · simp [AbsProjEntry.isActiveLoan] at ha2
        · simp only [AbsProjEntry.symId?, Option.some.injEq] at hs2; subst hs2
          simp only [AbsProjEntry.regions] at hρ2
          simp [AbsProjEntry.countProjLoanRegion, hρ2]
      | borrowShr _ _ | borrowMut _ _ | projBorrows _ _ _ =>
        simp [AbsProjEntry.isActiveLoan] at ha2
      | loanMut _ _ | loanShr _ _ => simp [AbsProjEntry.symId?] at hs2
    have hle2 : e₂.countProjLoanRegion σ ρ ≤ (es.map (AbsProjEntry.countProjLoanRegion σ ρ)).sum :=
      ProjCoverageWF.cntLe_sum_of_mem he₂
    have hs := hsum σ ρ hne_er
    simp only [List.map_cons, List.sum_cons] at hs
    omega

theorem reaf_absEntries_proj_key_disj_of_stateWF {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState}
    (hwf : StateWF krate opaqueAdts ext Ω) {aid : AbsId} :
    ∀ B ∈ (Ω.removeAbs aid).abs, B.entries.Pairwise fun e₁ e₂ =>
      e₁.isActiveLoan = true → e₂.isActiveLoan = true →
      ∀ σ, e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions := by
  intro B hB
  have hBΩ : B ∈ Ω.abs := (List.mem_filter.mp hB).1
  refine reaf_proj_key_disj_aux B.entries (hwf.countingWF.projCov.maskWF B hBΩ) fun σ ρ hne => ?_
  have hcons := (hwf.countingWF.projCov.conservation σ ρ hne).2
  have hle : B.countProjLoanRegion σ ρ ≤ projLoanRegionCount Ω σ ρ :=
    ProjCoverageWF.cntLe_sum_of_mem hBΩ
  dsimp only [RegionAbs.countProjLoanRegion] at hle
  omega

private theorem reaf_findLoanShrInList?_isSome {ℓ : LLBC.Loan} :
    ∀ (fs : List SymVal),
      (∀ x ∈ fs, (∃ C snap, SymValCtx.extract? C x = some (.loanShr ℓ snap)) →
        (findLoanShrInVal? ℓ x).isSome = true) →
      (∃ x ∈ fs, ∃ C snap, SymValCtx.extract? C x = some (.loanShr ℓ snap)) →
      (findLoanShrInList? ℓ fs).isSome = true
  | [], _, ⟨_, hm, _⟩ => by cases hm
  | x :: xs, hrec, ⟨y, hm, C, snap, hex⟩ => by
    simp only [findLoanShrInList?]
    cases hx : findLoanShrInVal? ℓ x with
    | some _ => simp
    | none =>
      rcases List.mem_cons.mp hm with rfl | htl
      · have hs := hrec y (.head _) ⟨C, snap, hex⟩; rw [hx] at hs; cases hs
      · simp only [Option.isSome_map]
        exact reaf_findLoanShrInList?_isSome xs (fun z hz => hrec z (.tail _ hz)) ⟨y, htl, C, snap, hex⟩

private theorem reaf_findLoanShrInVal_complete (ℓ : LLBC.Loan) :
    ∀ (v : SymVal), (∃ C snap, SymValCtx.extract? C v = some (.loanShr ℓ snap)) →
      (findLoanShrInVal? ℓ v).isSome = true := by
  intro v
  induction v using SymVal.ind with
  | loanShr ℓ' snap' ih =>
    rintro ⟨C, snap, hex⟩
    cases C with
    | hole =>
      simp only [SymValCtx.extract?, Option.some.injEq, SymVal.loanShr.injEq] at hex
      rcases hex with ⟨rfl, rfl⟩; simp [findLoanShrInVal?]
    | loanShr _ C' =>
      simp only [SymValCtx.extract?] at hex
      split at hex <;> try cases hex
      rw [findLoanShrInVal?]
      by_cases he : ℓ' = ℓ
      · simp [he]
      · simp [beq_false_of_ne he, ih ⟨C', snap, hex⟩]
    | _ => simp [SymValCtx.extract?] at hex
  | borrowMut _ inner ih =>
    rintro ⟨C, snap, hex⟩
    cases C with
    | borrowMut _ C' =>
      simp only [SymValCtx.extract?] at hex
      split at hex <;> try cases hex
      simp [findLoanShrInVal?, ih ⟨C', snap, hex⟩]
    | _ => simp [SymValCtx.extract?] at hex
  | box inner ih =>
    rintro ⟨C, snap, hex⟩
    cases C with
    | box C' =>
      simp only [SymValCtx.extract?] at hex
      simp [findLoanShrInVal?, ih ⟨C', snap, hex⟩]
    | _ => simp [SymValCtx.extract?] at hex
  | tuple fs ih =>
    rintro ⟨C, snap, hex⟩
    cases C with
    | tuple pre C' post =>
      simp only [SymValCtx.extract?, Option.bind_eq_some_iff] at hex
      rcases hex with ⟨mid, hm, hex'⟩
      rw [matchListAround?_eq_some_iff] at hm
      rw [findLoanShrInVal?, Option.isSome_map]
      exact reaf_findLoanShrInList?_isSome fs ih ⟨mid, by rw [hm]; simp, C', snap, hex'⟩
    | _ => simp [SymValCtx.extract?] at hex
  | variant tyId vid disc fs ih =>
    rintro ⟨C, snap, hex⟩
    cases C with
    | variant _ _ _ pre C' post =>
      simp only [SymValCtx.extract?] at hex
      split at hex <;> try cases hex
      simp only [Option.bind_eq_some_iff] at hex
      rcases hex with ⟨mid, hma, hex'⟩
      rw [matchListAround?_eq_some_iff] at hma
      rw [findLoanShrInVal?, Option.isSome_map]
      exact reaf_findLoanShrInList?_isSome fs ih ⟨mid, by rw [hma]; simp, C', snap, hex'⟩
    | _ => simp [SymValCtx.extract?] at hex
  | array elemTy es ih =>
    rintro ⟨C, snap, hex⟩
    cases C with
    | array _ pre C' post =>
      simp only [SymValCtx.extract?] at hex
      split at hex <;> try cases hex
      simp only [Option.bind_eq_some_iff] at hex
      rcases hex with ⟨mid, hma, hex'⟩
      rw [matchListAround?_eq_some_iff] at hma
      rw [findLoanShrInVal?, Option.isSome_map]
      exact reaf_findLoanShrInList?_isSome es ih ⟨mid, by rw [hma]; simp, C', snap, hex'⟩
    | _ => simp [SymValCtx.extract?] at hex
  | slice elemTy es ih =>
    rintro ⟨C, snap, hex⟩
    cases C with
    | slice _ pre C' post =>
      simp only [SymValCtx.extract?] at hex
      split at hex <;> try cases hex
      simp only [Option.bind_eq_some_iff] at hex
      rcases hex with ⟨mid, hma, hex'⟩
      rw [matchListAround?_eq_some_iff] at hma
      rw [findLoanShrInVal?, Option.isSome_map]
      exact reaf_findLoanShrInList?_isSome es ih ⟨mid, by rw [hma]; simp, C', snap, hex'⟩
    | _ => simp [SymValCtx.extract?] at hex
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    rintro ⟨C, _, hex⟩
    cases C <;> simp [SymValCtx.extract?] at hex

theorem reaf_containsLoanShr_of_extract {ℓ : LLBC.Loan} :
    ∀ (C : SymValCtx) (v snap : SymVal),
      SymValCtx.extract? C v = some (.loanShr ℓ snap) → v.containsLoanShr ℓ = true := by
  intro C
  induction C with
  | hole =>
    intro v snap hex
    simp only [SymValCtx.extract?, Option.some.injEq] at hex; subst hex
    simp [SymVal.containsLoanShr]
  | loanShr _ C' ih =>
    intro v snap hex
    cases v with
    | loanShr _ inner =>
      simp only [SymValCtx.extract?] at hex; split at hex <;> try cases hex
      simp [SymVal.containsLoanShr, ih inner snap hex]
    | _ => simp [SymValCtx.extract?] at hex
  | borrowMut _ C' ih =>
    intro v snap hex
    cases v with
    | borrowMut _ inner =>
      simp only [SymValCtx.extract?] at hex; split at hex <;> try cases hex
      simpa [SymVal.containsLoanShr] using ih inner snap hex
    | _ => simp [SymValCtx.extract?] at hex
  | box C' ih =>
    intro v snap hex
    cases v with
    | box inner =>
      simp only [SymValCtx.extract?] at hex
      simpa [SymVal.containsLoanShr] using ih inner snap hex
    | _ => simp [SymValCtx.extract?] at hex
  | tuple pre C' post ih =>
    intro v snap hex
    cases v with
    | tuple fs =>
      simp only [SymValCtx.extract?, Option.bind_eq_some_iff] at hex
      rcases hex with ⟨mid, hm, hex'⟩
      rw [matchListAround?_eq_some_iff] at hm
      simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      exact ⟨mid, by rw [hm]; simp, ih mid snap hex'⟩
    | _ => simp [SymValCtx.extract?] at hex
  | variant _ _ _ pre C' post ih =>
    intro v snap hex
    cases v with
    | variant _ _ _ fs =>
      simp only [SymValCtx.extract?] at hex; split at hex <;> try cases hex
      simp only [Option.bind_eq_some_iff] at hex
      rcases hex with ⟨mid, hma, hex'⟩
      rw [matchListAround?_eq_some_iff] at hma
      simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      exact ⟨mid, by rw [hma]; simp, ih mid snap hex'⟩
    | _ => simp [SymValCtx.extract?] at hex
  | array _ pre C' post ih =>
    intro v snap hex
    cases v with
    | array _ fs =>
      simp only [SymValCtx.extract?] at hex; split at hex <;> try cases hex
      simp only [Option.bind_eq_some_iff] at hex
      rcases hex with ⟨mid, hma, hex'⟩
      rw [matchListAround?_eq_some_iff] at hma
      simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      exact ⟨mid, by rw [hma]; simp, ih mid snap hex'⟩
    | _ => simp [SymValCtx.extract?] at hex
  | slice _ pre C' post ih =>
    intro v snap hex
    cases v with
    | slice _ fs =>
      simp only [SymValCtx.extract?] at hex; split at hex <;> try cases hex
      simp only [Option.bind_eq_some_iff] at hex
      rcases hex with ⟨mid, hma, hex'⟩
      rw [matchListAround?_eq_some_iff] at hma
      simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      exact ⟨mid, by rw [hma]; simp, ih mid snap hex'⟩
    | _ => simp [SymValCtx.extract?] at hex

private theorem reaf_shrLoansInVal_loanShr (ℓ : LLBC.Loan) (v : SymVal) :
    shrLoansInVal (.loanShr ℓ v) = ℓ :: shrLoansInVal v := by
  simp only [shrLoansInVal, collectInVal_loanShr]; rfl

private theorem reaf_count_shrLoansInVal_tuple (ℓ : LLBC.Loan) (fs : List SymVal) :
    (shrLoansInVal (.tuple fs)).count ℓ = (fs.map fun f => (shrLoansInVal f).count ℓ).sum := by
  rw [shrLoansInVal, collectInVal_tuple, count_flatMap_eq_sum]

private theorem reaf_count_shrLoansInVal_variant (ℓ : LLBC.Loan) (tyId : TypeDeclId) (vid : VariantId)
    (disc : Int) (fs : List SymVal) :
    (shrLoansInVal (.variant tyId vid disc fs)).count ℓ = (fs.map fun f => (shrLoansInVal f).count ℓ).sum := by
  rw [shrLoansInVal, collectInVal_variant, count_flatMap_eq_sum]

private theorem reaf_count_shrLoansInVal_array (ℓ : LLBC.Loan) (elemTy : SymTy) (fs : List SymVal) :
    (shrLoansInVal (.array elemTy fs)).count ℓ = (fs.map fun f => (shrLoansInVal f).count ℓ).sum := by
  rw [shrLoansInVal, collectInVal_array, count_flatMap_eq_sum]

private theorem reaf_count_shrLoansInVal_slice (ℓ : LLBC.Loan) (elemTy : SymTy) (fs : List SymVal) :
    (shrLoansInVal (.slice elemTy fs)).count ℓ = (fs.map fun f => (shrLoansInVal f).count ℓ).sum := by
  rw [shrLoansInVal, collectInVal_slice, count_flatMap_eq_sum]

private theorem reaf_count_allLoanDefs_eq (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.allLoanDefs.count ℓ =
      (Ω.locals.toList.map fun p => p.2.mutLoans.count ℓ).sum +
      (Ω.anons.toList.map fun p => (mutLoansInVal p.2).count ℓ).sum +
      (Ω.abs.map fun A => (mutLoansInAbs A).count ℓ).sum +
      ((Ω.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum +
       (Ω.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum +
       (if (Ω.getStaticLoan? ℓ).isSome then 1 else 0) +
       (Ω.abs.map fun A => (shrLoansInAbs A).count ℓ).sum) := by
  rw [SymState.count_allLoanDefs_eq]
  simp only [count_flatMap_eq_sum]

private theorem reaf_shrLoansInVal_list_pair_le {ℓ : LLBC.Loan} :
    ∀ (xs : List SymVal) (i j : Nat) (_hi : i < xs.length) (_hj : j < xs.length),
      i ≠ j → (shrLoansInVal xs[i]).count ℓ + (shrLoansInVal xs[j]).count ℓ ≤
        (xs.map fun f => (shrLoansInVal f).count ℓ).sum
  | [], _, _, hi, _, _ => by cases hi
  | _ :: _, 0, 0, _, _, hij => absurd rfl hij
  | _ :: xs, 0, j' + 1, _, hj, _ => by
    simp only [List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
    have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun f => (shrLoansInVal f).count ℓ)
      (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
    exact Nat.add_le_add_left h2 _
  | _ :: xs, i' + 1, 0, hi, _, _ => by
    simp only [List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
    have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun f => (shrLoansInVal f).count ℓ)
      (List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
    rw [Nat.add_comm]; exact Nat.add_le_add_left h1 _
  | _ :: xs, i' + 1, j' + 1, hi, hj, hij => by
    simp only [List.map_cons, List.sum_cons, List.getElem_cons_succ]
    have := @reaf_shrLoansInVal_list_pair_le ℓ xs i' j' (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj) (fun h => hij (congrArg Nat.succ h))
    exact Nat.le_trans this (Nat.le_add_left _ _)

private theorem reaf_shrLoansInVal_unique_snap {ℓ : LLBC.Loan} :
    ∀ (v : SymVal) (C₁ C₂ : SymValCtx) (s₁ s₂ : SymVal),
      (shrLoansInVal v).count ℓ ≤ 1 →
      SymValCtx.extract? C₁ v = some (.loanShr ℓ s₁) →
      SymValCtx.extract? C₂ v = some (.loanShr ℓ s₂) →
      s₁ = s₂ := by
  intro v
  induction v using SymVal.ind with
  | loanShr ℓ' inner ih =>
    intro C₁ C₂ s₁ s₂ hcnt h1 h2
    have hcnt' : (if ℓ' = ℓ then 1 else 0) + (shrLoansInVal inner).count ℓ ≤ 1 := by
      rw [reaf_shrLoansInVal_loanShr, List.count_cons] at hcnt
      by_cases h : ℓ' = ℓ
      · subst h; simp at hcnt ⊢; omega
      · simp [h, beq_false_of_ne h] at hcnt ⊢; omega
    cases C₁ with
    | hole =>
      simp only [SymValCtx.extract?, Option.some.injEq, SymVal.loanShr.injEq] at h1
      rcases h1 with ⟨rfl, h1r⟩
      cases C₂ with
      | hole =>
        simp only [SymValCtx.extract?, Option.some.injEq, SymVal.loanShr.injEq] at h2
        exact h1r.symm.trans h2.2
      | loanShr _ C₂' =>
        simp only [SymValCtx.extract?] at h2; split at h2 <;> try cases h2
        have hpos := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff _ inner).mpr (reaf_containsLoanShr_of_extract C₂' inner s₂ h2))
        simp at hcnt'; omega
      | _ => simp [SymValCtx.extract?] at h2
    | loanShr _ C₁' =>
      simp only [SymValCtx.extract?] at h1; split at h1 <;> try cases h1
      cases C₂ with
      | hole =>
        simp only [SymValCtx.extract?, Option.some.injEq, SymVal.loanShr.injEq] at h2
        rcases h2 with ⟨rfl, _⟩
        have hpos := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff _ inner).mpr (reaf_containsLoanShr_of_extract C₁' inner s₁ h1))
        simp at hcnt'; omega
      | loanShr _ C₂' =>
        simp only [SymValCtx.extract?] at h2; split at h2 <;> try cases h2
        exact ih C₁' C₂' s₁ s₂ (by omega) h1 h2
      | _ => simp [SymValCtx.extract?] at h2
    | _ => simp [SymValCtx.extract?] at h1
  | borrowMut _ inner ih =>
    intro C₁ C₂ s₁ s₂ hcnt h1 h2
    cases C₁ with
    | borrowMut _ C₁' =>
      simp only [SymValCtx.extract?] at h1; split at h1 <;> try cases h1
      cases C₂ with
      | borrowMut _ C₂' =>
        simp only [SymValCtx.extract?] at h2; split at h2 <;> try cases h2
        exact ih C₁' C₂' s₁ s₂ (by simpa [shrLoansInVal] using hcnt) h1 h2
      | _ => simp [SymValCtx.extract?] at h2
    | _ => simp [SymValCtx.extract?] at h1
  | box inner ih =>
    intro C₁ C₂ s₁ s₂ hcnt h1 h2
    cases C₁ with
    | box C₁' =>
      cases C₂ with
      | box C₂' =>
        exact ih C₁' C₂' s₁ s₂ (by simpa [shrLoansInVal] using hcnt) h1 h2
      | _ => simp [SymValCtx.extract?] at h2
    | _ => simp [SymValCtx.extract?] at h1
  | tuple fs ih =>
    intro C₁ C₂ s₁ s₂ hcnt h1 h2
    cases C₁ with
    | tuple pre₁ C₁' post₁ =>
      cases C₂ with
      | tuple pre₂ C₂' post₂ =>
        simp only [SymValCtx.extract?, Option.bind_eq_some_iff] at h1 h2
        rcases h1 with ⟨m₁, hm₁, hex₁⟩
        rcases h2 with ⟨m₂, hm₂, hex₂⟩
        rw [matchListAround?_eq_some_iff] at hm₁ hm₂
        have hlen_eq : pre₁.length = pre₂.length := by
          apply Classical.byContradiction
          intro hne
          have hpos1 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ m₁).mpr (reaf_containsLoanShr_of_extract C₁' m₁ s₁ hex₁))
          have hpos2 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ m₂).mpr (reaf_containsLoanShr_of_extract C₂' m₂ s₂ hex₂))
          have hlt1 : pre₁.length < fs.length := by rw [hm₁]; simp
          have hlt2 : pre₂.length < fs.length := by rw [hm₂]; simp
          have hle := @reaf_shrLoansInVal_list_pair_le ℓ fs pre₁.length pre₂.length hlt1 hlt2 hne
          have hget1 : fs[pre₁.length] = m₁ := by simp [hm₁]
          have hget2 : fs[pre₂.length] = m₂ := by simp [hm₂]
          rw [hget1, hget2] at hle
          rw [reaf_count_shrLoansInVal_tuple] at hcnt
          omega
        have hmid : m₁ = m₂ := by
          have hfst : fs[pre₁.length]? = some m₁ := by rw [hm₁]; simp
          have hsnd : fs[pre₁.length]? = some m₂ := by rw [hlen_eq, hm₂]; simp
          rw [hfst] at hsnd; exact Option.some.inj hsnd
        subst hmid
        have hmem_mid : m₁ ∈ fs := by rw [hm₁]; simp
        have hcnt_mid : (shrLoansInVal m₁).count ℓ ≤ 1 := by
          have h1' : (shrLoansInVal m₁).count ℓ ≤ (shrLoansInVal (.tuple fs)).count ℓ := by
            rw [reaf_count_shrLoansInVal_tuple]
            exact ProjCoverageWF.cntLe_sum_of_mem (f := fun f => (shrLoansInVal f).count ℓ) hmem_mid
          omega
        exact ih m₁ hmem_mid C₁' C₂' s₁ s₂ hcnt_mid hex₁ hex₂
      | _ => simp [SymValCtx.extract?] at h2
    | _ => simp [SymValCtx.extract?] at h1
  | variant tyId₀ vid₀ disc₀ fs ih =>
    intro C₁ C₂ s₁ s₂ hcnt h1 h2
    cases C₁ with
    | variant _ _ _ pre₁ C₁' post₁ =>
      simp only [SymValCtx.extract?] at h1; split at h1 <;> try cases h1
      cases C₂ with
      | variant _ _ _ pre₂ C₂' post₂ =>
        simp only [SymValCtx.extract?] at h2; split at h2 <;> try cases h2
        simp only [Option.bind_eq_some_iff] at h1 h2
        rcases h1 with ⟨m₁, hm₁, hex₁⟩
        rcases h2 with ⟨m₂, hm₂, hex₂⟩
        rw [matchListAround?_eq_some_iff] at hm₁ hm₂
        have hlen_eq : pre₁.length = pre₂.length := by
          apply Classical.byContradiction
          intro hne
          have hpos1 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ m₁).mpr (reaf_containsLoanShr_of_extract C₁' m₁ s₁ hex₁))
          have hpos2 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ m₂).mpr (reaf_containsLoanShr_of_extract C₂' m₂ s₂ hex₂))
          have hlt1 : pre₁.length < fs.length := by rw [hm₁]; simp
          have hlt2 : pre₂.length < fs.length := by rw [hm₂]; simp
          have hle := @reaf_shrLoansInVal_list_pair_le ℓ fs pre₁.length pre₂.length hlt1 hlt2 hne
          have hget1 : fs[pre₁.length] = m₁ := by simp [hm₁]
          have hget2 : fs[pre₂.length] = m₂ := by simp [hm₂]
          rw [hget1, hget2] at hle
          rw [reaf_count_shrLoansInVal_variant] at hcnt; omega
        have hmid : m₁ = m₂ := by
          have hfst : fs[pre₁.length]? = some m₁ := by rw [hm₁]; simp
          have hsnd : fs[pre₁.length]? = some m₂ := by rw [hlen_eq, hm₂]; simp
          rw [hfst] at hsnd; exact Option.some.inj hsnd
        subst hmid
        have hmem_mid : m₁ ∈ fs := by rw [hm₁]; simp
        have hcnt_mid : (shrLoansInVal m₁).count ℓ ≤ 1 := by
          have h1' : (shrLoansInVal m₁).count ℓ ≤ (shrLoansInVal (.variant tyId₀ vid₀ disc₀ fs)).count ℓ := by
            rw [reaf_count_shrLoansInVal_variant]
            exact ProjCoverageWF.cntLe_sum_of_mem (f := fun f => (shrLoansInVal f).count ℓ) hmem_mid
          omega
        exact ih m₁ hmem_mid C₁' C₂' s₁ s₂ hcnt_mid hex₁ hex₂
      | _ => simp [SymValCtx.extract?] at h2
    | _ => simp [SymValCtx.extract?] at h1
  | array elemTy₀ fs ih =>
    intro C₁ C₂ s₁ s₂ hcnt h1 h2
    cases C₁ with
    | array _ pre₁ C₁' post₁ =>
      simp only [SymValCtx.extract?] at h1; split at h1 <;> try cases h1
      cases C₂ with
      | array _ pre₂ C₂' post₂ =>
        simp only [SymValCtx.extract?] at h2; split at h2 <;> try cases h2
        simp only [Option.bind_eq_some_iff] at h1 h2
        rcases h1 with ⟨m₁, hm₁, hex₁⟩
        rcases h2 with ⟨m₂, hm₂, hex₂⟩
        rw [matchListAround?_eq_some_iff] at hm₁ hm₂
        have hlen_eq : pre₁.length = pre₂.length := by
          apply Classical.byContradiction
          intro hne
          have hpos1 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ m₁).mpr (reaf_containsLoanShr_of_extract C₁' m₁ s₁ hex₁))
          have hpos2 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ m₂).mpr (reaf_containsLoanShr_of_extract C₂' m₂ s₂ hex₂))
          have hlt1 : pre₁.length < fs.length := by rw [hm₁]; simp
          have hlt2 : pre₂.length < fs.length := by rw [hm₂]; simp
          have hle := @reaf_shrLoansInVal_list_pair_le ℓ fs pre₁.length pre₂.length hlt1 hlt2 hne
          have hget1 : fs[pre₁.length] = m₁ := by simp [hm₁]
          have hget2 : fs[pre₂.length] = m₂ := by simp [hm₂]
          rw [hget1, hget2] at hle
          rw [reaf_count_shrLoansInVal_array] at hcnt; omega
        have hmid : m₁ = m₂ := by
          have hfst : fs[pre₁.length]? = some m₁ := by rw [hm₁]; simp
          have hsnd : fs[pre₁.length]? = some m₂ := by rw [hlen_eq, hm₂]; simp
          rw [hfst] at hsnd; exact Option.some.inj hsnd
        subst hmid
        have hmem_mid : m₁ ∈ fs := by rw [hm₁]; simp
        have hcnt_mid : (shrLoansInVal m₁).count ℓ ≤ 1 := by
          have h1' : (shrLoansInVal m₁).count ℓ ≤ (shrLoansInVal (.array elemTy₀ fs)).count ℓ := by
            rw [reaf_count_shrLoansInVal_array]
            exact ProjCoverageWF.cntLe_sum_of_mem (f := fun f => (shrLoansInVal f).count ℓ) hmem_mid
          omega
        exact ih m₁ hmem_mid C₁' C₂' s₁ s₂ hcnt_mid hex₁ hex₂
      | _ => simp [SymValCtx.extract?] at h2
    | _ => simp [SymValCtx.extract?] at h1
  | slice elemTy₀ fs ih =>
    intro C₁ C₂ s₁ s₂ hcnt h1 h2
    cases C₁ with
    | slice _ pre₁ C₁' post₁ =>
      simp only [SymValCtx.extract?] at h1; split at h1 <;> try cases h1
      cases C₂ with
      | slice _ pre₂ C₂' post₂ =>
        simp only [SymValCtx.extract?] at h2; split at h2 <;> try cases h2
        simp only [Option.bind_eq_some_iff] at h1 h2
        rcases h1 with ⟨m₁, hm₁, hex₁⟩
        rcases h2 with ⟨m₂, hm₂, hex₂⟩
        rw [matchListAround?_eq_some_iff] at hm₁ hm₂
        have hlen_eq : pre₁.length = pre₂.length := by
          apply Classical.byContradiction
          intro hne
          have hpos1 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ m₁).mpr (reaf_containsLoanShr_of_extract C₁' m₁ s₁ hex₁))
          have hpos2 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ m₂).mpr (reaf_containsLoanShr_of_extract C₂' m₂ s₂ hex₂))
          have hlt1 : pre₁.length < fs.length := by rw [hm₁]; simp
          have hlt2 : pre₂.length < fs.length := by rw [hm₂]; simp
          have hle := @reaf_shrLoansInVal_list_pair_le ℓ fs pre₁.length pre₂.length hlt1 hlt2 hne
          have hget1 : fs[pre₁.length] = m₁ := by simp [hm₁]
          have hget2 : fs[pre₂.length] = m₂ := by simp [hm₂]
          rw [hget1, hget2] at hle
          rw [reaf_count_shrLoansInVal_slice] at hcnt; omega
        have hmid : m₁ = m₂ := by
          have hfst : fs[pre₁.length]? = some m₁ := by rw [hm₁]; simp
          have hsnd : fs[pre₁.length]? = some m₂ := by rw [hlen_eq, hm₂]; simp
          rw [hfst] at hsnd; exact Option.some.inj hsnd
        subst hmid
        have hmem_mid : m₁ ∈ fs := by rw [hm₁]; simp
        have hcnt_mid : (shrLoansInVal m₁).count ℓ ≤ 1 := by
          have h1' : (shrLoansInVal m₁).count ℓ ≤ (shrLoansInVal (.slice elemTy₀ fs)).count ℓ := by
            rw [reaf_count_shrLoansInVal_slice]
            exact ProjCoverageWF.cntLe_sum_of_mem (f := fun f => (shrLoansInVal f).count ℓ) hmem_mid
          omega
        exact ih m₁ hmem_mid C₁' C₂' s₁ s₂ hcnt_mid hex₁ hex₂
      | _ => simp [SymValCtx.extract?] at h2
    | _ => simp [SymValCtx.extract?] at h1
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro C₁ _ _ _ _ h1 _; cases C₁ <;> simp [SymValCtx.extract?] at h1

private theorem reaf_count_shrLoans_local_le {Ω : SymState} {x : LocalId} {v : SymVal} (ℓ : LLBC.Loan)
    (hm : (x, LocalSlot.live v) ∈ Ω.locals.toList) :
    (shrLoansInVal v).count ℓ ≤ (Ω.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum :=
  ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) hm

private theorem reaf_count_shrLoans_local_two {Ω : SymState} {x₁ x₂ : LocalId} {v₁ v₂ : SymVal} (ℓ : LLBC.Loan)
    (h1 : (x₁, LocalSlot.live v₁) ∈ Ω.locals.toList)
    (h2 : (x₂, LocalSlot.live v₂) ∈ Ω.locals.toList) (hne : x₁ ≠ x₂) :
    (shrLoansInVal v₁).count ℓ + (shrLoansInVal v₂).count ℓ ≤
      (Ω.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum :=
  ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ)
    h1 h2 (fun h => hne (Prod.mk.inj h).1)

private theorem reaf_count_shrLoans_anon_le {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal} (ℓ : LLBC.Loan)
    (hm : (u, v) ∈ Ω.anons.toList) :
    (shrLoansInVal v).count ℓ ≤ (Ω.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum :=
  ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) hm

private theorem reaf_count_shrLoans_anon_two {Ω : SymState} {u₁ u₂ : LLBC.Unnamed} {v₁ v₂ : SymVal} (ℓ : LLBC.Loan)
    (h1 : (u₁, v₁) ∈ Ω.anons.toList) (h2 : (u₂, v₂) ∈ Ω.anons.toList) (hne : u₁ ≠ u₂) :
    (shrLoansInVal v₁).count ℓ + (shrLoansInVal v₂).count ℓ ≤
      (Ω.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum :=
  ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ)
    h1 h2 (fun h => hne (Prod.mk.inj h).1)

private theorem reaf_count_shrLoans_abs_entry_le {A : RegionAbs} {e : AbsProjEntry} (ℓ : LLBC.Loan)
    (he : e ∈ A.entries) :
    (shrLoansInAbsEntry e).count ℓ ≤ (shrLoansInAbs A).count ℓ := by
  rw [shrLoansInAbs, count_flatMap_eq_sum]
  exact ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he

private theorem reaf_read?_unique_loanShr_snap {Ω : SymState} (huniq : Ω.UniqueLoanDefs)
    {ℓ : LLBC.Loan} {t₁ t₂ : SymReadTarget} {s₁ s₂ : SymVal}
    (ht₁ : t₁.isHoleTarget = true) (hr₁ : t₁.read? Ω = some (.loanShr ℓ s₁))
    (ht₂ : t₂.isHoleTarget = true) (hr₂ : t₂.read? Ω = some (.loanShr ℓ s₂)) :
    s₁ = s₂ := by
  have hroot : ∀ (t : SymReadTarget) (s : SymVal), t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ s) →
      ∃ (tag : Sum LocalId (Sum LLBC.Unnamed AbsProjEntry)) (v : SymVal) (C : SymValCtx),
        (match tag with
         | .inl x => Ω.getLocal? x = some (.live v)
         | .inr (.inl u) => Ω.getAnon? u = some v
         | .inr (.inr e) => ∃ A ∈ Ω.abs, e ∈ A.entries ∧ e.val? = some v) ∧
        SymValCtx.extract? C v = some (.loanShr ℓ s) := by
    intro t s ht hr
    cases t with
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
    | symHole h =>
      cases h with
      | localHole x C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr
        cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
        rename_i slot; cases slot <;> simp only at hr <;> try contradiction
        rename_i v; exact ⟨.inl x, v, C, hx, hr⟩
      | anonHole u C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr
        cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
        rename_i v; exact ⟨.inr (.inl u), v, C, hu, hr⟩
    | absHole aid idx C =>
      simp only [SymReadTarget.read?] at hr
      cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
      rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
      rename_i e; simp only [Option.bind_eq_some_iff] at hr
      rcases hr with ⟨v, hv, hex⟩
      exact ⟨.inr (.inr e), v, C, ⟨A, dagEnd_findAbs?_mem hfa, List.mem_of_getElem? he, hv⟩, hex⟩
  obtain ⟨tag₁, v₁, C₁, hm₁, hex₁⟩ := hroot t₁ s₁ ht₁ hr₁
  obtain ⟨tag₂, v₂, C₂, hm₂, hex₂⟩ := hroot t₂ s₂ ht₂ hr₂
  have hc_pos : ∀ v C s, SymValCtx.extract? C v = some (.loanShr ℓ s) → 1 ≤ (shrLoansInVal v).count ℓ :=
    fun v C s hex => List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (reaf_containsLoanShr_of_extract C v s hex))
  have hall_le := reaf_count_allLoanDefs_eq Ω ℓ
  have huniq_le := (nodup_iff_count_le_one Ω.allLoanDefs).mp huniq ℓ
  rw [hall_le] at huniq_le
  have hc1 := hc_pos v₁ C₁ s₁ hex₁
  have hc2 := hc_pos v₂ C₂ s₂ hex₂
  have hmem_abs : ∀ {A e v}, A ∈ Ω.abs → e ∈ A.entries → e.val? = some v →
      (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := fun {A e v} _ _ hv => by
    cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> (simp [shrLoansInAbsEntry]; try omega)
  rcases tag₁ with x₁ | u₁ | e₁ <;> rcases tag₂ with x₂ | u₂ | e₂
  · have hm₁' := (Ω.getLocal?_eq_some_iff_mem_toList x₁ _).mp hm₁
    have hm₂' := (Ω.getLocal?_eq_some_iff_mem_toList x₂ _).mp hm₂
    by_cases heq : x₁ = x₂
    · subst heq; dsimp only at hm₁ hm₂; rw [hm₁] at hm₂; cases hm₂
      have hle : (shrLoansInVal v₁).count ℓ ≤ 1 := by
        have := reaf_count_shrLoans_local_le ℓ hm₁'; omega
      exact reaf_shrLoansInVal_unique_snap v₁ C₁ C₂ s₁ s₂ hle hex₁ hex₂
    · have htwo := reaf_count_shrLoans_local_two ℓ hm₁' hm₂' heq; omega
  · have h1 := reaf_count_shrLoans_local_le ℓ ((Ω.getLocal?_eq_some_iff_mem_toList x₁ _).mp hm₁)
    have h2 := reaf_count_shrLoans_anon_le ℓ ((Ω.getAnon?_eq_some_iff_mem_toList u₂ _).mp hm₂)
    omega
  · rcases hm₂ with ⟨A₂, hA₂, he₂, hv₂⟩
    have h1 := reaf_count_shrLoans_local_le ℓ ((Ω.getLocal?_eq_some_iff_mem_toList x₁ _).mp hm₁)
    have ha := ProjCoverageWF.cntLe_sum_of_mem (f := fun A => (shrLoansInAbs A).count ℓ) hA₂
    have he := reaf_count_shrLoans_abs_entry_le ℓ he₂
    have hm2 := hmem_abs hA₂ he₂ hv₂
    omega
  · have h1 := reaf_count_shrLoans_anon_le ℓ ((Ω.getAnon?_eq_some_iff_mem_toList u₁ _).mp hm₁)
    have h2 := reaf_count_shrLoans_local_le ℓ ((Ω.getLocal?_eq_some_iff_mem_toList x₂ _).mp hm₂)
    omega
  · have hm₁' := (Ω.getAnon?_eq_some_iff_mem_toList u₁ _).mp hm₁
    have hm₂' := (Ω.getAnon?_eq_some_iff_mem_toList u₂ _).mp hm₂
    by_cases heq : u₁ = u₂
    · subst heq; dsimp only at hm₁ hm₂; rw [hm₁] at hm₂; cases hm₂
      have hle : (shrLoansInVal v₁).count ℓ ≤ 1 := by
        have := reaf_count_shrLoans_anon_le ℓ hm₁'; omega
      exact reaf_shrLoansInVal_unique_snap v₁ C₁ C₂ s₁ s₂ hle hex₁ hex₂
    · have htwo := reaf_count_shrLoans_anon_two ℓ hm₁' hm₂' heq; omega
  · rcases hm₂ with ⟨A₂, hA₂, he₂, hv₂⟩
    have h1 := reaf_count_shrLoans_anon_le ℓ ((Ω.getAnon?_eq_some_iff_mem_toList u₁ _).mp hm₁)
    have ha := ProjCoverageWF.cntLe_sum_of_mem (f := fun A => (shrLoansInAbs A).count ℓ) hA₂
    have he := reaf_count_shrLoans_abs_entry_le ℓ he₂
    have hm2 := hmem_abs hA₂ he₂ hv₂
    omega
  · rcases hm₁ with ⟨A₁, hA₁, he₁, hv₁⟩
    have h2 := reaf_count_shrLoans_local_le ℓ ((Ω.getLocal?_eq_some_iff_mem_toList x₂ _).mp hm₂)
    have ha := ProjCoverageWF.cntLe_sum_of_mem (f := fun A => (shrLoansInAbs A).count ℓ) hA₁
    have he := reaf_count_shrLoans_abs_entry_le ℓ he₁
    have hm1 := hmem_abs hA₁ he₁ hv₁
    omega
  · rcases hm₁ with ⟨A₁, hA₁, he₁, hv₁⟩
    have h2 := reaf_count_shrLoans_anon_le ℓ ((Ω.getAnon?_eq_some_iff_mem_toList u₂ _).mp hm₂)
    have ha := ProjCoverageWF.cntLe_sum_of_mem (f := fun A => (shrLoansInAbs A).count ℓ) hA₁
    have he := reaf_count_shrLoans_abs_entry_le ℓ he₁
    have hm1 := hmem_abs hA₁ he₁ hv₁
    omega
  · rcases hm₁ with ⟨A₁, hA₁, he₁, hv₁⟩
    rcases hm₂ with ⟨A₂, hA₂, he₂, hv₂⟩
    have ha1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun A => (shrLoansInAbs A).count ℓ) hA₁
    have he1 := reaf_count_shrLoans_abs_entry_le ℓ he₁
    have hm1 := hmem_abs hA₁ he₁ hv₁
    by_cases hAeq : A₁ = A₂
    · subst hAeq
      by_cases heeq : e₁ = e₂
      · subst heeq; rw [hv₁] at hv₂; cases hv₂
        have hle : (shrLoansInVal v₁).count ℓ ≤ 1 := by omega
        exact reaf_shrLoansInVal_unique_snap v₁ C₁ C₂ s₁ s₂ hle hex₁ hex₂
      · have he1' := ProjCoverageWF.cntLe_sum_of_mem (f := fun e => (shrLoansInAbsEntry e).count ℓ) he₁
        have htwo := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun e => (shrLoansInAbsEntry e).count ℓ)
          he₁ he₂ heeq
        have hm2 := hmem_abs hA₁ he₂ hv₂
        have ha1_eq : (shrLoansInAbs A₁).count ℓ = (A₁.entries.map fun e => (shrLoansInAbsEntry e).count ℓ).sum := by
          rw [shrLoansInAbs, count_flatMap_eq_sum]
        omega
    · have htwo := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun A => (shrLoansInAbs A).count ℓ)
        hA₁ hA₂ hAeq
      have he2 := reaf_count_shrLoans_abs_entry_le ℓ he₂
      have hm2 := hmem_abs hA₂ he₂ hv₂
      omega

private theorem reaf_findLoanShr?_isSome_of_has {Ω : SymState} {ℓ : LLBC.Loan} {snap : SymVal}
    (hhas : (∃ x v C, Ω.getLocal? x = some (.live v) ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap)) ∨
            (∃ u v C, Ω.getAnon? u = some v ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap)) ∨
            (∃ B ∈ Ω.abs, Ω.findAbs? B.id = some B ∧
              ∃ e ∈ B.entries, ∃ v C, e.val? = some v ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap))) :
    ∃ t', findLoanShr? Ω ℓ = some t' := by
  unfold findLoanShr?
  split
  · rename_i t₁ _; exact ⟨t₁, rfl⟩
  · split
    · rename_i t₂ _; exact ⟨t₂, rfl⟩
    · split
      · rename_i t₃ _; exact ⟨t₃, rfl⟩
      · rename_i heq₁ heq₂ heq₃
        exfalso
        rcases hhas with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, hfa, e, he, v, C, hv, hex⟩
        · have hmem := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx
          have hf := List.findSome?_eq_none_iff.mp ‹_› (x, LocalSlot.live v) hmem
          have hs := reaf_findLoanShrInVal_complete ℓ v ⟨C, snap, hex⟩
          dsimp only at hf; rw [hx] at hf; simp [Option.map_eq_none_iff] at hf; rw [hf] at hs; cases hs
        · have hmem := (Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu
          have hf := List.findSome?_eq_none_iff.mp ‹_› (u, v) hmem
          have hs := reaf_findLoanShrInVal_complete ℓ v ⟨C, snap, hex⟩
          dsimp only at hf; rw [hu] at hf; simp [Option.map_eq_none_iff] at hf; rw [hf] at hs; cases hs
        · have hf := List.findSome?_eq_none_iff.mp heq₃ B hB
          rw [hfa] at hf; simp only [Option.map_eq_none_iff] at hf
          obtain ⟨C_f, hC_f⟩ := Option.isSome_iff_exists.mp (reaf_findLoanShrInVal_complete ℓ v ⟨C, snap, hex⟩)
          generalize B.entries = es at he hf
          revert hf
          generalize (0 : Nat) = idx₀
          intro hf
          induction es generalizing idx₀ with
          | nil => cases he
          | cons e' rest ih =>
            conv at hf => lhs; whnf
            rcases List.mem_cons.mp he with rfl | htl
            · rw [hv, Option.bind_some, hC_f] at hf; cases hf
            · cases hev : e'.val? with
              | none =>
                simp only [hev, Option.bind_none] at hf
                exact ih htl (idx₀ + 1) hf
              | some v' =>
                simp only [hev, Option.bind_some] at hf
                cases hfv : findLoanShrInVal? ℓ v' with
                | none => simp only [hfv] at hf; exact ih htl (idx₀ + 1) hf
                | some _ => simp only [hfv] at hf; cases hf

private theorem reaf_findLoanShr_of_has {Ω : SymState} (hwf : PartialStateWF krate Ω)
    {ℓ : LLBC.Loan} {snap : SymVal}
    (hhas :
      (∃ x v C, Ω.getLocal? x = some (.live v) ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap)) ∨
      (∃ u v C, Ω.getAnon? u = some v ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap)) ∨
      (∃ B ∈ Ω.abs, Ω.findAbs? B.id = some B ∧
        ∃ e ∈ B.entries, ∃ v C, e.val? = some v ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap))) :
    ∃ t' : SymReadTarget,
      findLoanShr? Ω ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω = some (.loanShr ℓ snap) := by
  obtain ⟨t', ht'⟩ := reaf_findLoanShr?_isSome_of_has hhas
  have hsound := findLoanShr?_sound ht'
  have hstatic_none : Ω.getStaticLoan? ℓ = none := by
    cases hst : Ω.getStaticLoan? ℓ with
    | none => rfl
    | some staticTy =>
      exfalso
      rcases hhas with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, _, e, he, v, C, hv, hex⟩
      · have hall := reaf_count_allLoanDefs_eq Ω ℓ
        have huniq_le := (nodup_iff_count_le_one Ω.allLoanDefs).mp hwf.uniqueLoanDefs ℓ
        rw [hall] at huniq_le
        have hm := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx
        have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (reaf_containsLoanShr_of_extract C v snap hex))
        have hle := reaf_count_shrLoans_local_le ℓ hm
        simp [hst] at huniq_le; omega
      · have hall := reaf_count_allLoanDefs_eq Ω ℓ
        have huniq_le := (nodup_iff_count_le_one Ω.allLoanDefs).mp hwf.uniqueLoanDefs ℓ
        rw [hall] at huniq_le
        have hm := (Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu
        have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (reaf_containsLoanShr_of_extract C v snap hex))
        have hle := reaf_count_shrLoans_anon_le ℓ hm
        simp [hst] at huniq_le; omega
      · have hall := reaf_count_allLoanDefs_eq Ω ℓ
        have huniq_le := (nodup_iff_count_le_one Ω.allLoanDefs).mp hwf.uniqueLoanDefs ℓ
        rw [hall] at huniq_le
        have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (reaf_containsLoanShr_of_extract C v snap hex))
        have ha := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB
        have he1 := reaf_count_shrLoans_abs_entry_le ℓ he
        have hle : (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := by
          cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> (simp [shrLoansInAbsEntry]; try omega)
        simp [hst] at huniq_le; omega
  rcases hsound with ⟨ht'_hole, snap', hr'_snap⟩ | ⟨_, hst', _⟩
  · have hsnap_eq : snap' = snap := by
      rcases hhas with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, _, hfa, e, he, v, C, hv, hex⟩
      · exact reaf_read?_unique_loanShr_snap hwf.uniqueLoanDefs ht'_hole hr'_snap
          (t₂ := .symHole (.localHole x C)) rfl (by simp [SymReadTarget.read?, SymHole.read?, hx, hex])
      · exact reaf_read?_unique_loanShr_snap hwf.uniqueLoanDefs ht'_hole hr'_snap
          (t₂ := .symHole (.anonHole u C)) rfl (by simp [SymReadTarget.read?, SymHole.read?, hu, hex])
      · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
        exact reaf_read?_unique_loanShr_snap hwf.uniqueLoanDefs ht'_hole hr'_snap
          (t₂ := .absHole B.id k C) rfl (by simp [SymReadTarget.read?, hfa, hk, hv, hex])
    subst hsnap_eq
    exact ⟨t', ht', ht'_hole, hr'_snap⟩
  · rw [hst'] at hstatic_none; cases hstatic_none

theorem reaf_findLoanShr_pres {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hwf : PartialStateWF krate Ω) (hwf' : PartialStateWF krate Ω')
    (hA : Ω.findAbs? aid = some A) (hnl : ∀ e ∈ A.entries, e.isActiveLoan = false)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hread : t.read? Ω = some (.loanShr ℓ snap)) :
    ∃ t' : SymReadTarget,
      findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap) := by
  have ⟨hloc, hstat, han_pres, _, _, hcl_es, _, _, hid_map, habs_rel, _⟩ := reaf_release_spec hrel
  refine reaf_findLoanShr_of_has hwf' ?_
  cases t with
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
  | symHole h =>
    cases h with
    | localHole x C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hread
      cases hx : Ω.getLocal? x <;> simp only [hx] at hread <;> try contradiction
      rename_i s; cases s <;> simp only at hread <;> try contradiction
      rename_i v
      exact Or.inl ⟨x, v, C, by rw [SymState.getLocal?, hloc]; exact hx, hread⟩
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hread
      cases hu : Ω.getAnon? u <;> simp only [hu] at hread <;> try contradiction
      rename_i v
      exact Or.inr (Or.inl ⟨u, v, C, han_pres u v hu, hread⟩)
  | absHole aid₀ idx C =>
    simp only [SymReadTarget.read?] at hread
    cases hfa : Ω.findAbs? aid₀ <;> simp only [hfa] at hread <;> try contradiction
    rename_i A₀; cases he : A₀.entries[idx]? <;> simp only [he] at hread <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hread
    rcases hread with ⟨v, hv, hex⟩
    have hA₀_mem := dagEnd_findAbs?_mem hfa
    have he_mem : e ∈ A₀.entries := List.mem_of_getElem? he
    have hne_aid : A₀.id ≠ aid := fun heq => by
      have hEq := hwf.abs_eq_of_findAbs? hA hA₀_mem heq
      subst hEq
      cases e with
      | loanShr _ _ => exact absurd (hnl _ he_mem) (by simp [AbsProjEntry.isActiveLoan])
      | borrowMut ℓ' v_b =>
        simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
        have hcl := (hcl_es ℓ' v_b he_mem).1
        have hc_ls := reaf_containsLoanShr_of_extract C (.borrowMut ℓ' v_b) snap hex
        rw [reaf_containsLoanShr_false_of_hasLoans_false (by simp [SymVal.hasLoans, hcl]) ℓ] at hc_ls
        cases hc_ls
      | _ => simp [AbsProjEntry.val?] at hv
    have hA₀_rem : A₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hA₀_mem, bne_iff_ne.mpr hne_aid⟩
    obtain ⟨B, hB, hid_b⟩ : ∃ B ∈ Ω'.abs, B.id = A₀.id := by
      have hm : A₀.id ∈ Ω'.abs.map RegionAbs.id := by
        rw [hid_map]; exact List.mem_map_of_mem hA₀_rem
      rw [List.mem_map] at hm; rcases hm with ⟨B, hB, hid⟩; exact ⟨B, hB, hid⟩
    obtain ⟨B₀, hB₀, hid₀, _, _, _, _, _, hls₀, hbm₀⟩ := habs_rel B hB
    have hnd_rem : ((Ω.removeAbs aid).abs.map RegionAbs.id).Nodup :=
      (List.nodup_cons.mp ((cntPerm_cons_removeAbs_of_findAbs? hA (hwf.uniqueAbsAt aid)).map RegionAbs.id |>.nodup_iff.mp hwf.allUniqueAbs)).2
    have hB₀_eq : B₀ = A₀ := dagEnd_abs_eq_of_id_eq hnd_rem hB₀ hA₀_rem (hid₀.symm.trans hid_b)
    subst hB₀_eq
    have hfind_B : Ω'.findAbs? B.id = some B := by
      have hnd' := hwf'.allUniqueAbs
      dsimp only [SymState.findAbs?]
      generalize hxs : Ω'.abs = xs
      have hB' : B ∈ xs := hxs ▸ hB
      have hnd_xs : (xs.map RegionAbs.id).Nodup := hxs ▸ hnd'
      clear hxs hnd' hB
      induction xs with
      | nil => cases hB'
      | cons X Xs ih =>
        rw [List.map_cons, List.nodup_cons] at hnd_xs
        rw [List.find?_cons]
        rcases List.mem_cons.mp hB' with rfl | htl
        · simp
        · have hne : (X.id == B.id) = false := beq_false_of_ne fun h => hnd_xs.1 (h ▸ List.mem_map_of_mem htl)
          simp [hne, ih htl hnd_xs.2]
    refine Or.inr (Or.inr ⟨B, hB, hfind_B, e, ?_, v, C, hv, hex⟩)
    cases e with
    | loanShr ℓ₁ snap₁ => exact (hls₀ ℓ₁ snap₁).mpr he_mem
    | borrowMut ℓ₁ v₁ => exact (hbm₀ ℓ₁ v₁).mpr he_mem
    | _ => simp [AbsProjEntry.val?] at hv

theorem reaf_findLoanShr_pres_withGhostStaticLoans {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (hwf : PartialStateWF krate Ω) (hwf' : PartialStateWF krate Ω')
    (hA : Ω.findAbs? aid = some A) (hnl : ∀ e ∈ A.entries, e.isActiveLoan = false)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}
    (ht : t.isHoleTarget = true)
    (hread : t.read? (Ω.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap)) :
    ∃ t' : SymReadTarget,
      findLoanShr? (Ω'.withGhostStaticLoans extShrLoans) ℓ = some t' ∧
      t'.isHoleTarget = true ∧
      t'.read? (Ω'.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap) := by
  have hread₀ : t.read? Ω = some (.loanShr ℓ snap) :=
    (SymState.withGhostStaticLoans_readTarget_read? Ω extShrLoans ht).symm.trans hread
  obtain ⟨t', hf', ht', hr'⟩ := reaf_findLoanShr_pres hwf hwf' hA hnl hrel ht hread₀
  exact ⟨t', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' extShrLoans ℓ ht').mpr hf',
    ht', (SymState.withGhostStaticLoans_readTarget_read? Ω' extShrLoans ht').trans hr'⟩

theorem reaf_findLoanShr_rev {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hwf : PartialStateWF krate Ω)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    {ℓ : LLBC.Loan} {t' : SymReadTarget} {snap : SymVal}
    (ht' : t'.isHoleTarget = true) (hread' : t'.read? Ω' = some (.loanShr ℓ snap)) :
    ∃ t₀ : SymReadTarget,
      findLoanShr? Ω ℓ = some t₀ ∧ t₀.isHoleTarget = true ∧ t₀.read? Ω = some (.loanShr ℓ snap) := by
  have ⟨hloc, _, _, _, _, _, _, _, _, habs_rel, newAnons, _, _, hperm_na, _⟩ := reaf_release_spec hrel
  dsimp only [SymState.removeAbs] at hloc habs_rel hperm_na
  refine reaf_findLoanShr_of_has hwf ?_
  cases t' with
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht'
  | symHole h =>
    cases h with
    | localHole x C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hread'
      cases hx : Ω'.getLocal? x <;> simp only [hx] at hread' <;> try contradiction
      rename_i s; cases s <;> simp only at hread' <;> try contradiction
      rename_i v
      exact Or.inl ⟨x, v, C, by simpa [SymState.getLocal?, hloc] using hx, hread'⟩
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hread'
      cases hu : Ω'.getAnon? u <;> simp only [hu] at hread' <;> try contradiction
      rename_i v
      rcases List.mem_append.mp (hperm_na.subset ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)) with hna | hold
      · rw [List.mem_map] at hna; rcases hna with ⟨⟨_, k₀⟩, _, heq⟩; cases heq
        exfalso
        cases k₀ with
        | borShr _ _ => cases C <;> simp [ReafAnonKind.val, SymValCtx.extract?] at hread'
        | borMut _ _ _ =>
          cases C with
          | hole => simp [ReafAnonKind.val, SymValCtx.extract?] at hread'
          | borrowMut _ C' =>
            simp only [ReafAnonKind.val, SymValCtx.extract?] at hread'; split at hread' <;> try cases hread'
            cases C' <;> simp [SymValCtx.extract?] at hread'
          | _ => simp [ReafAnonKind.val, SymValCtx.extract?] at hread'
      · exact Or.inr (Or.inl ⟨u, v, C, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hold, hread'⟩)
  | absHole aid₀ idx C =>
    simp only [SymReadTarget.read?] at hread'
    cases hfa : Ω'.findAbs? aid₀ <;> simp only [hfa] at hread' <;> try contradiction
    rename_i B; cases he : B.entries[idx]? <;> simp only [he] at hread' <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hread'
    rcases hread' with ⟨v, hv, hex⟩
    have hB_mem := dagEnd_findAbs?_mem hfa
    have he_mem : e ∈ B.entries := List.mem_of_getElem? he
    obtain ⟨B₀, hB₀, _, _, _, _, hsub, _⟩ := habs_rel B hB_mem
    have hB₀_mem := (List.mem_filter.mp hB₀).1
    have hfind_B₀ : Ω.findAbs? B₀.id = some B₀ := by
      have hnd := hwf.allUniqueAbs
      dsimp only [SymState.findAbs?]; generalize hxs : Ω.abs = xs
      have hB' : B₀ ∈ xs := hxs ▸ hB₀_mem; have hnd_xs : (xs.map RegionAbs.id).Nodup := hxs ▸ hnd
      clear hxs hnd hB₀_mem
      induction xs with | nil => cases hB' | cons X Xs ih =>
        rw [List.map_cons, List.nodup_cons] at hnd_xs; rw [List.find?_cons]
        rcases List.mem_cons.mp hB' with rfl | htl
        · simp
        · have hne : (X.id == B₀.id) = false := beq_false_of_ne fun h => hnd_xs.1 (h ▸ List.mem_map_of_mem htl)
          simp [hne, ih htl hnd_xs.2]
    exact Or.inr (Or.inr ⟨B₀, hB₀_mem, hfind_B₀, e, hsub e he_mem, v, C, hv, hex⟩)

theorem reaf_findLoanShr_rev_withGhostStaticLoans {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (hwf : PartialStateWF krate Ω)
    (hrel : ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω')
    {ℓ : LLBC.Loan} {t' : SymReadTarget} {snap : SymVal}
    (ht' : t'.isHoleTarget = true)
    (hread' : t'.read? (Ω'.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap)) :
    ∃ t₀ : SymReadTarget,
      findLoanShr? (Ω.withGhostStaticLoans extShrLoans) ℓ = some t₀ ∧
      t₀.isHoleTarget = true ∧
      t₀.read? (Ω.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ snap) := by
  have hread₀ : t'.read? Ω' = some (.loanShr ℓ snap) :=
    (SymState.withGhostStaticLoans_readTarget_read? Ω' extShrLoans ht').symm.trans hread'
  obtain ⟨t₀, hf₀, ht₀, hr₀⟩ := reaf_findLoanShr_rev hwf hrel ht' hread₀
  exact ⟨t₀, (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω extShrLoans ℓ ht₀).mpr hf₀,
    ht₀, (SymState.withGhostStaticLoans_readTarget_read? Ω extShrLoans ht₀).trans hr₀⟩

mutual
  private theorem reaf_evalSymVal_pres {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hstat_Ω : Ω'.staticLoans = Ω.staticLoans)
      (hstat_Γ : Γ₂.stat = Γ₁.stat)
      (hfind_pres : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal},
        t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
      (hsn_clean : ∀ snap : SymVal, (∃ (ℓ : LLBC.Loan) (t : SymReadTarget),
          t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
        ∀ σ τ, snap.containsSym σ = true → Γ₂ σ τ = Γ₁ σ τ) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ₁ v τ a →
        (∀ σ τ₀, symValContainsSymTy σ τ₀ v → Γ₂ σ τ₀ = Γ₁ σ τ₀) →
        (∀ σ τ₀, symValContainsSymBTy σ τ₀ v → Γ₂ σ τ₀ = Γ₁ σ τ₀) →
        (∀ σ elemTy' len, v.containsSym σ = true → Γ₂ σ (.array elemTy' len) = Γ₁ σ (.array elemTy' len)) →
        (∀ σ elemTy' len, v.containsSym σ = true → Γ₂ σ (.array elemTy' len) = Γ₁ σ (.array elemTy' len)) →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ v τ a
    | _, _, _, .bool b, _, _, _, _ => .bool b
    | _, _, _, .uint uty n u hu, _, _, _, _ => .uint uty n u hu
    | _, _, _, .sint ity n i hi, _, _, _, _ => .sint ity n i hi
    | _, _, _, .char c, _, _, _, _ => .char c
    | _, _, _, .fnDef hfp heq, _, _, _, _ => .fnDef hfp heq
    | _, _, _, .boxDerefPtr heqTy heq, _, _, _, _ => .boxDerefPtr heqTy heq
    | _, _, _, .sym hget heqTy heq, hΓ, _, _, _ =>
      .sym (by rw [hΓ _ _ .sym]; exact hget) heqTy heq
    | _, _, _, .symB hget heqTy heq, _, hΓB, _, _ =>
      .symB (by rw [hΓB _ _ .symB]; exact hget) heqTy heq
    | _, _, _, .symSliceAsArray hget heqTy heq, _, _, hΓa, _ =>
      .symSliceAsArray (by rw [hΓa _ _ _ (by simp [SymVal.containsSym])]; exact hget) heqTy heq
    | _, _, _, .symBSliceAsArray hget heqTy heq, _, _, _, hΓb =>
      .symBSliceAsArray (by rw [hΓb _ _ _ (by simp [SymVal.containsSym])]; exact hget) heqTy heq
    | _, _, _, .box hinner, hΓ, hΓB, hΓa, hΓb =>
      .box (reaf_evalSymVal_pres hstat_Ω hstat_Γ hfind_pres hsn_clean hinner
        (fun σ τ₀ hs => hΓ σ τ₀ (.box hs)) (fun σ τ₀ hs => hΓB σ τ₀ (.box hs))
        (fun σ el len hs => hΓa σ el len (by simpa [SymVal.containsSym] using hs))
        (fun σ el len hs => hΓb σ el len (by simpa [SymVal.containsSym] using hs)))
    | _, _, _, .borrowMut hinner, hΓ, hΓB, hΓa, hΓb =>
      .borrowMut (reaf_evalSymVal_pres hstat_Ω hstat_Γ hfind_pres hsn_clean hinner
        (fun σ τ₀ hs => hΓ σ τ₀ (.borrowMut hs)) (fun σ τ₀ hs => hΓB σ τ₀ (.borrowMut hs))
        (fun σ el len hs => hΓa σ el len (by simpa [SymVal.containsSym] using hs))
        (fun σ el len hs => hΓb σ el len (by simpa [SymVal.containsSym] using hs)))
    | _, _, _, .borrowShrLocal (ℓ := ℓ) (snap := snap) hfind ht hread hsnap, _, _, _, _ => by
      obtain ⟨t', hfind', ht', hread'⟩ := hfind_pres ht hread
      exact .borrowShrLocal hfind' ht' hread' (reaf_evalSymVal_pres hstat_Ω hstat_Γ hfind_pres hsn_clean hsnap
        (fun σ τ₀ hs => hsn_clean snap ⟨ℓ, _, ht, hread⟩ σ τ₀ (reaf_containsSym_symValContainsSymTy hs))
        (fun σ τ₀ hs => hsn_clean snap ⟨ℓ, _, ht, hread⟩ σ τ₀ (reaf_containsSym_symValContainsSymBTy hs))
        (fun σ el len hs => hsn_clean snap ⟨ℓ, _, ht, hread⟩ σ (.array el len) hs)
        (fun σ el len hs => hsn_clean snap ⟨ℓ, _, ht, hread⟩ σ (.array el len) hs))
    | _, _, _, .borrowRes (ℓ := ℓ) (snap := snap) hfind ht hread hsnap, _, _, _, _ => by
      obtain ⟨t', hfind', ht', hread'⟩ := hfind_pres ht hread
      exact .borrowRes hfind' ht' hread' (reaf_evalSymVal_pres hstat_Ω hstat_Γ hfind_pres hsn_clean hsnap
        (fun σ τ₀ hs => hsn_clean snap ⟨ℓ, _, ht, hread⟩ σ τ₀ (reaf_containsSym_symValContainsSymTy hs))
        (fun σ τ₀ hs => hsn_clean snap ⟨ℓ, _, ht, hread⟩ σ τ₀ (reaf_containsSym_symValContainsSymBTy hs))
        (fun σ el len hs => hsn_clean snap ⟨ℓ, _, ht, hread⟩ σ (.array el len) hs)
        (fun σ el len hs => hsn_clean snap ⟨ℓ, _, ht, hread⟩ σ (.array el len) hs))
    | _, _, _, .borrowShrStatic hsglob hloan heqTy heq, _, _, _, _ =>
      .borrowShrStatic hsglob hloan heqTy heq
    | _, _, _, .borrowShrDynStatic hst hnot hget hty heq, _, _, _, _ =>
      .borrowShrDynStatic (by simpa [SymState.getStaticLoan?, hstat_Ω] using hst) hnot
        (by rw [hstat_Γ]; exact hget) hty heq
    | _, _, _, .loanShr hsnap, hΓ, hΓB, hΓa, hΓb =>
      .loanShr (reaf_evalSymVal_pres hstat_Ω hstat_Γ hfind_pres hsn_clean hsnap
        (fun σ τ₀ hs => hΓ σ τ₀ (.loanShr hs)) (fun σ τ₀ hs => hΓB σ τ₀ (.loanShr hs))
        (fun σ el len hs => hΓa σ el len (by simpa [SymVal.containsSym] using hs))
        (fun σ el len hs => hΓb σ el len (by simpa [SymVal.containsSym] using hs)))
    | _, _, _, .array heqTy hlen helems, hΓ, hΓB, hΓa, hΓb =>
      .array heqTy hlen (reaf_evalSymValList_pres hstat_Ω hstat_Γ hfind_pres hsn_clean helems
        (fun e he σ τ₀ hs => hΓ σ τ₀ (.array he hs))
        (fun e he σ τ₀ hs => hΓB σ τ₀ (.array he hs))
        (fun e he σ el len hs => hΓa σ el len (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨e, he, hs⟩))
        (fun e he σ el len hs => hΓb σ el len (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨e, he, hs⟩)))
    | _, _, _, .slice heqTy helems, hΓ, hΓB, hΓa, hΓb =>
      .slice heqTy (reaf_evalSymValList_pres hstat_Ω hstat_Γ hfind_pres hsn_clean helems
        (fun e he σ τ₀ hs => hΓ σ τ₀ (.slice he hs))
        (fun e he σ τ₀ hs => hΓB σ τ₀ (.slice he hs))
        (fun e he σ el len hs => hΓa σ el len (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨e, he, hs⟩))
        (fun e he σ el len hs => hΓb σ el len (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨e, he, hs⟩)))
    | _, _, _, .arrayAsSlice heqTy helems, hΓ, hΓB, hΓa, hΓb =>
      .arrayAsSlice heqTy (reaf_evalSymValList_pres hstat_Ω hstat_Γ hfind_pres hsn_clean helems
        (fun e he σ τ₀ hs => hΓ σ τ₀ (.array he hs))
        (fun e he σ τ₀ hs => hΓB σ τ₀ (.array he hs))
        (fun e he σ el len hs => hΓa σ el len (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨e, he, hs⟩))
        (fun e he σ el len hs => hΓb σ el len (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨e, he, hs⟩)))
    | _, _, _, .sliceAsArray heqTy hlen helems, hΓ, hΓB, hΓa, hΓb =>
      .sliceAsArray heqTy hlen (reaf_evalSymValList_pres hstat_Ω hstat_Γ hfind_pres hsn_clean helems
        (fun e he σ τ₀ hs => hΓ σ τ₀ (.slice he hs))
        (fun e he σ τ₀ hs => hΓB σ τ₀ (.slice he hs))
        (fun e he σ el len hs => hΓa σ el len (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨e, he, hs⟩))
        (fun e he σ el len hs => hΓb σ el len (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨e, he, hs⟩)))
    | _, _, _, .tuple htup heq ha, hΓ, hΓB, hΓa, hΓb =>
      .tuple (reaf_evalSymValTuple_pres hstat_Ω hstat_Γ hfind_pres hsn_clean htup
        (fun e he σ τ₀ hs => hΓ σ τ₀ (.tuple he hs))
        (fun e he σ τ₀ hs => hΓB σ τ₀ (.tuple he hs))
        (fun e he σ el len hs => hΓa σ el len (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨e, he, hs⟩))
        (fun e he σ el len hs => hΓb σ el len (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨e, he, hs⟩))) heq ha
    | _, _, _, .pattern hbase heq, hΓ, hΓB, hΓa, hΓb =>
      .pattern (reaf_evalSymVal_pres hstat_Ω hstat_Γ hfind_pres hsn_clean hbase hΓ hΓB hΓa hΓb) heq
    | _, _, _, .structAdt hfields htup hpack, hΓ, hΓB, hΓa, hΓb =>
      .structAdt hfields (reaf_evalSymValTuple_pres hstat_Ω hstat_Γ hfind_pres hsn_clean htup
        (fun e he σ τ₀ hs => hΓ σ τ₀ (.tuple he hs))
        (fun e he σ τ₀ hs => hΓB σ τ₀ (.tuple he hs))
        (fun e he σ el len hs => hΓa σ el len (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨e, he, hs⟩))
        (fun e he σ el len hs => hΓb σ el len (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨e, he, hs⟩))) hpack
    | _, _, _, .enumAdt hfields htup hpack, hΓ, hΓB, hΓa, hΓb =>
      .enumAdt hfields (reaf_evalSymValTuple_pres hstat_Ω hstat_Γ hfind_pres hsn_clean htup
        (fun e he σ τ₀ hs => hΓ σ τ₀ (.variant he hs))
        (fun e he σ τ₀ hs => hΓB σ τ₀ (.variant he hs))
        (fun e he σ el len hs => hΓa σ el len (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨e, he, hs⟩))
        (fun e he σ el len hs => hΓb σ el len (by
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨e, he, hs⟩))) hpack

  private theorem reaf_evalSymValList_pres {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hstat_Ω : Ω'.staticLoans = Ω.staticLoans)
      (hstat_Γ : Γ₂.stat = Γ₁.stat)
      (hfind_pres : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal},
        t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
      (hsn_clean : ∀ snap : SymVal, (∃ (ℓ : LLBC.Loan) (t : SymReadTarget),
          t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
        ∀ σ τ, snap.containsSym σ = true → Γ₂ σ τ = Γ₁ σ τ) :
      ∀ {es : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        EvalSymValList krate opaqueAdts ctx sglobSig Ω Γ₁ es elemTy as' →
        (∀ e ∈ es, ∀ σ τ₀, symValContainsSymTy σ τ₀ e → Γ₂ σ τ₀ = Γ₁ σ τ₀) →
        (∀ e ∈ es, ∀ σ τ₀, symValContainsSymBTy σ τ₀ e → Γ₂ σ τ₀ = Γ₁ σ τ₀) →
        (∀ e ∈ es, ∀ σ elemTy' len, e.containsSym σ = true → Γ₂ σ (.array elemTy' len) = Γ₁ σ (.array elemTy' len)) →
        (∀ e ∈ es, ∀ σ elemTy' len, e.containsSym σ = true → Γ₂ σ (.array elemTy' len) = Γ₁ σ (.array elemTy' len)) →
        EvalSymValList krate opaqueAdts ctx sglobSig Ω' Γ₂ es elemTy as'
    | _, _, _, .nil elemTy, _, _, _, _ => .nil elemTy
    | _, _, _, .cons hhd htl, hΓ, hΓB, hΓa, hΓb =>
      .cons
        (reaf_evalSymVal_pres hstat_Ω hstat_Γ hfind_pres hsn_clean hhd (hΓ _ (.head _)) (hΓB _ (.head _)) (hΓa _ (.head _)) (hΓb _ (.head _)))
        (reaf_evalSymValList_pres hstat_Ω hstat_Γ hfind_pres hsn_clean htl
          (fun g hg => hΓ g (.tail _ hg)) (fun g hg => hΓB g (.tail _ hg))
          (fun g hg => hΓa g (.tail _ hg)) (fun g hg => hΓb g (.tail _ hg)))

  private theorem reaf_evalSymValTuple_pres {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hstat_Ω : Ω'.staticLoans = Ω.staticLoans)
      (hstat_Γ : Γ₂.stat = Γ₁.stat)
      (hfind_pres : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal},
        t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
      (hsn_clean : ∀ snap : SymVal, (∃ (ℓ : LLBC.Loan) (t : SymReadTarget),
          t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
        ∀ σ τ, snap.containsSym σ = true → Γ₂ σ τ = Γ₁ σ τ) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ₁ vs τs tup →
        (∀ v ∈ vs, ∀ σ τ₀, symValContainsSymTy σ τ₀ v → Γ₂ σ τ₀ = Γ₁ σ τ₀) →
        (∀ v ∈ vs, ∀ σ τ₀, symValContainsSymBTy σ τ₀ v → Γ₂ σ τ₀ = Γ₁ σ τ₀) →
        (∀ v ∈ vs, ∀ σ elemTy' len, v.containsSym σ = true → Γ₂ σ (.array elemTy' len) = Γ₁ σ (.array elemTy' len)) →
        (∀ v ∈ vs, ∀ σ elemTy' len, v.containsSym σ = true → Γ₂ σ (.array elemTy' len) = Γ₁ σ (.array elemTy' len)) →
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω' Γ₂ vs τs tup
    | _, _, _, .nil, _, _, _, _ => .nil
    | _, _, _, .single ha, hΓ, hΓB, hΓa, hΓb =>
      .single (reaf_evalSymVal_pres hstat_Ω hstat_Γ hfind_pres hsn_clean ha (hΓ _ (.head _)) (hΓB _ (.head _)) (hΓa _ (.head _)) (hΓb _ (.head _)))
    | _, _, _, .cons hhd htl, hΓ, hΓB, hΓa, hΓb =>
      .cons
        (reaf_evalSymVal_pres hstat_Ω hstat_Γ hfind_pres hsn_clean hhd (hΓ _ (.head _)) (hΓB _ (.head _)) (hΓa _ (.head _)) (hΓb _ (.head _)))
        (reaf_evalSymValTuple_pres hstat_Ω hstat_Γ hfind_pres hsn_clean htl
          (fun g hg => hΓ g (.tail _ hg)) (fun g hg => hΓB g (.tail _ hg))
          (fun g hg => hΓa g (.tail _ hg)) (fun g hg => hΓb g (.tail _ hg)))
end

theorem reaf_evalSymVal_pres_clean {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (hstat_Ω : Ω'.staticLoans = Ω.staticLoans)
    (hstat_Γ : Γ₂.stat = Γ₁.stat)
    (hfind_pres : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal},
      t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
    (hsn_clean : ∀ snap : SymVal, (∃ (ℓ : LLBC.Loan) (t : SymReadTarget),
        t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ τ, snap.containsSym σ = true → Γ₂ σ τ = Γ₁ σ τ) :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ₁ v τ a →
      (∀ σ, v.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ v τ a :=
  fun hev hσ => reaf_evalSymVal_pres hstat_Ω hstat_Γ hfind_pres hsn_clean hev
    (fun σ τ₀ hs => hσ σ (reaf_containsSym_symValContainsSymTy hs) τ₀)
    (fun σ τ₀ hs => hσ σ (reaf_containsSym_symValContainsSymBTy hs) τ₀)
    (fun σ el len hs => hσ σ hs (.array el len))
    (fun σ el len hs => hσ σ hs (.array el len))

theorem reaf_evalSymVal_pres_clean_withGhostStaticLoans {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (hstat_Ω : Ω'.staticLoans = Ω.staticLoans)
    (hstat_Γ : Γ₂.stat = Γ₁.stat)
    (hfind_pres : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal},
      t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
    (hsn_clean : ∀ snap : SymVal, (∃ (ℓ : LLBC.Loan) (t : SymReadTarget),
        t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) →
      ∀ σ τ, snap.containsSym σ = true → Γ₂ σ τ = Γ₁ σ τ) :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) Γ₁ v τ a →
      (∀ σ, v.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) →
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω'.withGhostStaticLoans extShrLoans) Γ₂ v τ a := by
  refine reaf_evalSymVal_pres_clean (Ω := Ω.withGhostStaticLoans extShrLoans)
    (Ω' := Ω'.withGhostStaticLoans extShrLoans)
    (by simp only [SymState.withGhostStaticLoans, hstat_Ω]) hstat_Γ ?_ ?_
  · intro ℓ t snap ht hr
    have hr₀ : t.read? Ω = some (.loanShr ℓ snap) :=
      (SymState.withGhostStaticLoans_readTarget_read? Ω extShrLoans ht).symm.trans hr
    obtain ⟨t', hf', ht', hr'⟩ := hfind_pres ht hr₀
    exact ⟨t', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' extShrLoans ℓ ht').mpr hf',
      ht', (SymState.withGhostStaticLoans_readTarget_read? Ω' extShrLoans ht').trans hr'⟩
  · intro snap ⟨ℓ, t, ht, hr⟩ σ τ hs
    exact hsn_clean snap ⟨ℓ, t, ht, (SymState.withGhostStaticLoans_readTarget_read? Ω extShrLoans ht).symm.trans hr⟩ σ τ hs

end PureReleaseEndAbsFlat


/-! ## Section 2: `reafOptPinTok` Shared-Borrow Extraction & `newAnons` Sum/Token Builders -/

section ShrTokExtractCore

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem reaf_rat_sum_nonneg {α : Type _} (xs : List α) (f : α → Rat)
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Rat.add_nonneg (hf x (.head _)) (ih fun y hy => hf y (.tail _ hy))

theorem reaf_rat_sum_eq_zero {α : Type _} (xs : List α) (f : α → Rat)
    (hf : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, hf x (.head _), ih fun y hy => hf y (.tail _ hy), Rat.add_zero]

theorem reaf_rat_sum_eq {α : Type _} (xs : List α) (f g : α → Rat)
    (hf : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, hf x (.head _), ih fun y hy => hf y (.tail _ hy)]

theorem reaf_perm_sum_eq {α : Type _} (f : α → Rat) :
    ∀ {xs ys : List α}, xs.Perm ys → (xs.map f).sum = (ys.map f).sum
  | _, _, .nil => rfl
  | _, _, .cons x h => by simp only [List.map_cons, List.sum_cons, reaf_perm_sum_eq f h]
  | _, _, .swap x y zs => by simp only [List.map_cons, List.sum_cons]; grind
  | _, _, .trans h1 h2 => (reaf_perm_sum_eq f h1).trans (reaf_perm_sum_eq f h2)

theorem reaf_release_anon_pres :
    ∀ {allowNested : Bool} {aid : AbsId} {Ω₀ Ω' : SymState} {es : List AbsProjEntry}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω' →
      ∀ u v, Ω₀.getAnon? u = some v → Ω'.getAnon? u = some v
  | _, _, _, _, _, _, _, .nil _ => fun _ _ h => h
  | _, _, Ω₀, _, _, _, _, .borrowShr (u := u₀) hfresh hrest => fun u v hu => by
    refine reaf_release_anon_pres hrest u v ?_
    by_cases heq : u = u₀
    · subst heq; rw [hfresh] at hu; cases hu
    · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm heq)]; exact hu
  | _, _, Ω₀, _, _, _, _, .borrowMut (u := u₀) _ _ _ hfresh _ _ _ hrest => fun u v hu => by
    refine reaf_release_anon_pres hrest u v ?_
    have hnone : Ω₀.getAnon? u₀ = none := hfresh
    by_cases heq : u = u₀
    · subst heq; rw [hnone] at hu; cases hu
    · split
      · exact (SymState.getAnon?_setAnon_ne _ _ (Ne.symm heq)).trans hu
      · exact (SymState.getAnon?_setAnon_ne _ _ (Ne.symm heq)).trans hu
  | _, _, _, _, _, _, _, .projBorrows _ _ _ _ _ _ hrest => fun u v hu =>
    reaf_release_anon_pres hrest u v hu
  | _, _, _, _, _, _, _, .symProjBorrow _ _ _ _ _ _ hrest => fun u v hu =>
    reaf_release_anon_pres hrest u v hu

theorem reaf_release_borrowShr_es :
    ∀ {aid : AbsId} {Ω₀ Ω' : SymState} {es : List AbsProjEntry}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      ReleaseAbsEntriesSyms false aid Ω₀ es outSyms projLinks Ω' →
      ∀ ℓ ty, .borrowShr ℓ ty ∈ es → ∃ u, Ω'.getAnon? u = some (.borrowShr ℓ ty)
  | _, _, _, [], _, _, .nil _, _, _, hm => by cases hm
  | _, Ω₀, _, .borrowShr ℓ₀ ty₀ :: _, _, _, .borrowShr (u := u) _ hrest, ℓ, ty, hm => by
    rcases List.mem_cons.mp hm with hc | htl
    · cases hc; exact ⟨u, reaf_release_anon_pres hrest u (.borrowShr ℓ₀ ty₀) (SymState.getAnon?_setAnon_self Ω₀ u _)⟩
    · exact reaf_release_borrowShr_es hrest ℓ ty htl
  | _, _, _, .borrowMut _ _ :: _, _, _, .borrowMut _ _ _ _ _ _ _ hrest, ℓ, ty, hm => by
    rcases List.mem_cons.mp hm with hc | htl
    · cases hc
    · exact reaf_release_borrowShr_es hrest ℓ ty htl
  | _, _, _, .projBorrows _ _ _ :: _, _, _, .projBorrows _ _ _ _ _ _ hrest, ℓ, ty, hm => by
    rcases List.mem_cons.mp hm with hc | htl
    · cases hc
    · exact reaf_release_borrowShr_es hrest ℓ ty htl
  | _, _, _, .symProj _ _ _ false :: _, _, _, .symProjBorrow _ _ _ _ _ _ hrest, ℓ, ty, hm => by
    rcases List.mem_cons.mp hm with hc | htl
    · cases hc
    · exact reaf_release_borrowShr_es hrest ℓ ty htl

theorem reaf_release_abs_borrowShr_iff :
    ∀ {aid : AbsId} {Ω₀ Ω' : SymState} {es : List AbsProjEntry}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      ReleaseAbsEntriesSyms false aid Ω₀ es outSyms projLinks Ω' →
      ∀ B ∈ Ω'.abs, ∃ B₀ ∈ Ω₀.abs, B.id = B₀.id ∧
        ∀ ℓ ty, .borrowShr ℓ ty ∈ B.entries ↔ .borrowShr ℓ ty ∈ B₀.entries
  | _, _, _, [], _, _, .nil _ => fun B hB => ⟨B, hB, rfl, fun _ _ => .rfl⟩
  | _, _, _, .borrowShr _ _ :: _, _, _, .borrowShr _ hrest => fun B hB =>
    reaf_release_abs_borrowShr_iff hrest B hB
  | _, _, _, .borrowMut _ _ :: _, _, _, .borrowMut _ _ hfl _ _ _ _ hrest => fun B hB => by
    have hfl' := hfl rfl
    simp only [hfl', Bool.false_eq_true, ↓reduceIte] at hrest
    exact reaf_release_abs_borrowShr_iff hrest B hB
  | _, Ω₀, _, .projBorrows _ _ _ :: _, _, _,
      .projBorrows (ancId := ancId) (A_anc := A_anc) (pre := pre) (suf := suf) hanc huniq hentries _ _ _ hrest => fun B hB => by
    obtain ⟨B₁, hB₁, hid₁, hbs₁⟩ := reaf_release_abs_borrowShr_iff hrest B hB
    simp only [SymState.updateAbsEntries, List.mem_map] at hB₁
    rcases hB₁ with ⟨B₀, hB₀, rfl⟩
    by_cases heq : (B₀.id == ancId) = true
    · simp only [heq, ↓reduceIte] at hid₁ hbs₁
      have hB₀_eq : B₀ = A_anc := by
        have hb := beq_iff_eq.mp heq
        have hp := (cntPerm_cons_removeAbs_of_findAbs? hanc huniq).subset hB₀
        rcases List.mem_cons.mp hp with rfl | hrem
        · rfl
        · exfalso; have hne := (List.mem_filter.mp hrem).2; rw [hb] at hne; simp at hne
      rw [hB₀_eq] at hid₁
      refine ⟨A_anc, dagEnd_findAbs?_mem hanc, hid₁, fun ℓ ty => ?_⟩
      rw [hbs₁, hentries]; simp [List.mem_append]
    · have hbf : (B₀.id == ancId) = false := Bool.eq_false_iff.mpr heq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hid₁ hbs₁
      exact ⟨B₀, hB₀, hid₁, hbs₁⟩
  | _, Ω₀, _, .symProj _ _ _ false :: _, _, _,
      .symProjBorrow (ancId := ancId) (A_anc := A_anc) (pre := pre) (suf := suf) hanc huniq hentries _ _ _ hrest => fun B hB => by
    obtain ⟨B₁, hB₁, hid₁, hbs₁⟩ := reaf_release_abs_borrowShr_iff hrest B hB
    simp only [SymState.updateAbsEntries, List.mem_map] at hB₁
    rcases hB₁ with ⟨B₀, hB₀, rfl⟩
    by_cases heq : (B₀.id == ancId) = true
    · simp only [heq, ↓reduceIte] at hid₁ hbs₁
      have hB₀_eq : B₀ = A_anc := by
        have hb := beq_iff_eq.mp heq
        have hp := (cntPerm_cons_removeAbs_of_findAbs? hanc huniq).subset hB₀
        rcases List.mem_cons.mp hp with rfl | hrem
        · rfl
        · exfalso; have hne := (List.mem_filter.mp hrem).2; rw [hb] at hne; simp at hne
      rw [hB₀_eq] at hid₁
      refine ⟨A_anc, dagEnd_findAbs?_mem hanc, hid₁, fun ℓ ty => ?_⟩
      rw [hbs₁, hentries]; simp [List.mem_append]
    · have hbf : (B₀.id == ancId) = false := Bool.eq_false_iff.mpr heq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hid₁ hbs₁
      exact ⟨B₀, hB₀, hid₁, hbs₁⟩

/-- Non-negative fraction pin-token bucket indexed by physical loan `ℓ_phys` and `r : Rat`. -/
noncomputable def reafOptPinTok (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_phys : LLBC.Loan) (r : Rat) : IProp GF :=
  if h : 0 < r then
    match S.get? ℓ_phys with
    | some pin => pin.tokOf γt ⟨r, h⟩ ℓ_phys
    | none => iprop(⌜False⌝)
  else iprop(emp)

theorem reaf_optPinTok_zero (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_phys : LLBC.Loan) :
    reafOptPinTok S γt ℓ_phys 0 ⊣⊢@{IProp GF} emp := by
  unfold reafOptPinTok
  have hn : ¬ (0 < (0 : Rat)) := by decide
  simp only [hn, ↓reduceDIte]
  exact .rfl

theorem reaf_optPinTok_nonneg_of_not_pos {r : Rat} (hnn : 0 ≤ r) (hn : ¬ (0 < r)) : r = 0 := by
  grind

private theorem reaf_optPinTok_add (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_phys : LLBC.Loan) {r₁ r₂ : Rat} (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) :
    reafOptPinTok S γt ℓ_phys r₁ ∗ reafOptPinTok S γt ℓ_phys r₂ ⊢@{IProp GF}
      reafOptPinTok S γt ℓ_phys (r₁ + r₂) := by
  by_cases hp1 : 0 < r₁ <;> by_cases hp2 : 0 < r₂
  · have hp12 : 0 < r₁ + r₂ := by grind
    unfold reafOptPinTok
    simp only [hp1, hp2, hp12, ↓reduceDIte]
    cases S.get? ℓ_phys with
    | none => iintro ⟨%hf, _⟩; cases hf
    | some pin =>
      have hqeq : (⟨r₁, hp1⟩ : Qp) + ⟨r₂, hp2⟩ = ⟨r₁ + r₂, hp12⟩ := Subtype.ext rfl
      rw [← hqeq]
      exact (pin.instFractionalTokOf γt ℓ_phys).fractional ⟨r₁, hp1⟩ ⟨r₂, hp2⟩ |>.2
  · have hz2 := reaf_optPinTok_nonneg_of_not_pos h2 hp2; subst hz2
    simp only [Rat.add_zero]
    iintro ⟨H1, _⟩; iexact H1
  · have hz1 := reaf_optPinTok_nonneg_of_not_pos h1 hp1; subst hz1
    simp only [Rat.zero_add]
    iintro ⟨_, H2⟩; iexact H2
  · have hz1 := reaf_optPinTok_nonneg_of_not_pos h1 hp1
    have hz2 := reaf_optPinTok_nonneg_of_not_pos h2 hp2
    subst hz1 hz2
    simp only [Rat.add_zero]
    iintro _; iapply (reaf_optPinTok_zero S γt ℓ_phys).2; itrivial

private theorem reaf_optPinToks_empty (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (r : LLBC.Loan → Rat) :
    ∀ ℓs : List LLBC.Loan, (∀ ℓ_p ∈ ℓs, r ℓ_p = 0) →
      iprop(emp) ⊢@{IProp GF} ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (r ℓ_p))
  | [], _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | ℓ_p :: rest, hr => by
    iintro _
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl []
    · rw [hr ℓ_p (.head _)]; iapply (reaf_optPinTok_zero S γt ℓ_p).2; itrivial
    · iapply (reaf_optPinToks_empty S γt r rest (fun x hx => hr x (.tail _ hx))); itrivial

private theorem reaf_optPinToks_add (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (r₁ r₂ : LLBC.Loan → Rat) (hr1 : ∀ ℓ_p, 0 ≤ r₁ ℓ_p) (hr2 : ∀ ℓ_p, 0 ≤ r₂ ℓ_p) :
    ∀ ℓs : List LLBC.Loan,
      ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (r₁ ℓ_p)) ∗
      ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (r₂ ℓ_p)) ⊢@{IProp GF}
        ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (r₁ ℓ_p + r₂ ℓ_p))
  | [] => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | ℓ_p :: rest => by
    iintro ⟨H1, H2⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H1 with ⟨H1h, H1t⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2 with ⟨H2h, H2t⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [H1h H2h]
    · iapply (reaf_optPinTok_add S γt ℓ_p (hr1 ℓ_p) (hr2 ℓ_p)); iframe H1h H2h
    · iapply (reaf_optPinToks_add S γt r₁ r₂ hr1 hr2 rest); iframe H1t H2t

private theorem reaf_optPinToks_extract_single (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_t : LLBC.Loan) (pin : ShrLoanPinEntry T GF Eff pc) (q : Qp) (hpin : S.get? ℓ_t = some pin) :
    ∀ ℓs : List LLBC.Loan, ℓs.Nodup →
      pin.tokOf γt q ℓ_t ⊢@{IProp GF}
        ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (if ℓ_t == ℓ_p then q.val else 0))
  | [], _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | ℓ_p :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases heq : ℓ_t = ℓ_p
    · subst heq
      iintro Htok
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Htok]
      · simp only [beq_self_eq_true, ↓reduceIte]
        unfold reafOptPinTok
        have hpos : 0 < q.val := q.2
        simp only [hpos, ↓reduceDIte, hpin]
        iexact Htok
      · iapply (reaf_optPinToks_empty S γt _ rest fun x hx => by
          have hne : (ℓ_t == x) = false := beq_false_of_ne fun h => hnd.1 (h ▸ hx)
          simp [hne])
        itrivial
    · iintro Htok
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl []
      · have hne : (ℓ_t == ℓ_p) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        iapply (reaf_optPinTok_zero S γt ℓ_p).2; itrivial
      · iapply (reaf_optPinToks_extract_single S γt ℓ_t pin q hpin rest hnd.2); iexact Htok

private theorem reaf_optPinToks_congr_fn (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓs : List LLBC.Loan) (f g : LLBC.Loan → Rat) (h : ∀ ℓ_p, f ℓ_p = g ℓ_p) :
    iprop([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (f ℓ_p)) =
      iprop([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (g ℓ_p)) :=
  congrArg (fun fn : LLBC.Loan → Rat => iprop([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (fn ℓ_p)))
    (funext h)

private theorem reaf_typedValShrFracSumList_nonneg (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (ℓ_phys : LLBC.Loan) :
    ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (F : BorShrFracMap),
      0 ≤ typedValShrFracSumList krate L R F ℓ_phys k fs τs
  | _, [], [], _ | _, [], _ :: _, _ | _, _ :: _, [], _ => by
    rw [typedValShrFracSumList.eq_def]; exact Rat.le_refl
  | k, f :: fs, t :: ts, F => by
    rw [typedValShrFracSumList.eq_def]
    exact Rat.add_nonneg (typedValShrFracSum_nonneg krate L R ℓ_phys f (F.atIdx k) t)
      (reaf_typedValShrFracSumList_nonneg krate L R ℓ_phys (k + 1) fs ts F)

private theorem reaf_typedValShrTokBag_extract_optPinToks (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
    (ℓs : List LLBC.Loan) (hnd : ℓs.Nodup) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      typedValShrTokBag krate L S γt R F v τ ⊢@{IProp GF}
        ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (typedValShrFracSum krate L R F ℓ_p v τ)) := by
  have hlist :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (F : BorShrFracMap),
        (∀ f ∈ fs, ∀ F' τ', typedValShrTokBag krate L S γt R F' f τ' ⊢@{IProp GF}
          ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (typedValShrFracSum krate L R F' ℓ_p f τ'))) →
        typedValShrTokBagList krate L S γt R F k fs τs ⊢@{IProp GF}
          ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (typedValShrFracSumList krate L R F ℓ_p k fs τs)) := by
    intro k fs
    induction fs generalizing k with
    | nil =>
      intro τs F _
      cases τs with
      | nil =>
        rw [typedValShrTokBagList.eq_def]
        exact reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by rw [typedValShrFracSumList.eq_def]
      | cons t ts =>
        rw [typedValShrTokBagList.eq_def]
        exact reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by rw [typedValShrFracSumList.eq_def]
    | cons f fs ih =>
      intro τs F hrec
      cases τs with
      | nil =>
        rw [typedValShrTokBagList.eq_def]
        exact reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by rw [typedValShrFracSumList.eq_def]
      | cons t ts =>
        rw [typedValShrTokBagList.eq_def]
        iintro ⟨Hh, Ht⟩
        ihave Hh' := hrec f (.head _) (F.atIdx k) t $$ Hh
        ihave Ht' := ih (k + 1) ts F (fun g hg => hrec g (.tail _ hg)) $$ Ht
        have heq_list := reaf_optPinToks_congr_fn S γt ℓs
          (fun ℓ_p => typedValShrFracSum krate L R (F.atIdx k) ℓ_p f t +
            typedValShrFracSumList krate L R F ℓ_p (k + 1) fs ts)
          (fun ℓ_p => typedValShrFracSumList krate L R F ℓ_p k (f :: fs) (t :: ts))
          (fun ℓ_p => by conv => rhs; rw [typedValShrFracSumList.eq_def])
        rw [← heq_list]
        iapply (reaf_optPinToks_add S γt
          (fun ℓ_p => typedValShrFracSum krate L R (F.atIdx k) ℓ_p f t)
          (fun ℓ_p => typedValShrFracSumList krate L R F ℓ_p (k + 1) fs ts)
          (fun ℓ_p => typedValShrFracSum_nonneg krate L R ℓ_p f (F.atIdx k) t)
          (fun ℓ_p => reaf_typedValShrFracSumList_nonneg krate L R ℓ_p (k + 1) fs ts F) ℓs)
        iframe Hh' Ht'
  intro F v
  induction v using SymVal.ind generalizing F with
  | borrowShr ℓ ty_b =>
    intro τ
    rw [typedValShrTokBag.eq_def]
    cases hst : ovsStripPatterns τ with
    | ref ρ _ rk =>
      cases rk with
      | Mut =>
        exact reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by rw [typedValShrFracSum.eq_def, hst]
      | Shared =>
        dsimp only
        by_cases hc : R.contains ρ = true
        · simp only [hc, ↓reduceIte]
          cases hp : S.get? (L ℓ) with
          | none => iintro %hf; cases hf
          | some pin =>
            cases hq : F.get? [] ℓ with
            | none => iintro %hf; cases hf
            | some q =>
              have heq_l := reaf_optPinToks_congr_fn S γt ℓs
                (fun ℓ_p => if L ℓ == ℓ_p then q.val else 0)
                (fun ℓ_p => typedValShrFracSum krate L R F ℓ_p (.borrowShr ℓ ty_b) τ)
                (fun ℓ_p => by
                  conv => rhs; rw [typedValShrFracSum.eq_def, hst]
                  dsimp only
                  have hmem : ρ ∈ R := List.contains_iff_mem.mp hc
                  simp [hmem, hq])
              rw [← heq_l]
              exact reaf_optPinToks_extract_single S γt (L ℓ) pin q hp ℓs hnd
        · have hcf : R.contains ρ = false := Bool.eq_false_iff.mpr hc
          have hnin : ρ ∉ R := fun hm => hc (List.contains_iff_mem.mpr hm)
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          exact reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by
            rw [typedValShrFracSum.eq_def, hst]; simp [hnin]
    | _ =>
      exact reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by
        rw [typedValShrFracSum.eq_def, hst]
  | box inner ih =>
    intro τ
    rw [typedValShrTokBag.eq_def]
    cases hst : ovsStripPatterns τ with
    | box innerTy =>
      have heq_l := reaf_optPinToks_congr_fn S γt ℓs
        (fun ℓ_p => typedValShrFracSum krate L R F.atInner ℓ_p inner innerTy)
        (fun ℓ_p => typedValShrFracSum krate L R F ℓ_p (.box inner) τ)
        (fun ℓ_p => by conv => rhs; rw [typedValShrFracSum.eq_def, hst])
      rw [← heq_l]
      exact ih F.atInner innerTy
    | _ =>
      exact reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by rw [typedValShrFracSum.eq_def, hst]
  | tuple fs ih =>
    intro τ
    rw [typedValShrTokBag.eq_def]
    cases hst : ovsStripPatterns τ with
    | tuple τs =>
      have heq_l := reaf_optPinToks_congr_fn S γt ℓs
        (fun ℓ_p => typedValShrFracSumList krate L R F ℓ_p 0 fs τs)
        (fun ℓ_p => typedValShrFracSum krate L R F ℓ_p (.tuple fs) τ)
        (fun ℓ_p => by conv => rhs; rw [typedValShrFracSum.eq_def, hst])
      rw [← heq_l]; exact hlist 0 fs τs F ih
    | adt id rs ts cs trs =>
      dsimp only
      cases hs : structFieldSymTys? krate id rs ts cs trs with
      | none =>
        exact reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by
          rw [typedValShrFracSum.eq_def, hst]; dsimp only; rw [hs]
      | some fTys =>
        have heq_l := reaf_optPinToks_congr_fn S γt ℓs
          (fun ℓ_p => typedValShrFracSumList krate L R F ℓ_p 0 fs fTys)
          (fun ℓ_p => typedValShrFracSum krate L R F ℓ_p (.tuple fs) τ)
          (fun ℓ_p => by conv => rhs; rw [typedValShrFracSum.eq_def, hst]; dsimp only; rw [hs])
        rw [← heq_l]; exact hlist 0 fs fTys F ih
    | _ =>
      exact reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by rw [typedValShrFracSum.eq_def, hst]
  | variant tyId vid disc fs ih =>
    intro τ
    rw [typedValShrTokBag.eq_def]
    cases hst : ovsStripPatterns τ with
    | adt tyId' rs ts cs trs =>
      dsimp only
      by_cases h1 : tyId = tyId'
      · subst h1
        simp only [beq_self_eq_true, ↓reduceIte]
        cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none =>
          exact reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by
            rw [typedValShrFracSum.eq_def, hst]; simp [hen]
        | some vTys =>
          have heq_l := reaf_optPinToks_congr_fn S γt ℓs
            (fun ℓ_p => typedValShrFracSumList krate L R F ℓ_p 0 fs vTys)
            (fun ℓ_p => typedValShrFracSum krate L R F ℓ_p (.variant tyId vid disc fs) τ)
            (fun ℓ_p => by conv => rhs; rw [typedValShrFracSum.eq_def, hst]; simp [hen])
          rw [← heq_l]; exact hlist 0 fs vTys F ih
      · have h1f : (tyId == tyId') = false := beq_false_of_ne h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        exact reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by
          rw [typedValShrFracSum.eq_def, hst]; simp [h1f]
    | _ =>
      exact reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by rw [typedValShrFracSum.eq_def, hst]
  | array elemTy es ih =>
    intro τ
    rw [typedValShrTokBag.eq_def]
    cases hst : ovsStripPatterns τ with
    | array elemTy' _ =>
      have heq_l := reaf_optPinToks_congr_fn S γt ℓs
        (fun ℓ_p => typedValShrFracSumList krate L R F ℓ_p 0 es (List.replicate es.length elemTy'))
        (fun ℓ_p => typedValShrFracSum krate L R F ℓ_p (.array elemTy es) τ)
        (fun ℓ_p => by conv => rhs; rw [typedValShrFracSum.eq_def, hst])
      rw [← heq_l]; exact hlist 0 es (List.replicate es.length elemTy') F ih
    | _ =>
      exact reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by rw [typedValShrFracSum.eq_def, hst]
  | slice elemTy es ih =>
    intro τ
    rw [typedValShrTokBag.eq_def]
    cases hst : ovsStripPatterns τ with
    | slice elemTy' =>
      have heq_l := reaf_optPinToks_congr_fn S γt ℓs
        (fun ℓ_p => typedValShrFracSumList krate L R F ℓ_p 0 es (List.replicate es.length elemTy'))
        (fun ℓ_p => typedValShrFracSum krate L R F ℓ_p (.slice elemTy es) τ)
        (fun ℓ_p => by conv => rhs; rw [typedValShrFracSum.eq_def, hst])
      rw [← heq_l]; exact hlist 0 es (List.replicate es.length elemTy') F ih
    | array elemTy' _ =>
      have heq_l := reaf_optPinToks_congr_fn S γt ℓs
        (fun ℓ_p => typedValShrFracSumList krate L R F ℓ_p 0 es (List.replicate es.length elemTy'))
        (fun ℓ_p => typedValShrFracSum krate L R F ℓ_p (.slice elemTy es) τ)
        (fun ℓ_p => by conv => rhs; rw [typedValShrFracSum.eq_def, hst])
      rw [← heq_l]; exact hlist 0 es (List.replicate es.length elemTy') F ih
    | _ =>
      exact reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by rw [typedValShrFracSum.eq_def, hst]
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowRes _ _
  | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro τ
    rw [typedValShrTokBag.eq_def]
    exact reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by rw [typedValShrFracSum.eq_def]

private theorem reaf_symBInnerTokBagCore_extract_optPinToks_aux (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
    (ℓs : List LLBC.Loan) (hnd : ℓs.Nodup) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      symBInnerTokBagCore krate L S γt R snap v_sym τ ⊢@{IProp GF}
        ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (symBInnerFracSumCore krate L R ℓ_p snap v_sym τ)) := by
  have hlist :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ s ∈ ss, ∀ w t, symBInnerTokBagCore krate L S γt R s w t ⊢@{IProp GF}
          ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (symBInnerFracSumCore krate L R ℓ_p s w t))) →
        symBInnerTokBagListCore krate L S γt R ss fs τs ⊢@{IProp GF}
          ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (symBInnerFracSumListCore krate L R ℓ_p ss fs τs)) := by
    intro ss; induction ss with
    | nil =>
      intro fs τs _
      cases fs <;> cases τs <;> (
        rw [symBInnerTokBagListCore.eq_def]
        exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumListCore.eq_def])
    | cons s ss ih =>
      intro fs τs hrec
      cases fs with
      | nil =>
        rw [symBInnerTokBagListCore.eq_def]
        exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumListCore.eq_def]
      | cons f fs =>
        cases τs with
        | nil =>
          rw [symBInnerTokBagListCore.eq_def]
          exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumListCore.eq_def]
        | cons t ts =>
          rw [symBInnerTokBagListCore.eq_def]
          iintro ⟨Hh, Ht⟩
          ihave Hh' := hrec s (.head _) f t $$ Hh
          ihave Ht' := ih fs ts (fun z hz => hrec z (.tail _ hz)) $$ Ht
          have heq_l := reaf_optPinToks_congr_fn S γt ℓs
            (fun ℓ_p => symBInnerFracSumCore krate L R ℓ_p s f t +
              symBInnerFracSumListCore krate L R ℓ_p ss fs ts)
            (fun ℓ_p => symBInnerFracSumListCore krate L R ℓ_p (s :: ss) (f :: fs) (t :: ts))
            (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumListCore.eq_def])
          rw [← heq_l]
          iapply (reaf_optPinToks_add S γt
            (fun ℓ_p => symBInnerFracSumCore krate L R ℓ_p s f t)
            (fun ℓ_p => symBInnerFracSumListCore krate L R ℓ_p ss fs ts)
            (fun ℓ_p => symBInnerFracSumCore_nonneg krate L R ℓ_p s f t)
            (fun ℓ_p => symBInnerFracSumListCore_nonneg krate L R ℓ_p ss fs ts) ℓs)
          iframe Hh' Ht'
  intro snap
  induction snap using SymBInnerSnap.ind with
  | none =>
    intro v_sym τ
    rw [symBInnerTokBagCore.eq_def]
    exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]
  | shr v_in F_in sub _ _ _ ih =>
    intro v_sym τ
    rw [symBInnerTokBagCore.eq_def]; dsimp only
    cases hst : ovsStripPatterns τ with
    | ref _ innerTy k =>
      cases k with
      | Mut =>
        exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by
          rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]
      | Shared =>
        iintro ⟨H1, H2⟩
        ihave H1' := reaf_typedValShrTokBag_extract_optPinToks krate L S γt R ℓs hnd F_in v_in innerTy $$ H1
        ihave H2' := ih v_in innerTy $$ H2
        have heq_l := reaf_optPinToks_congr_fn S γt ℓs
          (fun ℓ_p => typedValShrFracSum krate L R F_in ℓ_p v_in innerTy +
            symBInnerFracSumCore krate L R ℓ_p sub v_in innerTy)
          (fun ℓ_p => symBInnerFracSumCore krate L R ℓ_p (.shr v_in F_in sub ‹_› ‹_› ‹_›) v_sym τ)
          (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst])
        rw [← heq_l]
        iapply (reaf_optPinToks_add S γt
          (fun ℓ_p => typedValShrFracSum krate L R F_in ℓ_p v_in innerTy)
          (fun ℓ_p => symBInnerFracSumCore krate L R ℓ_p sub v_in innerTy)
          (fun ℓ_p => typedValShrFracSum_nonneg krate L R ℓ_p v_in F_in innerTy)
          (fun ℓ_p => symBInnerFracSumCore_nonneg krate L R ℓ_p sub v_in innerTy) ℓs)
        iframe H1' H2'
    | _ =>
      exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by
        rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]
  | fields ss ih =>
    intro v_sym τ
    rw [symBInnerTokBagCore.eq_def]; dsimp only
    cases v_sym with
    | box inner =>
      cases hst : ovsStripPatterns τ with
      | box innerTy =>
        dsimp only; cases ss with
        | nil => exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]
        | cons s ss' => cases ss' with
          | nil =>
            have heq_l := reaf_optPinToks_congr_fn S γt ℓs
              (fun ℓ_p => symBInnerFracSumCore krate L R ℓ_p s inner innerTy)
              (fun ℓ_p => symBInnerFracSumCore krate L R ℓ_p (.fields [s]) (.box inner) τ)
              (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst])
            rw [← heq_l]; exact ih s (.head _) inner innerTy
          | cons _ _ => exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]
      | _ => exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]
    | borrowMut ℓ_m inner =>
      cases hst : ovsStripPatterns τ with
      | ref _ innerTy k =>
        cases k with
        | Shared => exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]
        | Mut =>
          dsimp only; cases ss with
          | nil => exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]
          | cons s ss' => cases ss' with
            | nil =>
              have heq_l := reaf_optPinToks_congr_fn S γt ℓs
                (fun ℓ_p => symBInnerFracSumCore krate L R ℓ_p s inner innerTy)
                (fun ℓ_p => symBInnerFracSumCore krate L R ℓ_p (.fields [s]) (.borrowMut ℓ_m inner) τ)
                (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst])
              rw [← heq_l]; exact ih s (.head _) inner innerTy
            | cons _ _ => exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]
      | _ => exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]
    | tuple fs =>
      cases hst : ovsStripPatterns τ with
      | tuple τs =>
        dsimp only
        by_cases hl : (ss.length == fs.length && fs.length == τs.length) = true
        · simp only [hl, ↓reduceIte]
          have heq_l := reaf_optPinToks_congr_fn S γt ℓs
            (fun ℓ_p => symBInnerFracSumListCore krate L R ℓ_p ss fs τs)
            (fun ℓ_p => symBInnerFracSumCore krate L R ℓ_p (.fields ss) (.tuple fs) τ)
            (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]; simp [hl])
          rw [← heq_l]; exact hlist ss fs τs ih
        · have hlf : (ss.length == fs.length && fs.length == τs.length) = false := Bool.eq_false_iff.mpr hl
          simp only [hlf, Bool.false_eq_true, ↓reduceIte]
          exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by
            rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]; simp [hlf]
      | adt id' rs ts cs trs =>
        dsimp only
        cases hf : structFieldSymTys? krate id' rs ts cs trs with
        | none => exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]; simp [hf]
        | some fTys =>
          dsimp only
          by_cases hl : (ss.length == fs.length && fs.length == fTys.length) = true
          · simp only [hl, ↓reduceIte]
            have heq_l := reaf_optPinToks_congr_fn S γt ℓs
              (fun ℓ_p => symBInnerFracSumListCore krate L R ℓ_p ss fs fTys)
              (fun ℓ_p => symBInnerFracSumCore krate L R ℓ_p (.fields ss) (.tuple fs) τ)
              (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]; simp [hf, hl])
            rw [← heq_l]; exact hlist ss fs fTys ih
          · have hlf : (ss.length == fs.length && fs.length == fTys.length) = false := Bool.eq_false_iff.mpr hl
            simp only [hlf, Bool.false_eq_true, ↓reduceIte]
            exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by
              rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]; simp [hf, hlf]
      | _ => exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]
    | variant tyId vid disc fs =>
      cases hst : ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only
        by_cases htid : tyId = tyId'
        · subst htid; simp only [beq_self_eq_true, ↓reduceIte]
          cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]; simp [hen]
          | some vTys =>
            dsimp only
            by_cases hl : (ss.length == fs.length && fs.length == vTys.length) = true
            · simp only [hl, ↓reduceIte]
              have heq_l := reaf_optPinToks_congr_fn S γt ℓs
                (fun ℓ_p => symBInnerFracSumListCore krate L R ℓ_p ss fs vTys)
                (fun ℓ_p => symBInnerFracSumCore krate L R ℓ_p (.fields ss) (.variant tyId vid disc fs) τ)
                (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]; simp [hen, hl])
              rw [← heq_l]; exact hlist ss fs vTys ih
            · have hlf : (ss.length == fs.length && fs.length == vTys.length) = false := Bool.eq_false_iff.mpr hl
              simp only [hlf, Bool.false_eq_true, ↓reduceIte]
              exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by
                rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]; simp [hen, hlf]
        · have htf : (tyId == tyId') = false := beq_false_of_ne htid
          simp only [htf, Bool.false_eq_true, ↓reduceIte]
          exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by
            rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]; simp [htf]
      | _ => exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]
    | array elemTy es =>
      cases hst : ovsStripPatterns τ with
      | array elemTy' _ =>
        dsimp only
        by_cases hl : (ss.length == es.length) = true
        · simp only [hl, ↓reduceIte]
          have heq_l := reaf_optPinToks_congr_fn S γt ℓs
            (fun ℓ_p => symBInnerFracSumListCore krate L R ℓ_p ss es (List.replicate es.length elemTy'))
            (fun ℓ_p => symBInnerFracSumCore krate L R ℓ_p (.fields ss) (.array elemTy es) τ)
            (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]; simp [hl])
          rw [← heq_l]; exact hlist ss es (List.replicate es.length elemTy') ih
        · have hlf : (ss.length == es.length) = false := Bool.eq_false_iff.mpr hl
          simp only [hlf, Bool.false_eq_true, ↓reduceIte]
          exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by
            rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]; simp [hlf]
      | _ => exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]
    | slice elemTy es =>
      cases hst : ovsStripPatterns τ with
      | slice elemTy' | array elemTy' _ =>
        dsimp only
        by_cases hl : (ss.length == es.length) = true
        · simp only [hl, ↓reduceIte]
          have heq_l := reaf_optPinToks_congr_fn S γt ℓs
            (fun ℓ_p => symBInnerFracSumListCore krate L R ℓ_p ss es (List.replicate es.length elemTy'))
            (fun ℓ_p => symBInnerFracSumCore krate L R ℓ_p (.fields ss) (.slice elemTy es) τ)
            (fun ℓ_p => by conv => rhs; rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]; simp [hl])
          rw [← heq_l]; exact hlist ss es (List.replicate es.length elemTy') ih
        · have hlf : (ss.length == es.length) = false := Bool.eq_false_iff.mpr hl
          simp only [hlf, Bool.false_eq_true, ↓reduceIte]
          exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by
            rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]; simp [hlf]
      | _ => exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hst]
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _
    | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      cases hst : ovsStripPatterns τ <;> exact reaf_optPinToks_empty S γt _ ℓs fun _ _ => by rw [symBInnerFracSumCore.eq_def]

private theorem reaf_symBInnerTokBag_extract_optPinToks (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
    (ℓs : List LLBC.Loan) (hnd : ℓs.Nodup) (e : SymBValEntry) :
    symBInnerTokBag krate L S γt R e ⊢@{IProp GF}
      ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (symBInnerFracSum krate L R ℓ_p e)) :=
  reaf_symBInnerTokBagCore_extract_optPinToks_aux krate L S γt R ℓs hnd e.inner e.valSym e.origTy

theorem reaf_absProjBorrows_extract_optPinToks (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓs : List LLBC.Loan) (hnd : ℓs.Nodup) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      InterpAbsEntriesF env L Γ Γ_symB S γt es fs ⊢@{IProp GF}
        ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p es)) ∗
        ([∗list] p ∈ (es.zip fs).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
          InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2)
  | [], _ => by
    iintro _
    simp only [List.zip_nil_left, List.filter_nil]
    isplitl []
    · iapply (reaf_optPinToks_empty S γt _ ℓs fun _ _ => by simp [absProjBorrowsShrFracSum])
      itrivial
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: es, [] => by
    iintro H
    icases InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt (e :: es) [] $$ H with %hl
    simp at hl
  | e :: es, f :: fs => by
    iintro H
    icases (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e es f fs).1 $$ H with ⟨Hhd, Htl⟩
    icases reaf_absProjBorrows_extract_optPinToks env L Γ Γ_symB S γt ℓs hnd es fs $$ Htl with ⟨Hpins_tl, Hbs_tl⟩
    have hpb_nn : ∀ (es' : List AbsProjEntry) (ℓ_p : LLBC.Loan),
        0 ≤ absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p es' := fun es' ℓ_p => by
      unfold absProjBorrowsShrFracSum
      refine reaf_rat_sum_nonneg _ _ fun e' _ => ?_
      cases e' with
      | projBorrows σ _ R =>
        dsimp only; cases Γ_symB.get? σ with
        | none => exact Rat.le_refl
        | some _ =>
          exact Rat.add_nonneg (typedValShrFracSum_nonneg env.krate L R ℓ_p _ _ _)
            (symBInnerFracSum_nonneg env.krate L R ℓ_p _)
      | _ => exact Rat.le_refl
    have hstep_non :
        (match e with | .borrowShr _ _ => false | _ => true) →
        ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p es)) -∗
        ([∗list] p ∈ (es.zip fs).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
          InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) -∗
        ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p [e])) -∗
        ([∗list] ℓ_p ∈ ℓs, reafOptPinTok S γt ℓ_p (absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p (e :: es))) ∗
        ([∗list] p ∈ ((e :: es).zip (f :: fs)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false),
          InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) := by
      intro hne
      have hfil : ((e :: es).zip (f :: fs)).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false) =
          (es.zip fs).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false) := by
        cases e <;> simp at hne ⊢
      rw [hfil]
      iintro Hpins_tl' Hbs_tl' Hpins_hd
      isplitr [Hbs_tl']
      · have heq_l := reaf_optPinToks_congr_fn S γt ℓs
          (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p [e] +
            absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p es)
          (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p (e :: es))
          (fun ℓ_p => by simp [absProjBorrowsShrFracSum, Rat.add_assoc, Rat.zero_add])
        rw [← heq_l]
        iapply (reaf_optPinToks_add S γt
          (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p [e])
          (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p es)
          (fun ℓ_p => hpb_nn [e] ℓ_p) (fun ℓ_p => hpb_nn es ℓ_p) ℓs)
        iframe Hpins_hd Hpins_tl'
      · iexact Hbs_tl'
    cases e with
    | borrowShr ℓ ty =>
      simp only [List.zip_cons_cons, List.filter_cons, ↓reduceIte]
      have heq_l := reaf_optPinToks_congr_fn S γt ℓs
        (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p es)
        (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p (.borrowShr ℓ ty :: es))
        (fun ℓ_p => by simp [absProjBorrowsShrFracSum, Rat.zero_add])
      rw [← heq_l]
      isplitl [Hpins_tl]; · iexact Hpins_tl
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      iframe Hhd Hbs_tl
    | projBorrows σ ty R =>
      iapply (hstep_non rfl) $$ Hpins_tl Hbs_tl
      unfold InterpAbsEntryF InterpAbsEntry; dsimp only
      cases hg : Γ_symB.get? σ with
      | none =>
        iapply (reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by simp [absProjBorrowsShrFracSum, hg, Rat.add_zero])
        itrivial
      | some entry =>
        dsimp only
        icases Hhd with ⟨_, ⟨H1, H2⟩⟩
        ihave H1' := reaf_typedValShrTokBag_extract_optPinToks env.krate L S γt R ℓs hnd
          entry.fracMap entry.valSym entry.origTy $$ H1
        ihave H2' := reaf_symBInnerTokBag_extract_optPinToks env.krate L S γt R ℓs hnd entry $$ H2
        have heq_l := reaf_optPinToks_congr_fn S γt ℓs
          (fun ℓ_p => typedValShrFracSum env.krate L R entry.fracMap ℓ_p entry.valSym entry.origTy +
            symBInnerFracSum env.krate L R ℓ_p entry)
          (fun ℓ_p => absProjBorrowsShrFracSum env.krate Γ_symB L ℓ_p [.projBorrows σ ty R])
          (fun ℓ_p => by simp [absProjBorrowsShrFracSum, hg, Rat.add_zero])
        rw [← heq_l]
        iapply (reaf_optPinToks_add S γt
          (fun ℓ_p => typedValShrFracSum env.krate L R entry.fracMap ℓ_p entry.valSym entry.origTy)
          (fun ℓ_p => symBInnerFracSum env.krate L R ℓ_p entry)
          (fun ℓ_p => typedValShrFracSum_nonneg env.krate L R ℓ_p _ _ _)
          (fun ℓ_p => symBInnerFracSum_nonneg env.krate L R ℓ_p entry) ℓs)
        iframe H1' H2'
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | projLoans _ _ _ | symProj _ _ _ _ =>
      iapply (hstep_non rfl) $$ Hpins_tl Hbs_tl
      iapply (reaf_optPinToks_empty S γt _ ℓs fun ℓ_p _ => by simp [absProjBorrowsShrFracSum, Rat.add_zero])
      itrivial

private theorem reaf_optPinTok_split_le (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_p : LLBC.Loan) {q_sub q_tot : Rat} (hsub_nn : 0 ≤ q_sub) (hle : q_sub ≤ q_tot) :
    reafOptPinTok S γt ℓ_p q_tot ⊢@{IProp GF}
      reafOptPinTok S γt ℓ_p q_sub ∗ reafOptPinTok S γt ℓ_p (q_tot - q_sub) := by
  by_cases hs : 0 < q_sub
  · have ht : 0 < q_tot := by grind
    by_cases hrem : 0 < q_tot - q_sub
    · unfold reafOptPinTok; simp only [hs, ht, hrem, ↓reduceDIte]
      cases S.get? ℓ_p with
      | none => iintro %hf; exact False.elim hf
      | some pin =>
        have hsum : (⟨q_sub, hs⟩ : Qp) + ⟨q_tot - q_sub, hrem⟩ = ⟨q_tot, ht⟩ :=
          Subtype.ext (by dsimp only; grind)
        rw [← hsum]
        exact (pin.instFractionalTokOf γt ℓ_p).fractional _ _ |>.1
    · have h_eq : q_sub = q_tot := by grind
      subst h_eq
      have h0 : ¬ 0 < q_sub - q_sub := by grind
      unfold reafOptPinTok; simp only [hs, h0, ↓reduceDIte]
      iintro H; isplitl [H]; · iexact H
      · cases S.get? ℓ_p <;> itrivial
  · have hs0 : q_sub = 0 := by grind
    subst hs0
    have hns : ¬ (0 : Rat) < 0 := by decide
    have hsub0 : q_tot - 0 = q_tot := by grind
    rw [hsub0]; unfold reafOptPinTok; simp only [hns, ↓reduceDIte]
    iintro H; isplitr [H]
    · cases S.get? ℓ_p <;> itrivial
    · iexact H

private theorem reaf_split_optPinTok_list (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓ_p : LLBC.Loan) (f : LLBC.Loan → Rat) (hf_nn : ∀ r, 0 ≤ f r) :
    ∀ (rs : List LLBC.Loan) (q_tot : Rat),
      (rs.map f).sum ≤ q_tot →
      reafOptPinTok S γt ℓ_p q_tot ⊢@{IProp GF}
        [∗list] r ∈ rs, reafOptPinTok S γt ℓ_p (f r)
  | [], q_tot, _ => by
    iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | r :: rs, q_tot, hle => by
    simp only [List.map_cons, List.sum_cons] at hle
    have hrest_nn : 0 ≤ (rs.map f).sum := reaf_rat_sum_nonneg rs f (fun x _ => hf_nn x)
    have hr_le : f r ≤ q_tot := by grind
    have hrem_le : (rs.map f).sum ≤ q_tot - f r := by grind
    iintro Htok
    icases (reaf_optPinTok_split_le S γt ℓ_p (hf_nn r) hr_le) $$ Htok with ⟨Hhd, Hrem⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hhd]; · iexact Hhd
    · iapply (reaf_split_optPinTok_list S γt ℓ_p f hf_nn rs (q_tot - f r) hrem_le); iexact Hrem

private theorem reaf_rat_sum_map_add {α : Type} (xs : List α) (f g : α → Rat) :
    (xs.map fun r => f r + g r).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons _ _ ihr => simp only [List.map_cons, List.sum_cons, ihr]; grind

private theorem reaf_rat_filter_pos_sum_le {α β : Type} (ps : List (α × β))
    (f : α → Rat) (hnn : ∀ x, 0 ≤ f x) :
    ((ps.filter (fun p => decide (0 < f p.1))).map (f ∘ Prod.fst)).sum ≤
      ((ps.map Prod.fst).map f).sum := by
  induction ps with
  | nil => exact Rat.le_refl
  | cons p ps ihp =>
    by_cases hp : 0 < f p.1
    · simp only [List.filter_cons, decide_eq_true_eq, hp, ↓reduceIte, List.map_cons, List.sum_cons]
      dsimp only [Function.comp_apply]
      grind
    · simp only [List.filter_cons, decide_eq_true_eq, hp, ↓reduceIte, List.map_cons, List.sum_cons]
      have := hnn p.1
      grind

private theorem reaf_typedValShrFracSum_roots_le (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (ℓ_p : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy) (rs : List LLBC.Loan),
      rs.Nodup → (∀ r ∈ rs, L r = ℓ_p) →
      (rs.map fun r => typedValShrFracSum krate id R F r v τ).sum ≤
        typedValShrFracSum krate L R F ℓ_p v τ := by
  intro F v τ rs hnd hL
  have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy) (F₀ : BorShrFracMap),
      (∀ g ∈ gs, ∀ τ' F', (rs.map fun r => typedValShrFracSum krate id R F' r g τ').sum ≤
        typedValShrFracSum krate L R F' ℓ_p g τ') →
      (rs.map fun r => typedValShrFracSumList krate id R F₀ r k gs τs).sum ≤
        typedValShrFracSumList krate L R F₀ ℓ_p k gs τs := by
    intro k gs; induction gs generalizing k with
    | nil => intro τs _ _; cases τs <;> (rw [typedValShrFracSumList.eq_def, reaf_rat_sum_eq_zero rs _ fun _ _ => by rw [typedValShrFracSumList.eq_def]]; exact Rat.le_refl)
    | cons g gs ihg =>
      intro τs F₀ hih; cases τs with
      | nil => rw [typedValShrFracSumList.eq_def, reaf_rat_sum_eq_zero rs _ fun _ _ => by rw [typedValShrFracSumList.eq_def]]; exact Rat.le_refl
      | cons t ts =>
        rw [typedValShrFracSumList.eq_def (L := L)]; dsimp only
        have hadd : (rs.map fun r => typedValShrFracSumList krate id R F₀ r k (g :: gs) (t :: ts)).sum =
            (rs.map fun r => typedValShrFracSum krate id R (F₀.atIdx k) r g t).sum +
            (rs.map fun r => typedValShrFracSumList krate id R F₀ r (k + 1) gs ts).sum :=
          (reaf_rat_sum_eq rs _ (fun r => typedValShrFracSum krate id R (F₀.atIdx k) r g t +
              typedValShrFracSumList krate id R F₀ r (k + 1) gs ts)
            (fun r _ => by rw [typedValShrFracSumList.eq_def])).trans (reaf_rat_sum_map_add rs _ _)
        rw [hadd]
        have h1 := hih g (.head _) t (F₀.atIdx k)
        have h2 := ihg (k + 1) ts F₀ (fun z hz => hih z (.tail _ hz))
        grind
  suffices h : ∀ (v : SymVal) (τ : SymTy) (F : BorShrFracMap),
      (rs.map fun r => typedValShrFracSum krate id R F r v τ).sum ≤
        typedValShrFracSum krate L R F ℓ_p v τ from h v τ F
  intro v; induction v using SymVal.ind with
  | borrowShr ℓ ty_s =>
    intro τ F
    rw [typedValShrFracSum.eq_def]
    cases hτ : ovsStripPatterns τ with
    | ref ρ innerTy kd =>
      cases kd with
      | Mut =>
        rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ]]
        exact Rat.le_refl
      | Shared =>
        dsimp only
        by_cases hR : R.contains ρ = true
        · by_cases hℓp : L ℓ = ℓ_p
          · have hcond : (R.contains ρ && (L ℓ == ℓ_p)) = true := by
              simp only [hR, hℓp, beq_self_eq_true, Bool.and_self]
            simp only [hcond, ↓reduceIte]
            have hle_sum : ∀ (xs : List LLBC.Loan), xs.Nodup →
                (xs.map fun r => if ℓ == r then optQpVal (F.get? [] ℓ) else 0).sum ≤
                  optQpVal (F.get? [] ℓ) := by
              intro xs hnx; induction xs with
              | nil => exact optQpVal_nonneg _
              | cons x xs ih =>
                rw [List.nodup_cons] at hnx
                simp only [List.map_cons, List.sum_cons]
                by_cases hx : ℓ = x
                · subst hx
                  simp only [beq_self_eq_true, ↓reduceIte]
                  have hz : (xs.map fun r => if ℓ == r then optQpVal (F.get? [] ℓ) else 0).sum = 0 :=
                    reaf_rat_sum_eq_zero xs _ fun y hy => by
                      have hne : ℓ ≠ y := fun he => hnx.1 (he ▸ hy)
                      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
                  rw [hz, Rat.add_zero]
                  exact Rat.le_refl
                · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]
                  exact ih hnx.2
            rw [reaf_rat_sum_eq rs _ (fun r => if ℓ == r then optQpVal (F.get? [] ℓ) else 0)
              (fun r _ => by
                rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ]
                simp only [hR, Bool.true_and, id])]
            exact hle_sum rs hnd
          · have hcond : (R.contains ρ && (L ℓ == ℓ_p)) = false := by
              simp [beq_false_of_ne hℓp]
            simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            have hz : (rs.map fun r => typedValShrFracSum krate id R F r (.borrowShr ℓ ty_s) τ).sum = 0 :=
              reaf_rat_sum_eq_zero rs _ fun r hr => by
                rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ]
                have hne : ℓ ≠ r := fun he => hℓp (he ▸ hL r hr)
                simp [id, beq_false_of_ne hne]
            rw [hz]; exact Rat.le_refl
        · have hRf : R.contains ρ = false := Bool.eq_false_iff.mpr hR
          have hcond : (R.contains ρ && (L ℓ == ℓ_p)) = false := by simp only [hRf, Bool.false_and]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          have hz : (rs.map fun r => typedValShrFracSum krate id R F r (.borrowShr ℓ ty_s) τ).sum = 0 :=
            reaf_rat_sum_eq_zero rs _ fun r _ => by
              rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ]
              simp only [hRf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hz]; exact Rat.le_refl
    | _ =>
      have hz : (rs.map fun r => typedValShrFracSum krate id R F r (.borrowShr ℓ ty_s) τ).sum = 0 :=
        reaf_rat_sum_eq_zero rs _ fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ]
      rw [hz]; exact Rat.le_refl
  | box inner ih =>
    intro τ F
    rw [typedValShrFracSum.eq_def]
    cases hτ : ovsStripPatterns τ with
    | box iTy =>
      rw [reaf_rat_sum_eq rs _ (fun r => typedValShrFracSum krate id R F.atInner r inner iTy)
        (fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ])]
      exact ih iTy F.atInner
    | _ =>
      rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ]]
      exact Rat.le_refl
  | tuple fs ih =>
    intro τ F
    rw [typedValShrFracSum.eq_def]
    cases hτ : ovsStripPatterns τ with
    | tuple τs =>
      rw [reaf_rat_sum_eq rs _ (fun r => typedValShrFracSumList krate id R F r 0 fs τs)
        (fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ])]
      exact hlist 0 fs τs F ih
    | adt id' rs' ts' cs' trs' =>
      dsimp only
      cases hf : structFieldSymTys? krate id' rs' ts' cs' trs' with
      | none =>
        rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ]; simp [hf]]
        exact Rat.le_refl
      | some fTys =>
        rw [reaf_rat_sum_eq rs _ (fun r => typedValShrFracSumList krate id R F r 0 fs fTys)
          (fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ]; simp [hf])]
        exact hlist 0 fs fTys F ih
    | _ =>
      rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ]]
      exact Rat.le_refl
  | variant tyId vid disc fs ih =>
    intro τ F
    rw [typedValShrFracSum.eq_def]
    cases hτ : ovsStripPatterns τ with
    | adt tyId' rs' ts' cs' trs' =>
      dsimp only; by_cases htid : (tyId == tyId') = true
      · simp only [htid, ↓reduceIte]
        cases hv : enumVariantFieldSymTys? krate tyId vid disc rs' ts' cs' trs' with
        | none =>
          rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ]; simp [htid, hv]]
          exact Rat.le_refl
        | some vTys =>
          rw [reaf_rat_sum_eq rs _ (fun r => typedValShrFracSumList krate id R F r 0 fs vTys)
            (fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ]; simp [htid, hv])]
          exact hlist 0 fs vTys F ih
      · have hf : (tyId == tyId') = false := Bool.eq_false_iff.mpr htid
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ]; simp [hf]]
        exact Rat.le_refl
    | _ =>
      rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ]]
      exact Rat.le_refl
  | array _ es ih =>
    intro τ F
    rw [typedValShrFracSum.eq_def]
    cases hτ : ovsStripPatterns τ with
    | array el' _ =>
      rw [reaf_rat_sum_eq rs _ (fun r => typedValShrFracSumList krate id R F r 0 es (List.replicate es.length el'))
        (fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ])]
      exact hlist 0 es _ F ih
    | _ =>
      rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ]]
      exact Rat.le_refl
  | slice _ es ih =>
    intro τ F
    rw [typedValShrFracSum.eq_def]
    cases hτ : ovsStripPatterns τ with
    | slice el' | array el' _ =>
      rw [reaf_rat_sum_eq rs _ (fun r => typedValShrFracSumList krate id R F r 0 es (List.replicate es.length el'))
        (fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ])]
      exact hlist 0 es _ F ih
    | _ =>
      rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [typedValShrFracSum.eq_def]; dsimp only; rw [hτ]]
      exact Rat.le_refl
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowRes _ _
  | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro τ F
    rw [typedValShrFracSum.eq_def, reaf_rat_sum_eq_zero rs _ fun r _ => by rw [typedValShrFracSum.eq_def]]
    exact Rat.le_refl

private theorem reaf_symBInnerFracSumCore_roots_le (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (ℓ_p : LLBC.Loan) (rs : List LLBC.Loan) (hnd : rs.Nodup) (hL : ∀ r ∈ rs, L r = ℓ_p) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      (rs.map fun r => symBInnerFracSumCore krate id R r snap v_sym τ).sum ≤
        symBInnerFracSumCore krate L R ℓ_p snap v_sym τ := by
  intro snap
  induction snap using SymBInnerSnap.ind with
  | none =>
    intro v_sym τ
    rw [symBInnerFracSumCore.eq_def, reaf_rat_sum_eq_zero rs _ fun _ _ => by rw [symBInnerFracSumCore.eq_def]]
    exact Rat.le_refl
  | shr v_in F_in sub _ _ _ ih =>
    intro v_sym τ
    rw [symBInnerFracSumCore.eq_def (L := L)]; dsimp only
    cases hτ : ovsStripPatterns τ with
    | ref _ innerTy rk =>
      cases rk with
      | Mut =>
        rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]]
        exact Rat.le_refl
      | Shared =>
        dsimp only
        have hadd : (rs.map fun r => symBInnerFracSumCore krate id R r (.shr v_in F_in sub ‹_› ‹_› ‹_›) v_sym τ).sum =
            (rs.map fun r => typedValShrFracSum krate id R F_in r v_in innerTy).sum +
            (rs.map fun r => symBInnerFracSumCore krate id R r sub v_in innerTy).sum := by
          rw [reaf_rat_sum_eq rs _ (fun r => typedValShrFracSum krate id R F_in r v_in innerTy +
              symBInnerFracSumCore krate id R r sub v_in innerTy)
            (fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ])]
          exact reaf_rat_sum_map_add rs _ _
        rw [hadd]
        have ha := reaf_typedValShrFracSum_roots_le krate L R ℓ_p F_in v_in innerTy rs hnd hL
        have hb := ih v_in innerTy
        grind
    | _ =>
      rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]]
      exact Rat.le_refl
  | fields ss ih =>
    intro v_sym τ
    have hlist : ∀ (xs : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ x ∈ xs, ∀ w t, (rs.map fun r => symBInnerFracSumCore krate id R r x w t).sum ≤
          symBInnerFracSumCore krate L R ℓ_p x w t) →
        (rs.map fun r => symBInnerFracSumListCore krate id R r xs fs τs).sum ≤
          symBInnerFracSumListCore krate L R ℓ_p xs fs τs := by
      intro xs; induction xs with
      | nil => intro fs τs _; cases fs <;> cases τs <;> (rw [symBInnerFracSumListCore.eq_def, reaf_rat_sum_eq_zero rs _ fun _ _ => by rw [symBInnerFracSumListCore.eq_def]]; exact Rat.le_refl)
      | cons x xs ihx =>
        intro fs τs hih; cases fs with
        | nil => cases τs <;> (rw [symBInnerFracSumListCore.eq_def, reaf_rat_sum_eq_zero rs _ fun _ _ => by rw [symBInnerFracSumListCore.eq_def]]; exact Rat.le_refl)
        | cons f fs => cases τs with
          | nil => rw [symBInnerFracSumListCore.eq_def, reaf_rat_sum_eq_zero rs _ fun _ _ => by rw [symBInnerFracSumListCore.eq_def]]; exact Rat.le_refl
          | cons t ts =>
            rw [symBInnerFracSumListCore.eq_def (L := L)]
            have hadd : (rs.map fun r => symBInnerFracSumListCore krate id R r (x :: xs) (f :: fs) (t :: ts)).sum =
                (rs.map fun r => symBInnerFracSumCore krate id R r x f t).sum +
                (rs.map fun r => symBInnerFracSumListCore krate id R r xs fs ts).sum := by
              rw [reaf_rat_sum_eq rs _ (fun r => symBInnerFracSumCore krate id R r x f t +
                  symBInnerFracSumListCore krate id R r xs fs ts)
                (fun r _ => by rw [symBInnerFracSumListCore.eq_def])]
              exact reaf_rat_sum_map_add rs _ _
            rw [hadd]
            have h1 := hih x (.head _) f t
            have h2 := ihx fs ts fun z hz => hih z (.tail _ hz)
            grind
    rw [symBInnerFracSumCore.eq_def (L := L)]; dsimp only
    cases v_sym with
    | box inner =>
      cases hτ : ovsStripPatterns τ with
      | box innerTy =>
        dsimp only
        cases ss with
        | nil =>
          rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]]
          exact Rat.le_refl
        | cons s ss' => cases ss' with
          | nil =>
            rw [reaf_rat_sum_eq rs _ (fun r => symBInnerFracSumCore krate id R r s inner innerTy)
              (fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ])]
            exact ih s (.head _) inner innerTy
          | cons _ _ =>
            rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]]
            exact Rat.le_refl
      | _ => rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]]; exact Rat.le_refl
    | borrowMut ℓ_m inner =>
      cases hτ : ovsStripPatterns τ with
      | ref _ innerTy k =>
        cases k with
        | Shared =>
          rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]]
          exact Rat.le_refl
        | Mut =>
          dsimp only
          cases ss with
          | nil =>
            rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]]
            exact Rat.le_refl
          | cons s ss' => cases ss' with
            | nil =>
              rw [reaf_rat_sum_eq rs _ (fun r => symBInnerFracSumCore krate id R r s inner innerTy)
                (fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ])]
              exact ih s (.head _) inner innerTy
            | cons _ _ =>
              rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]]
              exact Rat.le_refl
      | _ => rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]]; exact Rat.le_refl
    | tuple fs =>
      cases hτ : ovsStripPatterns τ with
      | tuple τs =>
        dsimp only; by_cases hl : (ss.length == fs.length && fs.length == τs.length) = true
        · simp only [hl, ↓reduceIte]
          rw [reaf_rat_sum_eq rs _ (fun r => symBInnerFracSumListCore krate id R r ss fs τs)
            (fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]; simp [hl])]
          exact hlist ss fs τs ih
        · have hlf := Bool.eq_false_iff.mpr hl
          simp only [hlf, Bool.false_eq_true, ↓reduceIte]
          rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]; simp [hlf]]
          exact Rat.le_refl
      | adt id' rs' ts' cs' trs' =>
        dsimp only
        cases hf : structFieldSymTys? krate id' rs' ts' cs' trs' with
        | none =>
          rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]; simp [hf]]
          exact Rat.le_refl
        | some fTys =>
          dsimp only; by_cases hl : (ss.length == fs.length && fs.length == fTys.length) = true
          · simp only [hl, ↓reduceIte]
            rw [reaf_rat_sum_eq rs _ (fun r => symBInnerFracSumListCore krate id R r ss fs fTys)
              (fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]; simp [hf, hl])]
            exact hlist ss fs fTys ih
          · have hlf := Bool.eq_false_iff.mpr hl
            simp only [hlf, Bool.false_eq_true, ↓reduceIte]
            rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]; simp [hf, hlf]]
            exact Rat.le_refl
      | _ => rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]]; exact Rat.le_refl
    | variant tyId vid disc fs =>
      cases hτ : ovsStripPatterns τ with
      | adt tyId' rs' ts' cs' trs' =>
        dsimp only; by_cases htid : (tyId == tyId') = true
        · simp only [htid, ↓reduceIte]
          cases hen : enumVariantFieldSymTys? krate tyId vid disc rs' ts' cs' trs' with
          | none =>
            rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]; simp [htid, hen]]
            exact Rat.le_refl
          | some vTys =>
            dsimp only; by_cases hl : (ss.length == fs.length && fs.length == vTys.length) = true
            · simp only [hl, ↓reduceIte]
              rw [reaf_rat_sum_eq rs _ (fun r => symBInnerFracSumListCore krate id R r ss fs vTys)
                (fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]; simp [htid, hen, hl])]
              exact hlist ss fs vTys ih
            · have hlf := Bool.eq_false_iff.mpr hl
              simp only [hlf, Bool.false_eq_true, ↓reduceIte]
              rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]; simp [htid, hen, hlf]]
              exact Rat.le_refl
        · have htf := Bool.eq_false_iff.mpr htid
          simp only [htf, Bool.false_eq_true, ↓reduceIte]
          rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]; simp [htf]]
          exact Rat.le_refl
      | _ => rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]]; exact Rat.le_refl
    | array elemTy es =>
      cases hτ : ovsStripPatterns τ with
      | array elemTy' _ =>
        dsimp only; by_cases hl : (ss.length == es.length) = true
        · simp only [hl, ↓reduceIte]
          rw [reaf_rat_sum_eq rs _ (fun r => symBInnerFracSumListCore krate id R r ss es (List.replicate es.length elemTy'))
            (fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]; simp [hl])]
          exact hlist ss es (List.replicate es.length elemTy') ih
        · have hlf := Bool.eq_false_iff.mpr hl
          simp only [hlf, Bool.false_eq_true, ↓reduceIte]
          rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]; simp [hlf]]
          exact Rat.le_refl
      | _ => rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]]; exact Rat.le_refl
    | slice elemTy es =>
      cases hτ : ovsStripPatterns τ with
      | slice elemTy' | array elemTy' _ =>
        dsimp only; by_cases hl : (ss.length == es.length) = true
        · simp only [hl, ↓reduceIte]
          rw [reaf_rat_sum_eq rs _ (fun r => symBInnerFracSumListCore krate id R r ss es (List.replicate es.length elemTy'))
            (fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]; simp [hl])]
          exact hlist ss es (List.replicate es.length elemTy') ih
        · have hlf := Bool.eq_false_iff.mpr hl
          simp only [hlf, Bool.false_eq_true, ↓reduceIte]
          rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]; simp [hlf]]
          exact Rat.le_refl
      | _ => rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]; dsimp only; rw [hτ]]; exact Rat.le_refl
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _
    | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      cases hτ : ovsStripPatterns τ <;> (
        rw [reaf_rat_sum_eq_zero rs _ fun r _ => by rw [symBInnerFracSumCore.eq_def]]
        exact Rat.le_refl)

theorem reaf_absProjBorrowsShrFracSum_roots_le (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) (es : List AbsProjEntry)
    (rs : List LLBC.Loan) (hnd : rs.Nodup) (hL : ∀ r ∈ rs, L r = ℓ_p) :
    (rs.map fun r => absProjBorrowsShrFracSum krate Γ_symB id r es).sum ≤
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_p es := by
  induction es with
  | nil => simp [absProjBorrowsShrFracSum, reaf_rat_sum_eq_zero]
  | cons e es ih =>
    have hcons : ∀ (L₀ : LLBC.Loan → LLBC.Loan) (ℓ₀ : LLBC.Loan),
        absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ₀ (e :: es) =
          absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ₀ [e] + absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ₀ es := by
      intro L₀ ℓ₀; simp [absProjBorrowsShrFracSum, Rat.add_zero]
    rw [hcons L ℓ_p]
    have hsplit : (rs.map fun r => absProjBorrowsShrFracSum krate Γ_symB id r (e :: es)).sum =
        (rs.map fun r => absProjBorrowsShrFracSum krate Γ_symB id r [e]).sum +
        (rs.map fun r => absProjBorrowsShrFracSum krate Γ_symB id r es).sum :=
      (reaf_rat_sum_eq rs _ _ (fun r _ => hcons id r)).trans (reaf_rat_sum_map_add rs _ _)
    rw [hsplit]
    have h1 : (rs.map fun r => absProjBorrowsShrFracSum krate Γ_symB id r [e]).sum ≤
        absProjBorrowsShrFracSum krate Γ_symB L ℓ_p [e] := by
      cases e with
      | projBorrows σ _ R =>
        simp only [absProjBorrowsShrFracSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
        cases hg : Γ_symB.get? σ with
        | none => simp [reaf_rat_sum_eq_zero]
        | some entry =>
          dsimp only
          have ha := reaf_typedValShrFracSum_roots_le krate L R ℓ_p entry.fracMap entry.valSym entry.origTy rs hnd hL
          have hb : (rs.map fun r => symBInnerFracSum krate id R r entry).sum ≤
              symBInnerFracSum krate L R ℓ_p entry :=
            reaf_symBInnerFracSumCore_roots_le krate L R ℓ_p rs hnd hL entry.inner entry.valSym entry.origTy
          have hadd_r : (rs.map fun r => typedValShrFracSum krate id R entry.fracMap r entry.valSym entry.origTy +
              symBInnerFracSum krate id R r entry).sum =
              (rs.map fun r => typedValShrFracSum krate id R entry.fracMap r entry.valSym entry.origTy).sum +
              (rs.map fun r => symBInnerFracSum krate id R r entry).sum :=
            reaf_rat_sum_map_add rs _ _
          rw [hadd_r]; grind
      | _ =>
        simp only [absProjBorrowsShrFracSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
        rw [reaf_rat_sum_eq_zero rs _ fun _ _ => rfl]; exact Rat.le_refl
    grind

theorem reaf_perm_filter {α : Type} (p : α → Bool) :
    ∀ xs : List α, xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => .nil
  | x :: xs => by
    have ih := reaf_perm_filter p xs
    cases hp : p x with
    | true =>
      simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact .cons x ih
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons x ih).trans List.perm_middle.symm

theorem reaf_split_pbSum_absLedger (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (es : List AbsProjEntry) :
    let pbPhys : LLBC.Loan → Rat := fun ℓ_p => absProjBorrowsShrFracSum krate Γ_symB L ℓ_p es
    let pbSym : LLBC.Loan → Rat := fun ℓ_r => absProjBorrowsShrFracSum krate Γ_symB id ℓ_r es
    ∀ (ps : List (LLBC.Loan × LLBC.Loan)) (xs : List LLBC.Loan),
      (ps.map Prod.fst).Nodup →
      (∀ p ∈ ps, L p.1 = p.2) →
      (∀ p ∈ ps, 0 < pbSym p.1 → p.2 ∈ xs) →
      xs.Nodup →
      (∀ ℓ_r, 0 ≤ pbSym ℓ_r) →
      (∀ ℓ_p, 0 ≤ pbPhys ℓ_p) →
      ([∗list] ℓ_p ∈ xs, reafOptPinTok S γt ℓ_p (pbPhys ℓ_p)) ⊢@{IProp GF}
        ([∗list] p ∈ ps.filter (fun p => decide (0 < pbSym p.1)),
          reafOptPinTok S γt p.2 (pbSym p.1)) := by
  intro pbPhys pbSym ps xs hnd_ps hL_ps hcov_xs hnd_xs hsym_nn _hphys_nn
  induction xs generalizing ps with
  | nil =>
    have hnil : ps.filter (fun p => decide (0 < pbSym p.1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp hd
      have hm := hcov_xs p hp (decide_eq_true_eq.mp hd)
      cases hm
    rw [hnil]
    iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons ℓ_p xs' ih =>
    rw [List.nodup_cons] at hnd_xs
    let ps_here := ps.filter (fun p => p.2 == ℓ_p)
    let ps_rest := ps.filter (fun p => p.2 != ℓ_p)
    have hperm_ps : (ps.filter (fun p => decide (0 < pbSym p.1))).Perm
        (ps_here.filter (fun p => decide (0 < pbSym p.1)) ++
         ps_rest.filter (fun p => decide (0 < pbSym p.1))) := by
      have hp := reaf_perm_filter (fun p : LLBC.Loan × LLBC.Loan => p.2 == ℓ_p)
        (ps.filter (fun p => decide (0 < pbSym p.1)))
      have h1 : (ps.filter (fun p => decide (0 < pbSym p.1))).filter (fun p => p.2 == ℓ_p) =
          ps_here.filter (fun p => decide (0 < pbSym p.1)) := by
        rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun p _ => Bool.and_comm _ _
      have h2 : (ps.filter (fun p => decide (0 < pbSym p.1))).filter (fun p => !(p.2 == ℓ_p)) =
          ps_rest.filter (fun p => decide (0 < pbSym p.1)) := by
        rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun p _ => Bool.and_comm _ _
      rwa [h1, h2] at hp
    iintro Hxs
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hxs with ⟨Hhd, Htl⟩
    have hnd_here : (ps_here.map Prod.fst).Nodup := hnd_ps.sublist (List.filter_sublist.map Prod.fst)
    have hL_here : ∀ r ∈ ps_here.map Prod.fst, L r = ℓ_p := fun r hr => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      exact (hL_ps p (List.mem_filter.mp hp).1).trans (beq_iff_eq.mp (List.mem_filter.mp hp).2)
    have hle_sum : ((ps_here.map Prod.fst).map pbSym).sum ≤ pbPhys ℓ_p :=
      reaf_absProjBorrowsShrFracSum_roots_le krate Γ_symB L ℓ_p es (ps_here.map Prod.fst) hnd_here hL_here
    have hsub_pos : ((ps_here.filter (fun p => decide (0 < pbSym p.1))).map (pbSym ∘ Prod.fst)).sum ≤
        ((ps_here.map Prod.fst).map pbSym).sum :=
      reaf_rat_filter_pos_sum_le ps_here pbSym hsym_nn
    have htok_here : reafOptPinTok S γt ℓ_p (pbPhys ℓ_p) ⊢@{IProp GF}
        ([∗list] p ∈ ps_here.filter (fun p => decide (0 < pbSym p.1)),
          reafOptPinTok S γt p.2 (pbSym p.1)) := by
      refine (reaf_split_optPinTok_list S γt ℓ_p pbSym hsym_nn
        ((ps_here.filter (fun p => decide (0 < pbSym p.1))).map Prod.fst) (pbPhys ℓ_p)
        (by rw [List.map_map]; grind)).trans ?_
      rw [BigSepL.bigSepL_map]
      apply BigSepL.bigSepL_mono; intro _ p hm
      have hp_mem := (List.mem_filter.mp (List.mem_of_getElem? hm)).1
      have heq_p : p.2 = ℓ_p := beq_iff_eq.mp (List.mem_filter.mp hp_mem).2
      rw [heq_p]
    ihave Hhere := htok_here $$ Hhd
    have hcov_rest : ∀ p ∈ ps_rest, 0 < pbSym p.1 → p.2 ∈ xs' := fun p hp hpos => by
      have hm := List.mem_filter.mp hp
      have hm_xs := hcov_xs p hm.1 hpos
      rcases List.mem_cons.mp hm_xs with rfl | htl
      · simp at hm
      · exact htl
    ihave Hrest := ih ps_rest (hnd_ps.sublist (List.filter_sublist.map Prod.fst))
      (fun p hp => hL_ps p (List.mem_filter.mp hp).1) hcov_rest hnd_xs.2 $$ Htl
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm_ps.symm).1
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    iframe Hhere Hrest

private theorem reaf_perm_absEntryFrac_partition (ps : List (AbsProjEntry × AbsEntryFrac)) :
    ps.Perm
      (ps.filter (fun p => !p.1.isActiveLoan) ++
       (ps.filter (fun p => p.1.isLoanShr) ++
        ps.filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr))) := by
  have h1 := reaf_perm_filter (fun p : AbsProjEntry × AbsEntryFrac => !p.1.isActiveLoan) ps
  have h2 := reaf_perm_filter (fun p : AbsProjEntry × AbsEntryFrac => p.1.isLoanShr)
    (ps.filter (fun p => !(!p.1.isActiveLoan)))
  have hf1 : (ps.filter (fun p => !(!p.1.isActiveLoan))).filter (fun p => p.1.isLoanShr) =
      ps.filter (fun p => p.1.isLoanShr) := by
    rw [List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    cases p.1 <;> simp [AbsProjEntry.isActiveLoan, AbsProjEntry.isLoanShr]
  have hf2 : (ps.filter (fun p => !(!p.1.isActiveLoan))).filter (fun p => !p.1.isLoanShr) =
      ps.filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr) := by
    rw [List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    simp [Bool.and_comm]
  rw [hf1, hf2] at h2
  exact h1.trans (h2.append_left _)

theorem reaf_abs_sums_eq_of_zip_filter (ownsSnap : LLBC.Loan → Bool) (krate : Crate)
    (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    {B B₀ : RegionAbs} {fs fs₀ : List AbsEntryFrac}
    (hlen : B.entries.length = fs.length) (hlen₀ : B₀.entries.length = fs₀.length)
    (hnon : (B.entries.zip fs).filter (fun (e, _) => !e.isActiveLoan) =
      (B₀.entries.zip fs₀).filter (fun (e, _) => !e.isActiveLoan))
    (hshr : (B.entries.zip fs).filter (fun (e, _) => e.isLoanShr) =
      (B₀.entries.zip fs₀).filter (fun (e, _) => e.isLoanShr)) :
    absEntriesShrFracSum ownsSnap L B.entries fs ℓ_phys =
      absEntriesShrFracSum ownsSnap L B₀.entries fs₀ ℓ_phys ∧
    absEntriesSymBShrFracSum ownsSnap Γ_symB L B.entries fs ℓ_phys =
      absEntriesSymBShrFracSum ownsSnap Γ_symB L B₀.entries fs₀ ℓ_phys ∧
    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys B.entries =
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys B₀.entries ∧
    absEntriesResFracSum ownsSnap L B.entries fs ℓ_phys =
      absEntriesResFracSum ownsSnap L B₀.entries fs₀ ℓ_phys := by
  have hsum_zip : ∀ (g : AbsProjEntry × AbsEntryFrac → Rat),
      (∀ p : AbsProjEntry × AbsEntryFrac, p.1.isActiveLoan = true → p.1.isLoanShr = false → g p = 0) →
      ((B.entries.zip fs).map g).sum = ((B₀.entries.zip fs₀).map g).sum := fun g h0 => by
    have h1 := reaf_perm_sum_eq g (reaf_perm_absEntryFrac_partition (B.entries.zip fs))
    have h2 := reaf_perm_sum_eq g (reaf_perm_absEntryFrac_partition (B₀.entries.zip fs₀))
    rw [h1, h2, List.map_append, List.sum_append, List.map_append, List.sum_append,
        List.map_append, List.sum_append, List.map_append, List.sum_append,
        hnon, hshr]
    have hz : ∀ ps : List (AbsProjEntry × AbsEntryFrac),
        ((ps.filter (fun p => p.1.isActiveLoan && !p.1.isLoanShr)).map g).sum = 0 := fun ps =>
      reaf_rat_sum_eq_zero _ _ fun p hp => by
        have hm := (List.mem_filter.mp hp).2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
        exact h0 p hm.1 hm.2
    rw [hz (B.entries.zip fs), hz (B₀.entries.zip fs₀)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hsum_zip (fun p => absEntryFracVal ownsSnap L ℓ_phys p.1 p.2) fun ⟨e, f⟩ ha hns => by
      cases e <;> simp [AbsProjEntry.isActiveLoan, AbsProjEntry.isLoanShr] at ha hns <;> cases f <;> rfl
  · exact hsum_zip (fun p => absEntrySymBShrFracVal ownsSnap Γ_symB L ℓ_phys p.1 p.2) fun ⟨e, f⟩ ha hns => by
      cases e <;> simp [AbsProjEntry.isActiveLoan, AbsProjEntry.isLoanShr] at ha hns <;> cases f <;> rfl
  · have hzip_fst : ∀ (xs : List AbsProjEntry) (ys : List AbsEntryFrac),
        xs.length = ys.length → (xs.zip ys).map Prod.fst = xs := by
      intro xs ys h; induction xs generalizing ys with
      | nil => cases ys <;> simp at h ⊢
      | cons x xs ih => cases ys with | nil => simp at h | cons y ys => simp [ih ys (by simpa using h)]
    unfold absProjBorrowsShrFracSum
    rw [← hzip_fst B.entries fs hlen, ← hzip_fst B₀.entries fs₀ hlen₀, List.map_map, List.map_map]
    exact hsum_zip _ fun ⟨e, _⟩ ha hns => by
      cases e <;> simp [AbsProjEntry.isActiveLoan, AbsProjEntry.isLoanShr] at ha hns ⊢
  · exact hsum_zip (fun p => absEntryResFracVal ownsSnap L ℓ_phys p.1 p.2) fun ⟨e, f⟩ ha hns => by
      cases e <;> simp [AbsProjEntry.isActiveLoan, AbsProjEntry.isLoanShr] at ha hns <;> cases f <;> rfl

theorem reaf_absEntries_sums_A_flat (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, e.isActiveLoan = false) →
      (∀ ℓ v, .borrowMut ℓ v ∈ es → v.hasLoans = false ∧ v.hasBorrows = false) →
      InterpAbsEntriesF env L Γ Γ_symB S γt es fs ⊢@{IProp GF}
        ⌜∀ (owns₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan),
          absEntriesSymBShrFracSum owns₀ Γ_symB L₀ es fs ℓ_phys = 0 ∧
          absEntriesResFracSum owns₀ L₀ es fs ℓ_phys = 0 ∧
          absEntriesShrFracSum owns₀ L₀ es fs ℓ_phys =
            (((es.zip fs).filter (fun p => match p.1 with | .borrowShr _ _ => true | _ => false)).map
              (fun p => match p.1, p.2 with
                | .borrowShr ℓ _, .shr q => if L₀ ℓ == ℓ_phys then q.val else 0
                | _, _ => 0)).sum⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt es fs
  | [], fs, _, _ => by
    iintro H
    icases InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt [] fs $$ H with %hl
    cases fs with | cons _ _ => simp at hl | nil =>
      isplitr
      · ipureintro; intro owns₀ L₀ ℓ_phys
        simp [absEntriesSymBShrFracSum, absEntriesResFracSum, absEntriesShrFracSum]
      · iexact H
  | e :: es, [], _, _ => by
    iintro H
    icases InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt (e :: es) [] $$ H with %hl
    simp at hl
  | e :: es, f :: fs, hnl, hcl => by
    iintro H
    icases (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e es f fs).1 $$ H with ⟨Hhd, Htl⟩
    icases reaf_absEntries_sums_A_flat env L Γ Γ_symB S γt es fs
      (fun g hg => hnl g (.tail _ hg)) (fun ℓ v hg => hcl ℓ v (.tail _ hg)) $$ Htl with ⟨%hih, Htl'⟩
    have he_nl := hnl e (.head _)
    have hstep : InterpAbsEntryF env L Γ Γ_symB S γt e f ⊢@{IProp GF}
        ⌜∀ (owns₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan),
          absEntrySymBShrFracVal owns₀ Γ_symB L₀ ℓ_phys e f = 0 ∧
          absEntryResFracVal owns₀ L₀ ℓ_phys e f = 0 ∧
          absEntryFracVal owns₀ L₀ ℓ_phys e f =
            (match e, f with
             | .borrowShr ℓ _, .shr q => if L₀ ℓ == ℓ_phys then q.val else 0
             | _, _ => 0)⌝ ∗
        InterpAbsEntryF env L Γ Γ_symB S γt e f := by
      cases e with
      | loanShr _ _ | loanMut _ _ | projLoans _ _ _ => simp [AbsProjEntry.isActiveLoan] at he_nl
      | projBorrows _ _ _ =>
        unfold InterpAbsEntryF; iintro ⟨%hf, H'⟩; subst hf
        isplitr; · ipureintro; intro _ _ _; exact ⟨rfl, rfl, rfl⟩
        isplitr; · ipureintro; rfl
        iexact H'
      | symProj _ _ _ _ =>
        unfold InterpAbsEntryF; iintro ⟨%hf, H'⟩; subst hf
        isplitr; · ipureintro; intro _ _ _; exact ⟨rfl, rfl, rfl⟩
        isplitr; · ipureintro; rfl
        iexact H'
      | borrowShr ℓ ty =>
        unfold InterpAbsEntryF; dsimp only
        cases hp : S.get? (L ℓ) with
        | none => iintro %hf; cases hf
        | some pin =>
          cases f with
          | none | sub _ => iintro %hf; cases hf
          | parked =>
            iintro H'
            isplitr; · ipureintro; intro _ _ ℓ_phys; exact ⟨rfl, rfl, rfl⟩
            iexact H'
          | shr q =>
            iintro H'
            isplitr; · ipureintro; intro _ _ ℓ_phys; exact ⟨rfl, rfl, rfl⟩
            iexact H'
      | borrowMut ℓ v =>
        have hvb := hcl ℓ v (.head _)
        have hv_nolb : v.hasNoLoansOrBorrows = true := by simp [SymVal.hasNoLoansOrBorrows, hvb.1, hvb.2]
        have hv_nosb : v.hasNoSymB = true := by
          have aux : ∀ w : SymVal, w.hasLoans = false → w.hasBorrows = false → w.hasNoSymB = true := fun w hl hb => by
            induction w using SymVal.ind with
            | symB _ _ => simp [SymVal.hasBorrows] at hb
            | box _ ih =>
              simp only [SymVal.hasNoSymB]
              exact ih (by simpa [SymVal.hasLoans] using hl) (by simpa [SymVal.hasBorrows] using hb)
            | borrowMut _ _ ih => simp [SymVal.hasBorrows] at hb
            | loanShr _ _ _ => simp [SymVal.hasLoans] at hl
            | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
              rw [SymVal.hasLoans, List.any_eq_false] at hl
              rw [SymVal.hasBorrows, List.any_eq_false] at hb
              rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false]
              intro ⟨g, hg⟩ _; dsimp only
              have hg1 : g.hasLoans = false := Bool.eq_false_iff.mpr fun ht => hl ⟨g, hg⟩ (List.mem_attach _ _) (by simpa using ht)
              have hg2 : g.hasBorrows = false := Bool.eq_false_iff.mpr fun ht => hb ⟨g, hg⟩ (List.mem_attach _ _) (by simpa using ht)
              simp [ih g hg hg1 hg2]
            | _ => simp [SymVal.hasNoSymB]
          exact aux v hvb.1 hvb.2
        have hsum0 : ∀ (owns₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan),
            absEntrySymBShrFracVal owns₀ Γ_symB L₀ ℓ_phys (.borrowMut ℓ v) f = 0 ∧
            absEntryResFracVal owns₀ L₀ ℓ_phys (.borrowMut ℓ v) f = 0 ∧
            absEntryFracVal owns₀ L₀ ℓ_phys (.borrowMut ℓ v) f = 0 := fun owns₀ L₀ ℓ_phys => by
          cases f with
          | none | parked | shr _ => cases v <;> exact ⟨rfl, rfl, rfl⟩
          | sub F_in =>
            have h0_1 := valShrFracSum_zero_of_noLB owns₀ L₀ ℓ_phys F_in v hv_nolb
            have h0_2 : valResFracSum owns₀ L₀ F_in ℓ_phys v = 0 := by
              have aux : ∀ (w : SymVal) (F' : BorShrFracMap), w.hasBorrows = false →
                  valResFracSum owns₀ L₀ F' ℓ_phys w = 0 := fun w F' hb => by
                induction w using SymVal.ind generalizing F' with
                | borrowRes _ _ | borrowMut _ _ | borrowShr _ _ | borrowFake _ | symB _ _ =>
                  simp [SymVal.hasBorrows] at hb
                | box _ ih =>
                  rw [valResFracSum.eq_def]; dsimp only
                  exact ih F'.atInner (by simpa [SymVal.hasBorrows] using hb)
                | loanShr _ _ ih =>
                  rw [valResFracSum.eq_def]; dsimp only
                  split
                  · rfl
                  · exact ih F'.atInner (by simpa [SymVal.hasBorrows] using hb)
                | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
                  rw [valResFracSum.eq_def]; dsimp only
                  rw [SymVal.hasBorrows, List.any_eq_false] at hb
                  have hm : ∀ g ∈ fs, ∀ F_g, valResFracSum owns₀ L₀ F_g ℓ_phys g = 0 := fun g hg F_g =>
                    ih g hg F_g (Bool.eq_false_iff.mpr fun ht => hb ⟨g, hg⟩ (List.mem_attach _ _) (by simpa using ht))
                  clear hb
                  have hlist : ∀ (k : Nat) (gs : List SymVal),
                      (∀ g ∈ gs, ∀ F_g, valResFracSum owns₀ L₀ F_g ℓ_phys g = 0) →
                      valResFracSumList owns₀ L₀ F' ℓ_phys k gs = 0 := fun k gs hgs => by
                    induction gs generalizing k with
                    | nil => rw [valResFracSumList.eq_def]
                    | cons g gs' ihg =>
                      rw [valResFracSumList.eq_def]; dsimp only
                      rw [hgs g (.head _) (F'.atIdx k), ihg (k + 1) (fun z hz => hgs z (.tail _ hz)), Rat.add_zero]
                  exact hlist 0 fs hm
                | _ => rw [valResFracSum.eq_def]
              exact aux v F_in hvb.2
            have h0_3 : valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_phys v = 0 := by
              clear hih
              have hlist : ∀ gs : List SymVal,
                  (∀ g ∈ gs, valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_phys g = 0) →
                  valSymBShrFracSumList owns₀ Γ_symB L₀ ℓ_phys gs = 0 := fun gs hgs => by
                induction gs with
                | nil => rw [valSymBShrFracSumList.eq_def]
                | cons g gs' ihg =>
                  rw [valSymBShrFracSumList.eq_def]; dsimp only
                  rw [hgs g (.head _), ihg (fun z hz => hgs z (.tail _ hz)), Rat.add_zero]
              have aux : ∀ w : SymVal, w.hasNoSymB = true → w.hasLoans = false →
                  valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_phys w = 0 := fun w hs hl => by
                induction w using SymVal.ind with
                | symB _ _ => simp [SymVal.hasNoSymB] at hs
                | loanShr _ _ _ => simp [SymVal.hasLoans] at hl
                | box _ ih | borrowMut _ _ ih =>
                  rw [valSymBShrFracSum.eq_def]; dsimp only
                  exact ih (by simpa [SymVal.hasNoSymB] using hs) (by simpa [SymVal.hasLoans] using hl)
                | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
                  rw [valSymBShrFracSum.eq_def]; dsimp only
                  rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hs
                  rw [SymVal.hasLoans, List.any_eq_false] at hl
                  refine hlist fs fun g hg => ?_
                  have hs' : g.hasNoSymB = true := by
                    cases hb : g.hasNoSymB with | true => rfl | false => have := hs ⟨g, hg⟩ (List.mem_attach _ _); simp [hb] at this
                  have hl' : g.hasLoans = false := Bool.eq_false_iff.mpr fun ht => hl ⟨g, hg⟩ (List.mem_attach _ _) (by simpa using ht)
                  exact ih g hg hs' hl'
                | _ => rw [valSymBShrFracSum.eq_def]
              exact aux v hv_nosb hvb.1
            cases v <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨h0_3, h0_2, h0_1⟩
        iintro H'
        isplitr; · ipureintro; exact hsum0
        iexact H'
    icases hstep $$ Hhd with ⟨%hhd, Hhd'⟩
    isplitr
    · ipureintro; intro owns₀ L₀ ℓ_phys
      obtain ⟨hhd1, hhd2, hhd3⟩ := hhd owns₀ L₀ ℓ_phys
      obtain ⟨htl1, htl2, htl3⟩ := hih owns₀ L₀ ℓ_phys
      rw [absEntriesSymBShrFracSum_cons, hhd1, htl1, Rat.zero_add]
      rw [absEntriesResFracSum_cons, hhd2, htl2, Rat.zero_add]
      rw [absEntriesShrFracSum_cons, hhd3, htl3]
      refine ⟨rfl, rfl, ?_⟩
      cases e with
      | borrowShr ℓ ty =>
        cases f <;> simp only [List.zip_cons_cons, List.filter_cons, ↓reduceIte,
          List.map_cons, List.sum_cons, Rat.zero_add]
      | _ => simp only [List.zip_cons_cons, List.filter_cons, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]
    iapply (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e es f fs).2
    iframe Hhd' Htl'

theorem reaf_pos_filter_cons (f : LLBC.Loan → Rat) (ℓ : LLBC.Loan) (xs : List LLBC.Loan) :
    (ℓ :: xs).filter (fun ℓ_p => decide (0 < f ℓ_p)) =
      if 0 < f ℓ then ℓ :: xs.filter (fun ℓ_p => decide (0 < f ℓ_p))
      else xs.filter (fun ℓ_p => decide (0 < f ℓ_p)) := by
  by_cases h : 0 < f ℓ <;> simp [h]


theorem reaf_release_borShr_filterMap :
    ∀ {aid : AbsId} {Ω₀ Ω' : SymState} {es : List AbsProjEntry}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      (hrel : ReleaseAbsEntriesSyms false aid Ω₀ es outSyms projLinks Ω') →
      ∃ newAnons : List (LLBC.Unnamed × ReafAnonKind),
        (newAnons.map Prod.fst).Nodup ∧
        (∀ p ∈ newAnons, Ω₀.getAnon? p.1 = none) ∧
        Ω'.anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω₀.anons.toList) ∧
        (∀ p ∈ newAnons, match p.2 with
          | .borShr ℓ ty => .borrowShr ℓ ty ∈ es
          | .borMut ℓ σ ty => (ℓ, σ, ty) ∈ outSyms ∧ ty.hasBorrows = false) ∧
        (newAnons.filterMap (fun p => match p.2 with | .borMut ℓ σ ty => some (ℓ, σ, ty) | .borShr _ _ => none) = outSyms) ∧
        (newAnons.filterMap (fun p => match p.2 with | .borShr ℓ ty => some (ℓ, ty) | .borMut _ _ _ => none) =
          es.filterMap (fun e => match e with | .borrowShr ℓ ty => some (ℓ, ty) | _ => none))
  | _, Ω₀, _, [], [], [], .nil _ =>
    ⟨[], .nil, (fun _ h => by cases h), by simp, (fun _ h => by cases h), rfl, rfl⟩
  | aid, Ω₀, Ω', .borrowShr ℓ ty :: es, outSyms, projLinks, .borrowShr (u := u) hfresh hrest => by
    obtain ⟨newAnons, hnd, hnone, hperm, hmem, hfm, hfs⟩ := reaf_release_borShr_filterMap hrest
    have hnone_u : Ω₀.getAnon? u = none := hfresh
    have hperm_set := reaf_setAnon_anons_perm Ω₀ u (.borrowShr ℓ ty) hnone_u
    refine ⟨(u, .borShr ℓ ty) :: newAnons, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, hnd⟩
      rw [List.mem_map] at hm; rcases hm with ⟨q, hq, hqu⟩
      have h1 := hnone q hq; rw [hqu, SymState.getAnon?_setAnon_self] at h1; cases h1
    · intro q hq; rcases List.mem_cons.mp hq with rfl | htl
      · exact hnone_u
      · have h1 := hnone q htl
        by_cases hqu : q.1 = u
        · rw [hqu, SymState.getAnon?_setAnon_self] at h1; cases h1
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hqu)] at h1; exact h1
    · refine hperm.trans ?_; rw [List.map_cons]
      have hp' := hperm_set.append_left (newAnons.map fun p => (p.1, p.2.val))
      exact hp'.trans (List.perm_middle (a := (u, SymVal.borrowShr ℓ ty))
        (l₁ := newAnons.map fun p => (p.1, p.2.val)) (l₂ := Ω₀.anons.toList))
    · intro q hq; rcases List.mem_cons.mp hq with rfl | htl
      · simp
      · have hm := hmem q htl
        cases hk : q.2 with
        | borShr _ _ => rw [hk] at hm; exact .tail _ hm
        | borMut _ _ _ => rw [hk] at hm; exact hm
    · simp only [List.filterMap_cons, hfm]
    · simp only [List.filterMap_cons, hfs]
  | aid, Ω₀, Ω', .borrowMut ℓ v' :: es, (_, σ, ty) :: outSyms, projLinks,
      .borrowMut (u := u) hty hclean hflat hfreshAnon hfreshSym _hgtSym hcover hrest => by
    have hty_nb : ty.hasBorrows = false := hflat rfl
    simp only [hty_nb, Bool.false_eq_true, ↓reduceIte, SymVal.mkSym] at hrest
    obtain ⟨newAnons, hnd, hnone, hperm, hmem, hfm, hfs⟩ := reaf_release_borShr_filterMap hrest
    have hnone_u : Ω₀.getAnon? u = none := hfreshAnon
    have hperm_set := reaf_setAnon_anons_perm Ω₀ u (.borrowMut ℓ (.sym σ ty)) hnone_u
    refine ⟨(u, .borMut ℓ σ ty) :: newAnons, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, hnd⟩
      rw [List.mem_map] at hm; rcases hm with ⟨q, hq, hqu⟩
      have h1 := hnone q hq; rw [hqu, SymState.getAnon?_setAnon_self] at h1; cases h1
    · intro q hq; rcases List.mem_cons.mp hq with rfl | htl
      · exact hnone_u
      · have h1 := hnone q htl
        by_cases hqu : q.1 = u
        · rw [hqu, SymState.getAnon?_setAnon_self] at h1; cases h1
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hqu)] at h1; exact h1
    · refine hperm.trans ?_; rw [List.map_cons]
      have hp' := hperm_set.append_left (newAnons.map fun p => (p.1, p.2.val))
      exact hp'.trans (List.perm_middle (a := (u, SymVal.borrowMut ℓ (.sym σ ty)))
        (l₁ := newAnons.map fun p => (p.1, p.2.val)) (l₂ := Ω₀.anons.toList))
    · intro q hq; rcases List.mem_cons.mp hq with rfl | htl
      · exact ⟨.head _, hty_nb⟩
      · have hm := hmem q htl
        cases hk : q.2 with
        | borShr _ _ => rw [hk] at hm; exact .tail _ hm
        | borMut _ _ _ => rw [hk] at hm; exact ⟨.tail _ hm.1, hm.2⟩
    · simp only [List.filterMap_cons, hfm]
    · simp only [List.filterMap_cons, hfs]
  | aid, Ω₀, Ω', .projBorrows σ ty R :: es, outSyms, (ancId, _, R') :: projLinks,
      .projBorrows _ _ _ _ _ _ hrest => by
    obtain ⟨newAnons, hnd, hnone, hperm, hmem, hfm, hfs⟩ := reaf_release_borShr_filterMap hrest
    exact ⟨newAnons, hnd, (fun q hq => hnone q hq), hperm, (fun q hq => by
      have hm := hmem q hq
      cases hk : q.2 with
      | borShr _ _ => rw [hk] at hm; exact .tail _ hm
      | borMut _ _ _ => rw [hk] at hm; exact hm), hfm, by simpa only [List.filterMap_cons] using hfs⟩
  | aid, Ω₀, Ω', .symProj σ ty R false :: es, outSyms, (ancId, _, R') :: projLinks,
      .symProjBorrow _ _ _ _ _ _ hrest => by
    obtain ⟨newAnons, hnd, hnone, hperm, hmem, hfm, hfs⟩ := reaf_release_borShr_filterMap hrest
    exact ⟨newAnons, hnd, (fun q hq => hnone q hq), hperm, (fun q hq => by
      have hm := hmem q hq
      cases hk : q.2 with
      | borShr _ _ => rw [hk] at hm; exact .tail _ hm
      | borMut _ _ _ => rw [hk] at hm; exact hm), hfm, by simpa only [List.filterMap_cons] using hfs⟩

theorem reaf_newAnons_interp_and_sums_aux
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} :
    ∀ (newAnons : List (LLBC.Unnamed × ReafAnonKind))
      (shrPairs : List (AbsProjEntry × AbsEntryFrac))
      (outSyms : List (LLBC.Loan × SymId × SymTy)),
      (newAnons.map Prod.fst).Nodup →
      (∀ p ∈ shrPairs, ∃ ℓ ty, p.1 = .borrowShr ℓ ty) →
      (∀ p ∈ shrPairs, p.2 ≠ .parked) →
      (newAnons.filterMap (fun p => match p.2 with | .borMut ℓ σ ty => some (ℓ, σ, ty) | .borShr _ _ => none) = outSyms) →
      (newAnons.filterMap (fun p => match p.2 with | .borShr ℓ ty => some (ℓ, ty) | .borMut _ _ _ => none) =
        shrPairs.filterMap (fun p => match p.1 with | .borrowShr ℓ ty => some (ℓ, ty) | _ => none)) →
      ([∗list] p ∈ shrPairs, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) -∗
      ([∗list] p ∈ outSyms, ∃ v_mut : LLBCVal,
          OwnValLoanFrac env L Γ Γ_symB S γt BorShrFracMap.empty
            (.borrowMut p.1 (.sym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_mut) -∗
      ∃ (F_na : LLBC.Unnamed → BorShrFracMap) (llbc_na : LLBC.Unnamed → LLBCVal),
        ⌜(∀ (owns₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan),
          (newAnons.map fun p => valShrFracSum owns₀ L₀ (F_na p.1) ℓ_phys p.2.val).sum =
            (shrPairs.map (fun p => match p.1, p.2 with
              | .borrowShr ℓ _, .shr q => if L₀ ℓ == ℓ_phys then q.val else 0
              | _, _ => 0)).sum) ∧
         (∀ (owns₀ : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan),
          (newAnons.map fun p => valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_phys p.2.val).sum = 0 ∧
          (newAnons.map fun p => valResFracSum owns₀ L₀ (F_na p.1) ℓ_phys p.2.val).sum = 0)⌝ ∗
        ([∗list] p ∈ newAnons,
          OwnValLoanFrac env L Γ Γ_symB S γt (F_na p.1) p.2.val p.2.ty (llbc_na p.1))
  | [], shrPairs, outSyms, _, hsp, _, hfm, hfs => by
    iintro Hsp Hout
    cases outSyms with
    | cons _ _ => simp at hfm
    | nil =>
      cases shrPairs with
      | cons p _ =>
        obtain ⟨ℓ, ty, h1⟩ := hsp p (.head _)
        simp only [List.filterMap_cons, h1] at hfs; simp at hfs
      | nil =>
        iexists (fun _ => BorShrFracMap.empty), (fun _ => .unit)
        isplitr
        · ipureintro; exact ⟨fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
        · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | (u, kind) :: rest, shrPairs, outSyms, hnd, hsp, hnp, hfm, hfs => by
    rw [List.map_cons, List.nodup_cons] at hnd
    cases kind with
    | borShr ℓ ty =>
      simp only [List.filterMap_cons] at hfm hfs
      cases shrPairs with
      | nil => simp at hfs
      | cons sp shrRest =>
        obtain ⟨ℓ₀, ty₀, hsp0⟩ := hsp sp (.head _)
        simp only [List.filterMap_cons, hsp0, List.cons.injEq, Prod.mk.injEq] at hfs
        rcases hfs with ⟨⟨rfl, rfl⟩, hfs'⟩
        iintro Hsp Hout
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hsp with ⟨Hsp_hd, Hsp_tl⟩
        icases reaf_newAnons_interp_and_sums_aux rest shrRest outSyms hnd.2
          (fun p hp => hsp p (.tail _ hp)) (fun p hp => hnp p (.tail _ hp)) hfm hfs' $$ Hsp_tl Hout with
          ⟨%F_tl, %ll_tl, %⟨hsum_tl, hzero_tl⟩, Hna_tl⟩
        irevert Hsp_hd; rw [hsp0]; unfold InterpAbsEntryF; dsimp only
        cases hp : S.get? (L ℓ) with
        | none => iintro %hf; cases hf
        | some pin =>
          cases hsp2 : sp.2 with
          | none | sub _ => iintro %hf; cases hf
          | parked => exact absurd hsp2 (hnp sp (.head _))
          | shr q =>
            iintro Htok
            let F_na : LLBC.Unnamed → BorShrFracMap := fun w =>
              if w = u then BorShrFracMap.singleton ℓ q else F_tl w
            let llbc_na : LLBC.Unnamed → LLBCVal := fun w =>
              if w = u then .borrowShr (L ℓ) else ll_tl w
            have hF_tl : ∀ p ∈ rest, F_na p.1 = F_tl p.1 := fun p hp' => by
              have hne : p.1 ≠ u := fun he => hnd.1 (by simpa [he] using List.mem_map_of_mem (f := Prod.fst) hp')
              simp [F_na, hne]
            have hll_tl : ∀ p ∈ rest, llbc_na p.1 = ll_tl p.1 := fun p hp' => by
              have hne : p.1 ≠ u := fun he => hnd.1 (by simpa [he] using List.mem_map_of_mem (f := Prod.fst) hp')
              simp [llbc_na, hne]
            iexists F_na, llbc_na
            isplitr
            · ipureintro
              refine ⟨fun owns₀ L₀ ℓ_phys => ?_, fun owns₀ L₀ ℓ_phys => ?_⟩
              · simp only [List.map_cons, List.sum_cons]
                have hm1 : (rest.map fun p => valShrFracSum owns₀ L₀ (F_na p.1) ℓ_phys p.2.val).sum =
                    (rest.map fun p => valShrFracSum owns₀ L₀ (F_tl p.1) ℓ_phys p.2.val).sum :=
                  reaf_rat_sum_eq rest _ _ fun p hp' => by rw [hF_tl p hp']
                rw [hm1, hsum_tl owns₀ L₀ ℓ_phys, hsp0, hsp2]
                have hhd : valShrFracSum owns₀ L₀ (F_na u) ℓ_phys (ReafAnonKind.borShr ℓ ty).val =
                    if L₀ ℓ == ℓ_phys then q.val else 0 := by
                  dsimp only [ReafAnonKind.val]; rw [valShrFracSum.eq_def]; simp [F_na]
                rw [hhd]
              · simp only [List.map_cons, List.sum_cons]
                have hm1 : (rest.map fun p => valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_phys p.2.val).sum = 0 :=
                  (hzero_tl owns₀ L₀ ℓ_phys).1
                have hm2 : (rest.map fun p => valResFracSum owns₀ L₀ (F_na p.1) ℓ_phys p.2.val).sum =
                    (rest.map fun p => valResFracSum owns₀ L₀ (F_tl p.1) ℓ_phys p.2.val).sum :=
                  reaf_rat_sum_eq rest _ _ fun p hp' => by rw [hF_tl p hp']
                have hz1 : valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_phys (ReafAnonKind.borShr ℓ ty).val = 0 := by
                  dsimp only [ReafAnonKind.val]; rw [valSymBShrFracSum.eq_def]
                have hz2 : valResFracSum owns₀ L₀ (F_na u) ℓ_phys (ReafAnonKind.borShr ℓ ty).val = 0 := by
                  dsimp only [ReafAnonKind.val]; rw [valResFracSum.eq_def]
                simp [hm1, hm2, (hzero_tl owns₀ L₀ ℓ_phys).2, hz1, hz2, Rat.zero_add]
            · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
              isplitl [Htok]
              · simp only [ReafAnonKind.val, ReafAnonKind.ty, F_na, llbc_na, ↓reduceIte]
                iapply (OwnValLoanFrac_borrowShr_of_native env L Γ Γ_symB S γt
                  (BorShrFracMap.singleton ℓ q) ℓ ty .erased ty
                  (BorShrFracMap.get?_singleton_self ℓ q) hp)
                iexact Htok
              · have hmono :
                    ([∗list] p ∈ rest, OwnValLoanFrac env L Γ Γ_symB S γt (F_tl p.1) p.2.val p.2.ty (ll_tl p.1)) ⊢@{IProp GF}
                    ([∗list] p ∈ rest, OwnValLoanFrac env L Γ Γ_symB S γt (F_na p.1) p.2.val p.2.ty (llbc_na p.1)) := by
                  apply BigSepL.bigSepL_mono; intro _ p hm
                  have hm' := List.mem_of_getElem? hm
                  rw [hF_tl p hm', hll_tl p hm']
                iapply hmono
                iexact Hna_tl
    | borMut ℓ σ ty =>
      simp only [List.filterMap_cons] at hfm hfs
      cases outSyms with
      | nil => simp at hfm
      | cons os osRest =>
        simp only [List.cons.injEq] at hfm
        rcases hfm with ⟨rfl, hfm'⟩
        iintro Hsp Hout
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hout with ⟨Hout_hd, Hout_tl⟩
        icases Hout_hd with ⟨%v_mut, Hout_hd⟩
        icases reaf_newAnons_interp_and_sums_aux rest shrPairs osRest hnd.2
          hsp hnp hfm' hfs $$ Hsp Hout_tl with ⟨%F_tl, %ll_tl, %⟨hsum_tl, hzero_tl⟩, Hna_tl⟩
        let F_na : LLBC.Unnamed → BorShrFracMap := fun w =>
          if w = u then BorShrFracMap.empty else F_tl w
        let llbc_na : LLBC.Unnamed → LLBCVal := fun w =>
          if w = u then v_mut else ll_tl w
        have hF_tl : ∀ p ∈ rest, F_na p.1 = F_tl p.1 := fun p hp' => by
          have hne : p.1 ≠ u := fun he => hnd.1 (by simpa [he] using List.mem_map_of_mem (f := Prod.fst) hp')
          simp [F_na, hne]
        have hll_tl : ∀ p ∈ rest, llbc_na p.1 = ll_tl p.1 := fun p hp' => by
          have hne : p.1 ≠ u := fun he => hnd.1 (by simpa [he] using List.mem_map_of_mem (f := Prod.fst) hp')
          simp [llbc_na, hne]
        iexists F_na, llbc_na
        isplitr
        · ipureintro
          refine ⟨fun owns₀ L₀ ℓ_phys => ?_, fun owns₀ L₀ ℓ_phys => ?_⟩
          · simp only [List.map_cons, List.sum_cons]
            have hm1 : (rest.map fun p => valShrFracSum owns₀ L₀ (F_na p.1) ℓ_phys p.2.val).sum =
                (rest.map fun p => valShrFracSum owns₀ L₀ (F_tl p.1) ℓ_phys p.2.val).sum :=
              reaf_rat_sum_eq rest _ _ fun p hp' => by rw [hF_tl p hp']
            rw [hm1, hsum_tl owns₀ L₀ ℓ_phys]
            have hz : valShrFracSum owns₀ L₀ (F_na u) ℓ_phys (ReafAnonKind.borMut ℓ σ ty).val = 0 := by
              dsimp only [ReafAnonKind.val]; rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSum.eq_def]
            rw [hz, Rat.zero_add]
          · simp only [List.map_cons, List.sum_cons]
            have hm1 : (rest.map fun p => valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_phys p.2.val).sum = 0 :=
              (hzero_tl owns₀ L₀ ℓ_phys).1
            have hm2 : (rest.map fun p => valResFracSum owns₀ L₀ (F_na p.1) ℓ_phys p.2.val).sum =
                (rest.map fun p => valResFracSum owns₀ L₀ (F_tl p.1) ℓ_phys p.2.val).sum :=
              reaf_rat_sum_eq rest _ _ fun p hp' => by rw [hF_tl p hp']
            have hz1 : valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_phys (ReafAnonKind.borMut ℓ σ ty).val = 0 := by
              dsimp only [ReafAnonKind.val]; rw [valSymBShrFracSum.eq_def]; dsimp only; rw [valSymBShrFracSum.eq_def]
            have hz2 : valResFracSum owns₀ L₀ (F_na u) ℓ_phys (ReafAnonKind.borMut ℓ σ ty).val = 0 := by
              dsimp only [ReafAnonKind.val]; rw [valResFracSum.eq_def]; dsimp only; rw [valResFracSum.eq_def]
            simp [hm1, hm2, (hzero_tl owns₀ L₀ ℓ_phys).2, hz1, hz2, Rat.zero_add]
        · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [Hout_hd]
          · simp only [ReafAnonKind.val, ReafAnonKind.ty, F_na, llbc_na, ↓reduceIte]
            iexact Hout_hd
          · have hmono :
                ([∗list] p ∈ rest, OwnValLoanFrac env L Γ Γ_symB S γt (F_tl p.1) p.2.val p.2.ty (ll_tl p.1)) ⊢@{IProp GF}
                ([∗list] p ∈ rest, OwnValLoanFrac env L Γ Γ_symB S γt (F_na p.1) p.2.val p.2.ty (llbc_na p.1)) := by
              apply BigSepL.bigSepL_mono; intro _ p hm
              have hm' := List.mem_of_getElem? hm
              rw [hF_tl p hm', hll_tl p hm']
            iapply hmono
            iexact Hna_tl

theorem reaf_val_containsLoanShr_bor {k : ReafAnonKind} {ℓ : LLBC.Loan} :
    k.val.containsLoanShr ℓ = false := by
  cases k <;> simp [ReafAnonKind.val, SymVal.containsLoanShr]

theorem reaf_val_containsBorrowRes_bor {k : ReafAnonKind} {ℓ : LLBC.Loan} :
    k.val.containsBorrowRes ℓ = false := by
  cases k <;> simp [ReafAnonKind.val, SymVal.containsBorrowRes]


end ShrTokExtractCore

/-! ## Section 3: Silent Kernel Sanity Canaries -/

section SilentCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private noncomputable example : @reaf_release_spec = @reaf_release_spec := rfl
private noncomputable example : @reaf_absEntries_sums_A_flat = @reaf_absEntries_sums_A_flat := rfl
private noncomputable example : @reaf_newAnons_interp_and_sums_aux = @reaf_newAnons_interp_and_sums_aux := rfl

end SilentCanaries

end Aeneas.IrisWP
