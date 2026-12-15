/-
  Phase-2 DAG Abstraction-Ending Soundness Core Helpers (`Aeneas.IrisWP.ReorgSoundEndAbsDagCore`).
  - Zero `∀ wit` side conditions in `EndAbsDagSideCond`; pure invariants derived from `StateWF`,
    `CharonWireCoherent`, `EdgeResCtxWF`, and `SymEnvCoherence`.
  - Supports arbitrary `.projBorrows` shared fractions and mixed flat + nested `outSyms` via
    `EndAbsDagNestedOutHook`.
-/
import Proofs.Aeneas.IrisWP.OwnStateLedger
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

attribute [local simp] Rat.zero_add Rat.add_zero

/-! ## Section 1: Unconditional `ReleaseAbsEntriesSyms` & `endAbsDag` Pure Invariants -/

section PureEndAbsDagInvariants

/-- Entry descriptor tracking each fresh anonymous value produced by `ReleaseAbsEntriesSyms true`. -/
inductive EdAnonKind where
  | borShr (ℓ : LLBC.Loan) (ty : SymTy)
  | borMut (ℓ : LLBC.Loan) (σ : SymId) (ty : SymTy)

def EdAnonKind.val : EdAnonKind → SymVal
  | .borShr ℓ ty => .borrowShr ℓ ty
  | .borMut ℓ σ ty => .borrowMut ℓ (.mkSym σ ty)

def EdAnonKind.ty : EdAnonKind → SymTy
  | .borShr _ ty => .ref .erased ty .Shared
  | .borMut _ _ ty => .ref .erased ty .Mut

private theorem ed_containsSym_mkSym_self (σ : SymId) (ty : SymTy) :
    (SymVal.mkSym σ ty).containsSym σ = true := by
  dsimp only [SymVal.mkSym]
  split <;> simp [SymVal.containsSym]

theorem ed_setAnon_anons_perm (Ω₀ : SymState) (u : LLBC.Unnamed) (v : SymVal)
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
  · subst hku; rw [SymState.getAnon?_setAnon_self, hnone]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    exact ⟨fun h => Or.inl h.symm, fun h => by rcases h with h | h; exact h.symm; cases h⟩
  · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hku)]
    simp only [Prod.mk.injEq, hku, false_and, false_or]

private theorem ed_release_borShr_cons_step {Ω₀ Ω₁ Ω' : SymState} {u : LLBC.Unnamed} {k : EdAnonKind}
    {newAnons : List (LLBC.Unnamed × EdAnonKind)} (hnone_u : Ω₀.getAnon? u = none)
    (hΩ₁ : Ω₁.anons = (Ω₀.setAnon u k.val).anons) (hnd : (newAnons.map Prod.fst).Nodup)
    (hnone : ∀ p ∈ newAnons, Ω₁.getAnon? p.1 = none)
    (hperm : Ω'.anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω₁.anons.toList)) :
    (((u, k) :: newAnons).map Prod.fst).Nodup ∧
    (∀ p ∈ (u, k) :: newAnons, Ω₀.getAnon? p.1 = none) ∧
    Ω'.anons.toList.Perm ((((u, k) :: newAnons).map fun p => (p.1, p.2.val)) ++ Ω₀.anons.toList) := by
  have hget : ∀ w, Ω₁.getAnon? w = (Ω₀.setAnon u k.val).getAnon? w := fun w => by dsimp only [SymState.getAnon?]; rw [hΩ₁]
  refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun q hq => ?_, ?_⟩
  · rcases List.mem_map.mp hm with ⟨q, hq, hqu⟩
    have h1 := hnone q hq; rw [hqu, hget u, SymState.getAnon?_setAnon_self] at h1; cases h1
  · rcases List.mem_cons.mp hq with rfl | htl
    · exact hnone_u
    · have h1 := hnone q htl; rw [hget] at h1
      by_cases hqu : q.1 = u
      · rw [hqu, SymState.getAnon?_setAnon_self] at h1; cases h1
      · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hqu)] at h1; exact h1
  · rw [hΩ₁] at hperm; refine hperm.trans ?_; rw [List.map_cons]
    exact ((ed_setAnon_anons_perm Ω₀ u k.val hnone_u).append_left _).trans
      (List.perm_middle (a := (u, k.val)) (l₁ := newAnons.map fun p => (p.1, p.2.val)) (l₂ := Ω₀.anons.toList))

theorem ed_release_borShr_filterMap {allowNested : Bool} :
    ∀ {aid : AbsId} {Ω₀ Ω' : SymState} {es : List AbsProjEntry}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω' →
      ∃ newAnons : List (LLBC.Unnamed × EdAnonKind),
        (newAnons.map Prod.fst).Nodup ∧
        (∀ p ∈ newAnons, Ω₀.getAnon? p.1 = none) ∧
        Ω'.anons.toList.Perm ((newAnons.map fun p => (p.1, p.2.val)) ++ Ω₀.anons.toList) ∧
        (∀ p ∈ newAnons, match p.2 with
          | .borShr ℓ ty => .borrowShr ℓ ty ∈ es
          | .borMut ℓ σ ty => (ℓ, σ, ty) ∈ outSyms) ∧
        (newAnons.filterMap (fun p => match p.2 with | .borMut ℓ σ ty => some (ℓ, σ, ty) | .borShr _ _ => none) = outSyms) ∧
        (newAnons.filterMap (fun p => match p.2 with | .borShr ℓ ty => some (ℓ, ty) | .borMut _ _ _ => none) =
          es.filterMap (fun e => match e with | .borrowShr ℓ ty => some (ℓ, ty) | _ => none))
  | _, Ω₀, _, [], [], [], .nil _ =>
    ⟨[], .nil, (fun _ h => by cases h), by simp, (fun _ h => by cases h), rfl, rfl⟩
  | _, Ω₀, _, .borrowShr ℓ ty :: es, _, _, .borrowShr (u := u) hfresh hrest => by
    obtain ⟨newAnons, hnd, hnone, hperm, hmem, hfm, hfs⟩ := ed_release_borShr_filterMap hrest
    obtain ⟨h1, h2, h3⟩ := ed_release_borShr_cons_step (k := .borShr ℓ ty) hfresh rfl hnd hnone hperm
    refine ⟨(u, .borShr ℓ ty) :: newAnons, h1, h2, h3, fun q hq => ?_, by simp [hfm], by simp [hfs]⟩
    rcases List.mem_cons.mp hq with rfl | htl; simp
    have hm := hmem q htl; cases hk : q.2 <;> rw [hk] at hm; exact .tail _ hm; exact hm
  | aid, Ω₀, Ω', .borrowMut ℓ v' :: es, (_, σ, ty) :: outSyms, projLinks,
      .borrowMut (u := u) _ _ _ hfreshAnon _ _ _ hrest => by
    let Ω₁ := Ω₀.setAnon u (.borrowMut ℓ (.mkSym σ ty))
    let Ω₂ := if ty.hasBorrows then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs } else Ω₁
    change ReleaseAbsEntriesSyms allowNested aid Ω₂ es outSyms projLinks Ω' at hrest
    obtain ⟨newAnons, hnd, hnone, hperm, hmem, hfm, hfs⟩ := ed_release_borShr_filterMap hrest
    have hΩ2 : Ω₂.anons = Ω₁.anons := by dsimp only [Ω₂]; split <;> rfl
    obtain ⟨h1, h2, h3⟩ := ed_release_borShr_cons_step (k := .borMut ℓ σ ty) hfreshAnon hΩ2 hnd hnone hperm
    refine ⟨(u, .borMut ℓ σ ty) :: newAnons, h1, h2, h3, fun q hq => ?_, by simp [hfm], by simp [hfs]⟩
    rcases List.mem_cons.mp hq with rfl | htl; exact .head _
    have hm := hmem q htl; cases hk : q.2 <;> rw [hk] at hm <;> exact .tail _ hm
  | _, _, _, .projBorrows _ _ _ :: _, _, (_, _, _) :: _, .projBorrows _ _ _ _ _ _ hrest
  | _, _, _, .symProj _ _ _ false :: _, _, (_, _, _) :: _, .symProjBorrow _ _ _ _ _ _ hrest => by
    obtain ⟨newAnons, hnd, hnone, hperm, hmem, hfm, hfs⟩ := ed_release_borShr_filterMap hrest
    refine ⟨newAnons, hnd, hnone, hperm, fun q hq => ?_, hfm, by simpa only [List.filterMap_cons] using hfs⟩
    have hm := hmem q hq; cases hk : q.2 <;> rw [hk] at hm; exact .tail _ hm; exact hm

theorem endAbsDag_release_anon_mono {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁)
    {u : LLBC.Unnamed} {v : SymVal} (hu : Ω₀.getAnon? u = some v) :
    Ω₁.getAnon? u = some v := by
  induction hrel generalizing u v with
  | nil _ => exact hu
  | @borrowShr Ω _ ℓ ty _ _ _ u₀ hfr _ ih =>
    have hne : u ≠ u₀ := fun he => by subst he; rw [hfr] at hu; cases hu
    exact ih (by rw [SymState.getAnon?_setAnon_ne _ _ hne.symm]; exact hu)
  | @borrowMut Ω _ ℓ _ ty _ _ _ u₀ σ _ _ _ hfa _ _ _ _ ih =>
    have hne : u ≠ u₀ := fun he => by subst he; rw [hfa] at hu; cases hu
    have hu' : (let Ω₁ := Ω.setAnon u₀ (.borrowMut ℓ (SymVal.mkSym σ ty));
        if ty.hasBorrows = true then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs }
        else Ω₁).getAnon? u = some v := by
      dsimp only [SymState.getAnon?]
      split <;> exact (SymState.getAnon?_setAnon_ne _ _ hne.symm).trans hu
    exact ih hu'
  | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih =>
    exact ih hu

theorem ed_release_outSyms_disj_anon {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁)
    {u₀ : LLBC.Unnamed} {v₀ : SymVal} {σ₀ : SymId}
    (hu₀ : Ω₀.getAnon? u₀ = some v₀) (hcon : v₀.containsSym σ₀ = true) :
    ∀ p ∈ outSyms, p.2.1 ≠ σ₀ := by
  induction hrel generalizing u₀ v₀ with
  | nil _ => intro _ hp; cases hp
  | @borrowShr Ω _ ℓ ty _ _ _ u hfr _ ih =>
    have hne : u₀ ≠ u := fun he => by subst he; rw [hfr] at hu₀; cases hu₀
    exact ih (by rw [SymState.getAnon?_setAnon_ne _ _ hne.symm]; exact hu₀) hcon
  | @borrowMut Ω _ ℓ _ ty _ _ _ u σ _ _ _ hfa hfs _ _ _ ih =>
    have hne_σ : σ ≠ σ₀ := fun he => hfs (Or.inr (Or.inl ⟨u₀, v₀, hu₀, he ▸ hcon⟩))
    have hne_u : u₀ ≠ u := fun he => by subst he; rw [hfa] at hu₀; cases hu₀
    have hu' : (let Ω₁ := Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty));
        if ty.hasBorrows = true then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs }
        else Ω₁).getAnon? u₀ = some v₀ := by
      dsimp only [SymState.getAnon?]
      split <;> exact (SymState.getAnon?_setAnon_ne _ _ hne_u.symm).trans hu₀
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htl
    · exact hne_σ
    · exact ih hu' hcon p htl
  | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih =>
    exact ih hu₀ hcon

theorem ed_release_outSyms_disj_local {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁)
    {x₀ : LocalId} {v₀ : SymVal} {σ₀ : SymId}
    (hx₀ : Ω₀.getLocal? x₀ = some (.live v₀)) (hcon : v₀.containsSym σ₀ = true) :
    ∀ p ∈ outSyms, p.2.1 ≠ σ₀ := by
  induction hrel generalizing x₀ v₀ with
  | nil _ => intro _ hp; cases hp
  | @borrowShr Ω _ _ _ _ _ _ _ _ _ ih => exact ih hx₀ hcon
  | @borrowMut Ω _ ℓ _ ty _ _ _ u σ _ _ _ _ hfs _ _ _ ih =>
    have hne_σ : σ ≠ σ₀ := fun he => hfs (Or.inl ⟨x₀, v₀, hx₀, he ▸ hcon⟩)
    have hx' : (let Ω₁ := Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty));
        if ty.hasBorrows = true then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs }
        else Ω₁).getLocal? x₀ = some (.live v₀) := by
      dsimp only [SymState.getLocal?, SymState.setAnon]; split <;> exact hx₀
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htl
    · exact hne_σ
    · exact ih hx' hcon p htl
  | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih =>
    exact ih hx₀ hcon

/-- Unconditional duplicate-freeness of minted output symbol IDs in `ReleaseAbsEntriesSyms`. -/
theorem endAbsDag_outSyms_nodup {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁) :
    (outSyms.map (fun p => p.2.1)).Nodup := by
  induction hrel with
  | nil _ => exact .nil
  | borrowShr _ _ ih => exact ih
  | @borrowMut Ω _ ℓ _ ty _ _ _ u σ _ _ _ _ _ _ _ hrest ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih⟩
    rw [List.mem_map] at hm
    rcases hm with ⟨p, hp, hpeq⟩
    let Ω_step :=
      let Ω₁ := Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))
      if ty.hasBorrows = true then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs } else Ω₁
    have hu_step : Ω_step.getAnon? u = some (.borrowMut ℓ (SymVal.mkSym σ ty)) := by
      dsimp only [Ω_step, SymState.getAnon?]
      split <;> exact SymState.getAnon?_setAnon_self Ω u _
    have hcon : (SymVal.borrowMut ℓ (SymVal.mkSym σ ty)).containsSym σ = true := by
      simpa [SymVal.containsSym] using ed_containsSym_mkSym_self σ ty
    exact ed_release_outSyms_disj_anon hrest hu_step hcon p hp hpeq
  | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih => exact ih

private def edCountProjBorInEs (σ : SymId) (ρ : RegionVar) : List AbsProjEntry → Nat
  | [] => 0
  | .projBorrows σ' _ R :: es => (if σ' == σ && R.contains ρ then 1 else 0) + edCountProjBorInEs σ ρ es
  | .symProj σ' _ R false :: es => (if σ' == σ && R.contains ρ then 1 else 0) + edCountProjBorInEs σ ρ es
  | _ :: es => edCountProjBorInEs σ ρ es

private theorem ed_countProjBorInEs_le_abs (A : RegionAbs) (σ : SymId) (ρ : RegionVar) :
    edCountProjBorInEs σ ρ A.entries ≤ A.countProjBorrowRegion σ ρ := by
  dsimp only [RegionAbs.countProjBorrowRegion]
  induction A.entries with
  | nil => simp [edCountProjBorInEs]
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    cases e with
    | projBorrows σ' _ R =>
      simp only [edCountProjBorInEs, AbsProjEntry.countProjBorrowRegion]; omega
    | symProj σ' _ R il =>
      cases il <;> simp only [edCountProjBorInEs, AbsProjEntry.countProjBorrowRegion] <;> omega
    | _ => simp only [edCountProjBorInEs]; omega

private theorem ed_projLoanRegionCount_deposit_ge (aid σ_d : AbsId) (ty_d : SymTy)
    (abs : List RegionAbs) (σ : SymId) (ρ : RegionVar) :
    (abs.map (RegionAbs.countProjLoanRegion σ ρ)).sum ≤
      ((depositChildProjLoans aid σ_d ty_d abs).map (RegionAbs.countProjLoanRegion σ ρ)).sum := by
  rw [dagEnd_depositChildProjLoans_eq, List.map_map]; dsimp only [Function.comp_def]
  induction abs with
  | nil => exact Nat.le_refl 0
  | cons B Bs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hB : B.countProjLoanRegion σ ρ ≤ (dagEnd_depositOne aid σ_d ty_d B).countProjLoanRegion σ ρ := by
      dsimp only [dagEnd_depositOne]
      split
      · split
        · exact Nat.le_refl _
        · simp [RegionAbs.countProjLoanRegion]
      · exact Nat.le_refl _
    omega

private theorem ed_projLoanRegionCount_updateEntries_sub
    {Ω : SymState} {ancId : AbsId} {A_anc : RegionAbs}
    {pre suf : List AbsProjEntry} {e_rm : AbsProjEntry}
    (hanc : Ω.findAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
    (hentries : A_anc.entries = pre ++ [e_rm] ++ suf) (σ : SymId) (ρ : RegionVar) :
    projLoanRegionCount (Ω.updateAbsEntries ancId (pre ++ suf)) σ ρ + e_rm.countProjLoanRegion σ ρ =
      projLoanRegionCount Ω σ ρ := by
  have hp1 := cntPerm_cons_removeAbs_of_findAbs? hanc huniq
  have hp2 := cntPerm_updateAbsEntries_of_findAbs? (pre ++ suf) hanc huniq
  have hsum1 := cntPerm_sum_map hp1 (RegionAbs.countProjLoanRegion σ ρ)
  have hsum2 := cntPerm_sum_map hp2 (RegionAbs.countProjLoanRegion σ ρ)
  dsimp only [projLoanRegionCount]
  rw [hsum1, hsum2]
  simp only [List.map_cons, List.sum_cons]
  suffices hA : (({ A_anc with entries := pre ++ suf } : RegionAbs).countProjLoanRegion σ ρ) +
      e_rm.countProjLoanRegion σ ρ = A_anc.countProjLoanRegion σ ρ by
    omega
  dsimp only [RegionAbs.countProjLoanRegion]
  rw [hentries]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  omega

private theorem ed_release_projLinks_has_reg {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁)
    (hmask : ∀ e ∈ es, AbsEntryMaskWF e)
    {pl : AbsId × SymId × List RegionVar} (hpl : pl ∈ projLinks) :
    ∃ r, r ≠ .erased ∧ 1 ≤ edCountProjBorInEs pl.2.1 r es := by
  induction hrel with
  | nil _ => cases hpl
  | borrowShr _ _ ih => exact ih (fun e he => hmask e (.tail _ he)) hpl
  | borrowMut _ _ _ _ _ _ _ _ ih => exact ih (fun e he => hmask e (.tail _ he)) hpl
  | projBorrows _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hpl with rfl | htl
    · obtain ⟨hne_nil, _, hner, _⟩ := hmask _ (.head _)
      obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil _ hne_nil
      refine ⟨r₀, fun h => hner (h ▸ hr₀), ?_⟩
      simp [edCountProjBorInEs, hr₀]
    · obtain ⟨r₀, hne, h1⟩ := ih (fun e he => hmask e (.tail _ he)) htl
      refine ⟨r₀, hne, ?_⟩
      simp only [edCountProjBorInEs]
      split <;> omega
  | symProjBorrow _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hpl with rfl | htl
    · obtain ⟨hne_nil, _, hner, _⟩ := hmask _ (.head _)
      obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil _ hne_nil
      refine ⟨r₀, fun h => hner (h ▸ hr₀), ?_⟩
      simp [edCountProjBorInEs, hr₀]
    · obtain ⟨r₀, hne, h1⟩ := ih (fun e he => hmask e (.tail _ he)) htl
      refine ⟨r₀, hne, ?_⟩
      simp only [edCountProjBorInEs]
      split <;> omega

private theorem ed_releaseSymsTailFresh_aux {allowNested : Bool} {aid : AbsId} :
    ∀ {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)}
      (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁),
      (∀ e ∈ es, AbsEntryMaskWF e) →
      (∀ σ' r, r ≠ .erased → edCountProjBorInEs σ' r es ≤ projLoanRegionCount Ω₀ σ' r) →
      ReleaseSymsTailFresh hrel
  | _, _, _, _, _, .nil _, _, _ => .nil
  | _, _, _, _, _, .borrowShr hfresh hrest, hmask, hcov =>
    .borrowShr (hfresh := hfresh)
      (ed_releaseSymsTailFresh_aux hrest (fun e he => hmask e (.tail _ he)) hcov)
  | Ω, _, _, _, _, @ReleaseAbsEntriesSyms.borrowMut _ _ _ _ ℓ₀ _ ty₀ es_tl _ _ u₀ σ₀ hty hclean hflat hfreshAnon hfreshSym hgtSym hcov_c hrest, hmask, hcov => by
    have hmask_tl : ∀ e ∈ es_tl, AbsEntryMaskWF e := fun e he => hmask e (.tail _ he)
    have hcov_tl : ∀ σ' r, r ≠ .erased →
        edCountProjBorInEs σ' r es_tl ≤
          projLoanRegionCount (let Ω₁ := Ω.setAnon u₀ (.borrowMut ℓ₀ (SymVal.mkSym σ₀ ty₀));
            if ty₀.hasBorrows = true then { Ω₁ with abs := depositChildProjLoans aid σ₀ ty₀ Ω₁.abs } else Ω₁) σ' r := by
      intro σ' r hne
      have h1 := hcov σ' r hne
      simp only [edCountProjBorInEs] at h1
      refine Nat.le_trans h1 ?_
      dsimp only [projLoanRegionCount]
      split
      · exact ed_projLoanRegionCount_deposit_ge aid σ₀ ty₀ Ω.abs σ' r
      · exact Nat.le_refl _
    have hih := ed_releaseSymsTailFresh_aux hrest hmask_tl hcov_tl
    refine .borrowMut (hty := hty) (hclean := hclean) (hflat := hflat)
      (hfreshAnon := hfreshAnon) (hfreshSym := hfreshSym) (hgtSym := hgtSym) (hcover := hcov_c) ?_ hih
    intro _ pl hpl heq
    subst heq
    obtain ⟨r, hr_ne, _⟩ := ed_release_projLinks_has_reg hrest hmask_tl hpl
    have hle := hcov pl.2.1 r hr_ne
    dsimp only [edCountProjBorInEs] at hle
    rw [projLoanRegionCount_eq_zero_of_symFresh r hfreshSym] at hle
    omega
  | Ω, _, _, _, _, @ReleaseAbsEntriesSyms.projBorrows _ _ _ _ σ₀ ty₀ ty' R₀ R' _ _ _ _ _ _ _
      hanc huniq hentries huniqSlot huniqLender hmask_m hrest, hmask, hcov => by
    exact .projBorrows (hanc := hanc) (huniq := huniq) (hentries := hentries)
      (huniqSlot := huniqSlot) (huniqLender := huniqLender) (hmask := hmask_m)
      (ed_releaseSymsTailFresh_aux hrest (fun e he => hmask e (.tail _ he)) fun σ' r hne => by
        have h1 := hcov σ' r hne
        have hsub := ed_projLoanRegionCount_updateEntries_sub hanc huniq hentries σ' r
        have hR : R'.contains r = R₀.contains r := (projMaskMatch_R_eq hmask_m r).symm
        dsimp only [edCountProjBorInEs] at h1
        simp only [AbsProjEntry.countProjLoanRegion, hR] at hsub
        omega)
  | Ω, _, _, _, _, @ReleaseAbsEntriesSyms.symProjBorrow _ _ _ _ σ₀ ty₀ ty' R₀ R' _ _ _ _ _ _ _
      hanc huniq hentries huniqSlot huniqLender hmask_m hrest, hmask, hcov => by
    exact .symProjBorrow (hanc := hanc) (huniq := huniq) (hentries := hentries)
      (huniqSlot := huniqSlot) (huniqLender := huniqLender) (hmask := hmask_m)
      (ed_releaseSymsTailFresh_aux hrest (fun e he => hmask e (.tail _ he)) fun σ' r hne => by
        have h1 := hcov σ' r hne
        have hsub := ed_projLoanRegionCount_updateEntries_sub hanc huniq hentries σ' r
        have hR : R'.contains r = R₀.contains r := (projMaskMatch_R_eq hmask_m r).symm
        dsimp only [edCountProjBorInEs] at h1
        simp only [AbsProjEntry.countProjLoanRegion, hR] at hsub
        omega)

/-- Unconditional `ReleaseSymsTailFresh hrel` from `StateWF` + `A.canEndNow = true`. -/
theorem endAbsDag_releaseSymsTailFresh {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid) :
    ReleaseSymsTailFresh hrel := by
  have hA_mem := dagEnd_findAbs?_mem hA
  have huniq := hwf.partialWF.uniqueAbsAt aid
  have hcan := (RegionAbs.canEndNow_iff A).mp hcanEnd
  have hnl := (RegionAbs.hasNoLoans_iff A).mp hcan.2.1
  have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  refine ed_releaseSymsTailFresh_aux hrel (fun e he => hwf.countingWF.projCov.maskWF A hA_mem e he) ?_
  intro σ' r hne
  have hleA := ed_countProjBorInEs_le_abs A σ' r
  have hcons := hwf.countingWF.projCov.conservation σ' r hne
  dsimp only [ProjRegionConservation] at hcons
  have hA_loan0 : A.countProjLoanRegion σ' r = 0 := by
    apply cntList_sum_eq_zero_of_all
    intro e he
    have hf := hnl e he
    cases e with
    | projLoans _ _ _ => simp [AbsProjEntry.isActiveLoan] at hf
    | symProj _ _ _ il =>
      cases il
      · rfl
      · simp [AbsProjEntry.isActiveLoan] at hf
    | _ => rfl
  have hsum_loan : projLoanRegionCount Ω σ' r = projLoanRegionCount (Ω.removeAbs aid) σ' r := by
    dsimp only [projLoanRegionCount]
    rw [cntPerm_sum_map hpermΩ (RegionAbs.countProjLoanRegion σ' r), List.map_cons, List.sum_cons, hA_loan0, Nat.zero_add]
  have hle_bor : A.countProjBorrowRegion σ' r ≤ (Ω.abs.map (RegionAbs.countProjBorrowRegion σ' r)).sum := by
    have hperm_sum := cntPerm_sum_map hpermΩ (RegionAbs.countProjBorrowRegion σ' r)
    simp only [List.map_cons, List.sum_cons] at hperm_sum
    omega
  by_cases hext : (σ', r) ∈ ext.projs
  · obtain ⟨B, hB, hcanB, τ', R', heB, hρR⟩ := hwf.countingWF.projCov.extProjInNonEndAbs (σ', r) hext
    have hBA : B ≠ A := fun heq => by subst heq; rw [hcan.1] at hcanB; cases hcanB
    have hB1 : 1 ≤ B.countProjBorrowRegion σ' r := by
      have hc := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ' r) heB
      simp only [AbsProjEntry.countProjBorrowRegion, beq_self_eq_true,
        List.contains_iff_mem.mpr hρR, Bool.and_self, ↓reduceIte] at hc
      dsimp only [RegionAbs.countProjBorrowRegion]; omega
    have hsumB := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := RegionAbs.countProjBorrowRegion σ' r) hA_mem hB hBA.symm
    have htot := hcons.2
    have hc_pos : 1 ≤ ext.projs.count (σ', r) := List.count_pos_iff.mpr hext
    have hpb : projBorrowRegionCount Ω σ' r = projLoanRegionCount Ω σ' r + ext.projs.count (σ', r) := hcons.1
    dsimp only [projBorrowRegionCount] at hpb
    omega
  · have hc0 : ext.projs.count (σ', r) = 0 := List.count_eq_zero.mpr hext
    have hpb : projBorrowRegionCount Ω σ' r = projLoanRegionCount Ω σ' r + ext.projs.count (σ', r) := hcons.1
    dsimp only [projBorrowRegionCount] at hpb
    omega

theorem endAbsDag_rem_regions_nodup {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {aid : AbsId}
    (hwf : StateWF krate opaqueAdts ext Ω) :
    ∀ B ∈ (Ω.removeAbs aid).abs, ∀ e ∈ B.entries, e.regions.Nodup := by
  intro B hB e he
  have hB0 : B ∈ Ω.abs := (List.mem_filter.mp hB).1
  have hm := hwf.countingWF.projCov.maskWF B hB0 e he
  cases e with
  | projLoans _ _ R | projBorrows _ _ R | symProj _ _ R _ => exact hm.2.1
  | _ => exact .nil

theorem endAbsDag_parents_nodup {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} (hwf : StateWF krate opaqueAdts ext Ω) :
    ∀ C ∈ Ω.abs, C.parents.Nodup :=
  fun C hC => (hwf.partialWF.absWF C hC).parentsNodup

theorem endAbsDag_projKeyDisj {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {aid : AbsId}
    (hwf : StateWF krate opaqueAdts ext Ω) :
    ∀ B ∈ (Ω.removeAbs aid).abs, B.entries.Pairwise fun e₁ e₂ =>
      e₁.isActiveLoan = true → e₂.isActiveLoan = true →
      ∀ σ, e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions := by
  intro B hB
  have hB0 : B ∈ Ω.abs := (List.mem_filter.mp hB).1
  have hle_B : ∀ σ ρ, ρ ≠ .erased → B.countProjLoanRegion σ ρ ≤ 1 := fun σ ρ hne => by
    have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := RegionAbs.countProjLoanRegion σ ρ) hB0
    have h2 := (hwf.countingWF.projCov.conservation σ ρ hne).2
    unfold projLoanRegionCount at h2; omega
  have hcnt1 : ∀ (e : AbsProjEntry) σ ρ, e.isActiveLoan = true → e.symId? = some σ → ρ ∈ e.regions →
      e.countProjLoanRegion σ ρ = 1 := fun e σ ρ ha hs hr => by
    cases e with
    | projLoans σ' τ R => simp_all [AbsProjEntry.isActiveLoan, AbsProjEntry.symId?, AbsProjEntry.regions, AbsProjEntry.countProjLoanRegion]
    | symProj σ' τ R isLoan => cases isLoan <;> simp_all [AbsProjEntry.isActiveLoan, AbsProjEntry.symId?, AbsProjEntry.regions, AbsProjEntry.countProjLoanRegion]
    | _ => simp [AbsProjEntry.isActiveLoan, AbsProjEntry.symId?] at ha hs
  suffices aux : ∀ (es : List AbsProjEntry), (∀ e ∈ es, AbsEntryMaskWF e) →
      (∀ σ ρ, ρ ≠ .erased → (es.map (AbsProjEntry.countProjLoanRegion σ ρ)).sum ≤ 1) →
      es.Pairwise fun e₁ e₂ =>
        e₁.isActiveLoan = true → e₂.isActiveLoan = true →
        ∀ σ, e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions from
    aux B.entries (hwf.countingWF.projCov.maskWF B hB0) hle_B
  intro es hm hs; induction es with
  | nil => exact .nil
  | cons e₁ rest ih =>
    refine List.pairwise_cons.mpr ⟨fun e₂ he₂ ha1 ha2 σ hs1 hs2 ρ hρ1 hρ2 => ?_,
      ih (fun x hx => hm x (.tail _ hx)) (fun σ ρ hne => by
        have hsum := hs σ ρ hne; simp only [List.map_cons, List.sum_cons] at hsum; omega)⟩
    have hne : ρ ≠ .erased := fun he => by
      have hm1 := hm e₁ (.head _)
      cases e₁ with
      | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => exact hm1.2.2.1 (he ▸ hρ1)
      | _ => simp [AbsProjEntry.isActiveLoan, AbsProjEntry.symId?] at ha1 hs1
    have hsum := hs σ ρ hne
    have hc1 := hcnt1 e₁ σ ρ ha1 hs1 hρ1
    have hc2 := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjLoanRegion σ ρ) he₂
    rw [hcnt1 e₂ σ ρ ha2 hs2 hρ2] at hc2
    simp only [List.map_cons, List.sum_cons] at hsum; omega

theorem endAbsDag_stateWF {Eff : _root_.ITree.Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {ext : ExtSigEnv}
    {Ω Ω_mid : SymState} {aid : AbsId}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hstep : ReorgOneWithEnv krate opaqueAdts ctx sglob Ω (Ω_mid.removeParentAll aid)
      (execEndAbsBack ctx aid outSyms projLinks
        ((Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id))) :
    StateWF krate opaqueAdts ext (Ω_mid.removeParentAll aid) :=
  hwf.reorgOne hstep.to_reorgOne

private theorem ed_childProjLoansCover_of_map_pr (aid : AbsId) {xs ys : List RegionAbs}
    (hmap : xs.map (fun B => (B.parents, B.regions)) = ys.map (fun B => (B.parents, B.regions)))
    (ty₀ : SymTy) :
    childProjLoansCover aid ty₀ xs = childProjLoansCover aid ty₀ ys := by
  unfold childProjLoansCover
  have hcnt : ∀ ρ (xs₀ ys₀ : List RegionAbs),
      xs₀.map (fun B => (B.parents, B.regions)) = ys₀.map (fun B => (B.parents, B.regions)) →
      xs₀.countP (fun A_c => A_c.parents.contains aid && A_c.regions.contains ρ) =
        ys₀.countP (fun A_c => A_c.parents.contains aid && A_c.regions.contains ρ) := by
    intro ρ xs₀; induction xs₀ with
    | nil => intro bs h; cases bs <;> simp at h ⊢
    | cons x xs' ih =>
      intro bs h; cases bs with | nil => simp at h | cons y ys' =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
        simp only [List.countP_cons, h.1.1, h.1.2, ih ys' h.2]
  exact congrArg (!ty₀.hasErasedRefRegion && ·) (congrArg ty₀.allRegions.all
    (funext fun ρ => congrArg ((ρ == .erased) || ·) (congrArg (· == 1) (hcnt ρ xs ys hmap))))

theorem ed_release_outSyms_in_A_and_cover {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁) :
    (∀ os ∈ outSyms, ∃ v₀, .borrowMut os.1 v₀ ∈ es ∧ v₀.absBorrowMutPointeeTy? = some os.2.2) ∧
    (∀ os ∈ outSyms, os.2.2.hasBorrows = true → childProjLoansCover aid os.2.2 Ω₀.abs = true) := by
  induction hrel with
  | nil _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | borrowShr _ _ ih =>
    exact ⟨fun os hos => let ⟨v₀, hm, hp⟩ := ih.1 os hos; ⟨v₀, .tail _ hm, hp⟩, ih.2⟩
  | @borrowMut Ω₀ _ ℓ v' ty _ _ _ u σ hty _ _ _ _ _ hcov _ ih =>
    let Ω_step :=
      let Ω₁ := Ω₀.setAnon u (.borrowMut ℓ (.mkSym σ ty))
      if ty.hasBorrows then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs } else Ω₁
    have hmap_pr : Ω_step.abs.map (fun B => (B.parents, B.regions)) =
        Ω₀.abs.map (fun B => (B.parents, B.regions)) := by
      dsimp only [Ω_step]
      by_cases htb : ty.hasBorrows = true
      · simp only [htb, ↓reduceIte, dagEnd_depositChildProjLoans_eq, List.map_map, SymState.setAnon]
        apply List.map_congr_left; intro B _
        dsimp only [Function.comp_def, dagEnd_depositOne]; split; { split <;> rfl }; rfl
      · simp only [htb, Bool.false_eq_true, ↓reduceIte, SymState.setAnon]
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun os hos => ?_, fun os hos htb => ?_⟩
    · rcases List.mem_cons.mp hos with rfl | htl
      · exact ⟨v', .head _, hty⟩
      · obtain ⟨v₀, hm, hp⟩ := h1 os htl; exact ⟨v₀, .tail _ hm, hp⟩
    · rcases List.mem_cons.mp hos with rfl | htl
      · exact hcov htb
      · rw [← ed_childProjLoansCover_of_map_pr aid hmap_pr os.2.2]; exact h2 os htl htb
  | @projBorrows Ω₀ _ _ _ _ _ _ _ _ _ ancId _ pre suf _ _ _ _ _ _ _ ih
  | @symProjBorrow Ω₀ _ _ _ _ _ _ _ _ _ ancId _ pre suf _ _ _ _ _ _ _ ih =>
    have hmap_pr : (Ω₀.updateAbsEntries ancId (pre ++ suf)).abs.map (fun B => (B.parents, B.regions)) =
        Ω₀.abs.map (fun B => (B.parents, B.regions)) := by
      simp only [SymState.updateAbsEntries, List.map_map, Function.comp_def]
      apply List.map_congr_left; intro B _; split <;> rfl
    obtain ⟨h1, h2⟩ := ih
    exact ⟨fun os hos => let ⟨v₀, hm, hp⟩ := h1 os hos; ⟨v₀, .tail _ hm, hp⟩,
      fun os hos htb => (ed_childProjLoansCover_of_map_pr aid hmap_pr os.2.2) ▸ h2 os hos htb⟩

private theorem ed_outSyms_sublist_mutBorrows {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁) :
    (outSyms.map Prod.fst).Sublist (es.flatMap mutBorrowsInAbsEntry) := by
  induction hrel with
  | nil _ => exact List.Sublist.slnil
  | borrowShr _ _ ih => exact ih
  | borrowMut _ _ _ _ _ _ _ _ ih =>
    simp only [List.map_cons, List.flatMap_cons, mutBorrowsInAbsEntry, List.cons_append]
    exact .cons_cons _ (ih.trans (List.sublist_append_right _ _))
  | projBorrows _ _ _ _ _ _ _ ih => exact ih
  | symProjBorrow _ _ _ _ _ _ _ ih => exact ih

/-- Unconditional `Nodup` of `outSyms.map Prod.fst` from `PartialStateWF.uniqueBorrowMut`. -/
theorem endAbsDag_outSyms_loans_nodup {krate : Crate} {allowNested : Bool}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hwf : PartialStateWF krate Ω)
    (hA : Ω.findAbs? aid = some A)
    (hrel : ReleaseAbsEntriesSyms allowNested aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid) :
    (outSyms.map Prod.fst).Nodup := by
  have hA_mem := dagEnd_findAbs?_mem hA
  have hnd_all := (SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω).mp hwf.uniqueBorrowMut
  have hsub_A : (mutBorrowsInAbs A).Sublist Ω.allMutBorrows := by
    obtain ⟨pre, suf, heq⟩ := List.mem_iff_append.mp hA_mem
    unfold SymState.allMutBorrows
    refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
    rw [heq, List.flatMap_append, List.flatMap_cons]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  exact (ed_outSyms_sublist_mutBorrows hrel).nodup (hsub_A.nodup hnd_all)

/-- Derives `hdisj_outSyms` (`((outSyms.filter (·.2.2.hasBorrows)).map (fun p => io p.1)).Nodup`)
    unconditionally from `PartialStateWF.uniqueBorrowMut` and `CharonWireCoherent.borrowMut_origin_inj`. -/
theorem endAbsDag_disjOutSyms_of_wire {GF : BundledGFunctors} {Eff : _root_.ITree.Effect.{0}}
    {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {ectx : EdgeResCtx ctx GF}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {io : LLBC.Loan → LLBC.Loan}
    (hwf : PartialStateWF krate Ω)
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hwire : CharonWireCoherent Ω io ectx) :
    ((outSyms.filter (·.2.2.hasBorrows)).map (fun p => io p.1)).Nodup := by
  have hA_mem := dagEnd_findAbs?_mem hA
  have hcan := ((RegionAbs.canEndNow_iff A).mp hcanEnd).1
  have ⟨hinA, _⟩ := ed_release_outSyms_in_A_and_cover hrel
  have hnd_loans := endAbsDag_outSyms_loans_nodup hwf hA hrel
  have haux : ∀ (xs : List (LLBC.Loan × SymId × SymTy)),
      (xs.map Prod.fst).Nodup →
      (∀ p ∈ xs, p ∈ outSyms) →
      ((xs.filter (·.2.2.hasBorrows)).map (fun p => io p.1)).Nodup := by
    intro xs; induction xs with
    | nil => intro _ _; exact .nil
    | cons hd rest ih =>
      rcases hd with ⟨ℓ₁, σ₁, ty₁⟩
      intro hnd hmem
      rw [List.map_cons, List.nodup_cons] at hnd
      by_cases htb : ty₁.hasBorrows = true
      · simp only [List.filter_cons, htb, ↓reduceIte, List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 fun q hq => hmem q (.tail _ hq)⟩
        rw [List.mem_map] at hm
        rcases hm with ⟨⟨ℓ₂, σ₂, ty₂⟩, h2_f, heq⟩
        have h2 := List.mem_filter.mp h2_f
        have hne_l : ℓ₂ ≠ ℓ₁ := fun h => by
          have hm_l : ℓ₂ ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(ℓ₂, σ₂, ty₂), h2.1, rfl⟩
          exact hnd.1 (h ▸ hm_l)
        obtain ⟨v₁, hm₁, hp₁⟩ := hinA (ℓ₁, σ₁, ty₁) (hmem _ (.head _))
        obtain ⟨v₂, hm₂, hp₂⟩ := hinA (ℓ₂, σ₂, ty₂) (hmem _ (.tail _ h2.1))
        exact hwire.borrowMut_origin_inj A hA_mem hcan ℓ₂ v₂ ty₂ hm₂ hp₂ h2.2
          ℓ₁ v₁ ty₁ hm₁ hp₁ htb hne_l heq
      · simp only [List.filter_cons, htb, Bool.false_eq_true, ↓reduceIte]
        exact ih hnd.2 fun q hq => hmem q (.tail _ hq)
  exact haux outSyms hnd_loans fun _ h => h

private theorem ed_unique_countP_eq_of_mem {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {x y : α}, xs.countP p = 1 → x ∈ xs → y ∈ xs → p x = true → p y = true → x = y
  | [], _, _, _, hx, _, _, _ => by cases hx
  | z :: zs, x, y, hc, hx, hy, hpx, hpy => by
    simp only [List.countP_cons] at hc
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · simp only [hpx, ↓reduceIte] at hc
      have hpos := List.countP_pos_iff.mpr ⟨y, hy', hpy⟩; omega
    · simp only [hpy, ↓reduceIte] at hc
      have hpos := List.countP_pos_iff.mpr ⟨x, hx', hpx⟩; omega
    · by_cases hpz : p z = true
      · simp only [hpz, ↓reduceIte] at hc
        have hpos := List.countP_pos_iff.mpr ⟨x, hx', hpx⟩; omega
      · simp only [hpz, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
        exact ed_unique_countP_eq_of_mem hc hx' hy' hpx hpy

private theorem ed_nodup_of_map_fst {α β : Type} :
    ∀ {xs : List (α × β)}, (xs.map Prod.fst).Nodup → xs.Nodup
  | [], _ => .nil
  | p :: xs, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    exact List.nodup_cons.mpr ⟨fun h => hnd.1 (List.mem_map_of_mem h), ed_nodup_of_map_fst hnd.2⟩

private theorem ed_abs_two_borrowMut_contra {krate : Crate} {Ω : SymState}
    (hwf : PartialStateWF krate Ω) {P A : RegionAbs} {ℓ : LLBC.Loan} {v₀ v₁ : SymVal}
    (hP : P ∈ Ω.abs) (hA : A ∈ Ω.abs) (hne : P ≠ A)
    (hm₀ : .borrowMut ℓ v₀ ∈ P.entries) (hm₁ : .borrowMut ℓ v₁ ∈ A.entries) : False := by
  have h1 : 1 ≤ P.countBorrowMut ℓ :=
    Nat.le_trans (by simp [AbsProjEntry.countBorrowMut])
      (ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countBorrowMut ℓ) hm₀)
  have h2 : 1 ≤ A.countBorrowMut ℓ :=
    Nat.le_trans (by simp [AbsProjEntry.countBorrowMut])
      (ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countBorrowMut ℓ) hm₁)
  have htwo := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := RegionAbs.countBorrowMut ℓ) hP hA hne
  have hle1 := (hwf.uniqueBorrowMut ℓ).2.2.2.2.2.1
  unfold SymState.absCountBorrowMut at hle1; omega

/-- Derives `hinner_routed_perm` directly from `CharonWireCoherent` + `EdgeResCtxWF` + `PartialStateWF` +
    wire-level absence of mutable incoming wires on immutable (`giveBackSlotTy? [r] = none`) regions. -/
theorem endAbsDag_innerRoutedPerm_of_noImmutWire
    {GF : BundledGFunctors} {Eff : _root_.ITree.Effect.{0}}
    {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {ectx : EdgeResCtx ctx GF}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {io : LLBC.Loan → LLBC.Loan}
    (hwf : PartialStateWF krate Ω)
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hwf_c : EdgeResCtxWF Ω ectx)
    (hwire : CharonWireCoherent Ω io ectx)
    (hnoImmutWire : ∀ C ∈ Ω.abs, aid ∈ C.parents →
      ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
      ∀ r ∈ C.regions, r ≠ .erased → os.2.2.containsRegion r = true →
      os.2.2.giveBackSlotTy? [r] = none →
      ∀ τ', (io os.1, r, τ') ∉ ectx.innerIn C.id) :
    ∀ C ∈ Ω.abs, aid ∈ C.parents →
      (((ectx.innerIn C.id).filter (dagEnd_isRoutedInner io outSyms)).map
        (fun (o, r, τ) => (.loanInner o r, τ))).Perm
        (dagEnd_routedInnerKeys io outSyms C) := by
  intro C hC hCpar
  have hA_mem := dagEnd_findAbs?_mem hA
  have hcan := (RegionAbs.canEndNow_iff A).mp hcanEnd
  have ⟨hinA, hcov⟩ := ed_release_outSyms_in_A_and_cover hrel
  have hdisj := endAbsDag_disjOutSyms_of_wire hwf hA hcanEnd hrel hwire
  have hnd_in_C : ((ectx.innerIn C.id).map (fun (o, r, _) => BackSlotKey.loanInner o r)).Nodup := by
    have hflat_nd : ((Ω.abs.flatMap fun B => ectx.inWiresOf B.id).map Prod.fst).Nodup := hwf_c.2.2.2.2.1
    obtain ⟨pre, suf, heq⟩ := List.mem_iff_append.mp hC
    have hsub1 : (ectx.inWiresOf C.id).Sublist (Ω.abs.flatMap fun B => ectx.inWiresOf B.id) := by
      rw [heq, List.flatMap_append, List.flatMap_cons]
      exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    have hnd_w := (hsub1.map Prod.fst).nodup hflat_nd
    dsimp only [EdgeResCtx.inWiresOf] at hnd_w
    rw [List.map_append, List.map_map] at hnd_w
    exact (List.nodup_append.mp hnd_w).1
  have hnd_lhs_fst : ((((ectx.innerIn C.id).filter (dagEnd_isRoutedInner io outSyms)).map
      (fun x : LLBC.Loan × RegionVar × SymTy => (BackSlotKey.loanInner x.1 x.2.1, x.2.2))).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact (List.filter_sublist.map (fun x : LLBC.Loan × RegionVar × SymTy => BackSlotKey.loanInner x.1 x.2.1)).nodup hnd_in_C
  have hnd_rhs_fst : ((dagEnd_routedInnerKeys io outSyms C).map Prod.fst).Nodup := by
    have haux : ∀ (xs : List (LLBC.Loan × SymId × SymTy)),
        ((xs.filter (·.2.2.hasBorrows)).map (fun p => io p.1)).Nodup →
        ((dagEnd_routedInnerKeys io xs C).map Prod.fst).Nodup := by
      intro xs; induction xs with
      | nil => intro _; exact .nil
      | cons hd rest ih_x =>
        rcases hd with ⟨ℓ, σ, ty⟩
        intro hnd_x
        by_cases htb : ty.hasBorrows = true
        · simp only [List.filter_cons, htb, ↓reduceIte, List.map_cons, List.nodup_cons] at hnd_x
          have ih := ih_x hnd_x.2
          simp only [dagEnd_routedInnerKeys, List.flatMap_cons, htb, ↓reduceIte, List.map_append]
          refine List.nodup_append.mpr ⟨?_, ih, ?_⟩
          · have hcpr_nd : (childProjRegs ty C).Nodup := by
              dsimp only [childProjRegs]
              have haux_ed : ∀ (n : Nat) (ys : List RegionVar), ys.length ≤ n → ys.eraseDups.Nodup := by
                intro n; induction n with
                | zero => intro ys hl; cases ys <;> simp at hl ⊢
                | succ n ih =>
                  intro ys hl; cases ys with | nil => simp | cons y ys =>
                    rw [List.eraseDups_cons, List.nodup_cons]
                    have hl' : (ys.filter (fun z => !(z == y))).length ≤ n := by
                      have := List.length_filter_le (fun z => !(z == y)) ys; simp at hl; omega
                    exact ⟨fun hm => by have hf := (List.mem_filter.mp (List.mem_eraseDups.mp hm)).2; simp at hf, ih _ hl'⟩
              exact haux_ed _ (C.regions.filter fun r => r != .erased && ty.containsRegion r) Nat.le.refl
            have hmap_nd : ((childProjRegs ty C).map (fun r => BackSlotKey.loanInner (io ℓ) r)).Nodup := by
              suffices aux : ∀ (xs : List RegionVar), xs.Nodup →
                  (xs.map (fun r => BackSlotKey.loanInner (io ℓ) r)).Nodup from aux _ hcpr_nd
              intro xs hnd; induction xs with
              | nil => exact .nil
              | cons r rs ih =>
                rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
                exact ⟨fun hm => hnd.1 (by
                  rw [List.mem_map] at hm; rcases hm with ⟨r', hr', heq⟩
                  rw [← (BackSlotKey.loanInner.inj heq).2]; exact hr'), ih hnd.2⟩
            have hsub_m : (((childProjRegs ty C).filterMap fun r => (ty.giveBackSlotTy? [r]).map fun τ_s =>
                (BackSlotKey.loanInner (io ℓ) r, τ_s)).map Prod.fst).Sublist
                ((childProjRegs ty C).map (fun r => BackSlotKey.loanInner (io ℓ) r)) := by
              suffices aux : ∀ (xs : List RegionVar),
                  ((xs.filterMap fun r => (ty.giveBackSlotTy? [r]).map fun τ_s =>
                    (BackSlotKey.loanInner (io ℓ) r, τ_s)).map Prod.fst).Sublist
                  (xs.map (fun r => BackSlotKey.loanInner (io ℓ) r)) from aux _
              intro xs; induction xs with
              | nil => exact .slnil
              | cons r rs ih =>
                simp only [List.filterMap_cons, List.map_cons]
                cases ty.giveBackSlotTy? [r] with
                | none => exact ih.trans (List.sublist_cons_self _ _)
                | some τ_s => exact .cons_cons _ ih
            exact hsub_m.nodup hmap_nd
          · intro k hk1 _ hk2 rfl
            rw [List.mem_map] at hk1 hk2
            rcases hk1 with ⟨⟨k₁, τ₁⟩, h1, rfl⟩; rcases hk2 with ⟨⟨k₂, τ₂⟩, h2, heq⟩
            rcases List.mem_filterMap.mp h1 with ⟨r₁, _, hr₁⟩
            rcases Option.map_eq_some_iff.mp hr₁ with ⟨_, _, h1_eq⟩
            have hk₁ : k₁ = .loanInner (io ℓ) r₁ := (Prod.mk.inj h1_eq).1.symm
            rw [List.mem_flatMap] at h2
            rcases h2 with ⟨⟨ℓ₂, σ₂, ty₂⟩, h2_mem, h2_k⟩
            by_cases htb₂ : ty₂.hasBorrows = true
            · simp only [htb₂, ↓reduceIte] at h2_k
              rcases List.mem_filterMap.mp h2_k with ⟨r₂, _, hr₂⟩
              rcases Option.map_eq_some_iff.mp hr₂ with ⟨_, _, h2_eq⟩
              have hk₂ : k₂ = .loanInner (io ℓ₂) r₂ := (Prod.mk.inj h2_eq).1.symm
              have heq_o : io ℓ₂ = io ℓ := (BackSlotKey.loanInner.inj (hk₂.symm.trans (heq.trans hk₁))).1
              exact hnd_x.1 (List.mem_map.mpr ⟨(ℓ₂, σ₂, ty₂), List.mem_filter.mpr ⟨h2_mem, htb₂⟩, heq_o⟩)
            · simp [htb₂] at h2_k
        · simp only [List.filter_cons, htb, Bool.false_eq_true, ↓reduceIte] at hnd_x
          simp only [dagEnd_routedInnerKeys, List.flatMap_cons, htb, Bool.false_eq_true, ↓reduceIte,
            List.nil_append]
          exact ih_x hnd_x
    exact haux outSyms hdisj
  refine (List.perm_ext_iff_of_nodup (ed_nodup_of_map_fst hnd_lhs_fst)
      (ed_nodup_of_map_fst hnd_rhs_fst)).mpr fun ⟨k, τ⟩ => ?_
  have hmem_fwd : ∀ (ℓ₀ : LLBC.Loan) (σ₀ : SymId) (ty₀ : SymTy) (r : RegionVar) (τ₀ : SymTy),
      (ℓ₀, σ₀, ty₀) ∈ outSyms → ty₀.hasBorrows = true →
      r ∈ C.regions → r ≠ .erased → ty₀.containsRegion r = true → ty₀.giveBackSlotTy? [r] = some τ₀ →
      (io ℓ₀, r, τ₀) ∈ ectx.innerIn C.id := by
    intro ℓ₀ σ₀ ty₀ r τ₀ hos htb hr hne hcon hgb
    obtain ⟨v₀, hm₀, hp₀⟩ := hinA (ℓ₀, σ₀, ty₀) hos
    have hc := hcov (ℓ₀, σ₀, ty₀) hos htb
    unfold childProjLoansCover at hc
    have hc_all := ((Bool.and_eq_true _ _).mp hc).2
    have hc1 := beq_iff_eq.mp ((Bool.or_eq_true _ _).mp
      (List.all_eq_true.mp hc_all r ((SymTy.containsRegion_iff_mem_allRegions r ty₀).mp hcon))
      |>.resolve_left (by simp [beq_false_of_ne hne]))
    have hAid : A.id = aid := dagEnd_findAbs?_id hA
    obtain ⟨C_t, hCt, hCt_par, hCt_reg, hCt_in, _⟩ :=
      hwire.innerIn_unreleased_complete_exact A hA_mem hcan.1 ℓ₀ v₀ ty₀ hm₀ hp₀ htb r τ₀ hne hcon hgb
        ⟨C, hC, hAid.symm ▸ hCpar, hr⟩
    have hC_ne : C.id ≠ aid := fun he => by
      have hCA := hwf.abs_eq_of_findAbs? hA hC he; subst hCA; rw [hcan.2.2] at hCpar; cases hCpar
    have hCt_ne : C_t.id ≠ aid := fun he => by
      have hCA := hwf.abs_eq_of_findAbs? hA hCt he; subst hCA; rw [hcan.2.2] at hCt_par; cases hCt_par
    have hC_rem : C ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr hC_ne⟩
    have hCt_rem : C_t ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hCt, bne_iff_ne.mpr hCt_ne⟩
    have hCt_par' : aid ∈ C_t.parents := hAid ▸ hCt_par
    have hCt_eq : C_t = C := ed_unique_countP_eq_of_mem hc1 hCt_rem hC_rem
      (by simp [hCt_par', hCt_reg]) (by simp [hCpar, hr])
    rwa [← hCt_eq]
  constructor
  · intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨⟨o, r, τ'⟩, hf, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    rw [List.mem_filter] at hf
    rcases hf with ⟨hm_in, hrt⟩
    dsimp only [dagEnd_isRoutedInner] at hrt
    rw [List.any_eq_true] at hrt
    rcases hrt with ⟨⟨ℓ₀, σ₀, ty₀⟩, hos, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
    rcases hcond with ⟨⟨⟨htb, rfl⟩, hr_ne⟩, hcon⟩
    obtain ⟨hr_c, _, hdisj_w⟩ := hwire.innerIn_backed C hC (io ℓ₀) r τ' hm_in
    have hreg_cpr : r ∈ childProjRegs ty₀ C := by
      simp [childProjRegs, List.mem_eraseDups, List.mem_filter, hr_c, hr_ne, hcon]
    cases hgb : ty₀.giveBackSlotTy? [r] with
    | some τ_A =>
      have hin_A := hmem_fwd ℓ₀ σ₀ ty₀ r τ_A hos htb hr_c hr_ne hcon hgb
      have hinj_k : ∀ x ∈ ectx.innerIn C.id, ∀ y ∈ ectx.innerIn C.id,
          BackSlotKey.loanInner x.1 x.2.1 = BackSlotKey.loanInner y.1 y.2.1 → x = y := by
        suffices aux : ∀ (ws : List (LLBC.Loan × RegionVar × SymTy)),
            (ws.map (fun w => BackSlotKey.loanInner w.1 w.2.1)).Nodup →
            ∀ x ∈ ws, ∀ y ∈ ws, BackSlotKey.loanInner x.1 x.2.1 = BackSlotKey.loanInner y.1 y.2.1 → x = y from
          aux (ectx.innerIn C.id) hnd_in_C
        intro ws; induction ws with
        | nil => intro _ _ hx _ _ _; cases hx
        | cons z zs ih =>
          intro hnd x hx y hy hkeq
          rw [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exfalso; exact hnd.1 (hkeq ▸ List.mem_map_of_mem hy')
          · exfalso; exact hnd.1 (hkeq.symm ▸ List.mem_map_of_mem hx')
          · exact ih hnd.2 x hx' y hy' hkeq
      have heq_w := hinj_k (io ℓ₀, r, τ') hm_in (io ℓ₀, r, τ_A) hin_A rfl
      have hτeq : τ' = τ_A := (Prod.mk.inj (Prod.mk.inj heq_w).2).2
      subst hτeq
      dsimp only [dagEnd_routedInnerKeys]; rw [List.mem_flatMap]
      refine ⟨(ℓ₀, σ₀, ty₀), hos, ?_⟩
      simp only [htb, ↓reduceIte, List.mem_filterMap]
      exact ⟨r, hreg_cpr, by simp [hgb]⟩
    | none =>
      exact False.elim (hnoImmutWire C hC hCpar (ℓ₀, σ₀, ty₀) hos htb r hr_c hr_ne hcon hgb τ' hm_in)
  · intro hm
    dsimp only [dagEnd_routedInnerKeys] at hm
    rw [List.mem_flatMap] at hm
    rcases hm with ⟨⟨ℓ₀, σ₀, ty₀⟩, hos, hm_k⟩
    by_cases htb : ty₀.hasBorrows = true
    · simp only [htb, ↓reduceIte, List.mem_filterMap, Option.map_eq_some_iff] at hm_k
      rcases hm_k with ⟨r, hr_cpr, τ_s, hgb, hkeq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkeq
      simp only [childProjRegs, List.mem_eraseDups, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hr_cpr
      have hr_c := hr_cpr.1
      have hr_ne := hr_cpr.2.1
      have hcon : ty₀.containsRegion r = true := hr_cpr.2.2
      have hin := hmem_fwd ℓ₀ σ₀ ty₀ r τ_s hos htb hr_c hr_ne hcon hgb
      rw [List.mem_map]
      refine ⟨(io ℓ₀, r, τ_s), List.mem_filter.mpr ⟨hin, ?_⟩, rfl⟩
      dsimp only [dagEnd_isRoutedInner]
      exact List.any_eq_true.mpr ⟨(ℓ₀, σ₀, ty₀), hos, by simp [htb, bne_iff_ne.mpr hr_ne, hcon]⟩
    · simp [htb] at hm_k

/-- Derives `hinner_routed_perm` from `CharonWireCoherent` + `noCoParentSlotOverlap` (zero `∀ wit`!). -/
theorem endAbsDag_innerRoutedPerm_of_wire
    {GF : BundledGFunctors} {Eff : _root_.ITree.Effect.{0}}
    {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {ectx : EdgeResCtx ctx GF}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {io : LLBC.Loan → LLBC.Loan}
    (hwf : PartialStateWF krate Ω)
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hwf_c : EdgeResCtxWF Ω ectx)
    (hwire : CharonWireCoherent Ω io ectx)
    (hnoOverlap : ∀ C ∈ Ω.abs, aid ∈ C.parents →
      ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
      ∀ r ∈ C.regions, r ≠ .erased → os.2.2.containsRegion r = true →
      (∀ P ∈ Ω.abs, P.id ∈ C.parents → P.id ≠ aid →
        ∀ ℓ₁ v₁ ty₁, .borrowMut ℓ₁ v₁ ∈ P.entries →
        v₁.absBorrowMutPointeeTy? = some ty₁ → ty₁.hasBorrows = true →
        ty₁.giveBackSlotTy? [r] = none) ∧
      (os.2.2.giveBackSlotTy? [r] = none →
        ∀ M ∈ Ω.abs, M.id ∈ C.parents → M.canEnd = true)) :
    ∀ C ∈ Ω.abs, aid ∈ C.parents →
      (((ectx.innerIn C.id).filter (dagEnd_isRoutedInner io outSyms)).map
        (fun (o, r, τ) => (.loanInner o r, τ))).Perm
        (dagEnd_routedInnerKeys io outSyms C) := by
  refine endAbsDag_innerRoutedPerm_of_noImmutWire hwf hA hcanEnd hrel hwf_c hwire ?_
  intro C hC hCpar ⟨ℓ₀, σ₀, ty₀⟩ hos htb r hr_c hr_ne hcon hgb τ' hm_in
  have hA_mem := dagEnd_findAbs?_mem hA
  have hcan := (RegionAbs.canEndNow_iff A).mp hcanEnd
  have ⟨hinA, _⟩ := ed_release_outSyms_in_A_and_cover hrel
  have ⟨hnoCoP, hnoNonEnd⟩ := hnoOverlap C hC hCpar (ℓ₀, σ₀, ty₀) hos htb r hr_c hr_ne hcon
  obtain ⟨_, _, hdisj_w⟩ := hwire.innerIn_backed C hC (io ℓ₀) r τ' hm_in
  rcases hdisj_w with ⟨P, hP, hPpar, ℓ₁, v₁, ty₁, hbm₁, hpt₁, htb₁, horig₁, hgb₁⟩ | ⟨M, hM, hMpar, hcanM⟩
  · by_cases hPid : P.id = aid
    · have hPA : P = A := hwf.abs_eq_of_findAbs? hA hP hPid
      rw [hPA] at hbm₁
      obtain ⟨v₀, hm₀, hp₀⟩ := hinA (ℓ₀, σ₀, ty₀) hos
      have hℓeq : ℓ₁ = ℓ₀ := Classical.byContradiction fun hne =>
        hwire.borrowMut_origin_inj A hA_mem hcan.1 ℓ₁ v₁ ty₁ hbm₁ hpt₁ htb₁ ℓ₀ v₀ ty₀ hm₀ hp₀ htb hne horig₁
      subst hℓeq
      have hveq : v₁ = v₀ := by
        have hnd_A : (mutBorrowsInAbs A).Nodup := by
          obtain ⟨pre, suf, heq⟩ := List.mem_iff_append.mp hA_mem
          have hnd_all := (SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω).mp hwf.uniqueBorrowMut
          have hsub : (mutBorrowsInAbs A).Sublist Ω.allMutBorrows := by
            unfold SymState.allMutBorrows; refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
            rw [heq, List.flatMap_append, List.flatMap_cons]
            exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
          exact hsub.nodup hnd_all
        dsimp only [mutBorrowsInAbs] at hnd_A
        suffices aux : ∀ (es : List AbsProjEntry), (es.flatMap mutBorrowsInAbsEntry).Nodup →
            .borrowMut ℓ₁ v₁ ∈ es → .borrowMut ℓ₁ v₀ ∈ es → v₁ = v₀ from aux A.entries hnd_A hbm₁ hm₀
        intro es; induction es with
        | nil => intro _ h1 _; cases h1
        | cons e es ih =>
          intro hnd h1 h2; simp only [List.flatMap_cons] at hnd
          rcases List.mem_cons.mp h1 with h1_eq | h1' <;> rcases List.mem_cons.mp h2 with h2_eq | h2'
          · exact (AbsProjEntry.borrowMut.inj (h1_eq.trans h2_eq.symm)).2
          · subst h1_eq; exfalso; simp only [mutBorrowsInAbsEntry, List.cons_append, List.nodup_cons, List.mem_append] at hnd
            exact hnd.1 (Or.inr (List.mem_flatMap.mpr ⟨.borrowMut ℓ₁ v₀, h2', by simp [mutBorrowsInAbsEntry]⟩))
          · subst h2_eq; exfalso; simp only [mutBorrowsInAbsEntry, List.cons_append, List.nodup_cons, List.mem_append] at hnd
            exact hnd.1 (Or.inr (List.mem_flatMap.mpr ⟨.borrowMut ℓ₁ v₁, h1', by simp [mutBorrowsInAbsEntry]⟩))
          · exact ih ((List.sublist_append_right _ _).nodup hnd) h1' h2'
      subst hveq; rw [hp₀] at hpt₁; cases hpt₁; rw [hgb] at hgb₁; cases hgb₁
    · rw [hnoCoP P hP hPpar hPid ℓ₁ v₁ ty₁ hbm₁ hpt₁ htb₁] at hgb₁; cases hgb₁
  · rw [hnoNonEnd hgb M hM hMpar] at hcanM; cases hcanM

end PureEndAbsDagInvariants

/-! ## Section 2A: `EndAbsDagSideCond`, `EndAbsDagNestedOutHook`, & Wire / Root / Box Preservation -/

section SideCondAndPreservation

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem ed_valSymBShrFracSum_zero_of_hasBorrows_false
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ v : SymVal, v.hasBorrows = false → valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v = 0 := by
  intro v hb
  induction v using SymVal.ind with
  | symB _ _ => simp [SymVal.hasBorrows] at hb
  | loanShr ℓ snap ih =>
    rw [valSymBShrFracSum.eq_def]; dsimp only
    split
    · rfl
    · exact ih (by simpa [SymVal.hasBorrows] using hb)
  | box _ ih =>
    rw [valSymBShrFracSum.eq_def]
    exact ih (by simpa [SymVal.hasBorrows] using hb)
  | borrowMut _ _ _ => simp [SymVal.hasBorrows] at hb
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.hasBorrows, List.any_eq_false] at hb
    rw [valSymBShrFracSum.eq_def]
    suffices ∀ gs : List SymVal, (∀ g ∈ gs, valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys g = 0) →
        valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys gs = 0 from
      this fs fun g hg => ih g hg (Bool.eq_false_iff.mpr fun ht => hb ⟨g, hg⟩ (List.mem_attach _ _) ht)
    intro gs hgs; induction gs with
    | nil => rw [valSymBShrFracSumList.eq_def]
    | cons g gs ihg =>
      rw [valSymBShrFracSumList.eq_def]; dsimp only
      rw [hgs g (.head _), ihg (fun z hz => hgs z (.tail _ hz)), Rat.add_zero]
  | _ => rw [valSymBShrFracSum.eq_def]

/-- Linear resource for sized `.borrowMut ℓ (.sym σ ty)` values evacuated into `Ω_fin.anons`. -/
noncomputable def SizedAnonMutPlace (sc : CharonStateCtx T GF Eff pc krate fd)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (p : LLBC.Loan × SymId × SymTy) : IProp GF :=
  if p.2.2.hasBorrows then emp
  else
    match sc.env.resolve? p.2.2 with
    | some H =>
      if isUnsizedTarget sc.env p.2.2 then emp
      else iprop(∃ (pr : MrPlace) (v_in : LLBCVal),
        ((L p.1) ↦addr pr) ∗ H.semInterp.ownPlace γt pr v_in)
    | none => emp

noncomputable def SizedAnonMutPlaces (sc : CharonStateCtx T GF Eff pc krate fd)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) : IProp GF :=
  iprop([∗list] p ∈ outSyms, SizedAnonMutPlace sc L γt p)

/-- Clean, `wit`-free side-condition bundle for `ReorgOneWithEnv.endAbsDag`. -/
structure EndAbsDagSideCond
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {Ω Ω_mid : SymState}
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid) : Prop where
  flatMutResolve :
    ∀ os ∈ outSyms, os.2.2.hasBorrows = false → Nonempty (sc.ctx.carrier os.2.2) →
      (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? os.2.2 = some H) ∧
      ((∃ e_sl, ovsStripPatternsCore os.2.2 = .slice e_sl) → isUnsizedTarget sc.env os.2.2 = true)
  noCoParentSlotOverlap :
    ∀ C ∈ Ω.abs, aid ∈ C.parents →
      ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
      ∀ r ∈ C.regions, r ≠ .erased → os.2.2.containsRegion r = true →
      (∀ P ∈ Ω.abs, P.id ∈ C.parents → P.id ≠ aid →
        ∀ ℓ₁ v₁ ty₁, .borrowMut ℓ₁ v₁ ∈ P.entries →
        v₁.absBorrowMutPointeeTy? = some ty₁ → ty₁.hasBorrows = true →
        ty₁.giveBackSlotTy? [r] = none) ∧
      (os.2.2.giveBackSlotTy? [r] = none →
        ∀ M ∈ Ω.abs, M.id ∈ C.parents → M.canEnd = true)

/-- Flat constructor (`mk_flat`) for `EndAbsDagSideCond`. -/
theorem EndAbsDagSideCond.mk_flat
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {Ω Ω_mid : SymState}
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hflat_out : ∀ os ∈ outSyms, os.2.2.hasBorrows = false)
    (hflatRes : ∀ os ∈ outSyms, os.2.2.hasBorrows = false → Nonempty (sc.ctx.carrier os.2.2) →
      (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? os.2.2 = some H) ∧
      ((∃ e_sl, ovsStripPatternsCore os.2.2 = .slice e_sl) → isUnsizedTarget sc.env os.2.2 = true)) :
    EndAbsDagSideCond sc hA hcanEnd hrel where
  flatMutResolve := hflatRes
  noCoParentSlotOverlap := fun _ _ _ os hos htb => by rw [hflat_out os hos] at htb; cases htb

/-- Composable `slotRes`-to-`SymBValEntry` bridge for nested borrow-bearing `outSyms` during `endAbsDag`. -/
def EndAbsDagNestedOutHook
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState) (outSyms : List (LLBC.Loan × SymId × SymTy))
    (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare := ∅) : Prop :=
  ∀ (Γ_base : SymValTypedEnv T GF Eff pc) (Γ_symB_base : SymBValEnv)
    (env_base : SymExecEnv sc.ctx) (valsB_base : SymValEnv sc.ctx)
    (placePin : BackSlotKey → List MrPlace) (avoidSyms complSyms : List SymId),
    (∀ p ∈ outSyms.filter (·.2.2.hasBorrows), p.2.1 ∉ complSyms) →
    ⊢@{IProp GF}
    ([∗list] p ∈ outSyms.filter (·.2.2.hasBorrows),
      ∃ a_l1 : sc.ctx.carrier p.2.2,
        ⌜env_base.vals p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.2.2 a_l1⌝ ∗
        LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan p.1) p.2.2 a_l1) -∗
    ComplSymsTokBag sc.env.krate L Γ_symB_base S γt complSyms -∗
    |={⊤}=> ∃ (Γ_ext : SymValTypedEnv T GF Eff pc) (Γ_symB_ext : SymBValEnv)
      (valsB_ext : SymValEnv sc.ctx) (llbc_nested : LLBC.Loan → LLBCVal)
      (nestedApp? : LLBC.Loan → Option TyApp) (complSyms' : List SymId),
      ⌜(∀ s ∈ avoidSyms, Γ_ext.get? s = Γ_base.get? s) ∧
       (∀ s ∈ avoidSyms, valsB_ext s = valsB_base s) ∧
       valsB_ext.stat = valsB_base.stat ∧
       (∀ σ, (∀ p ∈ outSyms.filter (·.2.2.hasBorrows), p.2.1 ≠ σ) →
         Γ_symB_ext.get? σ = Γ_symB_base.get? σ) ∧
       (∀ σ ∈ complSyms', σ ∈ complSyms) ∧
       (∀ p ∈ outSyms.filter (·.2.2.hasBorrows),
         ∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier p.2.2),
           Γ_symB_ext.get? p.2.1 = some e ∧
           e.origTy = p.2.2 ∧
           SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans)
             valsB_ext e.inner e.valSym p.2.2 ∧
           env_base.vals p.2.1 p.2.2 = some a_l1 ∧
           EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans)
             valsB_ext e.valSym p.2.2 a_l1 ∧
           (∀ s τ₀, (symValContainsSymTy s τ₀ e.valSym ∨ SymBInnerContainsSymTy s τ₀ e.inner) →
             SymBindingCoherent sc.env sc.ctx sc.bridge Γ_ext valsB_ext s τ₀) ∧
           (∀ ℓ, (e.valSym.containsBorrowShrRes ℓ = true ∨ e.inner.containsLoanShr ℓ = true ∨
               e.inner.containsBorrowShrRes ℓ = true) → (S.get? (L ℓ)).isSome = true) ∧
           (∀ owns₀ L₀ ℓ_p, valResFracSum owns₀ L₀ e.fracMap ℓ_p e.valSym = 0)) ∧
       (∀ owns₀ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r →
         ((outSyms.filter (·.2.2.hasBorrows)).map fun p =>
           valSymBShrFracSum owns₀ Γ_symB_ext L (L ℓ_r) (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum +
           complSymsShrFracSum sc.env.krate Γ_symB_ext L (L ℓ_r) complSyms' =
         complSymsShrFracSum sc.env.krate Γ_symB_base L (L ℓ_r) complSyms) ∧
       (∀ owns₀ ℓ_v,
         (AbsHostedLoanShr Ω' ℓ_v ∨ (∃ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r ∧ ℓ_v ≠ ℓ_r ∧ L ℓ_v = L ℓ_r)) →
         ((outSyms.filter (·.2.2.hasBorrows)).map fun p =>
           valSymBShrFracSum owns₀ Γ_symB_ext id ℓ_v (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum +
           complSymsShrFracSum sc.env.krate Γ_symB_ext id ℓ_v complSyms' =
         complSymsShrFracSum sc.env.krate Γ_symB_base id ℓ_v complSyms)⌝ ∗
      ([∗list] p ∈ outSyms.filter (·.2.2.hasBorrows),
        match nestedApp? p.1 with
        | none => AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
            Ω' env_base placePin (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) (llbc_nested p.1)
        | some t_u => ⌜SymTyAppCompat sc.env (.ref .erased p.2.2 .Mut) t_u⌝ ∗
            ownValNoAddrAppOpt sc.env.hκ.toInstCtx γt t_u (llbc_nested p.1)) ∗
      ([∗list] p ∈ outSyms.filter (·.2.2.hasBorrows),
        OwnValLoanFrac sc.env L Γ_ext Γ_symB_ext S γt BorShrFracMap.empty
          (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) (llbc_nested p.1)) ∗
      ComplSymsTokBag sc.env.krate L Γ_symB_ext S γt complSyms'

/-- Trivial inhabitant of `EndAbsDagNestedOutHook` when all `outSyms` are borrow-free (`hasBorrows = false`). -/
theorem EndAbsDagNestedOutHook.of_flat
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState) {outSyms : List (LLBC.Loan × SymId × SymTy)}
    (hflat : ∀ p ∈ outSyms, p.2.2.hasBorrows = false)
    (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare := ∅) :
    EndAbsDagNestedOutHook sc γt L S slotRes U Ω' outSyms extShrLoans := by
  intro Γ_base Γ_symB_base env_base valsB_base placePin avoidSyms complSyms _
  have hnil : outSyms.filter (·.2.2.hasBorrows) = [] :=
    List.filter_eq_nil_iff.mpr fun p hp => by simp [hflat p hp]
  rw [hnil]
  iintro _ Hcomp
  imodintro
  iexists Γ_base, Γ_symB_base, valsB_base, (fun _ => .unit), (fun _ => none), complSyms
  isplitr
  · ipureintro
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ h => h,
      fun _ hm => (by cases hm), fun _ _ _ => Rat.zero_add _, fun _ _ _ => Rat.zero_add _⟩
  isplitl []
  · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  isplitl []
  · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  · iexact Hcomp

private theorem ed_upd_mem_helper {e e_rm : AbsProjEntry} {pre suf : List AbsProjEntry}
    (h : e ∈ pre ++ suf) : e ∈ pre ++ [e_rm] ++ suf := by
  rcases List.mem_append.mp h with hp | hs
  · exact List.mem_append_left _ (List.mem_append_left _ hp)
  · exact List.mem_append_right _ hs

private theorem ed_upd_mem_rev_helper {e e_rm : AbsProjEntry} {pre suf : List AbsProjEntry}
    (hne : e ≠ e_rm) (h : e ∈ pre ++ [e_rm] ++ suf) : e ∈ pre ++ suf := by
  rcases List.mem_append.mp h with hps | hs
  · rcases List.mem_append.mp hps with hp | hm
    · exact List.mem_append_left _ hp
    · simp only [List.mem_singleton] at hm; exact False.elim (hne hm)
  · exact List.mem_append_right _ hs

theorem ed_release_entries_rel {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁) :
    (∀ B ∈ Ω₁.abs, ∃ B₀ ∈ Ω₀.abs, B₀.id = B.id ∧ B.canEnd = B₀.canEnd ∧
      (∀ ℓ ty, .loanMut ℓ ty ∈ B.entries → .loanMut ℓ ty ∈ B₀.entries) ∧
      (∀ ℓ v, .borrowMut ℓ v ∈ B.entries → .borrowMut ℓ v ∈ B₀.entries) ∧
      (∀ ℓ sn, .loanShr ℓ sn ∈ B.entries → .loanShr ℓ sn ∈ B₀.entries) ∧
      (∀ ℓ ty, .borrowShr ℓ ty ∈ B.entries → .borrowShr ℓ ty ∈ B₀.entries)) ∧
    (∀ B₀ ∈ Ω₀.abs, ∃ B ∈ Ω₁.abs, B.id = B₀.id ∧ B.parents = B₀.parents ∧ B.regions = B₀.regions ∧
      B.canEnd = B₀.canEnd ∧
      (∀ ℓ ty, .loanMut ℓ ty ∈ B₀.entries → .loanMut ℓ ty ∈ B.entries) ∧
      (∀ ℓ v, .borrowMut ℓ v ∈ B₀.entries → .borrowMut ℓ v ∈ B.entries) ∧
      (∀ ℓ sn, .loanShr ℓ sn ∈ B₀.entries → .loanShr ℓ sn ∈ B.entries) ∧
      (∀ ℓ ty, .borrowShr ℓ ty ∈ B₀.entries → .borrowShr ℓ ty ∈ B.entries)) ∧
    (∀ u v, Ω₁.getAnon? u = some v →
      Ω₀.getAnon? u = some v ∨
      (∃ ℓ ty, .borrowShr ℓ ty ∈ es ∧ v = .borrowShr ℓ ty) ∨
      (∃ ℓ σ ty, (ℓ, σ, ty) ∈ outSyms ∧ v = .borrowMut ℓ (SymVal.mkSym σ ty))) ∧
    (∀ x s, Ω₁.getLocal? x = some s ↔ Ω₀.getLocal? x = some s) ∧
    (∀ ℓ, Ω₁.getStaticLoan? ℓ = Ω₀.getStaticLoan? ℓ) := by
  induction hrel with
  | nil Ω =>
    exact ⟨fun B hB => ⟨B, hB, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩,
      fun B hB => ⟨B, hB, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩,
      fun u v hu => Or.inl hu, fun _ _ => Iff.rfl, fun _ => rfl⟩
  | @borrowShr Ω Ω' ℓ₀ ty₀ es' outSyms' projLinks' u₀ hfr _ ih =>
    rcases ih with ⟨hbwd, hfwd, han, hloc, hst⟩
    refine ⟨hbwd, hfwd, fun u v hu => ?_, hloc, hst⟩
    rcases han u v hu with hu' | ⟨ℓ, ty, hm, hv⟩ | ⟨ℓ, σ, ty, hm, hv⟩
    · by_cases huu : u = u₀
      · subst huu; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
        exact Or.inr (Or.inl ⟨ℓ₀, ty₀, .head _, rfl⟩)
      · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'
        exact Or.inl hu'
    · exact Or.inr (Or.inl ⟨ℓ, ty, .tail _ hm, hv⟩)
    · exact Or.inr (Or.inr ⟨ℓ, σ, ty, hm, hv⟩)
  | @borrowMut Ω Ω' ℓ₀ _ ty₀ es' outSyms' projLinks' u₀ σ₀ _ _ _ hfa hfs _ _ _ ih =>
    rcases ih with ⟨hbwd, hfwd, han, hloc, hst⟩
    let Ω_step :=
      let Ω₁ := Ω.setAnon u₀ (.borrowMut ℓ₀ (SymVal.mkSym σ₀ ty₀))
      if ty₀.hasBorrows = true then { Ω₁ with abs := depositChildProjLoans aid σ₀ ty₀ Ω₁.abs } else Ω₁
    have hstep_abs_bwd : ∀ B ∈ Ω_step.abs, ∃ B₀ ∈ Ω.abs, B₀.id = B.id ∧ B.canEnd = B₀.canEnd ∧
        (∀ ℓ ty, .loanMut ℓ ty ∈ B.entries → .loanMut ℓ ty ∈ B₀.entries) ∧
        (∀ ℓ v, .borrowMut ℓ v ∈ B.entries → .borrowMut ℓ v ∈ B₀.entries) ∧
        (∀ ℓ sn, .loanShr ℓ sn ∈ B.entries → .loanShr ℓ sn ∈ B₀.entries) ∧
        (∀ ℓ ty, .borrowShr ℓ ty ∈ B.entries → .borrowShr ℓ ty ∈ B₀.entries) := fun B hB => by
      by_cases htb : ty₀.hasBorrows = true
      · simp only [Ω_step, htb, ↓reduceIte, dagEnd_depositChildProjLoans_eq, List.mem_map, SymState.setAnon] at hB
        rcases hB with ⟨B₀, hB₀, rfl⟩
        refine ⟨B₀, hB₀, (dagEnd_depositOne_id aid σ₀ ty₀ B₀).symm, dagEnd_depositOne_canEnd aid σ₀ ty₀ B₀, ?_, ?_, ?_, ?_⟩
        all_goals exact fun _ _ h => (dagEnd_depositOne_mem_entry h).elim id (fun hcon => by cases hcon)
      · simp only [Ω_step, htb, Bool.false_eq_true, ↓reduceIte, SymState.setAnon] at hB
        exact ⟨B, hB, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
    have hstep_abs_fwd : ∀ B₀ ∈ Ω.abs, ∃ B ∈ Ω_step.abs, B.id = B₀.id ∧ B.parents = B₀.parents ∧
        B.regions = B₀.regions ∧ B.canEnd = B₀.canEnd ∧
        (∀ ℓ ty, .loanMut ℓ ty ∈ B₀.entries → .loanMut ℓ ty ∈ B.entries) ∧
        (∀ ℓ v, .borrowMut ℓ v ∈ B₀.entries → .borrowMut ℓ v ∈ B.entries) ∧
        (∀ ℓ sn, .loanShr ℓ sn ∈ B₀.entries → .loanShr ℓ sn ∈ B.entries) ∧
        (∀ ℓ ty, .borrowShr ℓ ty ∈ B₀.entries → .borrowShr ℓ ty ∈ B.entries) := fun B₀ hB₀ => by
      by_cases htb : ty₀.hasBorrows = true
      · refine ⟨dagEnd_depositOne aid σ₀ ty₀ B₀, ?_, dagEnd_depositOne_id _ _ _ _,
          dagEnd_depositOne_parents _ _ _ _, dagEnd_depositOne_regions _ _ _ _,
          dagEnd_depositOne_canEnd _ _ _ _, ?_, ?_, ?_, ?_⟩
        · simp only [Ω_step, htb, ↓reduceIte, dagEnd_depositChildProjLoans_eq, SymState.setAnon]
          exact List.mem_map_of_mem hB₀
        all_goals (intro _ _ h; dsimp only [dagEnd_depositOne]; split <;>
          first | exact h | (split <;> first | exact h | exact List.mem_append_left _ h))
      · refine ⟨B₀, by simp only [Ω_step, htb, Bool.false_eq_true, ↓reduceIte, SymState.setAnon]; exact hB₀,
          rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨Bs, hBs, hid1, hcan1, hl1, hb1, hs1, hsh1⟩ := hbwd B hB
      obtain ⟨B₀, hB₀, hid0, hcan0, hl0, hb0, hs0, hsh0⟩ := hstep_abs_bwd Bs hBs
      exact ⟨B₀, hB₀, hid0.trans hid1, hcan1.trans hcan0, fun ℓ ty h => hl0 ℓ ty (hl1 ℓ ty h),
        fun ℓ v h => hb0 ℓ v (hb1 ℓ v h), fun ℓ sn h => hs0 ℓ sn (hs1 ℓ sn h),
        fun ℓ ty h => hsh0 ℓ ty (hsh1 ℓ ty h)⟩
    · intro B₀ hB₀
      obtain ⟨Bs, hBs, h1, h2, h3, h4, hl1, hb1, hs1, hsh1⟩ := hstep_abs_fwd B₀ hB₀
      obtain ⟨B, hB, k1, k2, k3, k4, kl, kb, ks, ksh⟩ := hfwd Bs hBs
      exact ⟨B, hB, k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4,
        fun ℓ ty h => kl ℓ ty (hl1 ℓ ty h), fun ℓ v h => kb ℓ v (hb1 ℓ v h),
        fun ℓ sn h => ks ℓ sn (hs1 ℓ sn h), fun ℓ ty h => ksh ℓ ty (hsh1 ℓ ty h)⟩
    · intro u v hu
      rcases han u v hu with hu' | ⟨ℓ, ty, hm, hv⟩ | ⟨ℓ, σ, ty, hm, hv⟩
      · have hu_eq : Ω_step.getAnon? u = (Ω.setAnon u₀ (.borrowMut ℓ₀ (SymVal.mkSym σ₀ ty₀))).getAnon? u := by
          dsimp only [Ω_step, SymState.getAnon?]; split <;> rfl
        rw [hu_eq] at hu'
        by_cases huu : u = u₀
        · subst huu; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
          exact Or.inr (Or.inr ⟨ℓ₀, σ₀, ty₀, .head _, rfl⟩)
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact Or.inl hu'
      · exact Or.inr (Or.inl ⟨ℓ, ty, .tail _ hm, hv⟩)
      · exact Or.inr (Or.inr ⟨ℓ, σ, ty, .tail _ hm, hv⟩)
    · intro x s; refine (hloc x s).trans ?_
      dsimp only [Ω_step, SymState.getLocal?, SymState.setAnon]; split <;> rfl
    · intro ℓ; refine (hst ℓ).trans ?_
      dsimp only [Ω_step, SymState.getStaticLoan?, SymState.setAnon]; split <;> rfl
  | @projBorrows Ω Ω' σ₀ ty₀ ty' R₀ R' es' outSyms' projLinks' ancId A_anc pre suf
      hanc huniq hentries _ _ _ _ ih
  | @symProjBorrow Ω Ω' σ₀ ty₀ ty' R₀ R' es' outSyms' projLinks' ancId A_anc pre suf
      hanc huniq hentries _ _ _ _ ih =>
    rcases ih with ⟨hbwd, hfwd, han, hloc, hst⟩
    have hstep_bwd : ∀ B ∈ (Ω.updateAbsEntries ancId (pre ++ suf)).abs,
        ∃ B₀ ∈ Ω.abs, B₀.id = B.id ∧ B.canEnd = B₀.canEnd ∧
        (∀ ℓ ty, .loanMut ℓ ty ∈ B.entries → .loanMut ℓ ty ∈ B₀.entries) ∧
        (∀ ℓ v, .borrowMut ℓ v ∈ B.entries → .borrowMut ℓ v ∈ B₀.entries) ∧
        (∀ ℓ sn, .loanShr ℓ sn ∈ B.entries → .loanShr ℓ sn ∈ B₀.entries) ∧
        (∀ ℓ ty, .borrowShr ℓ ty ∈ B.entries → .borrowShr ℓ ty ∈ B₀.entries) := fun B hB => by
      simp only [SymState.updateAbsEntries, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
      by_cases hba : (B₀.id == ancId) = true
      · have hBeq := dagEnd_findAbs?_eq_of_mem_unique hanc huniq hB₀ (beq_iff_eq.mp hba)
        subst hBeq; refine ⟨B₀, hB₀, by simp [hba], by simp [hba], ?_, ?_, ?_, ?_⟩
        all_goals (intro _ _ hm; simp only [hba, ↓reduceIte] at hm; rw [hentries]; exact ed_upd_mem_helper hm)
      · have hbf : (B₀.id == ancId) = false := Bool.eq_false_iff.mpr hba
        refine ⟨B₀, hB₀, by simp [hbf], by simp [hbf], ?_, ?_, ?_, ?_⟩
        all_goals (intro _ _ hm; simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hm; exact hm)
    have hstep_fwd : ∀ B₀ ∈ Ω.abs, ∃ B ∈ (Ω.updateAbsEntries ancId (pre ++ suf)).abs,
        B.id = B₀.id ∧ B.parents = B₀.parents ∧ B.regions = B₀.regions ∧ B.canEnd = B₀.canEnd ∧
        (∀ ℓ ty, .loanMut ℓ ty ∈ B₀.entries → .loanMut ℓ ty ∈ B.entries) ∧
        (∀ ℓ v, .borrowMut ℓ v ∈ B₀.entries → .borrowMut ℓ v ∈ B.entries) ∧
        (∀ ℓ sn, .loanShr ℓ sn ∈ B₀.entries → .loanShr ℓ sn ∈ B.entries) ∧
        (∀ ℓ ty, .borrowShr ℓ ty ∈ B₀.entries → .borrowShr ℓ ty ∈ B.entries) := fun B₀ hB₀ => by
      refine ⟨if B₀.id == ancId then { B₀ with entries := pre ++ suf } else B₀,
        List.mem_map_of_mem hB₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · split <;> rfl
      · split <;> rfl
      · split <;> rfl
      · split <;> rfl
      all_goals
        intro _ _ hm
        by_cases hba : (B₀.id == ancId) = true
        · have hBeq := dagEnd_findAbs?_eq_of_mem_unique hanc huniq hB₀ (beq_iff_eq.mp hba)
          subst hBeq; simp only [hba, ↓reduceIte]; rw [hentries] at hm
          exact ed_upd_mem_rev_helper (by intro hc; cases hc) hm
        · simp [Bool.eq_false_iff.mpr hba, hm]
    refine ⟨?_, ?_, ?_, hloc, hst⟩
    · intro B hB; obtain ⟨Bs, hBs, hid1, hcan1, hl1, hb1, hs1, hsh1⟩ := hbwd B hB
      obtain ⟨B₀, hB₀, hid0, hcan0, hl0, hb0, hs0, hsh0⟩ := hstep_bwd Bs hBs
      exact ⟨B₀, hB₀, hid0.trans hid1, hcan1.trans hcan0, fun _ _ h => hl0 _ _ (hl1 _ _ h),
        fun _ _ h => hb0 _ _ (hb1 _ _ h), fun _ _ h => hs0 _ _ (hs1 _ _ h), fun _ _ h => hsh0 _ _ (hsh1 _ _ h)⟩
    · intro B₀ hB₀; obtain ⟨Bs, hBs, h1, h2, h3, h4, hl1, hb1, hs1, hsh1⟩ := hstep_fwd B₀ hB₀
      obtain ⟨B, hB, k1, k2, k3, k4, kl, kb, ks, ksh⟩ := hfwd Bs hBs
      exact ⟨B, hB, k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4, fun _ _ h => kl _ _ (hl1 _ _ h),
        fun _ _ h => kb _ _ (hb1 _ _ h), fun _ _ h => ks _ _ (hs1 _ _ h), fun _ _ h => ksh _ _ (hsh1 _ _ h)⟩
    · intro u v hu; rcases han u v hu with h1 | ⟨ℓ, ty, hm, hv⟩ | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨ℓ, ty, .tail _ hm, hv⟩)
      · exact Or.inr (Or.inr h3)

omit [LLBCBaseGS GF] in
/-- Preserve Phase-2 7-field `CharonWireCoherent` across `endAbsDag`. -/
theorem endAbsDag_wireCoherent
    {ctx : PolyTyCtx Eff krate fd} {ectx : EdgeResCtx ctx GF}
    {Ω Ω_mid : SymState} {env_exec env' : SymExecEnv ctx}
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hwf : PartialStateWF krate Ω)
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hio : env'.innerOrigin = env_exec.innerOrigin)
    (hwire : CharonWireCoherent Ω env_exec.innerOrigin ectx)
    (hnoCoParentOriginColl : ∀ C ∈ Ω.abs, aid ∈ C.parents →
      ∀ P ∈ Ω.abs, P.id ∈ C.parents → P.id ≠ aid → P.canEnd = true →
      ∀ ℓ v₀ ty₀, .borrowMut ℓ v₀ ∈ P.entries →
      v₀.absBorrowMutPointeeTy? = some ty₀ → ty₀.hasBorrows = true →
      ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
      ∀ r ∈ C.regions, r ≠ .erased → os.2.2.containsRegion r = true →
      (ty₀.giveBackSlotTy? [r]).isSome = true →
      env_exec.innerOrigin ℓ ≠ env_exec.innerOrigin os.1) :
    let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
    let ectx' := dagEnd_ectx' ectx aid childIds env_exec.innerOrigin outSyms
    CharonWireCoherent (Ω_mid.removeParentAll aid) env'.innerOrigin ectx' := by
  intro childIds ectx'
  rw [hio]
  have hAid := dagEnd_findAbs?_id hA
  have hA_mem := dagEnd_findAbs?_mem hA
  have hcan := (RegionAbs.canEndNow_iff A).mp hcanEnd
  have hnl := (RegionAbs.hasNoLoans_iff A).mp hcan.2.1
  have hnd_abs := hwf.allUniqueAbs
  obtain ⟨hbwd, hfwd, _, _, _⟩ := ed_release_entries_rel hrel
  have ⟨hinA, _⟩ := ed_release_outSyms_in_A_and_cover hrel
  have hfin_bwd : ∀ B ∈ (Ω_mid.removeParentAll aid).abs, ∃ B₀ ∈ Ω.abs,
      B₀.id = B.id ∧ B.id ≠ aid ∧ B.regions = B₀.regions ∧ B.canEnd = B₀.canEnd ∧
      B.parents = B₀.parents.filter (· != aid) ∧
      (∀ ℓ ty, .loanMut ℓ ty ∈ B.entries → .loanMut ℓ ty ∈ B₀.entries) ∧
      (∀ ℓ v, .borrowMut ℓ v ∈ B.entries → .borrowMut ℓ v ∈ B₀.entries) := by
    intro B hB
    simp only [SymState.removeParentAll, List.mem_map] at hB
    rcases hB with ⟨Bm, hBm, rfl⟩
    obtain ⟨Br, hBr, hid_r, _, hl, hb, _, _⟩ := hbwd Bm hBm
    have hne : Br.id ≠ aid := fun he => by have hf := (List.mem_filter.mp hBr).2; simp [he] at hf
    have hBr_mem := (List.mem_filter.mp hBr).1
    obtain ⟨Bm', hBm', hidm', hparm', hregm', hcanm', _, _, _, _⟩ := hfwd Br hBr
    have hBm_eq : Bm = Bm' := by
      have hid_map := (dagEnd_releaseAbs_map_id hrel).1
      have hnd_mid : (Ω_mid.abs.map RegionAbs.id).Nodup := by
        rw [hid_map]
        have hp := (cntPerm_cons_removeAbs_of_findAbs? hA (hwf.uniqueAbsAt aid)).map RegionAbs.id |>.nodup_iff.mp hnd_abs
        exact (List.nodup_cons.mp hp).2
      exact dagEnd_abs_eq_of_id_eq hnd_mid hBm hBm' (hid_r.symm.trans hidm'.symm)
    subst hBm_eq
    refine ⟨Br, hBr_mem, hidm'.symm, (hidm'.symm ▸ hne), hregm', hcanm',
      by simp [RegionAbs.removeParent, hparm'], hl, hb⟩
  have hfin_fwd : ∀ B₀ ∈ Ω.abs, B₀.id ≠ aid → ∃ B ∈ (Ω_mid.removeParentAll aid).abs,
      B.id = B₀.id ∧ B.parents = B₀.parents.filter (· != aid) ∧ B.regions = B₀.regions ∧ B.canEnd = B₀.canEnd ∧
      (∀ ℓ ty, .loanMut ℓ ty ∈ B₀.entries → .loanMut ℓ ty ∈ B.entries) ∧
      (∀ ℓ v, .borrowMut ℓ v ∈ B₀.entries → .borrowMut ℓ v ∈ B.entries) := by
    intro B₀ hB₀ hne
    have hB₀_rem : B₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hB₀, bne_iff_ne.mpr hne⟩
    obtain ⟨Bm, hBm, hid, hpar, hreg, hcanm, hl, hb, _, _⟩ := hfwd B₀ hB₀_rem
    refine ⟨Bm.removeParent aid, List.mem_map_of_mem hBm, hid,
      by simp [RegionAbs.removeParent, hpar], hreg, hcanm, hl, hb⟩
  have hborrow_in_out : ∀ ℓ₀ v₀ ty₀, .borrowMut ℓ₀ v₀ ∈ A.entries →
      v₀.absBorrowMutPointeeTy? = some ty₀ → ty₀.hasBorrows = true →
      ∃ σ, (ℓ₀, σ, ty₀) ∈ outSyms := by
    intro ℓ₀ v₀ ty₀ hmem hpt _
    suffices h : ∀ {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
        {os : List (LLBC.Loan × SymId × SymTy)} {pls : List (AbsId × SymId × List RegionVar)},
        ReleaseAbsEntriesSyms true aid Ω₀ es os pls Ω₁ →
        ∀ ℓ₀ v₀ ty₀, .borrowMut ℓ₀ v₀ ∈ es → v₀.absBorrowMutPointeeTy? = some ty₀ →
        ∃ σ, (ℓ₀, σ, ty₀) ∈ os from
      h hrel ℓ₀ v₀ ty₀ hmem hpt
    intro Ω₀ Ω₁ es os pls hr ℓ₀ v₀ ty₀ hm hp
    induction hr with
    | nil _ => cases hm
    | borrowShr _ _ ih => rcases List.mem_cons.mp hm with hc | htl; cases hc; exact ih htl
    | @borrowMut _ _ ℓ' _ ty' _ _ _ _ σ' hty' _ _ _ _ _ _ _ ih =>
      rcases List.mem_cons.mp hm with hhd | htl
      · cases hhd; rw [hp] at hty'; cases hty'; exact ⟨σ', .head _⟩
      · obtain ⟨σ, hσ⟩ := ih htl; exact ⟨σ, .tail _ hσ⟩
    | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih =>
      rcases List.mem_cons.mp hm with hc | htl; cases hc; exact ih htl
  have hch_mem : ∀ cid, childIds.contains cid = true ↔ ∃ C₀ ∈ Ω.abs, C₀.id = cid ∧ aid ∈ C₀.parents := by
    intro cid; dsimp only [childIds]
    simp only [List.contains_iff_mem, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨C₀, ⟨hC₀, hc⟩, rfl⟩; exact ⟨C₀, hC₀, rfl, hc⟩
    · rintro ⟨C₀, hC₀, rfl, hp⟩; exact ⟨C₀, ⟨hC₀, hp⟩, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC x hx
    obtain ⟨C₀, hC₀, hid_c, hne_c, _, _, hpar_c, _, _⟩ := hfin_bwd C hC
    dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid] at hx
    simp only [beq_false_of_ne hne_c, Bool.false_eq_true, ↓reduceIte] at hx
    have ⟨hx_in, hnot_aid⟩ : x ∈ ectx.outerPipeIn C₀.id ∧
        (aid ∈ C₀.parents → !(ectx.outerPipeOut aid).contains x = true) := by
      split at hx
      · rename_i hc; obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hx
        exact ⟨hid_c ▸ hm1, fun _ => hm2⟩
      · rename_i hnc
        refine ⟨hid_c ▸ hx, fun hp => absurd ((hch_mem C.id).mpr ⟨C₀, hC₀, hid_c, hp⟩) hnc⟩
    obtain ⟨P₀, hP₀, hp_in, hp_out⟩ := hwire.outerPipeIn_backed C₀ hC₀ x hx_in
    have hP_ne : P₀.id ≠ aid := fun he => by
      have hPA := dagEnd_abs_eq_of_id_eq hnd_abs hP₀ hA_mem (he.trans hAid.symm)
      subst hPA
      have hc := hnot_aid (he ▸ hp_in)
      have hmem_out : x ∈ ectx.outerPipeOut aid := hAid ▸ hp_out
      simp at hc; exact absurd hmem_out hc
    obtain ⟨P, hP, hid_p, _, _, _, _, _⟩ := hfin_fwd P₀ hP₀ hP_ne
    refine ⟨P, hP, ?_, ?_⟩
    · rw [hid_p, hpar_c]
      exact List.mem_filter.mpr ⟨hp_in, bne_iff_ne.mpr hP_ne⟩
    · dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid]
      rw [hid_p, beq_false_of_ne hP_ne]; exact hp_out
  · intro C hC o r τ hm
    obtain ⟨C₀, hC₀, hid_c, hne_c, hreg_c, _, hpar_c, _, _⟩ := hfin_bwd C hC
    dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid] at hm
    simp only [beq_false_of_ne hne_c, Bool.false_eq_true, ↓reduceIte] at hm
    have ⟨hm_in, hnot_routed⟩ : (o, r, τ) ∈ ectx.innerIn C₀.id ∧
        (aid ∈ C₀.parents → !dagEnd_isRoutedInner env_exec.innerOrigin outSyms (o, r, τ) = true) := by
      split at hm
      · rename_i hc; obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
        exact ⟨hid_c ▸ hm1, fun _ => hm2⟩
      · rename_i hnc
        refine ⟨hid_c ▸ hm, fun hp => absurd ((hch_mem C.id).mpr ⟨C₀, hC₀, hid_c, hp⟩) hnc⟩
    obtain ⟨hr_c, hr_ne, hdisj⟩ := hwire.innerIn_backed C₀ hC₀ o r τ hm_in
    refine ⟨hreg_c ▸ hr_c, hr_ne, ?_⟩
    rcases hdisj with ⟨P₀, hP₀, hp_in, ℓ₀, v₀, ty₀, hbm, hpt, htb, horig, hgb⟩ |
        ⟨M₀, hM₀, hM_par, hcanM⟩
    · have hP_ne : P₀.id ≠ aid := fun he => by
        have hPA := dagEnd_abs_eq_of_id_eq hnd_abs hP₀ hA_mem (he.trans hAid.symm)
        subst hPA
        obtain ⟨σ, hσ⟩ := hborrow_in_out ℓ₀ v₀ ty₀ hbm hpt htb
        have hreg_con := os_containsRegion_of_giveBackSlotTy?_some r hgb
        have his_r : dagEnd_isRoutedInner env_exec.innerOrigin outSyms (o, r, τ) = true := by
          dsimp only [dagEnd_isRoutedInner]; rw [List.any_eq_true]
          refine ⟨(ℓ₀, σ, ty₀), hσ, ?_⟩
          simp [htb, horig, bne_iff_ne.mpr hr_ne, hreg_con]
        have hnr := hnot_routed (he ▸ hp_in)
        simp [his_r] at hnr
      obtain ⟨P, hP, hid_p, _, _, _, _, hbm_p⟩ := hfin_fwd P₀ hP₀ hP_ne
      exact Or.inl ⟨P, hP, hid_p ▸ hpar_c ▸ List.mem_filter.mpr ⟨hp_in, bne_iff_ne.mpr hP_ne⟩,
        ℓ₀, v₀, ty₀, hbm_p ℓ₀ v₀ hbm, hpt, htb, horig, hgb⟩
    · have hM_ne : M₀.id ≠ aid := fun he => by
        have hMA := dagEnd_abs_eq_of_id_eq hnd_abs hM₀ hA_mem (he.trans hAid.symm)
        subst hMA; rw [hcan.1] at hcanM; cases hcanM
      obtain ⟨M, hM, hid_m, _, _, hcan_m, _, _⟩ := hfin_fwd M₀ hM₀ hM_ne
      exact Or.inr ⟨M, hM, hid_m ▸ hpar_c ▸ List.mem_filter.mpr ⟨hM_par, bne_iff_ne.mpr hM_ne⟩,
        hcan_m.symm ▸ hcanM⟩
  · intro P hP o r τ hm
    obtain ⟨P₀, hP₀, hid_p, hne_p, hreg_p, _, hpar_p, _, _⟩ := hfin_bwd P hP
    dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid] at hm
    rw [beq_false_of_ne hne_p] at hm
    obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerOut_backed P₀ hP₀ o r τ (hid_p ▸ hm)
    refine ⟨hreg_p ▸ hr1, hr2, ?_⟩
    rcases hdisj with ⟨A_l0, hAl0, hpar_l0, ℓ, ty_in, hlm0, htb, horig, hgb⟩ |
        ⟨M₀, hM₀, hM_par, hcanM⟩
    · have hAl_ne : A_l0.id ≠ aid := fun he => by
        have hAA := dagEnd_abs_eq_of_id_eq hnd_abs hAl0 hA_mem (he.trans hAid.symm)
        subst hAA; have hf := hnl (.loanMut ℓ ty_in) hlm0; simp [AbsProjEntry.isActiveLoan] at hf
      obtain ⟨A_l, hAl, hid_l, _, _, _, hlm_fwd, _⟩ := hfin_fwd A_l0 hAl0 hAl_ne
      exact Or.inl ⟨A_l, hAl, hid_l ▸ hpar_p ▸ List.mem_filter.mpr ⟨hpar_l0, bne_iff_ne.mpr hAl_ne⟩,
        ℓ, ty_in, hlm_fwd ℓ ty_in hlm0, htb, horig, hgb⟩
    · have hM_ne : M₀.id ≠ aid := fun he => by
        have hMA := dagEnd_abs_eq_of_id_eq hnd_abs hM₀ hA_mem (he.trans hAid.symm)
        subst hMA; rw [hcan.1] at hcanM; cases hcanM
      obtain ⟨M, hM, hid_m, _, _, hcan_m, _, _⟩ := hfin_fwd M₀ hM₀ hM_ne
      exact Or.inr ⟨M, hM, hid_m ▸ hpar_p ▸ List.mem_filter.mpr ⟨hM_par, bne_iff_ne.mpr hM_ne⟩,
        hcan_m.symm ▸ hcanM⟩
  · intro A₁ hA₁ ℓ₁ ty₁ hl1 A₂ hA₂ ℓ₂ ty₂ hl2 heq
    obtain ⟨A₁₀, hA₁₀, _, _, _, _, _, hl1_b, _⟩ := hfin_bwd A₁ hA₁
    obtain ⟨A₂₀, hA₂₀, _, _, _, _, _, hl2_b, _⟩ := hfin_bwd A₂ hA₂
    exact hwire.loanMut_origin_ty_compat A₁₀ hA₁₀ ℓ₁ ty₁ (hl1_b ℓ₁ ty₁ hl1)
      A₂₀ hA₂₀ ℓ₂ ty₂ (hl2_b ℓ₂ ty₂ hl2) heq
  · intro A₁ hA₁ hc₁ ℓ₁ v₁ ty₁ hb1 hpt1 htb1 ℓ₂ v₂ ty₂ hb2 hpt2 htb2 hne
    obtain ⟨A₁₀, hA₁₀, _, _, _, hc1_eq, _, _, hb1_b⟩ := hfin_bwd A₁ hA₁
    exact hwire.borrowMut_origin_inj A₁₀ hA₁₀ (hc1_eq.symm ▸ hc₁) ℓ₁ v₁ ty₁ (hb1_b ℓ₁ v₁ hb1) hpt1 htb1
      ℓ₂ v₂ ty₂ (hb1_b ℓ₂ v₂ hb2) hpt2 htb2 hne
  · intro A_o hAo ℓ ty_in hlm htb r τ hne hcr hgb ⟨P₀, hP₀, hp, hr⟩
    obtain ⟨A_o0, hAo0, hidAo, _, _, _, _, hl_b, _⟩ := hfin_bwd A_o hAo
    obtain ⟨P₀0, hP₀0, hidP0, _, hregP0, _, hparP0, _, _⟩ := hfin_bwd P₀ hP₀
    have hp₀ : A_o0.id ∈ P₀0.parents := by
      have hm := List.mem_filter.mp (hparP0 ▸ (hidAo.symm ▸ hp))
      exact hm.1
    obtain ⟨P_t0, hPt0, hp_t0, hr_t0, hin_t0, hex_t0⟩ :=
      hwire.innerOut_unsplit_complete_exact A_o0 hAo0 ℓ ty_in
        (hl_b ℓ ty_in hlm) htb r τ hne hcr hgb ⟨P₀0, hP₀0, hp₀, hregP0 ▸ hr⟩
    have hPt_ne : P_t0.id ≠ aid := fun he => by
      have hPA := dagEnd_abs_eq_of_id_eq hnd_abs hPt0 hA_mem (he.trans hAid.symm)
      subst hPA; rw [hcan.2.2] at hp_t0; cases hp_t0
    obtain ⟨P_t, hPt, hidPt, hparPt, hregPt, _, _, _⟩ := hfin_fwd P_t0 hPt0 hPt_ne
    refine ⟨P_t, hPt, hidAo ▸ hparPt.symm ▸ List.mem_filter.mpr ⟨hp_t0, bne_iff_ne.mpr ?_⟩,
      hregPt.symm ▸ hr_t0, ?_, ?_⟩
    · intro he; obtain ⟨_, _, _, hneAo, _⟩ := hfin_bwd A_o hAo
      exact hneAo (hidAo.symm.trans he)
    · dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid]
      rw [hidPt, beq_false_of_ne hPt_ne]; exact hin_t0
    · intro τ₀ hτ₀; dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid] at hτ₀
      rw [hidPt, beq_false_of_ne hPt_ne] at hτ₀; exact hex_t0 τ₀ hτ₀
  · intro P hP hcP ℓ v₀ ty₀ hbm hpt htb r τ hne hcr hgb ⟨C₀, hC₀, hp, hr⟩
    obtain ⟨P₀, hP₀, hidP, hneP, _, hcP0, _, _, hb_b⟩ := hfin_bwd P hP
    obtain ⟨C₀0, hC₀0, hidC0, _, hregC0, _, hparC0, _, _⟩ := hfin_bwd C₀ hC₀
    have hp₀ : P₀.id ∈ C₀0.parents := by
      have hm := List.mem_filter.mp (hparC0 ▸ (hidP.symm ▸ hp))
      exact hm.1
    obtain ⟨C_t0, hCt0, hp_t0, hr_t0, hin_t0, hex_t0⟩ :=
      hwire.innerIn_unreleased_complete_exact P₀ hP₀ (hcP0.symm ▸ hcP) ℓ v₀ ty₀
        (hb_b ℓ v₀ hbm) hpt htb r τ hne hcr hgb ⟨C₀0, hC₀0, hp₀, hregC0 ▸ hr⟩
    have hCt_ne : C_t0.id ≠ aid := fun he => by
      have hCA := dagEnd_abs_eq_of_id_eq hnd_abs hCt0 hA_mem (he.trans hAid.symm)
      subst hCA; rw [hcan.2.2] at hp_t0; cases hp_t0
    obtain ⟨C_t, hCt, hidCt, hparCt, hregCt, _, _, _⟩ := hfin_fwd C_t0 hCt0 hCt_ne
    refine ⟨C_t, hCt, hidP ▸ hparCt.symm ▸ List.mem_filter.mpr ⟨hp_t0, bne_iff_ne.mpr (by intro he; exact hneP (by rw [← hidP, he]))⟩,
      hregCt.symm ▸ hr_t0, ?_, ?_⟩
    · dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid]
      rw [hidCt, beq_false_of_ne hCt_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hch_ct
        obtain ⟨C_t0', hCt0', hid_ct', haid_par⟩ := (hch_mem C_t0.id).mp hch_ct
        have hCeq := dagEnd_abs_eq_of_id_eq hnd_abs hCt0 hCt0' hid_ct'.symm
        subst hCeq
        have hP0_ne_aid : P₀.id ≠ aid := hidP ▸ hneP
        have hnot_routed : dagEnd_isRoutedInner env_exec.innerOrigin outSyms (env_exec.innerOrigin ℓ, r, τ) = false := by
          dsimp only [dagEnd_isRoutedInner]; rw [List.any_eq_false]
          rintro ⟨ℓ_os, σ_os, ty_os⟩ hos
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
          intro ⟨⟨⟨htb_os, heq_io⟩, hr_ne⟩, hcon_os⟩
          exact hnoCoParentOriginColl C_t0 hCt0 haid_par P₀ hP₀ hp_t0 hP0_ne_aid (hcP0.symm ▸ hcP)
            ℓ v₀ ty₀ (hb_b ℓ v₀ hbm) hpt htb (ℓ_os, σ_os, ty_os) hos htb_os r hr_t0 hr_ne hcon_os
            (by simp [hgb]) heq_io
        exact List.mem_filter.mpr ⟨hin_t0, by simp [hnot_routed]⟩
      · exact hin_t0
    · intro τ₀ hτ₀; dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid] at hτ₀
      rw [hidCt, beq_false_of_ne hCt_ne] at hτ₀; simp only [Bool.false_eq_true, ↓reduceIte] at hτ₀
      split at hτ₀
      · exact hex_t0 τ₀ (List.mem_filter.mp hτ₀).1
      · exact hex_t0 τ₀ hτ₀

omit [LLBCBaseGS GF] in
/-- Preserve `UnsizeReadyInv` across `endAbsDag`. -/
theorem endAbsDag_unsizeReadyInv
    {ctx : PolyTyCtx Eff krate fd} {slotRes slotRes' : SlotResMap ctx GF}
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA : Ω.findAbs? aid = some A)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hsr_eq : ∀ ℓ τ a, slotRes' (.loan ℓ) τ a = slotRes (.loan ℓ) τ a)
    (huns : UnsizeReadyInv ctx slotRes L U Ω) :
    UnsizeReadyInv ctx slotRes' L U (Ω_mid.removeParentAll aid) := by
  have hA_mem := dagEnd_findAbs?_mem hA
  obtain ⟨hbwd, _, han, hloc, _⟩ := ed_release_entries_rel hrel
  have hhasLoanMut_sub : ∀ ℓ ty, hasLoanMutAt (Ω_mid.removeParentAll aid) ℓ ty → hasLoanMutAt Ω ℓ ty := by
    intro ℓ ty hm
    rcases hm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, e, he, hsub⟩
    · have hx0 : Ω.getLocal? x = some (.live v) :=
        (hloc x (.live v)).mp (by simpa [SymState.removeParentAll, SymState.getLocal?] using hx)
      exact Or.inl ⟨x, v, hx0, hv⟩
    · rcases han u v (by simpa [SymState.removeParentAll, SymState.getAnon?] using hu) with
        hu0 | ⟨ℓ', ty', _, hv_eq⟩ | ⟨ℓ', σ', ty', _, hv_eq⟩
      · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.removeAbs, SymState.getAnon?] using hu0, hv⟩)
      · subst hv_eq; cases hv
      · subst hv_eq; cases hv with
        | borrowMut h1 => dsimp only [SymVal.mkSym] at h1; split at h1 <;> cases h1
    · simp only [SymState.removeParentAll, List.mem_map] at hB
      rcases hB with ⟨Bm, hBm, rfl⟩
      obtain ⟨Br, hBr, _, _, hl, hb, hs, _⟩ := hbwd Bm hBm
      have he' : e ∈ Bm.entries := by simpa [RegionAbs.removeParent] using he
      rcases hsub with rfl | ⟨ℓ', v', rfl, hv'⟩ | ⟨ℓ', v', rfl, hv'⟩
      · exact Or.inr (Or.inr ⟨Br, (List.mem_filter.mp hBr).1, .loanMut ℓ ty, hl ℓ ty he', Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨Br, (List.mem_filter.mp hBr).1, .borrowMut ℓ' v', hb ℓ' v' he',
          Or.inr (Or.inl ⟨ℓ', v', rfl, hv'⟩)⟩)
      · exact Or.inr (Or.inr ⟨Br, (List.mem_filter.mp hBr).1, .loanShr ℓ' v', hs ℓ' v' he',
          Or.inr (Or.inr ⟨ℓ', v', rfl, hv'⟩)⟩)
  have hloans_sub : ∀ ℓ ∈ (Ω_mid.removeParentAll aid).allLoans, ℓ ∈ Ω.allLoans := by
    intro ℓ hℓ
    have hℓ_mid : ℓ ∈ Ω_mid.allLoans := by
      rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
      rcases hℓ with h1 | h2 | h3 | ⟨B, hB, hc⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · simp only [SymState.removeParentAll, List.mem_map] at hB
        rcases hB with ⟨Bm, hBm, rfl⟩
        exact Or.inr (Or.inr (Or.inr ⟨Bm, hBm, hc⟩))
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
    exact dagEnd_allLoans_subset_release hrel hsub_rem hes_mem ℓ hℓ_mid
  refine ⟨fun ℓ e₁ e₂ len hact => ?_, fun ℓ_arr e_arr len_arr hm hU B hB => ?_,
    fun ℓ e_arr len_arr n hm => huns.2.2.1 ℓ e_arr len_arr n (hhasLoanMut_sub ℓ _ hm),
    fun ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ hm1 hm2 => huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ len₁ len₂
      (hhasLoanMut_sub ℓ₁ _ hm1) (hhasLoanMut_sub ℓ₂ _ hm2)⟩
  · intro hU heq her a₁ a₂ hlen hcast
    rw [hsr_eq, hsr_eq]
    exact huns.1 ℓ e₁ e₂ len ⟨hloans_sub ℓ hact.1,
      let ⟨ℓ_arr, e_arr, len_arr, hm_arr, hL⟩ := hact.2
      ⟨ℓ_arr, e_arr, len_arr, hhasLoanMut_sub _ _ hm_arr, hL⟩⟩ hU heq her a₁ a₂ hlen hcast
  · simp only [SymState.removeParentAll, List.mem_map] at hB
    rcases hB with ⟨Bm, hBm, rfl⟩
    obtain ⟨Br, hBr, _, _, hl, hb, _, _⟩ := hbwd Bm hBm
    have h1 := huns.2.1 ℓ_arr e_arr len_arr (hhasLoanMut_sub ℓ_arr _ hm) hU Br (List.mem_filter.mp hBr).1
    exact ⟨fun ℓ' ty' e_sl hlm' => h1.1 ℓ' ty' e_sl (hl ℓ' ty' (by simpa [RegionAbs.removeParent] using hlm')),
      fun ℓ' v' τ' e_sl hbm' => h1.2 ℓ' v' τ' e_sl (hb ℓ' v' (by simpa [RegionAbs.removeParent] using hbm'))⟩

/-- Preserve `ExtRootLoanMapInj` across `endAbsDag` for mixed flat and nested `outSyms`. -/
theorem endAbsDag_extRootLoanMapInj {ext : ExtSigEnv} {sglob : StaticGlobalEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA : Ω.findAbs? aid = some A)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hinj : ExtRootLoanMapInj ext Ω sglob L) :
    ExtRootLoanMapInj ext (Ω_mid.removeParentAll aid) sglob L := by
  have hA_mem := dagEnd_findAbs?_mem hA
  obtain ⟨hbwd, _, han, hloc, hst⟩ := ed_release_entries_rel hrel
  have ⟨hinA, _⟩ := ed_release_outSyms_in_A_and_cover hrel
  have hsubHole : ∀ (h : SymHole) (w : SymVal),
      (∀ C ℓ' ty', SymValCtx.extract? C (.borrowShr ℓ' ty') = some w → False) →
      (∀ C ℓ' σ' ty', SymValCtx.extract? C (.borrowMut ℓ' (SymVal.mkSym σ' ty')) = some w → False) →
      h.read? (Ω_mid.removeParentAll aid) = some w → h.read? Ω = some w := by
    intro h w hnb1 hnb2 hr
    cases h with
    | localHole x C =>
      simp only [SymHole.read?] at hr ⊢
      cases hx : (Ω_mid.removeParentAll aid).getLocal? x <;> simp [hx] at hr
      rename_i s; cases s <;> simp at hr
      have hx0 : Ω.getLocal? x = some (.live _) :=
        (hloc x (.live _)).mp (by simpa [SymState.removeParentAll, SymState.getLocal?] using hx)
      simp [hx0, hr]
    | anonHole u C =>
      simp only [SymHole.read?] at hr ⊢
      cases hu : (Ω_mid.removeParentAll aid).getAnon? u <;> simp [hu] at hr
      rename_i vu
      rcases han u vu (by simpa [SymState.removeParentAll, SymState.getAnon?] using hu) with
        hu0 | ⟨ℓ', ty', _, rfl⟩ | ⟨ℓ', σ', ty', _, rfl⟩
      · have hu_orig : Ω.getAnon? u = some vu := by simpa [SymState.removeAbs, SymState.getAnon?] using hu0
        simp [hu_orig, hr]
      · exact absurd hr (hnb1 C ℓ' ty')
      · exact absurd hr (hnb2 C ℓ' σ' ty')
  have hnb_shr_bs : ∀ {ℓ_r sn C ℓ' ty'},
      SymValCtx.extract? C (.borrowShr ℓ' ty') = some (.loanShr ℓ_r sn) → False := by
    intro ℓ_r sn C ℓ' ty' h; cases C <;> simp [SymValCtx.extract?] at h
  have hnb_shr_bm : ∀ {ℓ_r sn C ℓ' σ' ty'},
      SymValCtx.extract? C (.borrowMut ℓ' (.mkSym σ' ty')) = some (.loanShr ℓ_r sn) → False := by
    intro ℓ_r sn C ℓ' σ' ty' h
    cases C with
    | hole => simp [SymValCtx.extract?] at h
    | borrowMut _ C' =>
      simp only [SymValCtx.extract?] at h; split at h <;> try cases h
      dsimp only [SymVal.mkSym] at h; split at h <;> cases C' <;> simp [SymValCtx.extract?] at h
    | _ => simp [SymValCtx.extract?] at h
  have hnb_mut_bs : ∀ {ℓ_r ty C ℓ' ty'},
      SymValCtx.extract? C (.borrowShr ℓ' ty') = some (.loanMut ℓ_r ty) → False := by
    intro ℓ_r ty C ℓ' ty' h; cases C <;> simp [SymValCtx.extract?] at h
  have hnb_mut_bm : ∀ {ℓ_r ty C ℓ' σ' ty'},
      SymValCtx.extract? C (.borrowMut ℓ' (.mkSym σ' ty')) = some (.loanMut ℓ_r ty) → False := by
    intro ℓ_r ty C ℓ' σ' ty' h
    cases C with
    | hole => simp [SymValCtx.extract?] at h
    | borrowMut _ C' =>
      simp only [SymValCtx.extract?] at h; split at h <;> try cases h
      dsimp only [SymVal.mkSym] at h; split at h <;> cases C' <;> simp [SymValCtx.extract?] at h
    | _ => simp [SymValCtx.extract?] at h
  have hsubExt : ∀ ℓ, ExtMutInState ext (Ω_mid.removeParentAll aid) ℓ → ExtMutInState ext Ω ℓ := by
    rintro ℓ ⟨hm, hbm⟩
    refine ⟨hm, ?_⟩
    rcases hbm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hBc⟩
    · have hx0 : Ω.getLocal? x = some (.live v) :=
        (hloc x (.live v)).mp (by simpa [SymState.removeParentAll, SymState.getLocal?] using hx)
      exact Or.inl ⟨x, v, hx0, hv⟩
    · rcases han u v (by simpa [SymState.removeParentAll, SymState.getAnon?] using hu) with
        hu0 | ⟨ℓ', ty', _, rfl⟩ | ⟨ℓ', σ', ty', hos, rfl⟩
      · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.removeAbs, SymState.getAnon?] using hu0, hv⟩)
      · simp [SymVal.containsBorrowMut] at hv
      · simp only [SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at hv
        rcases hv with rfl | hmk
        · obtain ⟨v₀, hm₀, _⟩ := hinA (ℓ, σ', ty') hos
          exact Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr
            ⟨.borrowMut ℓ v₀, hm₀, by simp [AbsProjEntry.containsBorrowMut]⟩⟩)
        · dsimp only [SymVal.mkSym] at hmk
          split at hmk <;> simp [SymVal.containsBorrowMut] at hmk
    · simp only [SymState.removeParentAll, List.mem_map] at hB
      rcases hB with ⟨Bm, hBm, rfl⟩
      obtain ⟨Br, hBr, _, _, _, hb, hs, _⟩ := hbwd Bm hBm
      rw [RegionAbs.containsBorrowMut, List.any_eq_true] at hBc
      rcases hBc with ⟨e, he, hce⟩
      have he' : e ∈ Bm.entries := by simpa [RegionAbs.removeParent] using he
      cases e with
      | borrowMut ℓ' v => exact Or.inr (Or.inr ⟨Br, (List.mem_filter.mp hBr).1, List.any_eq_true.mpr ⟨.borrowMut ℓ' v, hb ℓ' v he', hce⟩⟩)
      | loanShr ℓ' sn => exact Or.inr (Or.inr ⟨Br, (List.mem_filter.mp hBr).1, List.any_eq_true.mpr ⟨.loanShr ℓ' sn, hs ℓ' sn he', hce⟩⟩)
      | _ => simp [AbsProjEntry.containsBorrowMut] at hce
  have hst_fin : (Ω_mid.removeParentAll aid).staticLoans = Ω.staticLoans := by
    apply Std.ExtTreeMap.ext_getElem?; intro ℓ
    simpa [SymState.removeParentAll, SymState.removeAbs, SymState.getStaticLoan?] using hst ℓ
  exact hinj.mono
    (fun e _ ty hs => by simpa [SymState.getStaticLoan?, hst_fin] using hs)
    (fun ℓ hr => by
      rcases hr with ⟨h, sn, hr⟩ | ⟨eg, heg, rfl, hst_l⟩ | ⟨h, ty, hr⟩ | ⟨hm, hbm⟩
      · have hr' : h.read? (Ω_mid.removeParentAll aid) = some (.loanShr ℓ sn) := by
          cases h <;> simpa [SymHole.read?] using hr
        have hr0 := hsubHole h (.loanShr ℓ sn) (fun _ _ _ => hnb_shr_bs) (fun _ _ _ _ => hnb_shr_bm) hr'
        exact Or.inl ⟨h, sn, by cases h <;> simpa [SymHole.read?] using hr0⟩
      · exact Or.inr (Or.inl ⟨eg, heg, rfl, by simpa [SymState.getStaticLoan?, hst_fin] using hst_l⟩)
      · have hr' : h.read? (Ω_mid.removeParentAll aid) = some (.loanMut ℓ ty) := by
          cases h <;> simpa [SymHole.read?] using hr
        have hr0 := hsubHole h (.loanMut ℓ ty) (fun _ _ _ => hnb_mut_bs) (fun _ _ _ _ => hnb_mut_bm) hr'
        exact Or.inr (Or.inr (Or.inl ⟨h, ty, by cases h <;> simpa [SymHole.read?] using hr0⟩))
      · exact Or.inr (Or.inr (Or.inr (hsubExt ℓ ⟨hm, hbm⟩))))
    (fun ℓ hns => by
      rcases hns with ⟨h, sn, hr⟩ | ⟨h, ty, hr⟩ | ⟨hm, hbm⟩
      · have hr' : h.read? (Ω_mid.removeParentAll aid) = some (.loanShr ℓ sn) := by
          cases h <;> simpa [SymHole.read?] using hr
        have hr0 := hsubHole h (.loanShr ℓ sn) (fun _ _ _ => hnb_shr_bs) (fun _ _ _ _ => hnb_shr_bm) hr'
        exact Or.inl ⟨h, sn, by cases h <;> simpa [SymHole.read?] using hr0⟩
      · have hr' : h.read? (Ω_mid.removeParentAll aid) = some (.loanMut ℓ ty) := by
          cases h <;> simpa [SymHole.read?] using hr
        have hr0 := hsubHole h (.loanMut ℓ ty) (fun _ _ _ => hnb_mut_bs) (fun _ _ _ _ => hnb_mut_bm) hr'
        exact Or.inr (Or.inl ⟨h, ty, by cases h <;> simpa [SymHole.read?] using hr0⟩)
      · exact Or.inr (Or.inr (hsubExt ℓ ⟨hm, hbm⟩)))
    (fun ℓ ⟨h, sn, hr⟩ => by
      have hr' : h.read? (Ω_mid.removeParentAll aid) = some (.loanShr ℓ sn) := by
        cases h <;> simpa [SymHole.read?] using hr
      have hr0 := hsubHole h (.loanShr ℓ sn) (fun _ _ _ => hnb_shr_bs) (fun _ _ _ _ => hnb_shr_bm) hr'
      exact ⟨h, sn, by cases h <;> simpa [SymHole.read?] using hr0⟩)
    (fun ℓ ⟨B, hB, sn, hsn⟩ => by
      simp only [SymState.removeParentAll, List.mem_map] at hB
      rcases hB with ⟨Bm, hBm, rfl⟩
      obtain ⟨Br, hBr, _, _, _, _, hs, _⟩ := hbwd Bm hBm
      exact ⟨Br, (List.mem_filter.mp hBr).1, sn, hs ℓ sn (by simpa [RegionAbs.removeParent] using hsn)⟩)

private theorem ed_resolvePlace_of_locals_eq {Ω₁ Ω₂ : SymState}
    (hloc : ∀ x s, Ω₁.getLocal? x = some s → Ω₂.getLocal? x = some s)
    {p : SymPlace} {h : SymHole} (hres : ResolvePlace Ω₁ p h) :
    ResolvePlace Ω₂ p h := by
  have hread_loc : ∀ {h₀ : SymHole} {v : SymVal}, h₀.isLocal = true → h₀.read? Ω₁ = some v → h₀.read? Ω₂ = some v := by
    intro h₀ v hloc0 hr
    cases h₀ with
    | anonHole _ _ => simp [SymHole.isLocal] at hloc0
    | localHole x C =>
      simp only [SymHole.read?] at hr ⊢
      cases hx : Ω₁.getLocal? x <;> simp [hx] at hr
      rename_i s; cases s <;> simp at hr
      rw [hloc x _ hx]; exact hr
  induction hres with
  | loc hx => exact .loc (hloc _ _ hx)
  | fieldTuple hp hr hfid ih => exact .fieldTuple ih (hread_loc hp.isLocal hr) hfid
  | fieldVariant hp hr hfid ih => exact .fieldVariant ih (hread_loc hp.isLocal hr) hfid
  | indexArray hp hr hidx ih => exact .indexArray ih (hread_loc hp.isLocal hr) hidx
  | indexSlice hp hr hidx ih => exact .indexSlice ih (hread_loc hp.isLocal hr) hidx
  | derefMut hp hr ih => exact .derefMut ih (hread_loc hp.isLocal hr)
  | derefBox hp hr ih => exact .derefBox ih (hread_loc hp.isLocal hr)
  | derefBoxPtr hp hr hbox hrb ih ihBox =>
    exact .derefBoxPtr ih (hread_loc hp.isLocal hr) ihBox (hread_loc hbox.isLocal hrb)

private theorem ed_boxDerefPtrPlacesInVal_mkSym (σ : SymId) (ty : SymTy) :
    boxDerefPtrPlacesInVal (SymVal.mkSym σ ty) = [] := by
  dsimp only [SymVal.mkSym]; split <;> simp [boxDerefPtrPlacesInVal]

/-- Preserve `BoxDerefPtrCoherence` across `endAbsDag`. -/
theorem endAbsDag_boxDerefPtrCoherence
    {env : HiTypeEnv T GF Eff pc} {fr : StackFrame (BasicMem T)}
    {localPty? : LocalId → Option PolyTyId}
    {llbcLoc : LocalId → LLBCVal} {llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hllbc_pres : ∀ u v, Ω.getAnon? u = some v → llbcAnon' u = llbcAnon u)
    (halive' : (Ω_mid.removeParentAll aid).boxDerefPtrsAlive) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon' (Ω_mid.removeParentAll aid) := by
  obtain ⟨_, _, han, hloc, _⟩ := ed_release_entries_rel hrel
  have hsub : ∀ bp ∈ (Ω_mid.removeParentAll aid).allBoxDerefPtrPlaces, bp ∈ Ω.allBoxDerefPtrPlaces := by
    intro bp hmem
    simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap,
      SymState.removeParentAll] at hmem ⊢
    rcases hmem with ⟨⟨x, s⟩, hx, hbp⟩ | ⟨⟨u, v⟩, hu, hbp⟩
    · have hx0 := (hloc x s).mp ((SymState.getLocal?_eq_some_iff_mem_toList _ x s).mpr hx)
      exact Or.inl ⟨(x, s), (Ω.getLocal?_eq_some_iff_mem_toList x s).mp (by simpa [SymState.removeAbs, SymState.getLocal?] using hx0), hbp⟩
    · have hu' := ((Ω_mid.removeParentAll aid).getAnon?_eq_some_iff_mem_toList u v).mpr hu
      rcases han u v (by simpa [SymState.removeParentAll, SymState.getAnon?] using hu') with
        hu0 | ⟨ℓ, ty, _, rfl⟩ | ⟨ℓ, σ, ty, _, rfl⟩
      · have hu0' : Ω.getAnon? u = some v := by simpa [SymState.removeAbs, SymState.getAnon?] using hu0
        exact Or.inr ⟨(u, v), (Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu0', hbp⟩
      · simp [boxDerefPtrPlacesInVal] at hbp
      · simp [boxDerefPtrPlacesInVal, ed_boxDerefPtrPlacesInVal_mkSym] at hbp
  refine BoxDerefPtrCoherence_of_preserve env localPty? halive' hsub ?_
  intro bp hb inner p_heap inner_v _ hres hread hll_hb hraw
  have hres' : ResolvePlace (Ω_mid.removeParentAll aid) bp hb :=
    ed_resolvePlace_of_locals_eq
      (fun x s hx => by simpa [SymState.removeParentAll, SymState.getLocal?] using (hloc x s).mpr (by simpa [SymState.removeAbs, SymState.getLocal?] using hx)) hres
  have hread_pres : hb.read? (Ω_mid.removeParentAll aid) = some (.box inner) ∧
      holeLLBCVal? llbcLoc llbcAnon' hb = some (.box p_heap inner_v) ∧
      (∀ u C, hb = SymHole.anonHole u C → ((Ω_mid.removeParentAll aid).getAnon? u).isSome = true) := by
    cases hb with
    | localHole x C =>
      simp only [SymHole.read?] at hread
      cases hx : Ω.getLocal? x <;> simp [hx] at hread
      rename_i s; cases s <;> simp at hread
      rename_i vx
      have hx' : (Ω_mid.removeParentAll aid).getLocal? x = some (.live vx) :=
        by simpa [SymState.removeParentAll, SymState.getLocal?] using (hloc x (.live vx)).mpr (by simpa [SymState.removeAbs, SymState.getLocal?] using hx)
      exact ⟨by simp [SymHole.read?, hx', hread], hll_hb, fun _ _ h => by cases h⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hread
      cases hu : Ω.getAnon? u <;> simp [hu] at hread
      rename_i vu
      have hu' : (Ω_mid.removeParentAll aid).getAnon? u = some vu :=
        by simpa [SymState.removeParentAll, SymState.getAnon?] using
          endAbsDag_release_anon_mono hrel (by simpa [SymState.removeAbs, SymState.getAnon?] using hu)
      have hll_eq : holeLLBCVal? llbcLoc llbcAnon' (.anonHole u C) =
          holeLLBCVal? llbcLoc llbcAnon (.anonHole u C) := by
        simp [holeLLBCVal?, hllbc_pres u vu hu]
      exact ⟨by simp [SymHole.read?, hu', hread], hll_eq ▸ hll_hb, fun u' C' heq => by cases heq; simp [hu']⟩
  refine ⟨inner, inner_v, hres', hread_pres.1, hread_pres.2.1, ?_, (fun _ _ _ => ⟨rfl, rfl⟩), hread_pres.2.2⟩
  intro h_src it hread_src
  cases h_src with
  | localHole x C =>
    simp only [SymHole.read?] at hread_src
    cases hx : (Ω_mid.removeParentAll aid).getLocal? x <;> simp [hx] at hread_src
    rename_i s; cases s <;> simp at hread_src
    rename_i vx
    have hx0 : Ω.getLocal? x = some (.live vx) :=
      by simpa [SymState.removeAbs, SymState.getLocal?] using (hloc x (.live vx)).mp (by simpa [SymState.removeParentAll, SymState.getLocal?] using hx)
    exact hraw (.localHole x C) it (by simp [SymHole.read?, hx0, hread_src])
  | anonHole u C =>
    simp only [SymHole.read?] at hread_src
    cases hu : (Ω_mid.removeParentAll aid).getAnon? u <;> simp [hu] at hread_src
    rename_i vu
    rcases han u vu (by simpa [SymState.removeParentAll, SymState.getAnon?] using hu) with
      hu0 | ⟨ℓ, ty, _, rfl⟩ | ⟨ℓ, σ, ty, _, rfl⟩
    · have hu_orig : Ω.getAnon? u = some vu := by simpa [SymState.removeAbs, SymState.getAnon?] using hu0
      have h_old := hraw (.anonHole u C) it (by simp [SymHole.read?, hu_orig, hread_src])
      simpa [holeLLBCVal?, hllbc_pres u vu hu_orig] using h_old
    · cases C <;> simp [SymValCtx.extract?] at hread_src
    · cases C with
      | hole => simp [SymValCtx.extract?] at hread_src
      | borrowMut _ C' =>
        simp only [SymValCtx.extract?] at hread_src; split at hread_src <;> try cases hread_src
        dsimp only [SymVal.mkSym] at hread_src
        split at hread_src <;> cases C' <;> simp [SymValCtx.extract?] at hread_src
      | _ => simp [SymValCtx.extract?] at hread_src

theorem ed_release_locals_staticLoans_eq {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁) :
    Ω₁.locals = Ω₀.locals ∧ Ω₁.staticLoans = Ω₀.staticLoans := by
  induction hrel with
  | nil _ => exact ⟨rfl, rfl⟩
  | borrowShr _ _ ih => exact ih
  | @borrowMut Ω _ _ _ ty _ _ _ u σ _ _ _ _ _ _ _ _ ih =>
    refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩ <;> (dsimp only; split <;> rfl)
  | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih => exact ih

private theorem ed_upd_mem_helper_sub {e : AbsProjEntry} {pre suf : List AbsProjEntry} {e_rm : AbsProjEntry}
    (h : e ∈ pre ++ suf) : e ∈ pre ++ [e_rm] ++ suf := by
  rcases List.mem_append.mp h with hp | hs
  · exact List.mem_append_left _ (List.mem_append_left _ hp)
  · exact List.mem_append_right _ hs

/-- Entry inclusion for `ReleaseAbsEntriesSyms` (`allowNested = true` or `false`). -/
theorem ed_release_abs_entries_sub {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁) :
    ∀ B ∈ Ω₁.abs, ∃ B₀ ∈ Ω₀.abs, B₀.id = B.id ∧
      ∀ e ∈ B.entries, e ∈ B₀.entries ∨
        ∃ ℓ σ ty R_c, (ℓ, σ, ty) ∈ outSyms ∧ ty.hasBorrows = true ∧ e = .projLoans σ ty R_c := by
  induction hrel with
  | nil _ => intro B hB; exact ⟨B, hB, rfl, fun _ h => Or.inl h⟩
  | borrowShr _ _ ih => exact ih
  | @borrowMut Ω _ ℓ _ ty _ _ _ _ σ _ _ _ _ _ _ _ _ ih =>
    intro B hB
    obtain ⟨B₀, hB₀, hid, he⟩ := ih B hB
    by_cases htb : ty.hasBorrows = true
    · simp only [htb, ↓reduceIte, dagEnd_depositChildProjLoans_eq, List.mem_map, SymState.setAnon] at hB₀
      rcases hB₀ with ⟨B₁, hB₁, rfl⟩
      refine ⟨B₁, hB₁, by rw [← dagEnd_depositOne_id aid σ ty B₁]; exact hid, fun e hm => ?_⟩
      rcases he e hm with h_in | ⟨ℓ', σ', ty', R', hos, htb', rfl⟩
      · rcases dagEnd_depositOne_mem_entry h_in with h1 | rfl
        · exact Or.inl h1
        · exact Or.inr ⟨ℓ, σ, ty, _, .head _, htb, rfl⟩
      · exact Or.inr ⟨ℓ', σ', ty', R', .tail _ hos, htb', rfl⟩
    · simp only [htb, Bool.false_eq_true, ↓reduceIte, SymState.setAnon] at hB₀
      refine ⟨B₀, hB₀, hid, fun e hm => ?_⟩
      rcases he e hm with h_in | ⟨ℓ', σ', ty', R', hos, htb', rfl⟩
      · exact Or.inl h_in
      · exact Or.inr ⟨ℓ', σ', ty', R', .tail _ hos, htb', rfl⟩
  | @projBorrows Ω _ _ _ _ _ _ _ _ _ ancId A_anc pre suf hanc huniq hent _ _ _ _ ih
  | @symProjBorrow Ω _ _ _ _ _ _ _ _ _ ancId A_anc pre suf hanc huniq hent _ _ _ _ ih =>
    intro B hB
    obtain ⟨Bm, hBm, hid, he⟩ := ih B hB
    simp only [SymState.updateAbsEntries, List.mem_map] at hBm
    rcases hBm with ⟨B₀, hB₀, rfl⟩
    by_cases hbid : (B₀.id == ancId) = true
    · have hid₀ : B₀.id = B.id := by simpa [hbid] using hid
      have hBeq := dagEnd_findAbs?_eq_of_mem_unique hanc huniq hB₀ (beq_iff_eq.mp hbid)
      subst hBeq
      refine ⟨B₀, hB₀, hid₀, fun e hm => ?_⟩
      rcases he e hm with h_in | hex
      · simp only [hbid, ↓reduceIte] at h_in
        rw [hent]; exact Or.inl (ed_upd_mem_helper_sub h_in)
      · exact Or.inr hex
    · have hid₀ : B₀.id = B.id := by simpa [Bool.eq_false_iff.mpr hbid] using hid
      refine ⟨B₀, hB₀, hid₀, fun e hm => ?_⟩
      rcases he e hm with h_in | hex
      · simp only [Bool.eq_false_iff.mpr hbid, Bool.false_eq_true, ↓reduceIte] at h_in
        exact Or.inl h_in
      · exact Or.inr hex

theorem ed_release_outSyms_disj_fin_abs {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁) :
    ∀ B ∈ Ω₁.abs, ∀ e ∈ B.entries, ∀ os ∈ outSyms,
      ovsAbsEntryContainsSymB e os.2.1 = false ∧
      (e.val? ≠ none → e.containsSym os.2.1 = false) ∧
      (os.2.2.hasBorrows = false → e.containsSym os.2.1 = false) := by
  induction hrel with
  | nil _ => intro _ _ _ _ _ h; cases h
  | borrowShr _ _ ih => exact ih
  | @borrowMut Ω _ ℓ _ ty _ outSyms' _ u σ _ _ _ _ hfs _ _ hrest ih =>
    intro B hB e he os hos
    rcases List.mem_cons.mp hos with rfl | htl
    · obtain ⟨B₀, hB₀, _, hsub⟩ := ed_release_abs_entries_sub hrest B hB
      have he_cases : (∃ B_orig ∈ Ω.abs, e ∈ B_orig.entries) ∨
          (∃ R_c, e = .projLoans σ ty R_c ∧ ty.hasBorrows = true) ∨
          (∃ ℓ' σ' ty' R', (ℓ', σ', ty') ∈ outSyms' ∧ ty'.hasBorrows = true ∧ e = .projLoans σ' ty' R') := by
        rcases hsub e he with h_in | ⟨ℓ', σ', ty', R', hos', htb', rfl⟩
        · by_cases htb : ty.hasBorrows = true
          · simp only [htb, ↓reduceIte, dagEnd_depositChildProjLoans_eq, List.mem_map, SymState.setAnon] at hB₀
            rcases hB₀ with ⟨B₁, hB₁, rfl⟩
            rcases dagEnd_depositOne_mem_entry h_in with h1 | rfl
            · exact Or.inl ⟨B₁, hB₁, h1⟩
            · exact Or.inr (Or.inl ⟨_, rfl, htb⟩)
          · simp only [htb, Bool.false_eq_true, ↓reduceIte, SymState.setAnon] at hB₀
            exact Or.inl ⟨B₀, hB₀, h_in⟩
        · exact Or.inr (Or.inr ⟨ℓ', σ', ty', R', hos', htb', rfl⟩)
      rcases he_cases with ⟨B_orig, hB_orig, he_orig⟩ | ⟨R_c, rfl, htb⟩ | ⟨ℓ', σ', ty', R', hos', htb', rfl⟩
      · have hne : e.containsSym σ = false := by
          cases hc : e.containsSym σ with
          | false => rfl
          | true => exact absurd (Or.inr (Or.inr ⟨B_orig, hB_orig, List.any_eq_true.mpr ⟨e, he_orig, hc⟩⟩)) hfs
        refine ⟨?_, fun _ => hne, fun _ => hne⟩
        cases e <;> simp only [ovsAbsEntryContainsSymB, AbsProjEntry.containsSym] at hne ⊢
        all_goals first
          | exact hne
          | exact Bool.eq_false_iff.mpr fun hc => by
              rw [os_val_containsSym_of_containsSymB _ hc] at hne; cases hne
      · refine ⟨rfl, fun hv => by simp [AbsProjEntry.val?] at hv, fun hnb => by rw [htb] at hnb; cases hnb⟩
      · refine ⟨rfl, fun hv => by simp [AbsProjEntry.val?] at hv, fun _ => ?_⟩
        simp only [AbsProjEntry.containsSym, beq_eq_false_iff_ne]
        intro heq; subst heq
        let Ω_step :=
          let Ω₁ := Ω.setAnon u (.borrowMut ℓ (.mkSym σ ty))
          if ty.hasBorrows = true then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs } else Ω₁
        have hu_step : Ω_step.getAnon? u = some (.borrowMut ℓ (.mkSym σ ty)) := by
          dsimp only [Ω_step, SymState.getAnon?]; split <;> exact SymState.getAnon?_setAnon_self Ω u _
        exact ed_release_outSyms_disj_anon hrest hu_step (by simpa [SymVal.containsSym] using ed_containsSym_mkSym_self σ ty)
          (ℓ', σ, ty') hos' rfl
    · exact ih B hB e he os htl
  | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih => exact ih

private theorem ed_containsLoanShr_false_of_hasLoans_false {v : SymVal}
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

private theorem ed_containsLoanShr_of_extract {ℓ : LLBC.Loan} :
    ∀ (C : SymValCtx) (v snap : SymVal),
      SymValCtx.extract? C v = some (.loanShr ℓ snap) → v.containsLoanShr ℓ = true := by
  intro C v snap hex
  rw [← mem_shrLoansInVal_iff, SymValCtx.extract?_eq_some_iff.mp hex, mem_shrLoansInVal_plug]
  exact Or.inr (by rw [mem_shrLoansInVal_iff]; simp [SymVal.containsLoanShr])

private theorem ed_findLoanShrInList?_isSome {ℓ : LLBC.Loan} :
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
        exact ed_findLoanShrInList?_isSome xs (fun z hz => hrec z (.tail _ hz)) ⟨y, htl, C, snap, hex⟩

private theorem ed_findLoanShrInVal_complete (ℓ : LLBC.Loan) :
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
      simp only [SymValCtx.extract?] at hex; split at hex <;> try cases hex
      rw [findLoanShrInVal?]; by_cases he : ℓ' = ℓ
      · simp [he]
      · simp [beq_false_of_ne he, ih ⟨C', snap, hex⟩]
    | _ => simp [SymValCtx.extract?] at hex
  | borrowMut _ inner ih =>
    rintro ⟨C, snap, hex⟩
    cases C with
    | borrowMut _ C' =>
      simp only [SymValCtx.extract?] at hex; split at hex <;> try cases hex
      simp [findLoanShrInVal?, ih ⟨C', snap, hex⟩]
    | _ => simp [SymValCtx.extract?] at hex
  | box inner ih =>
    rintro ⟨C, snap, hex⟩
    cases C with
    | box C' => simp only [SymValCtx.extract?] at hex; simp [findLoanShrInVal?, ih ⟨C', snap, hex⟩]
    | _ => simp [SymValCtx.extract?] at hex
  | tuple fs ih =>
    rintro ⟨C, snap, hex⟩; cases C with
    | tuple pre C' post =>
      simp only [SymValCtx.extract?, Option.bind_eq_some_iff] at hex
      rcases hex with ⟨mid, hm, hex'⟩; rw [matchListAround?_eq_some_iff] at hm
      rw [findLoanShrInVal?, Option.isSome_map]
      exact ed_findLoanShrInList?_isSome fs ih ⟨mid, by rw [hm]; simp, C', snap, hex'⟩
    | _ => simp [SymValCtx.extract?] at hex
  | variant _ _ _ fs ih =>
    rintro ⟨C, snap, hex⟩; cases C with
    | variant _ _ _ pre C' post =>
      simp only [SymValCtx.extract?] at hex; split at hex <;> try cases hex
      simp only [Option.bind_eq_some_iff] at hex; rcases hex with ⟨mid, hma, hex'⟩
      rw [matchListAround?_eq_some_iff] at hma; rw [findLoanShrInVal?, Option.isSome_map]
      exact ed_findLoanShrInList?_isSome fs ih ⟨mid, by rw [hma]; simp, C', snap, hex'⟩
    | _ => simp [SymValCtx.extract?] at hex
  | array _ es ih =>
    rintro ⟨C, snap, hex⟩; cases C with
    | array _ pre C' post =>
      simp only [SymValCtx.extract?] at hex; split at hex <;> try cases hex
      simp only [Option.bind_eq_some_iff] at hex; rcases hex with ⟨mid, hma, hex'⟩
      rw [matchListAround?_eq_some_iff] at hma; rw [findLoanShrInVal?, Option.isSome_map]
      exact ed_findLoanShrInList?_isSome es ih ⟨mid, by rw [hma]; simp, C', snap, hex'⟩
    | _ => simp [SymValCtx.extract?] at hex
  | slice _ es ih =>
    rintro ⟨C, snap, hex⟩; cases C with
    | slice _ pre C' post =>
      simp only [SymValCtx.extract?] at hex; split at hex <;> try cases hex
      simp only [Option.bind_eq_some_iff] at hex; rcases hex with ⟨mid, hma, hex'⟩
      rw [matchListAround?_eq_some_iff] at hma; rw [findLoanShrInVal?, Option.isSome_map]
      exact ed_findLoanShrInList?_isSome es ih ⟨mid, by rw [hma]; simp, C', snap, hex'⟩
    | _ => simp [SymValCtx.extract?] at hex
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    rintro ⟨C, _, hex⟩; cases C <;> simp [SymValCtx.extract?] at hex

private theorem ed_shrLoansInVal_list_pair_le {ℓ : LLBC.Loan}
    (xs : List SymVal) (i j : Nat) (hi : i < xs.length) (hj : j < xs.length) (hij : i ≠ j) :
    (shrLoansInVal xs[i]).count ℓ + (shrLoansInVal xs[j]).count ℓ ≤
      (xs.map fun f => (shrLoansInVal f).count ℓ).sum := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons _ xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j' =>
        simp only [List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun f => (shrLoansInVal f).count ℓ)
          (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
        exact Nat.add_le_add_left h2 _
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun f => (shrLoansInVal f).count ℓ)
          (List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
        rw [Nat.add_comm]; exact Nat.add_le_add_left h1 _
      | succ j' =>
        simp only [List.map_cons, List.sum_cons, List.getElem_cons_succ]
        exact Nat.le_trans (ih i' j' (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hj) (fun h => hij (congrArg Nat.succ h))) (Nat.le_add_left _ _)

private theorem ed_shrLoansInVal_unique_snap {ℓ : LLBC.Loan} :
    ∀ (v : SymVal) (C₁ C₂ : SymValCtx) (s₁ s₂ : SymVal),
      (shrLoansInVal v).count ℓ ≤ 1 →
      SymValCtx.extract? C₁ v = some (.loanShr ℓ s₁) →
      SymValCtx.extract? C₂ v = some (.loanShr ℓ s₂) →
      s₁ = s₂ := by
  have hlist : ∀ (fs : List SymVal) (pre₁ pre₂ post₁ post₂ : List SymVal)
      (C₁' C₂' : SymValCtx) (s₁ s₂ : SymVal),
      (fs.map fun f => (shrLoansInVal f).count ℓ).sum ≤ 1 →
      (∀ f ∈ fs, ∀ D₁ D₂ u₁ u₂, (shrLoansInVal f).count ℓ ≤ 1 →
        SymValCtx.extract? D₁ f = some (.loanShr ℓ u₁) →
        SymValCtx.extract? D₂ f = some (.loanShr ℓ u₂) → u₁ = u₂) →
      ((matchListAround? pre₁ fs post₁).bind C₁'.extract? = some (.loanShr ℓ s₁)) →
      ((matchListAround? pre₂ fs post₂).bind C₂'.extract? = some (.loanShr ℓ s₂)) →
      s₁ = s₂ := by
    intro fs pre₁ pre₂ post₁ post₂ C₁' C₂' s₁ s₂ hsum ih h1 h2
    simp only [Option.bind_eq_some_iff] at h1 h2
    rcases h1 with ⟨m₁, hm₁, hex₁⟩; rcases h2 with ⟨m₂, hm₂, hex₂⟩
    rw [matchListAround?_eq_some_iff] at hm₁ hm₂
    have hlen_eq : pre₁.length = pre₂.length := by
      apply Classical.byContradiction; intro hne
      have hpos1 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ m₁).mpr (ed_containsLoanShr_of_extract C₁' m₁ s₁ hex₁))
      have hpos2 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ m₂).mpr (ed_containsLoanShr_of_extract C₂' m₂ s₂ hex₂))
      have hlt1 : pre₁.length < fs.length := by rw [hm₁]; simp
      have hlt2 : pre₂.length < fs.length := by rw [hm₂]; simp
      have hle := ed_shrLoansInVal_list_pair_le (ℓ := ℓ) fs pre₁.length pre₂.length hlt1 hlt2 hne
      have hg1 : fs[pre₁.length]'hlt1 = m₁ := by simp [hm₁]
      have hg2 : fs[pre₂.length]'hlt2 = m₂ := by simp [hm₂]
      rw [hg1, hg2] at hle; omega
    have hmid : m₁ = m₂ := by
      have hf1 : fs[pre₁.length]? = some m₁ := by rw [hm₁]; simp
      have hf2 : fs[pre₁.length]? = some m₂ := by rw [hlen_eq, hm₂]; simp
      rw [hf1] at hf2; exact Option.some.inj hf2
    subst hmid
    have hm_fs : m₁ ∈ fs := by rw [hm₁]; simp
    have hcnt_m : (shrLoansInVal m₁).count ℓ ≤ 1 :=
      Nat.le_trans (ProjCoverageWF.cntLe_sum_of_mem (f := fun f => (shrLoansInVal f).count ℓ) hm_fs) hsum
    exact ih m₁ hm_fs C₁' C₂' s₁ s₂ hcnt_m hex₁ hex₂
  intro v
  induction v using SymVal.ind with
  | loanShr ℓ' inner ih =>
    intro C₁ C₂ s₁ s₂ hcnt h1 h2
    have hcnt' : (if ℓ' = ℓ then 1 else 0) + (shrLoansInVal inner).count ℓ ≤ 1 := by
      rw [show shrLoansInVal (.loanShr ℓ' inner) = ℓ' :: shrLoansInVal inner from by
        simp only [shrLoansInVal, collectInVal_loanShr]; rfl, List.count_cons] at hcnt
      by_cases h : ℓ' = ℓ
      · subst h; simp at hcnt ⊢; omega
      · simp [h, beq_false_of_ne h] at hcnt ⊢; omega
    cases C₁ with
    | hole =>
      simp only [SymValCtx.extract?, Option.some.injEq, SymVal.loanShr.injEq] at h1; rcases h1 with ⟨rfl, h1r⟩
      cases C₂ with
      | hole => simp only [SymValCtx.extract?, Option.some.injEq, SymVal.loanShr.injEq] at h2; exact h1r.symm.trans h2.2
      | loanShr _ C₂' =>
        simp only [SymValCtx.extract?] at h2; split at h2 <;> try cases h2
        have hp := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff _ inner).mpr (ed_containsLoanShr_of_extract C₂' inner s₂ h2))
        simp at hcnt'; omega
      | _ => simp [SymValCtx.extract?] at h2
    | loanShr _ C₁' =>
      simp only [SymValCtx.extract?] at h1; split at h1 <;> try cases h1
      cases C₂ with
      | hole =>
        simp only [SymValCtx.extract?, Option.some.injEq, SymVal.loanShr.injEq] at h2; rcases h2 with ⟨rfl, _⟩
        have hp := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff _ inner).mpr (ed_containsLoanShr_of_extract C₁' inner s₁ h1))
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
    | box C₁' => cases C₂ with
      | box C₂' => exact ih C₁' C₂' s₁ s₂ (by simpa [shrLoansInVal] using hcnt) h1 h2
      | _ => simp [SymValCtx.extract?] at h2
    | _ => simp [SymValCtx.extract?] at h1
  | tuple fs ih =>
    intro C₁ C₂ s₁ s₂ hcnt h1 h2; cases C₁ with
    | tuple pre₁ C₁' post₁ => cases C₂ with
      | tuple pre₂ C₂' post₂ =>
        rw [show (shrLoansInVal (.tuple fs)).count ℓ = (fs.map fun f => (shrLoansInVal f).count ℓ).sum from by
          rw [shrLoansInVal, collectInVal_tuple, count_flatMap_eq_sum]] at hcnt
        exact hlist fs pre₁ pre₂ post₁ post₂ C₁' C₂' s₁ s₂ hcnt ih h1 h2
      | _ => simp [SymValCtx.extract?] at h2
    | _ => simp [SymValCtx.extract?] at h1
  | variant _ _ _ fs ih =>
    intro C₁ C₂ s₁ s₂ hcnt h1 h2; cases C₁ with
    | variant _ _ _ pre₁ C₁' post₁ =>
      simp only [SymValCtx.extract?] at h1; split at h1 <;> try cases h1
      cases C₂ with
      | variant _ _ _ pre₂ C₂' post₂ =>
        simp only [SymValCtx.extract?] at h2; split at h2 <;> try cases h2
        rw [show (shrLoansInVal (.variant _ _ _ fs)).count ℓ = (fs.map fun f => (shrLoansInVal f).count ℓ).sum from by
          rw [shrLoansInVal, collectInVal_variant, count_flatMap_eq_sum]] at hcnt
        exact hlist fs pre₁ pre₂ post₁ post₂ C₁' C₂' s₁ s₂ hcnt ih h1 h2
      | _ => simp [SymValCtx.extract?] at h2
    | _ => simp [SymValCtx.extract?] at h1
  | array _ fs ih =>
    intro C₁ C₂ s₁ s₂ hcnt h1 h2; cases C₁ with
    | array _ pre₁ C₁' post₁ =>
      simp only [SymValCtx.extract?] at h1; split at h1 <;> try cases h1
      cases C₂ with
      | array _ pre₂ C₂' post₂ =>
        simp only [SymValCtx.extract?] at h2; split at h2 <;> try cases h2
        rw [show (shrLoansInVal (.array _ fs)).count ℓ = (fs.map fun f => (shrLoansInVal f).count ℓ).sum from by
          rw [shrLoansInVal, collectInVal_array, count_flatMap_eq_sum]] at hcnt
        exact hlist fs pre₁ pre₂ post₁ post₂ C₁' C₂' s₁ s₂ hcnt ih h1 h2
      | _ => simp [SymValCtx.extract?] at h2
    | _ => simp [SymValCtx.extract?] at h1
  | slice _ fs ih =>
    intro C₁ C₂ s₁ s₂ hcnt h1 h2; cases C₁ with
    | slice _ pre₁ C₁' post₁ =>
      simp only [SymValCtx.extract?] at h1; split at h1 <;> try cases h1
      cases C₂ with
      | slice _ pre₂ C₂' post₂ =>
        simp only [SymValCtx.extract?] at h2; split at h2 <;> try cases h2
        rw [show (shrLoansInVal (.slice _ fs)).count ℓ = (fs.map fun f => (shrLoansInVal f).count ℓ).sum from by
          rw [shrLoansInVal, collectInVal_slice, count_flatMap_eq_sum]] at hcnt
        exact hlist fs pre₁ pre₂ post₁ post₂ C₁' C₂' s₁ s₂ hcnt ih h1 h2
      | _ => simp [SymValCtx.extract?] at h2
    | _ => simp [SymValCtx.extract?] at h1
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro C₁ _ _ _ _ h1 _; cases C₁ <;> simp [SymValCtx.extract?] at h1

theorem ed_getStaticLoan_none_of_has {Ω : SymState} (huniq : Ω.UniqueLoanDefs)
    {ℓ : LLBC.Loan} {snap : SymVal}
    (hhas : (∃ x v C, Ω.getLocal? x = some (.live v) ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap)) ∨
            (∃ u v C, Ω.getAnon? u = some v ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap)) ∨
            (∃ B ∈ Ω.abs, Ω.findAbs? B.id = some B ∧
              ∃ e ∈ B.entries, ∃ v C, e.val? = some v ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap))) :
    Ω.getStaticLoan? ℓ = none := by
  cases hst : Ω.getStaticLoan? ℓ with
  | none => rfl
  | some _ =>
    exfalso
    have hall : Ω.allLoanDefs.count ℓ =
        (Ω.locals.toList.map fun p => p.2.mutLoans.count ℓ).sum +
        (Ω.anons.toList.map fun p => (mutLoansInVal p.2).count ℓ).sum +
        (Ω.abs.map fun A => (mutLoansInAbs A).count ℓ).sum +
        ((Ω.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum +
         (Ω.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum +
         (if (Ω.getStaticLoan? ℓ).isSome then 1 else 0) +
         (Ω.abs.map fun A => (shrLoansInAbs A).count ℓ).sum) := by
      rw [SymState.count_allLoanDefs_eq]; simp only [count_flatMap_eq_sum]
    have huniq_le := (nodup_iff_count_le_one Ω.allLoanDefs).mp huniq ℓ
    rw [hall, hst] at huniq_le
    rcases hhas with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, _, e, he, v, C, hv, hex⟩
    · have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (ed_containsLoanShr_of_extract C v snap hex))
      have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ)
        ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
      simp [LocalSlot.shrLoans] at huniq_le hle; omega
    · have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (ed_containsLoanShr_of_extract C v snap hex))
      have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ)
        ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
      simp at huniq_le hle; omega
    · have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (ed_containsLoanShr_of_extract C v snap hex))
      have ha := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB
      have he1 : (shrLoansInAbsEntry e).count ℓ ≤ (shrLoansInAbs B).count ℓ := by
        rw [shrLoansInAbs, count_flatMap_eq_sum]; exact ProjCoverageWF.cntLe_sum_of_mem (f := fun a => (shrLoansInAbsEntry a).count ℓ) he
      have hle : (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := by
        cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> (simp [shrLoansInAbsEntry]; try omega)
      simp at huniq_le; omega

theorem ed_read?_unique_loanShr_snap {Ω : SymState} (huniq : Ω.UniqueLoanDefs)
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
        SymValCtx.extract? C v = some (.loanShr ℓ s) := fun t s ht hr => by
    cases t with
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
    | symHole h => cases h with
      | localHole x C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr
        cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
        rename_i slot; cases slot <;> simp only at hr <;> try contradiction
        exact ⟨.inl x, _, C, hx, hr⟩
      | anonHole u C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr
        cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
        exact ⟨.inr (.inl u), _, C, hu, hr⟩
    | absHole aid idx C =>
      simp only [SymReadTarget.read?] at hr
      cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
      rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
      rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
      exact ⟨.inr (.inr e), v, C, ⟨A, dagEnd_findAbs?_mem hfa, List.mem_of_getElem? he, hv⟩, hex⟩
  obtain ⟨tag₁, v₁, C₁, hm₁, hex₁⟩ := hroot t₁ s₁ ht₁ hr₁
  obtain ⟨tag₂, v₂, C₂, hm₂, hex₂⟩ := hroot t₂ s₂ ht₂ hr₂
  have hc_pos : ∀ v C s, SymValCtx.extract? C v = some (.loanShr ℓ s) → 1 ≤ (shrLoansInVal v).count ℓ :=
    fun v C s hex => List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (ed_containsLoanShr_of_extract C v s hex))
  have huniq_le := (nodup_iff_count_le_one Ω.allLoanDefs).mp huniq ℓ
  rw [SymState.count_allLoanDefs_eq] at huniq_le; simp only [count_flatMap_eq_sum] at huniq_le
  have hc1 := hc_pos v₁ C₁ s₁ hex₁; have hc2 := hc_pos v₂ C₂ s₂ hex₂
  have hmem_abs : ∀ {A e v}, A ∈ Ω.abs → e ∈ A.entries → e.val? = some v →
      (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := fun {A e v} _ _ hv => by
    cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> (simp [shrLoansInAbsEntry]; try omega)
  have hloc_le : ∀ {x v}, Ω.getLocal? x = some (.live v) →
      (shrLoansInVal v).count ℓ ≤ (Ω.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum := fun {x v} hx =>
    ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ)
      ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
  have han_le : ∀ {u v}, Ω.getAnon? u = some v →
      (shrLoansInVal v).count ℓ ≤ (Ω.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum := fun {u v} hu =>
    ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ)
      ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
  have habs_le : ∀ {A e}, A ∈ Ω.abs → e ∈ A.entries →
      (shrLoansInAbsEntry e).count ℓ ≤ (shrLoansInAbs A).count ℓ ∧
      (shrLoansInAbs A).count ℓ ≤ (Ω.abs.map fun B => (shrLoansInAbs B).count ℓ).sum := fun {A e} hA he =>
    ⟨by rw [shrLoansInAbs, count_flatMap_eq_sum]; exact ProjCoverageWF.cntLe_sum_of_mem (f := fun a => (shrLoansInAbsEntry a).count ℓ) he,
     ProjCoverageWF.cntLe_sum_of_mem (f := fun B => (shrLoansInAbs B).count ℓ) hA⟩
  rcases tag₁ with x₁ | u₁ | e₁ <;> rcases tag₂ with x₂ | u₂ | e₂
  · by_cases heq : x₁ = x₂
    · subst heq; dsimp only at hm₁ hm₂; rw [hm₁] at hm₂; cases hm₂
      exact ed_shrLoansInVal_unique_snap v₁ C₁ C₂ s₁ s₂ (by have := hloc_le hm₁; omega) hex₁ hex₂
    · have htwo := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ)
        ((Ω.getLocal?_eq_some_iff_mem_toList x₁ _).mp hm₁) ((Ω.getLocal?_eq_some_iff_mem_toList x₂ _).mp hm₂)
        (fun h => heq (Prod.mk.inj h).1)
      have h1s : (LocalSlot.live v₁).shrLoans = shrLoansInVal v₁ := rfl
      have h2s : (LocalSlot.live v₂).shrLoans = shrLoansInVal v₂ := rfl
      dsimp only at htwo; rw [h1s, h2s] at htwo; omega
  · have := hloc_le hm₁; have := han_le hm₂; omega
  · rcases hm₂ with ⟨A₂, hA₂, he₂, hv₂⟩; have := hloc_le hm₁; have := habs_le hA₂ he₂; have := hmem_abs hA₂ he₂ hv₂; omega
  · have := han_le hm₁; have := hloc_le hm₂; omega
  · by_cases heq : u₁ = u₂
    · subst heq; dsimp only at hm₁ hm₂; rw [hm₁] at hm₂; cases hm₂
      exact ed_shrLoansInVal_unique_snap v₁ C₁ C₂ s₁ s₂ (by have := han_le hm₁; omega) hex₁ hex₂
    · have htwo := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ)
        ((Ω.getAnon?_eq_some_iff_mem_toList u₁ _).mp hm₁) ((Ω.getAnon?_eq_some_iff_mem_toList u₂ _).mp hm₂)
        (fun h => heq (Prod.mk.inj h).1)
      dsimp only at htwo; omega
  · rcases hm₂ with ⟨A₂, hA₂, he₂, hv₂⟩; have := han_le hm₁; have := habs_le hA₂ he₂; have := hmem_abs hA₂ he₂ hv₂; omega
  · rcases hm₁ with ⟨A₁, hA₁, he₁, hv₁⟩; have := hloc_le hm₂; have := habs_le hA₁ he₁; have := hmem_abs hA₁ he₁ hv₁; omega
  · rcases hm₁ with ⟨A₁, hA₁, he₁, hv₁⟩; have := han_le hm₂; have := habs_le hA₁ he₁; have := hmem_abs hA₁ he₁ hv₁; omega
  · rcases hm₁ with ⟨A₁, hA₁, he₁, hv₁⟩; rcases hm₂ with ⟨A₂, hA₂, he₂, hv₂⟩
    have ha1 := habs_le hA₁ he₁; have hm1 := hmem_abs hA₁ he₁ hv₁
    by_cases hAeq : A₁ = A₂
    · subst hAeq; by_cases heeq : e₁ = e₂
      · subst heeq; rw [hv₁] at hv₂; cases hv₂; exact ed_shrLoansInVal_unique_snap v₁ C₁ C₂ s₁ s₂ (by omega) hex₁ hex₂
      · have htwo := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun e => (shrLoansInAbsEntry e).count ℓ) he₁ he₂ heeq
        have hm2 := hmem_abs hA₁ he₂ hv₂
        have ha1_eq : (shrLoansInAbs A₁).count ℓ = (A₁.entries.map fun e => (shrLoansInAbsEntry e).count ℓ).sum := by
          rw [shrLoansInAbs, count_flatMap_eq_sum]
        omega
    · have htwo := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun A => (shrLoansInAbs A).count ℓ) hA₁ hA₂ hAeq
      have ha2 := habs_le hA₂ he₂; have hm2 := hmem_abs hA₂ he₂ hv₂; omega

theorem ed_findLoanShr?_isSome_of_has {Ω : SymState} {ℓ : LLBC.Loan} {snap : SymVal}
    (hhas : (∃ x v C, Ω.getLocal? x = some (.live v) ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap)) ∨
            (∃ u v C, Ω.getAnon? u = some v ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap)) ∨
            (∃ B ∈ Ω.abs, Ω.findAbs? B.id = some B ∧
              ∃ e ∈ B.entries, ∃ v C, e.val? = some v ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap))) :
    ∃ t', findLoanShr? Ω ℓ = some t' := by
  unfold findLoanShr?
  split; { rename_i t₁ _; exact ⟨t₁, rfl⟩ }
  split; { rename_i t₂ _; exact ⟨t₂, rfl⟩ }
  split; { rename_i t₃ _; exact ⟨t₃, rfl⟩ }
  · rename_i heq₃; exfalso
    rcases hhas with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, hfa, e, he, v, C, hv, hex⟩
    · have hf := List.findSome?_eq_none_iff.mp ‹_› (x, LocalSlot.live v) ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
      have hs := ed_findLoanShrInVal_complete ℓ v ⟨C, snap, hex⟩
      dsimp only at hf; rw [hx] at hf; simp [Option.map_eq_none_iff] at hf; rw [hf] at hs; cases hs
    · have hf := List.findSome?_eq_none_iff.mp ‹_› (u, v) ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
      have hs := ed_findLoanShrInVal_complete ℓ v ⟨C, snap, hex⟩
      dsimp only at hf; rw [hu] at hf; simp [Option.map_eq_none_iff] at hf; rw [hf] at hs; cases hs
    · have hf := List.findSome?_eq_none_iff.mp heq₃ B hB
      rw [hfa] at hf; simp only [Option.map_eq_none_iff] at hf
      obtain ⟨C_f, hC_f⟩ := Option.isSome_iff_exists.mp (ed_findLoanShrInVal_complete ℓ v ⟨C, snap, hex⟩)
      generalize B.entries = es at he hf
      revert hf; generalize (0 : Nat) = idx₀; intro hf
      induction es generalizing idx₀ with
      | nil => cases he
      | cons e' rest ih =>
        conv at hf => lhs; whnf
        rcases List.mem_cons.mp he with rfl | htl
        · rw [hv, Option.bind_some, hC_f] at hf; cases hf
        · cases hev : e'.val? with
          | none => simp only [hev, Option.bind_none] at hf; exact ih htl (idx₀ + 1) hf
          | some v' =>
            simp only [hev, Option.bind_some] at hf
            cases hfv : findLoanShrInVal? ℓ v' with
            | none => simp only [hfv] at hf; exact ih htl (idx₀ + 1) hf
            | some _ => simp only [hfv] at hf; cases hf

private theorem ed_plug_containsSym {σ : SymId} :
    ∀ (C : SymValCtx) (w : SymVal), w.containsSym σ = true → (C.plug w).containsSym σ = true
  | .hole, _, h => h
  | .box C', w, h | .borrowMut _ C', w, h | .loanShr _ C', w, h => by
    simpa [SymValCtx.plug, SymVal.containsSym] using ed_plug_containsSym C' w h
  | .tuple _ C' _, w, h | .variant _ _ _ _ C' _, w, h
  | .array _ _ C' _, w, h | .slice _ _ C' _, w, h => by
    simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨C'.plug w, by simp, ed_plug_containsSym C' w h⟩

private theorem ed_target_read?_orig_and_not_outSyms {aid : AbsId} {Ω Ω_mid : SymState}
    {outSyms : List (LLBC.Loan × SymId × SymTy)} {projLinks : List (AbsId × SymId × List RegionVar)}
    {es : List AbsProjEntry}
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) es outSyms projLinks Ω_mid)
    {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hr : t.read? (Ω_mid.removeParentAll aid) = some (.loanShr ℓ snap)) :
    ∀ σ, snap.containsSym σ = true → σ ∈ Ω.allSyms ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ := by
  let Ω_fin := Ω_mid.removeParentAll aid
  change t.read? Ω_fin = some (.loanShr ℓ snap) at hr
  have hloc_eq : Ω_fin.locals = Ω.locals := (ed_release_locals_staticLoans_eq hrel).1
  obtain ⟨_, _, han, _, _⟩ := ed_release_entries_rel hrel
  have habs_sub := ed_release_abs_entries_sub hrel
  have hdisj := ed_release_outSyms_disj_fin_abs hrel
  intro σ hcon
  have hcon_ls : (SymVal.loanShr ℓ snap).containsSym σ = true := by simp [SymVal.containsSym, hcon]
  cases t with
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
  | symHole h_l =>
    cases h_l with
    | localHole x C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hx : Ω_fin.getLocal? x <;> simp [hx] at hr
      rename_i s; cases s <;> simp at hr
      rename_i vx
      have hx0 : Ω.getLocal? x = some (.live vx) := by simpa [Ω_fin, SymState.getLocal?, hloc_eq] using hx
      rw [SymValCtx.extract?_eq_some_iff] at hr
      have hcv : vx.containsSym σ = true := hr ▸ ed_plug_containsSym C (.loanShr ℓ snap) hcon_ls
      exact ⟨(mem_allSyms_iff_containsSym Ω σ).mpr (Or.inl ⟨x, vx, hx0, hcv⟩),
        ed_release_outSyms_disj_local hrel (by simpa [SymState.removeAbs, SymState.getLocal?] using hx0) hcv⟩
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω_fin.getAnon? u <;> simp [hu] at hr
      rename_i vu
      have hu_mid : Ω_mid.getAnon? u = some vu := by simpa [Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu
      rcases han u vu hu_mid with hu0 | ⟨ℓ', ty', _, rfl⟩ | ⟨ℓ', σ', ty', _, rfl⟩
      · have hu0' : Ω.getAnon? u = some vu := by simpa [SymState.removeAbs, SymState.getAnon?] using hu0
        rw [SymValCtx.extract?_eq_some_iff] at hr
        have hcv : vu.containsSym σ = true := hr ▸ ed_plug_containsSym C (.loanShr ℓ snap) hcon_ls
        exact ⟨(mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inl ⟨u, vu, hu0', hcv⟩)),
          ed_release_outSyms_disj_anon hrel hu0 hcv⟩
      · cases C <;> simp [SymValCtx.extract?] at hr
      · cases C with
        | hole => simp [SymValCtx.extract?] at hr
        | borrowMut _ C' =>
          simp only [SymValCtx.extract?] at hr; split at hr <;> try cases hr
          dsimp only [SymVal.mkSym] at hr; split at hr <;> cases C' <;> simp [SymValCtx.extract?] at hr
        | _ => simp [SymValCtx.extract?] at hr
  | absHole bid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω_fin.findAbs? bid <;> simp only [hfa] at hr <;> try contradiction
    rename_i B; cases he : B.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr
    rcases hr with ⟨v, hv, hex⟩
    have hB_fin : B ∈ Ω_fin.abs := dagEnd_findAbs?_mem hfa
    have he_fin : e ∈ B.entries := List.mem_of_getElem? he
    simp only [Ω_fin, SymState.removeParentAll, List.mem_map] at hB_fin
    rcases hB_fin with ⟨Bm, hBm, rfl⟩
    have he_m : e ∈ Bm.entries := by simpa [RegionAbs.removeParent] using he_fin
    obtain ⟨B₀, hB₀, _, hsub_m⟩ := habs_sub Bm hBm
    have he_B₀ : e ∈ B₀.entries := by
      rcases hsub_m e he_m with h_in | ⟨_, _, _, _, _, _, rfl⟩
      · exact h_in
      · simp [AbsProjEntry.val?] at hv
    have hcv : v.containsSym σ = true := by
      rw [SymValCtx.extract?_eq_some_iff.mp hex]; exact ed_plug_containsSym C (.loanShr ℓ snap) hcon_ls
    have hce : e.containsSym σ = true := by
      cases e <;> simp only [AbsProjEntry.val?, Option.some.injEq] at hv <;> try contradiction
      all_goals (subst hv; simpa [AbsProjEntry.containsSym, SymVal.containsSym] using hcv)
    refine ⟨(mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inr ⟨B₀, (List.mem_filter.mp hB₀).1,
        List.any_eq_true.mpr ⟨e, he_B₀, hce⟩⟩)), fun p hp heq => ?_⟩
    subst heq; have hf := (hdisj Bm hBm e he_m p hp).2.1 (by simp [hv]); rw [hce] at hf; cases hf

theorem ed_findLoanShr_pres {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hwf : PartialStateWF krate Ω) (hwf_fin : PartialStateWF krate (Ω_mid.removeParentAll aid))
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hread : t.read? Ω = some (.loanShr ℓ snap)) :
    ∃ t' : SymReadTarget,
      findLoanShr? (Ω_mid.removeParentAll aid) ℓ = some t' ∧ t'.isHoleTarget = true ∧
      t'.read? (Ω_mid.removeParentAll aid) = some (.loanShr ℓ snap) ∧
      (∀ σ, snap.containsSym σ = true → σ ∈ Ω.allSyms ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ) := by
  let Ω_fin := Ω_mid.removeParentAll aid
  have hA_mem := dagEnd_findAbs?_mem hA
  have hnl : ∀ e ∈ A.entries, e.isActiveLoan = false :=
    (RegionAbs.hasNoLoans_iff A).mp ((RegionAbs.canEndNow_iff A).mp hcanEnd).2.1
  have hclean_es : ∀ ℓ₀ v₀, .borrowMut ℓ₀ v₀ ∈ A.entries → v₀.hasLoans = false ∧ v₀.hasBorrows = false := by
    suffices h : ∀ {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
        {os : List (LLBC.Loan × SymId × SymTy)} {pls : List (AbsId × SymId × List RegionVar)},
        ReleaseAbsEntriesSyms true aid Ω₀ es os pls Ω₁ →
        ∀ ℓ₀ v₀, .borrowMut ℓ₀ v₀ ∈ es → v₀.hasLoans = false ∧ v₀.hasBorrows = false from
      h hrel
    intro Ω₀ Ω₁ es os pls hr ℓ₀ v₀ hm
    induction hr with
    | nil _ => cases hm
    | borrowShr _ _ ih => rcases List.mem_cons.mp hm with hc | htl; cases hc; exact ih htl
    | borrowMut _ hcl _ _ _ _ _ _ ih => rcases List.mem_cons.mp hm with hc | htl; cases hc; exact hcl; exact ih htl
    | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih =>
      rcases List.mem_cons.mp hm with hc | htl; cases hc; exact ih htl
  obtain ⟨_, hfwd, _, hloc, _⟩ := ed_release_entries_rel hrel
  have ⟨hloc_eq, _⟩ := ed_release_locals_staticLoans_eq hrel
  have hhas :
      (∃ x v C, Ω_fin.getLocal? x = some (.live v) ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap)) ∨
      (∃ u v C, Ω_fin.getAnon? u = some v ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap)) ∨
      (∃ B ∈ Ω_fin.abs, Ω_fin.findAbs? B.id = some B ∧
        ∃ e ∈ B.entries, ∃ v C, e.val? = some v ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap)) := by
    cases t with
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
    | symHole h =>
      cases h with
      | localHole x C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hread
        cases hx : Ω.getLocal? x <;> simp only [hx] at hread <;> try contradiction
        rename_i s; cases s <;> simp only at hread <;> try contradiction
        rename_i v; exact Or.inl ⟨x, v, C, by
          simpa [Ω_fin, SymState.removeParentAll, SymState.getLocal?] using
            (hloc x (.live v)).mpr (by simpa [SymState.removeAbs, SymState.getLocal?] using hx), hread⟩
      | anonHole u C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hread
        cases hu : Ω.getAnon? u <;> simp only [hu] at hread <;> try contradiction
        rename_i v; exact Or.inr (Or.inl ⟨u, v, C, by
          simpa [Ω_fin, SymState.removeParentAll, SymState.getAnon?] using
            endAbsDag_release_anon_mono hrel (by simpa [SymState.removeAbs, SymState.getAnon?] using hu), hread⟩)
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
          have hcl := (hclean_es ℓ' v_b he_mem).1
          have hc_ls := ed_containsLoanShr_of_extract C (.borrowMut ℓ' v_b) snap hex
          rw [ed_containsLoanShr_false_of_hasLoans_false (by simp [SymVal.hasLoans, hcl]) ℓ] at hc_ls
          cases hc_ls
        | _ => simp [AbsProjEntry.val?] at hv
      have hA₀_rem : A₀ ∈ (Ω.removeAbs aid).abs := List.mem_filter.mpr ⟨hA₀_mem, bne_iff_ne.mpr hne_aid⟩
      obtain ⟨Bm, hBm, _, _, _, _, _, hb, hs, _⟩ := hfwd A₀ hA₀_rem
      let B := Bm.removeParent aid
      have hB : B ∈ Ω_fin.abs := List.mem_map_of_mem hBm
      have hfind_B : Ω_fin.findAbs? B.id = some B := by
        have hnd' := hwf_fin.allUniqueAbs
        dsimp only [SymState.findAbs?]; generalize hxs : Ω_fin.abs = xs
        have hB' : B ∈ xs := hxs ▸ hB; have hnd_xs : (xs.map RegionAbs.id).Nodup := hxs ▸ hnd'
        clear hxs hnd' hB
        induction xs with | nil => cases hB' | cons X Xs ih =>
          rw [List.map_cons, List.nodup_cons] at hnd_xs; rw [List.find?_cons]
          rcases List.mem_cons.mp hB' with rfl | htl
          · simp
          · have hne : (X.id == B.id) = false := beq_false_of_ne fun h => hnd_xs.1 (h ▸ List.mem_map_of_mem htl)
            simp [hne, ih htl hnd_xs.2]
      refine Or.inr (Or.inr ⟨B, hB, hfind_B, e, ?_, v, C, hv, hex⟩)
      cases e with
      | loanShr ℓ₁ snap₁ => exact hs ℓ₁ snap₁ he_mem
      | borrowMut ℓ₁ v₁ => exact hb ℓ₁ v₁ he_mem
      | _ => simp [AbsProjEntry.val?] at hv
  obtain ⟨t', ht'⟩ := ed_findLoanShr?_isSome_of_has hhas
  have hsound := findLoanShr?_sound ht'
  have hstatic_none := ed_getStaticLoan_none_of_has hwf_fin.uniqueLoanDefs hhas
  rcases hsound with ⟨ht'_hole, snap', hr'_snap⟩ | ⟨_, hst', _⟩
  · change findLoanShr? Ω_fin ℓ = some t' at ht'
    change t'.read? Ω_fin = some (.loanShr ℓ snap') at hr'_snap
    have hsnap_eq : snap' = snap := by
      rcases hhas with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, _, hfa, e, he, v, C, hv, hex⟩
      · exact ed_read?_unique_loanShr_snap hwf_fin.uniqueLoanDefs ht'_hole hr'_snap
          (t₂ := .symHole (.localHole x C)) rfl (by dsimp only [SymReadTarget.read?, SymHole.read?]; rw [hx]; exact hex)
      · exact ed_read?_unique_loanShr_snap hwf_fin.uniqueLoanDefs ht'_hole hr'_snap
          (t₂ := .symHole (.anonHole u C)) rfl (by dsimp only [SymReadTarget.read?, SymHole.read?]; rw [hu]; exact hex)
      · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
        exact ed_read?_unique_loanShr_snap hwf_fin.uniqueLoanDefs ht'_hole hr'_snap
          (t₂ := .absHole B.id k C) rfl (by dsimp only [SymReadTarget.read?]; rw [hfa]; dsimp only; rw [hk]; simp only [hv, Option.bind_some, hex])
    subst hsnap_eq
    exact ⟨t', ht', ht'_hole, hr'_snap, ed_target_read?_orig_and_not_outSyms hrel ht'_hole hr'_snap⟩
  · rw [hst'] at hstatic_none; cases hstatic_none

theorem ed_hole_read?_fin_orig {allowNested : Bool} {aid : AbsId}
    {Ω Ω_mid : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid (Ω.removeAbs aid) es outSyms projLinks Ω_mid)
    {h_l : SymHole} {ℓ : LLBC.Loan} {snap : SymVal}
    (hr : h_l.read? (Ω_mid.removeParentAll aid) = some (.loanShr ℓ snap)) :
    h_l.read? Ω = some (.loanShr ℓ snap) ∧
    (∀ σ, snap.containsSym σ = true → σ ∈ Ω.allSyms ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ) := by
  have hloc_eq : (Ω_mid.removeParentAll aid).locals = Ω.locals :=
    (ed_release_locals_staticLoans_eq hrel).1
  obtain ⟨_, _, han, _, _⟩ := ed_release_entries_rel hrel
  have hcon_ls : ∀ σ, snap.containsSym σ = true → (SymVal.loanShr ℓ snap).containsSym σ = true :=
    fun σ h => by simp [SymVal.containsSym, h]
  cases h_l with
  | localHole x C =>
    simp only [SymHole.read?] at hr ⊢
    cases hx : (Ω_mid.removeParentAll aid).getLocal? x <;> simp [hx] at hr
    rename_i s; cases s <;> simp at hr
    rename_i vx
    have hx0 : Ω.getLocal? x = some (.live vx) := by
      simpa [SymState.getLocal?, hloc_eq] using hx
    refine ⟨by simp [hx0, hr], fun σ hcon => ?_⟩
    rw [SymValCtx.extract?_eq_some_iff] at hr
    have hcv := hr ▸ ed_plug_containsSym C (.loanShr ℓ snap) (hcon_ls σ hcon)
    exact ⟨(mem_allSyms_iff_containsSym Ω σ).mpr (Or.inl ⟨x, vx, hx0, hcv⟩),
      ed_release_outSyms_disj_local hrel (by simpa [SymState.removeAbs, SymState.getLocal?] using hx0) hcv⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hr ⊢
    cases hu : (Ω_mid.removeParentAll aid).getAnon? u <;> simp [hu] at hr
    rename_i vu
    have hu_mid : Ω_mid.getAnon? u = some vu := by simpa [SymState.removeParentAll, SymState.getAnon?] using hu
    rcases han u vu hu_mid with hu0 | ⟨ℓ', ty', _, rfl⟩ | ⟨ℓ', σ', ty', _, rfl⟩
    · have hu_orig : Ω.getAnon? u = some vu := by simpa [SymState.removeAbs, SymState.getAnon?] using hu0
      refine ⟨by simp [hu_orig, hr], fun σ hcon => ?_⟩
      rw [SymValCtx.extract?_eq_some_iff] at hr
      have hcv := hr ▸ ed_plug_containsSym C (.loanShr ℓ snap) (hcon_ls σ hcon)
      exact ⟨(mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inl ⟨u, vu, hu_orig, hcv⟩)),
        ed_release_outSyms_disj_anon hrel hu0 hcv⟩
    · cases C <;> simp [SymValCtx.extract?] at hr
    · cases C with
      | hole => simp [SymValCtx.extract?] at hr
      | borrowMut _ C' =>
        simp only [SymValCtx.extract?] at hr; split at hr <;> try cases hr
        dsimp only [SymVal.mkSym] at hr
        split at hr <;> cases C' <;> simp [SymValCtx.extract?] at hr
      | _ => simp [SymValCtx.extract?] at hr

theorem ed_evalSymVal_gen {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {clean : SymId → Prop} {Γ₀ Γ' : SymValEnv ctx}
    (hfind_hole : ∀ ℓ (t : SymReadTarget) snap, t.isHoleTarget = true →
      t.read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t' : SymReadTarget, findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω₂ = some (.loanShr ℓ snap) ∧ (∀ σ, snap.containsSym σ = true → clean σ))
    (hstat_eq : ∀ ℓ ty_s, (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) →
      Ω₁.getStaticLoan? ℓ = some ty_s → Ω₂.getStaticLoan? ℓ = some ty_s)
    (hpres : ∀ σ τ, clean σ → Γ' σ τ = Γ₀ σ τ) (hpres_stat : Γ'.stat = Γ₀.stat) :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₀ v τ a →
      (∀ σ, v.containsSym σ = true → clean σ) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ' v τ a := by
  intro v τ a h
  refine EvalSymVal.rec
    (motive_1 := fun v τ a _ => (∀ σ, v.containsSym σ = true → clean σ) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ' v τ a)
    (motive_2 := fun vs el as' _ => (∀ e ∈ vs, ∀ σ, e.containsSym σ = true → clean σ) →
      EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ Γ' vs el as')
    (motive_3 := fun vs τs tup _ => (∀ v ∈ vs, ∀ σ, v.containsSym σ = true → clean σ) →
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ Γ' vs τs tup)
    (fun b _ => .bool b) (fun uty n u hu _ => .uint uty n u hu)
    (fun ity n i hi _ => .sint ity n i hi) (fun c _ => .char c)
    (fun hfp heq _ => .fnDef hfp heq) (fun hty heq _ => .boxDerefPtr hty heq)
    (fun hget heqTy heq hσ => .sym ((hpres _ _ (hσ _ (by simp [SymVal.containsSym]))).trans hget) heqTy heq)
    (fun hget heqTy heq hσ => .symB ((hpres _ _ (hσ _ (by simp [SymVal.containsSym]))).trans hget) heqTy heq)
    (fun hget heqTy heq hσ => .symSliceAsArray ((hpres _ _ (hσ _ (by simp [SymVal.containsSym]))).trans hget) heqTy heq)
    (fun hget heqTy heq hσ => .symBSliceAsArray ((hpres _ _ (hσ _ (by simp [SymVal.containsSym]))).trans hget) heqTy heq)
    (fun _ ih hσ => .box (ih (fun σ hs => hσ σ (by simpa [SymVal.containsSym] using hs))))
    (fun _ ih hσ => .borrowMut (ih (fun σ hs => hσ σ (by simpa [SymVal.containsSym] using hs))))
    (fun _ ht hr _ ih _ =>
      have ⟨t', hf', ht', hr', hfr_sn⟩ := hfind_hole _ _ _ ht hr
      .borrowShrLocal hf' ht' hr' (ih hfr_sn))
    (fun _ ht hr _ ih _ =>
      have ⟨t', hf', ht', hr', hfr_sn⟩ := hfind_hole _ _ _ ht hr
      .borrowRes hf' ht' hr' (ih hfr_sn))
    (fun hs hl hty heq _ => .borrowShrStatic hs hl hty heq)
    (fun hst hnot hget hty heq _ => .borrowShrDynStatic (hstat_eq _ _ hnot hst) hnot (hpres_stat ▸ hget) hty heq)
    (fun _ ih hσ => .loanShr (ih (fun σ hs => hσ σ (by simp [SymVal.containsSym, hs]))))
    (fun hty hlen _ ih hσ => .array hty hlen (ih (fun e he σ hs => hσ σ (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨e, he, hs⟩))))
    (fun hty _ ih hσ => .slice hty (ih (fun e he σ hs => hσ σ (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨e, he, hs⟩))))
    (fun hty _ ih hσ => .arrayAsSlice hty (ih (fun e he σ hs => hσ σ (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨e, he, hs⟩))))
    (fun hty hlen _ ih hσ => .sliceAsArray hty hlen (ih (fun e he σ hs => hσ σ (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨e, he, hs⟩))))
    (fun _ heq ha ih hσ => .tuple (ih (fun e he σ hs => hσ σ (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨e, he, hs⟩))) heq ha)
    (fun _ heq ih hσ => .pattern (ih hσ) heq)
    (fun hfl _ hpk ih hσ => .structAdt hfl (ih (fun e he σ hs => hσ σ (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨e, he, hs⟩))) hpk)
    (fun hfl _ hpk ih hσ => .enumAdt hfl (ih (fun e he σ hs => hσ σ (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨e, he, hs⟩))) hpk)
    (fun elemTy _ => .nil elemTy)
    (fun _ _ ih1 ih2 hσ => .cons (ih1 (hσ _ (.head _))) (ih2 (fun g hg => hσ g (.tail _ hg))))
    (fun _ => .nil)
    (fun _ ih hσ => .single (ih (hσ _ (.head _))))
    (fun _ _ ih1 ih2 hσ => .cons (ih1 (hσ _ (.head _))) (ih2 (fun g hg => hσ g (.tail _ hg)))) h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ed_findLoanShr?_hole_congr_same {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons) (habs : Ω₁.abs = Ω₂.abs)
    {ℓ : LLBC.Loan} {t : SymReadTarget}
    (ht : t.isHoleTarget = true) (hf : findLoanShr? Ω₁ ℓ = some t) :
    findLoanShr? Ω₂ ℓ = some t := by
  have hgetL : ∀ x, Ω₁.getLocal? x = Ω₂.getLocal? x := fun x => by simp [SymState.getLocal?, hloc]
  have hgetA : ∀ u, Ω₁.getAnon? u = Ω₂.getAnon? u := fun u => by simp [SymState.getAnon?, han]
  have hfindB : ∀ aid, Ω₁.findAbs? aid = Ω₂.findAbs? aid := fun aid => by simp [SymState.findAbs?, habs]
  dsimp only [findLoanShr?] at hf ⊢
  simp only [hloc, han, habs, hgetL, hgetA, hfindB] at hf ⊢
  split at hf
  · exact hf
  · split at hf
    · exact hf
    · split at hf
      · exact hf
      · cases hst : Ω₁.getStaticLoan? ℓ <;> simp [hst] at hf; subst t; cases ht

theorem ed_evalSymVal_release_mono {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)} {Γ₀ Γ' : SymValEnv ctx}
    {clean : SymId → Prop}
    (hwf : PartialStateWF krate Ω) (hwf_fin : PartialStateWF krate (Ω_mid.removeParentAll aid))
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hfind_sub : ∀ σ, σ ∈ Ω.allSyms → (∀ p ∈ outSyms, p.2.1 ≠ σ) → clean σ)
    (hpres : ∀ σ τ, clean σ → Γ' σ τ = Γ₀ σ τ)
    (hpres_stat : Γ'.stat = Γ₀.stat)
    {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (hev : EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ₀ v τ a)
    (hfr : ∀ σ, v.containsSym σ = true → clean σ) :
    EvalSymVal krate opaqueAdts ctx sglobSig (Ω_mid.removeParentAll aid) Γ' v τ a :=
  ed_evalSymVal_gen
    (fun _ t _ ht hr => by
      obtain ⟨t', hf', ht', hr', hfr_sn⟩ := ed_findLoanShr_pres hwf hwf_fin hA hcanEnd hrel ht hr
      exact ⟨t', hf', ht', hr', fun σ hσ => hfind_sub σ (hfr_sn σ hσ).1 (hfr_sn σ hσ).2⟩)
    (fun _ _ _ h => by
      have ⟨_, hst_eq⟩ := ed_release_locals_staticLoans_eq hrel
      dsimp only [SymState.getStaticLoan?, SymState.removeParentAll] at h ⊢
      rw [hst_eq]; exact h)
    hpres hpres_stat hev hfr

theorem ed_evalSymVal_release_mono_withGhost {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)} {Γ₀ Γ' : SymValEnv ctx}
    {clean : SymId → Prop} (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (hwf : PartialStateWF krate Ω) (hwf_fin : PartialStateWF krate (Ω_mid.removeParentAll aid))
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hfind_sub : ∀ σ, σ ∈ Ω.allSyms → (∀ p ∈ outSyms, p.2.1 ≠ σ) → clean σ)
    (hpres : ∀ σ τ, clean σ → Γ' σ τ = Γ₀ σ τ)
    (hpres_stat : Γ'.stat = Γ₀.stat)
    {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (hev : EvalSymVal krate opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) Γ₀ v τ a)
    (hfr : ∀ σ, v.containsSym σ = true → clean σ) :
    EvalSymVal krate opaqueAdts ctx sglobSig
      ((Ω_mid.removeParentAll aid).withGhostStaticLoans extShrLoans) Γ' v τ a :=
  ed_evalSymVal_gen
    (fun ℓ t snap ht hr => by
      have hr0 : t.read? Ω = some (.loanShr ℓ snap) :=
        (SymState.withGhostStaticLoans_readTarget_read? Ω extShrLoans ht).symm.trans hr
      obtain ⟨t', hf', ht', hr', hfr_sn⟩ := ed_findLoanShr_pres hwf hwf_fin hA hcanEnd hrel ht hr0
      exact ⟨t',
        (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff _ extShrLoans ℓ ht').mpr hf',
        ht',
        (SymState.withGhostStaticLoans_readTarget_read? _ extShrLoans ht').trans hr',
        fun σ hσ => hfind_sub σ (hfr_sn σ hσ).1 (hfr_sn σ hσ).2⟩)
    (fun ℓ ty_s _ h => by
      have ⟨_, hst_eq⟩ := ed_release_locals_staticLoans_eq hrel
      have hst_fin : (Ω_mid.removeParentAll aid).staticLoans = Ω.staticLoans := hst_eq
      dsimp only [SymState.getStaticLoan?, SymState.withGhostStaticLoans] at h ⊢
      rw [hst_fin]; exact h)
    hpres hpres_stat hev hfr

private theorem ed_evalSymVal_cast_ty {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValEnv ctx} {v : SymVal}
    {τ₁ τ₂ : SymTy} (h : τ₁ = τ₂) {a : ctx.carrier τ₂}
    (hev : EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ v τ₂ a) :
    EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ v τ₁ (cast (congrArg ctx.carrier h).symm a) := by
  subst h; exact hev

theorem ed_containsSym_of_symValContainsSymTy {σ : SymId} {τ' : SymTy} :
    ∀ {v : SymVal}, symValContainsSymTy σ τ' v → v.containsSym σ = true
  | _, .sym => by simp [SymVal.containsSym]
  | _, .box h | _, .borrowMut h | _, .loanShr h => by
    simpa [SymVal.containsSym] using ed_containsSym_of_symValContainsSymTy h
  | _, .tuple hm h | _, .variant hm h | _, .array hm h | _, .slice hm h => by
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, ed_containsSym_of_symValContainsSymTy h⟩

theorem ed_containsSym_of_symValContainsSymBTy {σ : SymId} {τ' : SymTy} :
    ∀ {v : SymVal}, symValContainsSymBTy σ τ' v → v.containsSym σ = true
  | _, .symB => by simp [SymVal.containsSym]
  | _, .box h | _, .borrowMut h | _, .loanShr h => by
    simpa [SymVal.containsSym] using ed_containsSym_of_symValContainsSymBTy h
  | _, .tuple hm h | _, .variant hm h | _, .array hm h | _, .slice hm h => by
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, ed_containsSym_of_symValContainsSymBTy h⟩

private theorem ed_symBInnerCoherent_release_mono_withGhost {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)} {vals₀ vals' : SymValEnv ctx}
    (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (hwf : PartialStateWF krate Ω) (hwf_fin : PartialStateWF krate (Ω_mid.removeParentAll aid))
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hpres_orig : ∀ σ τ₀, σ ∈ Ω.allSyms → (∀ p ∈ outSyms, p.2.1 ≠ σ) → vals' σ τ₀ = vals₀ σ τ₀)
    (hpres_stat : vals'.stat = vals₀.stat) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      (∀ σ τ₀, snap.containsPlainSym σ = true → vals' σ τ₀ = vals₀ σ τ₀) →
      SymBInnerCoherent opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals₀ snap v_sym τ →
      SymBInnerCoherent opaqueAdts ctx sglobSig
        ((Ω_mid.removeParentAll aid).withGhostStaticLoans extShrLoans) vals' snap v_sym τ := by
  have hlist :
      ∀ (xs : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ x ∈ xs, ∀ w t,
          (∀ σ τ₀, x.containsPlainSym σ = true → vals' σ τ₀ = vals₀ σ τ₀) →
          SymBInnerCoherent opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals₀ x w t →
          SymBInnerCoherent opaqueAdts ctx sglobSig ((Ω_mid.removeParentAll aid).withGhostStaticLoans extShrLoans) vals' x w t) →
        (∀ x ∈ xs, ∀ σ τ₀, x.containsPlainSym σ = true → vals' σ τ₀ = vals₀ σ τ₀) →
        SymBInnerCoherentList opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals₀ xs fs τs →
        SymBInnerCoherentList opaqueAdts ctx sglobSig ((Ω_mid.removeParentAll aid).withGhostStaticLoans extShrLoans) vals' xs fs τs := by
    intro xs; induction xs with
    | nil => intro fs τs _ _ _; rw [SymBInnerCoherentList.eq_def]; cases fs <;> cases τs <;> trivial
    | cons x xs ihx =>
      intro fs τs hrec hxs h; rw [SymBInnerCoherentList.eq_def] at h ⊢
      cases fs with
      | nil => trivial
      | cons f fs' =>
        cases τs with
        | nil => trivial
        | cons t τs' =>
          exact ⟨hrec x (.head _) f t (hxs x (.head _)) h.1,
            ihx fs' τs' (fun z hz => hrec z (.tail _ hz)) (fun z hz => hxs z (.tail _ hz)) h.2⟩
  intro snap; induction snap using SymBInnerSnap.ind with
  | none => intro _ _ _; rw [SymBInnerCoherent.eq_def, SymBInnerCoherent.eq_def]; exact id
  | shr v_in _ sub _ _ _ ih =>
    intro _ τ hpres
    rw [SymBInnerCoherent.eq_def, SymBInnerCoherent.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | ref _ innerTy rk => cases rk with
      | Mut => exact id
      | Shared =>
        intro ⟨⟨a_in, hev⟩, hsub⟩
        have hev' := ed_evalSymVal_release_mono_withGhost extShrLoans hwf hwf_fin hA hcanEnd hrel
          (clean := fun σ₀ => (σ₀ ∈ Ω.allSyms ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ₀) ∨ v_in.containsSym σ₀ = true)
          (fun _ h1 h2 => Or.inl ⟨h1, h2⟩)
          (fun σ₀ τ₀ hc₀ => hc₀.elim (fun h => hpres_orig σ₀ τ₀ h.1 h.2)
            (fun hc => hpres σ₀ τ₀ (by rw [SymBInnerSnap.containsPlainSym.eq_def]; simp [hc])))
          hpres_stat hev fun _ hc => Or.inr hc
        exact ⟨⟨a_in, hev'⟩, ih v_in innerTy (fun σ₀ τ₀ hc =>
          hpres σ₀ τ₀ (by rw [SymBInnerSnap.containsPlainSym.eq_def]; simp [hc])) hsub⟩
    | _ => exact id
  | fields ss ih =>
    intro v_sym τ hpres
    have hss : ∀ s ∈ ss, ∀ σ₀ τ₀, s.containsPlainSym σ₀ = true → vals' σ₀ τ₀ = vals₀ σ₀ τ₀ :=
      fun s hs σ₀ τ₀ hc => hpres σ₀ τ₀ (by
        rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_true]; exact ⟨⟨s, hs⟩, List.mem_attach _ _, hc⟩)
    rw [SymBInnerCoherent.eq_def, SymBInnerCoherent.eq_def]; dsimp only
    cases v_sym with
    | box inner =>
      cases ovsStripPatternsCore τ with
      | box innerTy =>
        dsimp only; cases ss with
        | nil => exact id
        | cons s r => cases r with | nil => exact ih s (.head _) inner innerTy (hss s (.head _)) | cons _ _ => exact id
      | _ => exact id
    | borrowMut _ inner =>
      cases ovsStripPatternsCore τ with
      | ref _ innerTy rk =>
        cases rk with
        | Shared => exact id
        | Mut =>
          dsimp only; cases ss with
          | nil => exact id
          | cons s r => cases r with | nil => exact ih s (.head _) inner innerTy (hss s (.head _)) | cons _ _ => exact id
      | _ => exact id
    | tuple fs =>
      cases ovsStripPatternsCore τ with
      | tuple τs => dsimp only; split; { exact hlist ss fs τs ih hss }; exact id
      | adt id' rs ts cs trs =>
        dsimp only; cases structFieldSymTys? krate id' rs ts cs trs with
        | none => exact id
        | some fTys => dsimp only; split; { exact hlist ss fs fTys ih hss }; exact id
      | _ => exact id
    | variant tyId vid disc fs =>
      cases ovsStripPatternsCore τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => exact id
          | some vTys => dsimp only; split; { exact hlist ss fs vTys ih hss }; exact id
        · exact id
      | _ => exact id
    | array _ es =>
      cases ovsStripPatternsCore τ with
      | array elemTy' _ => dsimp only; split; { exact hlist ss es _ ih hss }; exact id
      | _ => exact id
    | slice _ es =>
      cases ovsStripPatternsCore τ with
      | slice elemTy' | array elemTy' _ => dsimp only; split; { exact hlist ss es _ ih hss }; exact id
      | _ => exact id
    | _ => exact id

theorem ed_symBInnerContainsSymTy_iff_containsPlainSymTy {σ : SymId} {τ₀ : SymTy} :
    ∀ {s : SymBInnerSnap}, SymBInnerContainsSymTy σ τ₀ s ↔ s.ContainsPlainSymTy σ τ₀ :=
  fun {_} => Iff.rfl

/-- Preserve Phase-2 10-field `SymEnvCoherence` across `endAbsDag`. -/
theorem endAbsDag_symEnvCoherence
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω Ω_mid : SymState} {env_exec env' : SymExecEnv sc.ctx}
    {Γ Γ_fin : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {Γ' vals_symB vals_symB' : SymValEnv sc.ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hwf : PartialStateWF krate Ω) (hwf_fin : PartialStateWF krate (Ω_mid.removeParentAll aid))
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (hvals : env'.vals = Γ')
    (hpres_vals : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = env_exec.vals σ τ)
    (hvals_stat : Γ'.stat = env_exec.vals.stat)
    (hΓ_off : ∀ σ, σ ∈ Ω.allSyms → (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ_fin.get? σ = Γ.get? σ)
    (hΓ_out_flat : ∀ os ∈ outSyms, os.2.2.hasBorrows = false →
      ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? os.2.2 = some H)
        (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier os.2.2),
        Γ' os.2.1 os.2.2 = some a_l1 ∧ Γ_fin.Binds os.2.1 H a_hi ∧ sc.bridge.rel os.2.2 H hres a_l1 a_hi)
    (hΓ_symB_off : ∀ σ, (∀ p ∈ outSyms, p.2.2.hasBorrows = true → p.2.1 ≠ σ) → Γ_symB'.get? σ = Γ_symB.get? σ)
    (hvalsB_stat : vals_symB'.stat = vals_symB.stat)
    (hvalsB_orig : ∀ σ τ, σ ∈ Ω.allSyms → (∀ p ∈ outSyms, p.2.1 ≠ σ) → vals_symB' σ τ = vals_symB σ τ)
    (hvalsB_symB_leaf : ∀ σ_b e, Ω.containsSymB σ_b → Γ_symB.get? σ_b = some e →
      (∀ σ τ, (e.valSym.containsSym σ = true ∨ e.inner.containsPlainSym σ = true) → vals_symB' σ τ = vals_symB σ τ) ∧
      (∀ s τ₀, (symValContainsSymTy s τ₀ e.valSym ∨ SymBInnerContainsSymTy s τ₀ e.inner) → Γ_fin.get? s = Γ.get? s))
    (hΓ_symB_nested : ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
      ∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier os.2.2),
        Γ_symB'.get? os.2.1 = some e ∧ e.origTy = os.2.2 ∧
        SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig
          ((Ω_mid.removeParentAll aid).withGhostStaticLoans extShrLoans) vals_symB' e.inner e.valSym os.2.2 ∧
        Γ' os.2.1 os.2.2 = some a_l1 ∧
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
          ((Ω_mid.removeParentAll aid).withGhostStaticLoans extShrLoans) vals_symB' e.valSym os.2.2 a_l1 ∧
        (∀ s τ₀, (symValContainsSymTy s τ₀ e.valSym ∨ SymBInnerContainsSymTy s τ₀ e.inner) →
          SymBindingCoherent sc.env sc.ctx sc.bridge Γ_fin vals_symB' s τ₀)) :
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      (Ω_mid.removeParentAll aid) Γ_fin Γ_symB' S L env' vals_symB' extShrLoans := by
  let Ω_fin := Ω_mid.removeParentAll aid
  have hA_mem := dagEnd_findAbs?_mem hA
  have hcan := (RegionAbs.canEndNow_iff A).mp hcanEnd
  have hnl : ∀ e ∈ A.entries, e.isActiveLoan = false := (RegionAbs.hasNoLoans_iff A).mp hcan.2.1
  obtain ⟨hbwd, _, han, hloc, hst⟩ := ed_release_entries_rel hrel
  have habs_sub := ed_release_abs_entries_sub hrel
  have hdisj_fin := ed_release_outSyms_disj_fin_abs hrel
  have ⟨hloc_eq, hst_eq⟩ := ed_release_locals_staticLoans_eq hrel
  dsimp only [SymState.removeAbs] at hloc_eq hst_eq
  have hloc_fin : Ω_fin.locals = Ω.locals := hloc_eq
  have hst_fin : Ω_fin.staticLoans = Ω.staticLoans := hst_eq
  have hpres_Γ_binds : ∀ σ H a_hi, (σ ∈ Ω.allSyms ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ) →
      Γ.Binds σ H a_hi → Γ_fin.Binds σ H a_hi := fun σ H a_hi hs ⟨b, hb, hH, hv⟩ =>
    ⟨b, (hΓ_off σ hs.1 hs.2).trans hb, hH, hv⟩
  have hpres_vals_orig : ∀ σ τ, (σ ∈ Ω.allSyms ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ) →
      Γ' σ τ = env_exec.vals σ τ := fun σ τ hs => hpres_vals σ τ hs.2
  have hsymB_orig : ∀ σ, Ω_fin.containsSymB σ →
      (Ω.containsSymB σ ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ) ∨
      ∃ os ∈ outSyms, os.2.2.hasBorrows = true ∧ os.2.1 = σ := fun σ hc => by
    rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hBc⟩
    · have hx0 : Ω.getLocal? x = some (.live v) := by
        simpa [Ω_fin, SymState.removeParentAll, SymState.getLocal?, hloc_eq] using hx
      exact Or.inl ⟨Or.inl ⟨x, v, hx0, hv⟩, ed_release_outSyms_disj_local hrel
        (by simpa [SymState.removeAbs, SymState.getLocal?] using hx0) (os_val_containsSym_of_containsSymB v hv)⟩
    · have hu_mid : Ω_mid.getAnon? u = some v := by simpa [Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu
      rcases han u v hu_mid with hu0 | ⟨ℓ', ty', _, rfl⟩ | ⟨ℓ₀, σ₀, ty₀, hos, rfl⟩
      · exact Or.inl ⟨Or.inr (Or.inl ⟨u, v, by simpa [SymState.removeAbs, SymState.getAnon?] using hu0, hv⟩),
          ed_release_outSyms_disj_anon hrel hu0 (os_val_containsSym_of_containsSymB v hv)⟩
      · simp [SymVal.containsSymB] at hv
      · dsimp only [SymVal.mkSym] at hv
        by_cases htb : ty₀.hasBorrows = true
        · simp only [htb, ↓reduceIte, SymVal.containsSymB, beq_iff_eq] at hv
          exact Or.inr ⟨(ℓ₀, σ₀, ty₀), hos, htb, hv.symm⟩
        · simp [htb, SymVal.containsSymB] at hv
    · by_cases hex : ∃ os ∈ outSyms, os.2.2.hasBorrows = true ∧ os.2.1 = σ
      · exact Or.inr hex
      simp only [Ω_fin, SymState.removeParentAll, List.mem_map] at hB
      rcases hB with ⟨Bm, hBm, rfl⟩
      obtain ⟨Br, hBr, _, hsub_e⟩ := habs_sub Bm hBm
      rw [RegionAbs.containsSymB, List.any_eq_true] at hBc; rcases hBc with ⟨e, hm, hce⟩
      have he' : e ∈ Bm.entries := by simpa [RegionAbs.removeParent] using hm
      have hce_sym : e.containsSym σ = true := by
        cases e <;> simp only [AbsProjEntry.containsSymB, AbsProjEntry.containsSym] at hce ⊢
        all_goals first | exact hce | exact os_val_containsSym_of_containsSymB _ hce | cases hce | (split at hce <;> simp_all)
      rcases hsub_e e he' with h_in | ⟨ℓ₀, σ₀, ty, R_c, hos₀, htb, rfl⟩
      · refine Or.inl ⟨Or.inr (Or.inr ⟨Br, (List.mem_filter.mp hBr).1, List.any_eq_true.mpr ⟨e, h_in, hce⟩⟩),
          fun p hp heq => ?_⟩
        have hnb : p.2.2.hasBorrows = false := Bool.eq_false_iff.mpr fun htb => hex ⟨p, hp, htb, heq⟩
        have hf := (hdisj_fin Bm hBm e he' p hp).2.2 hnb
        rw [heq, hce_sym] at hf; cases hf
      · simp only [AbsProjEntry.containsSym, beq_iff_eq] at hce_sym
        exact False.elim (hex ⟨(ℓ₀, σ₀, ty), hos₀, htb, hce_sym.symm⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hcoh.sglobCoherent, ?_, ?_⟩
  · simpa only [StaticGlobalSigValid, SymState.getStaticLoan?, SymState.removeParentAll, hst_eq] using hcoh.staticSigValid
  · simpa only [SymState.removeParentAll, hst_eq] using hcoh.staticLoansWf
  · intro σ τ' hc
    have hsym_lift : ∀ {σ τ'}, (σ ∈ Ω.allSyms ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ) →
        SymStateContainsEnvSymTy Ω σ τ' →
        (∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ' = some H) (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ'),
          Γ_fin.Binds σ H a_hi ∧ env'.vals σ τ' = some a_l1 ∧ sc.bridge.rel τ' H hres a_l1 a_hi) ∨
        (∃ (elemTy' : SymTy) (len : Nat) (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? (.array elemTy' len) = some H)
          (a_hi : H.HiTy) (a_sl : sc.ctx.carrier (.slice elemTy')) (a_arr : sc.ctx.carrier (.array elemTy' len)),
          τ' = .slice elemTy' ∧ Γ_fin.Binds σ H a_hi ∧ env'.vals σ (.slice elemTy') = some a_sl ∧
          env'.vals σ (.array elemTy' len) = some a_arr ∧ (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len ∧
          cast (sc.ctx.carrier_array elemTy' len) a_arr = cast (sc.ctx.carrier_slice elemTy') a_sl ∧
          sc.bridge.rel (.array elemTy' len) H hres a_arr a_hi) := fun hs_all hc₀ => by
      rcases hcoh.symCoherent _ _ hc₀ with ⟨H, hres, a_hi, a_l1, hb, hget, hbr⟩ |
          ⟨elemTy', len, H, hres, a_hi, a_sl, a_arr, hτ, hb, hget_sl, hget_arr, hlen, hcar, hbr⟩
      · exact Or.inl ⟨H, hres, a_hi, a_l1, hpres_Γ_binds _ H a_hi hs_all hb,
          by rw [hvals, hpres_vals_orig _ _ hs_all]; exact hget, hbr⟩
      · exact Or.inr ⟨elemTy', len, H, hres, a_hi, a_sl, a_arr, hτ, hpres_Γ_binds _ H a_hi hs_all hb,
          by rw [hvals, hpres_vals_orig _ (.slice elemTy') hs_all]; exact hget_sl,
          by rw [hvals, hpres_vals_orig _ (.array elemTy' len) hs_all]; exact hget_arr, hlen, hcar, hbr⟩
    rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨B, hB, habs⟩
    · have hx0 : Ω.getLocal? x = some (.live v) := by
        simpa [Ω_fin, SymState.getLocal?, hloc_fin] using hx
      exact hsym_lift ⟨(mem_allSyms_iff_containsSym Ω σ).mpr (Or.inl ⟨x, v, hx0, ed_containsSym_of_symValContainsSymTy hs⟩),
          ed_release_outSyms_disj_local hrel (by simpa [SymState.removeAbs, SymState.getLocal?] using hx0)
            (ed_containsSym_of_symValContainsSymTy hs)⟩
        (Or.inl ⟨x, v, hx0, hs⟩)
    · have hu_mid : Ω_mid.getAnon? u = some v := by
        simpa [Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu
      rcases han u v hu_mid with hu0 | ⟨ℓ, ty, _, rfl⟩ | ⟨ℓ₀, σ₀, ty₀, hos, rfl⟩
      · have hu0' : Ω.getAnon? u = some v := by simpa [SymState.removeAbs, SymState.getAnon?] using hu0
        exact hsym_lift ⟨(mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inl ⟨u, v, hu0', ed_containsSym_of_symValContainsSymTy hs⟩)),
            ed_release_outSyms_disj_anon hrel hu0 (ed_containsSym_of_symValContainsSymTy hs)⟩
          (Or.inr (Or.inl ⟨u, v, hu0', hs⟩))
      · cases hs
      · by_cases htb : ty₀.hasBorrows = true
        · dsimp only [SymVal.mkSym] at hs; simp only [htb, ↓reduceIte] at hs; cases hs with | borrowMut hs' => cases hs'
        · have htb_f : ty₀.hasBorrows = false := Bool.eq_false_iff.mpr htb
          dsimp only [SymVal.mkSym] at hs; simp only [htb_f, Bool.false_eq_true, ↓reduceIte] at hs
          cases hs with | borrowMut hsym => cases hsym with | sym =>
            obtain ⟨H, hres, a_hi, a_l1, hget, hb, hbr⟩ := hΓ_out_flat (ℓ₀, σ, τ') hos htb_f
            exact Or.inl ⟨H, hres, a_hi, a_l1, hb, hvals ▸ hget, hbr⟩
    · simp only [SymState.removeParentAll, List.mem_map] at hB
      rcases hB with ⟨Bm, hBm, rfl⟩
      obtain ⟨Br, hBr, _, hsub_e⟩ := habs_sub Bm hBm
      have hBr_mem := (List.mem_filter.mp hBr).1
      rcases habs with ⟨ℓ, v_b, hbm, hs⟩ | ⟨ℓ, sn, hsn, hs⟩
      · have hm' : .borrowMut ℓ v_b ∈ Bm.entries := by simpa [RegionAbs.removeParent] using hbm
        rcases hsub_e (.borrowMut ℓ v_b) hm' with h_in | ⟨_, _, _, _, _, _, hbad⟩
        · exact hsym_lift ⟨(mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inr ⟨Br, hBr_mem, List.any_eq_true.mpr
              ⟨.borrowMut ℓ v_b, h_in, by simp [AbsProjEntry.containsSym, ed_containsSym_of_symValContainsSymTy hs]⟩⟩)),
            fun p hp heq => by
              subst heq
              have hf := (hdisj_fin Bm hBm (.borrowMut ℓ v_b) hm' p hp).2.1 (by simp [AbsProjEntry.val?])
              simp [AbsProjEntry.containsSym, ed_containsSym_of_symValContainsSymTy hs] at hf⟩
            (Or.inr (Or.inr ⟨Br, hBr_mem, Or.inl ⟨ℓ, v_b, h_in, hs⟩⟩))
        · cases hbad
      · have hm' : .loanShr ℓ sn ∈ Bm.entries := by simpa [RegionAbs.removeParent] using hsn
        rcases hsub_e (.loanShr ℓ sn) hm' with h_in | ⟨_, _, _, _, _, _, hbad⟩
        · exact hsym_lift ⟨(mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inr ⟨Br, hBr_mem, List.any_eq_true.mpr
              ⟨.loanShr ℓ sn, h_in, by simp [AbsProjEntry.containsSym, ed_containsSym_of_symValContainsSymTy hs]⟩⟩)),
            fun p hp heq => by
              subst heq
              have hf := (hdisj_fin Bm hBm (.loanShr ℓ sn) hm' p hp).2.1 (by simp [AbsProjEntry.val?])
              simp [AbsProjEntry.containsSym, ed_containsSym_of_symValContainsSymTy hs] at hf⟩
            (Or.inr (Or.inr ⟨Br, hBr_mem, Or.inr ⟨ℓ, sn, h_in, hs⟩⟩))
        · cases hbad
  · intro σ τ' hc
    have hcases : (SymStateContainsEnvSymBTy Ω σ τ' ∧ σ ∈ Ω.allSyms ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ) ∨
        (∃ ℓ₀, (ℓ₀, σ, τ') ∈ outSyms ∧ τ'.hasBorrows = true) := by
      rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨B, hB, habs⟩
      · have hx0 : Ω.getLocal? x = some (.live v) := by
          simpa [Ω_fin, SymState.getLocal?, hloc_fin] using hx
        exact Or.inl ⟨Or.inl ⟨x, v, hx0, hs⟩,
          (mem_allSyms_iff_containsSym Ω σ).mpr (Or.inl ⟨x, v, hx0, ed_containsSym_of_symValContainsSymBTy hs⟩),
          ed_release_outSyms_disj_local hrel (by simpa [SymState.removeAbs, SymState.getLocal?] using hx0)
            (ed_containsSym_of_symValContainsSymBTy hs)⟩
      · have hu_mid : Ω_mid.getAnon? u = some v := by
          simpa [Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu
        rcases han u v hu_mid with hu0 | ⟨ℓ', ty', _, rfl⟩ | ⟨ℓ₀, σ₀, ty₀, hos, rfl⟩
        · have hu0' : Ω.getAnon? u = some v := by simpa [SymState.removeAbs, SymState.getAnon?] using hu0
          exact Or.inl ⟨Or.inr (Or.inl ⟨u, v, hu0', hs⟩),
            (mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inl ⟨u, v, hu0', ed_containsSym_of_symValContainsSymBTy hs⟩)),
            ed_release_outSyms_disj_anon hrel hu0 (ed_containsSym_of_symValContainsSymBTy hs)⟩
        · cases hs
        · by_cases htb : ty₀.hasBorrows = true
          · dsimp only [SymVal.mkSym] at hs; simp only [htb, ↓reduceIte] at hs
            cases hs with | borrowMut hsb => cases hsb with | symB =>
              exact Or.inr ⟨ℓ₀, hos, htb⟩
          · dsimp only [SymVal.mkSym] at hs; simp only [htb, Bool.false_eq_true, ↓reduceIte] at hs
            cases hs with | borrowMut hsb => cases hsb
      · simp only [SymState.removeParentAll, List.mem_map] at hB
        rcases hB with ⟨Bm, hBm, rfl⟩
        obtain ⟨Br, hBr, _, hsub_e⟩ := habs_sub Bm hBm
        have hBr_mem := (List.mem_filter.mp hBr).1
        rcases habs with ⟨ℓ, v_b, hbm, hs⟩ | ⟨ℓ, sn, hsn, hs⟩
        · have hm' : .borrowMut ℓ v_b ∈ Bm.entries := by simpa [RegionAbs.removeParent] using hbm
          rcases hsub_e (.borrowMut ℓ v_b) hm' with h_in | ⟨_, _, _, _, _, _, hbad⟩
          · exact Or.inl ⟨Or.inr (Or.inr ⟨Br, hBr_mem, Or.inl ⟨ℓ, v_b, h_in, hs⟩⟩),
              (mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inr ⟨Br, hBr_mem, List.any_eq_true.mpr
                ⟨.borrowMut ℓ v_b, h_in, by simp [AbsProjEntry.containsSym, ed_containsSym_of_symValContainsSymBTy hs]⟩⟩)),
              fun p hp heq => by
                subst heq
                have hf := (hdisj_fin Bm hBm (.borrowMut ℓ v_b) hm' p hp).2.1 (by simp [AbsProjEntry.val?])
                simp [AbsProjEntry.containsSym, ed_containsSym_of_symValContainsSymBTy hs] at hf⟩
          · cases hbad
        · have hm' : .loanShr ℓ sn ∈ Bm.entries := by simpa [RegionAbs.removeParent] using hsn
          rcases hsub_e (.loanShr ℓ sn) hm' with h_in | ⟨_, _, _, _, _, _, hbad⟩
          · exact Or.inl ⟨Or.inr (Or.inr ⟨Br, hBr_mem, Or.inr ⟨ℓ, sn, h_in, hs⟩⟩),
              (mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inr ⟨Br, hBr_mem, List.any_eq_true.mpr
                ⟨.loanShr ℓ sn, h_in, by simp [AbsProjEntry.containsSym, ed_containsSym_of_symValContainsSymBTy hs]⟩⟩)),
              fun p hp heq => by
                subst heq
                have hf := (hdisj_fin Bm hBm (.loanShr ℓ sn) hm' p hp).2.1 (by simp [AbsProjEntry.val?])
                simp [AbsProjEntry.containsSym, ed_containsSym_of_symValContainsSymBTy hs] at hf⟩
          · cases hbad
    rcases hcases with ⟨hc₀, hs_all⟩ | ⟨ℓ₀, hos, htb⟩
    · have hcsB : Ω.containsSymB σ := by
        rcases hc₀ with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨B, hB, habs⟩
        · exact Or.inl ⟨x, v, by simpa using hx, os_containsSymB_of_symValContains hs⟩
        · exact Or.inr (Or.inl ⟨u, v, by simpa using hu, os_containsSymB_of_symValContains hs⟩)
        · exact Or.inr (Or.inr ⟨B, by simpa using hB, List.any_eq_true.mpr (match habs with
            | .inl ⟨ℓ, v, hbm, hs⟩ => ⟨.borrowMut ℓ v, hbm, os_containsSymB_of_symValContains hs⟩
            | .inr ⟨ℓ, sn, hsn, hs⟩ => ⟨.loanShr ℓ sn, hsn, os_containsSymB_of_symValContains hs⟩)⟩)
      rcases hcoh.symBCoherent σ τ' hc₀ with
        ⟨e, a_l1, heq, hget, heq_orig, hvis, hev⟩ |
        ⟨elemTy', len, e, a_sl, a_arr, heq, rfl, heq_orig, hget, hsl, harr, hlen, hca, hev⟩
      · have hev' := ed_evalSymVal_release_mono_withGhost extShrLoans hwf hwf_fin hA hcanEnd hrel
          (clean := fun σ₀ => (σ₀ ∈ Ω.allSyms ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ₀) ∨ e.valSym.containsSym σ₀ = true)
          (fun _ h1 h2 => Or.inl ⟨h1, h2⟩)
          (fun σ₀ τ₀ hc₀ => hc₀.elim (fun h => hvalsB_orig σ₀ τ₀ h.1 h.2)
            fun hcs => (hvalsB_symB_leaf σ e hcsB hget).1 σ₀ τ₀ (Or.inl hcs))
          hvalsB_stat hev fun _ hcs => Or.inr hcs
        exact Or.inl ⟨e, a_l1, heq, (hΓ_symB_off σ fun p hp _ => hs_all.2 p hp).trans hget,
          heq_orig, by rw [hvals, hpres_vals_orig σ τ' hs_all]; exact hvis, hev'⟩
      · have hev' := ed_evalSymVal_release_mono_withGhost extShrLoans hwf hwf_fin hA hcanEnd hrel
          (clean := fun σ₀ => (σ₀ ∈ Ω.allSyms ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ₀) ∨ e.valSym.containsSym σ₀ = true)
          (fun _ h1 h2 => Or.inl ⟨h1, h2⟩)
          (fun σ₀ τ₀ hc₀ => hc₀.elim (fun h => hvalsB_orig σ₀ τ₀ h.1 h.2)
            fun hcs => (hvalsB_symB_leaf σ e hcsB hget).1 σ₀ τ₀ (Or.inl hcs))
          hvalsB_stat hev fun _ hcs => Or.inr hcs
        exact Or.inr ⟨elemTy', len, e, a_sl, a_arr, heq, rfl, heq_orig,
          (hΓ_symB_off σ fun p hp _ => hs_all.2 p hp).trans hget,
          by rw [hvals, hpres_vals_orig σ (.slice elemTy') hs_all]; exact hsl,
          by rw [hvals, hpres_vals_orig σ (.array elemTy' len) hs_all]; exact harr,
          hlen, hca, hev'⟩
    · obtain ⟨e, a_l1, hget, heq_ty, _, hval, hev, _⟩ := hΓ_symB_nested (ℓ₀, σ, τ') hos htb
      exact Or.inl ⟨e, a_l1, congrArg sc.ctx.carrier heq_ty, hget,
        heq_ty, hvals ▸ hval,
        ed_evalSymVal_cast_ty heq_ty hev⟩
  · intro σ_b e σ τ₀ hc hget hcs
    have hbind_lift : ∀ {s},
        (Γ_fin.get? s = Γ.get? s) → (∀ τ_s, vals_symB' s τ_s = vals_symB s τ_s) →
        SymBindingCoherent sc.env sc.ctx sc.bridge Γ vals_symB s τ₀ →
        SymBindingCoherent sc.env sc.ctx sc.bridge Γ_fin vals_symB' s τ₀ := fun hgf hvf hbc => by
      rcases hbc with ⟨H, hres, a_hi, a_l1, hb, hval, hrel_b⟩ |
          ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, h1, h2, hlen, hca, hrel_b⟩
      · exact Or.inl ⟨H, hres, a_hi, a_l1,
          let ⟨b, hb', hH, hv⟩ := hb; ⟨b, hgf.trans hb', hH, hv⟩, (hvf τ₀).trans hval, hrel_b⟩
      · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl,
          let ⟨b, hb', hH, hv⟩ := hb; ⟨b, hgf.trans hb', hH, hv⟩,
          (hvf (.slice el)).trans h1, (hvf (.array el len)).trans h2, hlen, hca, hrel_b⟩
    rcases hsymB_orig σ_b (by simpa using hc) with ⟨hcsB, hne_b⟩ | ⟨os, hos, htb, rfl⟩
    · have hget₀ : Γ_symB.get? σ_b = some e := (hΓ_symB_off σ_b fun p hp _ => hne_b p hp).symm.trans hget
      obtain ⟨hv_eq, hΓ_eq⟩ := hvalsB_symB_leaf σ_b e hcsB hget₀
      have hsym_σ : e.valSym.containsSym σ = true ∨ e.inner.containsPlainSym σ = true :=
        hcs.elim (fun h => Or.inl (ed_containsSym_of_symValContainsSymTy h))
          (fun h => Or.inr h.containsPlainSym)
      exact hbind_lift (hΓ_eq σ τ₀ hcs) (fun τ_s => hv_eq σ τ_s hsym_σ)
        (hcoh.symBPlainSymCoherent σ_b e σ τ₀ (by simpa using hcsB) hget₀ hcs)
    · obtain ⟨e', _, hget', _, _, _, _, hbc⟩ := hΓ_symB_nested os hos htb
      rw [hget] at hget'; cases hget'
      exact hbc σ τ₀ hcs
  · intro σ_b e hc hget
    rcases hsymB_orig σ_b (by simpa using hc) with ⟨hcsB, hne_b⟩ | ⟨os, hos, htb, rfl⟩
    · have hget₀ : Γ_symB.get? σ_b = some e := (hΓ_symB_off σ_b fun p hp _ => hne_b p hp).symm.trans hget
      obtain ⟨hv_eq, _⟩ := hvalsB_symB_leaf σ_b e hcsB hget₀
      exact ed_symBInnerCoherent_release_mono_withGhost extShrLoans hwf hwf_fin hA hcanEnd hrel
        (fun σ₀ τ₀ h1 h2 => hvalsB_orig σ₀ τ₀ h1 h2) hvalsB_stat e.inner e.valSym e.origTy
        (fun σ₀ τ₀ hc_in => hv_eq σ₀ τ₀ (Or.inr hc_in))
        (hcoh.symBInnerCoherent σ_b e (by simpa using hcsB) hget₀)
    · obtain ⟨e', _, hget', horig', hin_coh, _, _, _⟩ := hΓ_symB_nested os hos htb
      rw [hget] at hget'; cases hget'; rwa [horig']
  · intro ℓ_root snap H a_hi w u ⟨h, hr⟩ hpin
    have hr_fin : h.read? Ω_fin = some (.loanShr ℓ_root snap) := hr
    obtain ⟨hr0, hfr_sn⟩ := ed_hole_read?_fin_orig hrel hr_fin
    obtain ⟨τ_s, hres, a_l1, hrel_br, hev⟩ := hcoh.pinCoherent ℓ_root snap H a_hi w u ⟨h, hr0⟩ hpin
    have hev' := ed_evalSymVal_release_mono hwf hwf_fin hA hcanEnd hrel
      (clean := fun σ => σ ∈ Ω.allSyms ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ) (fun _ h1 h2 => ⟨h1, h2⟩)
      hpres_vals_orig hvals_stat hev hfr_sn
    exact ⟨τ_s, hres, a_l1, hrel_br, hvals ▸ hev'⟩
  · intro ℓ ty_b τ hc heq_τ hcar_τ
    have htrans :
        (∃ t_loan snap, findLoanShr? Ω ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
          t_loan.read? Ω = some (.loanShr ℓ snap) ∧
          ∃ a_snap, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals snap τ a_snap) ∨
        (∃ gid entry, sc.sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
          entry.symTy.eqUpToRegions τ = true ∧ sc.ctx.carrier entry.symTy = sc.ctx.carrier τ) ∨
        (∃ ty_s a_st, Ω.getStaticLoan? ℓ = some ty_s ∧
          (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ) ∧
          env_exec.vals.stat ℓ ty_s = some a_st ∧
          ty_s.eqUpToRegions τ = true ∧ sc.ctx.carrier ty_s = sc.ctx.carrier τ) →
        (∃ t_loan snap, findLoanShr? Ω_fin ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
          t_loan.read? Ω_fin = some (.loanShr ℓ snap) ∧
          ∃ a_snap, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_fin env'.vals snap τ a_snap) ∨
        (∃ gid entry, sc.sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
          entry.symTy.eqUpToRegions τ = true ∧ sc.ctx.carrier entry.symTy = sc.ctx.carrier τ) ∨
        (∃ ty_s a_st, Ω_fin.getStaticLoan? ℓ = some ty_s ∧
          (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ) ∧
          env'.vals.stat ℓ ty_s = some a_st ∧
          ty_s.eqUpToRegions τ = true ∧ sc.ctx.carrier ty_s = sc.ctx.carrier τ) := fun h => by
      rcases h with ⟨t_l, sn, _, ht, hr, a_sn, hev⟩ | hst_g | ⟨ty_s, a_st, hst_s, hng, hget_s, heqT, hcarT⟩
      · obtain ⟨t', hf', ht', hr', hfr_sn⟩ := ed_findLoanShr_pres hwf hwf_fin hA hcanEnd hrel ht hr
        have hev' := ed_evalSymVal_release_mono hwf hwf_fin hA hcanEnd hrel
          (clean := fun σ => σ ∈ Ω.allSyms ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ) (fun _ h1 h2 => ⟨h1, h2⟩)
          hpres_vals_orig hvals_stat hev hfr_sn
        exact Or.inl ⟨t', sn, hf', ht', hr', a_sn, hvals ▸ hev'⟩
      · exact Or.inr (Or.inl hst_g)
      · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa only [SymState.getStaticLoan?, hst_fin] using hst_s,
          hng, by rw [hvals, hvals_stat]; exact hget_s, heqT, hcarT⟩)
    rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨B, hB, habs⟩
    · have hx0 : Ω.getLocal? x = some (.live v) := by
        simpa [Ω_fin, SymState.getLocal?, hloc_fin] using hx
      exact htrans (hcoh.shrLoanSnapEval ℓ ty_b τ (Or.inl ⟨x, v, hx0, hs⟩) heq_τ hcar_τ)
    · have hu_mid : Ω_mid.getAnon? u = some v := by
        simpa [Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu
      rcases han u v hu_mid with hu0 | ⟨ℓ', ty', hm', rfl⟩ | ⟨ℓ₀, σ₀, ty₀, hos, rfl⟩
      · have hu0' : Ω.getAnon? u = some v := by simpa [SymState.removeAbs, SymState.getAnon?] using hu0
        exact htrans (hcoh.shrLoanSnapEval ℓ ty_b τ (Or.inr (Or.inl ⟨u, v, hu0', hs⟩)) heq_τ hcar_τ)
      · cases hs
        exact htrans (hcoh.shrLoanSnapEval ℓ ty_b τ (Or.inr (Or.inr ⟨A, hA_mem, Or.inl hm'⟩)) heq_τ hcar_τ)
      · cases hs with | borrowMut hs' => dsimp only [SymVal.mkSym] at hs'; split at hs' <;> cases hs'
    · simp only [SymState.removeParentAll, List.mem_map] at hB
      rcases hB with ⟨Bm, hBm, rfl⟩
      obtain ⟨Br, hBr, _, hsub_e⟩ := habs_sub Bm hBm
      have hBr_mem : Br ∈ Ω.abs := (List.mem_filter.mp hBr).1
      rcases habs with hbm | ⟨ℓ', v, hsn, hv⟩ | ⟨ℓ', v, hbm, hv⟩
      · rcases hsub_e (.borrowShr ℓ ty_b) (by simpa [RegionAbs.removeParent] using hbm) with h_in | ⟨_, _, _, _, _, _, hbad⟩
        · exact htrans (hcoh.shrLoanSnapEval ℓ ty_b τ (Or.inr (Or.inr ⟨Br, hBr_mem, Or.inl h_in⟩)) heq_τ hcar_τ)
        · cases hbad
      · rcases hsub_e (.loanShr ℓ' v) (by simpa [RegionAbs.removeParent] using hsn) with h_in | ⟨_, _, _, _, _, _, hbad⟩
        · exact htrans (hcoh.shrLoanSnapEval ℓ ty_b τ (Or.inr (Or.inr ⟨Br, hBr_mem, Or.inr (Or.inl ⟨ℓ', v, h_in, hv⟩)⟩)) heq_τ hcar_τ)
        · cases hbad
      · rcases hsub_e (.borrowMut ℓ' v) (by simpa [RegionAbs.removeParent] using hbm) with h_in | ⟨_, _, _, _, _, _, hbad⟩
        · exact htrans (hcoh.shrLoanSnapEval ℓ ty_b τ (Or.inr (Or.inr ⟨Br, hBr_mem, Or.inr (Or.inr ⟨ℓ', v, h_in, hv⟩)⟩)) heq_τ hcar_τ)
        · cases hbad
  · intro ℓ ty_b τ hor heq_τ hcar_τ
    have h_old : (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨
        (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v) := by
      rcases hor with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩
      · exact Or.inl ⟨x, v, by simpa [Ω_fin, SymState.getLocal?, hloc_fin] using hx, hs⟩
      · have hu_mid : Ω_mid.getAnon? u = some v := by
          simpa [Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu
        rcases han u v hu_mid with hu0 | ⟨ℓ', ty', _, rfl⟩ | ⟨ℓ₀, σ₀, ty₀, _, rfl⟩
        · exact Or.inr ⟨u, v, by simpa [SymState.removeAbs, SymState.getAnon?] using hu0, hs⟩
        · cases hs
        · cases hs with | borrowMut hs' => dsimp only [SymVal.mkSym] at hs'; split at hs' <;> cases hs'
    obtain ⟨t_l, sn, _, ht, hr, a_sn, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ h_old heq_τ hcar_τ
    obtain ⟨t', hf', ht', hr', hfr_sn⟩ := ed_findLoanShr_pres hwf hwf_fin hA hcanEnd hrel ht hr
    have hev' := ed_evalSymVal_release_mono hwf hwf_fin hA hcanEnd hrel
      (clean := fun σ => σ ∈ Ω.allSyms ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ) (fun _ h1 h2 => ⟨h1, h2⟩)
      hpres_vals_orig hvals_stat hev hfr_sn
    exact ⟨t', sn, hf', ht', hr', a_sn, hvals ▸ hev'⟩

/-- Preserve `AllShrRefLoansPinned` across `endAbsDag`, supporting nested `outSyms` in `Γ_symB'`. -/
theorem endAbsDag_allShrRefLoansPinned
    {Ω Ω_mid : SymState} {Γ_symB Γ_symB' : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)} {snaps snaps' : List SymVal} {complSyms : List SymId}
    (hA : Ω.findAbs? aid = some A)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hΓ_symB_off : ∀ σ, (∀ p ∈ outSyms, p.2.2.hasBorrows = true → p.2.1 ≠ σ) → Γ_symB'.get? σ = Γ_symB.get? σ)
    (hcompl_disj : ∀ p ∈ outSyms, p.2.2.hasBorrows = true → p.2.1 ∉ complSyms)
    (hΓ_symB_nested : ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
      ∀ e, Γ_symB'.get? os.2.1 = some e →
        (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (S.get? (L ℓ)).isSome = true) ∧
        (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
          (S.get? (L ℓ)).isSome = true))
    (hsn_eq : snaps' = snaps)
    (hpin : AllShrRefLoansPinned Ω Γ_symB S L snaps complSyms) :
    AllShrRefLoansPinned (Ω_mid.removeParentAll aid) Γ_symB' S L snaps' complSyms := by
  let Ω_fin := Ω_mid.removeParentAll aid
  have hA_mem := dagEnd_findAbs?_mem hA
  obtain ⟨_, _, han, _, _⟩ := ed_release_entries_rel hrel
  have ⟨hloc_eq, _⟩ := ed_release_locals_staticLoans_eq hrel
  dsimp only [SymState.removeAbs] at hloc_eq
  have habs_sub := ed_release_abs_entries_sub hrel
  have hdisj_fin := ed_release_outSyms_disj_fin_abs hrel
  have hsymB_sub : ∀ σ, Ω_fin.containsSymB σ →
      (Ω.containsSymB σ ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ) ∨
      ∃ os ∈ outSyms, os.2.2.hasBorrows = true ∧ os.2.1 = σ := fun σ hc => by
    rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hBc⟩
    · have hx0 : Ω.getLocal? x = some (.live v) := by
        simpa [Ω_fin, SymState.removeParentAll, SymState.removeAbs, SymState.getLocal?, hloc_eq] using hx
      exact Or.inl ⟨Or.inl ⟨x, v, hx0, hv⟩, ed_release_outSyms_disj_local hrel
        (by simpa [SymState.removeAbs, SymState.getLocal?] using hx0) (os_val_containsSym_of_containsSymB v hv)⟩
    · have hu_mid : Ω_mid.getAnon? u = some v := by simpa [Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu
      rcases han u v hu_mid with hu0 | ⟨ℓ', ty', _, rfl⟩ | ⟨ℓ₀, σ₀, ty₀, hos, rfl⟩
      · exact Or.inl ⟨Or.inr (Or.inl ⟨u, v, by simpa [SymState.removeAbs, SymState.getAnon?] using hu0, hv⟩),
          ed_release_outSyms_disj_anon hrel hu0 (os_val_containsSym_of_containsSymB v hv)⟩
      · simp [SymVal.containsSymB] at hv
      · dsimp only [SymVal.mkSym] at hv
        by_cases htb : ty₀.hasBorrows = true
        · simp only [htb, ↓reduceIte, SymVal.containsSymB, beq_iff_eq] at hv
          exact Or.inr ⟨(ℓ₀, σ₀, ty₀), hos, htb, hv.symm⟩
        · simp [htb, SymVal.containsSymB] at hv
    · by_cases hex : ∃ os ∈ outSyms, os.2.2.hasBorrows = true ∧ os.2.1 = σ
      · exact Or.inr hex
      simp only [Ω_fin, SymState.removeParentAll, List.mem_map] at hB
      rcases hB with ⟨Bm, hBm, rfl⟩
      obtain ⟨Br, hBr, _, hsub_e⟩ := habs_sub Bm hBm
      rw [RegionAbs.containsSymB, List.any_eq_true] at hBc; rcases hBc with ⟨e, hm, hce⟩
      have he' : e ∈ Bm.entries := by simpa [RegionAbs.removeParent] using hm
      have hce_sym : e.containsSym σ = true := by
        cases e <;> simp only [AbsProjEntry.containsSymB, AbsProjEntry.containsSym] at hce ⊢
        all_goals first | exact hce | exact os_val_containsSym_of_containsSymB _ hce | cases hce | (split at hce <;> simp_all)
      rcases hsub_e e he' with h_in | ⟨ℓ₀, σ₀, ty, R_c, hos₀, htb, rfl⟩
      · refine Or.inl ⟨Or.inr (Or.inr ⟨Br, (List.mem_filter.mp hBr).1, List.any_eq_true.mpr ⟨e, h_in, hce⟩⟩),
          fun p hp heq => ?_⟩
        have hnb : p.2.2.hasBorrows = false := Bool.eq_false_iff.mpr fun htb => hex ⟨p, hp, htb, heq⟩
        have hf := (hdisj_fin Bm hBm e he' p hp).2.2 hnb
        rw [heq, hce_sym] at hf; cases hf
      · simp only [AbsProjEntry.containsSym, beq_iff_eq] at hce_sym
        exact False.elim (hex ⟨(ℓ₀, σ₀, ty), hos₀, htb, hce_sym.symm⟩)
  refine ⟨fun x v hx ℓ hlr => hpin.1 x v
      (by simpa [Ω_fin, SymState.removeParentAll, SymState.removeAbs, SymState.getLocal?, hloc_eq] using hx) ℓ hlr,
    fun u v hu ℓ hlr => ?_, fun B hB e he ℓ hlr => ?_, fun σ e hc hg => ?_, hsn_eq ▸ hpin.2.2.2.2⟩
  · have hu_mid : Ω_mid.getAnon? u = some v := by simpa [Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu
    rcases han u v hu_mid with hu0 | ⟨ℓ', ty', hm', rfl⟩ | ⟨ℓ₀, σ₀, ty₀, _, rfl⟩
    · exact hpin.2.1 u v (by simpa [SymState.removeAbs, SymState.getAnon?] using hu0) ℓ hlr
    · rcases hlr with h1 | h2
      · simp [SymVal.containsLoanShr] at h1
      · simp only [SymVal.containsBorrowShrRes, beq_iff_eq] at h2; subst h2
        exact hpin.2.2.1 A hA_mem (.borrowShr ℓ ty') hm' ℓ (Or.inr (by simp [AbsProjEntry.containsBorrowShrRes]))
    · dsimp only [SymVal.mkSym] at hlr; split at hlr <;> rcases hlr with ha | hb <;>
        simp [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] at *
  · simp only [SymState.removeParentAll, List.mem_map] at hB
    rcases hB with ⟨Bm, hBm, rfl⟩
    obtain ⟨Br, hBr, _, hsub_e⟩ := habs_sub Bm hBm
    rcases hsub_e e (by simpa [RegionAbs.removeParent] using he) with h_in | ⟨_, _, _, _, _, _, rfl⟩
    · exact hpin.2.2.1 Br (List.mem_filter.mp hBr).1 e h_in ℓ hlr
    · rcases hlr with h1 | h2 <;> simp [AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes] at *
  · have hcases : ((Ω.containsSymB σ ∨ σ ∈ complSyms) ∧ ∀ p ∈ outSyms, p.2.2.hasBorrows = true → p.2.1 ≠ σ) ∨
        ∃ os ∈ outSyms, os.2.2.hasBorrows = true ∧ os.2.1 = σ := by
      rcases hc with hs | hcm
      · rcases hsymB_sub σ hs with ⟨hs0, hne⟩ | hn
        · exact Or.inl ⟨Or.inl hs0, fun p hp _ => hne p hp⟩
        · exact Or.inr hn
      · exact Or.inl ⟨Or.inr hcm, fun p hp htb heq => hcompl_disj p hp htb (heq ▸ hcm)⟩
    rcases hcases with ⟨h0, hne_b⟩ | ⟨os, hos, htb, rfl⟩
    · exact hpin.2.2.2.1 σ e h0 ((hΓ_symB_off σ hne_b).symm.trans hg)
    · exact hΓ_symB_nested os hos htb e hg

/-- Derive `(Ω_mid.removeParentAll aid).boxDerefPtrsAlive` from `Ω.boxDerefPtrsAlive`. -/
theorem endAbsDag_boxDerefPtrsAlive
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (halive : Ω.boxDerefPtrsAlive) :
    (Ω_mid.removeParentAll aid).boxDerefPtrsAlive := by
  let Ω_fin := Ω_mid.removeParentAll aid
  obtain ⟨_, _, han, hloc, _⟩ := ed_release_entries_rel hrel
  intro bp hmem
  have hmem0 : bp ∈ Ω.allBoxDerefPtrPlaces := by
    simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap, SymState.removeParentAll] at hmem ⊢
    rcases hmem with ⟨⟨x, s⟩, hx, hbp⟩ | ⟨⟨u, v⟩, hu, hbp⟩
    · have hx0 := (hloc x s).mp ((SymState.getLocal?_eq_some_iff_mem_toList _ x s).mpr hx)
      exact Or.inl ⟨(x, s), (Ω.getLocal?_eq_some_iff_mem_toList x s).mp (by simpa [SymState.removeAbs, SymState.getLocal?] using hx0), hbp⟩
    · have hu' := ((Ω_mid.removeParentAll aid).getAnon?_eq_some_iff_mem_toList u v).mpr hu
      rcases han u v (by simpa [SymState.removeParentAll, SymState.getAnon?] using hu') with
        hu0 | ⟨ℓ, ty, _, rfl⟩ | ⟨ℓ, σ, ty, _, rfl⟩
      · exact Or.inr ⟨(u, v), (Ω.getAnon?_eq_some_iff_mem_toList u v).mp (by simpa [SymState.removeAbs, SymState.getAnon?] using hu0), hbp⟩
      · simp [boxDerefPtrPlacesInVal] at hbp
      · simp [boxDerefPtrPlacesInVal, ed_boxDerefPtrPlacesInVal_mkSym] at hbp
  obtain ⟨hb, inner, hres, hread⟩ := halive bp hmem0
  refine ⟨hb, inner, ed_resolvePlace_of_locals_eq
    (fun x s hx => by simpa [SymState.removeParentAll, SymState.getLocal?] using (hloc x s).mpr (by simpa [SymState.removeAbs, SymState.getLocal?] using hx)) hres, ?_⟩
  cases hb with
  | localHole x C =>
    simp only [SymHole.read?] at hread ⊢
    cases hx : Ω.getLocal? x <;> simp [hx] at hread
    rename_i s; cases s <;> simp at hread; rename_i vx
    have hx' : Ω_fin.getLocal? x = some (.live vx) := by
      simpa [Ω_fin, SymState.removeParentAll, SymState.getLocal?] using (hloc x (.live vx)).mpr (by simpa [SymState.removeAbs, SymState.getLocal?] using hx)
    simp [Ω_fin, hx', hread]
  | anonHole u C =>
    simp only [SymHole.read?] at hread ⊢
    cases hu : Ω.getAnon? u <;> simp [hu] at hread; rename_i vu
    have hu' : Ω_fin.getAnon? u = some vu := by
      simpa [Ω_fin, SymState.removeParentAll, SymState.getAnon?] using
        endAbsDag_release_anon_mono hrel (by simpa [SymState.removeAbs, SymState.getAnon?] using hu)
    simp [Ω_fin, hu', hread]
end SideCondAndPreservation

end Aeneas.IrisWP
