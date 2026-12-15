/-
  DAG Abstraction-Ending Soundness Core Helpers (`Aeneas.IrisWP.ReorgSoundEndAbsDagCore`,
  Milestone `M52` Part 1).

  Contents:
  1. **Section 1 (`PureEndAbsDagInvariants`)**: Unconditional `ReleaseAbsEntriesSyms` &
     `endAbsDag` structural invariants (`endAbsDag_outSyms_nodup`,
     `endAbsDag_releaseSymsTailFresh`, `endAbsDag_rem_regions_nodup`,
     `endAbsDag_parents_nodup`, `endAbsDag_stateWF`).
  2. **Section 2A (`SideCondAndCorePreservation`)**: `SizedAnonMutPlace` / `SizedAnonMutPlaces`,
     `EndAbsDagSideCond` & `EndAbsDagSideCond.mk_flat`, `ReleaseAbsEntriesSyms` entry relations,
     `findLoanShr?` & `EvalSymVal` preservation, and preservation of `CharonWireCoherent`,
     `UnsizeReadyInv`, `RootLoanMapInj`, `BoxDerefPtrCoherence`, `SymEnvCoherence`,
     `AllShrRefLoansPinned`, and `boxDerefPtrsAlive`.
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
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Unconditional `ReleaseAbsEntriesSyms` & `endAbsDag` Pure Invariants -/

section PureEndAbsDagInvariants

private theorem ed_containsSym_mkSym_self (σ : SymId) (ty : SymTy) :
    (SymVal.mkSym σ ty).containsSym σ = true := by
  dsimp only [SymVal.mkSym]
  split <;> simp [SymVal.containsSym]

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

end PureEndAbsDagInvariants

/-! ## Section 2A: `EndAbsDagSideCond` & Core Invariant Preservation -/

section SideCondAndPreservation

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem ed_shrReqs_nil_of_canEndNow {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true) :
    InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      ⌜shrReqs aid = []⌝ ∗ InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω := by
  have hAid := dagEnd_findAbs?_id hA
  have hA_mem := dagEnd_findAbs?_mem hA
  have hnl : ∀ e ∈ A.entries, e.isActiveLoan = false :=
    (RegionAbs.hasNoLoans_iff A).mp ((RegionAbs.canEndNow_iff A).mp hcanEnd).2.1
  unfold InterpAbsShrDag; iintro ⟨%⟨hnd, hmem, hfr⟩, Hl⟩
  isplitr
  · ipureintro; cases hsr : shrReqs aid with
    | nil => rfl
    | cons p ps =>
      exfalso; obtain ⟨sn, hsn⟩ := hmem A hA_mem p (by rw [hAid, hsr]; exact .head _)
      have hf := hnl _ hsn; simp [AbsProjEntry.isActiveLoan] at hf
  · isplitr; · ipureintro; exact ⟨hnd, hmem, hfr⟩
    iexact Hl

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

/-- Linear resource for sized `.borrowMut ℓ (.sym σ ty)` values evacuated into `Ω_fin.anons`,
    holding the physical address token `(L ℓ ↦addr p)` and `H.semInterp.ownPlace γt p v_in`
    not tracked inside `OwnAnonSlot`'s pure `OwnValLoanFrac`. -/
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

/-- Honest, minimal side-condition bundle isolating Gaps A–C for `ReorgOneWithEnv.endAbsDag`.
    Use `EndAbsDagSideCond.mk_flat` when all released mutable borrows are borrow-free (`hasBorrows = false`)
    and `A` holds zero `.projBorrows` shared-borrow fractions. -/
structure EndAbsDagSideCond
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {Ω Ω_mid : SymState} (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid) : Prop where
  /-- Gap A: `.borrowShr ℓ ty` moved from `A.entries` into `Ω_fin.anons` satisfies `shrLoanSnapEval`. -/
  borrowShrSnapEval :
    ∀ (ℓ : LLBC.Loan) (ty : SymTy),
      AbsProjEntry.borrowShr ℓ ty ∈ A.entries →
      (∃ t_loan snap, findLoanShr? (Ω_mid.removeParentAll aid) ℓ = some t_loan ∧
        t_loan.isHoleTarget = true ∧
        t_loan.read? (Ω_mid.removeParentAll aid) = some (.loanShr ℓ snap) ∧
        ∃ a_snap, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
          ((Ω_mid.removeParentAll aid).crateStaticView sc.sglob) env_exec.vals snap ty a_snap) ∨
      (∃ gid entry, sc.sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
        entry.symTy.eqUpToRegions ty = true ∧ sc.ctx.carrier entry.symTy = sc.ctx.carrier ty)
  /-- Gap B1: Active `.projLoans`/`.symProj` per symbol inside surviving `(Ω.removeAbs aid).abs` have disjoint regions. -/
  projKeyDisj :
    ∀ B ∈ (Ω.removeAbs aid).abs, B.entries.Pairwise fun e₁ e₂ =>
      e₁.isActiveLoan = true → e₂.isActiveLoan = true →
      ∀ σ, e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions
  /-- Gap B2 (empty in flat case): `innerOrigin` values of borrow-bearing `outSyms` are distinct. -/
  disjOutSyms :
    ((outSyms.filter (·.2.2.hasBorrows)).map (fun p => env_exec.innerOrigin p.1)).Nodup
  /-- Gap B3 (empty in flat case): Routed `innerIn` wires of each child `C` permute `dagEnd_routedInnerKeys`. -/
  innerRoutedPerm :
    ∀ C ∈ Ω.abs, aid ∈ C.parents →
      (((wit.ectx.innerIn C.id).filter (fun (o, r, _) =>
        outSyms.any fun (ℓ₀, _, ty₀) =>
          ty₀.hasBorrows && (o == env_exec.innerOrigin ℓ₀) &&
          (r != .erased) && ty₀.containsRegion r)).map
        (fun (o, r, τ) => (.loanInner o r, τ))).Perm
        (dagEnd_routedInnerKeys env_exec.innerOrigin outSyms C)
  /-- Gap B4 (empty in flat case): Borrow-bearing `outSyms` origins do not collide with surviving parents' `.borrowMut`s. -/
  innerOriginDisjSurviving :
    ∀ C ∈ Ω.abs, aid ∈ C.parents → ∀ P ∈ Ω.abs, P.id ≠ aid → P.id ∈ C.parents →
      ∀ ℓ₀ v₀ ty₀, .borrowMut ℓ₀ v₀ ∈ P.entries → v₀.absBorrowMutPointeeTy? = some ty₀ →
      ty₀.hasBorrows = true →
      ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
      ∀ r ∈ C.regions, r ≠ .erased → ty₀.containsRegion r = true →
      env_exec.innerOrigin ℓ₀ = env_exec.innerOrigin os.1 → os.2.2.containsRegion r = false
  /-- Gap B5: Released `.borrowMut`s in `A` do not collide in `innerOrigin` with `.loanMut`s of surviving co-parents of children. -/
  originDisjLoanMut :
    ∀ os ∈ outSyms, ∀ P ∈ Ω.abs, aid ∈ P.parents →
      ∀ A_l ∈ Ω.abs, A_l.id ∈ P.parents → ∀ ℓ_m ty_m, .loanMut ℓ_m ty_m ∈ A_l.entries →
      env_exec.innerOrigin ℓ_m ≠ env_exec.innerOrigin os.1
  /-- Gap B6: Ending `aid` does not sever a `MergeAbs.mutCancel`-style `(C_in, P_out)` bridge. -/
  noAidBridgeWire :
    ∀ C ∈ Ω.abs, aid ∈ C.parents → ∀ P_out ∈ Ω.abs, aid ∈ P_out.parents →
      ∀ o r τ_in τ_out, (o, r, τ_in) ∈ wit.ectx.innerIn C.id →
        (o, r, τ_out) ∈ wit.ectx.innerOut P_out.id → False
  /-- Gap C1: Borrow-free released `.borrowMut` types resolve under `sc.env`, and slice targets report unsized. -/
  flatMutResolve :
    ∀ os ∈ outSyms, os.2.2.hasBorrows = false →
      ∃ H : HiTyRel T GF Eff pc, sc.env.resolve? os.2.2 = some H ∧
        (∀ e_sl, ovsStripPatternsCore os.2.2 = .slice e_sl →
          H.semInterp.resolvedTy.pointee.layout.isSized = false)
  /-- Gap C2: Fresh flat `σ` does not occur inside any active `wit.Γ_symB` entry's `valSym`. -/
  flatSymNotInSymBVal :
    ∀ os ∈ outSyms, os.2.2.hasBorrows = false →
      ∀ s e, Ω.containsSymB s → wit.Γ_symB.get? s = some e →
        e.valSym.containsSym os.2.1 = false
  /-- Gap C2': Fresh released `σ` does not occur inside any stored ledger snapshot `e.snap`. -/
  flatSymNotInLedgerSnap :
    ∀ os ∈ outSyms, os.2.2.hasBorrows = false →
      ∀ e ∈ wit.ledger.entries, e.snap.containsSym os.2.1 = false
  /-- Gap C3 (vacuous in `mk_flat`): no `.projBorrows` shared-borrow fraction loss & flat outputs only. -/
  allFlatAndNoProjBorrowsShr :
    (∀ os ∈ outSyms, os.2.2.hasBorrows = false) ∧
    (∀ ℓ_p, absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p A.entries = 0)

/-- Flat constructor (`mk_flat`) for `EndAbsDagSideCond`: automatically discharges all nested/wire/ledger fields. -/
theorem EndAbsDagSideCond.mk_flat
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {Ω Ω_mid : SymState} (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hflat_out : ∀ os ∈ outSyms, os.2.2.hasBorrows = false)
    (hno_pb_shr : ∀ ℓ_p, absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p A.entries = 0)
    (hborrowShrSnap : ∀ (ℓ : LLBC.Loan) (ty : SymTy),
      AbsProjEntry.borrowShr ℓ ty ∈ A.entries →
      (∃ t_loan snap, findLoanShr? (Ω_mid.removeParentAll aid) ℓ = some t_loan ∧
        t_loan.isHoleTarget = true ∧
        t_loan.read? (Ω_mid.removeParentAll aid) = some (.loanShr ℓ snap) ∧
        ∃ a_snap, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
          ((Ω_mid.removeParentAll aid).crateStaticView sc.sglob) env_exec.vals snap ty a_snap) ∨
      (∃ gid entry, sc.sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
        entry.symTy.eqUpToRegions ty = true ∧ sc.ctx.carrier entry.symTy = sc.ctx.carrier ty))
    (hprojKeyDisj : ∀ B ∈ (Ω.removeAbs aid).abs, B.entries.Pairwise fun e₁ e₂ =>
      e₁.isActiveLoan = true → e₂.isActiveLoan = true →
      ∀ σ, e₁.symId? = some σ → e₂.symId? = some σ → e₁.regions.Disjoint e₂.regions)
    (horiginDisj : ∀ os ∈ outSyms, ∀ P ∈ Ω.abs, aid ∈ P.parents →
      ∀ A_l ∈ Ω.abs, A_l.id ∈ P.parents → ∀ ℓ_m ty_m, .loanMut ℓ_m ty_m ∈ A_l.entries →
      env_exec.innerOrigin ℓ_m ≠ env_exec.innerOrigin os.1)
    (hflatRes : ∀ os ∈ outSyms, os.2.2.hasBorrows = false →
      ∃ H : HiTyRel T GF Eff pc, sc.env.resolve? os.2.2 = some H ∧
        (∀ e_sl, ovsStripPatternsCore os.2.2 = .slice e_sl →
          H.semInterp.resolvedTy.pointee.layout.isSized = false))
    (hflatSymB : ∀ os ∈ outSyms, os.2.2.hasBorrows = false →
      ∀ s e, Ω.containsSymB s → wit.Γ_symB.get? s = some e →
        e.valSym.containsSym os.2.1 = false)
    (hflatLedger : ∀ os ∈ outSyms, os.2.2.hasBorrows = false →
      ∀ e ∈ wit.ledger.entries, e.snap.containsSym os.2.1 = false)
    (hnoAidBridge : ∀ C ∈ Ω.abs, aid ∈ C.parents → ∀ P_out ∈ Ω.abs, aid ∈ P_out.parents →
      ∀ o r τ_in τ_out, (o, r, τ_in) ∈ wit.ectx.innerIn C.id →
        (o, r, τ_out) ∈ wit.ectx.innerOut P_out.id → False) :
    EndAbsDagSideCond sc γt env_exec wit hA hcanEnd hrel where
  borrowShrSnapEval := hborrowShrSnap
  projKeyDisj := hprojKeyDisj
  disjOutSyms := by
    have hnil : outSyms.filter (·.2.2.hasBorrows) = [] :=
      List.filter_eq_nil_iff.mpr fun os hos => by simp [hflat_out os hos]
    simp [hnil]
  innerRoutedPerm := fun C _ _ => by
    have hnil1 : ((wit.ectx.innerIn C.id).filter (fun (o, r, _) =>
        outSyms.any fun (ℓ₀, _, ty₀) =>
          ty₀.hasBorrows && (o == env_exec.innerOrigin ℓ₀) &&
          (r != .erased) && ty₀.containsRegion r)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun ⟨o, r, τ⟩ _ => ?_
      simp only [List.any_eq_false, Bool.not_eq_true]
      intro os hos
      simp [hflat_out os hos]
    have hnil2 : dagEnd_routedInnerKeys env_exec.innerOrigin outSyms C = [] := by
      dsimp only [dagEnd_routedInnerKeys]
      refine List.flatMap_eq_nil_iff.mpr fun os hos => by simp [hflat_out os hos]
    simp [hnil1, hnil2]
  innerOriginDisjSurviving := fun _ _ _ _ _ _ _ _ _ _ _ _ _ os hos htb => by
    rw [hflat_out os hos] at htb; cases htb
  originDisjLoanMut := horiginDisj
  noAidBridgeWire := hnoAidBridge
  flatMutResolve := hflatRes
  flatSymNotInSymBVal := hflatSymB
  flatSymNotInLedgerSnap := hflatLedger
  allFlatAndNoProjBorrowsShr := ⟨hflat_out, hno_pb_shr⟩

private theorem ed_upd_mem_helper {e : AbsProjEntry} {pre suf : List AbsProjEntry} {e_rm : AbsProjEntry}
    (h : e ∈ pre ++ suf) : e ∈ pre ++ [e_rm] ++ suf := by
  rcases List.mem_append.mp h with hp | hs
  · exact List.mem_append_left _ (List.mem_append_left _ hp)
  · exact List.mem_append_right _ hs

private theorem ed_upd_mem_rev_helper {e : AbsProjEntry} {pre suf : List AbsProjEntry} {e_rm : AbsProjEntry}
    (hne : e ≠ e_rm) (h : e ∈ pre ++ [e_rm] ++ suf) : e ∈ pre ++ suf := by
  rcases List.mem_append.mp h with h1 | h2
  · rcases List.mem_append.mp h1 with h3 | h4
    · exact List.mem_append_left _ h3
    · simp only [List.mem_singleton] at h4; exact absurd h4 hne
  · exact List.mem_append_right _ h2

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
        (∀ ℓ ty, .borrowShr ℓ ty ∈ B.entries → .borrowShr ℓ ty ∈ B₀.entries) := by
      intro B hB
      by_cases htb : ty₀.hasBorrows = true
      · simp only [Ω_step, htb, ↓reduceIte, dagEnd_depositChildProjLoans_eq, List.mem_map, SymState.setAnon] at hB
        rcases hB with ⟨B₀, hB₀, rfl⟩
        refine ⟨B₀, hB₀, (dagEnd_depositOne_id aid σ₀ ty₀ B₀).symm, dagEnd_depositOne_canEnd aid σ₀ ty₀ B₀,
          fun _ _ h => (dagEnd_depositOne_mem_entry h).elim id (fun hcon => by cases hcon),
          fun _ _ h => (dagEnd_depositOne_mem_entry h).elim id (fun hcon => by cases hcon),
          fun _ _ h => (dagEnd_depositOne_mem_entry h).elim id (fun hcon => by cases hcon),
          fun _ _ h => (dagEnd_depositOne_mem_entry h).elim id (fun hcon => by cases hcon)⟩
      · simp only [Ω_step, htb, Bool.false_eq_true, ↓reduceIte, SymState.setAnon] at hB
        exact ⟨B, hB, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
    have hstep_abs_fwd : ∀ B₀ ∈ Ω.abs, ∃ B ∈ Ω_step.abs, B.id = B₀.id ∧ B.parents = B₀.parents ∧
        B.regions = B₀.regions ∧ B.canEnd = B₀.canEnd ∧
        (∀ ℓ ty, .loanMut ℓ ty ∈ B₀.entries → .loanMut ℓ ty ∈ B.entries) ∧
        (∀ ℓ v, .borrowMut ℓ v ∈ B₀.entries → .borrowMut ℓ v ∈ B.entries) ∧
        (∀ ℓ sn, .loanShr ℓ sn ∈ B₀.entries → .loanShr ℓ sn ∈ B.entries) ∧
        (∀ ℓ ty, .borrowShr ℓ ty ∈ B₀.entries → .borrowShr ℓ ty ∈ B.entries) := by
      intro B₀ hB₀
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
    have hupd_bwd : ∀ B ∈ (Ω.updateAbsEntries ancId (pre ++ suf)).abs, ∃ B₀ ∈ Ω.abs, B₀.id = B.id ∧ B.canEnd = B₀.canEnd ∧
        (∀ ℓ ty, .loanMut ℓ ty ∈ B.entries → .loanMut ℓ ty ∈ B₀.entries) ∧
        (∀ ℓ v, .borrowMut ℓ v ∈ B.entries → .borrowMut ℓ v ∈ B₀.entries) ∧
        (∀ ℓ sn, .loanShr ℓ sn ∈ B.entries → .loanShr ℓ sn ∈ B₀.entries) ∧
        (∀ ℓ ty, .borrowShr ℓ ty ∈ B.entries → .borrowShr ℓ ty ∈ B₀.entries) := fun B hB => by
      simp only [SymState.updateAbsEntries, List.mem_map] at hB
      rcases hB with ⟨B₀, hB₀, rfl⟩
      by_cases hid : (B₀.id == ancId) = true
      · have hBeq := dagEnd_findAbs?_eq_of_mem_unique hanc huniq hB₀ (beq_iff_eq.mp hid); subst hBeq
        refine ⟨B₀, hB₀, by simp [hid], by simp [hid], ?_, ?_, ?_, ?_⟩
        all_goals (intro _ _ h; simp only [hid, ↓reduceIte] at h; rw [hentries]; exact ed_upd_mem_helper h)
      · have hbf : (B₀.id == ancId) = false := Bool.eq_false_iff.mpr hid
        refine ⟨B₀, hB₀, by simp [hbf], by simp [hbf], ?_, ?_, ?_, ?_⟩
        all_goals (intro _ _ h; simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h; exact h)
    have hupd_fwd : ∀ B₀ ∈ Ω.abs, ∃ B ∈ (Ω.updateAbsEntries ancId (pre ++ suf)).abs,
        B.id = B₀.id ∧ B.parents = B₀.parents ∧ B.regions = B₀.regions ∧ B.canEnd = B₀.canEnd ∧
        (∀ ℓ ty, .loanMut ℓ ty ∈ B₀.entries → .loanMut ℓ ty ∈ B.entries) ∧
        (∀ ℓ v, .borrowMut ℓ v ∈ B₀.entries → .borrowMut ℓ v ∈ B.entries) ∧
        (∀ ℓ sn, .loanShr ℓ sn ∈ B₀.entries → .loanShr ℓ sn ∈ B.entries) ∧
        (∀ ℓ ty, .borrowShr ℓ ty ∈ B₀.entries → .borrowShr ℓ ty ∈ B.entries) := fun B₀ hB₀ => by
      refine ⟨if B₀.id == ancId then { B₀ with entries := pre ++ suf } else B₀,
        List.mem_map.mpr ⟨B₀, hB₀, rfl⟩, by split <;> rfl, by split <;> rfl, by split <;> rfl, by split <;> rfl,
        ?_, ?_, ?_, ?_⟩
      all_goals (intro _ _ h; by_cases hid : (B₀.id == ancId) = true)
      all_goals first
        | (simp only [hid, ↓reduceIte]; have hBeq := dagEnd_findAbs?_eq_of_mem_unique hanc huniq hB₀ (beq_iff_eq.mp hid);
           subst hBeq; rw [hentries] at h; exact ed_upd_mem_rev_helper (by simp) h)
        | (have hbf : (B₀.id == ancId) = false := Bool.eq_false_iff.mpr hid; simp [hbf, h])
    refine ⟨fun B hB => ?_, fun B₀ hB₀ => ?_, fun u v hu => ?_, hloc, hst⟩
    · obtain ⟨Bs, hBs, hid1, hcan1, hl1, hb1, hs1, hsh1⟩ := hbwd B hB
      obtain ⟨B₀, hB₀, hid0, hcan0, hl0, hb0, hs0, hsh0⟩ := hupd_bwd Bs hBs
      exact ⟨B₀, hB₀, hid0.trans hid1, hcan1.trans hcan0, fun _ _ h => hl0 _ _ (hl1 _ _ h), fun _ _ h => hb0 _ _ (hb1 _ _ h),
        fun _ _ h => hs0 _ _ (hs1 _ _ h), fun _ _ h => hsh0 _ _ (hsh1 _ _ h)⟩
    · obtain ⟨Bs, hBs, h1, h2, h3, h4, hl1, hb1, hs1, hsh1⟩ := hupd_fwd B₀ hB₀
      obtain ⟨B, hB, k1, k2, k3, k4, kl, kb, ks, ksh⟩ := hfwd Bs hBs
      exact ⟨B, hB, k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4,
        fun _ _ h => kl _ _ (hl1 _ _ h), fun _ _ h => kb _ _ (hb1 _ _ h),
        fun _ _ h => ks _ _ (hs1 _ _ h), fun _ _ h => ksh _ _ (hsh1 _ _ h)⟩
    · rcases han u v hu with hu' | ⟨ℓ, ty, hm, hv⟩ | ⟨ℓ, σ, ty, hm, hv⟩
      · exact Or.inl hu'
      · exact Or.inr (Or.inl ⟨ℓ, ty, .tail _ hm, hv⟩)
      · exact Or.inr (Or.inr ⟨ℓ, σ, ty, hm, hv⟩)

/-- Preserve `CharonWireCoherent` across `endAbsDag`. -/
theorem endAbsDag_wireCoherent
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω Ω_mid : SymState} {env_exec env' : SymExecEnv sc.ctx}
    {wit : CharonStateWit sc γt Ω env_exec}
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hwire : CharonWireCoherent Ω env_exec.innerOrigin wit.ectx)
    (hnd_abs : (Ω.abs.map RegionAbs.id).Nodup)
    (hio : env'.innerOrigin = env_exec.innerOrigin)
    (_hdisjSurv : ∀ C ∈ Ω.abs, aid ∈ C.parents → ∀ P ∈ Ω.abs, P.id ≠ aid → P.id ∈ C.parents →
      ∀ ℓ₀ v₀ ty₀, .borrowMut ℓ₀ v₀ ∈ P.entries → v₀.absBorrowMutPointeeTy? = some ty₀ →
      ty₀.hasBorrows = true →
      ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
      ∀ r ∈ C.regions, r ≠ .erased → ty₀.containsRegion r = true →
      env_exec.innerOrigin ℓ₀ = env_exec.innerOrigin os.1 → os.2.2.containsRegion r = false)
    (_horigLoanMut : ∀ os ∈ outSyms, ∀ P ∈ Ω.abs, aid ∈ P.parents →
      ∀ A_l ∈ Ω.abs, A_l.id ∈ P.parents → ∀ ℓ_m ty_m, .loanMut ℓ_m ty_m ∈ A_l.entries →
      env_exec.innerOrigin ℓ_m ≠ env_exec.innerOrigin os.1)
    (hflat_out : ∀ os ∈ outSyms, os.2.2.hasBorrows = false)
    (hnoAidBridge : ∀ C ∈ Ω.abs, aid ∈ C.parents → ∀ P_out ∈ Ω.abs, aid ∈ P_out.parents →
      ∀ o r τ_in τ_out, (o, r, τ_in) ∈ wit.ectx.innerIn C.id →
        (o, r, τ_out) ∈ wit.ectx.innerOut P_out.id → False) :
    let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
    let ectx' := dagEnd_ectx' wit.ectx aid childIds env_exec.innerOrigin outSyms
    CharonWireCoherent (Ω_mid.removeParentAll aid) env'.innerOrigin ectx' := by
  intro childIds ectx'
  rw [hio]
  have hAid := dagEnd_findAbs?_id hA
  have hA_mem := dagEnd_findAbs?_mem hA
  have hcan := (RegionAbs.canEndNow_iff A).mp hcanEnd
  have hnl := (RegionAbs.hasNoLoans_iff A).mp hcan.2.1
  obtain ⟨hbwd, hfwd, _, _, _⟩ := ed_release_entries_rel hrel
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
        have hp := (cntPerm_cons_removeAbs_of_findAbs? hA huniq).map RegionAbs.id |>.nodup_iff.mp hnd_abs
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
    clear hwire hfin_bwd hfin_fwd _hdisjSurv _horigLoanMut hnoAidBridge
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC x hx
    obtain ⟨C₀, hC₀, hid_c, hne_c, _, _, hpar_c, _, _⟩ := hfin_bwd C hC
    dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid] at hx
    simp only [beq_false_of_ne hne_c, Bool.false_eq_true, ↓reduceIte] at hx
    have ⟨hx_in, hnot_aid⟩ : x ∈ wit.ectx.outerPipeIn C₀.id ∧
        (aid ∈ C₀.parents → !(wit.ectx.outerPipeOut aid).contains x = true) := by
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
      have hmem_out : x ∈ wit.ectx.outerPipeOut aid := hAid ▸ hp_out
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
    have ⟨hm_in, hnot_routed⟩ : (o, r, τ) ∈ wit.ectx.innerIn C₀.id ∧
        (aid ∈ C₀.parents → !dagEnd_isRoutedInner env_exec.innerOrigin outSyms (o, r, τ) = true) := by
      split at hm
      · rename_i hc; obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
        exact ⟨hid_c ▸ hm1, fun _ => hm2⟩
      · rename_i hnc
        refine ⟨hid_c ▸ hm, fun hp => absurd ((hch_mem C.id).mpr ⟨C₀, hC₀, hid_c, hp⟩) hnc⟩
    obtain ⟨hr_c, hr_ne, hdisj⟩ := hwire.innerIn_backed C₀ hC₀ o r τ hm_in
    refine ⟨hreg_c ▸ hr_c, hr_ne, ?_⟩
    rcases hdisj with ⟨P₀, hP₀, hp_in, ℓ₀, v₀, ty₀, hbm, hpt, htb, horig, τ', hgb, hcompat⟩ |
        ⟨M₀, hM₀, hM_par, hsub⟩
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
        ℓ₀, v₀, ty₀, hbm_p ℓ₀ v₀ hbm, hpt, htb, horig, τ', hgb, hcompat⟩
    · have hM_ne : M₀.id ≠ aid := fun he => by
        have hMA := dagEnd_abs_eq_of_id_eq hnd_abs hM₀ hA_mem (he.trans hAid.symm)
        subst hMA
        rcases hsub with hce | ⟨P_out, hPo, τ_out, hPo_par, hPo_io, _⟩
        · rw [hcan.1] at hce; cases hce
        · exact hnoAidBridge C₀ hC₀ (he ▸ hM_par) P_out hPo (he ▸ hPo_par) o r τ τ_out hm_in hPo_io
      obtain ⟨M, hM, hid_m, _, _, hcan_m, _, _⟩ := hfin_fwd M₀ hM₀ hM_ne
      refine Or.inr ⟨M, hM, hid_m ▸ hpar_c ▸ List.mem_filter.mpr ⟨hM_par, bne_iff_ne.mpr hM_ne⟩, ?_⟩
      rcases hsub with hce | ⟨Po₀, hPo₀, τ_out, hPo_par, hPo_io, hcompat⟩
      · exact Or.inl (hcan_m.symm ▸ hce)
      · have hPo_ne : Po₀.id ≠ aid := fun he => by
          have hPA := dagEnd_abs_eq_of_id_eq hnd_abs hPo₀ hA_mem (he.trans hAid.symm)
          subst hPA; rw [hcan.2.2] at hPo_par; cases hPo_par
        obtain ⟨Po, hPo, hid_po, hpar_po, _, _, _, _⟩ := hfin_fwd Po₀ hPo₀ hPo_ne
        refine Or.inr ⟨Po, hPo, τ_out, hid_m ▸ hpar_po ▸ List.mem_filter.mpr ⟨hPo_par, bne_iff_ne.mpr hM_ne⟩, ?_, hcompat⟩
        dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid]
        rw [hid_po, beq_false_of_ne hPo_ne]; exact hPo_io
  · intro P hP o r τ hm
    obtain ⟨P₀, hP₀, hid_p, hne_p, hreg_p, _, hpar_p, _, _⟩ := hfin_bwd P hP
    dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid] at hm
    rw [beq_false_of_ne hne_p] at hm
    obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerOut_backed P₀ hP₀ o r τ (hid_p ▸ hm)
    refine ⟨hreg_p ▸ hr1, hr2, ?_⟩
    rcases hdisj with ⟨A_l0, hAl0, hpar_l0, ℓ, ty_in, hlm0, htb, horig, τ', hgb, hcompat⟩ |
        ⟨M₀, hM₀, hM_par, hsub⟩
    · have hAl_ne : A_l0.id ≠ aid := fun he => by
        have hAA := dagEnd_abs_eq_of_id_eq hnd_abs hAl0 hA_mem (he.trans hAid.symm)
        subst hAA; have hf := hnl (.loanMut ℓ ty_in) hlm0; simp [AbsProjEntry.isActiveLoan] at hf
      obtain ⟨A_l, hAl, hid_l, _, _, _, hlm_fwd, _⟩ := hfin_fwd A_l0 hAl0 hAl_ne
      exact Or.inl ⟨A_l, hAl, hid_l ▸ hpar_p ▸ List.mem_filter.mpr ⟨hpar_l0, bne_iff_ne.mpr hAl_ne⟩,
        ℓ, ty_in, hlm_fwd ℓ ty_in hlm0, htb, horig, τ', hgb, hcompat⟩
    · have hM_ne : M₀.id ≠ aid := fun he => by
        have hMA := dagEnd_abs_eq_of_id_eq hnd_abs hM₀ hA_mem (he.trans hAid.symm)
        subst hMA
        rcases hsub with hce | ⟨C_in, hCi, τ_in, hCi_par, hCi_in, _⟩
        · rw [hcan.1] at hce; cases hce
        · exact hnoAidBridge C_in hCi (he ▸ hCi_par) P₀ hP₀ (he ▸ hM_par) o r τ_in τ hCi_in (hid_p ▸ hm)
      obtain ⟨M, hM, hid_m, _, _, hcan_m, _, _⟩ := hfin_fwd M₀ hM₀ hM_ne
      refine Or.inr ⟨M, hM, hid_m ▸ hpar_p ▸ List.mem_filter.mpr ⟨hM_par, bne_iff_ne.mpr hM_ne⟩, ?_⟩
      rcases hsub with hce | ⟨Ci₀, hCi₀, τ_in, hCi_par, hCi_in, hcompat⟩
      · exact Or.inl (hcan_m.symm ▸ hce)
      · have hCi_ne : Ci₀.id ≠ aid := fun he => by
          have hCA := dagEnd_abs_eq_of_id_eq hnd_abs hCi₀ hA_mem (he.trans hAid.symm)
          subst hCA; rw [hcan.2.2] at hCi_par; cases hCi_par
        obtain ⟨Ci, hCi, hid_ci, hpar_ci, _, _, _, _⟩ := hfin_fwd Ci₀ hCi₀ hCi_ne
        refine Or.inr ⟨Ci, hCi, τ_in, hid_m ▸ hpar_ci ▸ List.mem_filter.mpr ⟨hCi_par, bne_iff_ne.mpr hM_ne⟩, ?_, hcompat⟩
        dsimp only [ectx', dagEnd_ectx', EdgeResCtx.clearAbs, dagEnd_ectx_mid]
        rw [hid_ci, beq_false_of_ne hCi_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hnr_flat : dagEnd_isRoutedInner env_exec.innerOrigin outSyms (o, r, τ_in) = false := by
          dsimp only [dagEnd_isRoutedInner]; rw [List.any_eq_false]
          intro os hos; simp [hflat_out os hos]
        split
        · exact List.mem_filter.mpr ⟨hCi_in, by simp [hnr_flat]⟩
        · exact hCi_in
  · intro A₁ hA₁ ℓ₁ ty₁ hl1 A₂ hA₂ ℓ₂ ty₂ hl2 heq
    obtain ⟨A₁₀, hA₁₀, _, _, _, _, _, hl1_b, _⟩ := hfin_bwd A₁ hA₁
    obtain ⟨A₂₀, hA₂₀, _, _, _, _, _, hl2_b, _⟩ := hfin_bwd A₂ hA₂
    exact hwire.loanMut_origin_ty_compat A₁₀ hA₁₀ ℓ₁ ty₁ (hl1_b ℓ₁ ty₁ hl1)
      A₂₀ hA₂₀ ℓ₂ ty₂ (hl2_b ℓ₂ ty₂ hl2) heq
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

/-- Preserve `RootLoanMapInj` across `endAbsDag` (on `Ω.crateStaticView sglob`). -/
theorem endAbsDag_rootLoanMapInj {ext : ExtSigEnv} {sglob : StaticGlobalEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (_hA : Ω.findAbs? aid = some A)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hinj : RootLoanMapInj ext (Ω.crateStaticView sglob) sglob L) :
    RootLoanMapInj ext ((Ω_mid.removeParentAll aid).crateStaticView sglob) sglob L := by
  obtain ⟨hbwd, _, han, hloc, hst⟩ := ed_release_entries_rel hrel
  have hsubHoleShr : ∀ ℓ, SymHoleHostedLoanShr (Ω_mid.removeParentAll aid) ℓ → SymHoleHostedLoanShr Ω ℓ := by
    rintro ℓ ⟨h, sn, hr⟩
    cases h with
    | localHole x C =>
      simp only [SymHole.read?] at hr
      cases hx : (Ω_mid.removeParentAll aid).getLocal? x <;> simp [hx] at hr
      rename_i s; cases s <;> simp at hr
      rename_i vx
      have hx0 : Ω.getLocal? x = some (.live vx) :=
        (hloc x (.live vx)).mp (by simpa [SymState.removeParentAll, SymState.getLocal?] using hx)
      exact ⟨.localHole x C, sn, by simp [SymHole.read?, hx0, hr]⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hr
      cases hu : (Ω_mid.removeParentAll aid).getAnon? u <;> simp [hu] at hr
      rename_i vu
      rcases han u vu (by simpa [SymState.removeParentAll, SymState.getAnon?] using hu) with
        hu0 | ⟨ℓ', ty', _, rfl⟩ | ⟨ℓ', σ', ty', _, rfl⟩
      · have hu_orig : Ω.getAnon? u = some vu := by simpa [SymState.removeAbs, SymState.getAnon?] using hu0
        exact ⟨.anonHole u C, sn, by simp [SymHole.read?, hu_orig, hr]⟩
      · cases C <;> simp [SymValCtx.extract?] at hr
      · cases C with
        | hole => simp [SymValCtx.extract?] at hr
        | borrowMut _ C' =>
          simp only [SymValCtx.extract?] at hr; split at hr <;> try cases hr
          dsimp only [SymVal.mkSym] at hr
          split at hr <;> cases C' <;> simp [SymValCtx.extract?] at hr
        | _ => simp [SymValCtx.extract?] at hr
  have hsubHoleMut : ∀ ℓ, SymHoleHostedLoanMut (Ω_mid.removeParentAll aid) ℓ → SymHoleHostedLoanMut Ω ℓ := by
    rintro ℓ ⟨h, ty, hr⟩
    cases h with
    | localHole x C =>
      simp only [SymHole.read?] at hr
      cases hx : (Ω_mid.removeParentAll aid).getLocal? x <;> simp [hx] at hr
      rename_i s; cases s <;> simp at hr
      rename_i vx
      have hx0 : Ω.getLocal? x = some (.live vx) :=
        (hloc x (.live vx)).mp (by simpa [SymState.removeParentAll, SymState.getLocal?] using hx)
      exact ⟨.localHole x C, ty, by simp [SymHole.read?, hx0, hr]⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hr
      cases hu : (Ω_mid.removeParentAll aid).getAnon? u <;> simp [hu] at hr
      rename_i vu
      rcases han u vu (by simpa [SymState.removeParentAll, SymState.getAnon?] using hu) with
        hu0 | ⟨ℓ', ty', _, rfl⟩ | ⟨ℓ', σ', ty', _, rfl⟩
      · have hu_orig : Ω.getAnon? u = some vu := by simpa [SymState.removeAbs, SymState.getAnon?] using hu0
        exact ⟨.anonHole u C, ty, by simp [SymHole.read?, hu_orig, hr]⟩
      · cases C <;> simp [SymValCtx.extract?] at hr
      · cases C with
        | hole => simp [SymValCtx.extract?] at hr
        | borrowMut _ C' =>
          simp only [SymValCtx.extract?] at hr; split at hr <;> try cases hr
          dsimp only [SymVal.mkSym] at hr
          split at hr <;> cases C' <;> simp [SymValCtx.extract?] at hr
        | _ => simp [SymValCtx.extract?] at hr
  have hsubExt : ∀ ℓ, ExtMutInNonEndAbs ext (Ω_mid.removeParentAll aid) ℓ → ExtMutInNonEndAbs ext Ω ℓ := by
    rintro ℓ ⟨hm, B, hB, hcan, hbm⟩
    simp only [SymState.removeParentAll, List.mem_map] at hB
    rcases hB with ⟨Bm, hBm, rfl⟩
    obtain ⟨Br, hBr, _, hcan_r, _, hb, hs, _⟩ := hbwd Bm hBm
    refine ⟨hm, Br, (List.mem_filter.mp hBr).1, hcan_r ▸ hcan, ?_⟩
    simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hbm ⊢
    rcases hbm with ⟨e, he, hce⟩
    have he' : e ∈ Bm.entries := by simpa [RegionAbs.removeParent] using he
    cases e with
    | borrowMut ℓ' v => exact ⟨.borrowMut ℓ' v, hb ℓ' v he', hce⟩
    | loanShr ℓ' sn => exact ⟨.loanShr ℓ' sn, hs ℓ' sn he', hce⟩
    | _ => simp [AbsProjEntry.containsBorrowMut] at hce
  have hst_fin : (Ω_mid.removeParentAll aid).staticLoans = Ω.staticLoans := by
    apply Std.ExtTreeMap.ext_getElem?; intro ℓ
    simpa [SymState.removeParentAll, SymState.removeAbs, SymState.getStaticLoan?] using hst ℓ
  have hst_cv : ((Ω_mid.removeParentAll aid).crateStaticView sglob).staticLoans =
      (Ω.crateStaticView sglob).staticLoans := by
    dsimp only [SymState.crateStaticView]; rw [hst_fin]
  refine os_rootLoanMapInj_of_sub hinj (fun ℓ ty hs => by simpa [SymState.getStaticLoan?, hst_cv] using hs)
    (fun ℓ hr => ?_) (fun ℓ hns => ?_)
  · rcases hr with ⟨h, sn, hr⟩ | h2 | ⟨h, ty, hr⟩ | h4
    · have hr' : h.read? (Ω_mid.removeParentAll aid) = some (.loanShr ℓ sn) := by
        cases h <;> simpa [SymHole.read?] using hr
      obtain ⟨h', sn', hr0⟩ := hsubHoleShr ℓ ⟨h, sn, hr'⟩
      exact Or.inl ⟨h', sn', by cases h' <;> simpa [SymHole.read?] using hr0⟩
    · exact Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hst_cv] using h2))
    · have hr' : h.read? (Ω_mid.removeParentAll aid) = some (.loanMut ℓ ty) := by
        cases h <;> simpa [SymHole.read?] using hr
      obtain ⟨h', ty', hr0⟩ := hsubHoleMut ℓ ⟨h, ty, hr'⟩
      exact Or.inr (Or.inr (Or.inl ⟨h', ty', by cases h' <;> simpa [SymHole.read?] using hr0⟩))
    · exact Or.inr (Or.inr (Or.inr (hsubExt ℓ h4)))
  · rcases hns with ⟨h, sn, hr⟩ | ⟨h, ty, hr⟩ | h3
    · have hr' : h.read? (Ω_mid.removeParentAll aid) = some (.loanShr ℓ sn) := by
        cases h <;> simpa [SymHole.read?] using hr
      obtain ⟨h', sn', hr0⟩ := hsubHoleShr ℓ ⟨h, sn, hr'⟩
      exact Or.inl ⟨h', sn', by cases h' <;> simpa [SymHole.read?] using hr0⟩
    · have hr' : h.read? (Ω_mid.removeParentAll aid) = some (.loanMut ℓ ty) := by
        cases h <;> simpa [SymHole.read?] using hr
      obtain ⟨h', ty', hr0⟩ := hsubHoleMut ℓ ⟨h, ty, hr'⟩
      exact Or.inr (Or.inl ⟨h', ty', by cases h' <;> simpa [SymHole.read?] using hr0⟩)
    · exact Or.inr (Or.inr (hsubExt ℓ h3))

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
    refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩ <;> · dsimp only; split <;> rfl
  | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih => exact ih

private theorem ed_upd_mem_helper_sub {e : AbsProjEntry} {pre suf : List AbsProjEntry} {e_rm : AbsProjEntry}
    (h : e ∈ pre ++ suf) : e ∈ pre ++ [e_rm] ++ suf := by
  rcases List.mem_append.mp h with hp | hs
  · exact List.mem_append_left _ (List.mem_append_left _ hp)
  · exact List.mem_append_right _ hs

theorem ed_release_abs_entries_sub_of_flat {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁)
    (hflat_out : ∀ os ∈ outSyms, os.2.2.hasBorrows = false) :
    ∀ B ∈ Ω₁.abs, ∃ B₀ ∈ Ω₀.abs, B₀.id = B.id ∧ ∀ e ∈ B.entries, e ∈ B₀.entries := by
  induction hrel with
  | nil _ => intro B hB; exact ⟨B, hB, rfl, fun _ h => h⟩
  | borrowShr _ _ ih => exact ih hflat_out
  | @borrowMut Ω _ _ _ ty _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro B hB
    obtain ⟨B₀, hB₀, hid, he⟩ := ih (fun os hos => hflat_out os (.tail _ hos)) B hB
    have htb : ty.hasBorrows = false := hflat_out _ (.head _)
    simp only [htb, Bool.false_eq_true, ↓reduceIte, SymState.setAnon] at hB₀
    exact ⟨B₀, hB₀, hid, he⟩
  | @projBorrows Ω _ _ _ _ _ _ _ _ _ ancId A_anc pre suf hanc huniq hent _ _ _ _ ih
  | @symProjBorrow Ω _ _ _ _ _ _ _ _ _ ancId A_anc pre suf hanc huniq hent _ _ _ _ ih =>
    intro B hB
    obtain ⟨Bm, hBm, hid, he⟩ := ih hflat_out B hB
    simp only [SymState.updateAbsEntries, List.mem_map] at hBm
    rcases hBm with ⟨B₀, hB₀, rfl⟩
    by_cases hbid : (B₀.id == ancId) = true
    · have hid₀ : B₀.id = B.id := by simpa [hbid] using hid
      have hBeq := dagEnd_findAbs?_eq_of_mem_unique hanc huniq hB₀ (beq_iff_eq.mp hbid)
      subst hBeq
      refine ⟨B₀, hB₀, hid₀, fun e hm => ?_⟩
      have hm' := he e hm
      simp only [hbid, ↓reduceIte] at hm'
      rw [hent]; exact ed_upd_mem_helper_sub hm'
    · have hid₀ : B₀.id = B.id := by simpa [Bool.eq_false_iff.mpr hbid] using hid
      refine ⟨B₀, hB₀, hid₀, fun e hm => ?_⟩
      have hm' := he e hm
      simp only [Bool.eq_false_iff.mpr hbid, Bool.false_eq_true, ↓reduceIte] at hm'
      exact hm'

theorem ed_release_outSyms_disj_fin_abs {allowNested : Bool} {aid : AbsId}
    {Ω₀ Ω₁ : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω₀ es outSyms projLinks Ω₁)
    (hflat_out : ∀ os ∈ outSyms, os.2.2.hasBorrows = false) :
    ∀ B ∈ Ω₁.abs, ∀ e ∈ B.entries, ∀ os ∈ outSyms, e.containsSym os.2.1 = false := by
  induction hrel with
  | nil _ => intro _ _ _ _ _ h; cases h
  | borrowShr _ _ ih => exact ih hflat_out
  | @borrowMut Ω _ ℓ _ ty _ _ _ u σ _ _ _ _ hfs _ _ hrest ih =>
    intro B hB e he os hos
    have htb : ty.hasBorrows = false := hflat_out _ (.head _)
    rcases List.mem_cons.mp hos with rfl | htl
    · obtain ⟨B₀, hB₀, _, hsub⟩ := ed_release_abs_entries_sub_of_flat hrest
        (fun x hx => hflat_out x (.tail _ hx)) B hB
      simp only [htb, Bool.false_eq_true, ↓reduceIte, SymState.setAnon] at hB₀
      cases hc : e.containsSym σ with
      | false => rfl
      | true => exact absurd (Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, hsub e he, hc⟩⟩)) hfs
    · exact ih (fun x hx => hflat_out x (.tail _ hx)) B hB e he os htl
  | projBorrows _ _ _ _ _ _ _ ih | symProjBorrow _ _ _ _ _ _ _ ih => exact ih hflat_out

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
    rintro ⟨C, snap, hex⟩
    cases C with
    | tuple pre C' post =>
      simp only [SymValCtx.extract?, Option.bind_eq_some_iff] at hex
      rcases hex with ⟨mid, hm, hex'⟩; rw [matchListAround?_eq_some_iff] at hm
      rw [findLoanShrInVal?, Option.isSome_map]
      exact ed_findLoanShrInList?_isSome fs ih ⟨mid, by rw [hm]; simp, C', snap, hex'⟩
    | _ => simp [SymValCtx.extract?] at hex
  | variant tyId vid disc fs ih =>
    rintro ⟨C, snap, hex⟩
    cases C with
    | variant _ _ _ pre C' post =>
      simp only [SymValCtx.extract?] at hex; split at hex <;> try cases hex
      simp only [Option.bind_eq_some_iff] at hex
      rcases hex with ⟨mid, hma, hex'⟩; rw [matchListAround?_eq_some_iff] at hma
      rw [findLoanShrInVal?, Option.isSome_map]
      exact ed_findLoanShrInList?_isSome fs ih ⟨mid, by rw [hma]; simp, C', snap, hex'⟩
    | _ => simp [SymValCtx.extract?] at hex
  | array elemTy es ih =>
    rintro ⟨C, snap, hex⟩
    cases C with
    | array _ pre C' post =>
      simp only [SymValCtx.extract?] at hex; split at hex <;> try cases hex
      simp only [Option.bind_eq_some_iff] at hex
      rcases hex with ⟨mid, hma, hex'⟩; rw [matchListAround?_eq_some_iff] at hma
      rw [findLoanShrInVal?, Option.isSome_map]
      exact ed_findLoanShrInList?_isSome es ih ⟨mid, by rw [hma]; simp, C', snap, hex'⟩
    | _ => simp [SymValCtx.extract?] at hex
  | slice elemTy es ih =>
    rintro ⟨C, snap, hex⟩
    cases C with
    | slice _ pre C' post =>
      simp only [SymValCtx.extract?] at hex; split at hex <;> try cases hex
      simp only [Option.bind_eq_some_iff] at hex
      rcases hex with ⟨mid, hma, hex'⟩; rw [matchListAround?_eq_some_iff] at hma
      rw [findLoanShrInVal?, Option.isSome_map]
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
    intro C₁ C₂ s₁ s₂ hcnt h1 h2
    cases C₁ with
    | tuple pre₁ C₁' post₁ => cases C₂ with
      | tuple pre₂ C₂' post₂ =>
        rw [show (shrLoansInVal (.tuple fs)).count ℓ = (fs.map fun f => (shrLoansInVal f).count ℓ).sum from by
          rw [shrLoansInVal, collectInVal_tuple, count_flatMap_eq_sum]] at hcnt
        exact hlist fs pre₁ pre₂ post₁ post₂ C₁' C₂' s₁ s₂ hcnt ih h1 h2
      | _ => simp [SymValCtx.extract?] at h2
    | _ => simp [SymValCtx.extract?] at h1
  | variant _ _ _ fs ih =>
    intro C₁ C₂ s₁ s₂ hcnt h1 h2
    cases C₁ with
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
    intro C₁ C₂ s₁ s₂ hcnt h1 h2
    cases C₁ with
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
    intro C₁ C₂ s₁ s₂ hcnt h1 h2
    cases C₁ with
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

private theorem ed_read?_unique_loanShr_snap {Ω : SymState} (huniq : Ω.UniqueLoanDefs)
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
      rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
      exact ⟨.inr (.inr e), v, C, ⟨A, dagEnd_findAbs?_mem hfa, List.mem_of_getElem? he, hv⟩, hex⟩
  obtain ⟨tag₁, v₁, C₁, hm₁, hex₁⟩ := hroot t₁ s₁ ht₁ hr₁
  obtain ⟨tag₂, v₂, C₂, hm₂, hex₂⟩ := hroot t₂ s₂ ht₂ hr₂
  have hc_pos : ∀ v C s, SymValCtx.extract? C v = some (.loanShr ℓ s) → 1 ≤ (shrLoansInVal v).count ℓ :=
    fun v C s hex => List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (ed_containsLoanShr_of_extract C v s hex))
  have hall_le : Ω.allLoanDefs.count ℓ =
      (Ω.locals.toList.map fun p => p.2.mutLoans.count ℓ).sum +
      (Ω.anons.toList.map fun p => (mutLoansInVal p.2).count ℓ).sum +
      (Ω.abs.map fun A => (mutLoansInAbs A).count ℓ).sum +
      ((Ω.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum +
       (Ω.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum +
       (if (Ω.getStaticLoan? ℓ).isSome then 1 else 0) +
       (Ω.abs.map fun A => (shrLoansInAbs A).count ℓ).sum) := by
    rw [SymState.count_allLoanDefs_eq]; simp only [count_flatMap_eq_sum]
  have huniq_le := (nodup_iff_count_le_one Ω.allLoanDefs).mp huniq ℓ
  rw [hall_le] at huniq_le
  have hc1 := hc_pos v₁ C₁ s₁ hex₁
  have hc2 := hc_pos v₂ C₂ s₂ hex₂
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
      dsimp only at htwo
      have h1s : (LocalSlot.live v₁).shrLoans = shrLoansInVal v₁ := rfl
      have h2s : (LocalSlot.live v₂).shrLoans = shrLoansInVal v₂ := rfl
      rw [h1s, h2s] at htwo; omega
  · have := hloc_le hm₁; have := han_le hm₂; omega
  · rcases hm₂ with ⟨A₂, hA₂, he₂, hv₂⟩
    have := hloc_le hm₁; have := habs_le hA₂ he₂; have := hmem_abs hA₂ he₂ hv₂; omega
  · have := han_le hm₁; have := hloc_le hm₂; omega
  · by_cases heq : u₁ = u₂
    · subst heq; dsimp only at hm₁ hm₂; rw [hm₁] at hm₂; cases hm₂
      exact ed_shrLoansInVal_unique_snap v₁ C₁ C₂ s₁ s₂ (by have := han_le hm₁; omega) hex₁ hex₂
    · have htwo := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ)
        ((Ω.getAnon?_eq_some_iff_mem_toList u₁ _).mp hm₁) ((Ω.getAnon?_eq_some_iff_mem_toList u₂ _).mp hm₂)
        (fun h => heq (Prod.mk.inj h).1)
      dsimp only at htwo; omega
  · rcases hm₂ with ⟨A₂, hA₂, he₂, hv₂⟩
    have := han_le hm₁; have := habs_le hA₂ he₂; have := hmem_abs hA₂ he₂ hv₂; omega
  · rcases hm₁ with ⟨A₁, hA₁, he₁, hv₁⟩
    have := hloc_le hm₂; have := habs_le hA₁ he₁; have := hmem_abs hA₁ he₁ hv₁; omega
  · rcases hm₁ with ⟨A₁, hA₁, he₁, hv₁⟩
    have := han_le hm₂; have := habs_le hA₁ he₁; have := hmem_abs hA₁ he₁ hv₁; omega
  · rcases hm₁ with ⟨A₁, hA₁, he₁, hv₁⟩; rcases hm₂ with ⟨A₂, hA₂, he₂, hv₂⟩
    have ha1 := habs_le hA₁ he₁; have hm1 := hmem_abs hA₁ he₁ hv₁
    by_cases hAeq : A₁ = A₂
    · subst hAeq
      by_cases heeq : e₁ = e₂
      · subst heeq; rw [hv₁] at hv₂; cases hv₂
        exact ed_shrLoansInVal_unique_snap v₁ C₁ C₂ s₁ s₂ (by omega) hex₁ hex₂
      · have htwo := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun e => (shrLoansInAbsEntry e).count ℓ) he₁ he₂ heeq
        have hm2 := hmem_abs hA₁ he₂ hv₂
        have ha1_eq : (shrLoansInAbs A₁).count ℓ = (A₁.entries.map fun e => (shrLoansInAbsEntry e).count ℓ).sum := by
          rw [shrLoansInAbs, count_flatMap_eq_sum]
        omega
    · have htwo := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun A => (shrLoansInAbs A).count ℓ) hA₁ hA₂ hAeq
      have ha2 := habs_le hA₂ he₂; have hm2 := hmem_abs hA₂ he₂ hv₂; omega

private theorem ed_findLoanShr?_isSome_of_has {Ω : SymState} {ℓ : LLBC.Loan} {snap : SymVal}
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
      · rename_i heq₃
        exfalso
        rcases hhas with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, hfa, e, he, v, C, hv, hex⟩
        · have hf := List.findSome?_eq_none_iff.mp ‹_› (x, LocalSlot.live v)
            ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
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

private theorem ed_target_read?_clean {aid : AbsId} {Ω Ω_mid : SymState} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)} {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hflat_out : ∀ os ∈ outSyms, os.2.2.hasBorrows = false)
    {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hr : t.read? (Ω_mid.removeParentAll aid) = some (.loanShr ℓ snap)) :
    ∀ σ, snap.containsSym σ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ := by
  let Ω_fin := Ω_mid.removeParentAll aid
  change t.read? Ω_fin = some (.loanShr ℓ snap) at hr
  have hloc_eq : Ω_fin.locals = Ω.locals := (ed_release_locals_staticLoans_eq hrel).1
  obtain ⟨_, _, han, _, _⟩ := ed_release_entries_rel hrel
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
      rw [SymValCtx.extract?_eq_some_iff] at hr; rw [hr] at hx0
      exact ed_release_outSyms_disj_local hrel (by simpa [SymState.removeAbs, SymState.getLocal?] using hx0)
        (ed_plug_containsSym C (.loanShr ℓ snap) hcon_ls)
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω_fin.getAnon? u <;> simp [hu] at hr
      rename_i vu
      have hu_mid : Ω_mid.getAnon? u = some vu := by simpa [Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu
      rcases han u vu hu_mid with hu0 | ⟨ℓ', ty', _, rfl⟩ | ⟨ℓ', σ', ty', hos, rfl⟩
      · rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
        exact ed_release_outSyms_disj_anon hrel hu0 (ed_plug_containsSym C (.loanShr ℓ snap) hcon_ls)
      · cases C <;> simp [SymValCtx.extract?] at hr
      · cases C with
        | hole => simp [SymValCtx.extract?] at hr
        | borrowMut _ C' =>
          simp only [SymValCtx.extract?] at hr; split at hr <;> try cases hr
          dsimp only [SymVal.mkSym] at hr; rw [hflat_out _ hos] at hr
          simp only [Bool.false_eq_true, ↓reduceIte] at hr
          cases C' <;> simp [SymValCtx.extract?] at hr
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
    have hcv : v.containsSym σ = true := by
      rw [SymValCtx.extract?_eq_some_iff.mp hex]; exact ed_plug_containsSym C (.loanShr ℓ snap) hcon_ls
    have hce : e.containsSym σ = true := by
      cases e <;> simp only [AbsProjEntry.val?, Option.some.injEq] at hv <;> try contradiction
      all_goals (subst hv; simpa [AbsProjEntry.containsSym, SymVal.containsSym] using hcv)
    intro p hp heq; subst heq
    have hfalse := ed_release_outSyms_disj_fin_abs hrel hflat_out Bm hBm e he_m p hp
    rw [hfalse] at hce; cases hce

theorem ed_findLoanShr_pres {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hwf : PartialStateWF krate Ω) (hwf_fin : PartialStateWF krate (Ω_mid.removeParentAll aid))
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hflat_out : ∀ os ∈ outSyms, os.2.2.hasBorrows = false)
    {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hread : t.read? Ω = some (.loanShr ℓ snap)) :
    ∃ t' : SymReadTarget,
      findLoanShr? (Ω_mid.removeParentAll aid) ℓ = some t' ∧ t'.isHoleTarget = true ∧
      t'.read? (Ω_mid.removeParentAll aid) = some (.loanShr ℓ snap) ∧
      (∀ σ, snap.containsSym σ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ) := by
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
  have hstatic_none : Ω_fin.getStaticLoan? ℓ = none := by
    cases hst : Ω_fin.getStaticLoan? ℓ with
    | none => rfl
    | some staticTy =>
      exfalso
      have hall : Ω_fin.allLoanDefs.count ℓ =
          (Ω_fin.locals.toList.map fun p => p.2.mutLoans.count ℓ).sum +
          (Ω_fin.anons.toList.map fun p => (mutLoansInVal p.2).count ℓ).sum +
          (Ω_fin.abs.map fun A => (mutLoansInAbs A).count ℓ).sum +
          ((Ω_fin.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum +
           (Ω_fin.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum +
           (if (Ω_fin.getStaticLoan? ℓ).isSome then 1 else 0) +
           (Ω_fin.abs.map fun A => (shrLoansInAbs A).count ℓ).sum) := by
        rw [SymState.count_allLoanDefs_eq]; simp only [count_flatMap_eq_sum]
      have huniq_le := (nodup_iff_count_le_one Ω_fin.allLoanDefs).mp hwf_fin.uniqueLoanDefs ℓ
      rw [hall, hst] at huniq_le
      rcases hhas with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, _, e, he, v, C, hv, hex⟩
      · have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (ed_containsLoanShr_of_extract C v snap hex))
        have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ)
          ((Ω_fin.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
        simp [LocalSlot.shrLoans] at huniq_le hle; omega
      · have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (ed_containsLoanShr_of_extract C v snap hex))
        have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ)
          ((Ω_fin.getAnon?_eq_some_iff_mem_toList u v).mp hu)
        simp at huniq_le hle; omega
      · have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (ed_containsLoanShr_of_extract C v snap hex))
        have ha := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB
        have he1 : (shrLoansInAbsEntry e).count ℓ ≤ (shrLoansInAbs B).count ℓ := by
          rw [shrLoansInAbs, count_flatMap_eq_sum]; exact ProjCoverageWF.cntLe_sum_of_mem (f := fun a => (shrLoansInAbsEntry a).count ℓ) he
        have hle : (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := by
          cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> (simp [shrLoansInAbsEntry]; try omega)
        simp at huniq_le; omega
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
    exact ⟨t', ht', ht'_hole, hr'_snap, ed_target_read?_clean hrel hflat_out ht'_hole hr'_snap⟩
  · rw [hst'] at hstatic_none; cases hstatic_none

theorem ed_hole_read?_fin_orig {allowNested : Bool} {aid : AbsId}
    {Ω Ω_mid : SymState} {es : List AbsProjEntry}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid (Ω.removeAbs aid) es outSyms projLinks Ω_mid)
    (hflat_out : ∀ os ∈ outSyms, os.2.2.hasBorrows = false)
    {h_l : SymHole} {ℓ : LLBC.Loan} {snap : SymVal}
    (hr : h_l.read? (Ω_mid.removeParentAll aid) = some (.loanShr ℓ snap)) :
    h_l.read? Ω = some (.loanShr ℓ snap) ∧
    (∀ σ, snap.containsSym σ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ) := by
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
    rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
    exact ed_release_outSyms_disj_local hrel (by simpa [SymState.removeAbs, SymState.getLocal?] using hx0)
      (ed_plug_containsSym C (.loanShr ℓ snap) (hcon_ls σ hcon))
  | anonHole u C =>
    simp only [SymHole.read?] at hr ⊢
    cases hu : (Ω_mid.removeParentAll aid).getAnon? u <;> simp [hu] at hr
    rename_i vu
    have hu_mid : Ω_mid.getAnon? u = some vu := by simpa [SymState.removeParentAll, SymState.getAnon?] using hu
    rcases han u vu hu_mid with hu0 | ⟨ℓ', ty', _, rfl⟩ | ⟨ℓ', σ', ty', hos, rfl⟩
    · have hu_orig : Ω.getAnon? u = some vu := by simpa [SymState.removeAbs, SymState.getAnon?] using hu0
      refine ⟨by simp [hu_orig, hr], fun σ hcon => ?_⟩
      rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
      exact ed_release_outSyms_disj_anon hrel hu0 (ed_plug_containsSym C (.loanShr ℓ snap) (hcon_ls σ hcon))
    · cases C <;> simp [SymValCtx.extract?] at hr
    · cases C with
      | hole => simp [SymValCtx.extract?] at hr
      | borrowMut _ C' =>
        simp only [SymValCtx.extract?] at hr; split at hr <;> try cases hr
        dsimp only [SymVal.mkSym] at hr; rw [hflat_out _ hos] at hr
        simp only [Bool.false_eq_true, ↓reduceIte] at hr; cases C' <;> simp [SymValCtx.extract?] at hr
      | _ => simp [SymValCtx.extract?] at hr

mutual
  private theorem ed_evalSymVal_gen {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {outSyms : List (LLBC.Loan × SymId × SymTy)} {Γ₀ Γ' : SymValEnv ctx}
      (hfind_hole : ∀ ℓ (t : SymReadTarget) snap,
        t.isHoleTarget = true →
        t.read? Ω₁ = some (.loanShr ℓ snap) →
        ∃ t' : SymReadTarget,
          findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
          t'.read? Ω₂ = some (.loanShr ℓ snap) ∧
          (∀ σ, snap.containsSym σ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ))
      (hstat_eq : ∀ ℓ ty_s, (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) →
        Ω₁.getStaticLoan? ℓ = some ty_s → Ω₂.getStaticLoan? ℓ = some ty_s)
      (hpres : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = Γ₀ σ τ)
      (hpres_stat : Γ'.stat = Γ₀.stat) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₀ v τ a →
        (∀ σ, v.containsSym σ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ) →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ' v τ a
    | _, _, _, .bool b, _ => .bool b
    | _, _, _, .uint uty n u hu, _ => .uint uty n u hu
    | _, _, _, .sint ity n i hi, _ => .sint ity n i hi
    | _, _, _, .char c, _ => .char c
    | _, _, _, .fnDef hfp heq, _ => .fnDef hfp heq
    | _, _, _, .boxDerefPtr heqTy heq, _ => .boxDerefPtr heqTy heq
    | _, _, _, .sym hget heqTy heq, hfr =>
      .sym ((hpres _ _ (hfr _ (by simp [SymVal.containsSym]))).trans hget) heqTy heq
    | _, _, _, .symB hget heqTy heq, hfr =>
      .symB ((hpres _ _ (hfr _ (by simp [SymVal.containsSym]))).trans hget) heqTy heq
    | _, _, _, .symSliceAsArray hget heqTy heq, hfr =>
      .symSliceAsArray ((hpres _ _ (hfr _ (by simp [SymVal.containsSym]))).trans hget) heqTy heq
    | _, _, _, .symBSliceAsArray hget heqTy heq, hfr =>
      .symBSliceAsArray ((hpres _ _ (hfr _ (by simp [SymVal.containsSym]))).trans hget) heqTy heq
    | _, _, _, .box hinner, hfr =>
      .box (ed_evalSymVal_gen hfind_hole hstat_eq hpres hpres_stat hinner
        (fun σ hs => hfr σ (by simpa [SymVal.containsSym] using hs)))
    | _, _, _, .borrowMut hinner, hfr =>
      .borrowMut (ed_evalSymVal_gen hfind_hole hstat_eq hpres hpres_stat hinner
        (fun σ hs => hfr σ (by simpa [SymVal.containsSym] using hs)))
    | _, _, _, .borrowShrLocal _ ht hread hsnap, _ => by
      obtain ⟨t', hfind', ht', hread', hfr_sn⟩ := hfind_hole _ _ _ ht hread
      exact .borrowShrLocal hfind' ht' hread' (ed_evalSymVal_gen hfind_hole hstat_eq hpres hpres_stat hsnap hfr_sn)
    | _, _, _, .borrowRes _ ht hread hsnap, _ => by
      obtain ⟨t', hfind', ht', hread', hfr_sn⟩ := hfind_hole _ _ _ ht hread
      exact .borrowRes hfind' ht' hread' (ed_evalSymVal_gen hfind_hole hstat_eq hpres hpres_stat hsnap hfr_sn)
    | _, _, _, .borrowShrStatic hsglob hloan heqTy heq, _ => .borrowShrStatic hsglob hloan heqTy heq
    | _, _, _, .borrowShrDynStatic hstat hnotGlob hget heqTy heq, _ =>
      .borrowShrDynStatic (hstat_eq _ _ hnotGlob hstat) hnotGlob (hpres_stat ▸ hget) heqTy heq
    | _, _, _, .loanShr hsnap, hfr =>
      .loanShr (ed_evalSymVal_gen hfind_hole hstat_eq hpres hpres_stat hsnap
        (fun σ hs => hfr σ (by simp [SymVal.containsSym, hs])))
    | _, _, _, .array heqTy hlen helems, hfr =>
      .array heqTy hlen (ed_evalSymValList_gen hfind_hole hstat_eq hpres hpres_stat helems fun e he σ hs =>
        hfr σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩))
    | _, _, _, .slice heqTy helems, hfr =>
      .slice heqTy (ed_evalSymValList_gen hfind_hole hstat_eq hpres hpres_stat helems fun e he σ hs =>
        hfr σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩))
    | _, _, _, .arrayAsSlice heqTy helems, hfr =>
      .arrayAsSlice heqTy (ed_evalSymValList_gen hfind_hole hstat_eq hpres hpres_stat helems fun e he σ hs =>
        hfr σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩))
    | _, _, _, .sliceAsArray heqTy hlen helems, hfr =>
      .sliceAsArray heqTy hlen (ed_evalSymValList_gen hfind_hole hstat_eq hpres hpres_stat helems fun e he σ hs =>
        hfr σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩))
    | _, _, _, .tuple htup heq ha, hfr =>
      .tuple (ed_evalSymValTuple_gen hfind_hole hstat_eq hpres hpres_stat htup fun v hv σ hs =>
        hfr σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨v, hv, hs⟩)) heq ha
    | _, _, _, .pattern hbase heq, hfr =>
      .pattern (ed_evalSymVal_gen hfind_hole hstat_eq hpres hpres_stat hbase hfr) heq
    | _, _, _, .structAdt hfields htup hpack, hfr =>
      .structAdt hfields (ed_evalSymValTuple_gen hfind_hole hstat_eq hpres hpres_stat htup fun v hv σ hs =>
        hfr σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨v, hv, hs⟩)) hpack
    | _, _, _, .enumAdt hfields htup hpack, hfr =>
      .enumAdt hfields (ed_evalSymValTuple_gen hfind_hole hstat_eq hpres hpres_stat htup fun v hv σ hs =>
        hfr σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨v, hv, hs⟩)) hpack

  private theorem ed_evalSymValList_gen {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {outSyms : List (LLBC.Loan × SymId × SymTy)} {Γ₀ Γ' : SymValEnv ctx}
      (hfind_hole : ∀ ℓ (t : SymReadTarget) snap,
        t.isHoleTarget = true →
        t.read? Ω₁ = some (.loanShr ℓ snap) →
        ∃ t' : SymReadTarget,
          findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
          t'.read? Ω₂ = some (.loanShr ℓ snap) ∧
          (∀ σ, snap.containsSym σ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ))
      (hstat_eq : ∀ ℓ ty_s, (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) →
        Ω₁.getStaticLoan? ℓ = some ty_s → Ω₂.getStaticLoan? ℓ = some ty_s)
      (hpres : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = Γ₀ σ τ)
      (hpres_stat : Γ'.stat = Γ₀.stat) :
      ∀ {es : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        EvalSymValList krate opaqueAdts ctx sglobSig Ω₁ Γ₀ es elemTy as' →
        (∀ e ∈ es, ∀ σ, e.containsSym σ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ) →
        EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ Γ' es elemTy as'
    | _, _, _, .nil elemTy, _ => .nil elemTy
    | _, _, _, .cons hhd htl, hfr =>
      .cons (ed_evalSymVal_gen hfind_hole hstat_eq hpres hpres_stat hhd (hfr _ (.head _)))
        (ed_evalSymValList_gen hfind_hole hstat_eq hpres hpres_stat htl fun g hg => hfr g (.tail _ hg))

  private theorem ed_evalSymValTuple_gen {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {outSyms : List (LLBC.Loan × SymId × SymTy)} {Γ₀ Γ' : SymValEnv ctx}
      (hfind_hole : ∀ ℓ (t : SymReadTarget) snap,
        t.isHoleTarget = true →
        t.read? Ω₁ = some (.loanShr ℓ snap) →
        ∃ t' : SymReadTarget,
          findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧
          t'.read? Ω₂ = some (.loanShr ℓ snap) ∧
          (∀ σ, snap.containsSym σ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ))
      (hstat_eq : ∀ ℓ ty_s, (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) →
        Ω₁.getStaticLoan? ℓ = some ty_s → Ω₂.getStaticLoan? ℓ = some ty_s)
      (hpres : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = Γ₀ σ τ)
      (hpres_stat : Γ'.stat = Γ₀.stat) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₁ Γ₀ vs τs tup →
        (∀ v ∈ vs, ∀ σ, v.containsSym σ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ) →
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ Γ' vs τs tup
    | _, _, _, .nil, _ => .nil
    | _, _, _, .single ha, hfr => .single (ed_evalSymVal_gen hfind_hole hstat_eq hpres hpres_stat ha (hfr _ (.head _)))
    | _, _, _, .cons hhd htl, hfr =>
      .cons (ed_evalSymVal_gen hfind_hole hstat_eq hpres hpres_stat hhd (hfr _ (.head _)))
        (ed_evalSymValTuple_gen hfind_hole hstat_eq hpres hpres_stat htl fun g hg => hfr g (.tail _ hg))
end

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

private theorem ed_hole_read_crateStaticView_iff {sglob : StaticGlobalEnv T GF Eff pc}
    {Ω : SymState} {t : SymReadTarget} (ht : t.isHoleTarget = true) {v : SymVal} :
    t.read? (Ω.crateStaticView sglob) = some v ↔ t.read? Ω = some v := by
  cases t with
  | symHole sh => cases sh <;> rfl
  | absHole _ _ _ => rfl
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

theorem ed_evalSymVal_release_mono {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)} {Γ₀ Γ' : SymValEnv ctx}
    (hwf : PartialStateWF krate Ω) (hwf_fin : PartialStateWF krate (Ω_mid.removeParentAll aid))
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hflat_out : ∀ os ∈ outSyms, os.2.2.hasBorrows = false)
    (hpres : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = Γ₀ σ τ)
    (hpres_stat : Γ'.stat = Γ₀.stat)
    {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (hev : EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ₀ v τ a)
    (hfr : ∀ σ, v.containsSym σ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ) :
    EvalSymVal krate opaqueAdts ctx sglobSig (Ω_mid.removeParentAll aid) Γ' v τ a :=
  ed_evalSymVal_gen
    (fun _ _ _ ht hr => ed_findLoanShr_pres hwf hwf_fin hA hcanEnd hrel hflat_out ht hr)
    (fun _ _ _ h => by
      have ⟨_, hst_eq⟩ := ed_release_locals_staticLoans_eq hrel
      dsimp only [SymState.getStaticLoan?, SymState.removeParentAll] at h ⊢
      rw [hst_eq]; exact h)
    hpres hpres_stat hev hfr

private theorem ed_evalSymVal_release_mono_cv {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalEnv T GF Eff pc}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)} {Γ₀ Γ' : SymValEnv ctx}
    (hwf : PartialStateWF krate Ω) (hwf_fin : PartialStateWF krate (Ω_mid.removeParentAll aid))
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hflat_out : ∀ os ∈ outSyms, os.2.2.hasBorrows = false)
    (hpres : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = Γ₀ σ τ)
    (hpres_stat : Γ'.stat = Γ₀.stat)
    {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (hev : EvalSymVal krate opaqueAdts ctx sglobSig (Ω.crateStaticView sglob) Γ₀ v τ a)
    (hfr : ∀ σ, v.containsSym σ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ) :
    EvalSymVal krate opaqueAdts ctx sglobSig ((Ω_mid.removeParentAll aid).crateStaticView sglob) Γ' v τ a :=
  ed_evalSymVal_gen
    (fun _ t _ ht hr => by
      obtain ⟨t', hf', ht', hr', hfr_sn⟩ := ed_findLoanShr_pres hwf hwf_fin hA hcanEnd hrel hflat_out ht
        ((ed_hole_read_crateStaticView_iff ht).mp hr)
      exact ⟨t', ed_findLoanShr?_hole_congr_same
        (Ω₁ := Ω_mid.removeParentAll aid) (Ω₂ := (Ω_mid.removeParentAll aid).crateStaticView sglob)
        rfl rfl rfl ht' hf', ht', (ed_hole_read_crateStaticView_iff ht').mpr hr', hfr_sn⟩)
    (fun _ _ _ h => by
      have ⟨_, hst_eq⟩ := ed_release_locals_staticLoans_eq hrel
      dsimp only [SymState.getStaticLoan?, SymState.crateStaticView, SymState.removeParentAll] at h ⊢
      rw [hst_eq]; exact h)
    hpres hpres_stat hev hfr

private theorem ed_evalSymVal_vals_congr_cv {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalEnv T GF Eff pc}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)} {Γ₀ Γ' : SymValEnv ctx}
    (hwf_fin : PartialStateWF krate (Ω_mid.removeParentAll aid))
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hflat_out : ∀ os ∈ outSyms, os.2.2.hasBorrows = false)
    (hpres : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = Γ₀ σ τ)
    (hpres_stat : Γ'.stat = Γ₀.stat)
    {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (hev : EvalSymVal krate opaqueAdts ctx sglobSig ((Ω_mid.removeParentAll aid).crateStaticView sglob) Γ₀ v τ a)
    (hfr : ∀ σ, v.containsSym σ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ) :
    EvalSymVal krate opaqueAdts ctx sglobSig ((Ω_mid.removeParentAll aid).crateStaticView sglob) Γ' v τ a :=
  ed_evalSymVal_gen (fun ℓ t snap ht hr => by
    have hr0 : t.read? (Ω_mid.removeParentAll aid) = some (.loanShr ℓ snap) :=
      (ed_hole_read_crateStaticView_iff ht).mp hr
    have hhas : (∃ x v C, (Ω_mid.removeParentAll aid).getLocal? x = some (.live v) ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap)) ∨
        (∃ u v C, (Ω_mid.removeParentAll aid).getAnon? u = some v ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap)) ∨
        (∃ B ∈ (Ω_mid.removeParentAll aid).abs, (Ω_mid.removeParentAll aid).findAbs? B.id = some B ∧
          ∃ e ∈ B.entries, ∃ v C, e.val? = some v ∧ SymValCtx.extract? C v = some (.loanShr ℓ snap)) := by
      cases t with
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
      | symHole h => cases h with
        | localHole x C =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr0
          cases hx : (Ω_mid.removeParentAll aid).getLocal? x <;> simp only [hx] at hr0 <;> try contradiction
          rename_i s; cases s <;> simp only at hr0 <;> try contradiction
          exact Or.inl ⟨x, _, C, hx, hr0⟩
        | anonHole u C =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr0
          cases hu : (Ω_mid.removeParentAll aid).getAnon? u <;> simp only [hu] at hr0 <;> try contradiction
          exact Or.inr (Or.inl ⟨u, _, C, hu, hr0⟩)
      | absHole bid idx C =>
        simp only [SymReadTarget.read?] at hr0
        cases hfa : (Ω_mid.removeParentAll aid).findAbs? bid <;> simp only [hfa] at hr0 <;> try contradiction
        rename_i B; cases he : B.entries[idx]? <;> simp only [he] at hr0 <;> try contradiction
        rename_i e; simp only [Option.bind_eq_some_iff] at hr0; rcases hr0 with ⟨v, hv, hex⟩
        exact Or.inr (Or.inr ⟨B, dagEnd_findAbs?_mem hfa, (os_findAbs?_id hfa).symm ▸ hfa,
          e, List.mem_of_getElem? he, v, C, hv, hex⟩)
    obtain ⟨t', hf'⟩ := ed_findLoanShr?_isSome_of_has hhas
    have hsound := findLoanShr?_sound hf'
    have hst_none : (Ω_mid.removeParentAll aid).getStaticLoan? ℓ = none := by
      cases hst : (Ω_mid.removeParentAll aid).getStaticLoan? ℓ with
      | none => rfl
      | some _ =>
        exfalso
        let Ωf := Ω_mid.removeParentAll aid
        have hall : Ωf.allLoanDefs.count ℓ =
            (Ωf.locals.toList.map fun p => p.2.mutLoans.count ℓ).sum +
            (Ωf.anons.toList.map fun p => (mutLoansInVal p.2).count ℓ).sum +
            (Ωf.abs.map fun A => (mutLoansInAbs A).count ℓ).sum +
            ((Ωf.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum +
             (Ωf.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum +
             (if (Ωf.getStaticLoan? ℓ).isSome then 1 else 0) +
             (Ωf.abs.map fun A => (shrLoansInAbs A).count ℓ).sum) := by
          rw [SymState.count_allLoanDefs_eq]; simp only [count_flatMap_eq_sum]
        have huniq_le := (nodup_iff_count_le_one Ωf.allLoanDefs).mp hwf_fin.uniqueLoanDefs ℓ
        rw [hall, hst] at huniq_le
        rcases hhas with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, _, e, he, v, C, hv, hex⟩
        · have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (ed_containsLoanShr_of_extract C v snap hex))
          have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ)
            ((Ωf.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
          simp [LocalSlot.shrLoans] at huniq_le hle; omega
        · have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (ed_containsLoanShr_of_extract C v snap hex))
          have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ)
            ((Ωf.getAnon?_eq_some_iff_mem_toList u v).mp hu)
          simp at huniq_le hle; omega
        · have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (ed_containsLoanShr_of_extract C v snap hex))
          have hB' : B ∈ Ωf.abs := hB
          have ha := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB'
          have he1 : (shrLoansInAbsEntry e).count ℓ ≤ (shrLoansInAbs B).count ℓ := by
            rw [shrLoansInAbs, count_flatMap_eq_sum]; exact ProjCoverageWF.cntLe_sum_of_mem (f := fun a => (shrLoansInAbsEntry a).count ℓ) he
          have hle : (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := by
            cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> (simp [shrLoansInAbsEntry]; try omega)
          simp at huniq_le; omega
    rcases hsound with ⟨ht', sn', hr'⟩ | ⟨_, hst', _⟩
    · have hsq : sn' = snap := ed_read?_unique_loanShr_snap hwf_fin.uniqueLoanDefs ht' hr' ht hr0
      subst hsq
      exact ⟨t', ed_findLoanShr?_hole_congr_same
        (Ω₁ := Ω_mid.removeParentAll aid) (Ω₂ := (Ω_mid.removeParentAll aid).crateStaticView sglob)
        rfl rfl rfl ht' hf', ht', (ed_hole_read_crateStaticView_iff ht').mpr hr',
        ed_target_read?_clean hrel hflat_out ht hr0⟩
    · rw [hst'] at hst_none; cases hst_none)
    (fun _ _ _ h => h) hpres hpres_stat hev hfr

private theorem ed_containsSym_of_symValContainsSymTy {σ : SymId} {τ' : SymTy} :
    ∀ {v : SymVal}, symValContainsSymTy σ τ' v → v.containsSym σ = true
  | _, .sym => by simp [SymVal.containsSym]
  | _, .box h | _, .borrowMut h | _, .loanShr h => by
    simpa [SymVal.containsSym] using ed_containsSym_of_symValContainsSymTy h
  | _, .tuple hm h | _, .variant hm h | _, .array hm h | _, .slice hm h => by
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, ed_containsSym_of_symValContainsSymTy h⟩

private theorem ed_containsSym_of_symValContainsSymBTy {σ : SymId} {τ' : SymTy} :
    ∀ {v : SymVal}, symValContainsSymBTy σ τ' v → v.containsSym σ = true
  | _, .symB => by simp [SymVal.containsSym]
  | _, .box h | _, .borrowMut h | _, .loanShr h => by
    simpa [SymVal.containsSym] using ed_containsSym_of_symValContainsSymBTy h
  | _, .tuple hm h | _, .variant hm h | _, .array hm h | _, .slice hm h => by
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, ed_containsSym_of_symValContainsSymBTy h⟩

/-- Preserve `SymEnvCoherence` across `endAbsDag` (on `Ω.crateStaticView sc.sglob`). -/
theorem endAbsDag_symEnvCoherence
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω Ω_mid : SymState} {env_exec env' : SymExecEnv sc.ctx}
    {wit : CharonStateWit sc γt Ω env_exec}
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {Γ' : SymValEnv sc.ctx} {Γ_fin : SymValTypedEnv T GF Eff pc}
    (hwf : PartialStateWF krate Ω) (hwf_fin : PartialStateWF krate (Ω_mid.removeParentAll aid))
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hcond : EndAbsDagSideCond sc γt env_exec wit hA hcanEnd hrel)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      (Ω.crateStaticView sc.sglob) wit.Γ wit.Γ_symB wit.S wit.L env_exec)
    (hvals : env'.vals = Γ')
    (hpres_vals : ∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = env_exec.vals σ τ)
    (hvals_stat : Γ'.stat = env_exec.vals.stat)
    (hshr_τ_live : ∀ (ℓ : LLBC.Loan) (ty τ : SymTy),
      AbsProjEntry.borrowShr ℓ ty ∈ A.entries →
      (∃ t_loan snap, findLoanShr? (Ω_mid.removeParentAll aid) ℓ = some t_loan ∧
        t_loan.isHoleTarget = true ∧
        t_loan.read? (Ω_mid.removeParentAll aid) = some (.loanShr ℓ snap) ∧
        ∃ a_snap, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
          ((Ω_mid.removeParentAll aid).crateStaticView sc.sglob) env_exec.vals snap τ a_snap) ∨
      (∃ gid entry, sc.sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
        entry.symTy.eqUpToRegions τ = true ∧ sc.ctx.carrier entry.symTy = sc.ctx.carrier τ))
    (hΓ_off : ∀ σ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ_fin.get? σ = wit.Γ.get? σ)
    (hΓ_out : ∀ ℓ₀ σ₀ ty₀, (ℓ₀, σ₀, ty₀) ∈ outSyms →
      ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? ty₀ = some H)
        (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier ty₀),
        Γ' σ₀ ty₀ = some a_l1 ∧ Γ_fin.Binds σ₀ H a_hi ∧ sc.bridge.rel ty₀ H hres a_l1 a_hi) :
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      ((Ω_mid.removeParentAll aid).crateStaticView sc.sglob) Γ_fin wit.Γ_symB wit.S wit.L env' := by
  let Ω_fin := Ω_mid.removeParentAll aid
  have hflat_out := hcond.allFlatAndNoProjBorrowsShr.1
  obtain ⟨_, _, han, _, _⟩ := ed_release_entries_rel hrel
  have ⟨hloc_eq, hst_eq⟩ := ed_release_locals_staticLoans_eq hrel
  have hloc_fin : Ω_fin.locals = Ω.locals := hloc_eq
  have hst_fin : Ω_fin.staticLoans = Ω.staticLoans := hst_eq
  have hst_cv : ((Ω_mid.removeParentAll aid).crateStaticView sc.sglob).staticLoans =
      (Ω.crateStaticView sc.sglob).staticLoans := by
    dsimp only [SymState.crateStaticView]; rw [hst_fin]
  have hpres_Γ_binds : ∀ σ H a_hi, (∀ p ∈ outSyms, p.2.1 ≠ σ) →
      wit.Γ.Binds σ H a_hi → Γ_fin.Binds σ H a_hi := by
    intro σ H a_hi hoff ⟨b, hb, hH, hv⟩
    exact ⟨b, (hΓ_off σ hoff).trans hb, hH, hv⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hcoh.sglobCoherent, ?_, ?_⟩
  · intro gid entry hsg; simpa only [SymState.getStaticLoan?, hst_cv] using hcoh.staticSigValid gid entry hsg
  · simpa only [hst_cv] using hcoh.staticLoansWf
  · intro σ τ' hc
    rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩
    · have hx0 : Ω.getLocal? x = some (.live v) := by
        simpa [crateStaticView_getLocal?, Ω_fin, SymState.getLocal?, hloc_fin] using hx
      have hne_out := ed_release_outSyms_disj_local hrel (by simpa [SymState.removeAbs, SymState.getLocal?] using hx0)
        (ed_containsSym_of_symValContainsSymTy hs)
      rcases hcoh.symCoherent σ τ' (Or.inl ⟨x, v, by simpa [crateStaticView_getLocal?] using hx0, hs⟩) with
        ⟨H, hres, a_hi, a_l1, hb, hget, hbr⟩ |
        ⟨elemTy', len, H, hres, a_hi, a_sl, a_arr, hτ, hb, hget_sl, hget_arr, hlen, hcar, hbr⟩
      · exact Or.inl ⟨H, hres, a_hi, a_l1, hpres_Γ_binds σ H a_hi hne_out hb,
          by rw [hvals, hpres_vals σ τ' hne_out]; exact hget, hbr⟩
      · exact Or.inr ⟨elemTy', len, H, hres, a_hi, a_sl, a_arr, hτ, hpres_Γ_binds σ H a_hi hne_out hb,
          by rw [hvals, hpres_vals σ (.slice elemTy') hne_out]; exact hget_sl,
          by rw [hvals, hpres_vals σ (.array elemTy' len) hne_out]; exact hget_arr,
          hlen, hcar, hbr⟩
    · have hu_mid : Ω_mid.getAnon? u = some v := by
        simpa [crateStaticView_getAnon?, Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu
      rcases han u v hu_mid with hu0 | ⟨ℓ, ty, _, rfl⟩ | ⟨ℓ₀, σ₀, ty₀, hos, rfl⟩
      · have hu0' : Ω.getAnon? u = some v := by simpa [SymState.removeAbs, SymState.getAnon?] using hu0
        have hne_out := ed_release_outSyms_disj_anon hrel hu0 (ed_containsSym_of_symValContainsSymTy hs)
        rcases hcoh.symCoherent σ τ' (Or.inr ⟨u, v, by simpa [crateStaticView_getAnon?] using hu0', hs⟩) with
          ⟨H, hres, a_hi, a_l1, hb, hget, hbr⟩ |
          ⟨elemTy', len, H, hres, a_hi, a_sl, a_arr, hτ, hb, hget_sl, hget_arr, hlen, hcar, hbr⟩
        · exact Or.inl ⟨H, hres, a_hi, a_l1, hpres_Γ_binds σ H a_hi hne_out hb,
            by rw [hvals, hpres_vals σ τ' hne_out]; exact hget, hbr⟩
        · exact Or.inr ⟨elemTy', len, H, hres, a_hi, a_sl, a_arr, hτ, hpres_Γ_binds σ H a_hi hne_out hb,
            by rw [hvals, hpres_vals σ (.slice elemTy') hne_out]; exact hget_sl,
            by rw [hvals, hpres_vals σ (.array elemTy' len) hne_out]; exact hget_arr,
            hlen, hcar, hbr⟩
      · cases hs
      · have htb : ty₀.hasBorrows = false := hflat_out _ hos
        dsimp only [SymVal.mkSym] at hs; simp only [htb, Bool.false_eq_true, ↓reduceIte] at hs
        cases hs with
        | borrowMut hsym =>
          cases hsym
          obtain ⟨H, hres, a_hi, a_l1, hget, hb, hbr⟩ := hΓ_out ℓ₀ σ τ' hos
          exact Or.inl ⟨H, hres, a_hi, a_l1, hb, hvals ▸ hget, hbr⟩
  · intro σ τ' hc
    have h_old : SymStateContainsEnvSymBTy Ω σ τ' ∧ ∀ p ∈ outSyms, p.2.1 ≠ σ := by
      rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩
      · have hx0 : Ω.getLocal? x = some (.live v) := by
          simpa [crateStaticView_getLocal?, Ω_fin, SymState.getLocal?, hloc_fin] using hx
        exact ⟨Or.inl ⟨x, v, hx0, hs⟩, ed_release_outSyms_disj_local hrel
          (by simpa [SymState.removeAbs, SymState.getLocal?] using hx0) (ed_containsSym_of_symValContainsSymBTy hs)⟩
      · have hu_mid : Ω_mid.getAnon? u = some v := by
          simpa [crateStaticView_getAnon?, Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu
        rcases han u v hu_mid with hu0 | ⟨ℓ, ty, _, rfl⟩ | ⟨ℓ₀, σ₀, ty₀, hos, rfl⟩
        · have hu0' : Ω.getAnon? u = some v := by simpa [SymState.removeAbs, SymState.getAnon?] using hu0
          exact ⟨Or.inr ⟨u, v, hu0', hs⟩, ed_release_outSyms_disj_anon hrel hu0 (ed_containsSym_of_symValContainsSymBTy hs)⟩
        · cases hs
        · have htb : ty₀.hasBorrows = false := hflat_out _ hos
          dsimp only [SymVal.mkSym] at hs; simp only [htb, Bool.false_eq_true, ↓reduceIte] at hs
          cases hs with | borrowMut hsb => cases hsb
    have h_old_cv : SymStateContainsEnvSymBTy (Ω.crateStaticView sc.sglob) σ τ' := by
      simpa [SymStateContainsEnvSymBTy] using h_old.1
    obtain ⟨e, a_l1, heq, hget, hvis, hev_cv⟩ := hcoh.symBCoherent σ τ' h_old_cv
    have hcsB : Ω.containsSymB σ := by
      rcases h_old.1 with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩
      · exact Or.inl ⟨x, v, hx, os_containsSymB_of_symValContains hs⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, os_containsSymB_of_symValContains hs⟩)
    have hfr_e : ∀ σ₀, e.valSym.containsSym σ₀ = true → ∀ p ∈ outSyms, p.2.1 ≠ σ₀ := fun σ₀ hs p hp heq_s => by
      subst heq_s; rw [hcond.flatSymNotInSymBVal p hp (hflat_out p hp) σ e hcsB hget] at hs; cases hs
    have hev' := ed_evalSymVal_release_mono_cv hwf hwf_fin hA hcanEnd hrel hflat_out hpres_vals hvals_stat hev_cv hfr_e
    exact ⟨e, a_l1, heq, hget, by rw [hvals, hpres_vals σ τ' h_old.2]; exact hvis, hvals ▸ hev'⟩
  · intro ℓ_root snap H a_hi w u ⟨h, hr⟩ hpin
    have hr_fin : h.read? Ω_fin = some (.loanShr ℓ_root snap) := by cases h <;> exact hr
    obtain ⟨hr0, hfr_sn⟩ := ed_hole_read?_fin_orig hrel hflat_out hr_fin
    have hr0_cv : h.read? (Ω.crateStaticView sc.sglob) = some (.loanShr ℓ_root snap) := by
      cases h <;> exact hr0
    obtain ⟨τ_s, hres, a_l1, hrel_br, hev_cv⟩ := hcoh.pinCoherent ℓ_root snap H a_hi w u ⟨h, hr0_cv⟩ hpin
    have hev' := ed_evalSymVal_release_mono_cv hwf hwf_fin hA hcanEnd hrel hflat_out hpres_vals hvals_stat hev_cv
      (fun σ hs => hfr_sn σ hs)
    exact ⟨τ_s, hres, a_l1, hrel_br, hvals ▸ hev'⟩
  · intro ℓ τ hor
    have hfrom_cv :
        (∃ t_loan snap, findLoanShr? (Ω.crateStaticView sc.sglob) ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
          t_loan.read? (Ω.crateStaticView sc.sglob) = some (.loanShr ℓ snap) ∧
          ∃ a_snap, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.crateStaticView sc.sglob) env_exec.vals snap τ a_snap) ∨
        (∃ gid entry, sc.sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
          entry.symTy.eqUpToRegions τ = true ∧ sc.ctx.carrier entry.symTy = sc.ctx.carrier τ) →
        (∃ t_loan snap, findLoanShr? (Ω_fin.crateStaticView sc.sglob) ℓ = some t_loan ∧ t_loan.isHoleTarget = true ∧
          t_loan.read? (Ω_fin.crateStaticView sc.sglob) = some (.loanShr ℓ snap) ∧
          ∃ a_snap, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_fin.crateStaticView sc.sglob) env'.vals snap τ a_snap) ∨
        (∃ gid entry, sc.sglobSig gid = some entry ∧ entry.loanId = ℓ ∧
          entry.symTy.eqUpToRegions τ = true ∧ sc.ctx.carrier entry.symTy = sc.ctx.carrier τ) := fun h => by
      rcases h with ⟨t_l, sn, _, ht, hr_cv, a_sn, hev_cv⟩ | hst_g
      · have hr : t_l.read? Ω = some (.loanShr ℓ sn) := (ed_hole_read_crateStaticView_iff ht).mp hr_cv
        obtain ⟨t', hf', ht', hr', hfr_sn⟩ := ed_findLoanShr_pres hwf hwf_fin hA hcanEnd hrel hflat_out ht hr
        have hev' := ed_evalSymVal_release_mono_cv hwf hwf_fin hA hcanEnd hrel hflat_out hpres_vals hvals_stat hev_cv hfr_sn
        refine Or.inl ⟨t', sn, os_findLoanShr?_hole_congr_same
          (Ω₁ := Ω_mid.removeParentAll aid) (Ω₂ := Ω_fin.crateStaticView sc.sglob) rfl rfl rfl ht' hf', ht',
          (ed_hole_read_crateStaticView_iff ht').mpr hr', a_sn, hvals ▸ hev'⟩
      · exact Or.inr hst_g
    rcases hor with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩
    · have hx0 : Ω.getLocal? x = some (.live v) := by
        simpa [crateStaticView_getLocal?, Ω_fin, SymState.getLocal?, hloc_fin] using hx
      exact hfrom_cv (hcoh.shrLoanSnapEval ℓ τ (Or.inl ⟨x, v, by simpa [crateStaticView_getLocal?] using hx0, hs⟩))
    · have hu_mid : Ω_mid.getAnon? u = some v := by
        simpa [crateStaticView_getAnon?, Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu
      rcases han u v hu_mid with hu0 | ⟨ℓ', ty', hm', rfl⟩ | ⟨ℓ₀, σ₀, ty₀, hos, rfl⟩
      · have hu0' : Ω.getAnon? u = some v := by simpa [SymState.removeAbs, SymState.getAnon?] using hu0
        exact hfrom_cv (hcoh.shrLoanSnapEval ℓ τ (Or.inr ⟨u, v, by simpa [crateStaticView_getAnon?] using hu0', hs⟩))
      · cases hs
        rcases hshr_τ_live ℓ ty' τ hm' with ⟨t', sn, hf', ht', hr', a_sn, hev_cv⟩ | hst_g
        · have hev' := ed_evalSymVal_vals_congr_cv hwf_fin hrel hflat_out hpres_vals hvals_stat hev_cv
            (ed_target_read?_clean hrel hflat_out ht' hr')
          refine Or.inl ⟨t', sn, os_findLoanShr?_hole_congr_same
            (Ω₁ := Ω_mid.removeParentAll aid) (Ω₂ := Ω_fin.crateStaticView sc.sglob) rfl rfl rfl ht' hf', ht',
            (ed_hole_read_crateStaticView_iff ht').mpr hr', a_sn, hvals ▸ hev'⟩
        · exact Or.inr hst_g
      · have htb : ty₀.hasBorrows = false := hflat_out _ hos
        dsimp only [SymVal.mkSym] at hs; simp only [htb, Bool.false_eq_true, ↓reduceIte] at hs
        cases hs with | borrowMut hs' => cases hs'
  · intro ℓ τ hor
    have h_old : (∃ x v, (Ω.crateStaticView sc.sglob).getLocal? x = some (.live v) ∧ v.containsBorrowRes ℓ = true) ∨
        (∃ u v, (Ω.crateStaticView sc.sglob).getAnon? u = some v ∧ v.containsBorrowRes ℓ = true) := by
      rcases hor with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩
      · exact Or.inl ⟨x, v, by simpa [crateStaticView_getLocal?, Ω_fin, SymState.getLocal?, hloc_fin] using hx, hs⟩
      · have hu_mid : Ω_mid.getAnon? u = some v := by
          simpa [crateStaticView_getAnon?, Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu
        rcases han u v hu_mid with hu0 | ⟨ℓ', ty', _, rfl⟩ | ⟨ℓ₀, σ₀, ty₀, hos, rfl⟩
        · exact Or.inr ⟨u, v, by simpa [crateStaticView_getAnon?, SymState.removeAbs, SymState.getAnon?] using hu0, hs⟩
        · simp [SymVal.containsBorrowRes] at hs
        · have htb : ty₀.hasBorrows = false := hflat_out _ hos
          dsimp only [SymVal.mkSym] at hs; simp only [htb, Bool.false_eq_true, ↓reduceIte] at hs
          simp [SymVal.containsBorrowRes] at hs
    obtain ⟨t_l, sn, _, ht, hr_cv, a_sn, hev_cv⟩ := hcoh.resLoanSnapEval ℓ τ h_old
    have hr : t_l.read? Ω = some (.loanShr ℓ sn) := (ed_hole_read_crateStaticView_iff ht).mp hr_cv
    obtain ⟨t', hf', ht', hr', hfr_sn⟩ := ed_findLoanShr_pres hwf hwf_fin hA hcanEnd hrel hflat_out ht hr
    have hev' := ed_evalSymVal_release_mono_cv hwf hwf_fin hA hcanEnd hrel hflat_out hpres_vals hvals_stat hev_cv hfr_sn
    exact ⟨t', sn, os_findLoanShr?_hole_congr_same
      (Ω₁ := Ω_mid.removeParentAll aid) (Ω₂ := Ω_fin.crateStaticView sc.sglob) rfl rfl rfl ht' hf', ht',
      (ed_hole_read_crateStaticView_iff ht').mpr hr', a_sn, hvals ▸ hev'⟩

/-- Preserve `AllShrRefLoansPinned` across `endAbsDag`. -/
theorem endAbsDag_allShrRefLoansPinned
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω Ω_mid : SymState} {env_exec : SymExecEnv sc.ctx}
    {wit : CharonStateWit sc γt Ω env_exec}
    {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)} {snaps' : List SymVal}
    (hA : Ω.findAbs? aid = some A)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hflat_out : ∀ os ∈ outSyms, os.2.2.hasBorrows = false)
    (hsn_eq : snaps' = wit.ledger.entries.map (·.snap))
    (hpin : AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms) :
    AllShrRefLoansPinned (Ω_mid.removeParentAll aid) wit.Γ_symB wit.S wit.L snaps' wit.complSyms := by
  let Ω_fin := Ω_mid.removeParentAll aid
  have hA_mem := dagEnd_findAbs?_mem hA
  obtain ⟨_, _, han, _, _⟩ := ed_release_entries_rel hrel
  have ⟨hloc_eq, _⟩ := ed_release_locals_staticLoans_eq hrel
  have habs_sub := ed_release_abs_entries_sub_of_flat hrel hflat_out
  have hsymB_sub : ∀ σ, Ω_fin.containsSymB σ → Ω.containsSymB σ := by
    intro σ hc
    rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hBc⟩
    · exact Or.inl ⟨x, v, by simpa [Ω_fin, SymState.removeParentAll, SymState.removeAbs, SymState.getLocal?, hloc_eq] using hx, hv⟩
    · have hu_mid : Ω_mid.getAnon? u = some v := by simpa [Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu
      rcases han u v hu_mid with hu0 | ⟨ℓ', ty', _, rfl⟩ | ⟨ℓ₀, σ₀, ty₀, hos, rfl⟩
      · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.removeAbs, SymState.getAnon?] using hu0, hv⟩)
      · simp [SymVal.containsSymB] at hv
      · have htb : ty₀.hasBorrows = false := hflat_out _ hos
        dsimp only [SymVal.mkSym] at hv; simp only [htb, Bool.false_eq_true, ↓reduceIte] at hv
        simp [SymVal.containsSymB] at hv
    · simp only [Ω_fin, SymState.removeParentAll, List.mem_map] at hB
      rcases hB with ⟨Bm, hBm, rfl⟩
      obtain ⟨Br, hBr, _, he⟩ := habs_sub Bm hBm
      dsimp only [RegionAbs.containsSymB, RegionAbs.removeParent] at hBc ⊢
      rw [List.any_eq_true] at hBc
      rcases hBc with ⟨e, hm, hce⟩
      exact Or.inr (Or.inr ⟨Br, (List.mem_filter.mp hBr).1, List.any_eq_true.mpr ⟨e, he e hm, hce⟩⟩)
  refine ⟨fun x v hx ℓ hlr => hpin.1 x v
      (by simpa [Ω_fin, SymState.removeParentAll, SymState.removeAbs, SymState.getLocal?, hloc_eq] using hx) ℓ hlr,
    fun u v hu ℓ hlr => ?_, fun B hB e he ℓ hlr => ?_,
    fun σ e hc hg => hpin.2.2.2.1 σ e (hc.elim (fun hs => Or.inl (hsymB_sub σ hs)) Or.inr) hg,
    hsn_eq ▸ hpin.2.2.2.2⟩
  · have hu_mid : Ω_mid.getAnon? u = some v := by simpa [Ω_fin, SymState.removeParentAll, SymState.getAnon?] using hu
    rcases han u v hu_mid with hu0 | ⟨ℓ', ty', hm', rfl⟩ | ⟨ℓ₀, σ₀, ty₀, hos, rfl⟩
    · exact hpin.2.1 u v (by simpa [SymState.removeAbs, SymState.getAnon?] using hu0) ℓ hlr
    · rcases hlr with h1 | h2
      · simp [SymVal.containsLoanShr] at h1
      · simp only [SymVal.containsBorrowShrRes, beq_iff_eq] at h2; subst h2
        exact hpin.2.2.1 A hA_mem (.borrowShr ℓ ty') hm' ℓ (Or.inr (by simp [AbsProjEntry.containsBorrowShrRes]))
    · have htb : ty₀.hasBorrows = false := hflat_out _ hos
      dsimp only [SymVal.mkSym] at hlr; simp only [htb, Bool.false_eq_true, ↓reduceIte] at hlr
      rcases hlr with ha | hb
      · simp [SymVal.containsLoanShr] at ha
      · simp [SymVal.containsBorrowShrRes] at hb
  · simp only [SymState.removeParentAll, List.mem_map] at hB
    rcases hB with ⟨Bm, hBm, rfl⟩
    obtain ⟨Br, hBr, _, hsub_e⟩ := habs_sub Bm hBm
    exact hpin.2.2.1 Br (List.mem_filter.mp hBr).1 e (hsub_e e (by simpa [RegionAbs.removeParent] using he)) ℓ hlr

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
    simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap,
      SymState.removeParentAll] at hmem ⊢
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
    rename_i s; cases s <;> simp at hread
    rename_i vx
    have hx' : Ω_fin.getLocal? x = some (.live vx) :=
      by simpa [Ω_fin, SymState.removeParentAll, SymState.getLocal?] using (hloc x (.live vx)).mpr (by simpa [SymState.removeAbs, SymState.getLocal?] using hx)
    simp [Ω_fin, hx', hread]
  | anonHole u C =>
    simp only [SymHole.read?] at hread ⊢
    cases hu : Ω.getAnon? u <;> simp [hu] at hread
    rename_i vu
    have hu' : (Ω_mid.removeParentAll aid).getAnon? u = some vu := by
      simpa [SymState.removeParentAll, SymState.getAnon?] using
        endAbsDag_release_anon_mono hrel (by simpa [SymState.removeAbs, SymState.getAnon?] using hu)
    simp [hu', hread]

end SideCondAndPreservation

end Aeneas.IrisWP
