import Proofs.Aeneas.Sym.StateWF.ReorgWFCounting

/-!
# Guarded Symbolic Reorganization `CountingWF` & Bundled `StateWF` (`Aeneas.Sym.StateWF.ReorgWF`)

Completes `M24` on top of `ReorgWFCore`, `ReorgWFPartial`, and `ReorgWFCounting`:

1. **Section 4**: Guarded `CountingWF` preservation for the 7 `.symB` / `splitPendingMutBorrow*`
   constructors pending Pass B2-5 `Reorg.lean` mask/region filtering.
2. **Section 5**: Bundled `ReorgOneWFGuard`, `ReorgWFGuard`, `PartialStateWF.reorgOne_of_guard`,
   `CountingWF.reorgOne_of_guard`, `StateWF.reorgOne_of_guard`, `StateWF.reorg_of_guard`,
   `StateWF.of_runReorgTrace?_of_guard`, and kernel-checked `private example` canaries.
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

/-! ## Section 4: Guarded `CountingWF` Preservation (Pending Pass B2-5 Mask/Region Filtering) -/

section GuardedCountingWF

private theorem reorgWF_loanTarget_containsSym {Ω : SymState} {t : SymLoanTarget} {σ : SymId} {τ : SymTy}
    (hread : t.read? Ω = some (.symB σ τ)) : Ω.containsSym σ := by
  cases t with
  | symHole h =>
    rcases cntWrite?_root_replace hread (SymHole.write?_read?_self hread) with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact Or.inl ⟨x, _, hx, (mem_symsInVal_iff σ _).mp ((mem_symsInVal_plug h.ctx (.symB σ τ) σ).mpr
        (Or.inr (by simp [symsInVal, collectInVal])))⟩
    · exact Or.inr (Or.inl ⟨u, _, hu, (mem_symsInVal_iff σ _).mp ((mem_symsInVal_plug h.ctx (.symB σ τ) σ).mpr
        (Or.inr (by simp [symsInVal, collectInVal])))⟩)
  | absHole aid idx C =>
    obtain ⟨A, e, v_root, _, hA_mem, he, hv, hex⟩ := reorgWF_absHole_read?_mem_abs hread
    rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex
    have hvr : σ ∈ symsInVal (C.plug (.symB σ τ)) :=
      (mem_symsInVal_plug C (.symB σ τ) σ).mpr (Or.inr (by simp [symsInVal, collectInVal]))
    have heσ : σ ∈ valSymsInAbsEntry e := List.count_pos_iff.mp (by
      rw [(reorgWF_absEntry_loanVal?_valSyms hv).2.2.2 σ]; exact List.count_pos_iff.mpr hvr)
    have heσ : e.containsSym σ = true := by
      cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try contradiction
      all_goals simpa [AbsProjEntry.containsSym, AbsProjEntry.containsValSym] using (mem_valSymsInAbsEntry_iff σ _).mp heσ
    exact Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, heσ⟩⟩)

private theorem reorgWF_loanTarget_symB_covered {extProjs : List (SymId × RegionVar)} {Ω : SymState}
    (hcov : ProjCoverageWF extProjs Ω) {t : SymLoanTarget} {σ : SymId} {τ : SymTy} {ρ : RegionVar}
    (hread : t.read? Ω = some (.symB σ τ)) (hne : ρ ≠ .erased) (hreg : τ.containsRegion ρ = true) :
    (σ, ρ) ∉ extProjs ∧ projLoanRegionCount Ω σ ρ = 1 ∧ 1 ≤ projBorrowRegionCount Ω σ ρ := by
  have hcons := hcov.conservation σ ρ hne
  dsimp only [ProjRegionConservation] at hcons
  have h1 : 1 ≤ projBorrowRegionCount Ω σ ρ ∧
      ((σ, ρ) ∈ extProjs → 2 ≤ projBorrowRegionCount Ω σ ρ) := by
    cases t with
    | symHole h =>
      rcases cntWrite?_root_replace hread (SymHole.write?_read?_self hread) with
        ⟨x, v_r, _, hx, heq, _⟩ | ⟨u, v_r, _, hu, heq, _⟩
      · have hpos := SymVal.countSymBRegion_pos_of_symB h.ctx (SymValCtx.extract?_eq_some_iff.mpr heq) hne hreg
        have hloc : 1 ≤ (Ω.locals.toList.map fun p => p.2.countSymBRegion σ ρ).sum := by
          have hm := (Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx
          have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.countSymBRegion σ ρ) hm
          change v_r.countSymBRegion σ ρ ≤ _ at hle; omega
        refine ⟨by dsimp only [projBorrowRegionCount]; omega, fun hp => ?_⟩
        obtain ⟨B, hB, _, τ', R', heB, hρR⟩ := hcov.extProjInNonEndAbs (σ, ρ) hp
        have hB1 : 1 ≤ B.countProjBorrowRegion σ ρ := by
          have := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ ρ) heB
          simp only [AbsProjEntry.countProjBorrowRegion, beq_self_eq_true, List.contains_iff_mem.mpr hρR, Bool.and_self, ↓reduceIte] at this
          dsimp only [RegionAbs.countProjBorrowRegion]; omega
        have habs : 1 ≤ (Ω.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum := by
          have := ProjCoverageWF.cntLe_sum_of_mem (f := RegionAbs.countProjBorrowRegion σ ρ) hB; omega
        dsimp only [projBorrowRegionCount]; omega
      · have hpos := SymVal.countSymBRegion_pos_of_symB h.ctx (SymValCtx.extract?_eq_some_iff.mpr heq) hne hreg
        have han : 1 ≤ (Ω.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum := by
          have hm := (Ω.getAnon?_eq_some_iff_mem_toList u _).mp hu
          have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => p.2.countSymBRegion σ ρ) hm
          dsimp only at hle; omega
        refine ⟨by dsimp only [projBorrowRegionCount]; omega, fun hp => ?_⟩
        obtain ⟨B, hB, _, τ', R', heB, hρR⟩ := hcov.extProjInNonEndAbs (σ, ρ) hp
        have hB1 : 1 ≤ B.countProjBorrowRegion σ ρ := by
          have := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ ρ) heB
          simp only [AbsProjEntry.countProjBorrowRegion, beq_self_eq_true, List.contains_iff_mem.mpr hρR, Bool.and_self, ↓reduceIte] at this
          dsimp only [RegionAbs.countProjBorrowRegion]; omega
        have habs : 1 ≤ (Ω.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum := by
          have := ProjCoverageWF.cntLe_sum_of_mem (f := RegionAbs.countProjBorrowRegion σ ρ) hB; omega
        dsimp only [projBorrowRegionCount]; omega
    | absHole aid idx C =>
      obtain ⟨A, e, v_root, _, hA_mem, he, hv, hex⟩ := reorgWF_absHole_read?_mem_abs hread
      have hpos := SymVal.countSymBRegion_pos_of_symB C hex hne hreg
      have he1 : 1 ≤ e.countProjBorrowRegion σ ρ := by
        rw [(reorgWF_absEntry_loanVal?_counts hv).2.2.2.2.2.2.1 σ ρ]; exact hpos
      have hA1 : 1 ≤ A.countProjBorrowRegion σ ρ := by
        have := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ ρ) (List.mem_of_getElem? he)
        dsimp only [RegionAbs.countProjBorrowRegion]; omega
      have habs1 : 1 ≤ (Ω.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum := by
        have := ProjCoverageWF.cntLe_sum_of_mem (f := RegionAbs.countProjBorrowRegion σ ρ) hA_mem; omega
      refine ⟨by dsimp only [projBorrowRegionCount]; omega, fun hp => ?_⟩
      obtain ⟨B, hB, _, τ', R', heB, hρR⟩ := hcov.extProjInNonEndAbs (σ, ρ) hp
      dsimp only at heB
      have heB1 : 1 ≤ AbsProjEntry.countProjBorrowRegion σ ρ (.projBorrows σ τ' R') := by
        simp only [AbsProjEntry.countProjBorrowRegion, beq_self_eq_true, List.contains_iff_mem.mpr hρR,
          Bool.and_self, ↓reduceIte]
        exact Nat.le_refl 1
      by_cases hBA : B = A
      · subst hBA
        have hne_e : (.projBorrows σ τ' R' : AbsProjEntry) ≠ e := fun h => by rw [← h] at hv; simp [AbsProjEntry.loanVal?] at hv
        have h2 := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := AbsProjEntry.countProjBorrowRegion σ ρ)
          heB (List.mem_of_getElem? he) hne_e
        have h2' : 2 ≤ RegionAbs.countProjBorrowRegion σ ρ B := by
          dsimp only [RegionAbs.countProjBorrowRegion]; omega
        have hleΩ := ProjCoverageWF.cntLe_sum_of_mem (f := RegionAbs.countProjBorrowRegion σ ρ) hA_mem
        dsimp only [projBorrowRegionCount]; omega
      · have hB1 : 1 ≤ RegionAbs.countProjBorrowRegion σ ρ B := by
          have := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjBorrowRegion σ ρ) heB
          dsimp only [RegionAbs.countProjBorrowRegion]; omega
        have h2 := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := RegionAbs.countProjBorrowRegion σ ρ) hB hA_mem hBA
        dsimp only [projBorrowRegionCount]; omega
  have hnotExt : (σ, ρ) ∉ extProjs := fun hp => by have := h1.2 hp; omega
  have hc0 : extProjs.count (σ, ρ) = 0 := List.count_eq_zero.mpr hnotExt
  exact ⟨hnotExt, by omega, h1.1⟩

private theorem reorgWF_nested_sum_unique_one {c : Nat}
    (As : List RegionAbs) (f g : AbsProjEntry → Nat)
    (hsum : (As.map fun A => (A.entries.map f).sum).sum = 1)
    (hfg : ∀ A ∈ As, ∀ e ∈ A.entries, (f e = 0 ∨ f e = 1) ∧ g e = if f e = 1 then c else 0) :
    (As.map fun A => (A.entries.map g).sum).sum = c := by
  have hlist : ∀ (xs : List AbsProjEntry), (∀ e ∈ xs, (f e = 0 ∨ f e = 1) ∧ g e = if f e = 1 then c else 0) →
      ((xs.map f).sum = 0 → (xs.map g).sum = 0) ∧ ((xs.map f).sum = 1 → (xs.map g).sum = c) := by
    intro xs hxs; induction xs with
    | nil => simp
    | cons e xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have he := hxs e (.head _); have ihr := ih (fun y hy => hxs y (.tail _ hy))
      constructor <;> intro h <;> rcases he.1 with hf0 | hf1
      · simp only [hf0, he.2, Nat.zero_ne_one, ↓reduceIte, Nat.zero_add] at *; exact ihr.1 h
      · rw [hf1] at h; exfalso; omega
      · rw [he.2, hf0]; simp only [Nat.zero_ne_one, ↓reduceIte, Nat.zero_add]; exact ihr.2 (by omega)
      · rw [he.2, hf1]; simp only [↓reduceIte]; rw [ihr.1 (by omega)]; rfl
  induction As with
  | nil => simp at hsum
  | cons A As ih =>
    simp only [List.map_cons, List.sum_cons] at hsum ⊢
    have hA := hlist A.entries (hfg A (.head _))
    by_cases hA0 : (A.entries.map f).sum = 0
    · rw [hA.1 hA0, Nat.zero_add]; exact ih (by omega) (fun B hB => hfg B (.tail _ hB))
    · have hAs0 : (As.map fun B => (B.entries.map f).sum).sum = 0 := by omega
      have hA1 : (A.entries.map f).sum = 1 := by omega
      have hAsg0 : (As.map fun B => (B.entries.map g).sum).sum = 0 :=
        cntList_sum_eq_zero_of_all fun B hB =>
          (hlist B.entries (hfg B (.tail _ hB))).1 (by
            have := ProjCoverageWF.cntLe_sum_of_mem (f := fun C => (C.entries.map f).sum) hB; omega)
      rw [hA.2 hA1, hAsg0]; rfl

private theorem reorgWF_zip_mkSym_countSymBRegion (σs : List SymId) (tys : List SymTy)
    (σ₀ : SymId) {ρ : RegionVar} (hne : ρ ≠ .erased) :
    (((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty).map (SymVal.countSymBRegion σ₀ ρ)).sum =
    ((σs.zip tys).map fun (σ', ty) => if σ' == σ₀ && ty.hasBorrows && ty.containsRegion ρ then 1 else 0).sum := by
  induction σs generalizing tys with
  | nil => simp
  | cons σ σs ih =>
    cases tys with
    | nil => simp
    | cons ty tys =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih tys]
      have h1 : (SymVal.mkSym σ ty).countSymBRegion σ₀ ρ =
          if σ == σ₀ && ty.hasBorrows && ty.containsRegion ρ then 1 else 0 := by
        dsimp only [SymVal.mkSym]
        by_cases htb : ty.hasBorrows = true <;> by_cases hσ : σ = σ₀ <;> by_cases htr : ty.containsRegion ρ = true <;>
          simp [htb, SymVal.countSymBRegion, bne_iff_ne.mpr hne, hσ, htr, Ne.symm]
      rw [h1]

private theorem reorgWF_replaceAndMapProj_CountingWF {ext : ExtSigEnv} {Ω Ω₁ : SymState}
    {t : SymLoanTarget} {v_old w : SymVal}
    (hc : CountingWF ext Ω)
    (hread : t.read? Ω = some v_old)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hrep : t.replaceWithVal? Ω w = some Ω₁)
    (hv_noL : mutLoansInVal v_old = [] ∧ shrLoansInVal v_old = [] ∧ mutBorrowsInVal v_old = [] ∧
      shrBorrowsInVal v_old = [] ∧ resBorrowsInVal v_old = [])
    (hw_noL : mutLoansInVal w = [] ∧ shrLoansInVal w = [] ∧ mutBorrowsInVal w = [] ∧
      shrBorrowsInVal w = [] ∧ resBorrowsInVal w = [])
    (step : AbsProjEntry → List AbsProjEntry)
    (hproj : ∀ e, ((e.kind = .projLoans ∨ (e.kind = .symProj ∧ e.isActiveLoan = true)) ∧
      ∀ x ∈ step e, x.kind = .projLoans ∨ (x.kind = .symProj ∧ x.isActiveLoan = true)) ∨ step e = [e])
    (Ω₂ : SymState)
    (hΩ₂_def : Ω₂ = { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap step } })
    (hmwf₂ : ProjMaskWF Ω₂)
    (hextDisj₂ : ∀ p ∈ ext.projs, projLoanRegionCount Ω₂ p.1 p.2 = 0)
    (hcons₂ : ProjRegionConservation ext.projs Ω₂) :
    CountingWF ext Ω₂ := by
  subst hΩ₂_def
  obtain ⟨cML, cMB, cSL, cSRB, _, _, _⟩ := reorgWF_replaceWithVal?_counts_full hread huniq hrep hc.projCov.maskWF
  obtain ⟨hExtShrIn, hExtShrOut, hExtProjIn⟩ :=
    reorgWF_replaceWithVal?_extPreserved_full hread huniq hrep
      hc.shrBacked.extShrInNonEndAbs hc.shrBacked.extShrNotOutside hc.projCov.extProjInNonEndAbs
      (fun ℓ _ => by simp [hv_noL.2.2.2.1, hv_noL.2.2.2.2, hw_noL.2.2.2.1, hw_noL.2.2.2.2])
  have hproj' : ∀ e, ((e.kind = .projLoans ∨ e.kind = .symProj) ∧
      ∀ x ∈ step e, x.kind = .projLoans ∨ x.kind = .symProj) ∨ step e = [e] := fun e =>
    (hproj e).imp (fun ⟨h1, h2⟩ => ⟨h1.imp id And.left, fun x hx => (h2 x hx).imp id And.left⟩) id
  obtain ⟨hflat, hcML₂, hcSL₂, hcMB₂, _⟩ := reorgWF_mapAbs_projOnly_counts (Ω := Ω₁) step hproj'
  have hML : ∀ ℓ, ({ Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap step } } : SymState).allMutLoans.count ℓ =
      Ω.allMutLoans.count ℓ := fun ℓ => by
    rw [hcML₂ ℓ]; have := cML ℓ; simp only [hv_noL.1, hw_noL.1, List.count_nil] at this; omega
  have hMB : ∀ ℓ, ({ Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap step } } : SymState).allMutBorrows.count ℓ =
      Ω.allMutBorrows.count ℓ := fun ℓ => by
    rw [hcMB₂ ℓ]; have := cMB ℓ; simp only [hv_noL.2.2.1, hw_noL.2.2.1, List.count_nil] at this; omega
  have hSL : ∀ ℓ, ({ Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap step } } : SymState).allShrLoans.count ℓ =
      Ω.allShrLoans.count ℓ := fun ℓ => by
    rw [hcSL₂ ℓ]; have := cSL ℓ; simp only [hv_noL.2.1, hw_noL.2.1, List.count_nil] at this; omega
  have hnoSrb : ∀ x, (x.kind = .projLoans ∨ x.kind = .symProj) →
      shrBorrowsInAbsEntry x = [] ∧ resBorrowsInAbsEntry x = [] := fun x hx => by
    rcases hx with h | h <;> cases x <;> simp [AbsProjEntry.kind] at h <;> exact ⟨rfl, rfl⟩
  have hSRB_abs : ∀ A : RegionAbs, ∀ ℓ,
      (shrBorrowsInAbs { A with entries := A.entries.flatMap step } ++ resBorrowsInAbs { A with entries := A.entries.flatMap step }).count ℓ =
      (shrBorrowsInAbs A ++ resBorrowsInAbs A).count ℓ := fun A ℓ => by
    simp only [shrBorrowsInAbs, resBorrowsInAbs, List.count_append]
    have h1 := hflat shrBorrowsInAbsEntry ℓ (fun x hx => (hnoSrb x hx).1) A
    have h2 := hflat resBorrowsInAbsEntry ℓ (fun x hx => (hnoSrb x hx).2) A
    omega
  have hSRB : ∀ ℓ, ({ Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap step } } : SymState).allShrResBorrows.count ℓ =
      Ω.allShrResBorrows.count ℓ := fun ℓ => by
    rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq]
    have h1 := cSRB ℓ
    simp only [hv_noL.2.2.2.1, hv_noL.2.2.2.2, hw_noL.2.2.2.1, hw_noL.2.2.2.2, List.append_nil, List.count_nil] at h1
    rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq] at h1
    have hAs : ∀ (As : List RegionAbs),
        ((As.map fun A => { A with entries := A.entries.flatMap step }).flatMap fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B).count ℓ =
        (As.flatMap fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B).count ℓ := fun As => by
      induction As with | nil => simp | cons B Bs ihb => simp only [List.map_cons, List.flatMap_cons, List.count_append, hSRB_abs B ℓ, ihb]
    change (Ω₁.locals.toList.flatMap _).count ℓ + (Ω₁.anons.toList.flatMap _).count ℓ +
      ((Ω₁.abs.map _).flatMap _).count ℓ = _
    rw [hAs Ω₁.abs]; omega
  have hcbsr_iff : ∀ A : RegionAbs, ∀ ℓ,
      ({ A with entries := A.entries.flatMap step } : RegionAbs).containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ := fun A ℓ => by
    apply Bool.eq_iff_iff.mpr
    rw [cntRegionAbs_containsBorrowShrRes_iff, cntRegionAbs_containsBorrowShrRes_iff, hSRB_abs A ℓ]
  refine
    { shrBacked :=
        { extShrNodup := hc.shrBacked.extShrNodup
          extShrDisjMut := fun ℓ hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mpr hm)
            rw [hML ℓ] at hp; exact hc.shrBacked.extShrDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp hp))
          extShrDisjShr := fun ℓ hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mpr hs)
            rw [hSL ℓ] at hp; exact hc.shrBacked.extShrDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp hp))
          extShrInNonEndAbs := fun ℓ hl => by
            obtain ⟨B, hB, hcan, hcB⟩ := hExtShrIn ℓ hl
            exact ⟨{ B with entries := B.entries.flatMap step }, List.mem_map.mpr ⟨B, hB, rfl⟩, hcan, (hcbsr_iff B ℓ).trans hcB⟩
          extShrNotOutside := fun ℓ hl =>
            ⟨(hExtShrOut ℓ hl).1, (hExtShrOut ℓ hl).2.1, fun ⟨B', hB', hcan, hcB⟩ => by
              obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
              rw [hcbsr_iff B ℓ] at hcB; exact (hExtShrOut ℓ hl).2.2 ⟨B, hB, hcan, hcB⟩⟩
          backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans _).mpr fun ℓ hpos => by
            rw [hSL ℓ]; rw [hSRB ℓ] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ hpos }
      mutCons :=
        { extNodup := hc.mutCons.extNodup
          extDisjMut := fun ℓ hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ).mpr hm)
            rw [hML ℓ] at hp; exact hc.mutCons.extDisjMut ℓ hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp (List.count_pos_iff.mp hp))
          extDisjShr := fun ℓ hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ).mpr hs)
            rw [hSL ℓ] at hp; exact hc.mutCons.extDisjShr ℓ hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp (List.count_pos_iff.mp hp))
          countEq := fun ℓ => by dsimp only [mutBorrowCount, mutLoanCount]; rw [hMB ℓ, hML ℓ]; exact hc.mutCons.countEq ℓ
          loanCountLe := fun ℓ => by dsimp only [mutLoanCount]; rw [hML ℓ]; exact hc.mutCons.loanCountLe ℓ }
      projCov :=
        { maskWF := hmwf₂
          extProjNodup := hc.projCov.extProjNodup
          extProjNoErased := hc.projCov.extProjNoErased
          extProjDisjLoan := hextDisj₂
          extProjInNonEndAbs := fun p hp => by
            obtain ⟨B, hB, hcan, τ, R, heB, hpR⟩ := hExtProjIn p hp
            refine ⟨{ B with entries := B.entries.flatMap step }, List.mem_map.mpr ⟨B, hB, rfl⟩, hcan, τ, R, ?_, hpR⟩
            refine List.mem_flatMap.mpr ⟨.projBorrows p.1 τ R, heB, ?_⟩
            rcases hproj (.projBorrows p.1 τ R) with ⟨h1 | ⟨h1, _⟩, _⟩ | heq
            · cases h1
            · cases h1
            · rw [heq]; exact .head _
          conservation := hcons₂ }
      extMutShrDisj := hc.extMutShrDisj }

private theorem reorgWF_expandEntries_step_sum {σs : List SymId} {tys : List SymTy}
    {R : List RegionVar} (σ₀ : SymId) {ρ : RegionVar} :
    let step_e := (σs.zip tys).filterMap fun (σᵢ, tᵢ) =>
      let Rᵢ := R.filter (tᵢ.containsRegion ·)
      if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
    (step_e.map (AbsProjEntry.countProjLoanRegion σ₀ ρ)).sum =
      if R.contains ρ then
        ((σs.zip tys).map fun (σᵢ, tᵢ) => if σᵢ == σ₀ && tᵢ.hasBorrows && tᵢ.containsRegion ρ then 1 else 0).sum
      else 0 := by
  intro step_e
  have hconv : ∀ (xs : List (SymId × SymTy)),
      (((xs.filterMap fun p =>
          let Rᵢ := R.filter (p.2.containsRegion ·)
          if p.2.hasBorrows && !Rᵢ.isEmpty then some (.projLoans p.1 p.2 Rᵢ) else none).map
          (AbsProjEntry.countProjLoanRegion σ₀ ρ)).sum) =
      (xs.map fun p =>
        let Rᵢ := R.filter (p.2.containsRegion ·)
        if p.2.hasBorrows && !Rᵢ.isEmpty && (p.1 == σ₀) && Rᵢ.contains ρ then 1 else 0).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons p xs ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      by_cases hc : (p.2.hasBorrows && !(R.filter (p.2.containsRegion ·)).isEmpty) = true
      · simp only [hc, ↓reduceIte, List.map_cons, List.sum_cons, AbsProjEntry.countProjLoanRegion, ih, Bool.true_and]
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, Bool.false_and, ih, Nat.zero_add]
  dsimp only [step_e]; rw [hconv]
  by_cases hR : R.contains ρ = true
  · simp only [hR, ↓reduceIte]
    apply congrArg List.sum; apply List.map_congr_left; intro ⟨σᵢ, tᵢ⟩ _
    by_cases htb : tᵢ.hasBorrows = true <;> by_cases htr : tᵢ.containsRegion ρ = true
    · have hmem : ρ ∈ R.filter (tᵢ.containsRegion ·) :=
        List.mem_filter.mpr ⟨List.contains_iff_mem.mp hR, htr⟩
      have hne : (R.filter (tᵢ.containsRegion ·)).isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hmem)
      have hcon : (R.filter (tᵢ.containsRegion ·)).contains ρ = true := List.contains_iff_mem.mpr hmem
      rw [hcon]
      simp [htb, htr, hne]
    · have hcf : (R.filter (tᵢ.containsRegion ·)).contains ρ = false :=
        Bool.eq_false_iff.mpr fun hm => absurd (List.mem_filter.mp (List.contains_iff_mem.mp hm)).2 htr
      rw [hcf]; simp [htb, Bool.eq_false_iff.mpr htr]
    all_goals simp [htb, htr]
  · simp only [Bool.eq_false_iff.mpr hR, Bool.false_eq_true, ↓reduceIte]
    exact cntList_sum_eq_zero_of_all fun ⟨σᵢ, tᵢ⟩ _ => by
      have hcf : (R.filter (tᵢ.containsRegion ·)).contains ρ = false :=
        Bool.eq_false_iff.mpr fun hm => hR (List.contains_iff_mem.mpr (List.mem_filter.mp (List.contains_iff_mem.mp hm)).1)
      rw [hcf]; simp

private theorem reorgWF_expandEntries_zip_CountingWF {ext : ExtSigEnv} {Ω Ω₁ : SymState}
    {t : SymLoanTarget} {τ₀ : SymTy} {w : SymVal} {σ : SymId} {σs : List SymId} {tys : List SymTy}
    (hc : CountingWF ext Ω)
    (hread : t.read? Ω = some (.symB σ τ₀))
    (hτ_sub : ∀ tᵢ ∈ tys, ∀ ρ, ρ ≠ .erased → tᵢ.containsRegion ρ = true → τ₀.containsRegion ρ = true)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hrep : t.replaceWithVal? Ω w = some Ω₁)
    (hw_symB : ∀ σ₀ ρ, ρ ≠ .erased → w.countSymBRegion σ₀ ρ =
      ((σs.zip tys).map fun (σ', ty) => if σ' == σ₀ && ty.hasBorrows && ty.containsRegion ρ then 1 else 0).sum)
    (hw_noL : mutLoansInVal w = [] ∧ shrLoansInVal w = [] ∧ mutBorrowsInVal w = [] ∧
      shrBorrowsInVal w = [] ∧ resBorrowsInVal w = [])
    (_hlen : σs.length = tys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (step : AbsProjEntry → List AbsProjEntry)
    (hstep_proj : ∀ e, ((e.kind = .projLoans ∨ (e.kind = .symProj ∧ e.isActiveLoan = true)) ∧
      ∀ x ∈ step e, x.kind = .projLoans ∨ (x.kind = .symProj ∧ x.isActiveLoan = true)) ∨ step e = [e])
    (hstep_non : ∀ e, ¬ (e.symId? = some σ ∧ e.isActiveLoan = true) → step e = [e])
    (hstep_in : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      ∃ ty_e R, e = .projLoans σ ty_e R ∧
        step e = ((σs.zip tys).filterMap fun (σᵢ, tᵢ) =>
          let Rᵢ := R.filter (tᵢ.containsRegion ·)
          if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none) ∧
        (∀ ρ ∈ R, (SymTy.tuple tys).containsRegion ρ = true))
    (Ω₂ : SymState)
    (hΩ₂_def : Ω₂ = { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap step } }) :
    CountingWF ext Ω₂ := by
  have hnoσ : σ ∉ σs := fun hm => hfresh σ hm (reorgWF_loanTarget_containsSym hread)
  have habs_pres := (reorgWF_replaceWithVal?_nonTop_absInfo hread huniq hnonHole hrep).2
  have hstep_in₁ : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      ∃ ty_e R, e = .projLoans σ ty_e R ∧
        step e = ((σs.zip tys).filterMap fun (σᵢ, tᵢ) =>
          let Rᵢ := R.filter (tᵢ.containsRegion ·)
          if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none) ∧
        (∀ ρ ∈ R, (SymTy.tuple tys).containsRegion ρ = true) :=
    fun A hA e he hs ha => by
      obtain ⟨A₀, hA₀, hsub⟩ := habs_pres σ A hA
      exact hstep_in A₀ hA₀ e (hsub e he hs ha) hs ha
  have hv_noL : mutLoansInVal (.symB σ τ₀) = [] ∧ shrLoansInVal (.symB σ τ₀) = [] ∧
      mutBorrowsInVal (.symB σ τ₀) = [] ∧ shrBorrowsInVal (.symB σ τ₀) = [] ∧ resBorrowsInVal (.symB σ τ₀) = [] :=
    ⟨by simp [mutLoansInVal, collectInVal], by simp [shrLoansInVal, collectInVal],
     by simp [mutBorrowsInVal, collectInVal], by simp [shrBorrowsInVal, collectInVal], by simp [resBorrowsInVal, collectInVal]⟩
  obtain ⟨_, _, _, _, cPL₁, cPB₁, hmwf₁⟩ := reorgWF_replaceWithVal?_counts_full hread huniq hrep hc.projCov.maskWF
  have hm_step : ∀ A ∈ Ω₁.abs, ∀ x ∈ A.entries.flatMap step, AbsEntryMaskWF x := by
    intro A hA x hx
    obtain ⟨e, he, hxm⟩ := List.mem_flatMap.mp hx
    have hm_e := hmwf₁ A hA e he
    by_cases hm : e.symId? = some σ ∧ e.isActiveLoan = true
    · obtain ⟨ty_e, R, rfl, hst, _⟩ := hstep_in₁ A hA e he hm.1 hm.2
      rw [hst] at hxm; obtain ⟨⟨σᵢ, tᵢ⟩, _, hres⟩ := List.mem_filterMap.mp hxm
      dsimp only at hres; split at hres <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      injection hres with hx'; subst hx'
      refine ⟨?_, hm_e.2.1.filter _, fun hr => hm_e.2.2.1 (List.mem_filter.mp hr).1,
        fun ρ hρ => (List.mem_filter.mp hρ).2⟩
      intro hnil; simp [hnil] at hcond
    · rw [hstep_non e hm] at hxm; simp only [List.mem_singleton] at hxm; subst hxm; exact hm_e
  have hmwf₂ : ProjMaskWF Ω₂ := fun B hB x hx => by
    rw [hΩ₂_def] at hB; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB; exact hm_step A hA x hx
  have hPL_step_single : ∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, ∀ σ₀ ρ, ρ ≠ .erased →
      ((step e).map (AbsProjEntry.countProjLoanRegion σ₀ ρ)).sum =
      if e.symId? = some σ ∧ e.isActiveLoan = true then
        match e with
        | .projLoans _ _ R => if R.contains ρ then
            ((σs.zip tys).map fun (σᵢ, tᵢ) => if σᵢ == σ₀ && tᵢ.hasBorrows && tᵢ.containsRegion ρ then 1 else 0).sum else 0
        | _ => 0
      else e.countProjLoanRegion σ₀ ρ := by
    intro A hA e he σ₀ ρ hne
    by_cases hm : e.symId? = some σ ∧ e.isActiveLoan = true
    · obtain ⟨ty_e, R, rfl, hst, _⟩ := hstep_in₁ A hA e he hm.1 hm.2
      simp only [hm, hst]
      exact reorgWF_expandEntries_step_sum σ₀
    · simp only [hm, ↓reduceIte, hstep_non e hm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hPL_eq_of_not : ∀ σ₀ ρ, ρ ≠ .erased → σ₀ ≠ σ → σ₀ ∉ σs →
      projLoanRegionCount Ω₂ σ₀ ρ = projLoanRegionCount Ω σ₀ ρ := fun σ₀ ρ hne hneσ hnoσ₀ => by
    rw [← cPL₁ σ₀ ρ, hΩ₂_def]; dsimp only [projLoanRegionCount]
    rw [List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro A hA
    dsimp only [Function.comp_def, RegionAbs.countProjLoanRegion]
    have hxs : ∀ (xs : List AbsProjEntry), (∀ e ∈ xs, e ∈ A.entries) →
        ((xs.flatMap step).map (AbsProjEntry.countProjLoanRegion σ₀ ρ)).sum =
        (xs.map (AbsProjEntry.countProjLoanRegion σ₀ ρ)).sum := by
      intro xs hsub; induction xs with
      | nil => simp
      | cons e es ih =>
        have heA : e ∈ A.entries := hsub e (.head _)
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          ih (fun y hy => hsub y (.tail _ hy))]
        have h1 := hPL_step_single A hA e heA σ₀ ρ hne
        by_cases hm : e.symId? = some σ ∧ e.isActiveLoan = true
        · obtain ⟨ty_e, R, rfl, _, _⟩ := hstep_in₁ A hA e heA hm.1 hm.2
          have h0 : ((σs.zip tys).map fun x => if x.1 == σ₀ && x.2.hasBorrows && x.2.containsRegion ρ then 1 else 0).sum = 0 :=
            cntList_sum_eq_zero_of_all fun ⟨σᵢ, tᵢ⟩ hzp => by
              have hne' : σᵢ ≠ σ₀ := fun he => hnoσ₀ (he ▸ (List.of_mem_zip hzp).1)
              simp [beq_false_of_ne hne']
          have he0 : AbsProjEntry.countProjLoanRegion σ₀ ρ (.projLoans σ ty_e R) = 0 := by
            dsimp only [AbsProjEntry.countProjLoanRegion]; rw [beq_false_of_ne hneσ.symm]; rfl
          rw [h1, he0]; simp only [hm.1, hm.2, and_self, ↓reduceIte]
          by_cases hR : R.contains ρ = true
          · simp only [hR, ↓reduceIte]; exact congrArg (· + _) h0
          · simp only [Bool.eq_false_iff.mpr hR, Bool.false_eq_true, ↓reduceIte]
        · simp only [hm, ↓reduceIte] at h1; rw [h1]
    exact hxs A.entries (fun _ h => h)
  have hPL_σ_zero : ∀ ρ, ρ ≠ .erased → projLoanRegionCount Ω₂ σ ρ = 0 := fun ρ _ => by
    rw [hΩ₂_def]; dsimp only [projLoanRegionCount]
    apply cntList_sum_eq_zero_of_all; intro B hB; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    apply cntList_sum_eq_zero_of_all; intro x hx
    obtain ⟨e, he, hxm⟩ := List.mem_flatMap.mp hx
    by_cases hm : e.symId? = some σ ∧ e.isActiveLoan = true
    · obtain ⟨ty_e, R, rfl, hst, _⟩ := hstep_in₁ A hA e he hm.1 hm.2
      rw [hst] at hxm; obtain ⟨⟨σᵢ, tᵢ⟩, hzp, hres⟩ := List.mem_filterMap.mp hxm
      dsimp only at hres; split at hres <;> try contradiction
      injection hres with hx'; subst hx'
      have hne' : σᵢ ≠ σ := fun he => hnoσ (he ▸ (List.of_mem_zip hzp).1)
      simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hne']
    · rw [hstep_non e hm] at hxm; simp only [List.mem_singleton] at hxm; subst hxm
      cases x with
      | projLoans σ' _ _ =>
        have hne' : σ' ≠ σ := fun he => hm ⟨by rw [he]; rfl, rfl⟩
        dsimp only [AbsProjEntry.countProjLoanRegion]; rw [beq_false_of_ne hne']; rfl
      | symProj σ' _ _ il =>
        cases il with
        | false => simp [AbsProjEntry.countProjLoanRegion]
        | true =>
          have hne' : σ' ≠ σ := fun he => hm ⟨by rw [he]; rfl, rfl⟩
          dsimp only [AbsProjEntry.countProjLoanRegion]; rw [beq_false_of_ne hne']; rfl
      | _ => simp [AbsProjEntry.countProjLoanRegion]
  have hPB_delta : ∀ σ₀ ρ, ρ ≠ .erased →
      projBorrowRegionCount Ω₂ σ₀ ρ + (if σ₀ == σ && τ₀.containsRegion ρ then 1 else 0) =
      projBorrowRegionCount Ω σ₀ ρ + w.countSymBRegion σ₀ ρ := fun σ₀ ρ hne => by
    have hpb := cPB₁ σ₀ ρ hne
    have hsym0 : (SymVal.symB σ τ₀).countSymBRegion σ₀ ρ = if σ₀ == σ && τ₀.containsRegion ρ then 1 else 0 := by
      by_cases hσ : σ = σ₀ <;> by_cases hτ : τ₀.containsRegion ρ = true <;>
        simp [SymVal.countSymBRegion, bne_iff_ne.mpr hne, hσ, hτ, Ne.symm]
    rw [hsym0] at hpb
    have hmap_pb : projBorrowRegionCount Ω₂ σ₀ ρ = projBorrowRegionCount Ω₁ σ₀ ρ := by
      rw [hΩ₂_def]; dsimp only [projBorrowRegionCount]
      congr 1; rw [List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro A _
      dsimp only [Function.comp_def, RegionAbs.countProjBorrowRegion]
      clear hpb hmwf₂ hm_step
      induction A.entries with
      | nil => simp
      | cons e es ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
        rcases hstep_proj e with ⟨h1, hxs⟩ | heq
        · have he0 : e.countProjBorrowRegion σ₀ ρ = 0 := by
            cases e with
            | projLoans _ _ _ => rfl
            | symProj _ _ _ il =>
              cases il with
              | false => exfalso; rcases h1 with h | ⟨_, h⟩ <;> cases h
              | true => rfl
            | _ => rcases h1 with h | ⟨h, _⟩ <;> cases h
          have hs0 : ((step e).map (AbsProjEntry.countProjBorrowRegion σ₀ ρ)).sum = 0 :=
            cntList_sum_eq_zero_of_all fun x hx => by
              have hx1 := hxs x hx
              cases x with
              | projLoans _ _ _ => rfl
              | symProj _ _ _ il =>
                cases il with
                | false => exfalso; rcases hx1 with h | ⟨_, h⟩ <;> cases h
                | true => rfl
              | _ => rcases hx1 with h | ⟨h, _⟩ <;> cases h
          rw [he0, hs0]
        · rw [heq]; simp
    omega
  have hextDisj₂ : ∀ p ∈ ext.projs, projLoanRegionCount Ω₂ p.1 p.2 = 0 := fun ⟨σ₀, ρ⟩ hp => by
    have hne := hc.projCov.extProjNoErased _ hp
    by_cases hσ : σ₀ = σ
    · subst hσ; exact hPL_σ_zero ρ hne
    · by_cases hσs : σ₀ ∈ σs
      · exfalso
        obtain ⟨B, hB, _, τ', R, heB, _⟩ := hc.projCov.extProjInNonEndAbs (σ₀, ρ) hp
        exact hfresh σ₀ hσs (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.projBorrows σ₀ τ' R, heB, by simp [AbsProjEntry.containsSym]⟩⟩))
      · rw [hPL_eq_of_not σ₀ ρ hne hσ hσs]; exact hc.projCov.extProjDisjLoan _ hp
  have hcons₂ : ProjRegionConservation ext.projs Ω₂ := fun σ₀ ρ hne => by
    have hc1 := hc.projCov.conservation σ₀ ρ hne
    have hpb := hPB_delta σ₀ ρ hne
    dsimp only [ProjRegionConservation] at hc1 ⊢
    by_cases hσ : σ₀ = σ
    · subst hσ
      have hw0 : w.countSymBRegion σ₀ ρ = 0 := by
        rw [hw_symB σ₀ ρ hne]; exact cntList_sum_eq_zero_of_all fun ⟨σᵢ, _⟩ hzp => by
          have hne' : σᵢ ≠ σ₀ := fun he => hnoσ (he ▸ (List.of_mem_zip hzp).1)
          simp [beq_false_of_ne hne']
      rw [hPL_σ_zero ρ hne]
      rw [hw0, Nat.add_zero] at hpb
      by_cases hτ : τ₀.containsRegion ρ = true
      · obtain ⟨hnotExt, hL1, _⟩ := reorgWF_loanTarget_symB_covered hc.projCov hread hne hτ
        have hc0 : ext.projs.count (σ₀, ρ) = 0 := List.count_eq_zero.mpr hnotExt
        simp only [beq_self_eq_true, hτ, Bool.and_self, ↓reduceIte] at hpb
        rw [hc0] at hc1 ⊢; omega
      · have hL0 : projLoanRegionCount Ω σ₀ ρ = 0 := by
          dsimp only [projLoanRegionCount]; apply cntList_sum_eq_zero_of_all; intro A hA
          apply cntList_sum_eq_zero_of_all; intro e he
          by_cases hm : e.symId? = some σ₀ ∧ e.isActiveLoan = true
          · obtain ⟨ty_e, R, rfl, _, hR_cov⟩ := hstep_in A hA e he hm.1 hm.2
            have hR_f : R.contains ρ = false := by
              apply Bool.eq_false_iff.mpr; intro hr
              have hmem := hR_cov ρ (List.contains_iff_mem.mp hr)
              simp only [SymTy.containsRegion, SymTy.allRegions] at hmem
              obtain ⟨⟨tᵢ, htᵢ⟩, _, htr⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp hmem)
              have := hτ_sub tᵢ htᵢ ρ hne (by simpa [SymTy.containsRegion] using List.contains_iff_mem.mpr htr)
              exact absurd this hτ
            simp only [AbsProjEntry.countProjLoanRegion, hR_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          · cases e with
            | projLoans σ' _ _ =>
              have hne' : σ' ≠ σ₀ := fun he => hm ⟨by rw [he]; rfl, rfl⟩
              simp only [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hne', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            | symProj σ' _ _ il =>
              cases il with
              | false => simp [AbsProjEntry.countProjLoanRegion]
              | true =>
                have hne' : σ' ≠ σ₀ := fun he => hm ⟨by rw [he]; rfl, rfl⟩
                simp only [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hne', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            | _ => simp [AbsProjEntry.countProjLoanRegion]
        simp only [beq_self_eq_true, Bool.eq_false_iff.mpr hτ, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hpb
        omega
    · by_cases hσs : σ₀ ∈ σs
      · have hfr := hfresh σ₀ hσs
        have hB0 := projBorrowRegionCount_eq_zero_of_symFresh (Ω := Ω) (σ := σ₀) ρ hfr
        have hnotExt : (σ₀, ρ) ∉ ext.projs := fun hm => by
          obtain ⟨B, hB, _, τ', R, heB, _⟩ := hc.projCov.extProjInNonEndAbs (σ₀, ρ) hm
          exact hfr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.projBorrows σ₀ τ' R, heB, by simp [AbsProjEntry.containsSym]⟩⟩))
        have hc0 : ext.projs.count (σ₀, ρ) = 0 := List.count_eq_zero.mpr hnotExt
        simp only [beq_false_of_ne hσ, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpb
        have hB_eq : projBorrowRegionCount Ω₂ σ₀ ρ =
            ((σs.zip tys).map fun (σᵢ, tᵢ) => if σᵢ == σ₀ && tᵢ.hasBorrows && tᵢ.containsRegion ρ then 1 else 0).sum := by
          rw [← hw_symB σ₀ ρ hne]; omega
        have hle1 : ((σs.zip tys).map fun (σᵢ, tᵢ) => if σᵢ == σ₀ && tᵢ.hasBorrows && tᵢ.containsRegion ρ then 1 else 0).sum ≤ 1 := by
          have aux : ∀ (l1 : List SymId) (l2 : List SymTy), l1.Nodup →
              ((l1.zip l2).map fun (σᵢ, tᵢ) => if σᵢ == σ₀ && tᵢ.hasBorrows && tᵢ.containsRegion ρ then 1 else 0).sum ≤ 1 := by
            intro l1 l2 hnd; induction l1 generalizing l2 with
            | nil => simp
            | cons a l1' ih =>
              cases l2 with
              | nil => simp
              | cons b l2' =>
                rw [List.nodup_cons] at hnd
                simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
                by_cases ha : a = σ₀
                · subst ha
                  have hrest0 : ((l1'.zip l2').map fun (σᵢ, tᵢ) => if σᵢ == a && tᵢ.hasBorrows && tᵢ.containsRegion ρ then 1 else 0).sum = 0 :=
                    cntList_sum_eq_zero_of_all fun ⟨σᵢ, _⟩ hzp => by
                      have hne' : σᵢ ≠ a := fun he => hnd.1 (he ▸ (List.of_mem_zip hzp).1)
                      simp [beq_false_of_ne hne']
                  rw [hrest0]; split <;> omega
                · have ih' := ih l2' hnd.2
                  simp only [beq_false_of_ne ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih'
          exact aux σs tys hnodup
        have hL_eq : projLoanRegionCount Ω₂ σ₀ ρ =
            ((σs.zip tys).map fun (σᵢ, tᵢ) => if σᵢ == σ₀ && tᵢ.hasBorrows && tᵢ.containsRegion ρ then 1 else 0).sum := by
          by_cases h_ex : ∃ tᵢ ∈ tys, tᵢ.hasBorrows = true ∧ tᵢ.containsRegion ρ = true
          · obtain ⟨tᵢ, htᵢ, _, htr⟩ := h_ex
            have hτ : τ₀.containsRegion ρ = true := hτ_sub tᵢ htᵢ ρ hne htr
            obtain ⟨_, hL_σ, _⟩ := reorgWF_loanTarget_symB_covered hc.projCov hread hne hτ
            have hL₁_σ : projLoanRegionCount Ω₁ σ ρ = 1 := by rw [cPL₁ σ ρ]; exact hL_σ
            rw [hΩ₂_def]; dsimp only [projLoanRegionCount]; rw [List.map_map]
            have hflat_m : ∀ (A : RegionAbs),
                ((A.entries.flatMap step).map (AbsProjEntry.countProjLoanRegion σ₀ ρ)).sum =
                (A.entries.map fun e => ((step e).map (AbsProjEntry.countProjLoanRegion σ₀ ρ)).sum).sum := fun A => by
              induction A.entries with | nil => simp | cons e es ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
            simp only [Function.comp_def, RegionAbs.countProjLoanRegion, hflat_m]
            apply reorgWF_nested_sum_unique_one Ω₁.abs (AbsProjEntry.countProjLoanRegion σ ρ)
              (fun e => ((step e).map (AbsProjEntry.countProjLoanRegion σ₀ ρ)).sum) hL₁_σ
            intro A hA e he
            by_cases hm : e.symId? = some σ ∧ e.isActiveLoan = true
            · obtain ⟨ty_e, R, rfl, _, _⟩ := hstep_in₁ A hA e he hm.1 hm.2
              have h1 := hPL_step_single A hA (.projLoans σ ty_e R) he σ₀ ρ hne
              simp only [AbsProjEntry.symId?, AbsProjEntry.isActiveLoan, and_self, ↓reduceIte] at h1
              by_cases hR : R.contains ρ = true
              · have hf1 : AbsProjEntry.countProjLoanRegion σ ρ (.projLoans σ ty_e R) = 1 := by
                  simp only [AbsProjEntry.countProjLoanRegion, beq_self_eq_true, Bool.true_and, hR, ↓reduceIte]
                simp only [hR, ↓reduceIte] at h1
                exact ⟨Or.inr hf1, by rw [hf1]; simp [h1]⟩
              · have hf0 : AbsProjEntry.countProjLoanRegion σ ρ (.projLoans σ ty_e R) = 0 := by
                  simp only [AbsProjEntry.countProjLoanRegion, beq_self_eq_true, Bool.true_and,
                    Bool.eq_false_iff.mpr hR, Bool.false_eq_true, ↓reduceIte]
                simp only [Bool.eq_false_iff.mpr hR, Bool.false_eq_true, ↓reduceIte] at h1
                exact ⟨Or.inl hf0, by rw [hf0]; simp [h1]⟩
            · have h1 := hPL_step_single A hA e he σ₀ ρ hne
              simp only [hm, ↓reduceIte] at h1
              have hf0 : e.countProjLoanRegion σ ρ = 0 := by
                cases e with
                | projLoans σ' _ _ =>
                  have hne' : σ' ≠ σ := fun he => hm ⟨by rw [he]; rfl, rfl⟩
                  dsimp only [AbsProjEntry.countProjLoanRegion]; rw [beq_false_of_ne hne']; rfl
                | symProj σ' _ _ il =>
                  cases il with
                  | false => simp [AbsProjEntry.countProjLoanRegion]
                  | true =>
                    have hne' : σ' ≠ σ := fun he => hm ⟨by rw [he]; rfl, rfl⟩
                    dsimp only [AbsProjEntry.countProjLoanRegion]; rw [beq_false_of_ne hne']; rfl
                | _ => simp [AbsProjEntry.countProjLoanRegion]
              have hg0 : e.countProjLoanRegion σ₀ ρ = 0 := by
                have hns := projLoanRegionCount_eq_zero_of_symFresh (Ω := Ω) (σ := σ₀) ρ hfr
                have hns₁ : projLoanRegionCount Ω₁ σ₀ ρ = 0 := by rw [cPL₁ σ₀ ρ]; exact hns
                dsimp only [projLoanRegionCount] at hns₁
                have := ProjCoverageWF.cntLe_sum_of_mem (f := RegionAbs.countProjLoanRegion σ₀ ρ) hA
                have := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjLoanRegion σ₀ ρ) he
                dsimp only [RegionAbs.countProjLoanRegion] at *; omega
              rw [hf0, h1, hg0]; exact ⟨Or.inl rfl, rfl⟩
          · have hr0 : ((σs.zip tys).map fun (σᵢ, tᵢ) => if σᵢ == σ₀ && tᵢ.hasBorrows && tᵢ.containsRegion ρ then 1 else 0).sum = 0 :=
              cntList_sum_eq_zero_of_all fun ⟨_, tᵢ⟩ hzp => by
                by_cases htb : tᵢ.hasBorrows = true <;> by_cases htr : tᵢ.containsRegion ρ = true
                · exact absurd ⟨tᵢ, (List.of_mem_zip hzp).2, htb, htr⟩ h_ex
                all_goals simp [htb, htr]
            rw [hr0, hΩ₂_def]; dsimp only [projLoanRegionCount]
            apply cntList_sum_eq_zero_of_all; intro B hB; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
            apply cntList_sum_eq_zero_of_all; intro x hx
            obtain ⟨e, he, hxm⟩ := List.mem_flatMap.mp hx
            by_cases hm : e.symId? = some σ ∧ e.isActiveLoan = true
            · obtain ⟨ty_e, R, rfl, hst, _⟩ := hstep_in₁ A hA e he hm.1 hm.2
              rw [hst] at hxm; obtain ⟨⟨σᵢ, tᵢ⟩, hzp, hres⟩ := List.mem_filterMap.mp hxm
              dsimp only at hres; split at hres <;> try contradiction
              rename_i hcond
              have htb : tᵢ.hasBorrows = true := ((Bool.and_eq_true _ _).mp hcond).1
              injection hres with hx'; subst hx'
              have htr : tᵢ.containsRegion ρ = false := by
                cases h : tᵢ.containsRegion ρ with | false => rfl | true => exact absurd ⟨tᵢ, (List.of_mem_zip hzp).2, htb, h⟩ h_ex
              have hR_f : (R.filter (tᵢ.containsRegion ·)).contains ρ = false := by
                apply Bool.eq_false_iff.mpr; intro hr
                have := (List.mem_filter.mp (List.contains_iff_mem.mp hr)).2
                rw [this] at htr; cases htr
              simp only [AbsProjEntry.countProjLoanRegion, hR_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            · rw [hstep_non e hm] at hxm; simp only [List.mem_singleton] at hxm; subst hxm
              have hns := projLoanRegionCount_eq_zero_of_symFresh (Ω := Ω) (σ := σ₀) ρ hfr
              have hns₁ : projLoanRegionCount Ω₁ σ₀ ρ = 0 := by rw [cPL₁ σ₀ ρ]; exact hns
              dsimp only [projLoanRegionCount] at hns₁
              have := ProjCoverageWF.cntLe_sum_of_mem (f := RegionAbs.countProjLoanRegion σ₀ ρ) hA
              have := ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countProjLoanRegion σ₀ ρ) he
              dsimp only [RegionAbs.countProjLoanRegion] at *; omega
        rw [hc0, hB_eq, hL_eq]; exact ⟨rfl, by omega⟩
      · have hw0 : w.countSymBRegion σ₀ ρ = 0 := by
          rw [hw_symB σ₀ ρ hne]; exact cntList_sum_eq_zero_of_all fun ⟨σᵢ, _⟩ hzp => by
            have hne' : σᵢ ≠ σ₀ := fun he => hσs (he ▸ (List.of_mem_zip hzp).1)
            simp [beq_false_of_ne hne']
        simp only [beq_false_of_ne hσ, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpb
        rw [hPL_eq_of_not σ₀ ρ hne hσ hσs, hw0] at *; omega
  exact reorgWF_replaceAndMapProj_CountingWF hc hread huniq hrep hv_noL hw_noL step hstep_proj Ω₂ hΩ₂_def hmwf₂ hextDisj₂ hcons₂

theorem CountingWF.expandSymBTuple_guarded {ext : ExtSigEnv} {Ω Ω₁ : SymState}
    {t : SymLoanTarget} {σ : SymId} {elemTys : List SymTy} {σs : List SymId}
    (hc : CountingWF ext Ω)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.symB σ (.tuple elemTys)))
    (hlen : σs.length = elemTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (hupd : t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) = some Ω₁)
    (hguard : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans) ∧
      (∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true)) :
    CountingWF ext { Ω₁ with abs := Ω₁.abs.map fun A =>
      { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } } := by
  let step : AbsProjEntry → List AbsProjEntry
    | .projLoans σ' (.tuple ts') R =>
      if σ' == σ then (σs.zip elemTys).filterMap fun (σᵢ, tᵢ) =>
        let Rᵢ := R.filter (tᵢ.containsRegion ·)
        if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
      else [.projLoans σ' (.tuple ts') R]
    | e => [e]
  have hnoL : ∀ (g : SymVal → List Nat), (∀ σ' ty, g (SymVal.mkSym σ' ty) = []) →
      ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty).flatMap g = [] := fun g hg =>
    List.flatMap_eq_nil_iff.mpr fun _ hv => by obtain ⟨⟨σ', ty⟩, _, rfl⟩ := List.mem_map.mp hv; exact hg σ' ty
  have hmk_no : ∀ σ' ty, mutLoansInVal (SymVal.mkSym σ' ty) = [] ∧ shrLoansInVal (SymVal.mkSym σ' ty) = [] ∧
      mutBorrowsInVal (SymVal.mkSym σ' ty) = [] ∧ shrBorrowsInVal (SymVal.mkSym σ' ty) = [] ∧ resBorrowsInVal (SymVal.mkSym σ' ty) = [] := by
    intro σ' ty; dsimp only [SymVal.mkSym]; split <;> exact ⟨by simp [mutLoansInVal, collectInVal],
      by simp [shrLoansInVal, collectInVal], by simp [mutBorrowsInVal, collectInVal],
      by simp [shrBorrowsInVal, collectInVal], by simp [resBorrowsInVal, collectInVal]⟩
  refine reorgWF_expandEntries_zip_CountingWF hc hlook
    (fun tᵢ htᵢ ρ _ htr => by
      simp only [SymTy.containsRegion, SymTy.allRegions] at htr ⊢
      exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨⟨tᵢ, htᵢ⟩, List.mem_attach _ _, List.contains_iff_mem.mp htr⟩))
    huniq hnonHole hupd
    (fun σ₀ ρ hne => by rw [SymVal.countSymBRegion.eq_def]; simp only [List.map_attach_eq_pmap, List.pmap_eq_map]; exact reorgWF_zip_mkSym_countSymBRegion σs elemTys σ₀ hne)
    ⟨by simpa [mutLoansInVal, collectInVal_tuple] using hnoL mutLoansInVal (fun σ' ty => (hmk_no σ' ty).1),
     by simpa [shrLoansInVal, collectInVal_tuple] using hnoL shrLoansInVal (fun σ' ty => (hmk_no σ' ty).2.1),
     by simpa [mutBorrowsInVal, collectInVal_tuple] using hnoL mutBorrowsInVal (fun σ' ty => (hmk_no σ' ty).2.2.1),
     by simpa [shrBorrowsInVal, collectInVal_tuple] using hnoL shrBorrowsInVal (fun σ' ty => (hmk_no σ' ty).2.2.2.1),
     by simpa [resBorrowsInVal, collectInVal_tuple] using hnoL resBorrowsInVal (fun σ' ty => (hmk_no σ' ty).2.2.2.2)⟩
    hlen hnodup hfresh step ?_ ?_ ?_ _ rfl
  · intro e; cases e with
    | projLoans σ' ty R =>
      cases ty with
      | tuple ts' =>
        left; refine ⟨Or.inl rfl, fun x hx => ?_⟩
        dsimp only [step] at hx; split at hx
        · obtain ⟨⟨σᵢ, tᵢ⟩, _, hres⟩ := List.mem_filterMap.mp hx
          dsimp only at hres; split at hres <;> try contradiction
          injection hres with hx'; subst hx'; exact Or.inl rfl
        · simp only [List.mem_singleton] at hx; subst hx; exact Or.inl rfl
      | _ => exact Or.inr rfl
    | _ => exact Or.inr rfl
  · intro e hnot
    cases e with
    | projLoans σ' ty R =>
      cases ty with
      | tuple ts' =>
        have hne : σ' ≠ σ := fun he => hnot ⟨by rw [he]; rfl, rfl⟩
        dsimp only [step]; rw [beq_false_of_ne hne]; rfl
      | _ => rfl
    | _ => rfl
  · intro A hA e he hs ha
    obtain ⟨⟨ts', hty, hk⟩, hR⟩ := hguard A hA e he hs ha
    cases e <;> simp only [AbsProjEntry.kind, AbsProjEntry.symId?, AbsProjEntry.ty?] at hk hs hty <;>
      try contradiction
    injection hs with hσ; subst hσ; injection hty with ht; subst ht
    exact ⟨.tuple ts', _, rfl, by simp [step], hR⟩

theorem CountingWF.expandSymBStruct_guarded {ext : ExtSigEnv} {Ω Ω₁ : SymState}
    {t : SymLoanTarget} {σ : SymId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
    {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
    {σs : List SymId}
    (hc : CountingWF ext Ω)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.symB σ (.adt id rs ts cs trs)))
    (hlen : σs.length = fieldTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (hupd : t.replaceWithVal? Ω
      (let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
       match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) = some Ω₁)
    (hτ_sub : ∀ tᵢ ∈ fieldTys, ∀ ρ, ρ ≠ .erased → tᵢ.containsRegion ρ = true →
      (SymTy.adt id rs ts cs trs).containsRegion ρ = true)
    (hguard : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ id' rs' ts' cs' trs', e.ty? = some (.adt id' rs' ts' cs' trs') ∧ e.kind = .projLoans) ∧
      (∀ ρ ∈ e.regions, (SymTy.tuple fieldTys).containsRegion ρ = true)) :
    CountingWF ext { Ω₁ with abs := Ω₁.abs.map fun A =>
      { A with entries := expandSymStructInEntries σ σs fieldTys A.entries } } := by
  let step : AbsProjEntry → List AbsProjEntry
    | .projLoans σ' (.adt id' rs' ts' cs' trs') R =>
      if σ' == σ then (σs.zip fieldTys).filterMap fun (σᵢ, tᵢ) =>
        let Rᵢ := R.filter (tᵢ.containsRegion ·)
        if tᵢ.hasBorrows && !Rᵢ.isEmpty then some (.projLoans σᵢ tᵢ Rᵢ) else none
      else [.projLoans σ' (.adt id' rs' ts' cs' trs') R]
    | e => [e]
  have hnoL : ∀ (g : SymVal → List Nat), (∀ σ' ty, g (SymVal.mkSym σ' ty) = []) →
      ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty).flatMap g = [] := fun g hg =>
    List.flatMap_eq_nil_iff.mpr fun _ hv => by obtain ⟨⟨σ', ty⟩, _, rfl⟩ := List.mem_map.mp hv; exact hg σ' ty
  have hmk_no : ∀ σ' ty, mutLoansInVal (SymVal.mkSym σ' ty) = [] ∧ shrLoansInVal (SymVal.mkSym σ' ty) = [] ∧
      mutBorrowsInVal (SymVal.mkSym σ' ty) = [] ∧ shrBorrowsInVal (SymVal.mkSym σ' ty) = [] ∧ resBorrowsInVal (SymVal.mkSym σ' ty) = [] := by
    intro σ' ty; dsimp only [SymVal.mkSym]; split <;> exact ⟨by simp [mutLoansInVal, collectInVal],
      by simp [shrLoansInVal, collectInVal], by simp [mutBorrowsInVal, collectInVal],
      by simp [shrBorrowsInVal, collectInVal], by simp [resBorrowsInVal, collectInVal]⟩
  refine reorgWF_expandEntries_zip_CountingWF hc hlook hτ_sub huniq hnonHole hupd
    (fun σ₀ ρ hne => by
      dsimp only
      cases var? <;> · rw [SymVal.countSymBRegion.eq_def]; simp only [List.map_attach_eq_pmap, List.pmap_eq_map]; exact reorgWF_zip_mkSym_countSymBRegion σs fieldTys σ₀ hne)
    (by
      cases var?
      · exact ⟨by simpa [mutLoansInVal, collectInVal_tuple] using hnoL mutLoansInVal (fun σ' ty => (hmk_no σ' ty).1),
         by simpa [shrLoansInVal, collectInVal_tuple] using hnoL shrLoansInVal (fun σ' ty => (hmk_no σ' ty).2.1),
         by simpa [mutBorrowsInVal, collectInVal_tuple] using hnoL mutBorrowsInVal (fun σ' ty => (hmk_no σ' ty).2.2.1),
         by simpa [shrBorrowsInVal, collectInVal_tuple] using hnoL shrBorrowsInVal (fun σ' ty => (hmk_no σ' ty).2.2.2.1),
         by simpa [resBorrowsInVal, collectInVal_tuple] using hnoL resBorrowsInVal (fun σ' ty => (hmk_no σ' ty).2.2.2.2)⟩
      · exact ⟨by simpa [mutLoansInVal, collectInVal_variant] using hnoL mutLoansInVal (fun σ' ty => (hmk_no σ' ty).1),
         by simpa [shrLoansInVal, collectInVal_variant] using hnoL shrLoansInVal (fun σ' ty => (hmk_no σ' ty).2.1),
         by simpa [mutBorrowsInVal, collectInVal_variant] using hnoL mutBorrowsInVal (fun σ' ty => (hmk_no σ' ty).2.2.1),
         by simpa [shrBorrowsInVal, collectInVal_variant] using hnoL shrBorrowsInVal (fun σ' ty => (hmk_no σ' ty).2.2.2.1),
         by simpa [resBorrowsInVal, collectInVal_variant] using hnoL resBorrowsInVal (fun σ' ty => (hmk_no σ' ty).2.2.2.2)⟩)
    hlen hnodup hfresh step ?_ ?_ ?_ _ rfl
  · intro e; cases e with
    | projLoans σ' ty R =>
      cases ty with
      | adt id' rs' ts' cs' trs' =>
        left; refine ⟨Or.inl rfl, fun x hx => ?_⟩
        dsimp only [step] at hx; split at hx
        · obtain ⟨⟨σᵢ, tᵢ⟩, _, hres⟩ := List.mem_filterMap.mp hx
          dsimp only at hres; split at hres <;> try contradiction
          injection hres with hx'; subst hx'; exact Or.inl rfl
        · simp only [List.mem_singleton] at hx; subst hx; exact Or.inl rfl
      | _ => exact Or.inr rfl
    | _ => exact Or.inr rfl
  · intro e hnot
    cases e with
    | projLoans σ' ty R =>
      cases ty with
      | adt id' rs' ts' cs' trs' =>
        have hne : σ' ≠ σ := fun he => hnot ⟨by rw [he]; rfl, rfl⟩
        dsimp only [step]; rw [beq_false_of_ne hne]; rfl
      | _ => rfl
    | _ => rfl
  · intro A hA e he hs ha
    obtain ⟨⟨id', rs', ts', cs', trs', hty, hk⟩, hR⟩ := hguard A hA e he hs ha
    cases e <;> simp only [AbsProjEntry.kind, AbsProjEntry.symId?, AbsProjEntry.ty?] at hk hs hty <;>
      try contradiction
    injection hs with hσ; subst hσ; injection hty with ht; subst ht
    exact ⟨.adt id' rs' ts' cs' trs', _, rfl, by simp [step], hR⟩

theorem CountingWF.expandSymBBox_guarded {ext : ExtSigEnv} {Ω Ω₁ : SymState}
    {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy}
    (hc : CountingWF ext Ω)
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.symB σ (.box innerTy)))
    (hbor : innerTy.hasBorrows = true)
    (hfresh : Ω.SymFresh σ')
    (hupd : t.replaceWithVal? Ω (.box (SymVal.mkSym σ' innerTy)) = some Ω₁)
    (hguard : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans) ∧
      (∀ ρ ∈ e.regions, innerTy.containsRegion ρ = true)) :
    CountingWF ext { Ω₁ with abs := Ω₁.abs.map fun A =>
      { A with entries := expandSymBoxInEntries σ σ' innerTy A.entries } } := by
  let step : AbsProjEntry → List AbsProjEntry
    | .projLoans σ₀ (.box bt) R =>
      if σ₀ == σ then
        let Rᵢ := R.filter (innerTy.containsRegion ·)
        if innerTy.hasBorrows && !Rᵢ.isEmpty then [.projLoans σ' innerTy Rᵢ] else []
      else [.projLoans σ₀ (.box bt) R]
    | e => [e]
  have hmk_no : mutLoansInVal (SymVal.mkSym σ' innerTy) = [] ∧ shrLoansInVal (SymVal.mkSym σ' innerTy) = [] ∧
      mutBorrowsInVal (SymVal.mkSym σ' innerTy) = [] ∧ shrBorrowsInVal (SymVal.mkSym σ' innerTy) = [] ∧
      resBorrowsInVal (SymVal.mkSym σ' innerTy) = [] := by
    dsimp only [SymVal.mkSym]; split <;> exact ⟨by simp [mutLoansInVal, collectInVal],
      by simp [shrLoansInVal, collectInVal], by simp [mutBorrowsInVal, collectInVal],
      by simp [shrBorrowsInVal, collectInVal], by simp [resBorrowsInVal, collectInVal]⟩
  refine reorgWF_expandEntries_zip_CountingWF (σs := [σ']) (tys := [innerTy]) hc hlook
    (fun tᵢ htᵢ ρ _ htr => by simp at htᵢ; subst htᵢ; simpa [SymTy.containsRegion, SymTy.allRegions] using htr) huniq hnonHole hupd
    (fun σ₀ ρ hne => by
      simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [SymVal.countSymBRegion.eq_def]
      dsimp only [SymVal.mkSym]
      by_cases htb : innerTy.hasBorrows = true <;> by_cases hσ : σ' = σ₀ <;> by_cases htr : innerTy.containsRegion ρ = true <;>
        simp [htb, SymVal.countSymBRegion, bne_iff_ne.mpr hne, hσ, htr, Ne.symm])
    (by simp only [mutLoansInVal, shrLoansInVal, mutBorrowsInVal, shrBorrowsInVal, resBorrowsInVal, collectInVal_box]
        exact ⟨hmk_no.1, hmk_no.2.1, hmk_no.2.2.1, hmk_no.2.2.2.1, hmk_no.2.2.2.2⟩)
    rfl (by simp) (fun s hs => by simp at hs; subst hs; exact hfresh) step ?_ ?_ ?_ _ rfl
  · intro e; cases e with
    | projLoans σ₀ ty R =>
      cases ty with
      | box bt =>
        left; refine ⟨Or.inl rfl, fun x hx => ?_⟩
        dsimp only [step] at hx; split at hx
        · split at hx
          · simp only [List.mem_singleton] at hx; subst hx; exact Or.inl rfl
          · cases hx
        · simp only [List.mem_singleton] at hx; subst hx; exact Or.inl rfl
      | _ => exact Or.inr rfl
    | _ => exact Or.inr rfl
  · intro e hnot
    cases e with
    | projLoans σ₀ ty R =>
      cases ty with
      | box bt =>
        have hne : σ₀ ≠ σ := fun he => hnot ⟨by rw [he]; rfl, rfl⟩
        dsimp only [step]; rw [beq_false_of_ne hne]; rfl
      | _ => rfl
    | _ => rfl
  · intro A hA e he hs ha
    obtain ⟨⟨bt, hty, hk⟩, hR⟩ := hguard A hA e he hs ha
    cases e <;> simp only [AbsProjEntry.kind, AbsProjEntry.symId?, AbsProjEntry.ty?] at hk hs hty <;>
      try contradiction
    injection hs with hσ; subst hσ; injection hty with ht; subst ht
    refine ⟨.box bt, _, rfl, ?_, fun ρ hρ => ?_⟩
    · simp only [step, beq_self_eq_true, ↓reduceIte, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons, List.filterMap_nil]
      split <;> rfl
    · simp only [SymTy.containsRegion, SymTy.allRegions]
      exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨⟨innerTy, .head _⟩, List.mem_attach _ _, List.contains_iff_mem.mp (hR ρ hρ)⟩)

theorem CountingWF.expandSymRefMut_guarded {ext : ExtSigEnv} {Ω Ω₁ : SymState}
    {h : SymHole} {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hc : CountingWF ext Ω)
    (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (hreg : ρ ≠ .erased) (hfreshLoan : Ω.LoanFresh ℓ)
    (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁)
    (hguard : ∀ ρ', ρ' ≠ .erased → innerTy.containsRegion ρ' = true → ρ' = ρ) :
    CountingWF ext (Ω₁.pushAbs
      { id := aid, regions := [ρ], parents := []
        entries := [.projBorrows σ (.ref ρ innerTy .Mut) [ρ], .loanMut ℓ innerTy], canEnd := true }) := by
  let A_new : RegionAbs :=
    { id := aid, regions := [ρ], parents := []
      entries := [.projBorrows σ (.ref ρ innerTy .Mut) [ρ], .loanMut ℓ innerTy], canEnd := true }
  let Ω' := Ω₁.pushAbs A_new
  have hnotExtMut : ℓ ∉ ext.mutLoans := hc.mutCons.loanFresh_not_mem_extLoans hfreshLoan
  have hnotExtShr : ℓ ∉ ext.shrLoans := cntLoanFresh_not_mem_extShr hc hfreshLoan
  obtain ⟨cML, cMB, cSL, cSRB, cPL, cPB, hmwf₁⟩ :=
    reorgWF_replaceWithVal?_counts_full (t := .symHole h) hlook (fun _ hc => by cases hc) hupd hc.projCov.maskWF
  obtain ⟨hExtShrIn, hExtShrOut, hExtProjIn⟩ :=
    reorgWF_replaceWithVal?_extPreserved_full (t := .symHole h) hlook (fun _ hc => by cases hc) hupd
      hc.shrBacked.extShrInNonEndAbs hc.shrBacked.extShrNotOutside hc.projCov.extProjInNonEndAbs
      (fun _ _ => by simp [shrBorrowsInVal, resBorrowsInVal, collectInVal, collectInVal_borrowMut])
  have hML : ∀ ℓ', Ω'.allMutLoans.count ℓ' = Ω.allMutLoans.count ℓ' + (if ℓ' == ℓ then 1 else 0) := fun ℓ' => by
    have h1 := cML ℓ'
    have hloc : Ω'.locals = Ω₁.locals := rfl; have han : Ω'.anons = Ω₁.anons := rfl
    have habs : Ω'.abs = Ω₁.abs ++ [A_new] := rfl
    have hm_old : mutLoansInVal (.symB σ (.ref ρ innerTy .Mut)) = [] := by simp [mutLoansInVal, collectInVal]
    have hm_new : mutLoansInVal (.borrowMut ℓ (.sym σ_in innerTy)) = [] := by simp [mutLoansInVal, collectInVal_borrowMut, collectInVal]
    rw [hm_old, hm_new, List.count_nil] at h1
    rw [count_allMutLoans_eq, hloc, han, habs, List.flatMap_append, List.count_append]
    rw [count_allMutLoans_eq] at h1
    have hA : ([A_new].flatMap mutLoansInAbs).count ℓ' = if ℓ' == ℓ then 1 else 0 := by
      by_cases hℓ' : ℓ' = ℓ <;> simp [A_new, mutLoansInAbs, mutLoansInAbsEntry, hℓ', Ne.symm]
    omega
  have hMB : ∀ ℓ', Ω'.allMutBorrows.count ℓ' = Ω.allMutBorrows.count ℓ' + (if ℓ' == ℓ then 1 else 0) := fun ℓ' => by
    have h1 := cMB ℓ'
    have hloc : Ω'.locals = Ω₁.locals := rfl; have han : Ω'.anons = Ω₁.anons := rfl
    have habs : Ω'.abs = Ω₁.abs ++ [A_new] := rfl
    have hmb_old : mutBorrowsInVal (.symB σ (.ref ρ innerTy .Mut)) = [] := by simp [mutBorrowsInVal, collectInVal]
    have hmb_new : mutBorrowsInVal (.borrowMut ℓ (.sym σ_in innerTy)) = [ℓ] := by
      rw [cntMutBorrowsInVal_borrowMut]; simp [mutBorrowsInVal, collectInVal]
    rw [hmb_old, hmb_new, List.count_nil] at h1
    rw [SymState.count_allMutBorrows_eq, hloc, han, habs, List.flatMap_append, List.count_append]
    rw [SymState.count_allMutBorrows_eq] at h1
    have hA : ([A_new].flatMap mutBorrowsInAbs).count ℓ' = 0 := by simp [A_new, mutBorrowsInAbs, mutBorrowsInAbsEntry]
    rw [hA]; by_cases hℓ' : ℓ' = ℓ <;> simp [hℓ', Ne.symm] at h1 ⊢ <;> omega
  have hSL : ∀ ℓ', Ω'.allShrLoans.count ℓ' = Ω.allShrLoans.count ℓ' := fun ℓ' => by
    have h1 := cSL ℓ'
    have hloc : Ω'.locals = Ω₁.locals := rfl; have han : Ω'.anons = Ω₁.anons := rfl
    have hst : Ω'.staticLoans = Ω₁.staticLoans := rfl; have habs : Ω'.abs = Ω₁.abs ++ [A_new] := rfl
    rw [count_allShrLoans_eq, hloc, han, hst, habs, List.flatMap_append, List.count_append]
    rw [count_allShrLoans_eq] at h1
    simp only [shrLoansInVal, collectInVal, collectInVal_borrowMut, List.append_nil, List.count_nil] at h1
    have hA : ([A_new].flatMap shrLoansInAbs).count ℓ' = 0 := by simp [A_new, shrLoansInAbs, shrLoansInAbsEntry]
    rw [hA]; omega
  have hSRB : ∀ ℓ', Ω'.allShrResBorrows.count ℓ' = Ω.allShrResBorrows.count ℓ' := fun ℓ' => by
    have h1 := cSRB ℓ'
    have hloc : Ω'.locals = Ω₁.locals := rfl; have han : Ω'.anons = Ω₁.anons := rfl
    have habs : Ω'.abs = Ω₁.abs ++ [A_new] := rfl
    rw [count_allShrResBorrows_eq, hloc, han, habs, List.flatMap_append, List.count_append]
    rw [count_allShrResBorrows_eq] at h1
    simp only [shrBorrowsInVal, resBorrowsInVal, collectInVal, collectInVal_borrowMut, List.append_nil, List.count_nil] at h1
    have hA : ([A_new].flatMap fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B).count ℓ' = 0 := by
      simp [A_new, shrBorrowsInAbs, resBorrowsInAbs, shrBorrowsInAbsEntry, resBorrowsInAbsEntry]
    rw [hA]; omega
  have hPL : ∀ σ₀ ρ', projLoanRegionCount Ω' σ₀ ρ' = projLoanRegionCount Ω σ₀ ρ' := fun σ₀ ρ' => by
    dsimp only [projLoanRegionCount, Ω', SymState.pushAbs]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    have hA : A_new.countProjLoanRegion σ₀ ρ' = 0 := by simp [A_new, RegionAbs.countProjLoanRegion, AbsProjEntry.countProjLoanRegion]
    rw [hA]; exact cPL σ₀ ρ'
  have hPB : ∀ σ₀ ρ', ρ' ≠ .erased → projBorrowRegionCount Ω' σ₀ ρ' = projBorrowRegionCount Ω σ₀ ρ' := fun σ₀ ρ' hne => by
    have h1 := cPB σ₀ ρ' hne
    have h_old : (SymVal.symB σ (.ref ρ innerTy .Mut)).countSymBRegion σ₀ ρ' = if σ₀ == σ && (ρ == ρ') then 1 else 0 := by
      have hreg_eq : (SymTy.ref ρ innerTy .Mut).containsRegion ρ' = (ρ == ρ') := by
        simp only [SymTy.containsRegion, SymTy.allRegions, List.contains_eq_mem]
        by_cases hρ' : ρ = ρ'
        · subst hρ'; simp
        · have hni : ρ' ∉ innerTy.allRegions := fun hm =>
            hρ' (hguard ρ' hne (by simpa [SymTy.containsRegion] using List.contains_iff_mem.mpr hm)).symm
          have ha : (ρ == ρ') = false := beq_false_of_ne hρ'
          simp [ha, hni, hρ', Ne.symm]
      rw [SymVal.countSymBRegion.eq_def]; dsimp only; rw [hreg_eq]
      by_cases hσ : σ = σ₀ <;> by_cases hρ' : ρ = ρ' <;>
        simp [bne_iff_ne.mpr hne, hσ, hρ', Ne.symm]
    have h_new : (SymVal.borrowMut ℓ (.sym σ_in innerTy)).countSymBRegion σ₀ ρ' = 0 := by
      rw [SymVal.countSymBRegion.eq_def]; simp [SymVal.countSymBRegion]
    dsimp only [projBorrowRegionCount, Ω', SymState.pushAbs]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    have hA : A_new.countProjBorrowRegion σ₀ ρ' = if σ₀ == σ && (ρ == ρ') then 1 else 0 := by
      simp only [A_new, RegionAbs.countProjBorrowRegion, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        AbsProjEntry.countProjBorrowRegion, List.contains_eq_mem, List.mem_singleton]
      by_cases hσ : σ₀ = σ <;> by_cases hρ' : ρ = ρ' <;> simp [hσ, hρ', Ne.symm]
    dsimp only [projBorrowRegionCount] at h1
    rw [h_old, h_new] at h1; rw [hA]; omega
  refine
    { shrBacked :=
        { extShrNodup := hc.shrBacked.extShrNodup
          extShrDisjMut := fun ℓ' hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω' ℓ').mpr hm)
            have hne : ℓ' ≠ ℓ := fun he => hnotExtShr (he ▸ hl)
            rw [hML ℓ', beq_false_of_ne hne] at hp; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hp
            exact hc.shrBacked.extShrDisjMut ℓ' hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ').mp (List.count_pos_iff.mp hp))
          extShrDisjShr := fun ℓ' hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ').mpr hs)
            rw [hSL ℓ'] at hp; exact hc.shrBacked.extShrDisjShr ℓ' hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ').mp (List.count_pos_iff.mp hp))
          extShrInNonEndAbs := fun ℓ' hl => by
            obtain ⟨B, hB, hcan, hcB⟩ := hExtShrIn ℓ' hl
            exact ⟨B, List.mem_append_left _ hB, hcan, hcB⟩
          extShrNotOutside := fun ℓ' hl =>
            ⟨(hExtShrOut ℓ' hl).1, (hExtShrOut ℓ' hl).2.1, fun ⟨B, hB, hcan, hcB⟩ =>
              (List.mem_append.mp hB).elim
                (fun hB₁ => (hExtShrOut ℓ' hl).2.2 ⟨B, hB₁, hcan, hcB⟩)
                (fun hBA => by
                  rw [List.mem_singleton] at hBA; subst hBA
                  simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcB
                  rcases hcB with ⟨e, he, hce⟩; simp [AbsProjEntry.containsBorrowShrRes] at he hce
                  rcases he with rfl | rfl <;> cases hce)⟩
          backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω').mpr fun ℓ' hpos => by
            rw [hSL ℓ']; rw [hSRB ℓ'] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ' hpos }
      mutCons :=
        { extNodup := hc.mutCons.extNodup
          extDisjMut := fun ℓ' hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω' ℓ').mpr hm)
            have hne : ℓ' ≠ ℓ := fun he => hnotExtMut (he ▸ hl)
            rw [hML ℓ', beq_false_of_ne hne] at hp; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hp
            exact hc.mutCons.extDisjMut ℓ' hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ').mp (List.count_pos_iff.mp hp))
          extDisjShr := fun ℓ' hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ').mpr hs)
            rw [hSL ℓ'] at hp; exact hc.mutCons.extDisjShr ℓ' hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ').mp (List.count_pos_iff.mp hp))
          countEq := fun ℓ' => by
            have hceq := hc.mutCons.countEq ℓ'
            dsimp only [mutBorrowCount, mutLoanCount] at hceq ⊢
            rw [hMB ℓ', hML ℓ']; omega
          loanCountLe := fun ℓ' => by
            by_cases hℓ' : ℓ' = ℓ
            · subst hℓ'
              have hz0 : Ω.allMutLoans.count ℓ' = 0 :=
                List.count_eq_zero.mpr (mt (mem_allMutLoans_iff_containsLoanMut Ω ℓ').mp hfreshLoan.not_containsLoanMut)
              have he0 : ext.mutLoans.count ℓ' = 0 := List.count_eq_zero.mpr hnotExtMut
              dsimp only [mutLoanCount]; rw [hML ℓ', beq_self_eq_true]; simp [hz0, he0]
            · have hle := hc.mutCons.loanCountLe ℓ'
              dsimp only [mutLoanCount] at hle ⊢
              rw [hML ℓ', beq_false_of_ne hℓ']; simpa using hle }
      projCov :=
        { maskWF := fun B hB e he => by
            rcases List.mem_append.mp hB with hB₁ | hBA
            · exact hmwf₁ B hB₁ e he
            · simp only [List.mem_singleton] at hBA; subst hBA
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · exact ⟨List.cons_ne_nil _ _, by simp, by simp [hreg.symm],
                  fun r hr => by simp at hr; subst hr; simp [SymTy.containsRegion, SymTy.allRegions]⟩
              · exact trivial
          extProjNodup := hc.projCov.extProjNodup
          extProjNoErased := hc.projCov.extProjNoErased
          extProjDisjLoan := fun p hp => by rw [hPL p.1 p.2]; exact hc.projCov.extProjDisjLoan p hp
          extProjInNonEndAbs := fun p hp => by
            obtain ⟨B, hB, hcan, τ, R, heB, hpR⟩ := hExtProjIn p hp
            exact ⟨B, List.mem_append_left _ hB, hcan, τ, R, heB, hpR⟩
          conservation := fun σ₀ ρ' hne => by
            dsimp only [ProjRegionConservation]; rw [hPB σ₀ ρ' hne, hPL σ₀ ρ']; exact hc.projCov.conservation σ₀ ρ' hne }
      extMutShrDisj := hc.extMutShrDisj }

theorem CountingWF.expandSymRefShr_guarded {ext : ExtSigEnv} {Ω Ω₁ : SymState}
    {t : SymLoanTarget} {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hc : CountingWF ext Ω)
    (huniq : ∀ aid₀, t.absId? = some aid₀ → Ω.UniqueAbsAt aid₀)
    (_hnonHole : ∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole)
    (hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared)))
    (hreg : ρ ≠ .erased) (hfreshLoan : Ω.LoanFresh ℓ) (hfreshSym : Ω.SymFresh σ_in)
    (hupd : t.replaceWithVal? Ω (.borrowShr ℓ innerTy) = some Ω₁)
    (hguard : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      ∀ ρ' ∈ e.regions, ρ' = ρ ∨ innerTy.containsRegion ρ' = true) :
    CountingWF ext (SymState.pushAbs
      { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
          { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
      { id := aid, regions := [ρ], parents := []
        entries := [.projBorrows σ (.ref ρ innerTy .Shared) [ρ],
                    .loanShr ℓ (SymVal.mkSym σ_in innerTy)], canEnd := true }) := by
  let step : AbsProjEntry → List AbsProjEntry
    | .projLoans σ' ty_e R =>
      if σ' == σ then
        (if R.contains ρ then [.projLoans σ ty_e [ρ]] else []) ++
        (if innerTy.hasBorrows then
          let R_in := R.filter (fun r => innerTy.containsRegion r)
          if R_in.isEmpty then [] else [.projLoans σ_in innerTy R_in] else [])
      else [.projLoans σ' ty_e R]
    | .symProj σ' ty_e R true =>
      if σ' == σ then
        (if R.contains ρ then [.symProj σ ty_e [ρ] true] else []) ++
        (if innerTy.hasBorrows then
          let R_in := R.filter (fun r => innerTy.containsRegion r)
          if R_in.isEmpty then [] else [.symProj σ_in innerTy R_in true] else [])
      else [.symProj σ' ty_e R true]
    | e => [e]
  let Ω₂ : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap step } }
  let A_new : RegionAbs :=
    { id := aid, regions := [ρ], parents := []
      entries := [.projBorrows σ (.ref ρ innerTy .Shared) [ρ], .loanShr ℓ (SymVal.mkSym σ_in innerTy)], canEnd := true }
  let Ω' := Ω₂.pushAbs A_new
  change CountingWF ext Ω'
  have hnoσ : σ_in ≠ σ := fun he => hfreshSym (he ▸ reorgWF_loanTarget_containsSym hlook)
  have hnotExtMut : ℓ ∉ ext.mutLoans := hc.mutCons.loanFresh_not_mem_extLoans hfreshLoan
  have hnotExtShr : ℓ ∉ ext.shrLoans := cntLoanFresh_not_mem_extShr hc hfreshLoan
  obtain ⟨cML, cMB, cSL, cSRB, cPL₁, cPB₁, hmwf₁⟩ := reorgWF_replaceWithVal?_counts_full hlook huniq hupd hc.projCov.maskWF
  obtain ⟨hExtShrIn, hExtShrOut, hExtProjIn⟩ :=
    reorgWF_replaceWithVal?_extPreserved_full hlook huniq hupd
      hc.shrBacked.extShrInNonEndAbs hc.shrBacked.extShrNotOutside hc.projCov.extProjInNonEndAbs
      (fun ℓ' hl => by
        have hne : ℓ' ≠ ℓ := fun he => hnotExtShr (he ▸ hl)
        simp [shrBorrowsInVal, resBorrowsInVal, collectInVal, Ne.symm hne])
  have hproj : ∀ e, ((e.kind = .projLoans ∨ (e.kind = .symProj ∧ e.isActiveLoan = true)) ∧
      ∀ x ∈ step e, x.kind = .projLoans ∨ (x.kind = .symProj ∧ x.isActiveLoan = true)) ∨ step e = [e] := by
    intro e; cases e with
    | projLoans σ' ty_e R =>
      left; refine ⟨Or.inl rfl, fun x hx => ?_⟩; dsimp only [step] at hx; split at hx
      · rcases List.mem_append.mp hx with h1 | h2
        · split at h1 <;> simp at h1; subst h1; exact Or.inl rfl
        · split at h2; split at h2 <;> simp at h2; subst h2; exact Or.inl rfl; cases h2
      · simp at hx; subst hx; exact Or.inl rfl
    | symProj σ' ty_e R il =>
      cases il with
      | false => exact Or.inr rfl
      | true =>
        left; refine ⟨Or.inr ⟨rfl, rfl⟩, fun x hx => ?_⟩; dsimp only [step] at hx; split at hx
        · rcases List.mem_append.mp hx with h1 | h2
          · split at h1 <;> simp at h1; subst h1; exact Or.inr ⟨rfl, rfl⟩
          · split at h2; split at h2 <;> simp at h2; subst h2; exact Or.inr ⟨rfl, rfl⟩; cases h2
        · simp at hx; subst hx; exact Or.inr ⟨rfl, rfl⟩
    | _ => exact Or.inr rfl
  obtain ⟨hflat, hcML₂, hcSL₂, hcMB₂, _⟩ := reorgWF_mapAbs_projOnly_counts (Ω := Ω₁) step
    (fun e => (hproj e).imp (fun ⟨h1, h2⟩ => ⟨h1.imp id And.left, fun x hx => (h2 x hx).imp id And.left⟩) id)
  have hmk_ml : mutLoansInVal (SymVal.mkSym σ_in innerTy) = [] := by dsimp only [SymVal.mkSym]; split <;> simp [mutLoansInVal, collectInVal]
  have hmk_sl : shrLoansInVal (SymVal.mkSym σ_in innerTy) = [] := by dsimp only [SymVal.mkSym]; split <;> simp [shrLoansInVal, collectInVal]
  have hmk_mb : mutBorrowsInVal (SymVal.mkSym σ_in innerTy) = [] := by dsimp only [SymVal.mkSym]; split <;> simp [mutBorrowsInVal, collectInVal]
  have hmk_sb : shrBorrowsInVal (SymVal.mkSym σ_in innerTy) = [] := by dsimp only [SymVal.mkSym]; split <;> simp [shrBorrowsInVal, collectInVal]
  have hmk_rb : resBorrowsInVal (SymVal.mkSym σ_in innerTy) = [] := by dsimp only [SymVal.mkSym]; split <;> simp [resBorrowsInVal, collectInVal]
  have hML : ∀ ℓ', Ω'.allMutLoans.count ℓ' = Ω.allMutLoans.count ℓ' := fun ℓ' => by
    have h1 := cML ℓ'; have h2 := hcML₂ ℓ'
    simp only [mutLoansInVal, collectInVal, List.count_nil] at h1
    change Ω₂.allMutLoans.count ℓ' = Ω₁.allMutLoans.count ℓ' at h2
    rw [count_allMutLoans_eq]; dsimp only [Ω', SymState.pushAbs]
    simp only [List.flatMap_append, List.count_append]
    rw [← Nat.add_assoc, ← count_allMutLoans_eq Ω₂ ℓ', h2]
    have hA : ([A_new].flatMap mutLoansInAbs).count ℓ' = 0 := by simp [A_new, mutLoansInAbs, mutLoansInAbsEntry, hmk_ml]
    rw [hA]; omega
  have hMB : ∀ ℓ', Ω'.allMutBorrows.count ℓ' = Ω.allMutBorrows.count ℓ' := fun ℓ' => by
    have h1 := cMB ℓ'; have h2 := hcMB₂ ℓ'
    simp only [mutBorrowsInVal, collectInVal, List.count_nil] at h1
    change Ω₂.allMutBorrows.count ℓ' = Ω₁.allMutBorrows.count ℓ' at h2
    rw [SymState.count_allMutBorrows_eq]; dsimp only [Ω', SymState.pushAbs]
    simp only [List.flatMap_append, List.count_append]
    rw [← Nat.add_assoc, ← SymState.count_allMutBorrows_eq Ω₂ ℓ', h2]
    have hA : ([A_new].flatMap mutBorrowsInAbs).count ℓ' = 0 := by simp [A_new, mutBorrowsInAbs, mutBorrowsInAbsEntry, hmk_mb]
    rw [hA]; omega
  have hSL : ∀ ℓ', Ω'.allShrLoans.count ℓ' = Ω.allShrLoans.count ℓ' + (if ℓ' == ℓ then 1 else 0) := fun ℓ' => by
    have h1 := cSL ℓ'; have h2 := hcSL₂ ℓ'
    simp only [shrLoansInVal, collectInVal, List.count_nil] at h1
    change Ω₂.allShrLoans.count ℓ' = Ω₁.allShrLoans.count ℓ' at h2
    rw [count_allShrLoans_eq]; dsimp only [Ω', SymState.pushAbs]
    simp only [List.flatMap_append, List.count_append]
    rw [← Nat.add_assoc, ← count_allShrLoans_eq Ω₂ ℓ', h2]
    have hA : ([A_new].flatMap shrLoansInAbs).count ℓ' = if ℓ' == ℓ then 1 else 0 := by
      by_cases hℓ' : ℓ' = ℓ <;> simp [A_new, shrLoansInAbs, shrLoansInAbsEntry, hmk_sl, hℓ', Ne.symm]
    omega
  have hSRB : ∀ ℓ', Ω'.allShrResBorrows.count ℓ' = Ω.allShrResBorrows.count ℓ' + (if ℓ' == ℓ then 1 else 0) := fun ℓ' => by
    have h1 := cSRB ℓ'
    have hs1 : (shrBorrowsInVal (.symB σ (.ref ρ innerTy .Shared)) ++ resBorrowsInVal (.symB σ (.ref ρ innerTy .Shared))).count ℓ' = 0 := by
      simp [shrBorrowsInVal, resBorrowsInVal, collectInVal]
    have hs2 : (shrBorrowsInVal (.borrowShr ℓ innerTy) ++ resBorrowsInVal (.borrowShr ℓ innerTy)).count ℓ' = if ℓ' == ℓ then 1 else 0 := by
      by_cases hℓ' : ℓ' = ℓ <;> simp [shrBorrowsInVal, resBorrowsInVal, collectInVal, hℓ', Ne.symm]
    rw [hs1, hs2] at h1
    have hmap : Ω₂.allShrResBorrows.count ℓ' = Ω₁.allShrResBorrows.count ℓ' := by
      rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq]
      have hno : ∀ x, (x.kind = .projLoans ∨ x.kind = .symProj) → shrBorrowsInAbsEntry x = [] ∧ resBorrowsInAbsEntry x = [] := fun x hx => by
        rcases hx with h | h <;> cases x <;> simp [AbsProjEntry.kind] at h <;> exact ⟨rfl, rfl⟩
      have hAs : ∀ As : List RegionAbs,
          ((As.map fun A => { A with entries := A.entries.flatMap step }).flatMap fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B).count ℓ' =
          (As.flatMap fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B).count ℓ' := fun As => by
        induction As with | nil => simp | cons B Bs ihb =>
          simp only [List.map_cons, List.flatMap_cons, List.count_append, ihb]
          have ha := hflat shrBorrowsInAbsEntry ℓ' (fun x hx => (hno x hx).1) B
          have hb := hflat resBorrowsInAbsEntry ℓ' (fun x hx => (hno x hx).2) B
          dsimp only [shrBorrowsInAbs, resBorrowsInAbs] at ha hb ⊢
          omega
      change (Ω₁.locals.toList.flatMap _).count ℓ' + (Ω₁.anons.toList.flatMap _).count ℓ' + ((Ω₁.abs.map _).flatMap _).count ℓ' = _
      rw [hAs Ω₁.abs]
    rw [count_allShrResBorrows_eq]; dsimp only [Ω', SymState.pushAbs]
    simp only [List.flatMap_append, List.count_append]
    rw [← Nat.add_assoc, ← count_allShrResBorrows_eq Ω₂ ℓ', hmap]
    have hA : ([A_new].flatMap fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B).count ℓ' = 0 := by
      simp [A_new, shrBorrowsInAbs, resBorrowsInAbs, shrBorrowsInAbsEntry, resBorrowsInAbsEntry, hmk_sb, hmk_rb]
    rw [hA]; omega
  have hPL_map : ∀ (f g : AbsProjEntry → Nat), (∀ e, ((step e).map f).sum = g e) →
      (Ω₂.abs.map fun A => (A.entries.map f).sum).sum = (Ω₁.abs.map fun A => (A.entries.map g).sum).sum := fun f g hfg => by
    dsimp only [Ω₂]; rw [List.map_map]
    apply congrArg List.sum; apply List.map_congr_left; intro A _
    dsimp only [Function.comp_def]; induction A.entries with
    | nil => simp
    | cons e es ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hfg e, ih]
  have hPL_step_σ : ∀ e ρ', ((step e).map (AbsProjEntry.countProjLoanRegion σ ρ')).sum =
      if ρ == ρ' then e.countProjLoanRegion σ ρ else 0 := fun e ρ' => by
    have hz1 : ∀ {R_in : List RegionVar}, ((if R_in.isEmpty then ([] : List AbsProjEntry) else [.projLoans σ_in innerTy R_in]).map
        (AbsProjEntry.countProjLoanRegion σ ρ')).sum = 0 := fun {R_in} => by
      split <;> simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hnoσ]
    have hz2 : ∀ {R_in : List RegionVar}, ((if R_in.isEmpty then ([] : List AbsProjEntry) else [.symProj σ_in innerTy R_in true]).map
        (AbsProjEntry.countProjLoanRegion σ ρ')).sum = 0 := fun {R_in} => by
      split <;> simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hnoσ]
    cases e with
    | projLoans σ' ty_e R =>
      dsimp only [step]; by_cases hσ' : σ' = σ
      · subst hσ'; simp only [beq_self_eq_true, ↓reduceIte, List.map_append, List.sum_append]
        have h1 : ((if innerTy.hasBorrows = true then let R_in := R.filter (fun r => innerTy.containsRegion r);
            if R_in.isEmpty = true then ([] : List AbsProjEntry) else [.projLoans σ_in innerTy R_in] else []).map
            (AbsProjEntry.countProjLoanRegion σ' ρ')).sum = 0 := by split; exact hz1; simp
        rw [h1, Nat.add_zero]
        by_cases hR : R.contains ρ = true
        · simp only [hR, ↓reduceIte, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero]
          by_cases hρ' : ρ = ρ'
          · subst hρ'; dsimp only [AbsProjEntry.countProjLoanRegion]; rw [hR]; simp
          · dsimp only [AbsProjEntry.countProjLoanRegion]
            rw [show [ρ].contains ρ' = false from by simp [Ne.symm hρ'], beq_false_of_ne hρ']; simp
        · simp only [Bool.eq_false_iff.mpr hR, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
          by_cases hρ' : ρ = ρ'
          · subst hρ'; dsimp only [AbsProjEntry.countProjLoanRegion]; rw [Bool.eq_false_iff.mpr hR]; simp
          · simp [beq_false_of_ne hρ']
      · simp only [beq_false_of_ne hσ', Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        by_cases hρ' : ρ = ρ' <;> simp [hρ', AbsProjEntry.countProjLoanRegion, beq_false_of_ne hσ']
    | symProj σ' ty_e R il =>
      cases il with
      | false => by_cases hρ' : ρ = ρ' <;> simp [step, hρ', AbsProjEntry.countProjLoanRegion]
      | true =>
        dsimp only [step]; by_cases hσ' : σ' = σ
        · subst hσ'; simp only [beq_self_eq_true, ↓reduceIte, List.map_append, List.sum_append]
          have h1 : ((if innerTy.hasBorrows = true then let R_in := R.filter (fun r => innerTy.containsRegion r);
              if R_in.isEmpty = true then ([] : List AbsProjEntry) else [.symProj σ_in innerTy R_in true] else []).map
              (AbsProjEntry.countProjLoanRegion σ' ρ')).sum = 0 := by split; exact hz2; simp
          rw [h1, Nat.add_zero]
          by_cases hR : R.contains ρ = true
          · simp only [hR, ↓reduceIte, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero]
            by_cases hρ' : ρ = ρ'
            · subst hρ'; dsimp only [AbsProjEntry.countProjLoanRegion]; rw [hR]; simp
            · dsimp only [AbsProjEntry.countProjLoanRegion]
              rw [show [ρ].contains ρ' = false from by simp [Ne.symm hρ'], beq_false_of_ne hρ']; simp
          · simp only [Bool.eq_false_iff.mpr hR, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
            by_cases hρ' : ρ = ρ'
            · subst hρ'; dsimp only [AbsProjEntry.countProjLoanRegion]; rw [Bool.eq_false_iff.mpr hR]; simp
            · simp [beq_false_of_ne hρ']
        · simp only [beq_false_of_ne hσ', Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          by_cases hρ' : ρ = ρ' <;> simp [hρ', AbsProjEntry.countProjLoanRegion, beq_false_of_ne hσ']
    | _ => by_cases hρ' : ρ = ρ' <;> simp [step, hρ', AbsProjEntry.countProjLoanRegion]
  have hPL_step_in : ∀ e ρ', ((step e).map (AbsProjEntry.countProjLoanRegion σ_in ρ')).sum =
      e.countProjLoanRegion σ_in ρ' +
        (if innerTy.hasBorrows && innerTy.containsRegion ρ' then e.countProjLoanRegion σ ρ' else 0) := fun e ρ' => by
    have hin_sum : ∀ R : List RegionVar,
        ((if innerTy.hasBorrows = true then let R_in := R.filter (fun r => innerTy.containsRegion r);
          if R_in.isEmpty = true then ([] : List AbsProjEntry) else [.projLoans σ_in innerTy R_in] else []).map
          (AbsProjEntry.countProjLoanRegion σ_in ρ')).sum =
        if innerTy.hasBorrows && innerTy.containsRegion ρ' then if R.contains ρ' then 1 else 0 else 0 := fun R => by
      by_cases htb : innerTy.hasBorrows = true
      · simp only [htb, ↓reduceIte, Bool.true_and]
        let R_in := R.filter (fun r => innerTy.containsRegion r)
        by_cases hemp : R_in.isEmpty = true
        · have hf : (innerTy.containsRegion ρ' && R.contains ρ') = false := by
            apply Bool.eq_false_iff.mpr; intro ha
            simp only [Bool.and_eq_true] at ha
            have hm : ρ' ∈ R_in := List.mem_filter.mpr ⟨List.contains_iff_mem.mp ha.2, ha.1⟩
            have hne : R_in ≠ [] := List.ne_nil_of_mem hm
            simp only [R_in] at hemp hne
            cases hfilt : R.filter (fun r => innerTy.containsRegion r) with
            | nil => exact hne hfilt
            | cons _ _ => rw [hfilt] at hemp; simp at hemp
          by_cases htr : innerTy.containsRegion ρ' = true <;> by_cases hR : R.contains ρ' = true <;> simp_all [R_in]
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
            AbsProjEntry.countProjLoanRegion, beq_self_eq_true, Bool.true_and, R_in]
          have hmem : (R.filter (fun r => innerTy.containsRegion r)).contains ρ' = (R.contains ρ' && innerTy.containsRegion ρ') := by
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.and_eq_true, List.contains_eq_mem, List.mem_filter, decide_eq_true_eq]
          rw [hmem]; by_cases htr : innerTy.containsRegion ρ' = true <;> by_cases hR : R.contains ρ' = true <;> simp [htr]
      · simp [Bool.eq_false_iff.mpr htb]
    have hins_sum : ∀ R : List RegionVar,
        ((if innerTy.hasBorrows = true then let R_in := R.filter (fun r => innerTy.containsRegion r);
          if R_in.isEmpty = true then ([] : List AbsProjEntry) else [.symProj σ_in innerTy R_in true] else []).map
          (AbsProjEntry.countProjLoanRegion σ_in ρ')).sum =
        if innerTy.hasBorrows && innerTy.containsRegion ρ' then if R.contains ρ' then 1 else 0 else 0 := fun R => by
      by_cases htb : innerTy.hasBorrows = true
      · simp only [htb, ↓reduceIte, Bool.true_and]
        let R_in := R.filter (fun r => innerTy.containsRegion r)
        by_cases hemp : R_in.isEmpty = true
        · have hf : (innerTy.containsRegion ρ' && R.contains ρ') = false := by
            apply Bool.eq_false_iff.mpr; intro ha
            simp only [Bool.and_eq_true] at ha
            have hm : ρ' ∈ R_in := List.mem_filter.mpr ⟨List.contains_iff_mem.mp ha.2, ha.1⟩
            have hne : R_in ≠ [] := List.ne_nil_of_mem hm
            simp only [R_in] at hemp hne
            cases hfilt : R.filter (fun r => innerTy.containsRegion r) with
            | nil => exact hne hfilt
            | cons _ _ => rw [hfilt] at hemp; simp at hemp
          by_cases htr : innerTy.containsRegion ρ' = true <;> by_cases hR : R.contains ρ' = true <;> simp_all [R_in]
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
            AbsProjEntry.countProjLoanRegion, beq_self_eq_true, Bool.true_and, R_in]
          have hmem : (R.filter (fun r => innerTy.containsRegion r)).contains ρ' = (R.contains ρ' && innerTy.containsRegion ρ') := by
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.and_eq_true, List.contains_eq_mem, List.mem_filter, decide_eq_true_eq]
          rw [hmem]; by_cases htr : innerTy.containsRegion ρ' = true <;> by_cases hR : R.contains ρ' = true <;> simp [htr]
      · simp [Bool.eq_false_iff.mpr htb]
    cases e with
    | projLoans σ' ty_e R =>
      dsimp only [step]; by_cases hσ' : σ' = σ
      · subst hσ'
        have h1 : ((if R.contains ρ = true then [.projLoans σ' ty_e [ρ]] else ([] : List AbsProjEntry)).map
            (AbsProjEntry.countProjLoanRegion σ_in ρ')).sum = 0 := by
          split <;> simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hnoσ.symm]
        simp only [beq_self_eq_true, ↓reduceIte, List.map_append, List.sum_append, h1, Nat.zero_add, hin_sum R]
        simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hnoσ.symm]
      · simp only [beq_false_of_ne hσ', Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        have h0 : AbsProjEntry.countProjLoanRegion σ ρ' (.projLoans σ' ty_e R) = 0 := by
          simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hσ']
        rw [h0]; split <;> simp
    | symProj σ' ty_e R il =>
      cases il with
      | false => simp [step, AbsProjEntry.countProjLoanRegion]
      | true =>
        dsimp only [step]; by_cases hσ' : σ' = σ
        · subst hσ'
          have h1 : ((if R.contains ρ = true then [.symProj σ' ty_e [ρ] true] else ([] : List AbsProjEntry)).map
              (AbsProjEntry.countProjLoanRegion σ_in ρ')).sum = 0 := by
            split <;> simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hnoσ.symm]
          simp only [beq_self_eq_true, ↓reduceIte, List.map_append, List.sum_append, h1, Nat.zero_add, hins_sum R]
          simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hnoσ.symm]
        · simp only [beq_false_of_ne hσ', Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          have h0 : AbsProjEntry.countProjLoanRegion σ ρ' (.symProj σ' ty_e R true) = 0 := by
            simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hσ']
          rw [h0]; split <;> simp
    | _ => simp [step, AbsProjEntry.countProjLoanRegion]
  have hPL_step_other : ∀ {σ₀} (_ : σ₀ ≠ σ) (_ : σ₀ ≠ σ_in) e ρ',
      ((step e).map (AbsProjEntry.countProjLoanRegion σ₀ ρ')).sum = e.countProjLoanRegion σ₀ ρ' := by
    intro σ₀ h1 h2 e ρ'
    cases e with
    | projLoans σ' ty_e R =>
      dsimp only [step]; by_cases hσ' : σ' = σ
      · subst hσ'
        have ha : ((if R.contains ρ then [.projLoans σ' ty_e [ρ]] else ([] : List AbsProjEntry)).map (AbsProjEntry.countProjLoanRegion σ₀ ρ')).sum = 0 := by
          split <;> simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne h1.symm]
        have hb : ((if innerTy.hasBorrows then let R_in := R.filter (fun r => innerTy.containsRegion r);
            if R_in.isEmpty then ([] : List AbsProjEntry) else [.projLoans σ_in innerTy R_in] else []).map
            (AbsProjEntry.countProjLoanRegion σ₀ ρ')).sum = 0 := by
          split
          · dsimp only; split <;> simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne h2.symm]
          · simp
        simp only [beq_self_eq_true, ↓reduceIte, List.map_append, List.sum_append, ha, hb, Nat.add_zero]
        simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne h1.symm]
      · simp [beq_false_of_ne hσ']
    | symProj σ' ty_e R il =>
      cases il with
      | false => simp [step]
      | true =>
        dsimp only [step]; by_cases hσ' : σ' = σ
        · subst hσ'
          have ha : ((if R.contains ρ then [.symProj σ' ty_e [ρ] true] else ([] : List AbsProjEntry)).map (AbsProjEntry.countProjLoanRegion σ₀ ρ')).sum = 0 := by
            split <;> simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne h1.symm]
          have hb : ((if innerTy.hasBorrows then let R_in := R.filter (fun r => innerTy.containsRegion r);
              if R_in.isEmpty then ([] : List AbsProjEntry) else [.symProj σ_in innerTy R_in true] else []).map
              (AbsProjEntry.countProjLoanRegion σ₀ ρ')).sum = 0 := by
            split
            · dsimp only; split <;> simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne h2.symm]
            · simp
          simp only [beq_self_eq_true, ↓reduceIte, List.map_append, List.sum_append, ha, hb, Nat.add_zero]
          simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne h1.symm]
        · simp [beq_false_of_ne hσ']
    | _ => simp [step]
  have hPL_σ : ∀ ρ', projLoanRegionCount Ω' σ ρ' = if ρ == ρ' then projLoanRegionCount Ω σ ρ else 0 := fun ρ' => by
    dsimp only [projLoanRegionCount, Ω', SymState.pushAbs]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hA : A_new.countProjLoanRegion σ ρ' = 0 := by simp [A_new, RegionAbs.countProjLoanRegion, AbsProjEntry.countProjLoanRegion]
    rw [hA, Nat.add_zero]
    change (Ω₂.abs.map fun A => (A.entries.map (AbsProjEntry.countProjLoanRegion σ ρ')).sum).sum = _
    rw [hPL_map (AbsProjEntry.countProjLoanRegion σ ρ') _ (fun e => hPL_step_σ e ρ')]
    have hs : ∀ As : List RegionAbs,
        (As.map fun A => (A.entries.map fun e => if ρ == ρ' then e.countProjLoanRegion σ ρ else 0).sum).sum =
        if ρ == ρ' then (As.map (RegionAbs.countProjLoanRegion σ ρ)).sum else 0 := fun As => by
      by_cases hρ' : ρ = ρ'
      · subst hρ'; simp only [beq_self_eq_true, ↓reduceIte]; rfl
      · simp only [beq_false_of_ne hρ', Bool.false_eq_true, ↓reduceIte]
        exact cntList_sum_eq_zero_of_all fun _ _ => cntList_sum_eq_zero_of_all fun _ _ => rfl
    rw [hs Ω₁.abs]; have := cPL₁ σ ρ; dsimp only [projLoanRegionCount] at this; rw [this]
  have hPL_in : ∀ ρ', projLoanRegionCount Ω' σ_in ρ' =
      if innerTy.hasBorrows && innerTy.containsRegion ρ' then projLoanRegionCount Ω σ ρ' else 0 := fun ρ' => by
    dsimp only [projLoanRegionCount, Ω', SymState.pushAbs]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hA : A_new.countProjLoanRegion σ_in ρ' = 0 := by simp [A_new, RegionAbs.countProjLoanRegion, AbsProjEntry.countProjLoanRegion]
    rw [hA, Nat.add_zero]
    change (Ω₂.abs.map fun A => (A.entries.map (AbsProjEntry.countProjLoanRegion σ_in ρ')).sum).sum = _
    rw [hPL_map (AbsProjEntry.countProjLoanRegion σ_in ρ') _ (fun e => hPL_step_in e ρ')]
    have hs : ∀ As : List RegionAbs,
        (As.map fun A => (A.entries.map fun e => e.countProjLoanRegion σ_in ρ' +
          if innerTy.hasBorrows && innerTy.containsRegion ρ' then e.countProjLoanRegion σ ρ' else 0).sum).sum =
        (As.map (RegionAbs.countProjLoanRegion σ_in ρ')).sum +
        if innerTy.hasBorrows && innerTy.containsRegion ρ' then (As.map (RegionAbs.countProjLoanRegion σ ρ')).sum else 0 := fun As => by
      by_cases hc : (innerTy.hasBorrows && innerTy.containsRegion ρ') = true
      · simp only [hc, ↓reduceIte]
        induction As with
        | nil => simp
        | cons B Bs ihb =>
          simp only [List.map_cons, List.sum_cons, ihb, RegionAbs.countProjLoanRegion]
          have hl : ∀ xs : List AbsProjEntry, (xs.map fun e => e.countProjLoanRegion σ_in ρ' + e.countProjLoanRegion σ ρ').sum =
              (xs.map (AbsProjEntry.countProjLoanRegion σ_in ρ')).sum + (xs.map (AbsProjEntry.countProjLoanRegion σ ρ')).sum := fun xs => by
            induction xs with | nil => simp | cons y ys ihy => simp only [List.map_cons, List.sum_cons, ihy]; omega
          rw [hl]; omega
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rfl
    rw [hs Ω₁.abs]
    have hns : projLoanRegionCount Ω₁ σ_in ρ' = 0 := by
      rw [cPL₁ σ_in ρ']; exact projLoanRegionCount_eq_zero_of_symFresh (Ω := Ω) (σ := σ_in) ρ' hfreshSym
    dsimp only [projLoanRegionCount] at hns; rw [hns, Nat.zero_add]
    have hcσ := cPL₁ σ ρ'; dsimp only [projLoanRegionCount] at hcσ; rw [hcσ]
  have hPL_other : ∀ {σ₀}, σ₀ ≠ σ → σ₀ ≠ σ_in → ∀ ρ', projLoanRegionCount Ω' σ₀ ρ' = projLoanRegionCount Ω σ₀ ρ' := by
    intro σ₀ h1 h2 ρ'
    dsimp only [projLoanRegionCount, Ω', SymState.pushAbs]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hA : A_new.countProjLoanRegion σ₀ ρ' = 0 := by simp [A_new, RegionAbs.countProjLoanRegion, AbsProjEntry.countProjLoanRegion]
    rw [hA, Nat.add_zero]
    change (Ω₂.abs.map fun A => (A.entries.map (AbsProjEntry.countProjLoanRegion σ₀ ρ')).sum).sum = _
    rw [hPL_map (AbsProjEntry.countProjLoanRegion σ₀ ρ') _ (fun e => hPL_step_other h1 h2 e ρ')]
    have := cPL₁ σ₀ ρ'; dsimp only [projLoanRegionCount] at this; exact this
  have hPB : ∀ σ₀ ρ', ρ' ≠ .erased →
      projBorrowRegionCount Ω' σ₀ ρ' + (if σ₀ == σ && (ρ == ρ' || innerTy.containsRegion ρ') then 1 else 0) =
      projBorrowRegionCount Ω σ₀ ρ' + (if σ₀ == σ && (ρ == ρ') then 1 else 0) +
        (if σ₀ == σ_in && innerTy.hasBorrows && innerTy.containsRegion ρ' then 1 else 0) := fun σ₀ ρ' hne => by
    have h1 := cPB₁ σ₀ ρ' hne
    have h_old : (SymVal.symB σ (.ref ρ innerTy .Shared)).countSymBRegion σ₀ ρ' =
        if σ₀ == σ && (ρ == ρ' || innerTy.containsRegion ρ') then 1 else 0 := by
      have hreg_eq : (SymTy.ref ρ innerTy .Shared).containsRegion ρ' = (ρ == ρ' || innerTy.containsRegion ρ') := by
        simp only [SymTy.containsRegion, SymTy.allRegions, List.contains_cons]
        by_cases hρ' : ρ = ρ'
        · subst hρ'; simp
        · simp [beq_false_of_ne hρ', beq_false_of_ne (Ne.symm hρ')]
      rw [SymVal.countSymBRegion.eq_def]; dsimp only; rw [hreg_eq]
      by_cases hσ : σ = σ₀ <;> by_cases hρ' : ρ = ρ' <;> by_cases htr : innerTy.containsRegion ρ' = true <;>
        simp [bne_iff_ne.mpr hne, hσ, hρ', htr, Ne.symm]
    have h_new : (SymVal.borrowShr ℓ innerTy).countSymBRegion σ₀ ρ' = 0 := by simp [SymVal.countSymBRegion]
    have hmap_pb : projBorrowRegionCount Ω₂ σ₀ ρ' = projBorrowRegionCount Ω₁ σ₀ ρ' := by
      dsimp only [projBorrowRegionCount, Ω']
      congr 1; rw [List.map_map]; apply congrArg List.sum; apply List.map_congr_left; intro A _
      dsimp only [Function.comp_def, RegionAbs.countProjBorrowRegion]
      induction A.entries with
      | nil => simp
      | cons e es ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
        rcases hproj e with ⟨h1', hxs⟩ | heq
        · have he0 : e.countProjBorrowRegion σ₀ ρ' = 0 := by
            cases e with
            | projLoans _ _ _ => rfl
            | symProj _ _ _ il =>
              cases il with | false => exfalso; rcases h1' with h | ⟨_, h⟩ <;> cases h | true => rfl
            | _ => rcases h1' with h | ⟨h, _⟩ <;> cases h
          have hs0 : ((step e).map (AbsProjEntry.countProjBorrowRegion σ₀ ρ')).sum = 0 :=
            cntList_sum_eq_zero_of_all fun x hx => by
              have hx1 := hxs x hx
              cases x with
              | projLoans _ _ _ => rfl
              | symProj _ _ _ il =>
                cases il with | false => exfalso; rcases hx1 with h | ⟨_, h⟩ <;> cases h | true => rfl
              | _ => rcases hx1 with h | ⟨h, _⟩ <;> cases h
          rw [he0, hs0]
        · rw [heq]; simp
    dsimp only [projBorrowRegionCount, Ω', SymState.pushAbs] at hmap_pb ⊢
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hA_pb : A_new.countProjBorrowRegion σ₀ ρ' =
        (if σ₀ == σ && (ρ == ρ') then 1 else 0) +
        (if σ₀ == σ_in && innerTy.hasBorrows && innerTy.containsRegion ρ' then 1 else 0) := by
      simp only [A_new, RegionAbs.countProjBorrowRegion, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        AbsProjEntry.countProjBorrowRegion, List.contains_eq_mem, List.mem_singleton]
      have hmk : (SymVal.mkSym σ_in innerTy).countSymBRegion σ₀ ρ' =
          if σ₀ == σ_in && innerTy.hasBorrows && innerTy.containsRegion ρ' then 1 else 0 := by
        rw [SymVal.countSymBRegion.eq_def]; dsimp only [SymVal.mkSym]
        by_cases htb : innerTy.hasBorrows = true <;> by_cases hσ : σ_in = σ₀ <;> by_cases htr : innerTy.containsRegion ρ' = true <;>
          simp [htb, bne_iff_ne.mpr hne, hσ, htr, Ne.symm]
      rw [hmk]; by_cases hσ : σ₀ = σ <;> by_cases hρ' : ρ = ρ' <;> simp [hσ, hρ', Ne.symm]
    dsimp only [projBorrowRegionCount] at h1
    rw [h_old, h_new] at h1; rw [hA_pb]; omega
  refine
    { shrBacked :=
        { extShrNodup := hc.shrBacked.extShrNodup
          extShrDisjMut := fun ℓ' hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω' ℓ').mpr hm)
            rw [hML ℓ'] at hp; exact hc.shrBacked.extShrDisjMut ℓ' hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ').mp (List.count_pos_iff.mp hp))
          extShrDisjShr := fun ℓ' hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ').mpr hs)
            have hne : ℓ' ≠ ℓ := fun he => hnotExtShr (he ▸ hl)
            rw [hSL ℓ', beq_false_of_ne hne] at hp; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hp
            exact hc.shrBacked.extShrDisjShr ℓ' hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ').mp (List.count_pos_iff.mp hp))
          extShrInNonEndAbs := fun ℓ' hl => by
            obtain ⟨B, hB, hcan, hcB⟩ := hExtShrIn ℓ' hl
            refine ⟨{ B with entries := B.entries.flatMap step }, List.mem_append_left _ (List.mem_map.mpr ⟨B, hB, rfl⟩), hcan, ?_⟩
            rw [cntRegionAbs_containsBorrowShrRes_iff] at hcB ⊢
            dsimp only [shrBorrowsInAbs, resBorrowsInAbs] at hcB ⊢
            have hno : ∀ x, (x.kind = .projLoans ∨ x.kind = .symProj) → shrBorrowsInAbsEntry x = [] ∧ resBorrowsInAbsEntry x = [] := fun x hx => by
              rcases hx with h | h <;> cases x <;> simp [AbsProjEntry.kind] at h <;> exact ⟨rfl, rfl⟩
            simp only [List.count_append] at hcB ⊢
            rw [hflat shrBorrowsInAbsEntry ℓ' (fun x hx => (hno x hx).1) B, hflat resBorrowsInAbsEntry ℓ' (fun x hx => (hno x hx).2) B]
            exact hcB
          extShrNotOutside := fun ℓ' hl =>
            ⟨(hExtShrOut ℓ' hl).1, (hExtShrOut ℓ' hl).2.1, fun ⟨B, hB, hcan, hcB⟩ => by
              rcases List.mem_append.mp hB with hB₂ | hBA
              · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB₂
                have hcB₀ : B₀.containsBorrowShrRes ℓ' = true := by
                  rw [cntRegionAbs_containsBorrowShrRes_iff] at hcB ⊢
                  dsimp only [shrBorrowsInAbs, resBorrowsInAbs] at hcB ⊢
                  have hno : ∀ x, (x.kind = .projLoans ∨ x.kind = .symProj) → shrBorrowsInAbsEntry x = [] ∧ resBorrowsInAbsEntry x = [] := fun x hx => by
                    rcases hx with h | h <;> cases x <;> simp [AbsProjEntry.kind] at h <;> exact ⟨rfl, rfl⟩
                  simp only [List.count_append] at hcB ⊢
                  rw [hflat shrBorrowsInAbsEntry ℓ' (fun x hx => (hno x hx).1) B₀, hflat resBorrowsInAbsEntry ℓ' (fun x hx => (hno x hx).2) B₀] at hcB
                  exact hcB
                exact (hExtShrOut ℓ' hl).2.2 ⟨B₀, hB₀, hcan, hcB₀⟩
              · rw [List.mem_singleton] at hBA; subst hBA
                simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcB
                rcases hcB with ⟨e, he, hce⟩
                simp only [A_new, List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl
                · cases hce
                · simp only [AbsProjEntry.containsBorrowShrRes] at hce
                  rw [← mem_shrOrResBorrowsInVal_iff, hmk_sb, hmk_rb] at hce; simp at hce⟩
          backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω').mpr fun ℓ' hpos => by
            rw [hSL ℓ']; rw [hSRB ℓ'] at hpos
            by_cases hℓ' : ℓ' = ℓ
            · subst hℓ'; simp only [beq_self_eq_true, ↓reduceIte]; omega
            · have hb := (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ' (by
                rw [beq_false_of_ne hℓ'] at hpos; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpos; exact hpos)
              rw [beq_false_of_ne hℓ']; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hb }
      mutCons :=
        { extNodup := hc.mutCons.extNodup
          extDisjMut := fun ℓ' hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω' ℓ').mpr hm)
            rw [hML ℓ'] at hp; exact hc.mutCons.extDisjMut ℓ' hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ').mp (List.count_pos_iff.mp hp))
          extDisjShr := fun ℓ' hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ').mpr hs)
            have hne : ℓ' ≠ ℓ := fun he => hnotExtMut (he ▸ hl)
            rw [hSL ℓ', beq_false_of_ne hne] at hp; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hp
            exact hc.mutCons.extDisjShr ℓ' hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ').mp (List.count_pos_iff.mp hp))
          countEq := fun ℓ' => by dsimp only [mutBorrowCount, mutLoanCount]; rw [hMB ℓ', hML ℓ']; exact hc.mutCons.countEq ℓ'
          loanCountLe := fun ℓ' => by dsimp only [mutLoanCount]; rw [hML ℓ']; exact hc.mutCons.loanCountLe ℓ' }
      projCov :=
        { maskWF := fun B hB e he => by
            rcases List.mem_append.mp hB with hB₂ | hBA
            · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB₂
              obtain ⟨e₀, he₀, hxm⟩ := List.mem_flatMap.mp he
              have hm₀ := hmwf₁ A hA e₀ he₀
              cases e₀ with
              | projLoans σ' ty_e R =>
                dsimp only [step] at hxm
                by_cases hσ' : (σ' == σ) = true
                · simp only [hσ', ↓reduceIte] at hxm
                  rcases List.mem_append.mp hxm with h1 | h2
                  · by_cases hR : R.contains ρ = true
                    · simp only [hR, ↓reduceIte, List.mem_singleton] at h1; subst h1
                      exact ⟨List.cons_ne_nil _ _, by simp, by simp [hreg.symm], fun r hr => by
                        rcases List.mem_singleton.mp hr with rfl; exact hm₀.2.2.2 _ (List.contains_iff_mem.mp hR)⟩
                    · simp only [Bool.eq_false_iff.mpr hR, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at h1
                  · by_cases htb : innerTy.hasBorrows = true
                    · simp only [htb, ↓reduceIte] at h2
                      let R_in := R.filter (fun r => innerTy.containsRegion r)
                      by_cases hemp : R_in.isEmpty = true
                      · simp only [R_in, hemp, ↓reduceIte, List.not_mem_nil] at h2
                      · simp only [R_in, Bool.eq_false_iff.mpr hemp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h2
                        subst h2
                        have hne_nil : R_in ≠ [] := fun hnil => by simp [hnil] at hemp
                        exact ⟨hne_nil, hm₀.2.1.filter _,
                          fun hx => hm₀.2.2.1 (List.mem_filter.mp hx).1,
                          fun x hx => (List.mem_filter.mp hx).2⟩
                    · simp only [Bool.eq_false_iff.mpr htb, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at h2
                · simp only [Bool.eq_false_iff.mpr hσ', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hxm
                  subst hxm; exact hm₀
              | symProj σ' ty_e R il =>
                cases il with
                | false => dsimp only [step] at hxm; simp at hxm; subst hxm; exact hm₀
                | true =>
                  dsimp only [step] at hxm
                  by_cases hσ' : (σ' == σ) = true
                  · simp only [hσ', ↓reduceIte] at hxm
                    rcases List.mem_append.mp hxm with h1 | h2
                    · by_cases hR : R.contains ρ = true
                      · simp only [hR, ↓reduceIte, List.mem_singleton] at h1; subst h1
                        exact ⟨List.cons_ne_nil _ _, by simp, by simp [hreg.symm], fun r hr => by
                          rcases List.mem_singleton.mp hr with rfl; exact hm₀.2.2.2 _ (List.contains_iff_mem.mp hR)⟩
                      · simp only [Bool.eq_false_iff.mpr hR, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at h1
                    · by_cases htb : innerTy.hasBorrows = true
                      · simp only [htb, ↓reduceIte] at h2
                        let R_in := R.filter (fun r => innerTy.containsRegion r)
                        by_cases hemp : R_in.isEmpty = true
                        · simp only [R_in, hemp, ↓reduceIte, List.not_mem_nil] at h2
                        · simp only [R_in, Bool.eq_false_iff.mpr hemp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h2
                          subst h2
                          have hne_nil : R_in ≠ [] := fun hnil => by simp [hnil] at hemp
                          exact ⟨hne_nil, hm₀.2.1.filter _,
                            fun hx => hm₀.2.2.1 (List.mem_filter.mp hx).1,
                            fun x hx => (List.mem_filter.mp hx).2⟩
                      · simp only [Bool.eq_false_iff.mpr htb, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at h2
                  · simp only [Bool.eq_false_iff.mpr hσ', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hxm
                    subst hxm; exact hm₀
              | _ => dsimp only [step] at hxm; simp at hxm; subst hxm; exact hm₀
            · rw [List.mem_singleton] at hBA; subst hBA
              simp only [A_new, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · exact ⟨List.cons_ne_nil _ _, by simp, by simp [hreg.symm],
                  fun r hr => by simp at hr; subst hr; simp [SymTy.containsRegion, SymTy.allRegions]⟩
              · exact trivial
          extProjNodup := hc.projCov.extProjNodup
          extProjNoErased := hc.projCov.extProjNoErased
          extProjDisjLoan := fun ⟨σ₀, ρ'⟩ hp => by
            by_cases hσ : σ₀ = σ
            · subst hσ; rw [hPL_σ ρ']
              by_cases hρ' : ρ = ρ'
              · subst hρ'; simp [hc.projCov.extProjDisjLoan (σ₀, ρ) hp]
              · simp [beq_false_of_ne hρ']
            · by_cases hin : σ₀ = σ_in
              · subst hin; exfalso
                obtain ⟨B, hB, _, τ', R, heB, _⟩ := hc.projCov.extProjInNonEndAbs (σ₀, ρ') hp
                exact hfreshSym (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.projBorrows σ₀ τ' R, heB, by simp [AbsProjEntry.containsSym]⟩⟩))
              · rw [hPL_other hσ hin ρ']; exact hc.projCov.extProjDisjLoan (σ₀, ρ') hp
          extProjInNonEndAbs := fun p hp => by
            obtain ⟨B, hB, hcan, τ, R, heB, hpR⟩ := hExtProjIn p hp
            refine ⟨{ B with entries := B.entries.flatMap step }, List.mem_append_left _ (List.mem_map.mpr ⟨B, hB, rfl⟩), hcan, τ, R, ?_, hpR⟩
            exact List.mem_flatMap.mpr ⟨.projBorrows p.1 τ R, heB, by simp [step]⟩
          conservation := fun σ₀ ρ' hne => by
            have hc1 := hc.projCov.conservation σ₀ ρ' hne
            have hpb := hPB σ₀ ρ' hne
            dsimp only [ProjRegionConservation] at hc1 ⊢
            by_cases hσ : σ₀ = σ
            · subst hσ; rw [hPL_σ ρ']
              simp only [beq_self_eq_true, Bool.true_and, beq_false_of_ne hnoσ.symm, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpb
              by_cases hρ' : ρ = ρ'
              · subst hρ'; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hpb ⊢; omega
              · simp only [beq_false_of_ne hρ', Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpb ⊢
                by_cases htr : innerTy.containsRegion ρ' = true
                · have hτ : (SymTy.ref ρ innerTy .Shared).containsRegion ρ' = true := by
                    simpa [SymTy.containsRegion, SymTy.allRegions] using Or.inr (List.contains_iff_mem.mp htr)
                  obtain ⟨hnotExt, _, _⟩ := reorgWF_loanTarget_symB_covered hc.projCov hlook hne hτ
                  have hc0 : ext.projs.count (σ₀, ρ') = 0 := List.count_eq_zero.mpr hnotExt
                  simp only [htr, ↓reduceIte] at hpb
                  rw [hc0] at hc1 ⊢; omega
                · have hL0 : projLoanRegionCount Ω σ₀ ρ' = 0 := by
                    dsimp only [projLoanRegionCount]; apply cntList_sum_eq_zero_of_all; intro A hA
                    apply cntList_sum_eq_zero_of_all; intro e he
                    by_cases hm : e.symId? = some σ₀ ∧ e.isActiveLoan = true
                    · have hnin : ρ' ∉ e.regions := fun hmem => by
                        rcases hguard A hA e he hm.1 hm.2 ρ' hmem with rfl | h'
                        · exact hρ' rfl
                        · exact absurd h' htr
                      have hc_f : ∀ R : List RegionVar, ρ' ∉ R → R.contains ρ' = false := fun R h =>
                        Bool.eq_false_iff.mpr fun hc => h (List.contains_iff_mem.mp hc)
                      cases e with
                      | projLoans σ' _ R =>
                        by_cases heq : σ' = σ₀
                        · subst heq; dsimp only [AbsProjEntry.countProjLoanRegion]; rw [hc_f R hnin]; simp
                        · simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne heq]
                      | symProj σ' _ R il =>
                        cases il with
                        | false => simp [AbsProjEntry.countProjLoanRegion]
                        | true =>
                          by_cases heq : σ' = σ₀
                          · subst heq; dsimp only [AbsProjEntry.countProjLoanRegion]; rw [hc_f R hnin]; simp
                          · simp [AbsProjEntry.countProjLoanRegion, beq_false_of_ne heq]
                      | _ => simp [AbsProjEntry.countProjLoanRegion]
                    · cases e with
                      | projLoans σ' _ _ =>
                        have hne' : σ' ≠ σ₀ := fun he => hm ⟨by rw [he]; rfl, rfl⟩
                        simp only [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hne', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      | symProj σ' _ _ il =>
                        cases il with
                        | false => simp [AbsProjEntry.countProjLoanRegion]
                        | true =>
                          have hne' : σ' ≠ σ₀ := fun he => hm ⟨by rw [he]; rfl, rfl⟩
                          simp only [AbsProjEntry.countProjLoanRegion, beq_false_of_ne hne', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      | _ => simp [AbsProjEntry.countProjLoanRegion]
                  simp only [Bool.eq_false_iff.mpr htr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpb
                  omega
            · by_cases hin : σ₀ = σ_in
              · subst hin; rw [hPL_in ρ']
                have hB0 := projBorrowRegionCount_eq_zero_of_symFresh (Ω := Ω) (σ := σ₀) ρ' hfreshSym
                have hnotExt : (σ₀, ρ') ∉ ext.projs := fun hm => by
                  obtain ⟨B, hB, _, τ', R, heB, _⟩ := hc.projCov.extProjInNonEndAbs (σ₀, ρ') hm
                  exact hfreshSym (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.projBorrows σ₀ τ' R, heB, by simp [AbsProjEntry.containsSym]⟩⟩))
                have hc0 : ext.projs.count (σ₀, ρ') = 0 := List.count_eq_zero.mpr hnotExt
                simp only [beq_false_of_ne hσ, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, beq_self_eq_true, Bool.true_and] at hpb
                by_cases hc_in : innerTy.hasBorrows = true ∧ innerTy.containsRegion ρ' = true
                · have hτ : (SymTy.ref ρ innerTy .Shared).containsRegion ρ' = true := by
                    simpa [SymTy.containsRegion, SymTy.allRegions] using Or.inr (List.contains_iff_mem.mp hc_in.2)
                  obtain ⟨_, hL1, _⟩ := reorgWF_loanTarget_symB_covered hc.projCov hlook hne hτ
                  simp only [hc_in.1, hc_in.2, Bool.and_self, ↓reduceIte] at hpb ⊢
                  rw [hc0, hL1]; omega
                · have hf : (innerTy.hasBorrows && innerTy.containsRegion ρ') = false := by
                    apply Bool.eq_false_iff.mpr; intro ha; simp only [Bool.and_eq_true] at ha; exact hc_in ha
                  simp only [hf, Bool.false_eq_true, ↓reduceIte] at hpb ⊢
                  rw [hc0]; omega
              · rw [hPL_other hσ hin ρ']
                simp only [beq_false_of_ne hσ, beq_false_of_ne hin, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpb
                omega }
      extMutShrDisj := hc.extMutShrDisj }

private theorem reorgWF_canSplitPendingMut_shrLoans_nil {v : SymVal}
    (hcan : v.canSplitPendingMut = true) : shrLoansInVal v = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun ℓ' hm => by
    rw [mem_shrLoansInVal_iff] at hm
    have hs : ∀ w, reorgWF_loanShrFree w = true → w.containsLoanShr ℓ' = false := fun w hls => by
      induction w using SymVal.ind with
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
      | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ => simp [SymVal.containsLoanShr]
      | loanShr _ _ => rw [reorgWF_loanShrFree.eq_def] at hls; cases hls
      | box _ ih | borrowMut _ _ ih => rw [reorgWF_loanShrFree.eq_def] at hls; simpa [SymVal.containsLoanShr] using ih hls
      | tuple _ ih | variant _ _ _ _ ih | array _ _ ih | slice _ _ ih =>
        rw [reorgWF_loanShrFree.eq_def] at hls; simp only [List.all_eq_true, List.mem_attach, true_implies] at hls
        simp only [SymVal.containsLoanShr, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        intro ⟨f, hf⟩; exact ih f hf (hls ⟨f, hf⟩)
    have hc' := hs v (reorgWF_canSplitPendingMut_imp hcan).2; rw [hm] at hc'; cases hc'

private theorem reorgWF_splitPendingByTy_noProjLoan (R : List RegionVar) (v : SymVal) (ty : SymTy) :
    ∀ e ∈ (splitPendingByTy R v ty).2, ∀ σ ρ, e.countProjLoanRegion σ ρ = 0 := by
  intro e he σ ρ
  cases v with
  | tuple vs =>
    cases ty with
    | tuple ts =>
      rw [splitPendingByTy] at he; dsimp only at he
      simp only [List.mem_flatten, List.map_map, Function.comp_def, List.mem_map] at he
      rcases he with ⟨_, ⟨⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩, _, rfl⟩, he'⟩
      have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
      exact reorgWF_splitPendingByTy_noProjLoan R vᵢ tᵢ e he' σ ρ
    | _ => simp [splitPendingByTy] at he
  | box w =>
    cases ty with
    | box ty' =>
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      rw [splitPendingByTy] at he; exact reorgWF_splitPendingByTy_noProjLoan R w ty' e he σ ρ
    | _ => simp [splitPendingByTy] at he
  | array elemTy vs =>
    cases ty with
    | array ty' _ =>
      rw [splitPendingByTy] at he; dsimp only at he
      simp only [List.mem_flatten, List.map_map, Function.comp_def, List.mem_map] at he
      rcases he with ⟨_, ⟨⟨vᵢ, hvᵢ⟩, _, rfl⟩, he'⟩
      have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
      exact reorgWF_splitPendingByTy_noProjLoan R vᵢ ty' e he' σ ρ
    | _ => simp [splitPendingByTy] at he
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      rw [splitPendingByTy] at he; dsimp only at he
      simp only [List.mem_flatten, List.map_map, Function.comp_def, List.mem_map] at he
      rcases he with ⟨_, ⟨⟨vᵢ, hvᵢ⟩, _, rfl⟩, he'⟩
      have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
      exact reorgWF_splitPendingByTy_noProjLoan R vᵢ ty' e he' σ ρ
    | _ => simp [splitPendingByTy] at he
  | borrowMut ℓ_in w =>
    cases ty with
    | ref _ ty' k =>
      cases k with
      | Shared => simp [splitPendingByTy] at he
      | Mut =>
        rw [splitPendingByTy] at he; dsimp only at he; split at he
        · simp at he; subst he; rfl
        · have : sizeOf w < sizeOf (SymVal.borrowMut ℓ_in w) := by simp_wf; omega
          exact reorgWF_splitPendingByTy_noProjLoan R w ty' e he σ ρ
    | _ => simp [splitPendingByTy] at he
  | borrowShr _ _ =>
    cases ty with
    | ref _ _ k =>
      cases k with
      | Mut => simp [splitPendingByTy] at he
      | Shared => rw [splitPendingByTy] at he; split at he <;> simp at he; subst he; rfl
    | _ => simp [splitPendingByTy] at he
  | symB _ _ =>
    rw [splitPendingByTy] at he; split at he <;> simp at he; subst he; rfl
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | loanShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ | variant _ _ _ _ =>
    simp [splitPendingByTy] at he
termination_by sizeOf v

private theorem reorgWF_splitPendingByTyDag_noProjLoan (R : List RegionVar) (v : SymVal) (ty : SymTy) :
    ∀ e ∈ (splitPendingByTyDag R v ty).2, ∀ σ ρ, e.countProjLoanRegion σ ρ = 0 := by
  intro e he σ ρ
  cases v with
  | tuple vs =>
    cases ty with
    | tuple ts =>
      rw [splitPendingByTyDag] at he; dsimp only at he
      simp only [List.mem_flatten, List.map_map, Function.comp_def, List.mem_map] at he
      rcases he with ⟨_, ⟨⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩, _, rfl⟩, he'⟩
      have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
      exact reorgWF_splitPendingByTyDag_noProjLoan R vᵢ tᵢ e he' σ ρ
    | _ => simp [splitPendingByTyDag] at he
  | box w =>
    cases ty with
    | box ty' =>
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      rw [splitPendingByTyDag] at he; exact reorgWF_splitPendingByTyDag_noProjLoan R w ty' e he σ ρ
    | _ => simp [splitPendingByTyDag] at he
  | array elemTy vs =>
    cases ty with
    | array ty' _ =>
      rw [splitPendingByTyDag] at he; dsimp only at he
      simp only [List.mem_flatten, List.map_map, Function.comp_def, List.mem_map] at he
      rcases he with ⟨_, ⟨⟨vᵢ, hvᵢ⟩, _, rfl⟩, he'⟩
      have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
      exact reorgWF_splitPendingByTyDag_noProjLoan R vᵢ ty' e he' σ ρ
    | _ => simp [splitPendingByTyDag] at he
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      rw [splitPendingByTyDag] at he; dsimp only at he
      simp only [List.mem_flatten, List.map_map, Function.comp_def, List.mem_map] at he
      rcases he with ⟨_, ⟨⟨vᵢ, hvᵢ⟩, _, rfl⟩, he'⟩
      have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
      exact reorgWF_splitPendingByTyDag_noProjLoan R vᵢ ty' e he' σ ρ
    | _ => simp [splitPendingByTyDag] at he
  | borrowMut ℓ_in w =>
    cases ty with
    | ref _ ty' k =>
      cases k with
      | Shared => simp [splitPendingByTyDag] at he
      | Mut =>
        have : sizeOf w < sizeOf (SymVal.borrowMut ℓ_in w) := by simp_wf; omega
        rw [splitPendingByTyDag] at he; dsimp only at he; split at he
        · rcases List.mem_append.mp he with h1 | h2
          · simp at h1; subst h1; rfl
          · exact reorgWF_splitPendingByTyDag_noProjLoan R w ty' e h2 σ ρ
        · exact reorgWF_splitPendingByTyDag_noProjLoan R w ty' e he σ ρ
    | _ => simp [splitPendingByTyDag] at he
  | borrowShr _ _ =>
    cases ty with
    | ref _ _ k =>
      cases k with
      | Mut => simp [splitPendingByTyDag] at he
      | Shared => rw [splitPendingByTyDag] at he; split at he <;> simp at he; subst he; rfl
    | _ => simp [splitPendingByTyDag] at he
  | symB _ _ =>
    rw [splitPendingByTyDag] at he; split at he <;> simp at he; subst he; rfl
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | loanShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ | variant _ _ _ _ =>
    simp [splitPendingByTyDag] at he
termination_by sizeOf v

private theorem reorgWF_splitPending_CountingWF {krate : Crate} {ext : ExtSigEnv}
    {Ω Ω₁ Ω₂ Ω' : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner vo : SymVal} {es_all : List AbsProjEntry}
    (hc : CountingWF ext Ω)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (huniqOuter : Ω.UniqueAbsAt outerId)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hcan : v_inner.canSplitPendingMut = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ vo = some Ω₂)
    (hloc_eq : Ω'.locals = Ω₂.locals) (han_eq : Ω'.anons = Ω₂.anons) (hst_eq : Ω'.staticLoans = Ω₂.staticLoans)
    (hperm : ∀ (g : AbsProjEntry → List Nat) (a : Nat),
      (Ω'.abs.flatMap fun A => A.entries.flatMap g).count a =
      (Ω₂.abs.flatMap fun A => A.entries.flatMap g).count a + (es_all.flatMap g).count a)
    (hsum_PL : ∀ σ ρ, projLoanRegionCount Ω' σ ρ = projLoanRegionCount Ω₂ σ ρ)
    (hsum_PB : ∀ σ ρ, (Ω'.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum =
      (Ω₂.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum + (es_all.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum)
    (hvo_wf : ValWF krate true vo false)
    (hvo_ml : ∀ ℓ', (mutLoansInVal vo).count ℓ' = (mutLoansInVal v_inner).count ℓ')
    (hvo_sl : ∀ ℓ', (shrLoansInVal vo).count ℓ' = 0)
    (hvo_mb : ∀ ℓ', (mutBorrowsInVal vo).count ℓ' + (es_all.flatMap mutBorrowsInAbsEntry).count ℓ' = (mutBorrowsInVal v_inner).count ℓ')
    (hvo_sb : ∀ ℓ', (shrBorrowsInVal vo).count ℓ' + (es_all.flatMap shrBorrowsInAbsEntry).count ℓ' = (shrBorrowsInVal v_inner).count ℓ')
    (hvo_sbg : ∀ σ ρ, ρ ≠ .erased → vo.countSymBRegion σ ρ + (es_all.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
      v_inner.countSymBRegion σ ρ)
    (hes_wf : ∀ e ∈ es_all, AbsEntryWF krate e)
    (hes_mwf : ∀ e ∈ es_all, AbsEntryMaskWF e)
    (hes_ml : es_all.flatMap mutLoansInAbsEntry = [])
    (hes_sl : es_all.flatMap shrLoansInAbsEntry = [])
    (hmwf_abs : ∀ B ∈ Ω'.abs, ∀ e ∈ B.entries, (∃ A ∈ Ω₂.abs, e ∈ A.entries) ∨ e ∈ es_all)
    (hcan_extShr : ∀ B ∈ Ω₂.abs, B.canEnd = false → ∀ ℓ', B.containsBorrowShrRes ℓ' = true →
      ∃ B' ∈ Ω'.abs, B'.canEnd = false ∧ B'.containsBorrowShrRes ℓ' = true)
    (hcan_extShr_out : ∀ B' ∈ Ω'.abs, B'.canEnd = true → ∀ ℓ', B'.containsBorrowShrRes ℓ' = true →
      (∃ B ∈ Ω₂.abs, B.canEnd = true ∧ B.containsBorrowShrRes ℓ' = true) ∨ ∃ e ∈ es_all, e.containsBorrowShrRes ℓ' = true)
    (hcan_extProj : ∀ B ∈ Ω₂.abs, B.canEnd = false → ∀ σ τ R, .projBorrows σ τ R ∈ B.entries →
      ∃ B' ∈ Ω'.abs, B'.canEnd = false ∧ .projBorrows σ τ R ∈ B'.entries) :
    CountingWF ext Ω' := by
  have hnoRes : v_inner.hasResBorrow = false := (reorgWF_canSplitPendingMut_imp hcan).1
  have hvin_noLS : shrLoansInVal v_inner = [] := reorgWF_canSplitPendingMut_shrLoans_nil hcan
  have hvin_rb : resBorrowsInVal v_inner = [] := SymVal.hasResBorrow_false_imp v_inner hnoRes
  have hvo_rb : resBorrowsInVal vo = [] := hvo_wf.resBorrowsInVal_eq_nil
  have hes_rb : ∀ e ∈ es_all, resBorrowsInAbsEntry e = [] := fun e he => by
    have heWF := hes_wf e he
    cases e with
    | borrowMut _ w =>
      have hw : ValWF krate true w false := by simpa [AbsEntryWF] using heWF
      exact hw.resBorrowsInVal_eq_nil
    | loanShr _ snap => exact ((AbsEntryWF.loanShr_iff _ _ _).mp heWF).2.resBorrowsInVal_eq_nil
    | _ => rfl
  have hes_rb_all : es_all.flatMap resBorrowsInAbsEntry = [] := List.flatMap_eq_nil_iff.mpr hes_rb
  have hbot_no : mutLoansInVal (.bot (.ref .erased ty_in .Mut)) = [] ∧ shrLoansInVal (.bot (.ref .erased ty_in .Mut)) = [] ∧
      mutBorrowsInVal (.bot (.ref .erased ty_in .Mut)) = [] ∧ shrBorrowsInVal (.bot (.ref .erased ty_in .Mut)) = [] ∧
      resBorrowsInVal (.bot (.ref .erased ty_in .Mut)) = [] :=
    ⟨by simp [mutLoansInVal, collectInVal], by simp [shrLoansInVal, collectInVal],
     by simp [mutBorrowsInVal, collectInVal], by simp [shrBorrowsInVal, collectInVal], by simp [resBorrowsInVal, collectInVal]⟩
  have hvin_notExt : ∀ ℓ' ∈ ext.shrLoans, v_inner.containsBorrowShrRes ℓ' = false := fun ℓ' hl => by
    cases h : v_inner.containsBorrowShrRes ℓ' with | false => rfl | true =>
      exfalso
      have hm := (mem_shrOrResBorrowsInVal_iff ℓ' v_inner).mpr h
      have hplug : (h_bor.ctx.plug (.borrowMut ℓ v_inner)).containsBorrowShrRes ℓ' = true := by
        rw [← mem_shrOrResBorrowsInVal_iff]
        rcases hm with h1 | h2
        · exact Or.inl ((mem_shrBorrowsInVal_plug h_bor.ctx (.borrowMut ℓ v_inner) ℓ').mpr
            (Or.inr (by simpa [shrBorrowsInVal, collectInVal_borrowMut] using h1)))
        · exact Or.inr ((mem_resBorrowsInVal_plug h_bor.ctx (.borrowMut ℓ v_inner) ℓ').mpr
            (Or.inr (by simpa [resBorrowsInVal, collectInVal_borrowMut] using h2)))
      rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
      · exact (hc.shrBacked.extShrNotOutside ℓ' hl).1 ⟨x, _, hx, hplug⟩
      · exact (hc.shrBacked.extShrNotOutside ℓ' hl).2.1 ⟨u, _, hu, hplug⟩
  have hvin_ext0 : ∀ ℓ' ∈ ext.shrLoans, (shrBorrowsInVal v_inner ++ resBorrowsInVal v_inner).count ℓ' = 0 := fun ℓ' hl => by
    rw [List.count_eq_zero, List.mem_append]
    intro hm; have hc' := (mem_shrOrResBorrowsInVal_iff ℓ' v_inner).mp hm
    rw [hvin_notExt ℓ' hl] at hc'; cases hc'
  obtain ⟨cML₁, cMB₁, cSL₁, cSRB₁, cPL₁, cPB₁, hmwf₁⟩ :=
    reorgWF_replaceWithVal?_counts_full (t := .symHole h_bor) hbor (fun _ hc => by cases hc) hupd₁ hc.projCov.maskWF
  obtain ⟨hExtShrIn₁, hExtShrOut₁, hExtProjIn₁⟩ :=
    reorgWF_replaceWithVal?_extPreserved_full (t := .symHole h_bor) hbor (fun _ hc => by cases hc) hupd₁
      hc.shrBacked.extShrInNonEndAbs hc.shrBacked.extShrNotOutside hc.projCov.extProjInNonEndAbs
      (fun ℓ' hl => by
        have h0 := hvin_ext0 ℓ' hl
        simp only [shrBorrowsInVal, resBorrowsInVal, collectInVal_borrowMut, hbot_no.2.2.2.1, hbot_no.2.2.2.2, List.append_nil, List.count_nil] at h0 ⊢
        exact h0.symm)
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  have huniq₁ : Ω₁.UniqueAbsAt outerId := by simpa [SymState.UniqueAbsAt, SymHole.write?_abs_eq hupd₁] using huniqOuter
  obtain ⟨cML₂, cMB₂, cSL₂, cSRB₂, cPL₂, cPB₂, hmwf₂⟩ :=
    reorgWF_replaceWithVal?_counts_full hloan₁ (fun _ ha => by injection ha with h'; subst h'; exact huniq₁) hupd₂ hmwf₁
  obtain ⟨hExtShrIn₂, hExtShrOut₂, hExtProjIn₂⟩ :=
    reorgWF_replaceWithVal?_extPreserved_full hloan₁ (fun _ ha => by injection ha with h'; subst h'; exact huniq₁) hupd₂
      hExtShrIn₁ hExtShrOut₁ hExtProjIn₁ (fun ℓ' hl => by
        have h0 : (shrBorrowsInVal v_inner).count ℓ' = 0 := by simpa [hvin_rb] using hvin_ext0 ℓ' hl
        have hs := hvo_sb ℓ'
        have hl' : (shrBorrowsInVal (.loanMut ℓ ty_in) ++ resBorrowsInVal (.loanMut ℓ ty_in)).count ℓ' = 0 := by
          simp [shrBorrowsInVal, resBorrowsInVal, collectInVal]
        rw [hl', hvo_rb, List.append_nil]; omega)
  have hes_notExt : ∀ ℓ' ∈ ext.shrLoans, ∀ e ∈ es_all, e.containsBorrowShrRes ℓ' = false := fun ℓ' hl e he => by
    cases hc' : e.containsBorrowShrRes ℓ' with | false => rfl | true =>
      exfalso
      have hm := (mem_shrOrResBorrowsInAbsEntry_iff ℓ' e).mpr hc'
      have h0 : (shrBorrowsInVal v_inner).count ℓ' = 0 := by simpa [hvin_rb] using hvin_ext0 ℓ' hl
      have hs := hvo_sb ℓ'
      have hpos : 1 ≤ (es_all.flatMap shrBorrowsInAbsEntry).count ℓ' := List.count_pos_iff.mpr (by
        rcases hm with h1 | h2
        · exact List.mem_flatMap.mpr ⟨e, he, h1⟩
        · rw [hes_rb e he] at h2; cases h2)
      omega
  have hML : ∀ ℓ', Ω'.allMutLoans.count ℓ' + (if ℓ' == ℓ then 1 else 0) = Ω.allMutLoans.count ℓ' := fun ℓ' => by
    have h1 := cML₁ ℓ'; have h2 := cML₂ ℓ'
    have ho : mutLoansInVal (.borrowMut ℓ v_inner) = mutLoansInVal v_inner := by simp [mutLoansInVal, collectInVal_borrowMut]
    have hl : mutLoansInVal (.loanMut ℓ ty_in) = [ℓ] := by simp [mutLoansInVal, collectInVal]
    rw [ho, hbot_no.1, List.count_nil] at h1; rw [hl, List.count_singleton] at h2
    have hm_abs : Ω'.abs.flatMap mutLoansInAbs = Ω'.abs.flatMap (fun A => A.entries.flatMap mutLoansInAbsEntry) := rfl
    have hm_abs₂ : Ω₂.abs.flatMap mutLoansInAbs = Ω₂.abs.flatMap (fun A => A.entries.flatMap mutLoansInAbsEntry) := rfl
    rw [count_allMutLoans_eq, hloc_eq, han_eq, hm_abs, hperm mutLoansInAbsEntry ℓ', ← hm_abs₂, hes_ml, List.count_nil, Nat.add_zero]
    rw [count_allMutLoans_eq Ω₂ ℓ'] at h2; rw [hvo_ml ℓ'] at h2
    by_cases hℓ' : ℓ' = ℓ <;> simp [hℓ', Ne.symm] at h1 h2 ⊢ <;> omega
  have hMB : ∀ ℓ', Ω'.allMutBorrows.count ℓ' + (if ℓ' == ℓ then 1 else 0) = Ω.allMutBorrows.count ℓ' := fun ℓ' => by
    have h1 := cMB₁ ℓ'; have h2 := cMB₂ ℓ'
    have hl : mutBorrowsInVal (.loanMut ℓ ty_in) = [] := by simp [mutBorrowsInVal, collectInVal]
    rw [cntMutBorrowsInVal_borrowMut, hbot_no.2.2.1, List.count_nil, List.count_cons] at h1
    rw [hl, List.count_nil] at h2
    have hm_abs : Ω'.abs.flatMap mutBorrowsInAbs = Ω'.abs.flatMap (fun A => A.entries.flatMap mutBorrowsInAbsEntry) := rfl
    have hm_abs₂ : Ω₂.abs.flatMap mutBorrowsInAbs = Ω₂.abs.flatMap (fun A => A.entries.flatMap mutBorrowsInAbsEntry) := rfl
    rw [SymState.count_allMutBorrows_eq, hloc_eq, han_eq, hm_abs, hperm mutBorrowsInAbsEntry ℓ', ← hm_abs₂]
    rw [SymState.count_allMutBorrows_eq Ω₂ ℓ'] at h2
    have hm := hvo_mb ℓ'; by_cases hℓ' : ℓ' = ℓ <;> simp [hℓ', Ne.symm] at h1 h2 hm ⊢ <;> omega
  have hSL : ∀ ℓ', Ω'.allShrLoans.count ℓ' = Ω.allShrLoans.count ℓ' := fun ℓ' => by
    have h1 := cSL₁ ℓ'; have h2 := cSL₂ ℓ'
    have ho : shrLoansInVal (.borrowMut ℓ v_inner) = [] := by simp [shrLoansInVal, collectInVal_borrowMut, hvin_noLS]
    have hl : shrLoansInVal (.loanMut ℓ ty_in) = [] := by simp [shrLoansInVal, collectInVal]
    rw [ho, hbot_no.2.1, List.count_nil] at h1; rw [hl, List.count_nil] at h2
    have hs_abs : Ω'.abs.flatMap shrLoansInAbs = Ω'.abs.flatMap (fun A => A.entries.flatMap shrLoansInAbsEntry) := rfl
    have hs_abs₂ : Ω₂.abs.flatMap shrLoansInAbs = Ω₂.abs.flatMap (fun A => A.entries.flatMap shrLoansInAbsEntry) := rfl
    rw [count_allShrLoans_eq, hloc_eq, han_eq, hst_eq, hs_abs, hperm shrLoansInAbsEntry ℓ', ← hs_abs₂, hes_sl, List.count_nil, Nat.add_zero]
    rw [count_allShrLoans_eq Ω₂ ℓ'] at h2; rw [hvo_sl ℓ'] at h2; omega
  have hSRB : ∀ ℓ', Ω'.allShrResBorrows.count ℓ' = Ω.allShrResBorrows.count ℓ' := fun ℓ' => by
    have h1 := cSRB₁ ℓ'; have h2 := cSRB₂ ℓ'
    have ho : shrBorrowsInVal (.borrowMut ℓ v_inner) ++ resBorrowsInVal (.borrowMut ℓ v_inner) = shrBorrowsInVal v_inner := by
      simp [shrBorrowsInVal, resBorrowsInVal, collectInVal_borrowMut, hvin_rb]
    have hl : shrBorrowsInVal (.loanMut ℓ ty_in) ++ resBorrowsInVal (.loanMut ℓ ty_in) = [] := by
      simp [shrBorrowsInVal, resBorrowsInVal, collectInVal]
    rw [ho, hbot_no.2.2.2.1, hbot_no.2.2.2.2, List.append_nil, List.count_nil] at h1
    rw [hl, hvo_rb, List.append_nil, List.count_nil] at h2
    have hflat_split : ∀ (As : List RegionAbs),
        (As.flatMap fun B => shrBorrowsInAbs B ++ resBorrowsInAbs B).count ℓ' =
        (As.flatMap fun B => B.entries.flatMap shrBorrowsInAbsEntry).count ℓ' +
        (As.flatMap fun B => B.entries.flatMap resBorrowsInAbsEntry).count ℓ' := fun As => by
      induction As with | nil => simp | cons B Bs ihb =>
        simp only [List.flatMap_cons, List.count_append, ihb]
        dsimp only [shrBorrowsInAbs, resBorrowsInAbs]
        omega
    rw [count_allShrResBorrows_eq, hloc_eq, han_eq, hflat_split Ω'.abs, hperm shrBorrowsInAbsEntry ℓ',
        hperm resBorrowsInAbsEntry ℓ', hes_rb_all, List.count_nil, Nat.add_zero]
    rw [count_allShrResBorrows_eq Ω₂ ℓ', hflat_split Ω₂.abs] at h2
    have hs := hvo_sb ℓ'; omega
  have hPL : ∀ σ ρ, projLoanRegionCount Ω' σ ρ = projLoanRegionCount Ω σ ρ := fun σ ρ => by
    rw [hsum_PL σ ρ, cPL₂ σ ρ, cPL₁ σ ρ]
  have hPB : ∀ σ ρ, ρ ≠ .erased → projBorrowRegionCount Ω' σ ρ = projBorrowRegionCount Ω σ ρ := fun σ ρ hne => by
    have h1 := cPB₁ σ ρ hne; have h2 := cPB₂ σ ρ hne; have hg := hvo_sbg σ ρ hne
    have hbor_eq : (SymVal.borrowMut ℓ v_inner).countSymBRegion σ ρ = v_inner.countSymBRegion σ ρ := by
      rw [SymVal.countSymBRegion.eq_def]
    have hbot_eq : (SymVal.bot (.ref .erased ty_in .Mut)).countSymBRegion σ ρ = 0 := by simp [SymVal.countSymBRegion]
    have hlm_eq : (SymVal.loanMut ℓ ty_in).countSymBRegion σ ρ = 0 := by simp [SymVal.countSymBRegion]
    rw [hbor_eq, hbot_eq] at h1; rw [hlm_eq] at h2
    dsimp only [projBorrowRegionCount] at h1 h2 ⊢
    rw [hloc_eq, han_eq, hsum_PB σ ρ]; omega
  refine
    { shrBacked :=
        { extShrNodup := hc.shrBacked.extShrNodup
          extShrDisjMut := fun ℓ' hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω' ℓ').mpr hm)
            have h1 := hML ℓ'
            exact hc.shrBacked.extShrDisjMut ℓ' hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ').mp (List.count_pos_iff.mp (by omega)))
          extShrDisjShr := fun ℓ' hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ').mpr hs)
            rw [hSL ℓ'] at hp; exact hc.shrBacked.extShrDisjShr ℓ' hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ').mp (List.count_pos_iff.mp hp))
          extShrInNonEndAbs := fun ℓ' hl => by
            obtain ⟨B, hB, hcan, hcB⟩ := hExtShrIn₂ ℓ' hl
            exact hcan_extShr B hB hcan ℓ' hcB
          extShrNotOutside := fun ℓ' hl =>
            ⟨by simp only [SymState.getLocal?, hloc_eq]; exact (hExtShrOut₂ ℓ' hl).1,
             by simp only [SymState.getAnon?, han_eq]; exact (hExtShrOut₂ ℓ' hl).2.1,
             fun ⟨B', hB', hcan, hcB⟩ => by
               rcases hcan_extShr_out B' hB' hcan ℓ' hcB with ⟨B, hB, hcB_can, hcB'⟩ | ⟨e, he, hce⟩
               · exact (hExtShrOut₂ ℓ' hl).2.2 ⟨B, hB, hcB_can, hcB'⟩
               · rw [hes_notExt ℓ' hl e he] at hce; cases hce⟩
          backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω').mpr fun ℓ' hpos => by
            rw [hSL ℓ']; rw [hSRB ℓ'] at hpos; exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hc.shrBacked.backed ℓ' hpos }
      mutCons :=
        { extNodup := hc.mutCons.extNodup
          extDisjMut := fun ℓ' hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω' ℓ').mpr hm)
            have h1 := hML ℓ'
            exact hc.mutCons.extDisjMut ℓ' hl ((mem_allMutLoans_iff_containsLoanMut Ω ℓ').mp (List.count_pos_iff.mp (by omega)))
          extDisjShr := fun ℓ' hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ').mpr hs)
            rw [hSL ℓ'] at hp; exact hc.mutCons.extDisjShr ℓ' hl ((mem_allShrLoans_iff_containsLoanShr Ω ℓ').mp (List.count_pos_iff.mp hp))
          countEq := fun ℓ' => by
            have hceq := hc.mutCons.countEq ℓ'
            have h1 := hMB ℓ'; have h2 := hML ℓ'
            dsimp only [mutBorrowCount, mutLoanCount] at hceq ⊢; omega
          loanCountLe := fun ℓ' => by
            have hle := hc.mutCons.loanCountLe ℓ'; have h2 := hML ℓ'
            dsimp only [mutLoanCount] at hle ⊢; omega }
      projCov :=
        { maskWF := fun B hB e he => by
            rcases hmwf_abs B hB e he with ⟨A, hA, heA⟩ | he_es
            · exact hmwf₂ A hA e heA
            · exact hes_mwf e he_es
          extProjNodup := hc.projCov.extProjNodup
          extProjNoErased := hc.projCov.extProjNoErased
          extProjDisjLoan := fun p hp => by rw [hPL p.1 p.2]; exact hc.projCov.extProjDisjLoan p hp
          extProjInNonEndAbs := fun p hp => by
            obtain ⟨B, hB, hcan, τ, R, heB, hpR⟩ := hExtProjIn₂ p hp
            obtain ⟨B', hB', hcan', heB'⟩ := hcan_extProj B hB hcan p.1 τ R heB
            exact ⟨B', hB', hcan', τ, R, heB', hpR⟩
          conservation := fun σ ρ hne => by
            dsimp only [ProjRegionConservation]; rw [hPB σ ρ hne, hPL σ ρ]; exact hc.projCov.conservation σ ρ hne }
      extMutShrDisj := hc.extMutShrDisj }

theorem CountingWF.splitPendingMutBorrow_guarded {krate : Crate} {ext : ExtSigEnv}
    {Ω Ω₁ Ω₂ : SymState} {outerId pipeId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {R_reg : List RegionVar} {A_pipe : RegionAbs}
    (hwf : PartialStateWF krate Ω) (hc : CountingWF ext Ω)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (huniqOuter : Ω.UniqueAbsAt outerId)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hvalid : v_inner.canSplitPendingMut = true)
    (hsplitOK : splitPendingArgOK R_reg v_inner ty_in = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (splitPendingByTy R_reg v_inner ty_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hguard : (∀ e ∈ (splitPendingByTy R_reg v_inner ty_in).2, AbsEntryMaskWF e) ∧
      (∀ σ ρ, ρ ≠ .erased → (splitPendingByTy R_reg v_inner ty_in).1.countSymBRegion σ ρ +
        ((splitPendingByTy R_reg v_inner ty_in).2.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
        v_inner.countSymBRegion σ ρ)) :
    CountingWF ext (Ω₂.updateAbsEntries pipeId
      (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)) := by
  have hvWF : ValWF krate false v_inner := (ValWF.borrowMut_iff ℓ v_inner).mp (PartialStateWF_read?_hole hwf hbor)
  have hvWF_false := reorgWF_valWF_allowRes_false hvWF (reorgWF_canSplitPendingMut_imp hvalid).1
  obtain ⟨h1, _, h3, h4, h5, _, h7, h8, _, h10, h11⟩ :=
    reorgWF_splitPendingByTy_spec R_reg v_inner ty_in hvWF_false hvalid hsplitOK
  have hvin_noLS : shrLoansInVal v_inner = [] := reorgWF_canSplitPendingMut_shrLoans_nil hvalid
  let es := (splitPendingByTy R_reg v_inner ty_in).2
  have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hpipe huniqPipe
  have hpΩ' := cntPerm_updateAbsEntries_of_findAbs? (A_pipe.entries ++ es) hpipe huniqPipe
  have hA_mem : A_pipe ∈ Ω₂.abs := List.mem_of_find?_eq_some hpipe
  refine reorgWF_splitPending_CountingWF
    (vo := (splitPendingByTy R_reg v_inner ty_in).1) (es_all := es)
    hc hloan huniqOuter hbor hvalid hupd₁ hupd₂ rfl rfl rfl
    (fun g a => by
      have hp1 := (cntPerm_flatMap hpΩ (fun B => B.entries.flatMap g)).count_eq a
      have hp2 := (cntPerm_flatMap hpΩ' (fun B => B.entries.flatMap g)).count_eq a
      simp only [List.flatMap_cons, List.flatMap_append, List.count_append] at hp1 hp2
      dsimp only [es] at hp1 hp2 ⊢; omega)
    (fun σ ρ => by
      dsimp only [projLoanRegionCount]
      rw [cntPerm_sum_map hpΩ (RegionAbs.countProjLoanRegion σ ρ), cntPerm_sum_map hpΩ' (RegionAbs.countProjLoanRegion σ ρ)]
      simp only [List.map_cons, List.sum_cons, RegionAbs.countProjLoanRegion, List.map_append, List.sum_append]
      have hz : (es.map (AbsProjEntry.countProjLoanRegion σ ρ)).sum = 0 :=
        cntList_sum_eq_zero_of_all fun e he => reorgWF_splitPendingByTy_noProjLoan R_reg v_inner ty_in e he σ ρ
      omega)
    (fun σ ρ => by
      rw [cntPerm_sum_map hpΩ (RegionAbs.countProjBorrowRegion σ ρ), cntPerm_sum_map hpΩ' (RegionAbs.countProjBorrowRegion σ ρ)]
      simp only [List.map_cons, List.sum_cons, RegionAbs.countProjBorrowRegion, List.map_append, List.sum_append]; omega)
    h1 h10 (fun ℓ' => by rw [h11 ℓ', hvin_noLS, List.count_nil])
    (fun ℓ' => by have := h7 ℓ'; omega) (fun ℓ' => by have := h8 ℓ'; omega) hguard.2
    h3 hguard.1 h4 h5 (fun B hB e he => by
      rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
      · exact (List.mem_append.mp he).elim (fun h => Or.inl ⟨A_pipe, hA_mem, h⟩) Or.inr
      · exact Or.inl ⟨B, hpΩ.symm.subset (.tail _ hBrem), he⟩)
    (fun B hB hcan ℓ' hcB => by
      rcases List.mem_cons.mp (hpΩ.subset hB) with rfl | hBrem
      · refine ⟨{ B with entries := B.entries ++ es }, hpΩ'.symm.subset (.head _), hcan, ?_⟩
        simpa [RegionAbs.containsBorrowShrRes, List.any_append] using Or.inl hcB
      · exact ⟨B, hpΩ'.symm.subset (.tail _ hBrem), hcan, hcB⟩)
    (fun B' hB' hcan ℓ' hcB => by
      rcases List.mem_cons.mp (hpΩ'.subset hB') with rfl | hBrem
      · simp only [RegionAbs.containsBorrowShrRes, List.any_append, List.any_eq_true, Bool.or_eq_true] at hcB
        rcases hcB with h1' | ⟨e, he, hce⟩
        · exact Or.inl ⟨A_pipe, hA_mem, hcan, List.any_eq_true.mpr h1'⟩
        · exact Or.inr ⟨e, he, hce⟩
      · exact Or.inl ⟨B', hpΩ.symm.subset (.tail _ hBrem), hcan, hcB⟩)
    (fun B hB hcan σ τ R heB => by
      rcases List.mem_cons.mp (hpΩ.subset hB) with rfl | hBrem
      · exact ⟨{ B with entries := B.entries ++ es }, hpΩ'.symm.subset (.head _), hcan, List.mem_append_left _ heB⟩
      · exact ⟨B, hpΩ'.symm.subset (.tail _ hBrem), hcan, heB⟩)

theorem CountingWF.splitPendingMutBorrowMulti_guarded {krate : Crate} {ext : ExtSigEnv}
    {Ω Ω₁ Ω₂ : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal} {targets : List SplitPendingTarget}
    (hwf : PartialStateWF krate Ω) (hc : CountingWF ext Ω)
    (htargets_nd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (huniqOuter : Ω.UniqueAbsAt outerId)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hvalid : v_inner.canSplitPendingMut = true)
    (hsplitOK : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe, Ω₂.findAbs? t.pipeId = some A_pipe)
    (hguard :
      let vo := (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1
      let es_all := (targets.map fun t => (splitPendingByTyDag t.R_reg v_inner ty_in).2).flatten
      (∀ e ∈ es_all, AbsEntryMaskWF e) ∧
      (∀ σ ρ, ρ ≠ .erased → vo.countSymBRegion σ ρ + (es_all.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
        v_inner.countSymBRegion σ ρ)) :
    CountingWF ext (updateAbsListMultiSplit Ω₂ targets v_inner ty_in) := by
  have hwf₁ := reorgWF_write?_bot_PartialStateWF hwf hbor hupd₁
  have hvWF : ValWF krate false v_inner := (ValWF.borrowMut_iff ℓ v_inner).mp (PartialStateWF_read?_hole hwf hbor)
  have hvWF_false := reorgWF_valWF_allowRes_false hvWF (reorgWF_canSplitPendingMut_imp hvalid).1
  obtain ⟨h1, _, _, _, _, _, h7, h8, _, h10, h11⟩ :=
    reorgWF_splitPendingByTyDag_spec (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in hvWF_false hvalid hsplitOK
  have hvin_noLS : shrLoansInVal v_inner = [] := reorgWF_canSplitPendingMut_shrLoans_nil hvalid
  have htc := reorgWF_splitPendingByTyDag_targets_counts targets v_inner ty_in htargets_disj hsplitOK
  let es_of : SplitPendingTarget → List AbsProjEntry := fun t => (splitPendingByTyDag t.R_reg v_inner ty_in).2
  let es_all := (targets.map es_of).flatten
  have h_ok : ∀ e ∈ es_all, AbsEntryWF krate e ∧ mutLoansInAbsEntry e = [] ∧ shrLoansInAbsEntry e = [] := fun e he => by
    obtain ⟨l, hl, he'⟩ := List.mem_flatten.mp he
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl
    have h := reorgWF_splitPendingByTyDag_entries_ok t.R_reg (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in hvWF_false hsplitOK e he'
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have huniq_abs₂ : Ω₂.AllUniqueAbs := by
    have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
      simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
    have huniq₁ : Ω₁.UniqueAbsAt outerId := by simpa [SymState.UniqueAbsAt, SymHole.write?_abs_eq hupd₁] using huniqOuter
    obtain ⟨A, e, v_root, hfa, _, he, hv, _⟩ := reorgWF_absHole_read?_mem_abs hloan₁
    simp only [SymLoanTarget.replaceWithVal?, hfa, he, hv, SymValCtx.extract?_hole, Option.isSome_some, ↓reduceIte, Option.map_eq_some_iff] at hupd₂
    rcases hupd₂ with ⟨es, _, rfl⟩
    exact hwf₁.allUniqueAbs.updateAbsEntries outerId _
  have hmem_ids : ∀ t ∈ targets, t.pipeId ∈ Ω₂.abs.map RegionAbs.id := fun t ht => by
    obtain ⟨A, hA⟩ := hpipes t ht
    exact List.mem_map.mpr ⟨A, List.mem_of_find?_eq_some hA, beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.id == t.pipeId) hA)⟩
  have hsum_zero : ∀ {As : List RegionAbs} (f : AbsProjEntry → Nat),
      (∀ e ∈ es_all, f e = 0) →
      ((As.map fun A => match targets.find? (fun t => t.pipeId == A.id) with
        | some t => { A with entries := A.entries ++ es_of t } | none => A).map fun B => (B.entries.map f).sum).sum =
      (As.map fun B => (B.entries.map f).sum).sum := by
    intro As f hf; induction As with
    | nil => simp
    | cons A As ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      split
      · rename_i t ht
        have hz : ((es_of t).map f).sum = 0 := cntList_sum_eq_zero_of_all fun e he =>
          hf e (List.mem_flatten.mpr ⟨es_of t, List.mem_map.mpr ⟨t, List.mem_of_find?_eq_some ht, rfl⟩, he⟩)
        simp only [List.map_append, List.sum_append, hz, Nat.add_zero]
      · rfl
  have hsum_pb_eq : ∀ (σ ρ : _),
      ((Ω₂.abs.map fun A => match targets.find? (fun t => t.pipeId == A.id) with
        | some t => { A with entries := A.entries ++ es_of t } | none => A).map (RegionAbs.countProjBorrowRegion σ ρ)).sum =
      (Ω₂.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum + (es_all.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum := by
    intro σ ρ
    have hconv : ∀ (Xs : List RegionAbs),
        (Xs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum =
        (Xs.map fun B => (B.entries.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum).sum := fun _ => rfl
    rw [hconv, hconv]
    have hlen : ∀ (Xs : List RegionAbs),
        (Xs.map fun B => (B.entries.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum).sum =
        (Xs.flatMap fun B => B.entries.flatMap fun e => List.replicate (e.countProjBorrowRegion σ ρ) 0).count 0 := fun Xs => by
      induction Xs with | nil => simp | cons B Bs ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.count_append, ih]
        have he : (B.entries.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
            (B.entries.flatMap fun e => List.replicate (e.countProjBorrowRegion σ ρ) 0).count 0 := by
          induction B.entries with | nil => simp | cons e es ihe =>
            simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.count_append, List.count_replicate,
              beq_self_eq_true, ↓reduceIte, ihe]
        rw [he]
    have he_es : (es_all.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
        (es_all.flatMap fun e => List.replicate (e.countProjBorrowRegion σ ρ) 0).count 0 := by
      induction es_all with | nil => simp | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.count_append, List.count_replicate,
          beq_self_eq_true, ↓reduceIte, ih]
    rw [hlen _, hlen _, he_es]
    exact reorgWF_abs_map_multiSplit_counts Ω₂.abs targets es_of
      (fun e => List.replicate (e.countProjBorrowRegion σ ρ) 0) 0 huniq_abs₂ htargets_nd hmem_ids
  refine reorgWF_splitPending_CountingWF
    (vo := (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1) (es_all := es_all)
    hc hloan huniqOuter hbor hvalid hupd₁ hupd₂ rfl rfl rfl
    (fun g a => reorgWF_abs_map_multiSplit_counts Ω₂.abs targets es_of g a huniq_abs₂ htargets_nd hmem_ids)
    (fun σ ρ => by
      dsimp only [projLoanRegionCount, updateAbsListMultiSplit]
      exact hsum_zero (AbsProjEntry.countProjLoanRegion σ ρ) fun e he => by
        obtain ⟨l, hl, he'⟩ := List.mem_flatten.mp he
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl
        exact reorgWF_splitPendingByTyDag_noProjLoan t.R_reg v_inner ty_in e he' σ ρ)
    hsum_pb_eq
    h1 h10 (fun ℓ' => by rw [h11 ℓ', hvin_noLS, List.count_nil])
    (fun ℓ' => by have h7' := h7 ℓ'; have htc1 := htc.1 ℓ'; dsimp only [es_all, es_of]; omega)
    (fun ℓ' => by have h8' := h8 ℓ'; have htc2 := htc.2 ℓ'; dsimp only [es_all, es_of]; omega)
    hguard.2 (fun e he => (h_ok e he).1) hguard.1
    (List.flatMap_eq_nil_iff.mpr fun e he => (h_ok e he).2.1)
    (List.flatMap_eq_nil_iff.mpr fun e he => (h_ok e he).2.2)
    (fun B hB e he => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
      cases hfind : targets.find? (fun t => t.pipeId == A.id) with
      | none => simp only [hfind] at he; exact Or.inl ⟨A, hA, he⟩
      | some t =>
        simp only [hfind, List.mem_append] at he
        exact he.elim (fun h => Or.inl ⟨A, hA, h⟩) fun he' =>
          Or.inr (List.mem_flatten.mpr ⟨es_of t, List.mem_map.mpr ⟨t, List.mem_of_find?_eq_some hfind, rfl⟩, he'⟩))
    (fun B hB hcan ℓ' hcB => by
      refine ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_, ?_⟩
      · split <;> exact hcan
      · split
        · simpa [RegionAbs.containsBorrowShrRes, List.any_append] using Or.inl hcB
        · exact hcB)
    (fun B' hB' hcan ℓ' hcB => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB'
      cases hfind : targets.find? (fun t => t.pipeId == A.id) with
      | none => simp only [hfind] at hcan hcB; exact Or.inl ⟨A, hA, hcan, hcB⟩
      | some t =>
        simp only [hfind] at hcan hcB
        simp only [RegionAbs.containsBorrowShrRes, List.any_append, List.any_eq_true, Bool.or_eq_true] at hcB
        rcases hcB with h1' | ⟨e, he, hce⟩
        · exact Or.inl ⟨A, hA, hcan, List.any_eq_true.mpr h1'⟩
        · exact Or.inr ⟨e, List.mem_flatten.mpr ⟨es_of t, List.mem_map.mpr ⟨t, List.mem_of_find?_eq_some hfind, rfl⟩, he⟩, hce⟩)
    (fun B hB hcan σ τ R heB => by
      refine ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_, ?_⟩
      · split <;> exact hcan
      · split
        · exact List.mem_append_left _ heB
        · exact heB)

end GuardedCountingWF

/-! ## Section 5: Unconditional `StateWF` Preservation Across `ReorgOne`, `Reorg`, & Canaries -/

section StateWFBundled

private theorem reorgWF_optMapM_length {α β : Type} {g : List α → Option (List β)}
    {xs : List α} {ys : List β} (h : g xs = some ys)
    (h0 : g [] = some [])
    (h1 : ∀ x xs, ∃ f₀ : Option β,
      g (x :: xs) = Option.bind f₀ (fun y => Option.bind (g xs) (fun ys => some (y :: ys)))) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => rw [h0] at h; cases h; rfl
  | cons x xs ih =>
    obtain ⟨f₀, hf⟩ := h1 x xs
    rw [hf] at h
    cases f₀ with
    | none => cases h
    | some y =>
      cases hxs : g xs with
      | none => simp [hxs] at h
      | some ys' =>
        simp only [hxs, Option.bind_some, Option.some.injEq] at h
        subst h; simp [ih hxs]

private theorem reorgWF_variantShapeOk_of_structAdtFields? {krate : Crate}
    {opaqueAdts : List TypeDeclId} {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
    {cs : List Int} {trs : List SymTraitRef} {vid : VariantId} {disc : Int} {fieldTys : List SymTy}
    (hadt : structAdtFields? krate opaqueAdts id rs ts cs trs = some (some (vid, disc), fieldTys)) :
    variantShapeOk krate id vid disc fieldTys.length = true := by
  simp only [structAdtFields?, bind, Option.bind, pure] at hadt
  split at hadt <;> try contradiction
  cases htd : (krate.typeDecls[id]?).join with
  | none => simp [htd] at hadt
  | some td =>
    simp only [htd] at hadt
    split at hadt <;> try contradiction
    split at hadt <;> try contradiction
    split at hadt <;> try contradiction
    · obtain ⟨_, _, heq⟩ := Option.bind_eq_some_iff.mp hadt
      split at heq <;> cases heq
    · rename_i vd hkind
      obtain ⟨rawTys, hraw, heq⟩ := Option.bind_eq_some_iff.mp hadt
      split at heq <;> try contradiction
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      have hlen := reorgWF_optMapM_length hraw rfl (fun x xs => ⟨_, rfl⟩)
      simp [variantShapeOk, htd, hkind, hlen]

private theorem reorgWF_sum_map_flatten {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    ((xs.map f).flatten.map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, ih]; rfl

private theorem reorgWF_splitPending_sum_list {α : Type} (xs : List α)
    (f : α → SymVal × List AbsProjEntry) (orig : α → SymVal) (σ : SymId) (ρ : RegionVar)
    (h : ∀ x ∈ xs, (f x).1.countSymBRegion σ ρ + ((f x).2.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
      (orig x).countSymBRegion σ ρ) :
    ((xs.map (fun x => (f x).1)).map (SymVal.countSymBRegion σ ρ)).sum +
      (((xs.map (fun x => (f x).2)).flatten).map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
    ((xs.map orig).map (SymVal.countSymBRegion σ ρ)).sum := by
  rw [reorgWF_sum_map_flatten]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (.head _)
    have ih' := ih (fun y hy => h y (.tail _ hy))
    omega

private def reorgWF_isPlainSplitLeaf : SymVal → Bool
  | .bool _ | .int _ _ | .char _ | .fnDef _ | .loanMut _ _ | .sym _ _ => true
  | _ => false

private theorem reorgWF_splitPending_plainLeaf {R : List RegionVar} {v : SymVal} {ty : SymTy}
    (hv : reorgWF_isPlainSplitLeaf v = true) :
    splitPendingByTy R v ty = (v, []) ∧ splitPendingByTyDag R v ty = (v, []) := by
  cases v <;> simp [reorgWF_isPlainSplitLeaf] at hv
  all_goals exact ⟨by cases ty <;> simp [splitPendingByTy], by cases ty <;> simp [splitPendingByTyDag]⟩

private def reorgWF_isInvalidSplitLeaf : SymVal → Bool
  | .boxDerefPtr _ _ | .bot _ | .loanShr _ _ | .borrowRes _ _
  | .borrowFake _ | .ignored _ | .variant _ _ _ _ => true
  | _ => false

private theorem reorgWF_splitPendingArgOK_invalidLeaf {R : List RegionVar} {v : SymVal} {ty : SymTy}
    (hv : reorgWF_isInvalidSplitLeaf v = true) (hsp : splitPendingArgOK R v ty = true) : False := by
  have hf : splitPendingArgOK R v ty = false := by
    cases v <;> simp [reorgWF_isInvalidSplitLeaf] at hv
    all_goals cases ty <;> simp [splitPendingArgOK]
  rw [hf] at hsp; cases hsp

private theorem reorgWF_splitPendingArgOKDag_invalidLeaf {R : List RegionVar} {v : SymVal} {ty : SymTy}
    (hv : reorgWF_isInvalidSplitLeaf v = true) (hsp : splitPendingArgOKDag R v ty = true) : False := by
  have hf : splitPendingArgOKDag R v ty = false := by
    cases v <;> simp [reorgWF_isInvalidSplitLeaf] at hv
    all_goals cases ty <;> simp [splitPendingArgOKDag]
  rw [hf] at hsp; cases hsp

private theorem reorgWF_splitPendingByTyDag_invalidLeaf {R : List RegionVar} {v : SymVal} {ty : SymTy}
    (hv : reorgWF_isInvalidSplitLeaf v = true) :
    splitPendingByTyDag R v ty = (v, []) := by
  cases v <;> simp [reorgWF_isInvalidSplitLeaf] at hv
  all_goals (cases ty <;> simp [splitPendingByTyDag])

private theorem reorgWF_splitPendingByTy_maskAndSymB {krate : Crate}
    (R : List RegionVar) (v : SymVal) (ty : SymTy)
    (hv : ValWF krate false v false) (hsp : splitPendingArgOK R v ty = true)
    (hnd : R.Nodup) (hne_er : .erased ∉ R) :
    (∀ e ∈ (splitPendingByTy R v ty).2, AbsEntryMaskWF e) ∧
    (∀ σ ρ, ρ ≠ .erased → (splitPendingByTy R v ty).1.countSymBRegion σ ρ +
      ((splitPendingByTy R v ty).2.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
      v.countSymBRegion σ ρ) := by
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | loanMut _ _ | sym _ _ =>
    rw [(reorgWF_splitPending_plainLeaf (by rfl)).1]
    exact ⟨(fun _ hm => by cases hm), fun _ _ _ => by simp⟩
  | boxDerefPtr _ _ | bot _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ | variant _ _ _ _ =>
    exact False.elim (reorgWF_splitPendingArgOK_invalidLeaf (by rfl) hsp)
  | borrowMut ℓ w =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => simp [splitPendingArgOK] at hsp
      | Mut =>
        simp only [splitPendingArgOK, Bool.and_eq_true] at hsp
        have hw_wf := (ValWF.borrowMut_iff ℓ w).mp hv
        have hw_eq := reorgWF_splitPendingByTy_of_noBorrows R w ty' hw_wf (by simpa using hsp.1.2) hsp.2
        simp only [splitPendingByTy, hsp.1.1, ↓reduceIte, hw_eq]
        refine ⟨fun e he => by simp only [List.mem_singleton] at he; subst he; simp [AbsEntryMaskWF], fun σ ρ _ => ?_⟩
        rw [@SymVal.countSymBRegion.eq_def σ ρ (.borrowMut ℓ w)]
        simp only [AbsProjEntry.countProjBorrowRegion, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero]
        rw [@SymVal.countSymBRegion.eq_def σ ρ (.ignored ty')]
        dsimp only; omega
    | _ => simp [splitPendingArgOK] at hsp
  | borrowShr ℓ ty_v =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Mut => simp [splitPendingArgOK] at hsp
      | Shared =>
        simp only [splitPendingArgOK, Bool.and_eq_true] at hsp
        simp only [splitPendingByTy, hsp.1.1, ↓reduceIte]
        exact ⟨fun e he => by simp only [List.mem_singleton] at he; subst he; simp [AbsEntryMaskWF],
          fun _ _ _ => by simp [SymVal.countSymBRegion, AbsProjEntry.countProjBorrowRegion]⟩
    | _ => simp [splitPendingArgOK] at hsp
  | symB σ' ty_s =>
    simp only [splitPendingArgOK, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at hsp
    have hty_eq : ty = ty_s := hsp.1.symm; subst hty_eq
    by_cases hc : ty.containsAnyRegion R = true
    · simp only [splitPendingByTy, hc, ↓reduceIte]
      have hall : ∀ r ∈ ty.allRegions, r = .erased ∨ R.contains r = true := by
        rcases hsp.2 with h1 | h2
        · exact h1
        · rw [hc] at h2; cases h2.1
      refine ⟨fun e he => ?_, fun σ ρ hne => ?_⟩
      · simp only [List.mem_singleton] at he; subst he
        obtain ⟨r, hr, hcr⟩ := List.any_eq_true.mp hc
        exact ⟨List.ne_nil_of_mem (List.mem_filter.mpr ⟨hr, hcr⟩), hnd.filter _,
          fun hm => hne_er (List.mem_filter.mp hm).1, fun _ hm => (List.mem_filter.mp hm).2⟩
      · have hfilt : (R.filter ty.containsRegion).contains ρ = ty.containsRegion ρ := by
          cases htr : ty.containsRegion ρ with
          | false =>
            exact Bool.eq_false_iff.mpr fun hm => by
              have := (List.mem_filter.mp (List.contains_iff_mem.mp hm)).2
              rw [this] at htr; cases htr
          | true =>
            have hmem := (SymTy.containsRegion_iff_mem_allRegions ρ ty).mp htr
            rcases hall ρ hmem with rfl | hR
            · exact absurd rfl hne
            · exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.contains_iff_mem.mp hR, htr⟩)
        simp only [SymVal.countSymBRegion, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero, AbsProjEntry.countProjBorrowRegion, hfilt, bne_iff_ne.mpr hne, Bool.and_true]
        omega
    · simp only [splitPendingByTy, Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(fun _ hm => by cases hm), fun _ _ _ => by simp⟩
  | box w =>
    cases ty with
    | box ty' =>
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      have ih := reorgWF_splitPendingByTy_maskAndSymB R w ty' ((ValWF.box_iff w).mp hv)
        (by simpa [splitPendingArgOK] using hsp) hnd hne_er
      rw [splitPendingByTy]; dsimp only
      refine ⟨ih.1, fun σ ρ hne => ?_⟩
      have h1 := ih.2 σ ρ hne
      rw [@SymVal.countSymBRegion.eq_def σ ρ (.box _), @SymVal.countSymBRegion.eq_def σ ρ (.box w)]
      exact h1
    | _ => simp [splitPendingArgOK] at hsp
  | tuple vs =>
    cases ty with
    | tuple ts =>
      rw [splitPendingArgOK] at hsp
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsp
      rw [splitPendingByTy]; dsimp only
      have ih_elem : ∀ p ∈ vs.attach.zip ts,
          (∀ e ∈ (splitPendingByTy R p.1.1 p.2).2, AbsEntryMaskWF e) ∧
          (∀ σ ρ, ρ ≠ .erased → (splitPendingByTy R p.1.1 p.2).1.countSymBRegion σ ρ +
            ((splitPendingByTy R p.1.1 p.2).2.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
            p.1.1.countSymBRegion σ ρ) := fun ⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩ hm => by
        have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
        exact reorgWF_splitPendingByTy_maskAndSymB R vᵢ tᵢ ((ValWF.tuple_iff vs).mp hv vᵢ hvᵢ) (hsp.2 _ hm) hnd hne_er
      refine ⟨fun e he => ?_, fun σ ρ hne => ?_⟩
      · simp only [List.mem_flatten, List.map_map, Function.comp_def, List.mem_map] at he
        rcases he with ⟨_, ⟨p, hp, rfl⟩, he'⟩
        exact (ih_elem p hp).1 e he'
      · have hsum := reorgWF_splitPending_sum_list (vs.attach.zip ts) (fun p => splitPendingByTy R p.1.1 p.2)
          (fun p => p.1.1) σ ρ (fun p hp => (ih_elem p hp).2 σ ρ hne)
        have hzip_fst : (vs.attach.zip ts).map (fun p => p.1.1) = vs :=
          List.ext_getElem (by simp [hsp.1]) fun i hi _ => by simp
        rw [hzip_fst] at hsum
        rw [@SymVal.countSymBRegion.eq_def σ ρ (.tuple _), @SymVal.countSymBRegion.eq_def σ ρ (.tuple vs)]
        simp only [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map, Function.comp_def] at hsum ⊢
        exact hsum
    | _ => simp [splitPendingArgOK] at hsp
  | array elemTy vs =>
    cases ty with
    | array ty' len =>
      rw [splitPendingArgOK] at hsp
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at hsp
      rw [splitPendingByTy]; dsimp only
      have ih_elem : ∀ p ∈ vs.attach,
          (∀ e ∈ (splitPendingByTy R p.1 ty').2, AbsEntryMaskWF e) ∧
          (∀ σ ρ, ρ ≠ .erased → (splitPendingByTy R p.1 ty').1.countSymBRegion σ ρ +
            ((splitPendingByTy R p.1 ty').2.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
            p.1.countSymBRegion σ ρ) := fun ⟨vᵢ, hvᵢ⟩ _ => by
        have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
        exact reorgWF_splitPendingByTy_maskAndSymB R vᵢ ty' ((ValWF.array_iff elemTy vs).mp hv vᵢ hvᵢ) (hsp.2 ⟨vᵢ, hvᵢ⟩) hnd hne_er
      refine ⟨fun e he => ?_, fun σ ρ hne => ?_⟩
      · simp only [List.mem_flatten, List.map_map, Function.comp_def, List.mem_map] at he
        rcases he with ⟨_, ⟨p, hp, rfl⟩, he'⟩
        exact (ih_elem p hp).1 e he'
      · have hsum := reorgWF_splitPending_sum_list vs.attach (fun p => splitPendingByTy R p.1 ty')
          Subtype.val σ ρ (fun p hp => (ih_elem p hp).2 σ ρ hne)
        have hm_eq : vs.attach.map Subtype.val = vs := List.ext_getElem (by simp) fun i hi _ => by simp
        rw [hm_eq] at hsum
        rw [@SymVal.countSymBRegion.eq_def σ ρ (.array _ _), @SymVal.countSymBRegion.eq_def σ ρ (.array elemTy vs)]
        simp only [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map, Function.comp_def] at hsum ⊢
        exact hsum
    | _ => simp [splitPendingArgOK] at hsp
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      rw [splitPendingArgOK] at hsp
      simp only [List.all_eq_true, List.mem_attach, true_implies] at hsp
      rw [splitPendingByTy]; dsimp only
      have ih_elem : ∀ p ∈ vs.attach,
          (∀ e ∈ (splitPendingByTy R p.1 ty').2, AbsEntryMaskWF e) ∧
          (∀ σ ρ, ρ ≠ .erased → (splitPendingByTy R p.1 ty').1.countSymBRegion σ ρ +
            ((splitPendingByTy R p.1 ty').2.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
            p.1.countSymBRegion σ ρ) := fun ⟨vᵢ, hvᵢ⟩ _ => by
        have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
        exact reorgWF_splitPendingByTy_maskAndSymB R vᵢ ty' ((ValWF.slice_iff elemTy vs).mp hv vᵢ hvᵢ) (hsp ⟨vᵢ, hvᵢ⟩) hnd hne_er
      refine ⟨fun e he => ?_, fun σ ρ hne => ?_⟩
      · simp only [List.mem_flatten, List.map_map, Function.comp_def, List.mem_map] at he
        rcases he with ⟨_, ⟨p, hp, rfl⟩, he'⟩
        exact (ih_elem p hp).1 e he'
      · have hsum := reorgWF_splitPending_sum_list vs.attach (fun p => splitPendingByTy R p.1 ty')
          Subtype.val σ ρ (fun p hp => (ih_elem p hp).2 σ ρ hne)
        have hm_eq : vs.attach.map Subtype.val = vs := List.ext_getElem (by simp) fun i hi _ => by simp
        rw [hm_eq] at hsum
        rw [@SymVal.countSymBRegion.eq_def σ ρ (.slice _ _), @SymVal.countSymBRegion.eq_def σ ρ (.slice elemTy vs)]
        simp only [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map, Function.comp_def] at hsum ⊢
        exact hsum
    | _ => simp [splitPendingArgOK] at hsp
termination_by sizeOf v

private theorem reorgWF_splitPendingByTyDag_maskWF (R : List RegionVar) (v : SymVal) (ty : SymTy)
    (hnd : R.Nodup) (hne_er : .erased ∉ R) :
    ∀ e ∈ (splitPendingByTyDag R v ty).2, AbsEntryMaskWF e := by
  intro e he
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | loanMut _ _ | sym _ _ =>
    rw [(reorgWF_splitPending_plainLeaf (by rfl)).2] at he; cases he
  | boxDerefPtr _ _ | bot _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ | variant _ _ _ _ =>
    rw [reorgWF_splitPendingByTyDag_invalidLeaf (by rfl)] at he; cases he
  | borrowMut ℓ w =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => simp [splitPendingByTyDag] at he
      | Mut =>
        have : sizeOf w < sizeOf (SymVal.borrowMut ℓ w) := by simp_wf; omega
        rw [splitPendingByTyDag] at he; dsimp only at he; split at he
        · rcases List.mem_append.mp he with h1 | h2
          · simp only [List.mem_singleton] at h1; subst h1; simp [AbsEntryMaskWF]
          · exact reorgWF_splitPendingByTyDag_maskWF R w ty' hnd hne_er e h2
        · exact reorgWF_splitPendingByTyDag_maskWF R w ty' hnd hne_er e he
    | _ => simp [splitPendingByTyDag] at he
  | borrowShr _ _ =>
    cases ty with
    | ref _ _ k =>
      cases k with
      | Mut => simp [splitPendingByTyDag] at he
      | Shared => rw [splitPendingByTyDag] at he; split at he <;> simp at he; subst he; simp [AbsEntryMaskWF]
    | _ => simp [splitPendingByTyDag] at he
  | symB σ' _ =>
    rw [splitPendingByTyDag] at he; split at he
    · rename_i hc
      simp only [List.mem_singleton] at he; subst he
      obtain ⟨r, hr, hcr⟩ := List.any_eq_true.mp hc
      exact ⟨List.ne_nil_of_mem (List.mem_filter.mpr ⟨hr, hcr⟩), hnd.filter _,
        fun hm => hne_er (List.mem_filter.mp hm).1, fun _ hm => (List.mem_filter.mp hm).2⟩
    · cases he
  | box w =>
    cases ty with
    | box ty' =>
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      rw [splitPendingByTyDag] at he; exact reorgWF_splitPendingByTyDag_maskWF R w ty' hnd hne_er e he
    | _ => simp [splitPendingByTyDag] at he
  | tuple vs =>
    cases ty with
    | tuple ts =>
      rw [splitPendingByTyDag] at he; dsimp only at he
      simp only [List.mem_flatten, List.map_map, Function.comp_def, List.mem_map] at he
      rcases he with ⟨_, ⟨⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩, _, rfl⟩, he'⟩
      have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
      exact reorgWF_splitPendingByTyDag_maskWF R vᵢ tᵢ hnd hne_er e he'
    | _ => simp [splitPendingByTyDag] at he
  | array elemTy vs =>
    cases ty with
    | array ty' _ =>
      rw [splitPendingByTyDag] at he; dsimp only at he
      simp only [List.mem_flatten, List.map_map, Function.comp_def, List.mem_map] at he
      rcases he with ⟨_, ⟨⟨vᵢ, hvᵢ⟩, _, rfl⟩, he'⟩
      have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
      exact reorgWF_splitPendingByTyDag_maskWF R vᵢ ty' hnd hne_er e he'
    | _ => simp [splitPendingByTyDag] at he
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      rw [splitPendingByTyDag] at he; dsimp only at he
      simp only [List.mem_flatten, List.map_map, Function.comp_def, List.mem_map] at he
      rcases he with ⟨_, ⟨⟨vᵢ, hvᵢ⟩, _, rfl⟩, he'⟩
      have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
      exact reorgWF_splitPendingByTyDag_maskWF R vᵢ ty' hnd hne_er e he'
    | _ => simp [splitPendingByTyDag] at he
termination_by sizeOf v

private theorem reorgWF_splitPendingByTyDag_countSymB (R : List RegionVar) (v : SymVal) (ty : SymTy)
    (hsp : splitPendingArgOKDag R v ty = true) :
    ∀ σ ρ, ρ ≠ .erased → (splitPendingByTyDag R v ty).1.countSymBRegion σ ρ +
      ((splitPendingByTyDag R v ty).2.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
      v.countSymBRegion σ ρ := by
  intro σ ρ hne
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | loanMut _ _ | sym _ _ =>
    rw [(reorgWF_splitPending_plainLeaf (by rfl)).2]; simp
  | boxDerefPtr _ _ | bot _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ | variant _ _ _ _ =>
    exact False.elim (reorgWF_splitPendingArgOKDag_invalidLeaf (by rfl) hsp)
  | borrowMut ℓ w =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => simp [splitPendingArgOKDag] at hsp
      | Mut =>
        simp only [splitPendingArgOKDag, Bool.and_eq_true] at hsp
        have : sizeOf w < sizeOf (SymVal.borrowMut ℓ w) := by simp_wf; omega
        have ih := reorgWF_splitPendingByTyDag_countSymB R w ty' hsp.2 σ ρ hne
        rw [splitPendingByTyDag]; dsimp only
        by_cases hc : R.contains ρ' = true
        · simp only [hc, ↓reduceIte, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, Nat.add_zero, AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion]
          omega
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
          rw [@SymVal.countSymBRegion.eq_def σ ρ (.borrowMut ℓ _), @SymVal.countSymBRegion.eq_def σ ρ (.borrowMut ℓ w)]; exact ih
    | _ => simp [splitPendingArgOKDag] at hsp
  | borrowShr ℓ ty_v =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Mut => simp [splitPendingArgOKDag] at hsp
      | Shared =>
        simp only [splitPendingArgOKDag, Bool.and_eq_true] at hsp
        simp only [splitPendingByTyDag, hsp.1.1, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero, AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion]
    | _ => simp [splitPendingArgOKDag] at hsp
  | symB σ' ty_s =>
    simp only [splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at hsp
    have hty_eq : ty = ty_s := hsp.1.symm; subst hty_eq
    by_cases hc : ty.containsAnyRegion R = true
    · simp only [splitPendingByTyDag, hc, ↓reduceIte]
      have hall : ∀ r ∈ ty.allRegions, r = .erased ∨ R.contains r = true := by
        rcases hsp.2 with h1 | h2
        · exact h1
        · rw [hc] at h2; cases h2.1
      have hfilt : (R.filter ty.containsRegion).contains ρ = ty.containsRegion ρ := by
        cases htr : ty.containsRegion ρ with
        | false =>
          exact Bool.eq_false_iff.mpr fun hm => by
            have := (List.mem_filter.mp (List.contains_iff_mem.mp hm)).2
            rw [this] at htr; cases htr
        | true =>
          have hmem := (SymTy.containsRegion_iff_mem_allRegions ρ ty).mp htr
          rcases hall ρ hmem with rfl | hR
          · exact absurd rfl hne
          · exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.contains_iff_mem.mp hR, htr⟩)
      simp only [SymVal.countSymBRegion, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, AbsProjEntry.countProjBorrowRegion, hfilt, bne_iff_ne.mpr hne, Bool.and_true]
      omega
    · simp only [splitPendingByTyDag, Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]; simp
  | box w =>
    cases ty with
    | box ty' =>
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      have ih := reorgWF_splitPendingByTyDag_countSymB R w ty' (by simpa [splitPendingArgOKDag] using hsp) σ ρ hne
      rw [splitPendingByTyDag]; dsimp only
      rw [@SymVal.countSymBRegion.eq_def σ ρ (.box _), @SymVal.countSymBRegion.eq_def σ ρ (.box w)]
      exact ih
    | _ => simp [splitPendingArgOKDag] at hsp
  | tuple vs =>
    cases ty with
    | tuple ts =>
      rw [splitPendingArgOKDag] at hsp; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsp
      rw [splitPendingByTyDag]; dsimp only
      have hsum := reorgWF_splitPending_sum_list (vs.attach.zip ts) (fun p => splitPendingByTyDag R p.1.1 p.2)
        (fun p => p.1.1) σ ρ (fun ⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩ hm => by
          have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
          exact reorgWF_splitPendingByTyDag_countSymB R vᵢ tᵢ (hsp.2 _ hm) σ ρ hne)
      have hzip_fst : (vs.attach.zip ts).map (fun p => p.1.1) = vs :=
        List.ext_getElem (by simp [hsp.1]) fun i hi _ => by simp
      rw [hzip_fst] at hsum
      rw [@SymVal.countSymBRegion.eq_def σ ρ (.tuple _), @SymVal.countSymBRegion.eq_def σ ρ (.tuple vs)]
      simp only [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map, Function.comp_def] at hsum ⊢
      exact hsum
    | _ => simp [splitPendingArgOKDag] at hsp
  | array elemTy vs =>
    cases ty with
    | array ty' len =>
      rw [splitPendingArgOKDag] at hsp
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at hsp
      rw [splitPendingByTyDag]; dsimp only
      have hsum := reorgWF_splitPending_sum_list vs.attach (fun p => splitPendingByTyDag R p.1 ty')
        Subtype.val σ ρ (fun ⟨vᵢ, hvᵢ⟩ _ => by
          have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
          exact reorgWF_splitPendingByTyDag_countSymB R vᵢ ty' (hsp.2 ⟨vᵢ, hvᵢ⟩) σ ρ hne)
      have hm_eq : vs.attach.map Subtype.val = vs := List.ext_getElem (by simp) fun i hi _ => by simp
      rw [hm_eq] at hsum
      rw [@SymVal.countSymBRegion.eq_def σ ρ (.array _ _), @SymVal.countSymBRegion.eq_def σ ρ (.array elemTy vs)]
      simp only [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map, Function.comp_def] at hsum ⊢
      exact hsum
    | _ => simp [splitPendingArgOKDag] at hsp
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      rw [splitPendingArgOKDag] at hsp
      simp only [List.all_eq_true, List.mem_attach, true_implies] at hsp
      rw [splitPendingByTyDag]; dsimp only
      have hsum := reorgWF_splitPending_sum_list vs.attach (fun p => splitPendingByTyDag R p.1 ty')
        Subtype.val σ ρ (fun ⟨vᵢ, hvᵢ⟩ _ => by
          have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
          exact reorgWF_splitPendingByTyDag_countSymB R vᵢ ty' (hsp ⟨vᵢ, hvᵢ⟩) σ ρ hne)
      have hm_eq : vs.attach.map Subtype.val = vs := List.ext_getElem (by simp) fun i hi _ => by simp
      rw [hm_eq] at hsum
      rw [@SymVal.countSymBRegion.eq_def σ ρ (.slice _ _), @SymVal.countSymBRegion.eq_def σ ρ (.slice elemTy vs)]
      simp only [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_map, Function.comp_def] at hsum ⊢
      exact hsum
    | _ => simp [splitPendingArgOKDag] at hsp
termination_by sizeOf v

private theorem reorgWF_targets_sum_swap {α : Type} (targets : List SplitPendingTarget)
    (xs : List α) (f : List RegionVar → α → List AbsProjEntry) (g : AbsProjEntry → Nat)
    (h : ∀ x ∈ xs, ((targets.map fun t => f t.R_reg x).flatten.map g).sum =
      ((f (targets.flatMap SplitPendingTarget.R_reg) x).map g).sum) :
    ((targets.map fun t => (xs.map (f t.R_reg)).flatten).flatten.map g).sum =
    ((xs.map (f (targets.flatMap SplitPendingTarget.R_reg))).flatten.map g).sum := by
  rw [reorgWF_sum_map_flatten, reorgWF_sum_map_flatten]
  have hswap : ∀ (ts : List SplitPendingTarget) (ys : List α) (cnt : SplitPendingTarget → α → Nat),
      (ts.map fun t => (ys.map fun y => cnt t y).sum).sum =
      (ys.map fun y => (ts.map fun t => cnt t y).sum).sum := by
    intro ts ys cnt; induction ts with
    | nil => induction ys with | nil => simp | cons _ _ ih => simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, Nat.zero_add] at ih ⊢; exact ih
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih; induction ys with | nil => simp | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; omega
  have hL : (targets.map fun t => ((xs.map (f t.R_reg)).flatten.map g).sum).sum =
      (targets.map fun t => (xs.map fun x => ((f t.R_reg x).map g).sum).sum).sum := by
    apply congrArg List.sum; apply List.map_congr_left; intro t _; exact reorgWF_sum_map_flatten xs (f t.R_reg) g
  rw [hL, hswap]
  apply congrArg List.sum; apply List.map_congr_left; intro x hx
  rw [← reorgWF_sum_map_flatten]; exact h x hx

private theorem reorgWF_splitPendingByTyDag_leaf_snd (R : List RegionVar) (v : SymVal) (ty : SymTy)
    (hv : (reorgWF_isPlainSplitLeaf v || reorgWF_isInvalidSplitLeaf v) = true) :
    (splitPendingByTyDag R v ty).2 = [] := by
  rcases (Bool.or_eq_true _ _).mp hv with h | h
  · exact congrArg Prod.snd (reorgWF_splitPending_plainLeaf h).2
  · exact congrArg Prod.snd (reorgWF_splitPendingByTyDag_invalidLeaf h)

private theorem reorgWF_splitPendingByTyDag_targets_countProjBorrow (targets : List SplitPendingTarget)
    (v : SymVal) (ty : SymTy)
    (hdisj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg)) (σ : SymId) (ρ : RegionVar) :
    ((targets.map fun t => (splitPendingByTyDag t.R_reg v ty).2).flatten.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
    ((splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v ty).2.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum := by
  if hv : (reorgWF_isPlainSplitLeaf v || reorgWF_isInvalidSplitLeaf v) = true then
    have h0 : ∀ R', (splitPendingByTyDag R' v ty).2 = [] := fun R' =>
      reorgWF_splitPendingByTyDag_leaf_snd R' v ty hv
    rw [reorgWF_sum_map_flatten]
    simp only [h0, List.map_nil, List.sum_nil]
    exact cntList_sum_eq_zero_of_all fun _ _ => rfl
  else
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | loanMut _ _ | sym _ _
  | boxDerefPtr _ _ | bot _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ | variant _ _ _ _ =>
    simp [reorgWF_isPlainSplitLeaf, reorgWF_isInvalidSplitLeaf] at hv
  | borrowMut ℓ w =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared =>
        rw [reorgWF_sum_map_flatten]; simp only [splitPendingByTyDag, List.map_nil, List.sum_nil]
        exact cntList_sum_eq_zero_of_all fun _ _ => rfl
      | Mut =>
        have : sizeOf w < sizeOf (SymVal.borrowMut ℓ w) := by simp_wf; omega
        have ih := reorgWF_splitPendingByTyDag_targets_countProjBorrow targets w ty' hdisj σ ρ
        rw [reorgWF_sum_map_flatten] at ih ⊢
        have hstep : ∀ R' : List RegionVar,
            ((splitPendingByTyDag R' (.borrowMut ℓ w) (.ref ρ' ty' .Mut)).2.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
            ((splitPendingByTyDag R' w ty').2.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum := by
          intro R'; rw [splitPendingByTyDag]; dsimp only; split
          · simp [AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion]
          · rfl
        rw [hstep]
        simp only [hstep]; exact ih
    | _ =>
      rw [reorgWF_sum_map_flatten]; simp only [splitPendingByTyDag, List.map_nil, List.sum_nil]
      exact cntList_sum_eq_zero_of_all fun _ _ => rfl
  | borrowShr ℓ ty_v =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Mut =>
        rw [reorgWF_sum_map_flatten]; simp only [splitPendingByTyDag, List.map_nil, List.sum_nil]
        exact cntList_sum_eq_zero_of_all fun _ _ => rfl
      | Shared =>
        have h0 : ∀ R' : List RegionVar,
            ((splitPendingByTyDag R' (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2.map
              (AbsProjEntry.countProjBorrowRegion σ ρ)).sum = 0 := fun R' => by
          rw [splitPendingByTyDag]; split <;> simp [AbsProjEntry.countProjBorrowRegion]
        rw [reorgWF_sum_map_flatten, h0]
        exact cntList_sum_eq_zero_of_all fun t _ => h0 t.R_reg
    | _ =>
      rw [reorgWF_sum_map_flatten]; simp only [splitPendingByTyDag, List.map_nil, List.sum_nil]
      exact cntList_sum_eq_zero_of_all fun _ _ => rfl
  | symB σ' ty_s =>
    have hval : ∀ R' : List RegionVar,
        ((splitPendingByTyDag R' (.symB σ' ty_s) ty).2.map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
        if σ' == σ && R'.contains ρ && ty.containsRegion ρ then 1 else 0 := fun R' => by
      rw [splitPendingByTyDag]
      by_cases hc : ty.containsAnyRegion R' = true
      · simp only [hc, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero, AbsProjEntry.countProjBorrowRegion]
        have hm : (R'.filter ty.containsRegion).contains ρ = (R'.contains ρ && ty.containsRegion ρ) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, List.contains_eq_mem, List.mem_filter, decide_eq_true_eq]
        rw [hm]; by_cases hσ : σ' = σ <;> by_cases hR : R'.contains ρ = true <;> by_cases ht : ty.containsRegion ρ = true <;>
          simp [hσ, ht, Ne.symm]
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
        have hf : (R'.contains ρ && ty.containsRegion ρ) = false := by
          apply Bool.eq_false_iff.mpr; intro ha; simp only [Bool.and_eq_true] at ha
          exact hc (List.any_eq_true.mpr ⟨ρ, List.contains_iff_mem.mp ha.1, ha.2⟩)
        rw [Bool.and_assoc, hf, Bool.and_false]; rfl
    rw [reorgWF_sum_map_flatten]
    simp only [hval]
    by_cases hc : (σ' == σ && ty.containsRegion ρ) = true
    · simp only [Bool.and_eq_true] at hc
      simp only [hc.1, hc.2, Bool.true_and, Bool.and_true]
      by_cases hall : (targets.flatMap SplitPendingTarget.R_reg).contains ρ = true
      · simp only [hall, ↓reduceIte]; exact reorgWF_targets_contains_sum_eq_one hdisj hall
      · have hallf : (targets.flatMap SplitPendingTarget.R_reg).contains ρ = false := Bool.eq_false_iff.mpr hall
        simp only [hallf, Bool.false_eq_true, ↓reduceIte]
        exact cntList_sum_eq_zero_of_all fun t ht => by
          have htf : ρ ∉ t.R_reg := fun hm =>
            hall (List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨t, ht, hm⟩))
          simp [htf]
    · have hcf : σ' ≠ σ ∨ ty.containsRegion ρ = false := by
        by_cases h1 : σ' = σ
        · right; cases h2 : ty.containsRegion ρ with | false => rfl | true => exfalso; exact hc (by simp [h1, h2])
        · exact Or.inl h1
      rcases hcf with hne | htf
      · simp only [beq_false_of_ne hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact cntList_sum_eq_zero_of_all fun _ _ => rfl
      · simp only [htf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact cntList_sum_eq_zero_of_all fun _ _ => rfl
  | box w =>
    cases ty with
    | box ty' =>
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      simpa [splitPendingByTyDag] using reorgWF_splitPendingByTyDag_targets_countProjBorrow targets w ty' hdisj σ ρ
    | _ =>
      rw [reorgWF_sum_map_flatten]; simp only [splitPendingByTyDag, List.map_nil, List.sum_nil]
      exact cntList_sum_eq_zero_of_all fun _ _ => rfl
  | tuple vs =>
    cases ty with
    | tuple ts =>
      have hsub : ∀ p ∈ vs.attach.zip ts,
          ((targets.map fun t => (splitPendingByTyDag t.R_reg p.1.1 p.2).2).flatten.map
            (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
          ((splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) p.1.1 p.2).2.map
            (AbsProjEntry.countProjBorrowRegion σ ρ)).sum := fun ⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩ _ => by
        have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
        exact reorgWF_splitPendingByTyDag_targets_countProjBorrow targets vᵢ tᵢ hdisj σ ρ
      have heq := reorgWF_targets_sum_swap targets (vs.attach.zip ts)
        (fun R p => (splitPendingByTyDag R p.1.1 p.2).2) (AbsProjEntry.countProjBorrowRegion σ ρ) hsub
      simpa [splitPendingByTyDag, List.map_map, Function.comp_def] using heq
    | _ =>
      rw [reorgWF_sum_map_flatten]; simp only [splitPendingByTyDag, List.map_nil, List.sum_nil]
      exact cntList_sum_eq_zero_of_all fun _ _ => rfl
  | array elemTy vs =>
    cases ty with
    | array ty' _ =>
      have hsub : ∀ p ∈ vs.attach,
          ((targets.map fun t => (splitPendingByTyDag t.R_reg p.1 ty').2).flatten.map
            (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
          ((splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) p.1 ty').2.map
            (AbsProjEntry.countProjBorrowRegion σ ρ)).sum := fun ⟨vᵢ, hvᵢ⟩ _ => by
        have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
        exact reorgWF_splitPendingByTyDag_targets_countProjBorrow targets vᵢ ty' hdisj σ ρ
      have heq := reorgWF_targets_sum_swap targets vs.attach
        (fun R p => (splitPendingByTyDag R p.1 ty').2) (AbsProjEntry.countProjBorrowRegion σ ρ) hsub
      simpa [splitPendingByTyDag, List.map_map, Function.comp_def] using heq
    | _ =>
      rw [reorgWF_sum_map_flatten]; simp only [splitPendingByTyDag, List.map_nil, List.sum_nil]
      exact cntList_sum_eq_zero_of_all fun _ _ => rfl
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      have hsub : ∀ p ∈ vs.attach,
          ((targets.map fun t => (splitPendingByTyDag t.R_reg p.1 ty').2).flatten.map
            (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
          ((splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) p.1 ty').2.map
            (AbsProjEntry.countProjBorrowRegion σ ρ)).sum := fun ⟨vᵢ, hvᵢ⟩ _ => by
        have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
        exact reorgWF_splitPendingByTyDag_targets_countProjBorrow targets vᵢ ty' hdisj σ ρ
      have heq := reorgWF_targets_sum_swap targets vs.attach
        (fun R p => (splitPendingByTyDag R p.1 ty').2) (AbsProjEntry.countProjBorrowRegion σ ρ) hsub
      simpa [splitPendingByTyDag, List.map_map, Function.comp_def] using heq
    | _ =>
      rw [reorgWF_sum_map_flatten]; simp only [splitPendingByTyDag, List.map_nil, List.sum_nil]
      exact cntList_sum_eq_zero_of_all fun _ _ => rfl
termination_by sizeOf v

/-- Unconditional preservation of `PartialStateWF` across `ReorgOne`. -/
theorem PartialStateWF.reorgOne {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} (hwf : PartialStateWF krate Ω)
    (hstep : ReorgOne krate opaqueAdts Ω Ω') :
    PartialStateWF krate Ω' := by
  cases hstep with
  | endMutLoan => exact hwf.endMutLoan ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  | endShrLoan => exact hwf.endShrLoan ‹_› ‹_› ‹_›
  | endShrBorHole => exact hwf.endShrBorHole ‹_› ‹_› ‹_›
  | activateResBor => exact hwf.activateResBor ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  | expandSymTuple => exact hwf.expandSymTuple ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  | expandSymBTuple => exact hwf.expandSymBTuple ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  | expandSymStruct =>
    rename_i var? _ _ h1 h2 h3 hadt _ h6 h7 h8 h9
    have hvar : ∀ vid disc, var? = some (vid, disc) → variantShapeOk krate _ vid disc _ = true :=
      fun _ _ heq => reorgWF_variantShapeOk_of_structAdtFields? (heq ▸ hadt)
    cases var? with
    | none => exact hwf.expandSymStruct_guarded h2 h3.1 h1 h6 h7 h8 hvar h9
    | some p => cases p; exact hwf.expandSymStruct_guarded h2 h3.1 h1 h6 h7 h8 hvar h9
  | expandSymBStruct =>
    rename_i var? _ _ h1 h2 h3 hadt h5 h6 h7 _ _ h10
    have hvar : ∀ vid disc, var? = some (vid, disc) → variantShapeOk krate _ vid disc _ = true :=
      fun _ _ heq => reorgWF_variantShapeOk_of_structAdtFields? (heq ▸ hadt)
    cases var? with
    | none => exact hwf.expandSymBStruct h2 h3.1 h1 h5 h6 h7 hvar h10
    | some p => cases p; exact hwf.expandSymBStruct h2 h3.1 h1 h5 h6 h7 hvar h10
  | expandSymBox => exact hwf.expandSymBox ‹_› ‹_› ‹_› ‹_› ‹_›
  | expandSymBBox => exact hwf.expandSymBBox ‹_› ‹_› ‹_› ‹_› ‹_›
  | expandSymRefMut => exact hwf.expandSymRefMut ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  | expandSymRefShr => exact hwf.expandSymRefShr ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  | splitPendingMutBorrow => exact hwf.splitPendingMutBorrow ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  | splitPendingMutBorrowMulti =>
    rename_i h17 _
    exact hwf.splitPendingMutBorrowMulti ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› fun t ht =>
      let ⟨A, hA, _⟩ := h17 t ht; ⟨A, hA⟩
  | endAbsFlat => exact hwf.endAbsFlat ‹_› ‹_› ‹_› ‹_›
  | endAbsDag => exact hwf.endAbsDag ‹_› ‹_› ‹_›

/-- Unconditional preservation of `CountingWF` across `ReorgOne`. -/
theorem CountingWF.reorgOne {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState}
    (hwf : PartialStateWF krate Ω) (hc : CountingWF ext Ω)
    (hstep : ReorgOne krate opaqueAdts Ω Ω') :
    CountingWF ext Ω' := by
  cases hstep with
  | endMutLoan => exact hc.endMutLoan_reorg ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  | endShrLoan => exact hc.endShrLoan_reorg ‹_› ‹_› ‹_› ‹_› ‹_›
  | endShrBorHole => exact hc.endShrBorHole_reorg ‹_› ‹_› ‹_›
  | activateResBor => exact hc.activateResBor_reorg ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  | expandSymTuple => exact hc.expandSymTuple ‹_› ‹_› ‹_›
  | expandSymBTuple => exact hc.expandSymBTuple_guarded ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  | expandSymStruct =>
    rename_i var? _ _ h1 h2 _ _ _ _ _ _ h9
    cases var? with
    | none => exact hc.expandSymStruct (var? := none) h2 h1 h9
    | some p => rcases p with ⟨vid, disc⟩; exact hc.expandSymStruct (var? := some (vid, disc)) h2 h1 h9
  | expandSymBStruct =>
    rename_i id rs ts cs trs var? fieldTys _ h1 h2 h3 _ h5 h6 h7 hsub halign hupd
    have hτ_sub : ∀ tᵢ ∈ fieldTys, ∀ ρ, ρ ≠ .erased → tᵢ.containsRegion ρ = true →
        (SymTy.adt id rs ts cs trs).containsRegion ρ = true := fun tᵢ htᵢ ρ hne htr =>
      (hsub tᵢ htᵢ ρ (List.contains_iff_mem.mp htr)).elim (fun h => absurd h hne) _root_.id
    cases var? with
    | none => exact hc.expandSymBStruct_guarded (var? := none) h2 h3.1 h1 h5 h6 h7 hupd hτ_sub halign
    | some p => rcases p with ⟨vid, disc⟩; exact hc.expandSymBStruct_guarded (var? := some (vid, disc)) h2 h3.1 h1 h5 h6 h7 hupd hτ_sub halign
  | expandSymBox => exact hc.expandSymBox ‹_› ‹_› ‹_›
  | expandSymBBox =>
    rename_i h1 _ _ _ _ _
    exact hc.expandSymBBox_guarded ‹_› ‹_› h1
      (by simpa [ValWF.symB_iff, SymTy.hasBorrows] using PartialStateWF_read?_loanTarget hwf h1)
      ‹_› ‹_› ‹_›
  | expandSymRefMut =>
    rename_i hinnerRegs _ _ _ _
    exact hc.expandSymRefMut_guarded ‹_› ‹_› ‹_› ‹_› fun ρ' hne htr =>
      (hinnerRegs ρ' (List.contains_iff_mem.mp htr)).elim (fun h => absurd h hne) id
  | expandSymRefShr =>
    rename_i halign _ _ _ _
    exact hc.expandSymRefShr_guarded ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› fun A hA e he hs ha =>
      (halign A hA e he hs ha).1
  | splitPendingMutBorrow =>
    rename_i hloan huniqO hbor _ _ hvalid hsplitOK hreg hupd₁ _ hupd₂ hpipe huniqP _ _
    have hvWF : ValWF krate false _ := (ValWF.borrowMut_iff _ _).mp (PartialStateWF_read?_hole hwf hbor)
    have hvWF_false := reorgWF_valWF_allowRes_false hvWF (reorgWF_canSplitPendingMut_imp hvalid).1
    exact hc.splitPendingMutBorrow_guarded hwf hloan huniqO hbor hvalid hsplitOK hupd₁ hupd₂ hpipe huniqP
      (reorgWF_splitPendingByTy_maskAndSymB _ _ _ hvWF_false hsplitOK hreg.1 hreg.2)
  | splitPendingMutBorrowMulti =>
    rename_i Ω₁ Ω₂ outerId idx h_bor ℓ ty_in v_inner targets _ hnd hdisj htargets_reg _ hloan huniqO hbor _ _ hvalid hsplitOK _ hupd₁ _ hupd₂ hpipes _
    have hmask : ∀ e ∈ (targets.map fun t => (splitPendingByTyDag t.R_reg v_inner ty_in).2).flatten,
        AbsEntryMaskWF e := by
      intro e he
      obtain ⟨l, hl, he'⟩ := List.mem_flatten.mp he
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      exact reorgWF_splitPendingByTyDag_maskWF t.R_reg v_inner ty_in (htargets_reg t ht).1 (htargets_reg t ht).2 e he'
    have hcount : ∀ σ ρ, ρ ≠ .erased →
        (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1.countSymBRegion σ ρ +
        ((targets.map fun t => (splitPendingByTyDag t.R_reg v_inner ty_in).2).flatten.map
          (AbsProjEntry.countProjBorrowRegion σ ρ)).sum =
        v_inner.countSymBRegion σ ρ := fun σ ρ hne => by
      rw [reorgWF_splitPendingByTyDag_targets_countProjBorrow targets v_inner ty_in hdisj σ ρ]
      exact reorgWF_splitPendingByTyDag_countSymB _ v_inner ty_in hsplitOK σ ρ hne
    exact hc.splitPendingMutBorrowMulti_guarded hwf hnd hdisj hloan huniqO hbor hvalid hsplitOK hupd₁ hupd₂
      (fun t ht => let ⟨A, hA, _⟩ := hpipes t ht; ⟨A, hA⟩) ⟨hmask, hcount⟩
  | endAbsFlat => exact hc.endAbsFlat ‹_› ‹_› ‹_› ‹_›
  | endAbsDag => exact hc.endAbsDag ‹_› ‹_› ‹_› ‹_›

/-- Unconditional preservation of `StateWF` across `ReorgOne`. -/
theorem StateWF.reorgOne {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hstep : ReorgOne krate opaqueAdts Ω Ω') :
    StateWF krate opaqueAdts ext Ω' :=
  ⟨hwf.partialWF.reorgOne hstep, hwf.countingWF.reorgOne hwf.partialWF hstep⟩

/-- Unconditional preservation of `StateWF` across `Reorg`. -/
theorem StateWF.reorg {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hreorg : Reorg krate opaqueAdts Ω Ω') :
    StateWF krate opaqueAdts ext Ω' := by
  induction hreorg with
  | nil _ => exact hwf
  | cons hs _ ih => exact ih (hwf.reorgOne hs)

/-- Unconditional preservation of `StateWF` across `runReorgTrace?`. -/
theorem StateWF.of_runReorgTrace? {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {trace : List ReorgStep}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hrun : runReorgTrace? krate opaqueAdts Ω trace = some Ω') :
    StateWF krate opaqueAdts ext Ω' :=
  hwf.reorg (runReorgTrace?_sound hrun)

/-- Thin compatibility witness retained for any internal `_of_guard` callers (always inhabited). -/
abbrev ReorgOneWFGuard {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} (_ : ReorgOne krate opaqueAdts Ω Ω') : Prop := True

/-- Thin compatibility witness retained for any internal `_of_guard` callers (always inhabited). -/
abbrev ReorgWFGuard {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} (_ : Reorg krate opaqueAdts Ω Ω') : Prop := True

theorem ReorgOneWFGuard.of_stateWF {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState}
    (_hwf : StateWF krate opaqueAdts ext Ω) (_hstep : ReorgOne krate opaqueAdts Ω Ω') :
    ReorgOneWFGuard _hstep := trivial

theorem PartialStateWF.reorgOne_of_guard {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} (hwf : PartialStateWF krate Ω)
    {hstep : ReorgOne krate opaqueAdts Ω Ω'} (_hg : ReorgOneWFGuard hstep) :
    PartialStateWF krate Ω' :=
  hwf.reorgOne hstep

theorem CountingWF.reorgOne_of_guard {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState}
    (hwf : PartialStateWF krate Ω) (hc : CountingWF ext Ω)
    {hstep : ReorgOne krate opaqueAdts Ω Ω'} (_hg : ReorgOneWFGuard hstep) :
    CountingWF ext Ω' :=
  hc.reorgOne hwf hstep

theorem StateWF.reorgOne_of_guard {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hstep : ReorgOne krate opaqueAdts Ω Ω') (_hg : ReorgOneWFGuard hstep) :
    StateWF krate opaqueAdts ext Ω' :=
  hwf.reorgOne hstep

theorem StateWF.reorg_of_guard {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hreorg : Reorg krate opaqueAdts Ω Ω') (_hg : ReorgWFGuard hreorg) :
    StateWF krate opaqueAdts ext Ω' :=
  hwf.reorg hreorg

theorem StateWF.of_runReorgTrace?_of_guard {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {trace : List ReorgStep}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hrun : runReorgTrace? krate opaqueAdts Ω trace = some Ω')
    (_hg : ∀ Ωa Ωb step (hs : applyReorgStep? krate opaqueAdts Ωa step = some Ωb),
      step ∈ trace → ReorgOneWFGuard (applyReorgStep?_sound hs)) :
    StateWF krate opaqueAdts ext Ω' :=
  hwf.of_runReorgTrace? hrun

private example :
    let u64 := SymTy.scalar (.Integer (.Unsigned .U64))
    let r0 := RegionVar.free 0
    let krate : Crate :=
      { crateName := "reorg_wf_canary", targets := [], typeDecls := #[], funDecls := #[],
        globalDecls := #[], traitDecls := #[], traitImpls := #[] }
    let Ω₀ : SymState :=
      ((SymState.empty.setLocal 0 (.live (.loanShr 1 (.int (.Unsigned .U64) 99))))
        |>.setLocal 1 (.live (.borrowRes 1 u64)))
        |>.setLocal 2 (.live (.symB 2 (.ref r0 u64 .Mut)))
    let Ω₃ : SymState :=
      SymState.pushAbs
        (((SymState.empty.setLocal 0 (.live (.int (.Unsigned .U64) 99)))
          |>.setLocal 1 (.live (.bot (.ref .erased u64 .Mut))))
          |>.setLocal 2 (.live (.borrowMut 1 (.sym 3 u64))))
        { id := 1, regions := [r0], parents := [],
          entries := [.projBorrows 2 (.ref r0 u64 .Mut) [r0], .loanMut 1 u64], canEnd := true }
    let trace : List ReorgStep :=
      [ .activateResBor (.localHole 0 .hole) (.localHole 1 .hole),
        .endMutLoan (.symHole (.localHole 0 .hole)) (.localHole 1 .hole),
        .expandSymRefMut (.localHole 2 .hole) ]
    runReorgTrace? krate [] Ω₀ trace = some Ω₃ := by
  cbv

end StateWFBundled

end Aeneas.Sym
