/-
  Phase-2 SplitPending Borrow-Free Extraction & TypeApp-Compatibility Unwrapping Helpers
  (`Aeneas.IrisWP.CharonStateOpsSplitPendingSupply`, Milestone `M50`).

  Companion module importing `CharonStateOpsSplitPendingRelay` & `CharonStateOpsSplitPendingSlotCoh`
  (leaving `CharonStateOpsSplitPendingHooks` under `≤ 1,100` LoC so every staged module stays
  strictly `≤ 3,450` LoC with `0` `sorry` and `0` banned tokens):
  - **Section 1**: `sp_extract_borrowMut_inner_ownPlace`, `sp_ownValLoanFrac_congr_eqUpToRegions`,
      `sp_slotCarrierBridgeRel_{box,array,slice}`, post-`#48` `sp_boxHeapPointeeRes_of_box`,
      unified `spMaybeHiOwnRel` & `sp_borrowFree_extract`, `sp_borrowFree_to_arg`,
      `sp_nestedMutCount_eq_pin_count`, `sp_unwrap_{box,refMut,refShr,structTuple,array}_compat`,
      `sp_unwrap_plain_symB_to_arg`, `sp_compat_resolve?_sized`, & `sp_isUnsizedTarget_false_of_compat`.
  - **Section 2**: Silent kernel sanity canary (`private example`).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingRelay
import Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingSlotCoh

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `detachMutBorrowHole` Extraction & `sp_splitPending_detachMutBorrowHole` -/

section SplitPendingDetachSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem sp_eq_of_hasBorrows_false_eqUpToRegions :
    ∀ {τ₁ τ₂ : SymTy}, τ₁.hasBorrows = false → τ₁.eqUpToRegions τ₂ = true → τ₁ = τ₂ := by
  have htr : ∀ (r₁ r₂ : SymTraitRef), r₁.hasBorrows = false → r₁.eqUpToRegions r₂ = true → r₁ = r₂ := by
    intro r₁; induction r₁ using SymTraitRef.ind with
    | clause cid => intro r₂ _ h; cases r₂ <;> simp [SymTraitRef.eqUpToRegions] at h ⊢; exact h
    | selfId => intro r₂ _ h; cases r₂ <;> simp [SymTraitRef.eqUpToRegions] at h ⊢
    | parentClause b pid ih | itemClause b aid pid ih =>
      intro r₂ hb h; cases r₂ <;> try (rw [SymTraitRef.eqUpToRegions.eq_def] at h; cases h)
      · rw [SymTraitRef.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        have hb' : b.hasBorrows = false := by simpa [SymTraitRef.hasBorrows] using hb
        rw [ih _ hb' h.1, h.2]
    | traitImpl id rs ts cs trs iht ihr =>
      intro r₂ hb h; cases r₂ with
      | traitImpl id₂ rs₂ ts₂ cs₂ trs₂ =>
        rw [SymTraitRef.eqUpToRegions.eq_def] at h
        simp only [Bool.and_eq_true, beq_iff_eq, List.length_eq_zero_iff] at h
        simp only [SymTraitRef.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_true', List.isEmpty_iff, List.any_eq_false, List.mem_attach, true_implies] at hb
        obtain ⟨⟨hrs, hts⟩, htrs⟩ := hb
        have hrs₂ : rs₂ = [] := by rw [← List.length_eq_zero_iff, ← h.1.1.1.2, hrs]; rfl
        have hts_eq : ts = ts₂ := by
          obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h.1.1.2
          clear h iht ihr htrs hrs₂ hrs
          induction ts generalizing ts₂ with | nil => cases ts₂ <;> simp_all | cons x xs ihx => cases ts₂ with | nil => simp at hl | cons y ys =>
            congr 1; exact sp_eq_of_hasBorrows_false_eqUpToRegions (hts ⟨x, .head _⟩) (hz (x, y) (.head _))
            exact ihx (fun z => hts ⟨z.1, .tail _ z.2⟩) (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq))
        have htrs_eq : trs = trs₂ := by
          obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp h.2
          clear h iht hts hts_eq hrs₂ hrs
          induction trs generalizing trs₂ with | nil => cases trs₂ <;> simp_all | cons x xs ihx => cases trs₂ with | nil => simp at hl | cons y ys =>
            congr 1; exact ihr x (.head _) y (htrs ⟨x, .head _⟩) (hz (x, y) (.head _))
            exact ihx (fun z hzm => ihr z (.tail _ hzm)) (fun z => htrs ⟨z.1, .tail _ z.2⟩) (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq))
        rw [h.1.1.1.1, hrs, hrs₂, hts_eq, h.1.2, htrs_eq]
      | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at h; cases h
    | builtinOrAuto tid aTys ih =>
      intro r₂ hb h; cases r₂ with
      | builtinOrAuto tid₂ aTys₂ =>
        rw [SymTraitRef.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        simp only [SymTraitRef.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb
        have ha_eq : aTys = aTys₂ := by
          obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToRegionsAssoc_iff_zip.mp h.2
          clear h ih
          induction aTys generalizing aTys₂ with | nil => cases aTys₂ <;> simp_all | cons p ps ihp => cases aTys₂ with | nil => simp at hl | cons q qs =>
            have hq := hz (p, q) (.head _); simp only [Bool.and_eq_true, beq_iff_eq] at hq
            have hteq : p.2 = q.2 := sp_eq_of_hasBorrows_false_eqUpToRegions (hb ⟨p, .head _⟩) hq.2
            exact congrArg₂ List.cons (Prod.ext hq.1 hteq) (ihp (fun z => hb ⟨z.1, .tail _ z.2⟩) (Nat.succ.inj hl) (fun x hx => hz x (.tail _ hx)))
        rw [h.1, ha_eq]
      | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at h; cases h
  intro τ₁; induction τ₁ using SymTy.ind with
  | scalar _ | rawPtr _ _ | fnDef _ _ | typeVar _ | never =>
    intro τ₂ _ h; cases τ₂ <;> first | (rw [SymTy.eqUpToRegions.eq_def] at h; try simp only [beq_iff_eq] at h; try subst h; rfl) | (rw [SymTy.eqUpToRegions.eq_def] at h; cases h)
  | ref _ _ _ => intro _ hb; simp [SymTy.hasBorrows] at hb
  | box inner ih | array inner _ ih | slice inner ih | pattern inner _ ih =>
    intro τ₂ hb h; cases τ₂ <;> try (rw [SymTy.eqUpToRegions.eq_def] at h; cases h)
    · rw [SymTy.eqUpToRegions.eq_def] at h
      have hb' : inner.hasBorrows = false := by simpa [SymTy.hasBorrows] using hb
      try (simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [ih hb' h.1, h.2]; rfl)
      try (rw [ih hb' h]; rfl)
  | fnPtr ins out ihi iho =>
    intro τ₂ hb h; cases τ₂ with | fnPtr ins₂ out₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true] at h
      simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb
      have hi_eq : ins = ins₂ := by
        obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h.1
        clear h
        induction ins generalizing ins₂ with | nil => cases ins₂ <;> simp_all | cons x xs ihx => cases ins₂ with | nil => simp at hl | cons y ys =>
          congr 1; exact ihi x (.head _) y (hb.1 ⟨x, .head _⟩) (hz (x, y) (.head _))
          exact ihx (fun z hzm => ihi z (.tail _ hzm)) (fun z => hb.1 ⟨z.1, .tail _ z.2⟩) (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq))
      rw [hi_eq, iho out₂ hb.2 h.2]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
  | tuple elems ih =>
    intro τ₂ hb h; cases τ₂ with | tuple elems₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h
      simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb
      obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h
      clear h
      have hel_eq : elems = elems₂ := by
        induction elems generalizing elems₂ with | nil => cases elems₂ <;> simp_all | cons x xs ihx => cases elems₂ with | nil => simp at hl | cons y ys =>
          congr 1; exact ih x (.head _) y (hb ⟨x, .head _⟩) (hz (x, y) (.head _))
          exact ihx (fun z hzm => ih z (.tail _ hzm)) (fun z => hb ⟨z.1, .tail _ z.2⟩) (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq))
      rw [hel_eq]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
  | adt id rs ts cs trs iht =>
    intro τ₂ hb h; cases τ₂ with | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_true', List.isEmpty_iff, List.any_eq_false, List.mem_attach, true_implies] at hb
      obtain ⟨⟨hrs, hts⟩, htrs⟩ := hb
      have hrs₂ : rs₂ = [] := by rw [← List.length_eq_zero_iff, ← h.1.1.1.2, hrs]
      have hts_eq : ts = ts₂ := by
        obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h.1.1.2
        clear h htrs hrs₂ hrs
        induction ts generalizing ts₂ with | nil => cases ts₂ <;> simp_all | cons x xs ihx => cases ts₂ with | nil => simp at hl | cons y ys =>
          congr 1; exact iht x (.head _) y (hts ⟨x, .head _⟩) (hz (x, y) (.head _))
          exact ihx (fun z hzm => iht z (.tail _ hzm)) (fun z => hts ⟨z.1, .tail _ z.2⟩) (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq))
      have htrs_eq : trs = trs₂ := by
        obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp h.2
        clear h iht hts hts_eq hrs₂ hrs
        induction trs generalizing trs₂ with | nil => cases trs₂ <;> simp_all | cons x xs ihx => cases trs₂ with | nil => simp at hl | cons y ys =>
          congr 1; exact htr x y (htrs ⟨x, .head _⟩) (hz (x, y) (.head _))
          exact ihx (fun z => htrs ⟨z.1, .tail _ z.2⟩) (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq))
      rw [h.1.1.1.1, hrs, hrs₂, hts_eq, h.1.2, htrs_eq]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
  | traitType tr aid =>
    intro τ₂ hb h; cases τ₂ with | traitType tr₂ aid₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [htr tr tr₂ hb h.1, h.2]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
termination_by τ₁ => sizeOf τ₁

private theorem sp_eqUpToRegions_refl_loc : ∀ (τ : SymTy), τ.eqUpToRegions τ = true := by
  have htr : ∀ (r : SymTraitRef), r.eqUpToRegions r = true := by
    intro r; induction r using SymTraitRef.ind with
    | clause _ | selfId => simp [SymTraitRef.eqUpToRegions]
    | parentClause b _ ih | itemClause b _ _ ih => rw [SymTraitRef.eqUpToRegions.eq_def]; simp [ih]
    | traitImpl _ _ _ _ _ iht ihr =>
      rw [SymTraitRef.eqUpToRegions.eq_def]; simp only [Bool.and_eq_true, beq_self_eq_true, true_and]
      exact ⟨SymTy.eqUpToRegionsList_iff_zip.mpr ⟨rfl, fun ⟨x, y⟩ hm => by obtain rfl := List.eq_of_mem_zip_self hm; exact sp_eqUpToRegions_refl_loc x⟩,
        SymTraitRef.eqUpToRegionsList_iff_zip.mpr ⟨rfl, fun ⟨x, y⟩ hm => by obtain rfl := List.eq_of_mem_zip_self hm; exact ihr x (List.of_mem_zip hm).1⟩⟩
    | builtinOrAuto _ _ _ =>
      rw [SymTraitRef.eqUpToRegions.eq_def]; simp only [Bool.and_eq_true, beq_self_eq_true, true_and]
      exact SymTraitRef.eqUpToRegionsAssoc_iff_zip.mpr ⟨rfl, fun ⟨p, _⟩ hm => by obtain rfl := List.eq_of_mem_zip_self hm; simp [sp_eqUpToRegions_refl_loc p.2]⟩
  intro τ; induction τ using SymTy.ind with
  | scalar _ | rawPtr _ _ | fnDef _ _ | typeVar _ | never => simp [SymTy.eqUpToRegions]
  | box _ ih | array _ _ ih | slice _ ih | pattern _ _ ih | ref _ _ _ ih => rw [SymTy.eqUpToRegions.eq_def]; simp [ih]
  | fnPtr _ _ ihi iho =>
    rw [SymTy.eqUpToRegions.eq_def]; simp only [Bool.and_eq_true]
    exact ⟨SymTy.eqUpToRegionsList_iff_zip.mpr ⟨rfl, fun ⟨x, _⟩ hm => by obtain rfl := List.eq_of_mem_zip_self hm; exact ihi x (List.of_mem_zip hm).1⟩, iho⟩
  | tuple _ ih =>
    rw [SymTy.eqUpToRegions.eq_def]
    exact SymTy.eqUpToRegionsList_iff_zip.mpr ⟨rfl, fun ⟨x, _⟩ hm => by obtain rfl := List.eq_of_mem_zip_self hm; exact ih x (List.of_mem_zip hm).1⟩
  | adt _ _ _ _ _ iht =>
    rw [SymTy.eqUpToRegions.eq_def]; simp only [Bool.and_eq_true, beq_self_eq_true, true_and]
    exact ⟨SymTy.eqUpToRegionsList_iff_zip.mpr ⟨rfl, fun ⟨x, _⟩ hm => by obtain rfl := List.eq_of_mem_zip_self hm; exact iht x (List.of_mem_zip hm).1⟩,
      SymTraitRef.eqUpToRegionsList_iff_zip.mpr ⟨rfl, fun ⟨x, _⟩ hm => by obtain rfl := List.eq_of_mem_zip_self hm; exact htr x⟩⟩
  | traitType tr _ => rw [SymTy.eqUpToRegions.eq_def]; simp [htr tr]

private theorem sp_substGenerics_eqUpToRegions {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {trs₁ trs₂ : List SymTraitRef}
    (hts : ts₁.eqUpToRegionsList ts₂ = true) (htrs : trs₁.eqUpToRegionsList trs₂ = true) :
    ∀ (τ : SymTy), (SymTy.substGenerics rs₁ ts₁ trs₁ τ).eqUpToRegions (SymTy.substGenerics rs₂ ts₂ trs₂ τ) = true := by
  have htr : ∀ (tr : SymTraitRef), (SymTraitRef.substGenerics rs₁ ts₁ trs₁ tr).eqUpToRegions (SymTraitRef.substGenerics rs₂ ts₂ trs₂ tr) = true := by
    intro tr; induction tr using SymTraitRef.ind with
    | clause cid =>
      simp only [SymTraitRef.substGenerics]
      obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp htrs
      by_cases hlt : cid < trs₁.length
      · have h1 := List.getElem?_eq_getElem hlt; have h2 := List.getElem?_eq_getElem (hl ▸ hlt)
        simp only [h1, h2]
        exact hz (trs₁[cid], trs₂[cid]) (by rw [List.mem_iff_getElem]; exact ⟨cid, by simp [hl, hlt], by simp⟩)
      · have h1 : trs₁[cid]? = none := List.getElem?_eq_none (by omega)
        have h2 : trs₂[cid]? = none := List.getElem?_eq_none (by omega)
        simp [h1, h2, SymTraitRef.eqUpToRegions]
    | selfId => rw [SymTraitRef.substGenerics.eq_def, SymTraitRef.substGenerics.eq_def, SymTraitRef.eqUpToRegions.eq_def]
    | parentClause b pid ih | itemClause b _ pid ih => rw [SymTraitRef.substGenerics.eq_def, SymTraitRef.substGenerics.eq_def, SymTraitRef.eqUpToRegions.eq_def]; simp [ih]
    | traitImpl id rs' ts' cs' trs' iht ihr =>
      rw [SymTraitRef.substGenerics.eq_def, SymTraitRef.substGenerics.eq_def, SymTraitRef.eqUpToRegions.eq_def]; dsimp only
      simp only [Bool.and_eq_true, beq_self_eq_true, true_and, List.length_map]
      refine ⟨⟨⟨rfl, ?_⟩, rfl⟩, ?_⟩
      · refine SymTy.eqUpToRegionsList_iff_zip.mpr ⟨by simp, fun ⟨x, y⟩ hm => ?_⟩
        obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hm; simp only [List.length_zip, List.length_map, List.length_attach, min_self] at hk
        have hp := List.getElem_zip (l₁ := ts'.attach.map fun p => SymTy.substGenerics rs₁ ts₁ trs₁ p.1) (l₂ := ts'.attach.map fun p => SymTy.substGenerics rs₂ ts₂ trs₂ p.1) (by simpa using hk)
        rw [heq] at hp; injection hp with hx hy; subst hx hy; simp only [List.getElem_map, List.getElem_attach]
        exact sp_substGenerics_eqUpToRegions hts htrs ts'[k]
      · refine SymTraitRef.eqUpToRegionsList_iff_zip.mpr ⟨by simp, fun ⟨x, y⟩ hm => ?_⟩
        obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hm; simp only [List.length_zip, List.length_map, List.length_attach, min_self] at hk
        have hp := List.getElem_zip (l₁ := trs'.attach.map fun p => SymTraitRef.substGenerics rs₁ ts₁ trs₁ p.1) (l₂ := trs'.attach.map fun p => SymTraitRef.substGenerics rs₂ ts₂ trs₂ p.1) (by simpa using hk)
        rw [heq] at hp; injection hp with hx hy; subst hx hy; simp only [List.getElem_map, List.getElem_attach]
        exact ihr trs'[k] (List.getElem_mem hk)
    | builtinOrAuto tid aTys _ =>
      rw [SymTraitRef.substGenerics.eq_def, SymTraitRef.substGenerics.eq_def, SymTraitRef.eqUpToRegions.eq_def]; dsimp only
      simp only [Bool.and_eq_true, beq_self_eq_true, true_and]
      refine SymTraitRef.eqUpToRegionsAssoc_iff_zip.mpr ⟨by simp, fun ⟨p, q⟩ hm => ?_⟩
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hm; simp only [List.length_zip, List.length_map, List.length_attach, min_self] at hk
      have hp := List.getElem_zip (l₁ := aTys.attach.map fun x => (x.1.1, SymTy.substGenerics rs₁ ts₁ trs₁ x.1.2)) (l₂ := aTys.attach.map fun x => (x.1.1, SymTy.substGenerics rs₂ ts₂ trs₂ x.1.2)) (by simpa using hk)
      rw [heq] at hp; injection hp with hx hy; subst hx hy; simp only [List.getElem_map, List.getElem_attach, beq_self_eq_true, Bool.true_and]
      exact sp_substGenerics_eqUpToRegions hts htrs aTys[k].2
  intro τ; induction τ using SymTy.ind with
  | scalar _ | never => rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def]; exact sp_eqUpToRegions_refl_loc _
  | fnDef _ _ => rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def, SymTy.eqUpToRegions.eq_def]; simp
  | typeVar vid =>
    simp only [SymTy.substGenerics]
    obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp hts
    by_cases hlt : vid < ts₁.length
    · have h1 := List.getElem?_eq_getElem hlt; have h2 := List.getElem?_eq_getElem (hl ▸ hlt)
      simp only [h1, h2]
      exact hz (ts₁[vid], ts₂[vid]) (by rw [List.mem_iff_getElem]; exact ⟨vid, by simp [hl, hlt], by simp⟩)
    · have h1 : ts₁[vid]? = none := List.getElem?_eq_none (by omega)
      have h2 : ts₂[vid]? = none := List.getElem?_eq_none (by omega)
      simp [h1, h2, SymTy.eqUpToRegions]
  | box _ ih | array _ _ ih | slice _ ih | pattern _ _ ih | ref _ _ _ ih =>
    rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def, SymTy.eqUpToRegions.eq_def]; simp [ih]
  | rawPtr _ _ => rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def]; exact sp_eqUpToRegions_refl_loc _
  | traitType tr _ => rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def, SymTy.eqUpToRegions.eq_def]; simp [htr tr]
  | tuple elems ih =>
    rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def, SymTy.eqUpToRegions.eq_def]; dsimp only
    refine SymTy.eqUpToRegionsList_iff_zip.mpr ⟨by simp, fun ⟨x, y⟩ hm => ?_⟩
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hm; simp only [List.length_zip, List.length_map, List.length_attach, min_self] at hk
    have hp := List.getElem_zip (l₁ := elems.attach.map fun p => SymTy.substGenerics rs₁ ts₁ trs₁ p.1) (l₂ := elems.attach.map fun p => SymTy.substGenerics rs₂ ts₂ trs₂ p.1) (by simpa using hk)
    rw [heq] at hp; injection hp with hx hy; subst hx hy; simp only [List.getElem_map, List.getElem_attach]
    exact ih elems[k] (List.getElem_mem hk)
  | fnPtr ins out ihi iho =>
    rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def, SymTy.eqUpToRegions.eq_def]; dsimp only
    simp only [Bool.and_eq_true]; refine ⟨SymTy.eqUpToRegionsList_iff_zip.mpr ⟨by simp, fun ⟨x, y⟩ hm => ?_⟩, iho⟩
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hm; simp only [List.length_zip, List.length_map, List.length_attach, min_self] at hk
    have hp := List.getElem_zip (l₁ := ins.attach.map fun p => SymTy.substGenerics rs₁ ts₁ trs₁ p.1) (l₂ := ins.attach.map fun p => SymTy.substGenerics rs₂ ts₂ trs₂ p.1) (by simpa using hk)
    rw [heq] at hp; injection hp with hx hy; subst hx hy; simp only [List.getElem_map, List.getElem_attach]
    exact ihi ins[k] (List.getElem_mem hk)
  | adt id rs' ts' cs' trs' iht =>
    rw [SymTy.substGenerics.eq_def, SymTy.substGenerics.eq_def, SymTy.eqUpToRegions.eq_def]; dsimp only
    simp only [Bool.and_eq_true, beq_self_eq_true, true_and, List.length_map]
    refine ⟨⟨⟨rfl, ?_⟩, rfl⟩, ?_⟩
    · refine SymTy.eqUpToRegionsList_iff_zip.mpr ⟨by simp, fun ⟨x, y⟩ hm => ?_⟩
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hm; simp only [List.length_zip, List.length_map, List.length_attach, min_self] at hk
      have hp := List.getElem_zip (l₁ := ts'.attach.map fun p => SymTy.substGenerics rs₁ ts₁ trs₁ p.1) (l₂ := ts'.attach.map fun p => SymTy.substGenerics rs₂ ts₂ trs₂ p.1) (by simpa using hk)
      rw [heq] at hp; injection hp with hx hy; subst hx hy; simp only [List.getElem_map, List.getElem_attach]
      exact iht ts'[k] (List.getElem_mem hk)
    · refine SymTraitRef.eqUpToRegionsList_iff_zip.mpr ⟨by simp, fun ⟨x, y⟩ hm => ?_⟩
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hm; simp only [List.length_zip, List.length_map, List.length_attach, min_self] at hk
      have hp := List.getElem_zip (l₁ := trs'.attach.map fun p => SymTraitRef.substGenerics rs₁ ts₁ trs₁ p.1) (l₂ := trs'.attach.map fun p => SymTraitRef.substGenerics rs₂ ts₂ trs₂ p.1) (by simpa using hk)
      rw [heq] at hp; injection hp with hx hy; subst hx hy; simp only [List.getElem_map, List.getElem_attach]
      exact htr trs'[k]
termination_by τ => sizeOf τ

theorem sp_structFieldSymTys?_eqUpToRegions (krate : Crate) (id : TypeDeclId)
    {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {cs : List Int} {trs₁ trs₂ : List SymTraitRef} {fTys₂ : List SymTy}
    (hts : ts₁.eqUpToRegionsList ts₂ = true) (htrs : trs₁.eqUpToRegionsList trs₂ = true)
    (h2 : structFieldSymTys? krate id rs₂ ts₂ cs trs₂ = some fTys₂) :
    ∃ fTys₁, structFieldSymTys? krate id rs₁ ts₁ cs trs₁ = some fTys₁ ∧
      fTys₁.length = fTys₂.length ∧ ∀ p ∈ fTys₁.zip fTys₂, p.1.eqUpToRegions p.2 = true := by
  unfold structFieldSymTys? at h2 ⊢
  cases htd : (krate.typeDecls[id]?).join with | none => simp [htd] at h2 | some td =>
    rw [htd] at h2; dsimp only at h2 ⊢
    cases huc : td.isUnsafeCell || td.isUnsafePinned with | true => simp [huc] at h2 | false =>
      rw [huc] at h2; dsimp only at h2 ⊢; cases hk : td.kind with | Struct fields =>
        rw [hk] at h2; dsimp only at h2 ⊢
        cases hraw : SymTy.ofLLBCTyList? krate 16 (fields.map fun f => substLLBCConstsSym cs f.ty) 0 with
        | none => simp [hraw] at h2 | some rawTys =>
          rw [hraw] at h2; injection h2 with h2'; subst h2'
          refine ⟨rawTys.map (SymTy.substGenerics rs₁ ts₁ trs₁), rfl, by simp, fun ⟨x, y⟩ hm => ?_⟩
          obtain ⟨k, hk', heq⟩ := List.mem_iff_getElem.mp hm; simp only [List.length_zip, List.length_map, min_self] at hk'
          have hp := List.getElem_zip (l₁ := rawTys.map (SymTy.substGenerics rs₁ ts₁ trs₁)) (l₂ := rawTys.map (SymTy.substGenerics rs₂ ts₂ trs₂)) (by simpa using hk')
          rw [heq] at hp; injection hp with hx hy; subst hx hy; simp only [List.getElem_map]
          exact sp_substGenerics_eqUpToRegions hts htrs rawTys[k]
      | _ => simp [hk] at h2

theorem sp_enumVariantFieldSymTys?_eqUpToRegions (krate : Crate) (id : TypeDeclId) (vid : VariantId) (disc : Int)
    {rs₁ rs₂ : List RegionVar} {ts₁ ts₂ : List SymTy} {cs : List Int} {trs₁ trs₂ : List SymTraitRef} {vTys₂ : List SymTy}
    (hts : ts₁.eqUpToRegionsList ts₂ = true) (htrs : trs₁.eqUpToRegionsList trs₂ = true)
    (h2 : enumVariantFieldSymTys? krate id vid disc rs₂ ts₂ cs trs₂ = some vTys₂) :
    ∃ vTys₁, enumVariantFieldSymTys? krate id vid disc rs₁ ts₁ cs trs₁ = some vTys₁ ∧
      vTys₁.length = vTys₂.length ∧ ∀ p ∈ vTys₁.zip vTys₂, p.1.eqUpToRegions p.2 = true := by
  unfold enumVariantFieldSymTys? at h2 ⊢
  cases htd : (krate.typeDecls[id]?).join with | none => simp [htd] at h2 | some td =>
    rw [htd] at h2; dsimp only at h2 ⊢
    cases huc : td.isUnsafeCell || td.isUnsafePinned with | true => simp [huc] at h2 | false =>
      rw [huc] at h2; dsimp only at h2 ⊢; cases hk : td.kind with | Enum variants =>
        rw [hk] at h2; dsimp only at h2 ⊢; cases hv : variants[vid]? with | none => simp [hv] at h2 | some vd =>
          rw [hv] at h2; dsimp only at h2 ⊢; split at h2
          · cases hraw : SymTy.ofLLBCTyList? krate 16 (vd.fields.map fun f => substLLBCConstsSym cs f.ty) 0 with
            | none => simp [hraw] at h2 | some rawTys =>
              rw [hraw] at h2; injection h2 with h2'; subst h2'
              refine ⟨rawTys.map (SymTy.substGenerics rs₁ ts₁ trs₁), rfl, by simp, fun ⟨x, y⟩ hm => ?_⟩
              obtain ⟨k, hk', heq⟩ := List.mem_iff_getElem.mp hm; simp only [List.length_zip, List.length_map, min_self] at hk'
              have hp := List.getElem_zip (l₁ := rawTys.map (SymTy.substGenerics rs₁ ts₁ trs₁)) (l₂ := rawTys.map (SymTy.substGenerics rs₂ ts₂ trs₂)) (by simpa using hk')
              rw [heq] at hp; injection hp with hx hy; subst hx hy; simp only [List.getElem_map]
              exact sp_substGenerics_eqUpToRegions hts htrs rawTys[k]
          · cases h2
      | _ => simp [hk] at h2

theorem sp_typedValShrTokBag_of_isPlain
    (krate : Crate) (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (R : List RegionVar) :
    ∀ (v : SymVal) (F : BorShrFracMap) (τ : SymTy),
      v.isPlain = true → iprop(emp) ⊢@{IProp GF} typedValShrTokBag krate L S γt R F v τ := by
  have hlist : ∀ (gs : List SymVal) (k : Nat) (F : BorShrFracMap) (τs : List SymTy),
      (∀ g ∈ gs, ∀ F' t', g.isPlain = true → iprop(emp) ⊢@{IProp GF} typedValShrTokBag krate L S γt R F' g t') →
      (∀ g ∈ gs, g.isPlain = true) →
      iprop(emp) ⊢@{IProp GF} typedValShrTokBagList krate L S γt R F k gs τs := by
    intro gs; induction gs with
    | nil => intro k F τs _ _; cases τs <;> (rw [typedValShrTokBagList.eq_def]; exact .rfl)
    | cons g gs ih =>
      intro k F τs hih hp; cases τs with | nil => rw [typedValShrTokBagList.eq_def]; exact .rfl | cons t ts =>
        rw [typedValShrTokBagList.eq_def]; iintro Hemp
        isplitl [Hemp]; · exact (hih g (.head _) (F.atIdx k) t (hp g (.head _))) $$ Hemp
        · exact (ih (k + 1) F ts (fun z hz => hih z (.tail _ hz)) (fun z hz => hp z (.tail _ hz))) $$ (by itrivial)
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => intro F τ _; rw [typedValShrTokBag.eq_def]; exact .rfl
  | box inner ih =>
    intro F τ hp; rw [typedValShrTokBag.eq_def]
    cases ovsStripPatterns τ with | box it => exact ih F.atInner it (by simpa [SymVal.isPlain] using hp) | _ => exact .rfl
  | tuple fs ih =>
    intro F τ hp
    have hp' : ∀ f ∈ fs, f.isPlain = true := fun f hf => by
      simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp; exact hp ⟨f, hf⟩
    rw [typedValShrTokBag.eq_def]
    cases ovsStripPatterns τ with
    | tuple τs => exact hlist fs 0 F τs (fun f hf F' t' => ih f hf F' t') hp'
    | adt id rs ts cs trs =>
      cases structFieldSymTys? krate id rs ts cs trs with | none => exact .rfl | some fTys =>
        exact hlist fs 0 F fTys (fun f hf F' t' => ih f hf F' t') hp'
    | _ => exact .rfl
  | variant tyId vid disc fs ih =>
    intro F τ hp
    have hp' : ∀ f ∈ fs, f.isPlain = true := fun f hf => by
      simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp; exact hp ⟨f, hf⟩
    rw [typedValShrTokBag.eq_def]
    cases ovsStripPatterns τ with
    | adt tyId' rs ts cs trs =>
      split; · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with | none => exact .rfl | some vTys =>
        exact hlist fs 0 F vTys (fun f hf F' t' => ih f hf F' t') hp'
      · exact .rfl
    | _ => exact .rfl
  | array _ es ih =>
    intro F τ hp
    have hp' : ∀ f ∈ es, f.isPlain = true := fun f hf => by
      simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp; exact hp ⟨f, hf⟩
    rw [typedValShrTokBag.eq_def]
    cases ovsStripPatterns τ with | array el _ => exact hlist es 0 F _ (fun f hf F' t' => ih f hf F' t') hp' | _ => exact .rfl
  | slice _ es ih =>
    intro F τ hp
    have hp' : ∀ f ∈ es, f.isPlain = true := fun f hf => by
      simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp; exact hp ⟨f, hf⟩
    rw [typedValShrTokBag.eq_def]
    cases ovsStripPatterns τ with | slice el | array el _ => exact hlist es 0 F _ (fun f hf F' t' => ih f hf F' t') hp' | _ => exact .rfl
  | _ => intro _ _ hp; simp [SymVal.isPlain] at hp

private theorem sp_ownValLoanFracFalse_to_typedValShrTokBag_sub
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ₁ τ₂ : SymTy) (vl : LLBCVal),
      τ₁.eqUpToRegions τ₂ = true → SpSymBSubOk env v τ₂ →
      ownValLoanFracCore env L Γ Γ_symB S γt false F v τ₁ vl ⊢@{IProp GF}
        typedValShrTokBag env.krate L S γt R F v τ₂
  | F, v, τ₁, .pattern b₂ _, vl, heq, hsub => by
    cases τ₁ with | pattern b₁ _ =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true] at heq
      rw [SpSymBSubOk.eq_def] at hsub
      by_cases hst : ∃ σ t, v = .sym σ t
      · rcases hst with ⟨_, _, rfl⟩; rw [typedValShrTokBag.eq_def]; iintro _; itrivial
      · have hfr : ownValLoanFracCore env L Γ Γ_symB S γt false F v (.pattern b₁ _) vl =
            ownValLoanFracCore env L Γ Γ_symB S γt false F v b₁ vl := by
          cases v with
          | bot _ | loanMut _ _ | ignored _ | symB _ _ | loanShr _ _ => rw [SpSymBSubOk.eq_def] at hsub; exact False.elim hsub.2
          | sym _ _ => exact absurd ⟨_, _, rfl⟩ hst
          | _ => rw [ownValLoanFracCore.eq_def]
        rw [hfr, typedValShrTokBag.eq_def]; dsimp only
        have hst' : typedValShrTokBag env.krate L S γt R F v (ovsStripPatterns (.pattern b₂ _)) =
            typedValShrTokBag env.krate L S γt R F v b₂ := by
          cases v <;> try (rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]; rfl)
          · rw [SpSymBSubOk.eq_def] at hsub; exact False.elim hsub.2
        rw [← typedValShrTokBag.eq_def]; rw [ovsStripPatterns]
        have heq_b : b₁.eqUpToRegions b₂ = true := heq.1
        have hrec := sp_ownValLoanFracFalse_to_typedValShrTokBag_sub env L Γ Γ_symB S γt R F v b₁ b₂ vl heq_b hsub.2
        cases v <;> try exact hrec
        all_goals rw [typedValShrTokBag.eq_def] at hrec ⊢; simp only [ovsStripPatterns] at hrec ⊢; exact hrec
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | _, .symB _ _, _, _, _, _, _ => by rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | _, .borrowMut _ _, _, _, _, _, _ => by rw [typedValShrTokBag.eq_def]; iintro _; itrivial
  | _, .bool _, _, _, _, _, _ | _, .int _ _, _, _, _, _, _ | _, .char _, _, _, _, _, _
  | _, .fnDef _, _, _, _, _, _ | _, .never, _, _, _, _, _ | _, .sym _ _, _, _, _, _, _ => by
    rw [typedValShrTokBag.eq_def]; iintro _; itrivial
  | F, .borrowShr ℓ tb, τ₁, .ref ρ₂ i₂ .Shared, vl, heq, _ => by
    cases τ₁ with | ref ρ₁ i₁ kd₁ => cases kd₁ with | Mut => rw [SymTy.eqUpToRegions.eq_def] at heq; simp at heq | Shared =>
      rw [typedValShrTokBag.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]
      by_cases hc : R.contains ρ₂ = true
      · simp only [hc, ↓reduceIte]; rw [ownValLoanFracCore.eq_def]; dsimp only
        cases hS : S.get? (L ℓ) with | none => exact .rfl | some _ =>
          split
          · iintro ⟨%_, %q, %⟨_, hq⟩, _, _, Htok⟩; rw [hq]; iexact Htok
          · iintro ⟨%q, %⟨_, hq⟩, Htok⟩; rw [hq]; iexact Htok
      · simp only [hc, ↓reduceIte]; iintro _; itrivial
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | F, .box inner, τ₁, .box i₂, vl, heq, hsub => by
    cases τ₁ with | box i₁ => cases vl with | box _ iv =>
      rw [ownValLoanFracCore.eq_def, typedValShrTokBag.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]
      rw [SymTy.eqUpToRegions.eq_def] at heq; rw [SpSymBSubOk.eq_def] at hsub
      exact sp_ownValLoanFracFalse_to_typedValShrTokBag_sub env L Γ Γ_symB S γt R F.atInner inner i₁ i₂ iv heq hsub.2
    | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | F, .tuple fs, τ₁, .tuple ts₂, vl, heq, hsub => by
    cases τ₁ with | tuple ts₁ => cases vl with | tuple vls =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; obtain ⟨hlen_t, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp (by simpa using heq)
      rw [SpSymBSubOk.eq_def] at hsub
      have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (us₁ us₂ : List SymTy) (vs_l : List LLBCVal),
          us₁.length = us₂.length → (∀ p ∈ us₁.zip us₂, p.1.eqUpToRegions p.2 = true) →
          gs.length = us₂.length → SpSymBSubOkList env gs us₂ →
          (∀ g ∈ gs, ∀ F'' u₁ u₂ v', u₁.eqUpToRegions u₂ = true → SpSymBSubOk env g u₂ →
            ownValLoanFracCore env L Γ Γ_symB S γt false F'' g u₁ v' ⊢@{IProp GF} typedValShrTokBag env.krate L S γt R F'' g u₂) →
          ownValLoanFracListCore env L Γ Γ_symB S γt false F' k gs us₁ vs_l ⊢@{IProp GF} typedValShrTokBagList env.krate L S γt R F' k gs us₂ := by
        intro F' k gs; induction gs generalizing k with
        | nil => intro us₁ us₂ vs_l _ _ hgl _ _; cases us₁ <;> cases us₂ <;> cases vs_l <;> try (rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf)
          · rw [typedValShrTokBagList.eq_def]; exact .rfl
        | cons g gs ihg =>
          intro us₁ us₂ vs_l hl hzu hgl hs_l hih; cases us₁ with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | cons u₁ us₁ =>
            cases us₂ with | nil => simp at hgl | cons u₂ us₂ => cases vs_l with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | cons vl' vls' =>
              rw [SpSymBSubOkList.eq_def] at hs_l; rw [ownValLoanFracListCore.eq_def, typedValShrTokBagList.eq_def]
              exact BI.sep_mono (hih g (.head _) (F'.atIdx k) u₁ u₂ vl' (hzu _ (.head _)) hs_l.1)
                (ihg (k + 1) us₁ us₂ vls' (Nat.succ.inj hl) (fun q hq => hzu q (.tail _ hq)) (Nat.succ.inj hgl) hs_l.2 (fun z hzm => hih z (.tail _ hzm)))
      rw [ownValLoanFracCore.eq_def, typedValShrTokBag.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]
      split
      · exact hlist F 0 fs ts₁ ts₂ vls hlen_t hz hsub.2.1 hsub.2.2 fun g _ F'' u₁ u₂ v' => sp_ownValLoanFracFalse_to_typedValShrTokBag_sub env L Γ Γ_symB S γt R F'' g u₁ u₂ v'
      · iintro %hf; exact False.elim hf
    | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | F, .tuple fs, τ₁, .adt id₂ rs₂ ts₂ cs₂ trs₂, vl, heq, hsub => by
    cases τ₁ with | adt id₁ rs₁ ts₁ cs₁ trs₁ => cases vl with | tuple vls =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨⟨⟨rfl, _⟩, hts⟩, rfl⟩, htrs⟩
      rw [SpSymBSubOk.eq_def] at hsub; rcases hsub with ⟨_, fTys₂, hf₂, hlen₂, hsub_l⟩
      obtain ⟨fTys₁, hf₁, hlen_f, hz⟩ := sp_structFieldSymTys?_eqUpToRegions env.krate id₂ hts htrs hf₂
      have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (us₁ us₂ : List SymTy) (vs_l : List LLBCVal),
          us₁.length = us₂.length → (∀ p ∈ us₁.zip us₂, p.1.eqUpToRegions p.2 = true) →
          gs.length = us₂.length → SpSymBSubOkList env gs us₂ →
          (∀ g ∈ gs, ∀ F'' u₁ u₂ v', u₁.eqUpToRegions u₂ = true → SpSymBSubOk env g u₂ →
            ownValLoanFracCore env L Γ Γ_symB S γt false F'' g u₁ v' ⊢@{IProp GF} typedValShrTokBag env.krate L S γt R F'' g u₂) →
          ownValLoanFracListCore env L Γ Γ_symB S γt false F' k gs us₁ vs_l ⊢@{IProp GF} typedValShrTokBagList env.krate L S γt R F' k gs us₂ := by
        intro F' k gs; induction gs generalizing k with
        | nil => intro us₁ us₂ vs_l _ _ hgl _ _; cases us₁ <;> cases us₂ <;> cases vs_l <;> try (rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf)
          · rw [typedValShrTokBagList.eq_def]; exact .rfl
        | cons g gs ihg =>
          intro us₁ us₂ vs_l hl hzu hgl hs_l hih; cases us₁ with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | cons u₁ us₁ =>
            cases us₂ with | nil => simp at hgl | cons u₂ us₂ => cases vs_l with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | cons vl' vls' =>
              rw [SpSymBSubOkList.eq_def] at hs_l; rw [ownValLoanFracListCore.eq_def, typedValShrTokBagList.eq_def]
              exact BI.sep_mono (hih g (.head _) (F'.atIdx k) u₁ u₂ vl' (hzu _ (.head _)) hs_l.1)
                (ihg (k + 1) us₁ us₂ vls' (Nat.succ.inj hl) (fun q hq => hzu q (.tail _ hq)) (Nat.succ.inj hgl) hs_l.2 (fun z hzm => hih z (.tail _ hzm)))
      rw [ownValLoanFracCore.eq_def, typedValShrTokBag.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]
      rw [hf₁, hf₂]; dsimp only; split
      · exact hlist F 0 fs fTys₁ fTys₂ vls hlen_f hz hlen₂ hsub_l fun g _ F'' u₁ u₂ v' => sp_ownValLoanFracFalse_to_typedValShrTokBag_sub env L Γ Γ_symB S γt R F'' g u₁ u₂ v'
      · iintro %hf; exact False.elim hf
    | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | F, .variant tyId vid disc fs, τ₁, .adt tyId₂ rs₂ ts₂ cs₂ trs₂, vl, heq, hsub => by
    cases τ₁ with | adt tyId₁ rs₁ ts₁ cs₁ trs₁ => cases vl with | variant d' vls =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨⟨⟨rfl, _⟩, hts⟩, rfl⟩, htrs⟩
      rw [SpSymBSubOk.eq_def] at hsub; rcases hsub with ⟨_, rfl, vTys₂, hv₂, hlen₂, hsub_l⟩
      obtain ⟨vTys₁, hv₁, hlen_v, hz⟩ := sp_enumVariantFieldSymTys?_eqUpToRegions env.krate tyId vid disc hts htrs hv₂
      have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (us₁ us₂ : List SymTy) (vs_l : List LLBCVal),
          us₁.length = us₂.length → (∀ p ∈ us₁.zip us₂, p.1.eqUpToRegions p.2 = true) →
          gs.length = us₂.length → SpSymBSubOkList env gs us₂ →
          (∀ g ∈ gs, ∀ F'' u₁ u₂ v', u₁.eqUpToRegions u₂ = true → SpSymBSubOk env g u₂ →
            ownValLoanFracCore env L Γ Γ_symB S γt false F'' g u₁ v' ⊢@{IProp GF} typedValShrTokBag env.krate L S γt R F'' g u₂) →
          ownValLoanFracListCore env L Γ Γ_symB S γt false F' k gs us₁ vs_l ⊢@{IProp GF} typedValShrTokBagList env.krate L S γt R F' k gs us₂ := by
        intro F' k gs; induction gs generalizing k with
        | nil => intro us₁ us₂ vs_l _ _ hgl _ _; cases us₁ <;> cases us₂ <;> cases vs_l <;> try (rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf)
          · rw [typedValShrTokBagList.eq_def]; exact .rfl
        | cons g gs ihg =>
          intro us₁ us₂ vs_l hl hzu hgl hs_l hih; cases us₁ with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | cons u₁ us₁ =>
            cases us₂ with | nil => simp at hgl | cons u₂ us₂ => cases vs_l with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | cons vl' vls' =>
              rw [SpSymBSubOkList.eq_def] at hs_l; rw [ownValLoanFracListCore.eq_def, typedValShrTokBagList.eq_def]
              exact BI.sep_mono (hih g (.head _) (F'.atIdx k) u₁ u₂ vl' (hzu _ (.head _)) hs_l.1)
                (ihg (k + 1) us₁ us₂ vls' (Nat.succ.inj hl) (fun q hq => hzu q (.tail _ hq)) (Nat.succ.inj hgl) hs_l.2 (fun z hzm => hih z (.tail _ hzm)))
      rw [ownValLoanFracCore.eq_def, typedValShrTokBag.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]
      simp only [beq_self_eq_true, ↓reduceIte, hv₂]
      by_cases hd : disc = d'
      · subst hd; simp only [beq_self_eq_true, Bool.true_and, hv₁]; split
        · exact hlist F 0 fs vTys₁ vTys₂ vls hlen_v hz hlen₂ hsub_l fun g _ F'' u₁ u₂ v' => sp_ownValLoanFracFalse_to_typedValShrTokBag_sub env L Γ Γ_symB S γt R F'' g u₁ u₂ v'
        · iintro %hf; exact False.elim hf
      · simp only [beq_false_of_ne hd, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; iintro %hf; exact False.elim hf
    | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | F, .array et es, τ₁, .array el₂ len, vl, heq, hsub => by
    cases τ₁ with | array el₁ len₁ => cases vl with | array vls =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq; rcases heq with ⟨rfl, heq_e⟩
      rw [SpSymBSubOk.eq_def] at hsub; rcases hsub with ⟨_, hlen, _, hsub_l⟩
      have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (vs_l : List LLBCVal),
          SpSymBSubOkList env gs (List.replicate gs.length el₂) →
          (∀ g ∈ gs, ∀ F'' v', ownValLoanFracCore env L Γ Γ_symB S γt false F'' g el₁ v' ⊢@{IProp GF} typedValShrTokBag env.krate L S γt R F'' g el₂) →
          ownValLoanFracListCore env L Γ Γ_symB S γt false F' k gs (List.replicate gs.length el₁) vs_l ⊢@{IProp GF}
            typedValShrTokBagList env.krate L S γt R F' k gs (List.replicate gs.length el₂) := by
        intro F' k gs; induction gs generalizing k with
        | nil => intro vs_l _ _; cases vs_l with | cons _ _ => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | nil => rw [typedValShrTokBagList.eq_def]; exact .rfl
        | cons g gs ihg =>
          intro vs_l hs_l hih; rw [List.length_cons, List.replicate_succ, SpSymBSubOkList.eq_def] at hs_l
          cases vs_l with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | cons vl' vls' =>
            rw [List.length_cons, List.replicate_succ, ownValLoanFracListCore.eq_def, typedValShrTokBagList.eq_def]
            exact BI.sep_mono (hih g (.head _) (F'.atIdx k) vl') (ihg (k + 1) vls' hs_l.2 (fun z hzm => hih z (.tail _ hzm)))
      rw [ownValLoanFracCore.eq_def, typedValShrTokBag.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; split
      · exact hlist F 0 es vls hsub_l fun g _ F'' v' => sp_ownValLoanFracFalse_to_typedValShrTokBag_sub env L Γ Γ_symB S γt R F'' g el₁ el₂ v' heq_e
      · iintro %hf; exact False.elim hf
    | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | F, .slice et es, τ₁, .slice el₂, vl, heq, hsub => by
    cases τ₁ with | slice el₁ => cases vl with | slice vls =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; rw [SpSymBSubOk.eq_def] at hsub; rcases hsub with ⟨_, _, _, hsub_l⟩
      have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (vs_l : List LLBCVal),
          SpSymBSubOkList env gs (List.replicate gs.length el₂) →
          ownValLoanFracListCore env L Γ Γ_symB S γt false F' k gs (List.replicate gs.length el₁) vs_l ⊢@{IProp GF}
            typedValShrTokBagList env.krate L S γt R F' k gs (List.replicate gs.length el₂) := by
        intro F' k gs; induction gs generalizing k with
        | nil => intro vs_l _; cases vs_l with | cons _ _ => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | nil => rw [typedValShrTokBagList.eq_def]; exact .rfl
        | cons g gs ihg =>
          intro vs_l hs_l; rw [List.length_cons, List.replicate_succ, SpSymBSubOkList.eq_def] at hs_l
          cases vs_l with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | cons vl' vls' =>
            rw [List.length_cons, List.replicate_succ, ownValLoanFracListCore.eq_def, typedValShrTokBagList.eq_def]
            exact BI.sep_mono (sp_ownValLoanFracFalse_to_typedValShrTokBag_sub env L Γ Γ_symB S γt R (F'.atIdx k) g el₁ el₂ vl' heq hs_l.1) (ihg (k + 1) vls' hs_l.2)
      rw [ownValLoanFracCore.eq_def, typedValShrTokBag.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; split
      · exact hlist F 0 es vls hsub_l
      · iintro %hf; exact False.elim hf
    | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | _, _, _, _, _, _, hsub => by rw [SpSymBSubOk.eq_def] at hsub; exact False.elim hsub
termination_by _ v _ τ₂ _ _ _ => (sizeOf v, sizeOf τ₂)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; try (have := list_mem_sizeOf_lt ‹_›; omega); omega)

private theorem sp_ownValLoanFracFalse_to_typedValShrTokBag_eq
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ₁ τ₂ : SymTy) (vl : LLBCVal),
      τ₁.eqUpToRegions τ₂ = true →
      (v.isPlain = true ∨ SpSymBSubOk env v τ₂) →
      ownValLoanFracCore env L Γ Γ_symB S γt false F v τ₁ vl ⊢@{IProp GF}
        typedValShrTokBag env.krate L S γt R F v τ₂ := by
  intro F v τ₁ τ₂ vl heq hcond
  rcases hcond with hpl | hsub
  · iintro _; iapply (sp_typedValShrTokBag_of_isPlain env.krate L S γt R v F τ₂ hpl); itrivial
  · exact sp_ownValLoanFracFalse_to_typedValShrTokBag_sub env L Γ Γ_symB S γt R F v τ₁ τ₂ vl heq hsub

theorem sp_splitPendingValShrOnly_of_mutCompat
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {F : BorShrFracMap} {v_inner : SymVal} {τ_m ty_in : SymTy} {v_in : LLBCVal}
    (hmut : mutBorrowLoanTyCompat τ_m ty_in = true)
    (hcan : v_inner.canSplitPendingMut = true)
    (hsplitOK : ∃ R, splitPendingArgOK R v_inner ty_in = true ∨ splitPendingArgOKDag R v_inner ty_in = true)
    (hOrig : SymBOrigTyOk env.krate Γ_symB v_inner ty_in)
    (hSymB_sub : ∀ σ τ_s e, SpNestedSymBAt σ τ_s v_inner ty_in → Γ_symB.get? σ = some e →
      (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
      (e.origTy.hasBorrows = true → SpSymBSubOk env e.valSym e.origTy)) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_inner τ_m v_in ⊢@{IProp GF}
      ⌜τ_m.eqUpToRegions ty_in = true⌝ ∗
      SplitPendingValShrOnly env.krate L Γ_symB S γt F v_inner ty_in := by
  have hmain : ∀ (F₀ : BorShrFracMap) (v : SymVal) (τ₁ τ₂ : SymTy) (vl : LLBCVal),
      τ₁.eqUpToRegions τ₂ = true → v.canSplitPendingMut = true →
      (∃ R, splitPendingArgOK R v τ₂ = true ∨ splitPendingArgOKDag R v τ₂ = true) →
      SymBOrigTyOk env.krate Γ_symB v τ₂ →
      (∀ σ τ_s e, SpNestedSymBAt σ τ_s v τ₂ → Γ_symB.get? σ = some e →
        (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
        (e.origTy.hasBorrows = true → SpSymBSubOk env e.valSym e.origTy)) →
      OwnValLoanFrac env L Γ Γ_symB S γt F₀ v τ₁ vl ⊢@{IProp GF}
        SplitPendingValShrOnly env.krate L Γ_symB S γt F₀ v τ₂ := by
    intro F₀ v; induction v using SymVal.ind generalizing F₀ with
    | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ => intro _ _ _ _ _ h; simp [SymVal.canSplitPendingMut] at h
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | borrowFake _ | sym _ _ | loanMut _ _ | variant _ _ _ _ _ =>
      intro _ τ₂ _ _ _ _ _ _; rw [SplitPendingValShrOnly.eq_def]; iintro _; itrivial
    | borrowShr ℓ tb =>
      intro τ₁ τ₂ vl heq _ ⟨R_ok, hsok⟩ _ _
      have hτ₂ : ∃ ρ₂ i₂, τ₂ = .ref ρ₂ i₂ .Shared := by
        cases τ₂ with
        | ref ρ₂ i₂ kd => cases kd with | Shared => exact ⟨ρ₂, i₂, rfl⟩ | Mut => rcases hsok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
        | _ => rcases hsok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      rcases hτ₂ with ⟨ρ₂, i₂, rfl⟩; cases τ₁ with
      | ref ρ₁ i₁ kd₁ =>
        cases kd₁ with | Mut => rw [SymTy.eqUpToRegions.eq_def] at heq; simp at heq | Shared =>
          rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]
          cases hS : S.get? (L ℓ) with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hS]
          | some pin =>
            refine (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F₀ ℓ tb ρ₁ i₁ vl hS).1.trans ?_
            iintro ⟨%ℓ_w, %q, %⟨_, hq⟩, Htok⟩; rw [hq]; iexact Htok
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | symB σ τ_b =>
      intro τ₁ τ₂ vl heq _ ⟨R_ok, hsok⟩ hOrig' hsub'
      have htb_eq : τ_b = τ₂ := by
        rcases hsok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
      subst htb_eq
      rw [SplitPendingValShrOnly.eq_def]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
      rw [SymBOrigTyOk.eq_def] at hOrig'
      cases hg : Γ_symB.get? σ with
      | none => simp [hg]
      | some e =>
        have hor : e.origTy = τ_b := hOrig' e hg
        have heq' : τ₁.eqUpToRegions e.origTy = true := hor ▸ heq
        have ⟨hp, hbt⟩ := hsub' σ τ_b e .here hg
        have hcond : e.valSym.isPlain = true ∨ SpSymBSubOk env e.valSym e.origTy := by
          by_cases hb : e.origTy.hasBorrows = false
          · exact Or.inl (hp hb)
          · exact Or.inr (hbt (Bool.eq_true_of_not_eq_false hb))
        iintro ⟨Hfr_e, Hin_e⟩
        isplitl [Hfr_e]; · exact (sp_ownValLoanFracFalse_to_typedValShrTokBag_eq env L Γ Γ_symB S γt (spEntryAllRegions env.krate e) e.fracMap e.valSym τ₁ e.origTy vl heq' hcond) $$ Hfr_e
        · have Hin_e' : OwnSymBInner env L Γ Γ_symB S γt e.inner e.valSym e.origTy := by
            unfold OwnSymBInner; exact Hin_e
          exact (OwnSymBInner_to_symBInnerTokBagCore env L Γ_symB S γt (spEntryAllRegions env.krate e) e.inner e.valSym e.origTy) $$ Hin_e'
    | box inner ih =>
      intro τ₁ τ₂ vl heq hc ⟨R_ok, hsok⟩ hOrig' hsub'
      cases τ₂ with
      | box i₂ =>
        cases τ₁ with
        | box i₁ =>
          cases vl with
          | box p_h iv =>
            rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]
            rw [SymTy.eqUpToRegions.eq_def] at heq
            exact (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F₀ inner i₁ p_h iv).1.trans
              (ih F₀.atInner i₁ i₂ iv heq (by simpa [SymVal.canSplitPendingMut] using hc)
                ⟨R_ok, by rcases hsok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
                (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig')
                (fun σ τ_s e hm => hsub' σ τ_s e (.box hm)))
          | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
        | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
      | _ => rcases hsok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    | borrowMut ℓ_i inner ih =>
      intro τ₁ τ₂ vl heq hc ⟨R_ok, hsok⟩ hOrig' hsub'
      cases τ₂ with
      | ref ρ₂ i₂ kd₂ =>
        cases kd₂ with
        | Shared => rcases hsok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
        | Mut =>
          cases τ₁ with
          | ref ρ₁ i₁ kd₁ =>
            cases kd₁ with | Shared => rw [SymTy.eqUpToRegions.eq_def] at heq; simp at heq | Mut =>
              rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]
              rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_self_eq_true, true_and] at heq
              have hsok' : splitPendingArgOK R_ok inner i₂ = true ∨ splitPendingArgOKDag R_ok inner i₂ = true := by
                rcases hsok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)
              have hOrig'' : SymBOrigTyOk env.krate Γ_symB inner i₂ := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'
              unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only; split
              · cases hsem : env.resolveSem? i₁ with | none => iintro %hf; exact False.elim hf | some _ =>
                  iintro ⟨%_, %_, %v_i, _, _, _, _, Hfr⟩
                  exact (ih F₀.atInner i₁ i₂ v_i heq (by simpa [SymVal.canSplitPendingMut] using hc) ⟨R_ok, hsok'⟩ hOrig''
                    (fun σ τ_s e hm => hsub' σ τ_s e (.borrowMut hm))) $$ Hfr
              · cases vl with | borrowMut _ v_i =>
                  iintro ⟨_, Hfr⟩
                  exact (ih F₀.atInner i₁ i₂ v_i heq (by simpa [SymVal.canSplitPendingMut] using hc) ⟨R_ok, hsok'⟩ hOrig''
                    (fun σ τ_s e hm => hsub' σ τ_s e (.borrowMut hm))) $$ Hfr
                | _ => iintro %hf; exact False.elim hf
          | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
      | _ => rcases hsok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    | tuple fs ih =>
      intro τ₁ τ₂ vl heq hc ⟨R_ok, hsok⟩ hOrig' hsub'
      obtain ⟨ts₂, rfl, hlen_f⟩ := (sp_splitPendingArgOK_container_shape hsok).1 fs rfl
      cases τ₁ with
      | tuple ts₁ =>
        cases vl with
        | tuple vls =>
          rw [SymTy.eqUpToRegions.eq_def] at heq
          obtain ⟨hlen_t, hzip⟩ := SymTy.eqUpToRegionsList_iff_zip.mp (by simpa using heq)
          have hsok_l : ∀ p ∈ fs.zip ts₂, splitPendingArgOK R_ok p.1 p.2 = true ∨ splitPendingArgOKDag R_ok p.1 p.2 = true := fun p hp => by
            have hzm : ∃ hx : p.1 ∈ fs, (⟨p.1, hx⟩, p.2) ∈ fs.attach.zip ts₂ := by
              clear heq hc hsok hOrig' hsub' ih hlen_t hzip
              induction fs generalizing ts₂ with | nil => cases hp | cons x xs ihx => cases ts₂ with | nil => cases hp | cons y ys =>
                simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
                rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
                obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen_f); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
            rcases hsok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
          have hOrig_l : SymBOrigTyOkList env.krate Γ_symB fs ts₂ := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig'
          have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (us₁ us₂ : List SymTy) (vs_l : List LLBCVal),
              (∀ g ∈ gs, ∀ F'' u₁ u₂ v', u₁.eqUpToRegions u₂ = true → g.canSplitPendingMut = true →
                (splitPendingArgOK R_ok g u₂ = true ∨ splitPendingArgOKDag R_ok g u₂ = true) → SymBOrigTyOk env.krate Γ_symB g u₂ →
                (∀ σ τ_s e, SpNestedSymBAt σ τ_s g u₂ → Γ_symB.get? σ = some e →
                  (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
                  (e.origTy.hasBorrows = true → SpSymBSubOk env e.valSym e.origTy)) →
                OwnValLoanFrac env L Γ Γ_symB S γt F'' g u₁ v' ⊢@{IProp GF} SplitPendingValShrOnly env.krate L Γ_symB S γt F'' g u₂) →
              us₁.length = us₂.length → (∀ p ∈ us₁.zip us₂, p.1.eqUpToRegions p.2 = true) →
              (∀ g ∈ gs, g.canSplitPendingMut = true) →
              (∀ p ∈ gs.zip us₂, splitPendingArgOK R_ok p.1 p.2 = true ∨ splitPendingArgOKDag R_ok p.1 p.2 = true) →
              SymBOrigTyOkList env.krate Γ_symB gs us₂ →
              (∀ p ∈ gs.zip us₂, ∀ σ τ_s e, SpNestedSymBAt σ τ_s p.1 p.2 → Γ_symB.get? σ = some e →
                (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
                (e.origTy.hasBorrows = true → SpSymBSubOk env e.valSym e.origTy)) →
              ownValLoanFracListCore env L Γ Γ_symB S γt true F' k gs us₁ vs_l ⊢@{IProp GF}
                SplitPendingValShrOnlyList env.krate L Γ_symB S γt F' k gs us₂ := by
            intro F' k gs; induction gs generalizing k with
            | nil => intro us₁ us₂ vs_l _ hl _ _ _ _ _; cases us₁ <;> cases us₂ <;> cases vs_l <;> try (rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf)
              · rw [SplitPendingValShrOnlyList.eq_def]; iintro _; itrivial
            | cons g gs ihg =>
              intro us₁ us₂ vs_l hih hl hz hc' hso' hO' hsb'; cases us₁ with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | cons u₁ us₁ =>
                cases us₂ with | nil => simp at hl | cons u₂ us₂ => cases vs_l with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | cons vl' vls' =>
                  rw [ownValLoanFracListCore.eq_def, SplitPendingValShrOnlyList.eq_def, SymBOrigTyOkList.eq_def] at hO' ⊢
                  exact BI.sep_mono (hih g (.head _) (F'.atIdx k) u₁ u₂ vl' (hz (u₁, u₂) (.head _)) (hc' g (.head _)) (hso' (g, u₂) (.head _)) hO'.1 (hsb' (g, u₂) (.head _)))
                    (ihg (k + 1) us₁ us₂ vls' (fun z hzm => hih z (.tail _ hzm)) (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq)) (fun z hzm => hc' z (.tail _ hzm)) (fun q hq => hso' q (.tail _ hq)) hO'.2 (fun q hq => hsb' q (.tail _ hq)))
          rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]
          refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F₀ fs ts₁ vls).1.trans ?_
          iintro ⟨_, Hl⟩
          exact (hlist F₀ 0 fs ts₁ ts₂ vls (fun f hf F'' u₁ u₂ v' he hcf hsf hOf hsb => ih f hf u₁ u₂ v' he hcf ⟨R_ok, hsf⟩ hOf hsb)
            hlen_t hzip (fun f hf => List.all_eq_true.mp hc ⟨f, hf⟩ (List.mem_attach _ _)) hsok_l hOrig_l (fun p hp σ τ_s e hm => hsub' σ τ_s e (.tuple hp hm))) $$ Hl
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | array et es ih =>
      intro τ₁ τ₂ vl heq hc ⟨R_ok, hsok⟩ hOrig' hsub'
      obtain ⟨elemTy₂, len, rfl, hlen_e⟩ := (sp_splitPendingArgOK_container_shape hsok).2.2.1 et es rfl
      cases τ₁ with
      | array elemTy₁ len₁ =>
        cases vl with
        | array vls =>
          rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq; rcases heq with ⟨rfl, heq_e⟩
          have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (vs_l : List LLBCVal),
              (∀ g ∈ gs, ∀ F'' v', g.canSplitPendingMut = true →
                (splitPendingArgOK R_ok g elemTy₂ = true ∨ splitPendingArgOKDag R_ok g elemTy₂ = true) → SymBOrigTyOk env.krate Γ_symB g elemTy₂ →
                (∀ σ τ_s e, SpNestedSymBAt σ τ_s g elemTy₂ → Γ_symB.get? σ = some e →
                  (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
                  (e.origTy.hasBorrows = true → SpSymBSubOk env e.valSym e.origTy)) →
                OwnValLoanFrac env L Γ Γ_symB S γt F'' g elemTy₁ v' ⊢@{IProp GF} SplitPendingValShrOnly env.krate L Γ_symB S γt F'' g elemTy₂) →
              (∀ g ∈ gs, g.canSplitPendingMut = true) →
              (∀ g ∈ gs, splitPendingArgOK R_ok g elemTy₂ = true ∨ splitPendingArgOKDag R_ok g elemTy₂ = true) →
              SymBOrigTyOkList env.krate Γ_symB gs (List.replicate gs.length elemTy₂) →
              (∀ g ∈ gs, ∀ σ τ_s e, SpNestedSymBAt σ τ_s g elemTy₂ → Γ_symB.get? σ = some e →
                (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
                (e.origTy.hasBorrows = true → SpSymBSubOk env e.valSym e.origTy)) →
              ownValLoanFracListCore env L Γ Γ_symB S γt true F' k gs (List.replicate gs.length elemTy₁) vs_l ⊢@{IProp GF}
                SplitPendingValShrOnlyList env.krate L Γ_symB S γt F' k gs (List.replicate gs.length elemTy₂) := by
            intro F' k gs; induction gs generalizing k with
            | nil => intro vs_l _ _ _ _ _; cases vs_l with | cons _ _ => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | nil => rw [SplitPendingValShrOnlyList.eq_def]; iintro _; itrivial
            | cons g gs ihg =>
              intro vs_l hih hc' hso' hO' hsb'; rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hO'
              cases vs_l with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | cons vl' vls' =>
                rw [List.length_cons, List.replicate_succ, ownValLoanFracListCore.eq_def, SplitPendingValShrOnlyList.eq_def]
                exact BI.sep_mono (hih g (.head _) (F'.atIdx k) vl' (hc' g (.head _)) (hso' g (.head _)) hO'.1 (hsb' g (.head _)))
                  (ihg (k + 1) vls' (fun z hzm => hih z (.tail _ hzm)) (fun z hzm => hc' z (.tail _ hzm)) (fun z hzm => hso' z (.tail _ hzm)) hO'.2 (fun z hzm => hsb' z (.tail _ hzm)))
          rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]
          refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F₀ et es elemTy₁ len vls).1.trans ?_
          iintro ⟨_, Hl⟩
          have hsok_l : ∀ f ∈ es, splitPendingArgOK R_ok f elemTy₂ = true ∨ splitPendingArgOKDag R_ok f elemTy₂ = true := fun f hf => by
            rcases hsok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨f, hf⟩ (List.mem_attach _ _))
          exact (hlist F₀ 0 es vls (fun f hf F'' v' hcf hsf hOf hsb => ih f hf elemTy₁ elemTy₂ v' heq_e hcf ⟨R_ok, hsf⟩ hOf hsb)
            (fun f hf => List.all_eq_true.mp hc ⟨f, hf⟩ (List.mem_attach _ _)) hsok_l (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig')
            (fun f hf σ τ_s e hm => hsub' σ τ_s e (.array hf hm))) $$ Hl
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | slice et es ih =>
      intro τ₁ τ₂ vl heq hc ⟨R_ok, hsok⟩ hOrig' hsub'
      obtain ⟨elemTy₂, rfl⟩ := (sp_splitPendingArgOK_container_shape hsok).2.2.2 et es rfl
      cases τ₁ with
      | slice elemTy₁ =>
        cases vl with
        | slice vls =>
          rw [SymTy.eqUpToRegions.eq_def] at heq
          have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (vs_l : List LLBCVal),
              (∀ g ∈ gs, ∀ F'' v', g.canSplitPendingMut = true →
                (splitPendingArgOK R_ok g elemTy₂ = true ∨ splitPendingArgOKDag R_ok g elemTy₂ = true) → SymBOrigTyOk env.krate Γ_symB g elemTy₂ →
                (∀ σ τ_s e, SpNestedSymBAt σ τ_s g elemTy₂ → Γ_symB.get? σ = some e →
                  (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
                  (e.origTy.hasBorrows = true → SpSymBSubOk env e.valSym e.origTy)) →
                OwnValLoanFrac env L Γ Γ_symB S γt F'' g elemTy₁ v' ⊢@{IProp GF} SplitPendingValShrOnly env.krate L Γ_symB S γt F'' g elemTy₂) →
              (∀ g ∈ gs, g.canSplitPendingMut = true) →
              (∀ g ∈ gs, splitPendingArgOK R_ok g elemTy₂ = true ∨ splitPendingArgOKDag R_ok g elemTy₂ = true) →
              SymBOrigTyOkList env.krate Γ_symB gs (List.replicate gs.length elemTy₂) →
              (∀ g ∈ gs, ∀ σ τ_s e, SpNestedSymBAt σ τ_s g elemTy₂ → Γ_symB.get? σ = some e →
                (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
                (e.origTy.hasBorrows = true → SpSymBSubOk env e.valSym e.origTy)) →
              ownValLoanFracListCore env L Γ Γ_symB S γt true F' k gs (List.replicate gs.length elemTy₁) vs_l ⊢@{IProp GF}
                SplitPendingValShrOnlyList env.krate L Γ_symB S γt F' k gs (List.replicate gs.length elemTy₂) := by
            intro F' k gs; induction gs generalizing k with
            | nil => intro vs_l _ _ _ _ _; cases vs_l with | cons _ _ => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | nil => rw [SplitPendingValShrOnlyList.eq_def]; iintro _; itrivial
            | cons g gs ihg =>
              intro vs_l hih hc' hso' hO' hsb'; rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hO'
              cases vs_l with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | cons vl' vls' =>
                rw [List.length_cons, List.replicate_succ, ownValLoanFracListCore.eq_def, SplitPendingValShrOnlyList.eq_def]
                exact BI.sep_mono (hih g (.head _) (F'.atIdx k) vl' (hc' g (.head _)) (hso' g (.head _)) hO'.1 (hsb' g (.head _)))
                  (ihg (k + 1) vls' (fun z hzm => hih z (.tail _ hzm)) (fun z hzm => hc' z (.tail _ hzm)) (fun z hzm => hso' z (.tail _ hzm)) hO'.2 (fun z hzm => hsb' z (.tail _ hzm)))
          rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]
          refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F₀ et es elemTy₁ vls).1.trans ?_
          iintro ⟨_, Hl⟩
          have hsok_l : ∀ f ∈ es, splitPendingArgOK R_ok f elemTy₂ = true ∨ splitPendingArgOKDag R_ok f elemTy₂ = true := fun f hf => by
            rcases hsok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach _ _))
          exact (hlist F₀ 0 es vls (fun f hf F'' v' hcf hsf hOf hsb => ih f hf elemTy₁ elemTy₂ v' heq hcf ⟨R_ok, hsf⟩ hOf hsb)
            (fun f hf => List.all_eq_true.mp hc ⟨f, hf⟩ (List.mem_attach _ _)) hsok_l (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig')
            (fun f hf σ τ_s e hm => hsub' σ τ_s e (.slice hf hm))) $$ Hl
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  by_cases heq_r : τ_m.eqUpToRegions ty_in = true
  · iintro Hfr; isplitr; · ipureintro; exact heq_r
    exact (hmain F v_inner τ_m ty_in v_in heq_r hcan hsplitOK hOrig hSymB_sub) $$ Hfr
  · iintro Hfr; iexfalso
    unfold mutBorrowLoanTyCompat at hmut; simp only [Bool.or_eq_true, heq_r, false_or] at hmut
    cases τ_m with
    | slice e₁ =>
      cases ty_in with
      | array e₂ len =>
        obtain ⟨R, hok⟩ := hsplitOK
        cases v_inner with
        | array et es => unfold OwnValLoanFrac at Hfr; rw [ownValLoanFracCore.eq_def] at Hfr; iexact Hfr
        | _ => cases v_inner <;> rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      | _ => simp at hmut
    | _ => simp at hmut

theorem sp_extract_borrowMut_inner_ownPlace
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {ℓ : LLBC.Loan} {v_inner : SymVal} {τ_sub ty_in : SymTy} {t' : TyApp} {p_out? : Option MrPlace}
    {F_sub : BorShrFracMap} {v_sub : LLBCVal} {ρ_m : RegionVar} {τ_m : SymTy}
    (hcomp : SymTyAppCompat env τ_sub t')
    (htr : TyApp.TraitRefsWf T pc.env.prog t')
    (hstrip : ovsStripPatternsCore τ_sub = .ref ρ_m τ_m .Mut)
    (hmut : mutBorrowLoanTyCompat τ_m ty_in = true)
    (hborTy : ty_in.hasBorrows = true)
    (hSemNone : ∀ τ, τ.hasBorrows = true → env.semResolver? τ = none)
    (hBorNone : ∀ τ H, τ.hasBorrows = true → env.resolve? τ = none) :
    OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p_out? v_sub ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F_sub (.borrowMut ℓ v_inner) τ_sub v_sub ⊢@{IProp GF}
      ∃ (t_in : TyApp) (p_bor : MrPlace) (v_in : LLBCVal),
        ⌜SymTyAppCompat env τ_m t_in ∧ TyApp.TraitRefsWf T pc.env.prog t_in ∧
          v_sub = .borrowMut (L ℓ) v_in ∧ isUnsizedTarget env τ_m = false⌝ ∗
        ((L ℓ) ↦addr p_bor) ∗
        (evalTyAppPreds env.hκ.toInstCtx t_in).ownPlace γt p_bor v_in ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F_sub.atInner v_inner τ_m v_in ∗
        (∀ p_out, ⌜p_out? = some p_out⌝ -∗ (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p_out .bot) := by
  have hτ_m_bor : τ_m.hasBorrows = true := by
    unfold mutBorrowLoanTyCompat at hmut; rcases Bool.or_eq_true _ _ |>.mp hmut with he | hsl
    · rwa [sp_eqUpToRegions_hasBorrows he]
    · cases τ_m <;> cases ty_in <;> try (simp at hsl)
      · simpa [SymTy.hasBorrows] using (sp_eqUpToRegions_hasBorrows (by simpa using hsl)).symm ▸ hborTy
  have huns_false : isUnsizedTarget env τ_m = false ∨ env.resolveSem? τ_m = none := by
    by_cases hu : isUnsizedTarget env τ_m = false; exact Or.inl hu
    right; simp [HiTypeEnv.resolveSem?, hBorNone τ_m _ hτ_m_bor, hSemNone τ_m hτ_m_bor]
  have hnot_bm := ovs_plug_not_outer_of_ne_hole (C := .borrowMut ℓ .hole) (v_hole := v_inner) (by simp) rfl
  revert htr hstrip
  induction hcomp with
  | @typeVar _ id vid tyApps cArgs trArgs a rty rTys rTrs hres hrl htrs hgp harg _ _ _ ih =>
    intro htr hstrip; iintro ⟨Hown, Hfrac⟩
    have htr_a := ((TyApp.traitRefsWf_poly).mp htr).1 a (List.mem_of_getElem? harg)
    have hpeek := ovs_ownValLoanFrac_ne_outer_peek env L Γ Γ_symB S γt (C := .borrowMut ℓ .hole) (v_hole := v_inner) (by simp) rfl _ F_sub v_sub
    icases hpeek $$ Hfrac with ⟨%⟨hn1, hn2⟩, Hfrac⟩
    irevert Hown; cases p_out? with
    | none => rw [evalValNoAddr_typeVar_eq env.hκ.toInstCtx hres hrl htrs hgp harg γt hn1 hn2]
    | some p => rw [evalValPlace_typeVar_eq env.hκ.toInstCtx hres hrl htrs hgp harg γt p hn1 hn2]
    iintro Hown; icases (ih htr_a hstrip) $$ [Hown Hfrac] with ⟨%t_in, %p_bor, %v_in, %hp, #Ha, Hpl, Hfr, Hbot⟩
    · iframe Hown Hfrac
    iexists t_in, p_bor, v_in; isplitr; · ipureintro; exact hp
    isplitr; · iexact Ha; isplitl [Hpl]; · iexact Hpl; isplitl [Hfr]; · iexact Hfr
    iintro %p_out %hpo; rw [evalValPlace_typeVar_eq env.hκ.toInstCtx hres hrl htrs hgp harg γt p_out (by simp) ⟨(by intro _ h; cases h), (by intro _ _ h; cases h)⟩]
    exact Hbot $$ %p_out %hpo
  | @adtAlias _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt inner mConsts' rTraits'
      hres hrl htrs hgp hadt hk hct hrm hfOwn hfNa _ _ ih =>
    intro htr hstrip; iintro ⟨Hown, Hfrac⟩
    have htp := (TyApp.traitRefsWf_poly).mp htr
    have htr_sub := TyApp.mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htp.1 htp.2
    have henv_wf := LLBC.Poly.MonoEnvWf.of_empty_parents rfl
      (TyApp.resolveList?_wf pc env.hκ.toInstCtx htp.1 hrl) (TyApp.resolveTraitArgs?_wf pc env.hκ.toInstCtx htp.2 htrs) (fun _ h => by cases h)
    have htr_rt := TyApp.resolveConstsAndTraitsLocal_traitsWf _ henv_wf cArgs' trArgs' mConsts' rTraits' hct
    have htr_mid : TyApp.TraitRefsWf T pc.env.prog _ :=
      (TyApp.traitRefsWf_poly).mpr ⟨htr_sub, TyApp.buildTraitArgs_traitRefsWf htp.1 htp.2 htr_rt⟩
    have h1 : OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt (.poly _ _ _ _) p_out? v_sub ⊢@{IProp GF} OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt _ p_out? v_sub := by
      cases p_out? with
      | none => rw [evalTyAppPreds_poly_ownNoAddr_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hk hct hrm]; exact (hfNa γt v_sub).1
      | some p => rw [evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hk hct hrm]; exact (hfOwn γt p v_sub).1
    ihave Hown' := h1 $$ Hown; icases (ih htr_mid hstrip) $$ [Hown' Hfrac] with ⟨%t_in, %p_bor, %v_in, %hp, #Ha, Hpl, Hfr, Hbot⟩
    · iframe Hown' Hfrac
    iexists t_in, p_bor, v_in; isplitr; · ipureintro; exact hp
    isplitr; · iexact Ha; isplitl [Hpl]; · iexact Hpl; isplitl [Hfr]; · iexact Hfr
    iintro %p_out %hpo; rw [evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hk hct hrm]
    iapply (hfOwn γt p_out .bot).2; exact Hbot $$ %p_out %hpo
  | patternPoly _ _ _ _ _ _ hfOwn hfNa _ _ ih =>
    intro htr hstrip; iintro ⟨Hown, Hfrac⟩
    have htr_b : TyApp.TraitRefsWf T pc.env.prog _ := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
    have h1 : OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt (.poly _ _ _ _) p_out? v_sub ⊢@{IProp GF} OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt _ p_out? v_sub := by
      cases p_out? with | none => exact (hfNa γt v_sub).1 | some p => exact (hfOwn γt p v_sub).1
    ihave Hown' := h1 $$ Hown; icases (ih htr_b hstrip) $$ [Hown' Hfrac] with ⟨%t_in, %p_bor, %v_in, %hp, #Ha, Hpl, Hfr, Hbot⟩
    · iframe Hown' Hfrac
    iexists t_in, p_bor, v_in; isplitr; · ipureintro; exact hp
    isplitr; · iexact Ha; isplitl [Hpl]; · iexact Hpl; isplitl [Hfr]; · iexact Hfr
    iintro %p_out %hpo; iapply (hfOwn γt p_out .bot).2; exact Hbot $$ %p_out %hpo
  | @patternSym base pat _ _ _ ih =>
    intro htr hstrip; iintro ⟨Hown, Hfrac⟩
    have hstrip_b : ovsStripPatternsCore base = .ref ρ_m τ_m .Mut := by simpa [ovsStripPatternsCore] using hstrip
    icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F_sub (.borrowMut ℓ v_inner) base pat v_sub hnot_bm).1 $$ Hfrac with Hfrac_b
    exact (ih htr hstrip_b) $$ [Hown Hfrac_b]
  | @refMut ρ₀ τ₀ id tyApps cArgs trArgs rty rTys rTrs inner _ _ hres hrl htrs hgp _ hcomp_in _ =>
    intro htr hstrip; dsimp only [ovsStripPatternsCore] at hstrip; injection hstrip with h1 h2; subst h1 h2
    have htr_in : TyApp.TraitRefsWf T pc.env.prog (.poly inner tyApps cArgs trArgs) := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
    rcases huns_false with hsz | hsem_none
    · iintro ⟨Hown, Hfrac⟩
      icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F_sub ℓ v_inner ρ₀ τ₀ v_sub hsz).1 $$ Hfrac with ⟨%v_in, %hv_eq, Hfr_in⟩
      subst hv_eq
      cases p_out? with
      | none =>
        rw [OwnValAtPlaceOrNoAddr, evalTyAppPreds_poly_ownNoAddr_refMut env.hκ.toInstCtx hres hrl htrs hgp]
        icases Hown with ⟨%p_bor, #Ha, Hpl_in⟩
        iexists (.poly inner tyApps cArgs trArgs), p_bor, v_in
        isplitr; · ipureintro; exact ⟨hcomp_in, htr_in, rfl, hsz⟩
        isplitr; · iexact Ha; isplitl [Hpl_in]; · iexact Hpl_in; isplitl [Hfr_in]; · iexact Hfr_in
        iintro %_ %hf; cases hf
      | some p_out =>
        rw [OwnValAtPlaceOrNoAddr, evalTyAppPreds_poly_ownPlace_refMut env.hκ.toInstCtx hres hrl htrs hgp]
        icases Hown with ⟨%p_bor, Hpts, #Ha, Hpl_in⟩
        iexists (.poly inner tyApps cArgs trArgs), p_bor, v_in
        isplitr; · ipureintro; exact ⟨hcomp_in, htr_in, rfl, hsz⟩
        isplitr; · iexact Ha; isplitl [Hpl_in]; · iexact Hpl_in; isplitl [Hfr_in]; · iexact Hfr_in
        iintro %p' %hpo; injection hpo with rfl
        rw [evalTyAppPreds_poly_ownPlace_bot env.hκ.toInstCtx hres hrl htrs hgp γt p_out]
        iapply live_place_pts_to_uninit; iexact Hpts
    · iintro ⟨_, Hfrac⟩; iexfalso
      unfold OwnValLoanFrac at Hfrac; rw [ownValLoanFracCore.eq_def] at Hfrac; dsimp only at Hfrac
      by_cases hsz : isUnsizedTarget env τ₀ = false
      · cases v_sub <;> simp [hsz] at Hfrac
      · have hsz_t : isUnsizedTarget env τ₀ = true := Bool.eq_true_of_not_eq_false hsz
        simp only [hsz_t, ↓reduceIte, hsem_none] at Hfrac; iexact Hfrac
  | hiResolved hleaf₀ heq₀ =>
    intro _ hstrip; exfalso; cases ‹SymTy› with
    | pattern _ _ => exact hleaf₀
    | ref _ _ rk => cases rk with | Mut => exact hleaf₀ | Shared => cases hstrip
    | _ => cases hstrip
  | structTuple | structAdt | enumAdt | array | box | adtBox | refShr | rawPtr | fnPtr | never | slice | unsafeCell =>
    intro _ hstrip; cases hstrip

theorem sp_slotCarrierBridgeRel_of_borrows {sc : CharonStateCtx T GF Eff pc krate fd}
    (hBorNone : ∀ τ H, τ.hasBorrows = true → sc.env.resolve? τ = none)
    {τ : SymTy} (hb : τ.hasBorrows = true) (a : sc.ctx.carrier τ) :
    SlotCarrierBridgeRel sc.env sc.ctx sc.bridge τ a :=
  fun H hres => absurd hres (by rw [hBorNone τ H hb]; simp)

def spHasBorrowMut : SymVal → Bool
  | .borrowMut _ _ => true
  | .box w | .loanShr _ w => spHasBorrowMut w
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      spHasBorrowMut f
  | _ => false
termination_by v => sizeOf v

theorem sp_noBorrowMut_of_isPlain : ∀ (v : SymVal), v.isPlain = true → spHasBorrowMut v = false := by
  intro v hp; induction v using SymVal.ind with
  | borrowMut _ _ => simp [SymVal.isPlain] at hp
  | box w ih =>
    rw [spHasBorrowMut.eq_def]; exact ih (by simpa [SymVal.isPlain] using hp)
  | loanShr _ _ _ => simp [SymVal.isPlain] at hp
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [spHasBorrowMut.eq_def, List.any_eq_false]
    intro ⟨f, hf⟩ _
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    rw [ih f hf (hp ⟨f, hf⟩)]; simp
  | _ => rw [spHasBorrowMut.eq_def]; rfl

theorem sp_noBorrowMut_of_hasNoBorrows : ∀ (v : SymVal), v.hasBorrows = false → spHasBorrowMut v = false := by
  intro v hb; induction v using SymVal.ind with
  | borrowMut _ _ => simp [SymVal.hasBorrows] at hb
  | box w ih => rw [spHasBorrowMut.eq_def]; exact ih (by simpa [SymVal.hasBorrows] using hb)
  | loanShr _ w ih => rw [spHasBorrowMut.eq_def]; exact ih (by simpa [SymVal.hasBorrows] using hb)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [spHasBorrowMut.eq_def, List.any_eq_false]
    intro ⟨f, hf⟩ _
    simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb
    rw [ih f hf (hb ⟨f, hf⟩)]; simp
  | _ => rw [spHasBorrowMut.eq_def]; rfl

theorem sp_noBorrowMut_of_splitPendingArgOK (R : List RegionVar) :
    ∀ (v : SymVal) (τ : SymTy),
      (splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      τ.hasBorrows = false → spHasBorrowMut v = false := by
  intro v; induction v using SymVal.ind with
  | borrowMut _ _ =>
    intro τ hok hbt; rcases hok with h | h <;> cases τ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    all_goals simp [SymTy.hasBorrows] at hbt
  | box w ih =>
    intro τ hok hbt; cases τ with
    | box inner =>
      rw [spHasBorrowMut.eq_def]
      exact ih inner (by rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h <;> simp [h])
        (by simpa [SymTy.hasBorrows] using hbt)
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | loanShr _ _ _ | variant _ _ _ _ _ =>
    intro τ hok _; rcases hok with h | h <;> cases τ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple fs ih =>
    intro τ hok hbt; cases τ with
    | tuple ts =>
      rw [spHasBorrowMut.eq_def, List.any_eq_false]
      intro ⟨f, hf⟩ _
      have hlen : fs.length = ts.length := by
        rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
      obtain ⟨k, hkf, rfl⟩ := List.mem_iff_getElem.mp hf
      have hkt : k < ts.length := by omega
      have hok_k : splitPendingArgOK R fs[k] ts[k] = true ∨ splitPendingArgOKDag R fs[k] ts[k] = true := by
        have hmem : (⟨fs[k], hf⟩, ts[k]) ∈ fs.attach.zip ts := by
          rw [List.mem_iff_getElem]; refine ⟨k, by simp [hlen, hkf], ?_⟩; simp
        rcases hok with h | h
        · left; simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hmem
        · right; simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hmem
      have hbt_k : ts[k].hasBorrows = false := by
        simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hbt
        exact hbt ⟨ts[k], List.getElem_mem hkt⟩
      rw [ih fs[k] hf ts[k] hok_k hbt_k]; simp
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | array et es ih =>
    intro τ hok hbt; cases τ with
    | array el _ =>
      rw [spHasBorrowMut.eq_def, List.any_eq_false]
      intro ⟨f, hf⟩ _
      have hok_f : splitPendingArgOK R f el = true ∨ splitPendingArgOKDag R f el = true := by
        rcases hok with h | h
        · left; simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨f, hf⟩ (List.mem_attach _ _)
        · right; simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨f, hf⟩ (List.mem_attach _ _)
      rw [ih f hf el hok_f (by simpa [SymTy.hasBorrows] using hbt)]; simp
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | slice et es ih =>
    intro τ hok hbt; cases τ with
    | slice el =>
      rw [spHasBorrowMut.eq_def, List.any_eq_false]
      intro ⟨f, hf⟩ _
      have hok_f : splitPendingArgOK R f el = true ∨ splitPendingArgOKDag R f el = true := by
        rcases hok with h | h
        · left; simp only [splitPendingArgOK, List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach _ _)
        · right; simp only [splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach _ _)
      rw [ih f hf el hok_f (by simpa [SymTy.hasBorrows] using hbt)]; simp
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | _ => intro _ _ _; rw [spHasBorrowMut.eq_def]; rfl

theorem sp_nestedInnerAddrPins_of_noBorrowMut (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan) :
    ∀ (v : SymVal) (τ : SymTy) (nextIdx : RegionVar → Nat),
      spHasBorrowMut v = false →
      (NestedInnerAddrPinsStep krate L io placePin ℓ_outer nextIdx v τ).1 = iprop(emp) ∧
      (NestedInnerAddrPinsStep krate L io placePin ℓ_outer nextIdx v τ).2 = nextIdx := by
  intro v; induction v using SymVal.ind with
  | borrowMut _ _ => intro _ _ hb; simp [spHasBorrowMut] at hb
  | box w ih =>
    intro τ nextIdx hb; have hbw : spHasBorrowMut w = false := by simpa [spHasBorrowMut] using hb
    induction τ generalizing nextIdx with
    | pattern b _ ih_t => rw [NestedInnerAddrPinsStep.eq_def]; exact ih_t nextIdx
    | box i_t => rw [NestedInnerAddrPinsStep.eq_def]; exact ih w i_t nextIdx hbw
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; exact ⟨rfl, rfl⟩
  | tuple fs ih =>
    intro τ nextIdx hb
    have hbf : ∀ f ∈ fs, spHasBorrowMut f = false := fun f hf => by
      simp only [spHasBorrowMut, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb; exact hb ⟨f, hf⟩
    have hlist : ∀ (ni : RegionVar → Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ τ' ni', (NestedInnerAddrPinsStep krate L io placePin ℓ_outer ni' g τ').1 = iprop(emp) ∧
          (NestedInnerAddrPinsStep krate L io placePin ℓ_outer ni' g τ').2 = ni') →
        (NestedInnerAddrPinsList krate L io placePin ℓ_outer ni gs τs).1 = iprop(emp) ∧
        (NestedInnerAddrPinsList krate L io placePin ℓ_outer ni gs τs).2 = ni := by
      intro ni gs; induction gs generalizing ni with
      | nil => intro τs _; cases τs <;> simp [NestedInnerAddrPinsList]
      | cons g gs ihg =>
        intro τs hih; cases τs with | nil => simp [NestedInnerAddrPinsList] | cons t ts =>
          rw [NestedInnerAddrPinsList.eq_def]
          have h1 := hih g (.head _) t ni
          have h2 := ihg (NestedInnerAddrPinsStep krate L io placePin ℓ_outer ni g t).2 ts (fun z hz => hih z (.tail _ hz))
          simp [h1.1, h1.2, h2.1, h2.2, BI.emp_sep]
    induction τ generalizing nextIdx with
    | pattern b _ ih_t => rw [NestedInnerAddrPinsStep.eq_def]; exact ih_t nextIdx
    | tuple τs =>
      rw [NestedInnerAddrPinsStep.eq_def]
      exact hlist nextIdx fs τs (fun g hg τ' ni' => ih g hg τ' ni' (hbf g hg))
    | adt id rs ts cs trs =>
      rw [NestedInnerAddrPinsStep.eq_def]; dsimp only
      cases structFieldSymTys? krate id rs ts cs trs with
      | none => exact ⟨rfl, rfl⟩
      | some fTys => exact hlist nextIdx fs fTys (fun g hg τ' ni' => ih g hg τ' ni' (hbf g hg))
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; exact ⟨rfl, rfl⟩
  | variant _ _ _ fs ih =>
    intro τ nextIdx hb
    have hbf : ∀ f ∈ fs, spHasBorrowMut f = false := fun f hf => by
      simp only [spHasBorrowMut, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb; exact hb ⟨f, hf⟩
    have hlist : ∀ (ni : RegionVar → Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ τ' ni', (NestedInnerAddrPinsStep krate L io placePin ℓ_outer ni' g τ').1 = iprop(emp) ∧
          (NestedInnerAddrPinsStep krate L io placePin ℓ_outer ni' g τ').2 = ni') →
        (NestedInnerAddrPinsList krate L io placePin ℓ_outer ni gs τs).1 = iprop(emp) ∧
        (NestedInnerAddrPinsList krate L io placePin ℓ_outer ni gs τs).2 = ni := by
      intro ni gs; induction gs generalizing ni with
      | nil => intro τs _; cases τs <;> simp [NestedInnerAddrPinsList]
      | cons g gs ihg =>
        intro τs hih; cases τs with | nil => simp [NestedInnerAddrPinsList] | cons t ts =>
          rw [NestedInnerAddrPinsList.eq_def]
          have h1 := hih g (.head _) t ni
          have h2 := ihg (NestedInnerAddrPinsStep krate L io placePin ℓ_outer ni g t).2 ts (fun z hz => hih z (.tail _ hz))
          simp [h1.1, h1.2, h2.1, h2.2, BI.emp_sep]
    induction τ generalizing nextIdx with
    | pattern b _ ih_t => rw [NestedInnerAddrPinsStep.eq_def]; exact ih_t nextIdx
    | adt id rs ts cs trs =>
      rw [NestedInnerAddrPinsStep.eq_def]; dsimp only
      split
      · cases enumVariantFieldSymTys? krate id _ _ rs ts cs trs with
        | none => exact ⟨rfl, rfl⟩
        | some vTys => exact hlist nextIdx fs vTys (fun g hg τ' ni' => ih g hg τ' ni' (hbf g hg))
      · exact ⟨rfl, rfl⟩
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; exact ⟨rfl, rfl⟩
  | array _ es ih | slice _ es ih =>
    intro τ nextIdx hb
    have hbf : ∀ f ∈ es, spHasBorrowMut f = false := fun f hf => by
      simp only [spHasBorrowMut, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb; exact hb ⟨f, hf⟩
    have hlist : ∀ (ni : RegionVar → Nat) (gs : List SymVal) (el : SymTy),
        (∀ g ∈ gs, ∀ τ' ni', (NestedInnerAddrPinsStep krate L io placePin ℓ_outer ni' g τ').1 = iprop(emp) ∧
          (NestedInnerAddrPinsStep krate L io placePin ℓ_outer ni' g τ').2 = ni') →
        (NestedInnerAddrPinsList krate L io placePin ℓ_outer ni gs (gs.map fun _ => el)).1 = iprop(emp) ∧
        (NestedInnerAddrPinsList krate L io placePin ℓ_outer ni gs (gs.map fun _ => el)).2 = ni := by
      intro ni gs; induction gs generalizing ni with
      | nil => intro _ _; simp [NestedInnerAddrPinsList]
      | cons g gs ihg =>
        intro el hih; simp only [List.map_cons]; rw [NestedInnerAddrPinsList.eq_def]
        have h1 := hih g (.head _) el ni
        have h2 := ihg (NestedInnerAddrPinsStep krate L io placePin ℓ_outer ni g el).2 el (fun z hz => hih z (.tail _ hz))
        simp [h1.1, h1.2, h2.1, h2.2, BI.emp_sep]
    induction τ generalizing nextIdx with
    | pattern b _ ih_t => rw [NestedInnerAddrPinsStep.eq_def]; exact ih_t nextIdx
    | array el _ | slice el =>
      rw [NestedInnerAddrPinsStep.eq_def]
      exact hlist nextIdx es el (fun g hg τ' ni' => ih g hg τ' ni' (hbf g hg))
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; exact ⟨rfl, rfl⟩
  | _ =>
    intro τ nextIdx _
    induction τ generalizing nextIdx with
    | pattern b _ ih_t => rw [NestedInnerAddrPinsStep.eq_def]; exact ih_t nextIdx
    | ref _ _ rk => cases rk <;> (rw [NestedInnerAddrPinsStep.eq_def]; exact ⟨rfl, rfl⟩)
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; exact ⟨rfl, rfl⟩

theorem sp_nestedInnerAddrPinsStep_persistent (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan) :
    ∀ (v : SymVal) (τ : SymTy) (nextIdx : RegionVar → Nat),
      Persistent (PROP := IProp GF) (NestedInnerAddrPinsStep krate L io placePin ℓ_outer nextIdx v τ).1 := by
  have hlist : ∀ (gs : List SymVal) (τs : List SymTy) (ni : RegionVar → Nat),
      (∀ g ∈ gs, ∀ τ' ni', Persistent (PROP := IProp GF) (NestedInnerAddrPinsStep krate L io placePin ℓ_outer ni' g τ').1) →
      Persistent (PROP := IProp GF) (NestedInnerAddrPinsList krate L io placePin ℓ_outer ni gs τs).1 := by
    intro gs; induction gs with
    | nil => intro τs ni _; cases τs <;> rw [NestedInnerAddrPinsList.eq_def] <;> infer_instance
    | cons g gs ihg =>
      intro τs ni hih; cases τs with
      | nil => rw [NestedInnerAddrPinsList.eq_def]; infer_instance
      | cons t ts =>
        rw [NestedInnerAddrPinsList.eq_def]; dsimp only
        haveI := hih g (.head _) t ni
        haveI := ihg ts (NestedInnerAddrPinsStep krate L io placePin ℓ_outer ni g t).2 (fun z hz => hih z (.tail _ hz))
        infer_instance
  intro v; induction v using SymVal.ind with
  | borrowMut ℓ_in w ih =>
    intro τ nextIdx; induction τ generalizing nextIdx with
    | pattern b _ ih_t => rw [NestedInnerAddrPinsStep.eq_def]; exact ih_t nextIdx
    | ref r inner rk =>
      cases rk with
      | Shared => rw [NestedInnerAddrPinsStep.eq_def]; infer_instance
      | Mut =>
        rw [NestedInnerAddrPinsStep.eq_def]; dsimp only
        haveI : Persistent (PROP := IProp GF) (match (placePin (.loanInner (io ℓ_outer) r))[nextIdx r]? with
            | some p_in => iprop((L ℓ_in) ↦addr p_in)
            | none => iprop(∃ p_in : MrPlace, (L ℓ_in) ↦addr p_in)) := by
          cases (placePin (.loanInner (io ℓ_outer) r))[nextIdx r]? <;> infer_instance
        by_cases hbt : inner.hasBorrows = true
        · simp only [hbt, ↓reduceIte]
          haveI := ih inner (fun ρ => if ρ == r then nextIdx ρ + 1 else nextIdx ρ)
          infer_instance
        · simp only [Bool.eq_false_iff.mpr hbt, Bool.false_eq_true, ↓reduceIte]; exact inferInstance
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; infer_instance
  | box w ih =>
    intro τ nextIdx; induction τ generalizing nextIdx with
    | pattern b _ ih_t => rw [NestedInnerAddrPinsStep.eq_def]; exact ih_t nextIdx
    | box inner => rw [NestedInnerAddrPinsStep.eq_def]; exact ih inner nextIdx
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; infer_instance
  | tuple fs ih =>
    intro τ nextIdx; induction τ generalizing nextIdx with
    | pattern b _ ih_t => rw [NestedInnerAddrPinsStep.eq_def]; exact ih_t nextIdx
    | tuple τs => rw [NestedInnerAddrPinsStep.eq_def]; exact hlist fs τs nextIdx ih
    | adt id rs ts cs trs =>
      rw [NestedInnerAddrPinsStep.eq_def]; dsimp only
      cases structFieldSymTys? krate id rs ts cs trs with
      | none => infer_instance
      | some fTys => exact hlist fs fTys nextIdx ih
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; infer_instance
  | variant _ _ _ fs ih =>
    intro τ nextIdx; induction τ generalizing nextIdx with
    | pattern b _ ih_t => rw [NestedInnerAddrPinsStep.eq_def]; exact ih_t nextIdx
    | adt id rs ts cs trs =>
      rw [NestedInnerAddrPinsStep.eq_def]; dsimp only
      split
      · cases enumVariantFieldSymTys? krate id _ _ rs ts cs trs with
        | none => infer_instance
        | some vTys => exact hlist fs vTys nextIdx ih
      · infer_instance
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; infer_instance
  | array _ es ih | slice _ es ih =>
    intro τ nextIdx; induction τ generalizing nextIdx with
    | pattern b _ ih_t => rw [NestedInnerAddrPinsStep.eq_def]; exact ih_t nextIdx
    | array el _ | slice el => rw [NestedInnerAddrPinsStep.eq_def]; exact hlist es (es.map fun _ => el) nextIdx ih
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; infer_instance
  | _ =>
    intro τ nextIdx; induction τ generalizing nextIdx with
    | pattern b _ ih_t => rw [NestedInnerAddrPinsStep.eq_def]; exact ih_t nextIdx
    | ref _ _ rk => cases rk <;> rw [NestedInnerAddrPinsStep.eq_def] <;> infer_instance
    | _ => rw [NestedInnerAddrPinsStep.eq_def]; infer_instance

theorem sp_isUnsizedTarget_eqUpToRegions {sc : CharonStateCtx T GF Eff pc krate fd}
    (hstaticWf : SplitPendingStaticWf sc) {τ₁ τ₂ : SymTy} (heq : τ₁.eqUpToRegions τ₂ = true) :
    isUnsizedTarget sc.env τ₁ = isUnsizedTarget sc.env τ₂ := by
  by_cases hbt : τ₁.hasBorrows = true
  · have hbt2 : τ₂.hasBorrows = true := (sp_eqUpToRegions_hasBorrows heq).symm.trans hbt
    simp [isUnsizedTarget, HiTypeEnv.resolveSem?, hstaticWf.borrowsResolveNone τ₁ _ hbt,
      hstaticWf.borrowsResolveNone τ₂ _ hbt2, hstaticWf.hSemResNone τ₁ hbt, hstaticWf.hSemResNone τ₂ hbt2]
  · obtain rfl := sp_eq_of_hasBorrows_false_eqUpToRegions (Bool.eq_false_iff.mpr hbt) heq
    rfl

theorem sp_canSplitPendingMut_of_argOKDag (R : List RegionVar) :
    ∀ (v : SymVal) (τ : SymTy),
      splitPendingArgOKDag R v τ = true → v.canSplitPendingMut = true := by
  intro v; induction v using SymVal.ind with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ | boxDerefPtr _ _ | borrowFake _ | variant _ _ _ _ _ =>
    intro τ h; cases τ <;> simp [splitPendingArgOKDag] at h
  | box _ ih =>
    intro τ h; cases τ with | box i => exact ih i (by simpa [splitPendingArgOKDag] using h) | _ => simp [splitPendingArgOKDag] at h
  | borrowMut _ _ ih =>
    intro τ h; cases τ with
    | ref _ i rk => cases rk with | Shared => simp [splitPendingArgOKDag] at h | Mut =>
      simp only [splitPendingArgOKDag, Bool.and_eq_true] at h
      simpa [SymVal.canSplitPendingMut] using ih i h.2
    | _ => simp [splitPendingArgOKDag] at h
  | tuple fs ih =>
    intro τ h; cases τ with
    | tuple ts =>
      simp only [splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      simp only [SymVal.canSplitPendingMut, List.all_eq_true, List.mem_attach, true_implies]
      intro ⟨f, hf⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
      have hkt : k < ts.length := h.1 ▸ hk
      have hmem : (⟨fs[k], hf⟩, ts[k]) ∈ fs.attach.zip ts := by
        rw [List.mem_iff_getElem]; refine ⟨k, by simp [h.1, hk], ?_⟩; simp
      exact ih fs[k] hf ts[k] (h.2 _ hmem)
    | _ => simp [splitPendingArgOKDag] at h
  | array _ es ih =>
    intro τ h; cases τ with
    | array el _ =>
      simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h
      simp only [SymVal.canSplitPendingMut, List.all_eq_true, List.mem_attach, true_implies]
      intro ⟨e, he⟩; exact ih e he el (h.2 ⟨e, he⟩ (List.mem_attach _ _))
    | _ => simp [splitPendingArgOKDag] at h
  | slice _ es ih =>
    intro τ h; cases τ with
    | slice el =>
      simp only [splitPendingArgOKDag, List.all_eq_true] at h
      simp only [SymVal.canSplitPendingMut, List.all_eq_true, List.mem_attach, true_implies]
      intro ⟨e, he⟩; exact ih e he el (h ⟨e, he⟩ (List.mem_attach _ _))
    | _ => simp [splitPendingArgOKDag] at h
  | _ => intro _ _; simp [SymVal.canSplitPendingMut]

private theorem sp_ownValLoanFracFalse_congr_eqUpToRegions
    {sc : CharonStateCtx T GF Eff pc krate fd} (hstaticWf : SplitPendingStaticWf sc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ₁ τ₂ : SymTy) (v_llbc : LLBCVal),
      τ₁.eqUpToRegions τ₂ = true → v.canSplitPendingMut = true →
      (∃ R, splitPendingArgOK R v τ₂ = true ∨ splitPendingArgOKDag R v τ₂ = true) →
      (∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m v) → v.hasNoSymB = true →
      ownValLoanFracCore sc.env L Γ Γ_symB S γt false F v τ₁ v_llbc ⊢@{IProp GF}
        ownValLoanFracCore sc.env L Γ Γ_symB S γt false F v τ₂ v_llbc := by
  intro F v; induction v using SymVal.ind generalizing F with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ _ _ _ hc; simp [SymVal.canSplitPendingMut] at hc
  | loanMut ℓ_m ty_m => intro _ _ _ _ _ _ hnlm; exact False.elim (hnlm ℓ_m ty_m .here)
  | symB _ _ => intro _ _ _ _ _ _ _ hb; simp [SymVal.hasNoSymB] at hb
  | variant _ _ _ _ _ | boxDerefPtr _ _ | borrowFake _ =>
    intro _ τ₂ _ _ _ ⟨_, hok⟩; rcases hok with h | h <;> cases τ₂ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | bool _ | int _ _ | char _ | fnDef _ =>
    intro τ₁ τ₂ v_llbc heq _ _ _ _
    cases τ₁ <;> cases τ₂ <;> first
      | exact .rfl
      | (rw [SymTy.eqUpToRegions.eq_def] at heq; try simp only [Bool.and_eq_true, beq_iff_eq] at heq; try subst heq; exact .rfl)
      | (rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq)
    · rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [beq_iff_eq] at heq; subst heq; exact .rfl
  | sym σ ty_s =>
    intro τ₁ τ₂ v_llbc heq _ ⟨_, hok⟩ _ _
    have hnb : τ₁.hasBorrows = false := by
      rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h <;>
        exact (sp_eqUpToRegions_hasBorrows heq).symm ▸ (h.1 ▸ h.2)
    obtain rfl := sp_eq_of_hasBorrows_false_eqUpToRegions hnb heq; exact .rfl
  | borrowShr ℓ tb =>
    intro τ₁ τ₂ v_llbc heq _ ⟨_, hok⟩ _ _
    cases τ₂ with
    | ref ρ₂ i₂ kd₂ =>
      cases kd₂ with | Mut => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Shared =>
        cases τ₁ with
        | ref ρ₁ i₁ kd₁ =>
          cases kd₁ with | Mut => rw [SymTy.eqUpToRegions.eq_def] at heq; simp at heq | Shared =>
            rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_self_eq_true, true_and] at heq
            rw [ownValLoanFracCore.eq_def (v_sym := .borrowShr ℓ tb), ownValLoanFracCore.eq_def (v_sym := .borrowShr ℓ tb)]
            dsimp only; rw [sp_isUnsizedTarget_eqUpToRegions hstaticWf heq]; exact .rfl
        | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | box inner ih =>
    intro τ₁ τ₂ v_llbc heq hc ⟨R_ok, hok⟩ hnlm hb
    cases τ₂ with
    | box i₂ =>
      cases τ₁ with
      | box i₁ =>
        cases v_llbc with
        | box p_h iv =>
          rw [SymTy.eqUpToRegions.eq_def] at heq
          rw [ownValLoanFracCore.eq_def (v_sym := .box inner), ownValLoanFracCore.eq_def (v_sym := .box inner)]
          exact ih F.atInner i₁ i₂ iv heq (by simpa [SymVal.canSplitPendingMut] using hc)
            ⟨R_ok, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
            (fun ℓ_m ty_m hm => hnlm ℓ_m ty_m (.box hm)) (by simpa [SymVal.hasNoSymB] using hb)
        | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut ℓ_i inner ih =>
    intro τ₁ τ₂ v_llbc heq hc ⟨R_ok, hok⟩ hnlm hb
    cases τ₂ with
    | ref ρ₂ i₂ kd₂ =>
      cases kd₂ with | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Mut =>
        cases τ₁ with
        | ref ρ₁ i₁ kd₁ =>
          cases kd₁ with | Shared => rw [SymTy.eqUpToRegions.eq_def] at heq; simp at heq | Mut =>
            rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_self_eq_true, true_and] at heq
            have hok' : splitPendingArgOK R_ok inner i₂ = true ∨ splitPendingArgOKDag R_ok inner i₂ = true := by
              rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)
            rw [ownValLoanFracCore.eq_def (v_sym := .borrowMut ℓ_i inner), ownValLoanFracCore.eq_def (v_sym := .borrowMut ℓ_i inner)]
            dsimp only; rw [sp_isUnsizedTarget_eqUpToRegions hstaticWf heq]
            split
            · by_cases hbt : i₁.hasBorrows = true
              · simp [hstaticWf.borrowsResolveNone i₁ _ hbt, hstaticWf.hSemResNone i₁ hbt, HiTypeEnv.resolveSem?]
              · obtain rfl := sp_eq_of_hasBorrows_false_eqUpToRegions (Bool.eq_false_iff.mpr hbt) heq; exact .rfl
            · cases v_llbc with
              | borrowMut ℓ' vi =>
                exact BI.sep_mono .rfl (ih F.atInner i₁ i₂ vi heq (by simpa [SymVal.canSplitPendingMut] using hc)
                  ⟨R_ok, hok'⟩ (fun ℓ_m ty_m hm => hnlm ℓ_m ty_m (.borrowMut hm)) (by simpa [SymVal.hasNoSymB] using hb))
              | _ => exact .rfl
        | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple fs ih =>
    intro τ₁ τ₂ v_llbc heq hc ⟨R_ok, hok⟩ hnlm hb
    obtain ⟨ts₂, rfl, hlen_f⟩ := (sp_splitPendingArgOK_container_shape hok).1 fs rfl
    cases τ₁ with
    | tuple ts₁ =>
      cases v_llbc with
      | tuple vls =>
        rw [SymTy.eqUpToRegions.eq_def] at heq
        obtain ⟨hlen_t, hzip⟩ := SymTy.eqUpToRegionsList_iff_zip.mp (by simpa using heq)
        have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (us₁ us₂ : List SymTy) (vs_l : List LLBCVal),
            (∀ g ∈ gs, ∀ F'' u₁ u₂ v', u₁.eqUpToRegions u₂ = true → g.canSplitPendingMut = true →
              (splitPendingArgOK R_ok g u₂ = true ∨ splitPendingArgOKDag R_ok g u₂ = true) →
              (∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) → g.hasNoSymB = true →
              ownValLoanFracCore sc.env L Γ Γ_symB S γt false F'' g u₁ v' ⊢@{IProp GF}
                ownValLoanFracCore sc.env L Γ Γ_symB S γt false F'' g u₂ v') →
            us₁.length = us₂.length → (∀ q ∈ us₁.zip us₂, q.1.eqUpToRegions q.2 = true) →
            (∀ g ∈ gs, g.canSplitPendingMut = true) →
            (∀ q ∈ gs.zip us₂, splitPendingArgOK R_ok q.1 q.2 = true ∨ splitPendingArgOKDag R_ok q.1 q.2 = true) →
            (∀ g ∈ gs, ∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) → (∀ g ∈ gs, g.hasNoSymB = true) →
            ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs us₁ vs_l ⊢@{IProp GF}
              ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs us₂ vs_l := by
          intro F' k gs; induction gs generalizing k with
          | nil => intro us₁ us₂ vs_l _ hl _ _ _ _ _; cases us₁ <;> cases us₂ <;> cases vs_l <;> exact .rfl
          | cons g gs ihg =>
            intro us₁ us₂ vs_l hih hl hz hc' hso' hnl' hnb'; cases us₁ with | nil => exact .rfl | cons u₁ us₁ =>
              cases us₂ with | nil => simp at hl | cons u₂ us₂ => cases vs_l with | nil => exact .rfl | cons vl' vls' =>
                rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
                exact BI.sep_mono (hih g (.head _) (F'.atIdx k) u₁ u₂ vl' (hz (u₁, u₂) (.head _)) (hc' g (.head _)) (hso' (g, u₂) (.head _)) (hnl' g (.head _)) (hnb' g (.head _)))
                  (ihg (k + 1) us₁ us₂ vls' (fun z hzm => hih z (.tail _ hzm)) (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq)) (fun z hzm => hc' z (.tail _ hzm)) (fun q hq => hso' q (.tail _ hq)) (fun z hzm => hnl' z (.tail _ hzm)) (fun z hzm => hnb' z (.tail _ hzm)))
        rw [ownValLoanFracCore.eq_def (v_sym := .tuple fs), ownValLoanFracCore.eq_def (v_sym := .tuple fs)]
        dsimp only; rw [← hlen_t]; split
        · have hsok_l : ∀ p ∈ fs.zip ts₂, splitPendingArgOK R_ok p.1 p.2 = true ∨ splitPendingArgOKDag R_ok p.1 p.2 = true := fun p hp => by
            have hzm : ∃ hx : p.1 ∈ fs, (⟨p.1, hx⟩, p.2) ∈ fs.attach.zip ts₂ := by
              clear heq hc hok hnlm hb ih hlen_t hzip
              induction fs generalizing ts₂ with | nil => cases hp | cons x xs ihx => cases ts₂ with | nil => cases hp | cons y ys =>
                simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
                rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
                obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen_f); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
            rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
          have hnb_l : ∀ f ∈ fs, f.hasNoSymB = true := fun f hf => by
            simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at hb
            exact Bool.eq_false_iff.mpr (hb ⟨f, hf⟩)
          exact hlist F 0 fs ts₁ ts₂ vls (fun f hf => ih f hf) hlen_t hzip
            (fun f hf => List.all_eq_true.mp hc ⟨f, hf⟩ (List.mem_attach _ _)) hsok_l
            (fun f hf ℓ_m ty_m hm => hnlm ℓ_m ty_m (.tuple hf hm)) hnb_l
        · exact .rfl
      | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | array et es ih =>
    intro τ₁ τ₂ v_llbc heq hc ⟨R_ok, hok⟩ hnlm hb
    obtain ⟨elemTy₂, len, rfl, _⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.1 et es rfl
    cases τ₁ with
    | array elemTy₁ len₁ =>
      cases v_llbc with
      | array vls =>
        rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq; rcases heq with ⟨rfl, heq_e⟩
        have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (vs_l : List LLBCVal),
            (∀ g ∈ gs, ∀ F'' v', g.canSplitPendingMut = true →
              (splitPendingArgOK R_ok g elemTy₂ = true ∨ splitPendingArgOKDag R_ok g elemTy₂ = true) →
              (∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) → g.hasNoSymB = true →
              ownValLoanFracCore sc.env L Γ Γ_symB S γt false F'' g elemTy₁ v' ⊢@{IProp GF}
                ownValLoanFracCore sc.env L Γ Γ_symB S γt false F'' g elemTy₂ v') →
            (∀ g ∈ gs, g.canSplitPendingMut = true) →
            (∀ g ∈ gs, splitPendingArgOK R_ok g elemTy₂ = true ∨ splitPendingArgOKDag R_ok g elemTy₂ = true) →
            (∀ g ∈ gs, ∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) → (∀ g ∈ gs, g.hasNoSymB = true) →
            ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs (List.replicate gs.length elemTy₁) vs_l ⊢@{IProp GF}
              ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs (List.replicate gs.length elemTy₂) vs_l := by
          intro F' k gs; induction gs generalizing k with
          | nil => intro vs_l _ _ _ _ _; cases vs_l <;> exact .rfl
          | cons g gs ihg =>
            intro vs_l hih hc' hso' hnl' hnb'; cases vs_l with | nil => exact .rfl | cons vl' vls' =>
              rw [List.length_cons, List.replicate_succ, ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
              exact BI.sep_mono (hih g (.head _) (F'.atIdx k) vl' (hc' g (.head _)) (hso' g (.head _)) (hnl' g (.head _)) (hnb' g (.head _)))
                (ihg (k + 1) vls' (fun z hzm => hih z (.tail _ hzm)) (fun z hzm => hc' z (.tail _ hzm)) (fun z hzm => hso' z (.tail _ hzm)) (fun z hzm => hnl' z (.tail _ hzm)) (fun z hzm => hnb' z (.tail _ hzm)))
        rw [ownValLoanFracCore.eq_def (v_sym := .array et es), ownValLoanFracCore.eq_def (v_sym := .array et es)]
        dsimp only; split
        · have hsok_l : ∀ f ∈ es, splitPendingArgOK R_ok f elemTy₂ = true ∨ splitPendingArgOKDag R_ok f elemTy₂ = true := fun f hf => by
            rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨f, hf⟩ (List.mem_attach _ _))
          have hnb_l : ∀ f ∈ es, f.hasNoSymB = true := fun f hf => by
            simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at hb
            exact Bool.eq_false_iff.mpr (hb ⟨f, hf⟩)
          exact hlist F 0 es vls (fun f hf F'' v' => ih f hf F'' elemTy₁ elemTy₂ v' heq_e)
            (fun f hf => List.all_eq_true.mp hc ⟨f, hf⟩ (List.mem_attach _ _)) hsok_l
            (fun f hf ℓ_m ty_m hm => hnlm ℓ_m ty_m (.array hf hm)) hnb_l
        · exact .rfl
      | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | slice et es ih =>
    intro τ₁ τ₂ v_llbc heq hc ⟨R_ok, hok⟩ hnlm hb
    obtain ⟨elemTy₂, rfl⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.2 et es rfl
    cases τ₁ with
    | slice elemTy₁ =>
      cases v_llbc with
      | slice vls =>
        rw [SymTy.eqUpToRegions.eq_def] at heq
        have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (vs_l : List LLBCVal),
            (∀ g ∈ gs, ∀ F'' v', g.canSplitPendingMut = true →
              (splitPendingArgOK R_ok g elemTy₂ = true ∨ splitPendingArgOKDag R_ok g elemTy₂ = true) →
              (∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) → g.hasNoSymB = true →
              ownValLoanFracCore sc.env L Γ Γ_symB S γt false F'' g elemTy₁ v' ⊢@{IProp GF}
                ownValLoanFracCore sc.env L Γ Γ_symB S γt false F'' g elemTy₂ v') →
            (∀ g ∈ gs, g.canSplitPendingMut = true) →
            (∀ g ∈ gs, splitPendingArgOK R_ok g elemTy₂ = true ∨ splitPendingArgOKDag R_ok g elemTy₂ = true) →
            (∀ g ∈ gs, ∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) → (∀ g ∈ gs, g.hasNoSymB = true) →
            ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs (List.replicate gs.length elemTy₁) vs_l ⊢@{IProp GF}
              ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs (List.replicate gs.length elemTy₂) vs_l := by
          intro F' k gs; induction gs generalizing k with
          | nil => intro vs_l _ _ _ _ _; cases vs_l <;> exact .rfl
          | cons g gs ihg =>
            intro vs_l hih hc' hso' hnl' hnb'; cases vs_l with | nil => exact .rfl | cons vl' vls' =>
              rw [List.length_cons, List.replicate_succ, ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
              exact BI.sep_mono (hih g (.head _) (F'.atIdx k) vl' (hc' g (.head _)) (hso' g (.head _)) (hnl' g (.head _)) (hnb' g (.head _)))
                (ihg (k + 1) vls' (fun z hzm => hih z (.tail _ hzm)) (fun z hzm => hc' z (.tail _ hzm)) (fun z hzm => hso' z (.tail _ hzm)) (fun z hzm => hnl' z (.tail _ hzm)) (fun z hzm => hnb' z (.tail _ hzm)))
        rw [ownValLoanFracCore.eq_def (v_sym := .slice et es), ownValLoanFracCore.eq_def (v_sym := .slice et es)]
        dsimp only; split
        · have hsok_l : ∀ f ∈ es, splitPendingArgOK R_ok f elemTy₂ = true ∨ splitPendingArgOKDag R_ok f elemTy₂ = true := fun f hf => by
            rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach _ _))
          have hnb_l : ∀ f ∈ es, f.hasNoSymB = true := fun f hf => by
            simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at hb
            exact Bool.eq_false_iff.mpr (hb ⟨f, hf⟩)
          exact hlist F 0 es vls (fun f hf F'' v' => ih f hf F'' elemTy₁ elemTy₂ v' heq)
            (fun f hf => List.all_eq_true.mp hc ⟨f, hf⟩ (List.mem_attach _ _)) hsok_l
            (fun f hf ℓ_m ty_m hm => hnlm ℓ_m ty_m (.slice hf hm)) hnb_l
        · exact .rfl
      | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq

private theorem sp_ownValLoanFracFalse_congr_eqUpToRegions_symBSub
    {sc : CharonStateCtx T GF Eff pc krate fd} (hstaticWf : SplitPendingStaticWf sc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ₁ τ₂ : SymTy) (v_llbc : LLBCVal),
      τ₁.eqUpToRegions τ₂ = true → SpSymBSubOk sc.env v τ₂ →
      ownValLoanFracCore sc.env L Γ Γ_symB S γt false F v τ₁ v_llbc ⊢@{IProp GF}
        ownValLoanFracCore sc.env L Γ Γ_symB S γt false F v τ₂ v_llbc
  | F, v, τ₁, .pattern b₂ _, v_llbc, heq, hsub => by
    cases τ₁ with | pattern b₁ _ =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true] at heq
      rw [SpSymBSubOk.eq_def] at hsub
      by_cases hbt : (SymTy.pattern b₂ _).hasBorrows = false
      · obtain rfl := sp_eq_of_hasBorrows_false_eqUpToRegions ((sp_eqUpToRegions_hasBorrows heq.1).symm ▸ by simpa [SymTy.hasBorrows] using hbt)
          (by rw [SymTy.eqUpToRegions.eq_def]; exact ⟨heq.1, heq.2⟩); exact .rfl
      · have hnot : ∀ t ℓ σ sn, v ≠ .bot t ∧ v ≠ .loanMut ℓ t ∧ v ≠ .ignored t ∧ v ≠ .sym σ t ∧ v ≠ .symB σ t ∧ v ≠ .loanShr ℓ sn := by
          intro t ℓ σ sn; cases v with
          | bot _ | loanMut _ _ | ignored _ | symB _ _ | loanShr _ _ => rw [SpSymBSubOk.eq_def] at hsub; exact False.elim hsub.2
          | sym _ _ => rw [SpSymBSubOk.eq_def] at hsub; exact False.elim (hbt (by simpa [SymTy.hasBorrows] using Bool.eq_false_iff.mpr hsub.2.1))
          | _ => exact ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
        rw [ownValLoanFracCore.eq_def (τ := .pattern b₁ _), ownValLoanFracCore.eq_def (τ := .pattern b₂ _)]
        have hf1 : ∀ x y z, (v = .bot _ → False) := fun _ _ _ h => (hnot _ 0 0 default).1 h
        have hc : ∀ τ_p pat_p, ownValLoanFracCore sc.env L Γ Γ_symB S γt false F v (.pattern τ_p pat_p) v_llbc =
            ownValLoanFracCore sc.env L Γ Γ_symB S γt false F v τ_p v_llbc := fun τ_p pat_p => by
          cases v with
          | bot _ | loanMut _ _ | ignored _ | sym _ _ | symB _ _ | loanShr _ _ => exact absurd rfl (by first | exact (hnot _ 0 0 default).1 | exact (hnot _ 0 0 default).2.1 | exact (hnot _ 0 0 default).2.2.1 | exact (hnot _ 0 0 default).2.2.2.1 | exact (hnot _ 0 0 default).2.2.2.2.1 | exact (hnot _ 0 0 default).2.2.2.2.2)
          | _ => rfl
        rw [← ownValLoanFracCore.eq_def (τ := .pattern b₁ _), ← ownValLoanFracCore.eq_def (τ := .pattern b₂ _), hc, hc]
        exact sp_ownValLoanFracFalse_congr_eqUpToRegions_symBSub hstaticWf L Γ Γ_symB S γt F v b₁ b₂ v_llbc heq.1 hsub.2
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | _, .bool _, _, _, _, _, _ | _, .int _ _, _, _, _, _, _ | _, .char _, _, _, _, _, _
  | _, .fnDef _, _, _, _, _, _ | _, .never, _, _, _, _, _ => by
    intro heq _; cases ‹SymTy› <;> cases ‹SymTy› <;> first | exact .rfl | (rw [SymTy.eqUpToRegions.eq_def] at heq; try simp only [Bool.and_eq_true, beq_iff_eq] at heq; try subst heq; exact .rfl) | (rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq)
    · rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def, SymTy.eqUpToRegions.eq_def] at heq ⊢
      simp only [beq_iff_eq] at heq; subst heq; exact .rfl
  | _, .sym _ _, _, _, _, heq, hsub => by
    rw [SpSymBSubOk.eq_def] at hsub
    obtain rfl := sp_eq_of_hasBorrows_false_eqUpToRegions ((sp_eqUpToRegions_hasBorrows heq).symm ▸ Bool.eq_false_iff.mpr hsub.1) heq; exact .rfl
  | F, .borrowShr ℓ tb, τ₁, .ref ρ₂ i₂ .Shared, v_llbc, heq, _ => by
    cases τ₁ with | ref ρ₁ i₁ kd₁ => cases kd₁ with | Mut => rw [SymTy.eqUpToRegions.eq_def] at heq; simp at heq | Shared =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_self_eq_true, true_and] at heq
      rw [ownValLoanFracCore.eq_def (v_sym := .borrowShr ℓ tb), ownValLoanFracCore.eq_def (v_sym := .borrowShr ℓ tb)]
      dsimp only; rw [sp_isUnsizedTarget_eqUpToRegions hstaticWf heq]; exact .rfl
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | F, .box inner, τ₁, .box i₂, v_llbc, heq, hsub => by
    cases τ₁ with | box i₁ => cases v_llbc with | box _ iv =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; rw [SpSymBSubOk.eq_def] at hsub
      rw [ownValLoanFracCore.eq_def (v_sym := .box inner), ownValLoanFracCore.eq_def (v_sym := .box inner)]
      exact sp_ownValLoanFracFalse_congr_eqUpToRegions_symBSub hstaticWf L Γ Γ_symB S γt F.atInner inner i₁ i₂ iv heq hsub.2
    | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | F, .borrowMut ℓ_i inner, τ₁, .ref ρ₂ i₂ .Mut, v_llbc, heq, hsub => by
    cases τ₁ with | ref ρ₁ i₁ kd₁ => cases kd₁ with | Shared => rw [SymTy.eqUpToRegions.eq_def] at heq; simp at heq | Mut =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_self_eq_true, true_and] at heq
      rw [SpSymBSubOk.eq_def] at hsub
      rw [ownValLoanFracCore.eq_def (v_sym := .borrowMut ℓ_i inner), ownValLoanFracCore.eq_def (v_sym := .borrowMut ℓ_i inner)]
      dsimp only; rw [sp_isUnsizedTarget_eqUpToRegions hstaticWf heq]
      split
      · by_cases hbt : i₁.hasBorrows = true
        · simp [hstaticWf.borrowsResolveNone i₁ _ hbt, hstaticWf.hSemResNone i₁ hbt, HiTypeEnv.resolveSem?]
        · obtain rfl := sp_eq_of_hasBorrows_false_eqUpToRegions (Bool.eq_false_iff.mpr hbt) heq; exact .rfl
      · cases v_llbc with | borrowMut ℓ' vi =>
          exact BI.sep_mono .rfl (sp_ownValLoanFracFalse_congr_eqUpToRegions_symBSub hstaticWf L Γ Γ_symB S γt F.atInner inner i₁ i₂ vi heq hsub.2)
        | _ => exact .rfl
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | F, .tuple fs, τ₁, .tuple ts₂, v_llbc, heq, hsub => by
    cases τ₁ with | tuple ts₁ => cases v_llbc with | tuple vls =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; obtain ⟨hlen_t, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp (by simpa using heq)
      rw [SpSymBSubOk.eq_def] at hsub
      have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (us₁ us₂ : List SymTy) (vs_l : List LLBCVal),
          us₁.length = us₂.length → (∀ p ∈ us₁.zip us₂, p.1.eqUpToRegions p.2 = true) →
          gs.length = us₂.length → SpSymBSubOkList sc.env gs us₂ →
          (∀ g ∈ gs, ∀ F'' u₁ u₂ v', u₁.eqUpToRegions u₂ = true → SpSymBSubOk sc.env g u₂ →
            ownValLoanFracCore sc.env L Γ Γ_symB S γt false F'' g u₁ v' ⊢@{IProp GF} ownValLoanFracCore sc.env L Γ Γ_symB S γt false F'' g u₂ v') →
          ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs us₁ vs_l ⊢@{IProp GF} ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs us₂ vs_l := by
        intro F' k gs; induction gs generalizing k with
        | nil => intro us₁ us₂ vs_l hl _ hgl _ _; cases us₁ <;> cases us₂ <;> cases vs_l <;> exact .rfl
        | cons g gs ihg =>
          intro us₁ us₂ vs_l hl hzu hgl hs_l hih; cases us₁ with | nil => exact .rfl | cons u₁ us₁ =>
            cases us₂ with | nil => simp at hgl | cons u₂ us₂ => cases vs_l with | nil => exact .rfl | cons vl' vls' =>
              rw [SpSymBSubOkList.eq_def] at hs_l; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
              exact BI.sep_mono (hih g (.head _) (F'.atIdx k) u₁ u₂ vl' (hzu _ (.head _)) hs_l.1)
                (ihg (k + 1) us₁ us₂ vls' (Nat.succ.inj hl) (fun q hq => hzu q (.tail _ hq)) (Nat.succ.inj hgl) hs_l.2 (fun z hzm => hih z (.tail _ hzm)))
      rw [ownValLoanFracCore.eq_def (v_sym := .tuple fs), ownValLoanFracCore.eq_def (v_sym := .tuple fs)]; dsimp only
      rw [← hlen_t]; split
      · exact hlist F 0 fs ts₁ ts₂ vls hlen_t hz hsub.2.1 hsub.2.2 fun g _ F'' u₁ u₂ v' => sp_ownValLoanFracFalse_congr_eqUpToRegions_symBSub hstaticWf L Γ Γ_symB S γt F'' g u₁ u₂ v'
      · exact .rfl
    | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | F, .tuple fs, τ₁, .adt id₂ rs₂ ts₂ cs₂ trs₂, v_llbc, heq, hsub => by
    cases τ₁ with | adt id₁ rs₁ ts₁ cs₁ trs₁ => cases v_llbc with | tuple vls =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨⟨⟨rfl, _⟩, hts⟩, rfl⟩, htrs⟩
      rw [SpSymBSubOk.eq_def] at hsub; rcases hsub with ⟨_, fTys₂, hf₂, hlen₂, hsub_l⟩
      obtain ⟨fTys₁, hf₁, hlen_f, hz⟩ := sp_structFieldSymTys?_eqUpToRegions sc.env.krate id₂ hts htrs hf₂
      have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (us₁ us₂ : List SymTy) (vs_l : List LLBCVal),
          us₁.length = us₂.length → (∀ p ∈ us₁.zip us₂, p.1.eqUpToRegions p.2 = true) →
          gs.length = us₂.length → SpSymBSubOkList sc.env gs us₂ →
          (∀ g ∈ gs, ∀ F'' u₁ u₂ v', u₁.eqUpToRegions u₂ = true → SpSymBSubOk sc.env g u₂ →
            ownValLoanFracCore sc.env L Γ Γ_symB S γt false F'' g u₁ v' ⊢@{IProp GF} ownValLoanFracCore sc.env L Γ Γ_symB S γt false F'' g u₂ v') →
          ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs us₁ vs_l ⊢@{IProp GF} ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs us₂ vs_l := by
        intro F' k gs; induction gs generalizing k with
        | nil => intro us₁ us₂ vs_l hl _ hgl _ _; cases us₁ <;> cases us₂ <;> cases vs_l <;> exact .rfl
        | cons g gs ihg =>
          intro us₁ us₂ vs_l hl hzu hgl hs_l hih; cases us₁ with | nil => exact .rfl | cons u₁ us₁ =>
            cases us₂ with | nil => simp at hgl | cons u₂ us₂ => cases vs_l with | nil => exact .rfl | cons vl' vls' =>
              rw [SpSymBSubOkList.eq_def] at hs_l; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
              exact BI.sep_mono (hih g (.head _) (F'.atIdx k) u₁ u₂ vl' (hzu _ (.head _)) hs_l.1)
                (ihg (k + 1) us₁ us₂ vls' (Nat.succ.inj hl) (fun q hq => hzu q (.tail _ hq)) (Nat.succ.inj hgl) hs_l.2 (fun z hzm => hih z (.tail _ hzm)))
      rw [ownValLoanFracCore.eq_def (v_sym := .tuple fs), ownValLoanFracCore.eq_def (v_sym := .tuple fs)]; dsimp only
      rw [hf₁, hf₂]; dsimp only; rw [← hlen_f]; split
      · exact hlist F 0 fs fTys₁ fTys₂ vls hlen_f hz hlen₂ hsub_l fun g _ F'' u₁ u₂ v' => sp_ownValLoanFracFalse_congr_eqUpToRegions_symBSub hstaticWf L Γ Γ_symB S γt F'' g u₁ u₂ v'
      · exact .rfl
    | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | F, .variant tyId vid disc fs, τ₁, .adt tyId₂ rs₂ ts₂ cs₂ trs₂, v_llbc, heq, hsub => by
    cases τ₁ with | adt tyId₁ rs₁ ts₁ cs₁ trs₁ => cases v_llbc with | variant d' vls =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨⟨⟨rfl, _⟩, hts⟩, rfl⟩, htrs⟩
      rw [SpSymBSubOk.eq_def] at hsub; rcases hsub with ⟨_, rfl, vTys₂, hv₂, hlen₂, hsub_l⟩
      obtain ⟨vTys₁, hv₁, hlen_v, hz⟩ := sp_enumVariantFieldSymTys?_eqUpToRegions sc.env.krate tyId vid disc hts htrs hv₂
      have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (us₁ us₂ : List SymTy) (vs_l : List LLBCVal),
          us₁.length = us₂.length → (∀ p ∈ us₁.zip us₂, p.1.eqUpToRegions p.2 = true) →
          gs.length = us₂.length → SpSymBSubOkList sc.env gs us₂ →
          (∀ g ∈ gs, ∀ F'' u₁ u₂ v', u₁.eqUpToRegions u₂ = true → SpSymBSubOk sc.env g u₂ →
            ownValLoanFracCore sc.env L Γ Γ_symB S γt false F'' g u₁ v' ⊢@{IProp GF} ownValLoanFracCore sc.env L Γ Γ_symB S γt false F'' g u₂ v') →
          ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs us₁ vs_l ⊢@{IProp GF} ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs us₂ vs_l := by
        intro F' k gs; induction gs generalizing k with
        | nil => intro us₁ us₂ vs_l hl _ hgl _ _; cases us₁ <;> cases us₂ <;> cases vs_l <;> exact .rfl
        | cons g gs ihg =>
          intro us₁ us₂ vs_l hl hzu hgl hs_l hih; cases us₁ with | nil => exact .rfl | cons u₁ us₁ =>
            cases us₂ with | nil => simp at hgl | cons u₂ us₂ => cases vs_l with | nil => exact .rfl | cons vl' vls' =>
              rw [SpSymBSubOkList.eq_def] at hs_l; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
              exact BI.sep_mono (hih g (.head _) (F'.atIdx k) u₁ u₂ vl' (hzu _ (.head _)) hs_l.1)
                (ihg (k + 1) us₁ us₂ vls' (Nat.succ.inj hl) (fun q hq => hzu q (.tail _ hq)) (Nat.succ.inj hgl) hs_l.2 (fun z hzm => hih z (.tail _ hzm)))
      rw [ownValLoanFracCore.eq_def (v_sym := .variant tyId vid disc fs), ownValLoanFracCore.eq_def (v_sym := .variant tyId vid disc fs)]; dsimp only
      simp only [beq_self_eq_true, Bool.true_and, hv₁, hv₂]; dsimp only
      split
      · rw [← hlen_v]; split
        · exact hlist F 0 fs vTys₁ vTys₂ vls hlen_v hz hlen₂ hsub_l fun g _ F'' u₁ u₂ v' => sp_ownValLoanFracFalse_congr_eqUpToRegions_symBSub hstaticWf L Γ Γ_symB S γt F'' g u₁ u₂ v'
        · exact .rfl
      · exact .rfl
    | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | F, .array et es, τ₁, .array el₂ len, v_llbc, heq, hsub => by
    cases τ₁ with | array el₁ len₁ => cases v_llbc with | array vls =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq; rcases heq with ⟨rfl, heq_e⟩
      rw [SpSymBSubOk.eq_def] at hsub; rcases hsub with ⟨_, hlen, _, hsub_l⟩
      have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (vs_l : List LLBCVal),
          SpSymBSubOkList sc.env gs (List.replicate gs.length el₂) →
          ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs (List.replicate gs.length el₁) vs_l ⊢@{IProp GF}
            ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs (List.replicate gs.length el₂) vs_l := by
        intro F' k gs; induction gs generalizing k with
        | nil => intro vs_l _; cases vs_l <;> exact .rfl
        | cons g gs ihg =>
          intro vs_l hs_l; rw [List.length_cons, List.replicate_succ, SpSymBSubOkList.eq_def] at hs_l
          cases vs_l with | nil => exact .rfl | cons vl' vls' =>
            rw [List.length_cons, List.replicate_succ, ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
            exact BI.sep_mono (sp_ownValLoanFracFalse_congr_eqUpToRegions_symBSub hstaticWf L Γ Γ_symB S γt (F'.atIdx k) g el₁ el₂ vl' heq_e hs_l.1) (ihg (k + 1) vls' hs_l.2)
      rw [ownValLoanFracCore.eq_def (v_sym := .array et es), ownValLoanFracCore.eq_def (v_sym := .array et es)]; dsimp only
      split; · exact hlist F 0 es vls hsub_l; · exact .rfl
    | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | F, .slice et es, τ₁, .slice el₂, v_llbc, heq, hsub => by
    cases τ₁ with | slice el₁ => cases v_llbc with | slice vls =>
      rw [SymTy.eqUpToRegions.eq_def] at heq; rw [SpSymBSubOk.eq_def] at hsub; rcases hsub with ⟨_, _, _, hsub_l⟩
      have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (vs_l : List LLBCVal),
          SpSymBSubOkList sc.env gs (List.replicate gs.length el₂) →
          ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs (List.replicate gs.length el₁) vs_l ⊢@{IProp GF}
            ownValLoanFracListCore sc.env L Γ Γ_symB S γt false F' k gs (List.replicate gs.length el₂) vs_l := by
        intro F' k gs; induction gs generalizing k with
        | nil => intro vs_l _; cases vs_l <;> exact .rfl
        | cons g gs ihg =>
          intro vs_l hs_l; rw [List.length_cons, List.replicate_succ, SpSymBSubOkList.eq_def] at hs_l
          cases vs_l with | nil => exact .rfl | cons vl' vls' =>
            rw [List.length_cons, List.replicate_succ, ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
            exact BI.sep_mono (sp_ownValLoanFracFalse_congr_eqUpToRegions_symBSub hstaticWf L Γ Γ_symB S γt (F'.atIdx k) g el₁ el₂ vl' heq hs_l.1) (ihg (k + 1) vls' hs_l.2)
      rw [ownValLoanFracCore.eq_def (v_sym := .slice et es), ownValLoanFracCore.eq_def (v_sym := .slice et es)]; dsimp only
      split; · exact hlist F 0 es vls hsub_l; · exact .rfl
    | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | _, _, _, _, _, _, hsub => by rw [SpSymBSubOk.eq_def] at hsub; exact False.elim hsub
termination_by _ v _ τ₂ _ _ _ => (sizeOf v, sizeOf τ₂)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; try (have := list_mem_sizeOf_lt ‹_›; omega); omega)

theorem sp_ownValLoanFrac_congr_eqUpToRegions
    {sc : CharonStateCtx T GF Eff pc krate fd} (hstaticWf : SplitPendingStaticWf sc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ₁ τ₂ : SymTy) (v_llbc : LLBCVal),
      τ₁.eqUpToRegions τ₂ = true → v.canSplitPendingMut = true →
      (∃ R, splitPendingArgOK R v τ₂ = true ∨ splitPendingArgOKDag R v τ₂ = true) →
      SymBOrigTyOk sc.env.krate Γ_symB v τ₂ →
      (∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m v) →
      (∀ σ τ_s e, SpNestedSymBAt σ τ_s v τ₂ → Γ_symB.get? σ = some e →
        (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
        (e.origTy.hasBorrows = true → SpSymBSubOk sc.env e.valSym e.origTy)) →
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F v τ₁ v_llbc ⊢@{IProp GF}
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F v τ₂ v_llbc := by
  intro F v; induction v using SymVal.ind generalizing F with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ _ _ _ hc; simp [SymVal.canSplitPendingMut] at hc
  | loanMut ℓ_m ty_m => intro _ _ _ _ _ _ _ hnlm; exact False.elim (hnlm ℓ_m ty_m .here)
  | variant _ _ _ _ _ | boxDerefPtr _ _ | borrowFake _ =>
    intro _ τ₂ _ _ _ ⟨_, hok⟩; rcases hok with h | h <;> cases τ₂ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | bool _ | int _ _ | char _ | fnDef _ | sym _ _ | borrowShr _ _ =>
    intro τ₁ τ₂ v_llbc heq hc hok _ hnlm _
    unfold OwnValLoanFrac
    exact sp_ownValLoanFracFalse_congr_eqUpToRegions hstaticWf L Γ Γ_symB S γt F _ τ₁ τ₂ v_llbc heq hc hok hnlm (by simp [SymVal.hasNoSymB])
  | symB σ ty_s =>
    intro τ₁ τ₂ v_llbc heq _ ⟨_, hok⟩ hOrig _ hsb
    have htb : ty_s = τ₂ := by
      rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
    subst htb
    by_cases hbt : τ₁.hasBorrows = false
    · obtain rfl := sp_eq_of_hasBorrows_false_eqUpToRegions hbt heq; exact .rfl
    · have hbt2 : ty_s.hasBorrows = true := (sp_eqUpToRegions_hasBorrows heq).symm ▸ (Bool.eq_true_of_not_eq_false hbt)
      unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def (v_sym := .symB σ ty_s), ownValLoanFracCore.eq_def (v_sym := .symB σ ty_s)]
      dsimp only; rw [SymBOrigTyOk.eq_def] at hOrig
      cases hg : Γ_symB.get? σ with | none => simp [hg] | some e =>
        simp only [hg]
        have hor : e.origTy = ty_s := hOrig e hg
        have hsub_e := (hsb σ ty_s e .here hg).2 (hor ▸ hbt2)
        exact BI.sep_mono (sp_ownValLoanFracFalse_congr_eqUpToRegions_symBSub hstaticWf L Γ Γ_symB S γt e.fracMap e.valSym τ₁ ty_s v_llbc
          heq (hor ▸ hsub_e)) .rfl
  | box inner ih =>
    intro τ₁ τ₂ v_llbc heq hc ⟨R_ok, hok⟩ hOrig hnlm hsb
    cases τ₂ with
    | box i₂ =>
      cases τ₁ with
      | box i₁ =>
        cases v_llbc with
        | box p_h iv =>
          rw [SymTy.eqUpToRegions.eq_def] at heq
          exact (OwnValLoanFrac_box_iff sc.env L Γ Γ_symB S γt F inner i₁ p_h iv).1.trans
            ((ih F.atInner i₁ i₂ iv heq (by simpa [SymVal.canSplitPendingMut] using hc)
              ⟨R_ok, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
              (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig)
              (fun ℓ_m ty_m hm => hnlm ℓ_m ty_m (.box hm))
              (fun σ τ_s e hm => hsb σ τ_s e (.box hm))).trans
            (OwnValLoanFrac_box_iff sc.env L Γ Γ_symB S γt F inner i₂ p_h iv).2)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut ℓ_i inner ih =>
    intro τ₁ τ₂ v_llbc heq hc ⟨R_ok, hok⟩ hOrig hnlm hsb
    cases τ₂ with
    | ref ρ₂ i₂ kd₂ =>
      cases kd₂ with | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Mut =>
        cases τ₁ with
        | ref ρ₁ i₁ kd₁ =>
          cases kd₁ with | Shared => rw [SymTy.eqUpToRegions.eq_def] at heq; simp at heq | Mut =>
            rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_self_eq_true, true_and] at heq
            have hok' : splitPendingArgOK R_ok inner i₂ = true ∨ splitPendingArgOKDag R_ok inner i₂ = true := by
              rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)
            have hOrig' : SymBOrigTyOk sc.env.krate Γ_symB inner i₂ := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
            unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def (v_sym := .borrowMut ℓ_i inner), ownValLoanFracCore.eq_def (v_sym := .borrowMut ℓ_i inner)]
            dsimp only; rw [sp_isUnsizedTarget_eqUpToRegions hstaticWf heq]
            split
            · by_cases hbt : i₁.hasBorrows = true
              · simp [hstaticWf.borrowsResolveNone i₁ _ hbt, hstaticWf.hSemResNone i₁ hbt, HiTypeEnv.resolveSem?]
              · obtain rfl := sp_eq_of_hasBorrows_false_eqUpToRegions (Bool.eq_false_iff.mpr hbt) heq; exact .rfl
            · cases v_llbc with
              | borrowMut ℓ' vi =>
                exact BI.sep_mono .rfl (ih F.atInner i₁ i₂ vi heq (by simpa [SymVal.canSplitPendingMut] using hc)
                  ⟨R_ok, hok'⟩ hOrig' (fun ℓ_m ty_m hm => hnlm ℓ_m ty_m (.borrowMut hm)) (fun σ τ_s e hm => hsb σ τ_s e (.borrowMut hm)))
              | _ => exact .rfl
        | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple fs ih =>
    intro τ₁ τ₂ v_llbc heq hc ⟨R_ok, hok⟩ hOrig hnlm hsb
    obtain ⟨ts₂, rfl, hlen_f⟩ := (sp_splitPendingArgOK_container_shape hok).1 fs rfl
    cases τ₁ with
    | tuple ts₁ =>
      cases v_llbc with
      | tuple vls =>
        rw [SymTy.eqUpToRegions.eq_def] at heq
        obtain ⟨hlen_t, hzip⟩ := SymTy.eqUpToRegionsList_iff_zip.mp (by simpa using heq)
        have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (us₁ us₂ : List SymTy) (vs_l : List LLBCVal),
            (∀ g ∈ gs, ∀ F'' u₁ u₂ v', u₁.eqUpToRegions u₂ = true → g.canSplitPendingMut = true →
              (splitPendingArgOK R_ok g u₂ = true ∨ splitPendingArgOKDag R_ok g u₂ = true) →
              SymBOrigTyOk sc.env.krate Γ_symB g u₂ → (∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) →
              (∀ σ τ_s e, SpNestedSymBAt σ τ_s g u₂ → Γ_symB.get? σ = some e →
                (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
                (e.origTy.hasBorrows = true → SpSymBSubOk sc.env e.valSym e.origTy)) →
              OwnValLoanFrac sc.env L Γ Γ_symB S γt F'' g u₁ v' ⊢@{IProp GF}
                OwnValLoanFrac sc.env L Γ Γ_symB S γt F'' g u₂ v') →
            us₁.length = us₂.length → (∀ q ∈ us₁.zip us₂, q.1.eqUpToRegions q.2 = true) →
            (∀ g ∈ gs, g.canSplitPendingMut = true) →
            (∀ q ∈ gs.zip us₂, splitPendingArgOK R_ok q.1 q.2 = true ∨ splitPendingArgOKDag R_ok q.1 q.2 = true) →
            SymBOrigTyOkList sc.env.krate Γ_symB gs us₂ →
            (∀ g ∈ gs, ∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) →
            (∀ q ∈ gs.zip us₂, ∀ σ τ_s e, SpNestedSymBAt σ τ_s q.1 q.2 → Γ_symB.get? σ = some e →
              (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
              (e.origTy.hasBorrows = true → SpSymBSubOk sc.env e.valSym e.origTy)) →
            ownValLoanFracListCore sc.env L Γ Γ_symB S γt true F' k gs us₁ vs_l ⊢@{IProp GF}
              ownValLoanFracListCore sc.env L Γ Γ_symB S γt true F' k gs us₂ vs_l := by
          intro F' k gs; induction gs generalizing k with
          | nil => intro us₁ us₂ vs_l _ hl _ _ _ _ _ _; cases us₁ <;> cases us₂ <;> cases vs_l <;> exact .rfl
          | cons g gs ihg =>
            intro us₁ us₂ vs_l hih hl hz hc' hso' hO' hnl' hsb'; cases us₁ with | nil => exact .rfl | cons u₁ us₁ =>
              cases us₂ with | nil => simp at hl | cons u₂ us₂ => cases vs_l with | nil => exact .rfl | cons vl' vls' =>
                rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def, SymBOrigTyOkList.eq_def] at hO' ⊢
                exact BI.sep_mono (hih g (.head _) (F'.atIdx k) u₁ u₂ vl' (hz (u₁, u₂) (.head _)) (hc' g (.head _)) (hso' (g, u₂) (.head _)) hO'.1 (hnl' g (.head _)) (hsb' (g, u₂) (.head _)))
                  (ihg (k + 1) us₁ us₂ vls' (fun z hzm => hih z (.tail _ hzm)) (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq)) (fun z hzm => hc' z (.tail _ hzm)) (fun q hq => hso' q (.tail _ hq)) hO'.2 (fun z hzm => hnl' z (.tail _ hzm)) (fun q hq => hsb' q (.tail _ hq)))
        refine (OwnValLoanFrac_tuple_iff sc.env L Γ Γ_symB S γt F fs ts₁ vls).1.trans ?_
        iintro ⟨%⟨hl1, hl2⟩, Hl⟩
        iapply (OwnValLoanFrac_tuple_iff sc.env L Γ Γ_symB S γt F fs ts₂ vls).2
        isplitr; · ipureintro; exact ⟨hlen_t.symm.trans hl1, hl2⟩
        have hsok_l : ∀ p ∈ fs.zip ts₂, splitPendingArgOK R_ok p.1 p.2 = true ∨ splitPendingArgOKDag R_ok p.1 p.2 = true := fun p hp => by
          have hzm : ∃ hx : p.1 ∈ fs, (⟨p.1, hx⟩, p.2) ∈ fs.attach.zip ts₂ := by
            clear heq hc hok hOrig hnlm hsb ih hlen_t hzip hl1 hl2
            induction fs generalizing ts₂ with | nil => cases hp | cons x xs ihx => cases ts₂ with | nil => cases hp | cons y ys =>
              simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
              rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
              obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen_f); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
          rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
        exact (hlist F 0 fs ts₁ ts₂ vls (fun f hf => ih f hf) hlen_t hzip
          (fun f hf => List.all_eq_true.mp hc ⟨f, hf⟩ (List.mem_attach _ _)) hsok_l
          (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig)
          (fun f hf ℓ_m ty_m hm => hnlm ℓ_m ty_m (.tuple hf hm)) (fun p hp σ τ_s e hm => hsb σ τ_s e (.tuple hp hm))) $$ Hl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | array et es ih =>
    intro τ₁ τ₂ v_llbc heq hc ⟨R_ok, hok⟩ hOrig hnlm hsb
    obtain ⟨elemTy₂, len, rfl, _⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.1 et es rfl
    cases τ₁ with
    | array elemTy₁ len₁ =>
      cases v_llbc with
      | array vls =>
        rw [SymTy.eqUpToRegions.eq_def] at heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq; rcases heq with ⟨rfl, heq_e⟩
        have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (vs_l : List LLBCVal),
            (∀ g ∈ gs, ∀ F'' v', g.canSplitPendingMut = true →
              (splitPendingArgOK R_ok g elemTy₂ = true ∨ splitPendingArgOKDag R_ok g elemTy₂ = true) →
              SymBOrigTyOk sc.env.krate Γ_symB g elemTy₂ → (∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) →
              (∀ σ τ_s e, SpNestedSymBAt σ τ_s g elemTy₂ → Γ_symB.get? σ = some e →
                (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
                (e.origTy.hasBorrows = true → SpSymBSubOk sc.env e.valSym e.origTy)) →
              OwnValLoanFrac sc.env L Γ Γ_symB S γt F'' g elemTy₁ v' ⊢@{IProp GF}
                OwnValLoanFrac sc.env L Γ Γ_symB S γt F'' g elemTy₂ v') →
            (∀ g ∈ gs, g.canSplitPendingMut = true) →
            (∀ g ∈ gs, splitPendingArgOK R_ok g elemTy₂ = true ∨ splitPendingArgOKDag R_ok g elemTy₂ = true) →
            SymBOrigTyOkList sc.env.krate Γ_symB gs (List.replicate gs.length elemTy₂) →
            (∀ g ∈ gs, ∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) →
            (∀ g ∈ gs, ∀ σ τ_s e, SpNestedSymBAt σ τ_s g elemTy₂ → Γ_symB.get? σ = some e →
              (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
              (e.origTy.hasBorrows = true → SpSymBSubOk sc.env e.valSym e.origTy)) →
            ownValLoanFracListCore sc.env L Γ Γ_symB S γt true F' k gs (List.replicate gs.length elemTy₁) vs_l ⊢@{IProp GF}
              ownValLoanFracListCore sc.env L Γ Γ_symB S γt true F' k gs (List.replicate gs.length elemTy₂) vs_l := by
          intro F' k gs; induction gs generalizing k with
          | nil => intro vs_l _ _ _ _ _ _; cases vs_l <;> exact .rfl
          | cons g gs ihg =>
            intro vs_l hih hc' hso' hO' hnl' hsb'; cases vs_l with | nil => exact .rfl | cons vl' vls' =>
              rw [List.length_cons, List.replicate_succ, ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def, SymBOrigTyOkList.eq_def] at hO' ⊢
              exact BI.sep_mono (hih g (.head _) (F'.atIdx k) vl' (hc' g (.head _)) (hso' g (.head _)) hO'.1 (hnl' g (.head _)) (hsb' g (.head _)))
                (ihg (k + 1) vls' (fun z hzm => hih z (.tail _ hzm)) (fun z hzm => hc' z (.tail _ hzm)) (fun z hzm => hso' z (.tail _ hzm)) hO'.2 (fun z hzm => hnl' z (.tail _ hzm)) (fun z hzm => hsb' z (.tail _ hzm)))
        refine (OwnValLoanFrac_array_iff sc.env L Γ Γ_symB S γt F et es elemTy₁ len₁ vls).1.trans ?_
        iintro ⟨%⟨hl1, hl2⟩, Hl⟩
        iapply (OwnValLoanFrac_array_iff sc.env L Γ Γ_symB S γt F et es elemTy₂ len₁ vls).2
        isplitr; · ipureintro; exact ⟨hl1, hl2⟩
        have hsok_l : ∀ f ∈ es, splitPendingArgOK R_ok f elemTy₂ = true ∨ splitPendingArgOKDag R_ok f elemTy₂ = true := fun f hf => by
          rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨f, hf⟩ (List.mem_attach _ _))
        exact (hlist F 0 es vls (fun f hf F'' v' => ih f hf F'' elemTy₁ elemTy₂ v' heq_e)
          (fun f hf => List.all_eq_true.mp hc ⟨f, hf⟩ (List.mem_attach _ _)) hsok_l
          (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig)
          (fun f hf ℓ_m ty_m hm => hnlm ℓ_m ty_m (.array hf hm)) (fun f hf σ τ_s e hm => hsb σ τ_s e (.array hf hm))) $$ Hl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | slice et es ih =>
    intro τ₁ τ₂ v_llbc heq hc ⟨R_ok, hok⟩ hOrig hnlm hsb
    obtain ⟨elemTy₂, rfl⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.2 et es rfl
    cases τ₁ with
    | slice elemTy₁ =>
      cases v_llbc with
      | slice vls =>
        rw [SymTy.eqUpToRegions.eq_def] at heq
        have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (vs_l : List LLBCVal),
            (∀ g ∈ gs, ∀ F'' v', g.canSplitPendingMut = true →
              (splitPendingArgOK R_ok g elemTy₂ = true ∨ splitPendingArgOKDag R_ok g elemTy₂ = true) →
              SymBOrigTyOk sc.env.krate Γ_symB g elemTy₂ → (∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) →
              (∀ σ τ_s e, SpNestedSymBAt σ τ_s g elemTy₂ → Γ_symB.get? σ = some e →
                (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
                (e.origTy.hasBorrows = true → SpSymBSubOk sc.env e.valSym e.origTy)) →
              OwnValLoanFrac sc.env L Γ Γ_symB S γt F'' g elemTy₁ v' ⊢@{IProp GF}
                OwnValLoanFrac sc.env L Γ Γ_symB S γt F'' g elemTy₂ v') →
            (∀ g ∈ gs, g.canSplitPendingMut = true) →
            (∀ g ∈ gs, splitPendingArgOK R_ok g elemTy₂ = true ∨ splitPendingArgOKDag R_ok g elemTy₂ = true) →
            SymBOrigTyOkList sc.env.krate Γ_symB gs (List.replicate gs.length elemTy₂) →
            (∀ g ∈ gs, ∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) →
            (∀ g ∈ gs, ∀ σ τ_s e, SpNestedSymBAt σ τ_s g elemTy₂ → Γ_symB.get? σ = some e →
              (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
              (e.origTy.hasBorrows = true → SpSymBSubOk sc.env e.valSym e.origTy)) →
            ownValLoanFracListCore sc.env L Γ Γ_symB S γt true F' k gs (List.replicate gs.length elemTy₁) vs_l ⊢@{IProp GF}
              ownValLoanFracListCore sc.env L Γ Γ_symB S γt true F' k gs (List.replicate gs.length elemTy₂) vs_l := by
          intro F' k gs; induction gs generalizing k with
          | nil => intro vs_l _ _ _ _ _ _; cases vs_l <;> exact .rfl
          | cons g gs ihg =>
            intro vs_l hih hc' hso' hO' hnl' hsb'; cases vs_l with | nil => exact .rfl | cons vl' vls' =>
              rw [List.length_cons, List.replicate_succ, ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def, SymBOrigTyOkList.eq_def] at hO' ⊢
              exact BI.sep_mono (hih g (.head _) (F'.atIdx k) vl' (hc' g (.head _)) (hso' g (.head _)) hO'.1 (hnl' g (.head _)) (hsb' g (.head _)))
                (ihg (k + 1) vls' (fun z hzm => hih z (.tail _ hzm)) (fun z hzm => hc' z (.tail _ hzm)) (fun z hzm => hso' z (.tail _ hzm)) hO'.2 (fun z hzm => hnl' z (.tail _ hzm)) (fun z hzm => hsb' z (.tail _ hzm)))
        refine (OwnValLoanFrac_slice_iff sc.env L Γ Γ_symB S γt F et es elemTy₁ vls).1.trans ?_
        iintro ⟨%hl, Hl⟩
        iapply (OwnValLoanFrac_slice_iff sc.env L Γ Γ_symB S γt F et es elemTy₂ vls).2
        isplitr; · ipureintro; exact hl
        have hsok_l : ∀ f ∈ es, splitPendingArgOK R_ok f elemTy₂ = true ∨ splitPendingArgOKDag R_ok f elemTy₂ = true := fun f hf => by
          rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach _ _))
        exact (hlist F 0 es vls (fun f hf F'' v' => ih f hf F'' elemTy₁ elemTy₂ v' heq)
          (fun f hf => List.all_eq_true.mp hc ⟨f, hf⟩ (List.mem_attach _ _)) hsok_l
          (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig)
          (fun f hf ℓ_m ty_m hm => hnlm ℓ_m ty_m (.slice hf hm)) (fun f hf σ τ_s e hm => hsb σ τ_s e (.slice hf hm))) $$ Hl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq

theorem sp_slotCarrierBridgeRel_box {sc : CharonStateCtx T GF Eff pc krate fd}
    {inner : SymTy} (a : sc.ctx.carrier (.box inner))
    (hsub : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge inner (cast (sc.ctx.carrier_box inner) a)) :
    SlotCarrierBridgeRel sc.env sc.ctx sc.bridge (.box inner) a := by
  intro H hres
  have hres_cp := hres; rw [HiTypeEnv.resolve?, resolveSymHiTyRel?_box] at hres_cp
  cases h_in : sc.env.resolve? inner with
  | none => simp [HiTypeEnv.resolve?, h_in] at hres_cp
  | some H_in =>
    rw [HiTypeEnv.resolve?, h_in] at hres_cp; dsimp only at hres_cp
    split at hres_cp <;> cases hres_cp
    obtain ⟨b_in, hb_in⟩ := hsub H_in h_in
    exact ⟨b_in, (sc.bridge.rel_box inner H_in ‹_› h_in hres a b_in).mpr hb_in⟩

theorem sp_slotCarrierBridgeRel_array {sc : CharonStateCtx T GF Eff pc krate fd}
    {elem : SymTy} {len : Nat} (a : sc.ctx.carrier (.array elem len))
    (hlen : (cast (sc.ctx.carrier_array elem len) a).length = len)
    (hsub : ∀ x ∈ (cast (sc.ctx.carrier_array elem len) a), SlotCarrierBridgeRel sc.env sc.ctx sc.bridge elem x) :
    SlotCarrierBridgeRel sc.env sc.ctx sc.bridge (.array elem len) a := by
  intro H hres
  have hres_cp := hres; rw [HiTypeEnv.resolve?, resolveSymHiTyRel?_array] at hres_cp
  cases h_el : sc.env.resolve? elem with
  | none => simp [HiTypeEnv.resolve?, h_el] at hres_cp
  | some H_el =>
    rw [HiTypeEnv.resolve?, h_el] at hres_cp; dsimp only at hres_cp
    split at hres_cp; · cases hres_cp | _ =>
      split at hres_cp; · cases hres_cp | _ =>
        cases hres_cp
        have hex : ∀ xs : List (sc.ctx.carrier elem), (∀ x ∈ xs, ∃ b : H_el.HiTy, sc.bridge.rel elem H_el h_el x b) →
            ∃ bs : List H_el.HiTy, bs.length = xs.length ∧ List.Forall₂ (sc.bridge.rel elem H_el h_el) xs bs := by
          intro xs hx; induction xs with | nil => exact ⟨[], rfl, .nil⟩ | cons x xs ih =>
            obtain ⟨b, hb⟩ := hx x (.head _); obtain ⟨bs, hl, hf⟩ := ih fun z hz => hx z (.tail _ hz)
            exact ⟨b :: bs, congrArg Nat.succ hl, .cons hb hf⟩
        obtain ⟨bs, hbs_l, hbs_f⟩ := hex _ fun x hx => hsub x hx H_el h_el
        exact ⟨⟨bs, hbs_l.trans hlen⟩, (sc.bridge.rel_array elem len H_el _ _ ‹_› ‹_› h_el hres a ⟨bs, hbs_l.trans hlen⟩).mpr hbs_f⟩

theorem sp_slotCarrierBridgeRel_slice {sc : CharonStateCtx T GF Eff pc krate fd}
    {elem : SymTy} (a : sc.ctx.carrier (.slice elem))
    (hsub : ∀ x ∈ (cast (sc.ctx.carrier_slice elem) a), SlotCarrierBridgeRel sc.env sc.ctx sc.bridge elem x) :
    SlotCarrierBridgeRel sc.env sc.ctx sc.bridge (.slice elem) a := by
  intro H hres
  have hres_cp := hres; rw [HiTypeEnv.resolve?, resolveSymHiTyRel?_slice] at hres_cp
  cases h_el : sc.env.resolve? elem with
  | none => simp [HiTypeEnv.resolve?, h_el] at hres_cp
  | some H_el =>
    rw [HiTypeEnv.resolve?, h_el] at hres_cp; dsimp only at hres_cp
    split at hres_cp; · cases hres_cp | _ =>
      cases hres_cp
      have hex : ∀ xs : List (sc.ctx.carrier elem), (∀ x ∈ xs, ∃ b : H_el.HiTy, sc.bridge.rel elem H_el h_el x b) →
          ∃ bs : List H_el.HiTy, List.Forall₂ (sc.bridge.rel elem H_el h_el) xs bs := by
        intro xs hx; induction xs with | nil => exact ⟨[], .nil⟩ | cons x xs ih =>
          obtain ⟨b, hb⟩ := hx x (.head _); obtain ⟨bs, hf⟩ := ih fun z hz => hx z (.tail _ hz)
          exact ⟨b :: bs, .cons hb hf⟩
      obtain ⟨bs, hbs_f⟩ := hex _ fun x hx => hsub x hx H_el h_el
      exact ⟨bs, (sc.bridge.rel_slice elem H_el ‹_› h_el hres a bs).mpr hbs_f⟩

/-- Aligns to post-`#48` `OwnStateSpecs.lean:658` (`boxHeapPointeeRes` without `SpecInt.inBounds`). -/
theorem sp_boxHeapPointeeRes_of_box (pc : ProgCtx T) (p_heap : MrPlace) (bid : AllocId)
    (sz : Size) (al : Align) (mv_in : MrValue) (ty_in : _root_.MiniRust.Ty)
    (hp1 : p_heap.ptr.thin_pointer.provenance = some (bid, ()))
    (hp2 : p_heap.ptr.metadata = none) (hp3 : p_heap.aligned = true)
    (hp4 : 0 < p_heap.ptr.thin_pointer.addr) (hp5 : al.isAligned p_heap.ptr.thin_pointer.addr = true)
    (hlay : ty_in.layout? T = some (.Sized sz al)) :
    stackSlotTok T bid .Heap p_heap.ptr.thin_pointer.addr sz al -∗
    live_place_pts T pc.env p_heap (.own 1) mv_in ty_in -∗
      boxHeapPointeeRes pc p_heap bid mv_in ty_in := by
  have hnsl : ∀ elemTy, ty_in ≠ .Slice elemTy := fun elemTy h => by
    subst h; rw [Ty.layout?.eq_def] at hlay; simp at hlay
  unfold boxHeapPointeeRes
  cases ty_in with
  | Slice elemTy => exact absurd rfl (hnsl elemTy)
  | _ =>
    iintro Hstk Hpts; iexists sz, al
    isplitr; · ipureintro; exact ⟨hp1, hp2, hp3, hp4, hp5, hlay⟩
    iframe Hstk Hpts

theorem sp_fieldHiListCarrierRel_of_all_eval
    {sc : CharonStateCtx T GF Eff pc krate fd} :
    ∀ (elems : List SymTy) (fs : FieldHiList T GF Eff pc)
      (hres : FieldHiListResolved sc.env elems fs)
      (tup : rightProdType (elems.map sc.ctx.carrier))
      (xs : List (Σ τ, sc.ctx.carrier τ)),
      xs = unpackRightProd sc.ctx elems tup →
      (∀ (p : SymTy × (Σ τ, sc.ctx.carrier τ)), p ∈ elems.zip xs →
        ∀ h : p.2.1 = p.1, SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.1 (cast (congrArg sc.ctx.carrier h) p.2.2)) →
      ∃ b : fs.HiTy,
        FieldHiListCarrierRel sc.env sc.ctx sc.bridge.rel elems fs hres tup b := by
  intro elems fs hres tup xs hxs hbr
  have hl : xs.length = elems.length := by rw [hxs]; exact sc.ctx.unpackRightProd_length elems tup
  have hpk := sc.ctx.pack_unpackRightProd elems tup
  rw [← hxs] at hpk
  obtain ⟨b, hb⟩ := sp_fieldHiListCarrierRel_of_all elems fs hres xs hl (by rw [hpk, hxs]) hbr
  rw [hpk] at hb; exact ⟨b, hb⟩

theorem sp_eqUpToRegions_of_eqUpToErasedRegions :
    ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → τ₁.eqUpToRegions τ₂ = true := by
  have htr : ∀ (r₁ r₂ : SymTraitRef), r₁.eqUpToErasedRegions r₂ = true → r₁.eqUpToRegions r₂ = true := by
    intro r₁; induction r₁ using SymTraitRef.ind with
    | clause cid => intro r₂ h; cases r₂ <;> simp [SymTraitRef.eqUpToErasedRegions] at h ⊢; exact h
    | selfId => intro r₂ h; cases r₂ <;> simp [SymTraitRef.eqUpToErasedRegions] at h ⊢
    | parentClause b pid ih | itemClause b aid pid ih =>
      intro r₂ h; cases r₂ <;> try (rw [SymTraitRef.eqUpToErasedRegions.eq_def] at h; cases h)
      · rw [SymTraitRef.eqUpToErasedRegions.eq_def] at h; rw [SymTraitRef.eqUpToRegions.eq_def]
        simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢; exact ⟨ih _ h.1, h.2⟩
    | traitImpl id rs ts cs trs iht ihr =>
      intro r₂ h; cases r₂ with
      | traitImpl id₂ rs₂ ts₂ cs₂ trs₂ =>
        rw [SymTraitRef.eqUpToErasedRegions.eq_def] at h; rw [SymTraitRef.eqUpToRegions.eq_def]
        simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
        refine ⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, ?_, h.1.2⟩, ?_⟩
        · obtain ⟨hl, hz⟩ := SymTy.eqUpToErasedRegionsList_iff_zip.mp h.1.1.2
          exact SymTy.eqUpToRegionsList_iff_zip.mpr ⟨hl, fun p hp => sp_eqUpToRegions_of_eqUpToErasedRegions (hz p hp)⟩
        · obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToErasedRegionsList_iff_zip.mp h.2
          rw [SymTraitRef.eqUpToRegionsList_iff_zip]; refine ⟨hl, fun p hp => ?_⟩
          have hm : p.1 ∈ trs := (List.of_mem_zip hp).1
          exact ihr p.1 hm p.2 (hz p hp)
      | _ => rw [SymTraitRef.eqUpToErasedRegions.eq_def] at h; cases h
    | builtinOrAuto tid aTys ih =>
      intro r₂ h; cases r₂ with
      | builtinOrAuto tid₂ aTys₂ =>
        rw [SymTraitRef.eqUpToErasedRegions.eq_def] at h; rw [SymTraitRef.eqUpToRegions.eq_def]
        simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
        refine ⟨h.1, ?_⟩
        obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToErasedRegionsAssoc_iff_zip.mp h.2
        rw [SymTraitRef.eqUpToRegionsAssoc_iff_zip]; refine ⟨hl, fun p hp => ?_⟩
        have hq := hz p hp; simp only [Bool.and_eq_true, beq_iff_eq] at hq ⊢
        exact ⟨hq.1, sp_eqUpToRegions_of_eqUpToErasedRegions hq.2⟩
      | _ => rw [SymTraitRef.eqUpToErasedRegions.eq_def] at h; cases h
  intro τ₁; induction τ₁ using SymTy.ind with
  | scalar _ | rawPtr _ _ | fnDef _ _ | typeVar _ | never =>
    intro τ₂ h; cases τ₂ <;> first | exact h | (rw [SymTy.eqUpToErasedRegions.eq_def] at h; cases h)
  | box inner ih | array inner _ ih | slice inner ih | pattern inner _ ih =>
    intro τ₂ h; cases τ₂ <;> try (rw [SymTy.eqUpToErasedRegions.eq_def] at h; cases h)
    · rw [SymTy.eqUpToErasedRegions.eq_def] at h; rw [SymTy.eqUpToRegions.eq_def]
      try (simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢; exact ⟨ih h.1, h.2⟩)
      try exact ih h
  | ref _ inner rk ih =>
    intro τ₂ h; cases τ₂ with | ref _ inner₂ rk₂ =>
      rw [SymTy.eqUpToErasedRegions.eq_def] at h; rw [SymTy.eqUpToRegions.eq_def]
      simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢; exact ⟨h.1.2, ih h.2⟩
    | _ => rw [SymTy.eqUpToErasedRegions.eq_def] at h; cases h
  | fnPtr ins out ihi iho =>
    intro τ₂ h; cases τ₂ with | fnPtr ins₂ out₂ =>
      rw [SymTy.eqUpToErasedRegions.eq_def] at h; rw [SymTy.eqUpToRegions.eq_def]
      simp only [Bool.and_eq_true] at h ⊢
      obtain ⟨hl, hz⟩ := SymTy.eqUpToErasedRegionsList_iff_zip.mp h.1
      refine ⟨SymTy.eqUpToRegionsList_iff_zip.mpr ⟨hl, fun p hp => ihi p.1 (List.of_mem_zip hp).1 p.2 (hz p hp)⟩, iho out₂ h.2⟩
    | _ => rw [SymTy.eqUpToErasedRegions.eq_def] at h; cases h
  | tuple elems ih =>
    intro τ₂ h; cases τ₂ with | tuple elems₂ =>
      rw [SymTy.eqUpToErasedRegions.eq_def] at h; rw [SymTy.eqUpToRegions.eq_def]
      obtain ⟨hl, hz⟩ := SymTy.eqUpToErasedRegionsList_iff_zip.mp h
      exact SymTy.eqUpToRegionsList_iff_zip.mpr ⟨hl, fun p hp => ih p.1 (List.of_mem_zip hp).1 p.2 (hz p hp)⟩
    | _ => rw [SymTy.eqUpToErasedRegions.eq_def] at h; cases h
  | adt id rs ts cs trs ih =>
    intro τ₂ h; cases τ₂ with | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
      rw [SymTy.eqUpToErasedRegions.eq_def] at h; rw [SymTy.eqUpToRegions.eq_def]
      simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
      refine ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, ?_⟩, h.1.2⟩, ?_⟩
      · obtain ⟨hl, hz⟩ := SymTy.eqUpToErasedRegionsList_iff_zip.mp h.1.1.2
        exact SymTy.eqUpToRegionsList_iff_zip.mpr ⟨hl, fun p hp => ih p.1 (List.of_mem_zip hp).1 p.2 (hz p hp)⟩
      · obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToErasedRegionsList_iff_zip.mp h.2
        exact SymTraitRef.eqUpToRegionsList_iff_zip.mpr ⟨hl, fun p hp => htr p.1 p.2 (hz p hp)⟩
    | _ => rw [SymTy.eqUpToErasedRegions.eq_def] at h; cases h
  | traitType tr aid =>
    intro τ₂ h; cases τ₂ with | traitType tr₂ aid₂ =>
      rw [SymTy.eqUpToErasedRegions.eq_def] at h; rw [SymTy.eqUpToRegions.eq_def]
      simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢; exact ⟨htr tr tr₂ h.1, h.2⟩
    | _ => rw [SymTy.eqUpToErasedRegions.eq_def] at h; cases h

private theorem sp_cast_uScalar_val {b₁ b₂ : Nat} {uty : MiniRust.LLBC.UIntTy}
    (h : b₁ = b₂) (u : _root_.Aeneas.Std.UScalar b₁ uty) :
    (cast (congrArg (fun b => _root_.Aeneas.Std.UScalar b uty) h) u).val = u.val := by
  subst h; rfl

private theorem sp_cast_iScalar_val {b₁ b₂ : Nat} {ity : MiniRust.LLBC.IntTy}
    (h : b₁ = b₂) (i : _root_.Aeneas.Std.IScalar b₁ ity) :
    (cast (congrArg (fun b => _root_.Aeneas.Std.IScalar b ity) h) i).val = i.val := by
  subst h; rfl

theorem sp_eqUpToErasedRegions_refl : ∀ (τ : SymTy), τ.eqUpToErasedRegions τ = true := by
  have htr : ∀ (r : SymTraitRef), r.eqUpToErasedRegions r = true := by
    intro r; induction r using SymTraitRef.ind with
    | clause _ | selfId => simp [SymTraitRef.eqUpToErasedRegions]
    | parentClause b pid ih | itemClause b aid pid ih =>
      rw [SymTraitRef.eqUpToErasedRegions.eq_def]; simp [ih]
    | traitImpl id rs ts cs trs iht ihr =>
      rw [SymTraitRef.eqUpToErasedRegions.eq_def]; simp only [Bool.and_eq_true, beq_self_eq_true, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact SymTy.eqUpToErasedRegionsList_iff_zip.mpr ⟨rfl, fun ⟨x, y⟩ hm => by
          obtain rfl := List.eq_of_mem_zip_self hm; exact sp_eqUpToErasedRegions_refl x⟩
      · exact SymTraitRef.eqUpToErasedRegionsList_iff_zip.mpr ⟨rfl, fun ⟨x, y⟩ hm => by
          obtain rfl := List.eq_of_mem_zip_self hm; exact ihr x (List.of_mem_zip hm).1⟩
    | builtinOrAuto tid aTys ih =>
      rw [SymTraitRef.eqUpToErasedRegions.eq_def]; simp only [Bool.and_eq_true, beq_self_eq_true, true_and]
      exact SymTraitRef.eqUpToErasedRegionsAssoc_iff_zip.mpr ⟨rfl, fun ⟨p, q⟩ hm => by
        obtain rfl := List.eq_of_mem_zip_self hm
        simp [sp_eqUpToErasedRegions_refl p.2]⟩
  intro τ; induction τ using SymTy.ind with
  | scalar _ | rawPtr _ _ | fnDef _ _ | typeVar _ | never => simp [SymTy.eqUpToErasedRegions]
  | box _ ih | array _ _ ih | slice _ ih | pattern _ _ ih =>
    rw [SymTy.eqUpToErasedRegions.eq_def]; try simp [ih]
  | ref _ _ _ ih => rw [SymTy.eqUpToErasedRegions.eq_def]; simp [ih]
  | fnPtr ins out ihi iho =>
    rw [SymTy.eqUpToErasedRegions.eq_def]; simp only [Bool.and_eq_true]
    exact ⟨SymTy.eqUpToErasedRegionsList_iff_zip.mpr ⟨rfl, fun ⟨x, y⟩ hm => by
      obtain rfl := List.eq_of_mem_zip_self hm; exact ihi x (List.of_mem_zip hm).1⟩, iho⟩
  | tuple elems ih =>
    rw [SymTy.eqUpToErasedRegions.eq_def]
    exact SymTy.eqUpToErasedRegionsList_iff_zip.mpr ⟨rfl, fun ⟨x, y⟩ hm => by
      obtain rfl := List.eq_of_mem_zip_self hm; exact ih x (List.of_mem_zip hm).1⟩
  | adt id rs ts cs trs iht =>
    rw [SymTy.eqUpToErasedRegions.eq_def]; simp only [Bool.and_eq_true, beq_self_eq_true, true_and]
    refine ⟨?_, ?_⟩
    · exact SymTy.eqUpToErasedRegionsList_iff_zip.mpr ⟨rfl, fun ⟨x, y⟩ hm => by
        obtain rfl := List.eq_of_mem_zip_self hm; exact iht x (List.of_mem_zip hm).1⟩
    · exact SymTraitRef.eqUpToErasedRegionsList_iff_zip.mpr ⟨rfl, fun ⟨x, y⟩ hm => by
        obtain rfl := List.eq_of_mem_zip_self hm; exact htr x⟩
  | traitType tr aid => rw [SymTy.eqUpToErasedRegions.eq_def]; simp [htr tr]

theorem sp_splitPendingValShrOnly_of_isPlain
    (krate : Crate) (L : LLBC.Loan → LLBC.Loan) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      v.isPlain = true → (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      ⊢@{IProp GF} SplitPendingValShrOnly krate L Γ_symB S γt F v τ := by
  intro F v; induction v using SymVal.ind generalizing F with
  | bool _ | int _ _ | char _ | fnDef _ | sym _ _ =>
    intro τ _ _; rw [SplitPendingValShrOnly.eq_def]; itrivial
  | box inner ih =>
    intro τ hp ⟨R, hok⟩
    cases τ with
    | box i_t =>
      rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]
      exact ih F.atInner i_t (by simpa [SymVal.isPlain] using hp)
        ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple fs ih =>
    intro τ hp ⟨R, hok⟩
    obtain ⟨τs, rfl, hlen⟩ := (sp_splitPendingArgOK_container_shape hok).1 fs rfl
    have hp_l : ∀ f ∈ fs, f.isPlain = true := fun f hf => by
      simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp; exact hp ⟨f, hf⟩
    have hok_l : ∀ p ∈ fs.zip τs, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true := fun p hp => by
      have hzm : ∃ hx : p.1 ∈ fs, (⟨p.1, hx⟩, p.2) ∈ fs.attach.zip τs := by
        clear hok ih hp hp_l; induction fs generalizing τs with | nil => cases hp | cons x xs ihx => cases τs with | nil => cases hp | cons y ys =>
          simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
          rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
          obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
    have hlist : ∀ (k : Nat) (gs : List SymVal) (us : List SymTy),
        (∀ g ∈ gs, ∀ F' t', g.isPlain = true → (∃ R', splitPendingArgOK R' g t' = true ∨ splitPendingArgOKDag R' g t' = true) →
          ⊢@{IProp GF} SplitPendingValShrOnly krate L Γ_symB S γt F' g t') →
        gs.length = us.length → (∀ g ∈ gs, g.isPlain = true) →
        (∀ p ∈ gs.zip us, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true) →
        ⊢@{IProp GF} SplitPendingValShrOnlyList krate L Γ_symB S γt F k gs us := by
      intro k gs; induction gs generalizing k with
      | nil => intro us _ hl _ _; cases us <;> try simp at hl; rw [SplitPendingValShrOnlyList.eq_def]; itrivial
      | cons g gs ihg =>
        intro us hih hl hpg hokg; cases us with | nil => simp at hl | cons u us =>
          rw [SplitPendingValShrOnlyList.eq_def]
          isplitr
          · exact hih g (.head _) (F.atIdx k) u (hpg g (.head _)) ⟨R, hokg _ (.head _)⟩
          · exact ihg (k + 1) us (fun z hz => hih z (.tail _ hz)) (Nat.succ.inj hl) (fun z hz => hpg z (.tail _ hz)) (fun q hq => hokg q (.tail _ hq))
    rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]
    exact hlist 0 fs τs ih hlen hp_l hok_l
  | array _ es ih =>
    intro τ hp ⟨R, hok⟩
    obtain ⟨elemTy, len, rfl, _⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.1 _ es rfl
    have hp_l : ∀ f ∈ es, f.isPlain = true := fun f hf => by
      simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp; exact hp ⟨f, hf⟩
    have hok_l : ∀ f ∈ es, splitPendingArgOK R f elemTy = true ∨ splitPendingArgOKDag R f elemTy = true := fun f hf => by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨f, hf⟩ (List.mem_attach _ _))
    have hlist : ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ F' t', g.isPlain = true → (∃ R', splitPendingArgOK R' g t' = true ∨ splitPendingArgOKDag R' g t' = true) →
          ⊢@{IProp GF} SplitPendingValShrOnly krate L Γ_symB S γt F' g t') →
        (∀ g ∈ gs, g.isPlain = true) → (∀ g ∈ gs, splitPendingArgOK R g elemTy = true ∨ splitPendingArgOKDag R g elemTy = true) →
        ⊢@{IProp GF} SplitPendingValShrOnlyList krate L Γ_symB S γt F k gs (List.replicate gs.length elemTy) := by
      intro k gs; induction gs generalizing k with
      | nil => intro _ _ _; rw [SplitPendingValShrOnlyList.eq_def]; itrivial
      | cons g gs ihg =>
        intro hih hpg hokg; rw [List.length_cons, List.replicate_succ, SplitPendingValShrOnlyList.eq_def]
        isplitr
        · exact hih g (.head _) (F.atIdx k) elemTy (hpg g (.head _)) ⟨R, hokg g (.head _)⟩
        · exact ihg (k + 1) (fun z hz => hih z (.tail _ hz)) (fun z hz => hpg z (.tail _ hz)) (fun z hz => hokg z (.tail _ hz))
    rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]
    exact hlist 0 es ih hp_l hok_l
  | slice _ es ih =>
    intro τ hp ⟨R, hok⟩
    obtain ⟨elemTy, rfl⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.2 _ es rfl
    have hp_l : ∀ f ∈ es, f.isPlain = true := fun f hf => by
      simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp; exact hp ⟨f, hf⟩
    have hok_l : ∀ f ∈ es, splitPendingArgOK R f elemTy = true ∨ splitPendingArgOKDag R f elemTy = true := fun f hf => by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach _ _))
    have hlist : ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ F' t', g.isPlain = true → (∃ R', splitPendingArgOK R' g t' = true ∨ splitPendingArgOKDag R' g t' = true) →
          ⊢@{IProp GF} SplitPendingValShrOnly krate L Γ_symB S γt F' g t') →
        (∀ g ∈ gs, g.isPlain = true) → (∀ g ∈ gs, splitPendingArgOK R g elemTy = true ∨ splitPendingArgOKDag R g elemTy = true) →
        ⊢@{IProp GF} SplitPendingValShrOnlyList krate L Γ_symB S γt F k gs (List.replicate gs.length elemTy) := by
      intro k gs; induction gs generalizing k with
      | nil => intro _ _ _; rw [SplitPendingValShrOnlyList.eq_def]; itrivial
      | cons g gs ihg =>
        intro hih hpg hokg; rw [List.length_cons, List.replicate_succ, SplitPendingValShrOnlyList.eq_def]
        isplitr
        · exact hih g (.head _) (F.atIdx k) elemTy (hpg g (.head _)) ⟨R, hokg g (.head _)⟩
        · exact ihg (k + 1) (fun z hz => hih z (.tail _ hz)) (fun z hz => hpg z (.tail _ hz)) (fun z hz => hokg z (.tail _ hz))
    rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]
    exact hlist 0 es ih hp_l hok_l
  | _ => intro _ hp _; simp [SymVal.isPlain] at hp

noncomputable def spMaybeHiOwnRel
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (needMut : Bool) (F : BorShrFracMap) (v : SymVal) (τ : SymTy)
    (a_l1 : sc.ctx.carrier τ) (v_llbc : LLBCVal) : IProp GF :=
  SplitPendingValShrOnly sc.env.krate L Γ_symB S γt F v τ ∗
  if needMut then
    ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ = some H) (a_hi : H.HiTy),
      ⌜sc.bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.ownRel γt a_hi v_llbc
  else
    iprop(emp)

noncomputable def SpSymCoh
    (sc : CharonStateCtx T GF Eff pc krate fd) (Γ : SymValTypedEnv T GF Eff pc)
    (vals : SymValEnv sc.ctx) (σ : SymId) (τ' : SymTy) : Prop :=
  (∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ' = some H)
    (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ'),
    Γ.Binds σ H a_hi ∧ vals σ τ' = some a_l1 ∧ sc.bridge.rel τ' H hres a_l1 a_hi) ∨
  (∃ (elemTy' : SymTy) (len : Nat) (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? (.array elemTy' len) = some H)
    (a_hi : H.HiTy) (a_sl : sc.ctx.carrier (.slice elemTy')) (a_arr : sc.ctx.carrier (.array elemTy' len)),
    τ' = .slice elemTy' ∧ Γ.Binds σ H a_hi ∧ vals σ (.slice elemTy') = some a_sl ∧
    vals σ (.array elemTy' len) = some a_arr ∧ (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len ∧
    cast (sc.ctx.carrier_array elemTy' len) a_arr = cast (sc.ctx.carrier_slice elemTy') a_sl ∧
    sc.bridge.rel (.array elemTy' len) H hres a_arr a_hi)

theorem sp_borrowFree_extract
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    {srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes}
    (hstaticWf : SplitPendingStaticWf sc)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hsrCoh : CharonSlotResWitCoherent sc γt Ω env_exec wit srWit) :
    ∀ (needMut : Bool) (F : BorShrFracMap) (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
      {H_τ : HiTyRel T GF Eff pc},
      τ.hasBorrows = false →
      sc.env.resolve? τ = some H_τ →
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      SymBOrigTyOk sc.env.krate wit.Γ_symB v τ →
      (∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m v) →
      SpPlainLitOk v τ →
      (∀ σ τ', symValContainsSymTy σ τ' v → SpSymCoh sc wit.Γ env_exec.vals σ τ') →
      (∀ σ τ', symValContainsSymBTy σ τ' v → SymStateContainsEnvSymBTy Ω σ τ') →
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F v τ v_llbc ⊢@{IProp GF}
        ∃ a : sc.ctx.carrier τ,
          ⌜EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v τ a ∧
            SlotCarrierBridgeRel sc.env sc.ctx sc.bridge τ a⌝ ∗
          spMaybeHiOwnRel sc wit.L wit.Γ_symB wit.S γt needMut F v τ a v_llbc := by
  intro needMut F v; induction v using SymVal.ind generalizing F with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ | boxDerefPtr _ _ | borrowFake _ | variant _ _ _ _ _ =>
    intro τ _ _ _ _ ⟨_, hok⟩; rcases hok with h | h <;> cases τ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | loanMut ℓ_m ty_m =>
    intro _ _ _ _ _ _ _ hnlm; exact False.elim (hnlm ℓ_m ty_m .here)
  | borrowShr _ _ | borrowMut _ _ =>
    intro τ _ _ hnb _ ⟨_, hok⟩; cases τ <;> rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    all_goals simp [SymTy.hasBorrows] at hnb
  | bool b =>
    intro τ v_llbc H_τ _ hres _ ⟨_, hok⟩ _ _ _ _ _
    cases τ with
    | scalar s => cases s with
      | Bool =>
        have hHeq : H_τ = boolHiTyRel pc := by
          dsimp only [HiTypeEnv.resolve?] at hres; rw [resolveSymHiTyRel?_bool] at hres; cases hres; rfl
        subst hHeq
        refine (OwnValLoanFrac_bool_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F b v_llbc).1.trans ?_
        iintro %hv; subst hv
        have hbr : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge (.scalar .Bool) (cast sc.ctx.carrier_bool.symm b) := by
          intro H' h'; rw [hres] at h'; cases h'; exact ⟨b, (sc.bridge.rel_bool hres _ b).mpr (by simp)⟩
        iexists (cast sc.ctx.carrier_bool.symm b)
        isplitr; · ipureintro; exact ⟨.bool b, hbr⟩
        unfold spMaybeHiOwnRel; isplitr; · (rw [SplitPendingValShrOnly.eq_def]; itrivial)
        cases needMut
        · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
        · simp only [↓reduceIte]; iexists boolHiTyRel pc, hres, b
          isplitr; · ipureintro; exact (sc.bridge.rel_bool hres _ b).mpr (by simp)
          · rw [boolHiTyRel_ownRel]; ipureintro; rfl
      | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | int it n =>
    intro τ v_llbc H_τ _ hres _ ⟨_, hok⟩ _ _ hlit _ _
    cases τ with
    | scalar s => cases s with
      | Integer it' =>
        iintro Hfrac
        have heq_it : it = it' := by
          irevert Hfrac; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %h; exact h.1
        subst heq_it
        icases (OwnValLoanFrac_int_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F it it n v_llbc).1 $$ Hfrac with ⟨_, %hv⟩
        subst hv
        cases it with
        | Unsigned uty =>
          have hres0 := hres; dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_uint] at hres0
          unfold resolveUScalarHiTyRel? at hres0; dsimp only at hres0
          split at hres0 <;> try cases hres0
          rename_i hsz; split at hres0 <;> try cases hres0
          rename_i al hal; cases hres0
          simp only [SpPlainLitOk] at hlit
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hlit.2
          let u_hi : _root_.Aeneas.Std.UScalar ((Target.ptrSize T).bytesNat * 8) uty :=
            cast (congrArg (fun b => _root_.Aeneas.Std.UScalar b uty) sc.bridge.hptr64.symm) u
          have hval_eq : u_hi.val = n := (sp_cast_uScalar_val sc.bridge.hptr64.symm u).trans (_root_.Aeneas.Std.UScalar.ofInt?_val hu)
          have hrel_u : sc.bridge.rel (.scalar (.Integer (.Unsigned uty))) (uScalarHiTyRel pc uty al hsz hal) hres
              (cast (sc.ctx.carrier_uint uty).symm u) u_hi :=
            (sc.bridge.rel_uint uty al hsz hal hres _ u_hi).mpr (by simp; exact (_root_.Aeneas.Std.UScalar.ofInt?_val hu).trans hval_eq.symm)
          iexists (cast (sc.ctx.carrier_uint uty).symm u)
          isplitr; · ipureintro; exact ⟨.uint uty n u hu, fun H' h' => by rw [hres] at h'; cases h'; exact ⟨u_hi, hrel_u⟩⟩
          unfold spMaybeHiOwnRel; isplitr; · (rw [SplitPendingValShrOnly.eq_def]; itrivial)
          cases needMut
          · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
          · simp only [↓reduceIte]; iexists uScalarHiTyRel pc uty al hsz hal, hres, u_hi
            isplitr; · ipureintro; exact hrel_u
            · rw [uScalarHiTyRel_ownRel]; ipureintro; exact congrArg LLBCVal.int hval_eq.symm
        | Signed ity =>
          have hres0 := hres; dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_int] at hres0
          unfold resolveIScalarHiTyRel? at hres0; dsimp only at hres0
          split at hres0 <;> try cases hres0
          rename_i hsz; split at hres0 <;> try cases hres0
          rename_i al hal; cases hres0
          simp only [SpPlainLitOk] at hlit
          obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hlit.2
          let i_hi : _root_.Aeneas.Std.IScalar ((Target.ptrSize T).bytesNat * 8) ity :=
            cast (congrArg (fun b => _root_.Aeneas.Std.IScalar b ity) sc.bridge.hptr64.symm) i
          have hval_eq : i_hi.val = n := (sp_cast_iScalar_val sc.bridge.hptr64.symm i).trans (_root_.Aeneas.Std.IScalar.ofInt?_val hi)
          have hrel_i : sc.bridge.rel (.scalar (.Integer (.Signed ity))) (iScalarHiTyRel pc ity al hsz hal) hres
              (cast (sc.ctx.carrier_int ity).symm i) i_hi :=
            (sc.bridge.rel_sint ity al hsz hal hres _ i_hi).mpr (by simp; exact (_root_.Aeneas.Std.IScalar.ofInt?_val hi).trans hval_eq.symm)
          iexists (cast (sc.ctx.carrier_int ity).symm i)
          isplitr; · ipureintro; exact ⟨.sint ity n i hi, fun H' h' => by rw [hres] at h'; cases h'; exact ⟨i_hi, hrel_i⟩⟩
          unfold spMaybeHiOwnRel; isplitr; · (rw [SplitPendingValShrOnly.eq_def]; itrivial)
          cases needMut
          · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
          · simp only [↓reduceIte]; iexists iScalarHiTyRel pc ity al hsz hal, hres, i_hi
            isplitr; · ipureintro; exact hrel_i
            · rw [iScalarHiTyRel_ownRel]; ipureintro; exact congrArg LLBCVal.int hval_eq.symm
      | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | char c =>
    intro τ v_llbc H_τ _ hres _ ⟨_, hok⟩ _ _ _ _ _
    cases τ with
    | scalar s => cases s with
      | Char =>
        have hHeq : H_τ = charHiTyRel pc := by
          dsimp only [HiTypeEnv.resolve?] at hres; rw [resolveSymHiTyRel?_char] at hres; cases hres; rfl
        subst hHeq
        refine (OwnValLoanFrac_char_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F c v_llbc).1.trans ?_
        iintro %hv; subst hv
        have hrel_c : sc.bridge.rel (.scalar .Char) (charHiTyRel pc) hres (cast sc.ctx.carrier_char.symm c) c :=
          (sc.bridge.rel_char hres _ c).mpr (by simp)
        iexists (cast sc.ctx.carrier_char.symm c)
        isplitr; · ipureintro; exact ⟨.char c, fun H' h' => by rw [hres] at h'; cases h'; exact ⟨c, hrel_c⟩⟩
        unfold spMaybeHiOwnRel; isplitr; · (rw [SplitPendingValShrOnly.eq_def]; itrivial)
        cases needMut
        · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
        · simp only [↓reduceIte]; iexists charHiTyRel pc, hres, c
          isplitr; · ipureintro; exact hrel_c
          · rw [charHiTyRel_ownRel]; ipureintro; rfl
      | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | fnDef fp =>
    intro τ v_llbc H_τ _ hres _ ⟨_, hok⟩ _ _ hlit _ _
    cases τ with
    | fnDef fp' rs =>
      have hHeq : H_τ = fnDefHiTyRel pc := by
        dsimp only [HiTypeEnv.resolve?] at hres; rw [resolveSymHiTyRel?_fnDef] at hres; cases hres; rfl
      subst hHeq
      have hfp : fp = fp' := by simpa [SpPlainLitOk] using hlit
      refine (OwnValLoanFrac_fnDef_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F fp fp' rs v_llbc).1.trans ?_
      iintro %hv; subst hv
      have hrel_f : sc.bridge.rel (.fnDef fp' rs) (fnDefHiTyRel pc) hres (cast (sc.ctx.carrier_fnDef fp' rs).symm ()) () :=
        (sc.bridge.rel_fnDef fp' rs hres _ ()).mpr trivial
      iexists (cast (sc.ctx.carrier_fnDef fp' rs).symm ())
      isplitr; · ipureintro; exact ⟨.fnDef hfp (sc.ctx.carrier_fnDef fp' rs), fun H' h' => by rw [hres] at h'; cases h'; exact ⟨(), hrel_f⟩⟩
      unfold spMaybeHiOwnRel; isplitr; · (rw [SplitPendingValShrOnly.eq_def]; itrivial)
      cases needMut
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      · simp only [↓reduceIte]; iexists fnDefHiTyRel pc, hres, ()
        isplitr; · ipureintro; exact hrel_f
        · rw [fnDefHiTyRel_ownRel]; ipureintro; rfl
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | sym σ ty_s =>
    intro τ v_llbc H_τ _ hres _ ⟨_, hok⟩ _ _ _ hinΩ _
    have hty_eq : ty_s = τ := by
      rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
    subst hty_eq
    refine (OwnValLoanFrac_sym_of_resolve_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F σ ty_s ty_s v_llbc hres).1.trans ?_
    iintro ⟨%a_hi, %hb, Hown⟩
    have hnotArr : ∀ elemTy' len (H_arr : HiTyRel T GF Eff pc),
        ty_s = .slice elemTy' → sc.env.resolve? (.array elemTy' len) = some H_arr →
        ∀ a_hi', ¬ wit.Γ.Binds σ H_arr a_hi' := fun elemTy' len H_arr hteq hres_arr a_hi' hb_arr => by
      subst hteq
      have hsz_f : H_τ.semInterp.resolvedTy.pointee.layout.isSized = false := resolveSymHiTyRel?_slice_unsized hres
      have hsz_t : H_arr.semInterp.resolvedTy.pointee.layout.isSized = true := by
        dsimp only [HiTypeEnv.resolve?] at hres_arr; rw [resolveSymHiTyRel?_array] at hres_arr
        cases h_el : sc.env.resolve? elemTy' with
        | none => simp [h_el] at hres_arr
        | some H_el =>
          rw [h_el] at hres_arr; dsimp only at hres_arr
          split at hres_arr; · cases hres_arr | _ =>
            split at hres_arr; · cases hres_arr | _ => cases hres_arr; rfl
      rcases hb with ⟨b₁, hg1, rfl, _⟩; rcases hb_arr with ⟨b₂, hg2, rfl, _⟩
      rw [hg1] at hg2; cases hg2; rw [hsz_f] at hsz_t; cases hsz_t
    obtain ⟨H', hres', a_hi', a_l1, hb', hbr, hev⟩ :
        ∃ (H' : HiTyRel T GF Eff pc) (hres' : sc.env.resolve? ty_s = some H')
          (a_hi' : H'.HiTy) (a_l1 : sc.ctx.carrier ty_s),
          wit.Γ.Binds σ H' a_hi' ∧ sc.bridge.rel ty_s H' hres' a_l1 a_hi' ∧
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (.sym σ ty_s) ty_s a_l1 := by
      rcases hinΩ σ ty_s .sym with ⟨H', hres', a_hi', a_l1, hb', hget', hbr⟩ | ⟨elemTy', len, H_arr, hres_arr, a_hi', _, _, hτ, hb_arr, _⟩
      · exact ⟨H', hres', a_hi', a_l1, hb', hbr, .sym hget' (sp_eqUpToErasedRegions_refl ty_s) rfl⟩
      · exact absurd hb_arr (hnotArr elemTy' len H_arr hτ hres_arr a_hi')
    have ⟨rfl, rfl⟩ : H' = H_τ ∧ a_hi' = a_hi := by
      rcases hb with ⟨b₁, hg1, hH1, ha1⟩; rcases hb' with ⟨b₂, hg2, hH2, ha2⟩
      rw [hg1] at hg2; cases hg2; cases hH1.symm.trans hH2; exact ⟨rfl, ha2.symm.trans ha1⟩
    rw [hres'] at hres; cases hres
    iexists a_l1
    isplitr; · ipureintro; exact ⟨hev, fun H'' h'' => by rw [hres'] at h''; cases h''; exact ⟨a_hi, hbr⟩⟩
    unfold spMaybeHiOwnRel; isplitr; · (rw [SplitPendingValShrOnly.eq_def]; itrivial)
    cases needMut
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]; iexists H', hres', a_hi
      isplitr; · ipureintro; exact hbr
      · iexact Hown
  | symB σ ty_s =>
    intro τ v_llbc H_τ hnb hres _ ⟨_, hok⟩ hOrig _ _ _ hinΩB
    have hty_eq : ty_s = τ := by
      rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
    subst hty_eq
    rw [SymBOrigTyOk.eq_def] at hOrig
    iintro Hfrac
    icases (OwnValLoanFrac_symB_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F σ ty_s ty_s v_llbc).1 $$ Hfrac with
      ⟨%e, %hg, Hfr_e, Hin_e⟩
    have hor : e.origTy = ty_s := hOrig e hg
    have hcB := hinΩB σ ty_s .symB
    have hmem : Ω.containsSymB σ := by
      rcases hcB with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | ⟨A, hA, hr⟩
      · exact Or.inl ⟨x, v', hx, os_symValContainsEnvSymBTy_containsSymB hv'⟩
      · exact Or.inr (Or.inl ⟨u, v', hu, os_symValContainsEnvSymBTy_containsSymB hv'⟩)
      · rcases hr with ⟨ℓ_b, v_b, he, hm⟩ | ⟨ℓ_s, sn_s, he, hm⟩
        · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ_b v_b, he, os_symValContainsEnvSymBTy_containsSymB hm⟩⟩)
        · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ_s sn_s, he, os_symValContainsEnvSymBTy_containsSymB hm⟩⟩)
    have ⟨a_l1, hget_v, hev_e, hev_sB⟩ : ∃ a_l1 : sc.ctx.carrier ty_s,
        env_exec.vals σ ty_s = some a_l1 ∧
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB
          e.valSym ty_s a_l1 ∧
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals (.symB σ ty_s) ty_s a_l1 := by
      rcases hcoh.symBCoherent σ ty_s hcB with
        ⟨e', a_l1, heq_c, hg', hor', hget_v, hev_e⟩ | ⟨elemTy', len, e', _, _, _, hty_sl, _, _, _, _, _, _, _⟩
      · rw [hg] at hg'; injection hg' with rfl
        have hev' : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB
            e.valSym ty_s a_l1 := by subst hor; simpa using hev_e
        exact ⟨a_l1, hget_v, hev', .symB hget_v (sp_eqUpToErasedRegions_refl ty_s) rfl⟩
      · subst hty_sl; exact absurd (hsrCoh.symB_slice_orig σ elemTy' e hcB hg) (fun h_sl => by rw [h_sl] at hor; cases hor)
    have hsb_ok := hsrCoh.symB_ok σ hmem e hg
    have hok_e : e.valSym.isPlain = true ∧ boxDerefPtrPlacesInVal e.valSym = [] :=
      ⟨hsb_ok.2.2.2.1 (hor.symm ▸ hnb), hsb_ok.2.2.1⟩
    have hpl_sub : ∀ e' : SymBValEntry, wit.Γ_symB.get? σ = some e' →
        e'.valSym.isPlain = true ∧ boxDerefPtrPlacesInVal e'.valSym = [] ∧
        (ovsStripPatternsCore e'.origTy).eqUpToErasedRegions (ovsStripPatternsCore ty_s) = true := fun e' hg' => by
      rw [hg] at hg'; cases hg'
      exact ⟨hok_e.1, hok_e.2, by rw [hor]; exact sp_eqUpToErasedRegions_refl _⟩
    have hFr_tok : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt e.fracMap e.valSym ty_s v_llbc ⊢@{IProp GF}
        ∃ a_hi : H_τ.HiTy, ⌜sc.bridge.rel ty_s H_τ hres a_l1 a_hi⌝ ∗ H_τ.ownRel γt a_hi v_llbc := by
      let Ω_w : SymState :=
        { SymState.empty with
          anons := (Std.ExtTreeMap.empty : Std.ExtTreeMap LLBC.Unnamed SymVal compare).insert 0 e.valSym
          staticLoans := Ω.staticLoans }
      obtain ⟨hno_symB_cb, hno_symB, hno_shr, hno_res, hno_loan⟩ := oss_isPlain_no_symB_borrows hok_e.1
      have han_only : ∀ u v', Ω_w.getAnon? u = some v' → v' = e.valSym := fun u v' hu => by
        dsimp only [Ω_w, SymState.getAnon?, SymState.empty] at hu
        rw [Std.ExtTreeMap.getElem?_insert] at hu
        split at hu
        · simp only [Option.some.injEq] at hu; exact hu.symm
        · simp at hu
      let env_w : SymExecEnv sc.ctx := { env_exec with vals := wit.vals_symB }
      have coh_w : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω_w wit.Γ SymBValEnv.empty wit.S wit.L env_w :=
        { staticSigValid := hcoh.staticSigValid
          staticLoansWf := hcoh.staticLoansWf
          symCoherent := fun σ₀ τ' hs => by
            rcases hs with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩ | ⟨A, hA, _⟩
            · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
            · obtain rfl := han_only u v' hu
              exact hcoh.symBPlainSymCoherent σ e σ₀ τ' hmem hg (Or.inl hv)
            · simp [Ω_w, SymState.empty] at hA
          symBCoherent := fun σ₀ τ' hb => by
            exfalso; rcases hb with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩ | ⟨A, hA, _⟩
            · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
            · obtain rfl := han_only u v' hu; exact hno_symB σ₀ τ' hv
            · simp [Ω_w, SymState.empty] at hA
          symBPlainSymCoherent := fun _ _ _ _ _ hg' _ => by simp [SymBValEnv.get?, SymBValEnv.empty] at hg'
          symBInnerCoherent := fun _ _ _ hg' => by simp [SymBValEnv.get?, SymBValEnv.empty] at hg'
          pinCoherent := fun ℓ' snap _ _ _ _ ⟨h, hr⟩ _ => by
            exfalso; cases h with
            | localHole x _ => simp [SymHole.read?, Ω_w, SymState.getLocal?, SymState.empty] at hr
            | anonHole u C =>
              simp only [SymHole.read?] at hr
              cases hu : Ω_w.getAnon? u with | none => rw [hu] at hr; cases hr | some v' =>
                rw [hu] at hr; obtain rfl := han_only u v' hu
                have hc := containsLoan_plug C (.loanShr ℓ' snap) ℓ'
                rw [← SymValCtx.extract?_eq_some_iff.mp hr, hno_loan ℓ'] at hc; simp [SymVal.containsLoan] at hc
          sglobCoherent := hcoh.sglobCoherent
          shrLoanSnapEval := fun ℓ' ty_b _ hs => by
            exfalso; rcases hs with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩ | ⟨A, hA, _⟩
            · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
            · obtain rfl := han_only u v' hu; exact hno_shr ℓ' ty_b hv
            · simp [Ω_w, SymState.empty] at hA
          resLoanSnapEval := fun ℓ' ty_b _ hr => by
            exfalso; rcases hr with ⟨_, _, hx, _⟩ | ⟨u, v', hu, hv⟩
            · simp [Ω_w, SymState.getLocal?, SymState.empty] at hx
            · obtain rfl := han_only u v' hu; exact hno_res ℓ' ty_b hv }
      have heval_w : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_w env_w.vals e.valSym ty_s a_l1 :=
        oss_EvalSymVal_plain_irrel hok_e.1 hev_e
      have hSyms_w : ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ e.valSym → SymStateContainsEnvSymTy Ω_w σ₀ τ₀ := fun σ₀ τ₀ hs =>
        Or.inr (Or.inl ⟨0, e.valSym, by simp [Ω_w, SymState.getAnon?], hs⟩)
      refine (OwnValLoanFrac_congr_ctx (Γ_symB₁ := wit.Γ_symB) (Γ_symB₂ := SymBValEnv.empty) sc.env γt
        (fun _ _ => rfl) (fun _ _ => rfl) (fun σ₀ hs => by rw [hno_symB_cb σ₀] at hs; cases hs)
        (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl)).mp.trans ?_
      have hirr := ownValLoanFracCore_allowSymB_irrel sc.env wit.L wit.Γ SymBValEnv.empty wit.S γt e.fracMap e.valSym ty_s v_llbc hno_symB_cb
      unfold OwnValLoanFrac at *; rw [hirr]
      exact OwnValLoanFrac_evalSymVal_to_hiOwnRel sc.opaqueAdts sc.env sc.ctx sc.bridge hstaticWf.adtCoh
        sc.sglob sc.sglobSig Ω_w wit.Γ SymBValEnv.empty wit.S wit.L env_w γt coh_w
        hstaticWf.hEraseRes hstaticWf.hEraseCoh hstaticWf.hPatternTy hstaticWf.hTupResolves hstaticWf.hStructResolves
        hstaticWf.hEnumResolves heval_w hok_e.1 hok_e.2 hSyms_w e.fracMap v_llbc hres
    icases hFr_tok $$ Hfr_e with ⟨%a_hi, %hrel, Hown⟩
    iexists a_l1
    isplitr; · ipureintro; exact ⟨hev_sB, fun H' h' => by rw [hres] at h'; cases h'; exact ⟨a_hi, hrel⟩⟩
    unfold spMaybeHiOwnRel; isplitl [Hin_e]
    · rw [SplitPendingValShrOnly.eq_def, hg]
      isplitl; · iapply (sp_typedValShrTokBag_of_isPlain sc.env.krate wit.L wit.S γt (spEntryAllRegions sc.env.krate e) e.fracMap e.valSym e.origTy hok_e.1); itrivial
      · iapply OwnSymBInner_to_symBInnerTokBag; iexact Hin_e
    · cases needMut
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      · simp only [↓reduceIte]; iexists H_τ, hres, a_hi; isplitr; · ipureintro; exact hrel; · iexact Hown
  | box inner ih =>
    intro τ v_llbc H_τ hnb hres _ ⟨R, hok⟩ hOrig hnlm hlit hinΩ hinΩB
    cases τ with
    | box innerTy =>
      have hres0 := hres; dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_box] at hres0
      cases h_in : resolveSymHiTyRel? sc.env innerTy with
      | none => rw [h_in] at hres0; cases hres0
      | some H_in =>
        rw [h_in] at hres0; dsimp only at hres0; split at hres0 <;> cases hres0
        rename_i hsz
        cases v_llbc with
        | box p_heap iv =>
          refine (OwnValLoanFrac_box_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F inner innerTy p_heap iv).1.trans ?_
          have hnb_in : innerTy.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
          have hok_in : ∃ R', splitPendingArgOK R' inner innerTy = true ∨ splitPendingArgOKDag R' inner innerTy = true :=
            ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
          refine (ih F.atInner innerTy iv hnb_in h_in hok_in (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig)
            (fun ℓ_m ty_m hm => hnlm ℓ_m ty_m (.box hm)) (by simpa [SpPlainLitOk] using hlit)
            (fun σ τ' hs => hinΩ σ τ' (.box hs)) (fun σ τ' hs => hinΩB σ τ' (.box hs))).trans ?_
          iintro ⟨%a_in, %⟨hev_in, hbr_in⟩, Hmay⟩
          have hca : cast (sc.ctx.carrier_box innerTy) (cast (sc.ctx.carrier_box innerTy).symm a_in) = a_in := by simp
          iexists (cast (sc.ctx.carrier_box innerTy).symm a_in)
          isplitr
          · ipureintro; exact ⟨.box hev_in, sp_slotCarrierBridgeRel_box _ (by rw [hca]; exact hbr_in)⟩
          · unfold spMaybeHiOwnRel at Hmay ⊢
            icases Hmay with ⟨Hshr_in, Hmay⟩
            isplitl [Hshr_in]
            · rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; iexact Hshr_in
            · cases needMut
              · simp only [Bool.false_eq_true, ↓reduceIte] at Hmay ⊢; itrivial
              · simp only [↓reduceIte] at Hmay ⊢
                icases Hmay with ⟨%H_in', %h_in', %a_hi, %hrel_in, Hown_in⟩
                rw [h_in] at h_in'; cases h_in'
                iexists boxHiTyRel pc H_in hsz, hres, a_hi
                isplitr
                · ipureintro; exact (sc.bridge.rel_box innerTy H_in hsz h_in hres _ a_hi).mpr (by rw [hca]; exact hrel_in)
                · dsimp only [boxHiTyRel, boxHiTyRelWithSem, boxOwnRel]; iexact Hown_in
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple fs ih =>
    intro τ v_llbc H_τ hnb hres _ ⟨R, hok⟩ hOrig hnlm hlit hinΩ hinΩB
    obtain ⟨τs, rfl, hlen_f⟩ := (sp_splitPendingArgOK_container_shape hok).1 fs rfl
    cases v_llbc with
    | tuple vls =>
      have hsok_l : ∀ p ∈ fs.zip τs, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true := fun p hp => by
        have hzm : ∃ hx : p.1 ∈ fs, (⟨p.1, hx⟩, p.2) ∈ fs.attach.zip τs := by
          clear hnb hres hok hOrig hnlm hlit hinΩ hinΩB ih
          induction fs generalizing τs with | nil => cases hp | cons x xs ihx => cases τs with | nil => cases hp | cons y ys =>
            simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
            rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
            obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen_f); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
        rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
      cases τs with
      | nil =>
        cases fs with
        | cons _ _ => simp at hlen_f
        | nil =>
          have hHeq : H_τ = unitHiTyRel pc := by
            dsimp only [HiTypeEnv.resolve?] at hres; rw [resolveSymHiTyRel?_unit] at hres; cases hres; rfl
          subst hHeq
          refine (OwnValLoanFrac_unit_ownRel sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F v_llbc).trans ?_
          iintro Hown
          cases vls with
          | cons _ _ => dsimp only [unitHiTyRel, unitOwnRel] at Hown; irevert Hown; iintro %hf; cases hf
          | nil =>
            have hrel_u : sc.bridge.rel (.tuple []) (unitHiTyRel pc) hres (cast (sc.ctx.carrier_tuple []).symm ()) () :=
              (sc.bridge.rel_unit hres _ ()).mpr trivial
            iexists (cast (sc.ctx.carrier_tuple []).symm ())
            isplitr
            · ipureintro; exact ⟨.tuple .nil (sc.ctx.carrier_tuple []) rfl, fun H' h' => by rw [hres] at h'; cases h'; exact ⟨(), hrel_u⟩⟩
            · unfold spMaybeHiOwnRel; isplitr; · (rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; rw [SplitPendingValShrOnlyList.eq_def]; itrivial)
              cases needMut
              · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
              · simp only [↓reduceIte]; iexists unitHiTyRel pc, hres, (); isplitr; · ipureintro; exact hrel_u; · iexact Hown
      | cons t₀ ts₀ =>
        obtain ⟨fs_hi, tupSem, br, rfl, hres_fs⟩ := hstaticWf.hTupResolves (t₀ :: ts₀) H_τ (by simp) hres
        have hlist : ∀ (F' : BorShrFracMap) (k : Nat) (gs : List SymVal) (us : List SymTy) (vs_l : List LLBCVal) (fh : FieldHiList T GF Eff pc),
            (∀ g ∈ gs, ∀ F'' u vl' Hu, u.hasBorrows = false → sc.env.resolve? u = some Hu →
              (∃ R', splitPendingArgOK R' g u = true ∨ splitPendingArgOKDag R' g u = true) →
              SymBOrigTyOk sc.env.krate wit.Γ_symB g u → (∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) → SpPlainLitOk g u →
              (∀ σ τ', symValContainsSymTy σ τ' g → SpSymCoh sc wit.Γ env_exec.vals σ τ') →
              (∀ σ τ', symValContainsSymBTy σ τ' g → SymStateContainsEnvSymBTy Ω σ τ') →
              OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F'' g u vl' ⊢@{IProp GF}
                ∃ a : sc.ctx.carrier u, ⌜EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals g u a ∧
                  SlotCarrierBridgeRel sc.env sc.ctx sc.bridge u a⌝ ∗
                  spMaybeHiOwnRel sc wit.L wit.Γ_symB wit.S γt needMut F'' g u a vl') →
            ∀ (hfr_fh : FieldHiListResolved sc.env us fh),
              gs.length = us.length → (∀ u ∈ us, u.hasBorrows = false) →
              (∀ p ∈ gs.zip us, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true) →
              SymBOrigTyOkList sc.env.krate wit.Γ_symB gs us →
              (∀ g ∈ gs, ∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) → (∀ p ∈ gs.zip us, SpPlainLitOk p.1 p.2) →
              (∀ g ∈ gs, ∀ σ τ', symValContainsSymTy σ τ' g → SpSymCoh sc wit.Γ env_exec.vals σ τ') →
              (∀ g ∈ gs, ∀ σ τ', symValContainsSymBTy σ τ' g → SymStateContainsEnvSymBTy Ω σ τ') →
              ownValLoanFracListCore sc.env wit.L wit.Γ wit.Γ_symB wit.S γt true F' k gs us vs_l ⊢@{IProp GF}
                ∃ tup : rightProdType (us.map sc.ctx.carrier),
                  ⌜EvalSymValTuple krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals gs us tup ∧
                    (∀ p ∈ us.zip (unpackRightProd sc.ctx us tup), ∀ h : p.2.1 = p.1,
                      SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.1 (cast (congrArg sc.ctx.carrier h) p.2.2))⌝ ∗
                  SplitPendingValShrOnlyList sc.env.krate wit.L wit.Γ_symB wit.S γt F' k gs us ∗
                  if needMut then
                    ∃ b_hi : fh.HiTy, ⌜FieldHiListCarrierRel sc.env sc.ctx sc.bridge.rel us fh hfr_fh tup b_hi⌝ ∗ fh.ownRelList γt b_hi vs_l
                  else iprop(emp) := by
          intro F' k gs; induction gs generalizing k with
          | nil =>
            intro us vs_l fh _ hfr_fh hl _ _ _ _ _ _ _
            cases us with | cons _ _ => simp at hl | nil =>
              cases fh with | cons _ _ => cases hfr_fh | nil =>
                cases vs_l with | cons _ _ => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | nil =>
                  iintro _; iexists (); isplitr; · ipureintro; exact ⟨.nil, fun _ hp => by cases hp⟩
                  isplitr; · (rw [SplitPendingValShrOnlyList.eq_def]; itrivial)
                  cases needMut
                  · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
                  · simp only [↓reduceIte]; iexists (); isplitr; · ipureintro; trivial; · dsimp only [FieldHiList.ownRelList]; itrivial
          | cons g gs ihg =>
            intro us vs_l fh hih hfr_fh hl hnb_u hsok_u hO_u hnl_u hlit_u hsy_u hsb_u
            cases us with | nil => simp at hl | cons u us =>
              cases fh with | nil => cases hfr_fh | cons H_hd rest =>
                cases vs_l with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | cons v_hd vs_tl =>
                  rw [ownValLoanFracListCore.eq_def, SymBOrigTyOkList.eq_def] at hO_u ⊢
                  iintro ⟨Hhd, Htl⟩
                  have hfr_hd : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (F'.atIdx k) g u v_hd ⊣⊢@{IProp GF} _ := .rfl
                  icases (hih g (.head _) (F'.atIdx k) u v_hd H_hd (hnb_u u (.head _)) hfr_fh.1 ⟨R, hsok_u _ (.head _)⟩
                      hO_u.1 (fun ℓ_m ty_m hm => hnl_u g (.head _) ℓ_m ty_m hm) (hlit_u _ (.head _))
                      (fun σ τ' hs => hsy_u g (.head _) σ τ' hs) (fun σ τ' hs => hsb_u g (.head _) σ τ' hs)) $$ Hhd with
                    ⟨%a_hd, %⟨hev_hd, hbr_hd⟩, Hmay_hd⟩
                  icases (ihg (k + 1) us vs_tl rest (fun z hz => hih z (.tail _ hz)) hfr_fh.2 (Nat.succ.inj hl)
                      (fun z hz => hnb_u z (.tail _ hz)) (fun q hq => hsok_u q (.tail _ hq)) hO_u.2
                      (fun z hz => hnl_u z (.tail _ hz)) (fun q hq => hlit_u q (.tail _ hq))
                      (fun z hz => hsy_u z (.tail _ hz)) (fun z hz => hsb_u z (.tail _ hz))) $$ Htl with
                    ⟨%tup_tl, %⟨hev_tl, hbr_tl⟩, Hshr_tl, Hres_tl⟩
                  unfold spMaybeHiOwnRel at Hmay_hd
                  icases Hmay_hd with ⟨Hshr_hd, Hmay_hd⟩
                  cases us with
                  | nil =>
                    cases rest with | cons _ _ => cases hfr_fh.2 | nil =>
                      iexists a_hd; isplitr
                      · ipureintro; refine ⟨.single hev_hd, fun p hp h => ?_⟩
                        simp only [unpackRightProd, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hp
                        rcases hp with rfl; exact hbr_hd
                      isplitl [Hshr_hd Hshr_tl]; · (rw [SplitPendingValShrOnlyList.eq_def]; iframe Hshr_hd Hshr_tl)
                      cases needMut
                      · simp only [Bool.false_eq_true, ↓reduceIte] at Hmay_hd Hres_tl ⊢; itrivial
                      · simp only [↓reduceIte] at Hmay_hd Hres_tl ⊢
                        icases Hmay_hd with ⟨%H_hd', %hhd', %a_hi, %hrel_hd, Hown_hd⟩
                        rw [hfr_fh.1] at hhd'; cases hhd'
                        icases Hres_tl with ⟨%b_tl, %_, _⟩
                        iexists (a_hi, ()); isplitr; · ipureintro; exact hrel_hd
                        · dsimp only [FieldHiList.ownRelList]; isplitl [Hown_hd]; · iexact Hown_hd; · itrivial
                  | cons u₂ us₂ =>
                    cases rest with | nil => cases hfr_fh.2 | cons H₂ rest₂ =>
                      iexists (a_hd, tup_tl); isplitr
                      · ipureintro; refine ⟨.cons hev_hd hev_tl, fun p hp h => ?_⟩
                        simp only [unpackRightProd, List.zip_cons_cons, List.mem_cons] at hp
                        rcases hp with rfl | htl; exact hbr_hd; exact hbr_tl p htl h
                      isplitl [Hshr_hd Hshr_tl]; · (rw [SplitPendingValShrOnlyList.eq_def]; iframe Hshr_hd Hshr_tl)
                      cases needMut
                      · simp only [Bool.false_eq_true, ↓reduceIte] at Hmay_hd Hres_tl ⊢; itrivial
                      · simp only [↓reduceIte] at Hmay_hd Hres_tl ⊢
                        icases Hmay_hd with ⟨%H_hd', %hhd', %a_hi, %hrel_hd, Hown_hd⟩
                        rw [hfr_fh.1] at hhd'; cases hhd'
                        icases Hres_tl with ⟨%b_tl, %hrel_tl, Hown_tl⟩
                        iexists (a_hi, b_tl); isplitr; · ipureintro; exact ⟨hrel_hd, hrel_tl⟩
                        · dsimp only [FieldHiList.ownRelList]; iframe Hown_hd Hown_tl
        have hnb_l : ∀ u ∈ t₀ :: ts₀, u.hasBorrows = false := fun u hu => by
          simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnb
          exact hnb ⟨u, hu⟩
        have hlit_l : ∀ p ∈ fs.zip (t₀ :: ts₀), SpPlainLitOk p.1 p.2 := by
          rw [SpPlainLitOk.eq_def] at hlit; exact hlit.2
        refine (OwnValLoanFrac_tuple_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F fs (t₀ :: ts₀) vls).1.trans ?_
        iintro ⟨%⟨hl_fs, _⟩, Hlist⟩
        icases (hlist F 0 fs (t₀ :: ts₀) vls fs_hi (fun f hf => ih f hf) hres_fs hl_fs hnb_l hsok_l
            (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig)
            (fun f hf ℓ_m ty_m hm => hnlm ℓ_m ty_m (.tuple hf hm)) hlit_l
            (fun f hf σ τ' hs => hinΩ σ τ' (.tuple hf hs)) (fun f hf σ τ' hs => hinΩB σ τ' (.tuple hf hs))) $$ Hlist with
          ⟨%tup, %⟨hev_tup, hbr_tup⟩, Hshr_tup, Hres_tup⟩
        have hca : cast (sc.ctx.carrier_tuple (t₀ :: ts₀)) (cast (sc.ctx.carrier_tuple (t₀ :: ts₀)).symm tup) = tup := by simp
        cases needMut
        · simp only [Bool.false_eq_true, ↓reduceIte] at Hres_tup
          obtain ⟨b_hi, hb_hi⟩ := sp_fieldHiListCarrierRel_of_all_eval (t₀ :: ts₀) fs_hi hres_fs tup _ rfl hbr_tup
          have hrel_t : sc.bridge.rel (.tuple (t₀ :: ts₀)) (tupleHiTyRelWithSem fs_hi tupSem br) hres
              (cast (sc.ctx.carrier_tuple (t₀ :: ts₀)).symm tup) b_hi :=
            hstaticWf.adtCoh.tuple_pack_rel (t₀ :: ts₀) fs_hi tupSem br hres_fs hres tup b_hi hb_hi
          iexists (cast (sc.ctx.carrier_tuple (t₀ :: ts₀)).symm tup)
          isplitr
          · ipureintro; exact ⟨.tuple hev_tup (sc.ctx.carrier_tuple (t₀ :: ts₀)) rfl,
              fun H' h' => by rw [hres] at h'; cases h'; exact ⟨b_hi, hrel_t⟩⟩
          · unfold spMaybeHiOwnRel; isplitl [Hshr_tup]
            · rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; iexact Hshr_tup
            · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
        · simp only [↓reduceIte] at Hres_tup
          icases Hres_tup with ⟨%b_hi, %hrel_fs, Hown_fs⟩
          have hrel_t : sc.bridge.rel (.tuple (t₀ :: ts₀)) (tupleHiTyRelWithSem fs_hi tupSem br) hres
              (cast (sc.ctx.carrier_tuple (t₀ :: ts₀)).symm tup) b_hi :=
            hstaticWf.adtCoh.tuple_pack_rel (t₀ :: ts₀) fs_hi tupSem br hres_fs hres tup b_hi hrel_fs
          iexists (cast (sc.ctx.carrier_tuple (t₀ :: ts₀)).symm tup)
          isplitr
          · ipureintro; exact ⟨.tuple hev_tup (sc.ctx.carrier_tuple (t₀ :: ts₀)) rfl,
              fun H' h' => by rw [hres] at h'; cases h'; exact ⟨b_hi, hrel_t⟩⟩
          · unfold spMaybeHiOwnRel; isplitl [Hshr_tup]
            · rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; iexact Hshr_tup
            · simp only [↓reduceIte]; iexists tupleHiTyRelWithSem fs_hi tupSem br, hres, b_hi
              isplitr; · ipureintro; exact hrel_t; · dsimp only [tupleHiTyRelWithSem]; iexact Hown_fs
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | array et es ih =>
    intro τ v_llbc H_τ hnb hres _ ⟨R, hok⟩ hOrig hnlm hlit hinΩ hinΩB
    obtain ⟨elemTy, len, rfl, hlen⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.1 et es rfl
    have hres0 := hres; dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_array] at hres0
    cases h_el : resolveSymHiTyRel? sc.env elemTy with
    | none => rw [h_el] at hres0; cases hres0
    | some H_el =>
      rw [h_el] at hres0; dsimp only at hres0
      split at hres0 <;> try cases hres0
      rename_i elemSz elemAl helay
      split at hres0 <;> cases hres0
      rename_i hwf_arr
      cases v_llbc with
      | array vs =>
        have hnb_el : elemTy.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
        have hsok_l : ∀ f ∈ es, splitPendingArgOK R f elemTy = true ∨ splitPendingArgOKDag R f elemTy = true := fun f hf => by
          rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨f, hf⟩ (List.mem_attach _ _))
        have hlit_l : et.eqUpToRegions elemTy = true ∧ ∀ f ∈ es, SpPlainLitOk f elemTy := by rw [SpPlainLitOk.eq_def] at hlit; exact hlit
        have hlist : ∀ (k : Nat) (gs : List SymVal) (vs_l : List LLBCVal),
            (∀ g ∈ gs, ∀ F'' vl', g.hasBorrows = true ∨ True → True) →
            (∀ g ∈ gs, ∀ F'' vl',
              (∃ R', splitPendingArgOK R' g elemTy = true ∨ splitPendingArgOKDag R' g elemTy = true) →
              SymBOrigTyOk sc.env.krate wit.Γ_symB g elemTy → (∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) → SpPlainLitOk g elemTy →
              (∀ σ τ', symValContainsSymTy σ τ' g → SpSymCoh sc wit.Γ env_exec.vals σ τ') →
              (∀ σ τ', symValContainsSymBTy σ τ' g → SymStateContainsEnvSymBTy Ω σ τ') →
              OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F'' g elemTy vl' ⊢@{IProp GF}
                ∃ a : sc.ctx.carrier elemTy, ⌜EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals g elemTy a ∧
                  SlotCarrierBridgeRel sc.env sc.ctx sc.bridge elemTy a⌝ ∗
                  spMaybeHiOwnRel sc wit.L wit.Γ_symB wit.S γt needMut F'' g elemTy a vl') →
            (∀ g ∈ gs, splitPendingArgOK R g elemTy = true ∨ splitPendingArgOKDag R g elemTy = true) →
            SymBOrigTyOkList sc.env.krate wit.Γ_symB gs (List.replicate gs.length elemTy) →
            (∀ g ∈ gs, ∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) → (∀ g ∈ gs, SpPlainLitOk g elemTy) →
            (∀ g ∈ gs, ∀ σ τ', symValContainsSymTy σ τ' g → SpSymCoh sc wit.Γ env_exec.vals σ τ') →
            (∀ g ∈ gs, ∀ σ τ', symValContainsSymBTy σ τ' g → SymStateContainsEnvSymBTy Ω σ τ') →
            ownValLoanFracListCore sc.env wit.L wit.Γ wit.Γ_symB wit.S γt true F k gs (List.replicate gs.length elemTy) vs_l ⊢@{IProp GF}
              ∃ elems' : List (sc.ctx.carrier elemTy),
                ⌜elems'.length = gs.length ∧
                  EvalSymValList krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals gs elemTy elems' ∧
                  ∀ x ∈ elems', SlotCarrierBridgeRel sc.env sc.ctx sc.bridge elemTy x⌝ ∗
                SplitPendingValShrOnlyList sc.env.krate wit.L wit.Γ_symB wit.S γt F k gs (List.replicate gs.length elemTy) ∗
                if needMut then
                  ∃ xs_hi : List H_el.HiTy, ⌜List.Forall₂ (sc.bridge.rel elemTy H_el h_el) elems' xs_hi⌝ ∗
                    ([∗list] a_i; v_i ∈ xs_hi; vs_l, H_el.ownRel γt a_i v_i)
                else iprop(emp) := by
          intro k gs; induction gs generalizing k with
          | nil =>
            intro vs_l _ _ _ _ _ _ _ _; cases vs_l with | cons _ _ => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | nil =>
              iintro _; iexists []; isplitr; · ipureintro; exact ⟨rfl, .nil _, fun _ h => by cases h⟩
              isplitr; · (rw [SplitPendingValShrOnlyList.eq_def]; itrivial)
              cases needMut
              · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
              · simp only [↓reduceIte]; iexists []; isplitr; · ipureintro; exact .nil; · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
          | cons g gs ihg =>
            intro vs_l _ hih hsok' hO' hnl' hlit' hsy' hsb'
            rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hO' ⊢
            cases vs_l with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | cons v_hd vs_tl =>
              rw [List.length_cons, List.replicate_succ, ownValLoanFracListCore.eq_def]; iintro ⟨Hhd, Htl⟩
              icases (hih g (.head _) (F.atIdx k) v_hd ⟨R, hsok' g (.head _)⟩ hO'.1 (hnl' g (.head _))
                  (hlit' g (.head _)) (fun σ τ' hs => hsy' g (.head _) σ τ' hs) (fun σ τ' hs => hsb' g (.head _) σ τ' hs)) $$ Hhd with
                ⟨%a_hd, %⟨hev_hd, hbr_hd⟩, Hmay_hd⟩
              icases (ihg (k + 1) vs_tl (fun _ _ => trivial) (fun z hz => hih z (.tail _ hz)) (fun z hz => hsok' z (.tail _ hz)) hO'.2
                  (fun z hz => hnl' z (.tail _ hz)) (fun z hz => hlit' z (.tail _ hz))
                  (fun z hz => hsy' z (.tail _ hz)) (fun z hz => hsb' z (.tail _ hz))) $$ Htl with
                ⟨%elems_tl, %⟨hlen_tl, hev_tl, hbr_tl⟩, Hshr_tl, Hres_tl⟩
              unfold spMaybeHiOwnRel at Hmay_hd; icases Hmay_hd with ⟨Hshr_hd, Hmay_hd⟩
              iexists (a_hd :: elems_tl)
              isplitr
              · ipureintro; refine ⟨congrArg Nat.succ hlen_tl, .cons hev_hd hev_tl, fun x hx => ?_⟩
                rcases List.mem_cons.mp hx with rfl | hmem; exact hbr_hd; exact hbr_tl x hmem
              isplitl [Hshr_hd Hshr_tl]; · (rw [SplitPendingValShrOnlyList.eq_def]; iframe Hshr_hd Hshr_tl)
              · cases needMut
                · simp only [Bool.false_eq_true, ↓reduceIte] at Hmay_hd Hres_tl ⊢; itrivial
                · simp only [↓reduceIte] at Hmay_hd Hres_tl ⊢
                  icases Hmay_hd with ⟨%H_el', %hel', %a_hi, %hrel_hd, Hown_hd⟩
                  rw [show sc.env.resolve? elemTy = some H_el from h_el] at hel'; cases hel'
                  icases Hres_tl with ⟨%xs_tl, %hfa_tl, Hbig_tl⟩
                  iexists (a_hi :: xs_tl); isplitr; · ipureintro; exact .cons hrel_hd hfa_tl
                  · iapply (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mpr; iframe Hown_hd Hbig_tl
        refine (OwnValLoanFrac_array_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F et es elemTy len vs).1.trans ?_
        iintro ⟨_, Hlist⟩
        icases (hlist 0 es vs (fun _ _ => trivial)
            (fun f hf F'' vl' hsf hOf hnf hlf hsf1 hsf2 => ih f hf F'' elemTy vl' hnb_el h_el hsf hOf hnf hlf hsf1 hsf2)
            hsok_l (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig) (fun f hf ℓ_m ty_m hm => hnlm ℓ_m ty_m (.array hf hm))
            hlit_l.2 (fun f hf σ τ' hs => hinΩ σ τ' (.array hf hs)) (fun f hf σ τ' hs => hinΩB σ τ' (.array hf hs))) $$ Hlist with
          ⟨%elems', %⟨hlen_e, hev_l, hbr_l⟩, Hshr_l, Hres_l⟩
        have hca : cast (sc.ctx.carrier_array elemTy len) (cast (sc.ctx.carrier_array elemTy len).symm elems') = elems' := by simp
        iexists (cast (sc.ctx.carrier_array elemTy len).symm elems')
        isplitr
        · ipureintro
          refine ⟨.array hlit_l.1 hlen hev_l, ?_⟩
          exact sp_slotCarrierBridgeRel_array _ (by rw [hca, hlen_e, hlen]) (by rw [hca]; exact hbr_l)
        · unfold spMaybeHiOwnRel; isplitl [Hshr_l]
          · rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; iexact Hshr_l
          · cases needMut
            · simp only [Bool.false_eq_true, ↓reduceIte] at Hres_l ⊢; itrivial
            · simp only [↓reduceIte] at Hres_l ⊢
              icases Hres_l with ⟨%xs_hi, %hfa, Hbig⟩
              have hlen_xs : xs_hi.length = len := hfa.length_eq.symm.trans (hlen_e.trans hlen)
              iexists arrayHiTyRel H_el len elemSz elemAl helay hwf_arr, hres, ⟨xs_hi, hlen_xs⟩
              isplitr
              · ipureintro; exact (sc.bridge.rel_array elemTy len H_el elemSz elemAl helay hwf_arr h_el hres _ ⟨xs_hi, hlen_xs⟩).mpr (by rw [hca]; exact hfa)
              · unfold arrayHiTyRel arrayHiTyRelWithSem; dsimp only; iapply ovr_bigSepL2_to_arrayOwnRelList; iexact Hbig
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | slice et es ih =>
    intro τ v_llbc H_τ hnb hres _ ⟨R, hok⟩ hOrig hnlm hlit hinΩ hinΩB
    obtain ⟨elemTy, rfl⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.2 et es rfl
    have hres0 := hres; dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_slice] at hres0
    cases h_el : resolveSymHiTyRel? sc.env elemTy with
    | none => rw [h_el] at hres0; cases hres0
    | some H_el =>
      rw [h_el] at hres0; dsimp only at hres0
      split at hres0 <;> cases hres0
      rename_i hsz
      cases v_llbc with
      | slice vs =>
        have hnb_el : elemTy.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
        have hsok_l : ∀ f ∈ es, splitPendingArgOK R f elemTy = true ∨ splitPendingArgOKDag R f elemTy = true := fun f hf => by
          rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach _ _))
        have hlit_l : et.eqUpToRegions elemTy = true ∧ ∀ f ∈ es, SpPlainLitOk f elemTy := by rw [SpPlainLitOk.eq_def] at hlit; exact hlit
        have hlist : ∀ (k : Nat) (gs : List SymVal) (vs_l : List LLBCVal),
            (∀ g ∈ gs, ∀ F'' vl',
              (∃ R', splitPendingArgOK R' g elemTy = true ∨ splitPendingArgOKDag R' g elemTy = true) →
              SymBOrigTyOk sc.env.krate wit.Γ_symB g elemTy → (∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) → SpPlainLitOk g elemTy →
              (∀ σ τ', symValContainsSymTy σ τ' g → SpSymCoh sc wit.Γ env_exec.vals σ τ') →
              (∀ σ τ', symValContainsSymBTy σ τ' g → SymStateContainsEnvSymBTy Ω σ τ') →
              OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F'' g elemTy vl' ⊢@{IProp GF}
                ∃ a : sc.ctx.carrier elemTy, ⌜EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals g elemTy a ∧
                  SlotCarrierBridgeRel sc.env sc.ctx sc.bridge elemTy a⌝ ∗
                  spMaybeHiOwnRel sc wit.L wit.Γ_symB wit.S γt needMut F'' g elemTy a vl') →
            (∀ g ∈ gs, splitPendingArgOK R g elemTy = true ∨ splitPendingArgOKDag R g elemTy = true) →
            SymBOrigTyOkList sc.env.krate wit.Γ_symB gs (List.replicate gs.length elemTy) →
            (∀ g ∈ gs, ∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m g) → (∀ g ∈ gs, SpPlainLitOk g elemTy) →
            (∀ g ∈ gs, ∀ σ τ', symValContainsSymTy σ τ' g → SpSymCoh sc wit.Γ env_exec.vals σ τ') →
            (∀ g ∈ gs, ∀ σ τ', symValContainsSymBTy σ τ' g → SymStateContainsEnvSymBTy Ω σ τ') →
            ownValLoanFracListCore sc.env wit.L wit.Γ wit.Γ_symB wit.S γt true F k gs (List.replicate gs.length elemTy) vs_l ⊢@{IProp GF}
              ∃ elems' : List (sc.ctx.carrier elemTy),
                ⌜EvalSymValList krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals gs elemTy elems' ∧
                  ∀ x ∈ elems', SlotCarrierBridgeRel sc.env sc.ctx sc.bridge elemTy x⌝ ∗
                SplitPendingValShrOnlyList sc.env.krate wit.L wit.Γ_symB wit.S γt F k gs (List.replicate gs.length elemTy) ∗
                if needMut then
                  ∃ xs_hi : List H_el.HiTy, ⌜List.Forall₂ (sc.bridge.rel elemTy H_el h_el) elems' xs_hi⌝ ∗
                    ([∗list] a_i; v_i ∈ xs_hi; vs_l, H_el.ownRel γt a_i v_i)
                else iprop(emp) := by
          intro k gs; induction gs generalizing k with
          | nil =>
            intro vs_l _ _ _ _ _ _ _; cases vs_l with | cons _ _ => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | nil =>
              iintro _; iexists []; isplitr; · ipureintro; exact ⟨.nil _, fun _ h => by cases h⟩
              isplitr; · (rw [SplitPendingValShrOnlyList.eq_def]; itrivial)
              cases needMut
              · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
              · simp only [↓reduceIte]; iexists []; isplitr; · ipureintro; exact .nil; · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
          | cons g gs ihg =>
            intro vs_l hih hsok' hO' hnl' hlit' hsy' hsb'
            rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hO' ⊢
            cases vs_l with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf | cons v_hd vs_tl =>
              rw [List.length_cons, List.replicate_succ, ownValLoanFracListCore.eq_def]; iintro ⟨Hhd, Htl⟩
              icases (hih g (.head _) (F.atIdx k) v_hd ⟨R, hsok' g (.head _)⟩ hO'.1 (hnl' g (.head _))
                  (hlit' g (.head _)) (fun σ τ' hs => hsy' g (.head _) σ τ' hs) (fun σ τ' hs => hsb' g (.head _) σ τ' hs)) $$ Hhd with
                ⟨%a_hd, %⟨hev_hd, hbr_hd⟩, Hmay_hd⟩
              icases (ihg (k + 1) vs_tl (fun z hz => hih z (.tail _ hz)) (fun z hz => hsok' z (.tail _ hz)) hO'.2
                  (fun z hz => hnl' z (.tail _ hz)) (fun z hz => hlit' z (.tail _ hz))
                  (fun z hz => hsy' z (.tail _ hz)) (fun z hz => hsb' z (.tail _ hz))) $$ Htl with
                ⟨%elems_tl, %⟨hev_tl, hbr_tl⟩, Hshr_tl, Hres_tl⟩
              unfold spMaybeHiOwnRel at Hmay_hd; icases Hmay_hd with ⟨Hshr_hd, Hmay_hd⟩
              iexists (a_hd :: elems_tl)
              isplitr
              · ipureintro; refine ⟨.cons hev_hd hev_tl, fun x hx => ?_⟩
                rcases List.mem_cons.mp hx with rfl | hmem; exact hbr_hd; exact hbr_tl x hmem
              isplitl [Hshr_hd Hshr_tl]; · (rw [SplitPendingValShrOnlyList.eq_def]; iframe Hshr_hd Hshr_tl)
              · cases needMut
                · simp only [Bool.false_eq_true, ↓reduceIte] at Hmay_hd Hres_tl ⊢; itrivial
                · simp only [↓reduceIte] at Hmay_hd Hres_tl ⊢
                  icases Hmay_hd with ⟨%H_el', %hel', %a_hi, %hrel_hd, Hown_hd⟩
                  rw [show sc.env.resolve? elemTy = some H_el from h_el] at hel'; cases hel'
                  icases Hres_tl with ⟨%xs_tl, %hfa_tl, Hbig_tl⟩
                  iexists (a_hi :: xs_tl); isplitr; · ipureintro; exact .cons hrel_hd hfa_tl
                  · iapply (BigSepL2.bigSepL2_cons (PROP := IProp GF)).mpr; iframe Hown_hd Hbig_tl
        refine (OwnValLoanFrac_slice_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F et es elemTy vs).1.trans ?_
        iintro ⟨_, Hlist⟩
        icases (hlist 0 es vs
            (fun f hf F'' vl' hsf hOf hnf hlf hsf1 hsf2 => ih f hf F'' elemTy vl' hnb_el h_el hsf hOf hnf hlf hsf1 hsf2)
            hsok_l (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig) (fun f hf ℓ_m ty_m hm => hnlm ℓ_m ty_m (.slice hf hm))
            hlit_l.2 (fun f hf σ τ' hs => hinΩ σ τ' (.slice hf hs)) (fun f hf σ τ' hs => hinΩB σ τ' (.slice hf hs))) $$ Hlist with
          ⟨%elems', %⟨hev_l, hbr_l⟩, Hshr_l, Hres_l⟩
        have hca : cast (sc.ctx.carrier_slice elemTy) (cast (sc.ctx.carrier_slice elemTy).symm elems') = elems' := by simp
        iexists (cast (sc.ctx.carrier_slice elemTy).symm elems')
        isplitr
        · ipureintro
          refine ⟨.slice hlit_l.1 hev_l, ?_⟩
          exact sp_slotCarrierBridgeRel_slice _ (by rw [hca]; exact hbr_l)
        · unfold spMaybeHiOwnRel; isplitl [Hshr_l]
          · rw [SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]; dsimp only [ovsStripPatternsCore]; iexact Hshr_l
          · cases needMut
            · simp only [Bool.false_eq_true, ↓reduceIte] at Hres_l ⊢; itrivial
            · simp only [↓reduceIte] at Hres_l ⊢
              icases Hres_l with ⟨%xs_hi, %hfa, Hbig⟩
              iexists sliceHiTyRel H_el hsz, hres, xs_hi
              isplitr
              · ipureintro; exact (sc.bridge.rel_slice elemTy H_el hsz h_el hres _ xs_hi).mpr (by rw [hca]; exact hfa)
              · dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceOwnRel]; iexact Hbig
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf

theorem sp_borrowFree_to_arg
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (hstaticWf : SplitPendingStaticWf sc)
    (γt : LLBCThreadId) (L : LLBC.Loan → LLBC.Loan) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    {τ : SymTy} {t_sub : TyApp} {H : HiTyRel T GF Eff pc}
    (hcomp : SymTyAppCompat sc.env τ t_sub)
    (hres : sc.env.resolve? τ = some H)
    (hsized : isUnsizedTarget sc.env τ = false)
    (p_sub : MrPlace) (v_sub : LLBCVal) (F : BorShrFracMap) (v : SymVal) (a_l1 : sc.ctx.carrier τ) :
    (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_sub v_sub -∗
    spMaybeHiOwnRel sc L Γ_symB S γt true F v τ a_l1 v_sub -∗
      ∃ (mv : MrValue) (ty_mr : _root_.MiniRust.Ty),
        ⌜ty_mr = H.semInterp.resolvedTy.ty⌝ ∗
        liveOwnedPointeePts pc p_sub mv ty_mr ∗
        OwnBorrowFreeArg sc.env sc.ctx sc.bridge γt τ a_l1 mv ty_mr ∗
        SplitPendingValShrOnly sc.env.krate L Γ_symB S γt F v τ := by
  have hpoly := hstaticWf.hiEnvPoly τ t_sub H hcomp hres
  obtain ⟨rty, sz, al, hres_t, hlay_t⟩ := hcomp.sized_layout hsized
  obtain ⟨rty', hres_t', hty_eq, _⟩ := hpoly.1
  rw [hres_t] at hres_t'; cases hres_t'
  have hlay_H : H.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al) := by rwa [← hty_eq]
  have hsz_H : H.semInterp.resolvedTy.pointee.layout.isSized = true := by
    have hle := H.semInterp.tyWf.layout_eq
    rw [hlay_H] at hle; cases hle; rfl
  have hnsl : ∀ el, H.semInterp.resolvedTy.ty ≠ .Slice el := fun el heq => by
    rw [heq, Ty.layout?.eq_def] at hlay_H; simp at hlay_H
  unfold spMaybeHiOwnRel
  iintro Hpl ⟨Hshr, Hrel⟩
  simp only [↓reduceIte] at Hrel
  icases Hrel with ⟨%H', %hres', %a_hi, %hrel, Hown⟩
  rw [hres] at hres'; cases hres'
  ihave Hsem := ((hpoly.2 hsz_H).1 γt p_sub v_sub).1 $$ Hpl
  have Hhi : H.ownHiPlace γt p_sub a_hi v_sub ⊣⊢@{IProp GF} H.semInterp.ownPlace γt p_sub v_sub ∗ H.ownRel γt a_hi v_sub := .rfl
  icases (hi_load_val_hiPlace H γt p_sub a_hi v_sub hsz_H) $$ (Hhi.mpr ⟨Hsem, Hown⟩) with ⟨%mv, Hpts, _, Hval⟩
  iexists mv, H.semInterp.resolvedTy.ty
  isplitr; · ipureintro; rfl
  isplitl [Hpts]
  · unfold liveOwnedPointeePts
    cases htm : H.semInterp.resolvedTy.ty with
    | Slice el => exact absurd htm (hnsl el)
    | _ => iexact Hpts
  isplitl [Hval]
  · unfold OwnBorrowFreeArg; simp only [hres]
    iexists a_hi; isplitr; · ipureintro; exact ⟨rfl, hrel⟩; · iexact Hval
  · iexact Hshr

end SplitPendingDetachSection

/-! ## Section 2: Silent Kernel Sanity Canary (`private example`) -/

section SplitPendingSupplyCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example {sc : CharonStateCtx T GF Eff pc krate fd} (hstaticWf : SplitPendingStaticWf sc)
    (τ : SymTy) (h : τ.hasBorrows = true) : sc.env.resolve? τ = none :=
  hstaticWf.borrowsResolveNone τ _ h

end SplitPendingSupplyCanaries

end Aeneas.IrisWP
