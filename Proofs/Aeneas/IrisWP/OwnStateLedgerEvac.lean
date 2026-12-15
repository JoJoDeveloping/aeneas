/-
  Phase-2 Ghost Evacuation Lemmas (`evacuateComplSym`, `evacuateFreshSyms`, `evacuateFreshLoan`)
  for `CharonStateInterp` (`Aeneas.IrisWP.OwnStateLedgerEvac`, Milestone `M47` Part 1b / Phase 2).
-/
import Proofs.Aeneas.IrisWP.OwnStateLedgerCore
set_option autoImplicit false
set_option relaxedAutoImplicit false
local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero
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
section EvacAPI
variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
/-! ## Section 0: Helpers for Ghost `complSyms` Relocation -/
theorem os_complSymsShrFracSum_evac (krate : Crate) (Γ_symB Γ_symB' : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (complSyms : List SymId) (σ σ_ghost : SymId)
    (hΓ' : ∀ s ∈ complSyms, Γ_symB'.get? (if s == σ then σ_ghost else s) = Γ_symB.get? s) :
    complSymsShrFracSum krate Γ_symB' L ℓ_phys (complSyms.map fun s => if s == σ then σ_ghost else s) =
      complSymsShrFracSum krate Γ_symB L ℓ_phys complSyms := by
  unfold complSymsShrFracSum; rw [List.map_map]; congr 1
  apply List.map_congr_left; intro s hs; dsimp only [Function.comp_def]; rw [hΓ' s hs]
theorem os_complSymsTokBag_evac (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (complSyms : List SymId) (σ σ_ghost : SymId)
    (hΓ' : ∀ s ∈ complSyms, Γ_symB'.get? (if s == σ then σ_ghost else s) = Γ_symB.get? s) :
    ComplSymsTokBag krate L Γ_symB S γt complSyms ⊣⊢@{IProp GF}
      ComplSymsTokBag krate L Γ_symB' S γt (complSyms.map fun s => if s == σ then σ_ghost else s) := by
  unfold ComplSymsTokBag; rw [BigSepL.bigSepL_map]
  have hcongr : ∀ s ∈ complSyms, ComplSymTokEntry krate L Γ_symB S γt s =
      ComplSymTokEntry krate L Γ_symB' S γt (if s == σ then σ_ghost else s) := fun s hs => by
    unfold ComplSymTokEntry; rw [hΓ' s hs]
  suffices h : ∀ xs : List SymId, (∀ s ∈ xs, ComplSymTokEntry krate L Γ_symB S γt s =
      ComplSymTokEntry krate L Γ_symB' S γt (if s == σ then σ_ghost else s)) →
      ([∗list] x ∈ xs, ComplSymTokEntry krate L Γ_symB S γt x) ⊣⊢@{IProp GF}
        ([∗list] x ∈ xs, ComplSymTokEntry krate L Γ_symB' S γt (if x == σ then σ_ghost else x)) from
    h complSyms hcongr
  intro xs hxs; induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    refine (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ s => ComplSymTokEntry krate L Γ_symB S γt s)).trans
      (.trans (BI.sep_congr (BI.BiEntails.of_eq (hxs x (.head _))) (ih fun y hy => hxs y (.tail _ hy)))
        (BigSepL.bigSepL_cons (PROP := IProp GF)
          (Φ := fun _ s => ComplSymTokEntry krate L Γ_symB' S γt (if s == σ then σ_ghost else s))).symm)
theorem os_get?_eq_none_of_not_mem_fst {Γ_symB : SymBValEnv} {σ : SymId}
    (h : σ ∉ Γ_symB.map.toList.map Prod.fst) : Γ_symB.get? σ = none := by
  cases hg : Γ_symB.get? σ with
  | none => rfl
  | some e => exact False.elim (h (List.mem_map.mpr ⟨(σ, e), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hg, rfl⟩))
theorem os_val_containsSym_of_containsSymB {s : SymId} (v : SymVal)
    (h : v.containsSymB s = true) : v.containsSym s = true := by
  induction v using SymVal.ind with
  | symB _ _ => simpa [SymVal.containsSymB, SymVal.containsSym] using h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [SymVal.containsSymB, SymVal.containsSym] using ih (by simpa [SymVal.containsSymB] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨f, hf, ih f hf hcf⟩
  | _ => simp [SymVal.containsSymB] at h
theorem os_symStateContainsSymB_mem_allSyms {Ω : SymState} {s : SymId}
    (h : Ω.containsSymB s) : s ∈ Ω.allSyms := by
  apply (mem_allSyms_iff_containsSym Ω s).mpr
  rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hAc⟩
  · exact Or.inl ⟨x, v, hx, os_val_containsSym_of_containsSymB v hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, os_val_containsSym_of_containsSymB v hv⟩)
  · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hAc
    refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
    cases e with
    | borrowMut _ v | loanShr _ v =>
      simpa [AbsProjEntry.containsSymB, AbsProjEntry.containsSym] using os_val_containsSym_of_containsSymB v hce
    | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
      simpa [AbsProjEntry.containsSymB, AbsProjEntry.containsSym] using hce
    | _ => simp [AbsProjEntry.containsSymB] at hce
theorem os_containsSymB_implies_mem_allSyms {Ω : SymState} {s : SymId}
    (h : (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsSymB s = true) ∨
         (∃ u v, Ω.getAnon? u = some v ∧ v.containsSymB s = true) ∨
         (∃ A ∈ Ω.abs, ∃ e ∈ A.entries, ovsAbsEntryContainsSymB e s = true)) :
    s ∈ Ω.allSyms := by
  apply (mem_allSyms_iff_containsSym Ω s).mpr
  rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hce⟩
  · exact Or.inl ⟨x, v, hx, os_val_containsSym_of_containsSymB v hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, os_val_containsSym_of_containsSymB v hv⟩)
  · refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
    cases e with
    | borrowMut _ v | loanShr _ v =>
      simp only [ovsAbsEntryContainsSymB] at hce
      simp [AbsProjEntry.containsSym, os_val_containsSym_of_containsSymB v hce]
    | projBorrows _ _ _ =>
      simp only [ovsAbsEntryContainsSymB] at hce
      simpa [AbsProjEntry.containsSym] using hce
    | _ => simp [ovsAbsEntryContainsSymB] at hce
mutual
  theorem os_valSymBShrFracSum_congr_symB (ownsSnap : LLBC.Loan → Bool)
      {Γ_symB₁ Γ_symB₂ : SymBValEnv} (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
      ∀ v : SymVal, (∀ s, v.containsSymB s = true → Γ_symB₁.get? s = Γ_symB₂.get? s) →
        valSymBShrFracSum ownsSnap Γ_symB₁ L ℓ_phys v = valSymBShrFracSum ownsSnap Γ_symB₂ L ℓ_phys v
    | .symB s _, hΓ => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
      rw [hΓ s (by simp [SymVal.containsSymB])]
    | .loanShr _ snap, hΓ => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
      split
      · rfl
      · exact os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys snap
          (fun s hs => hΓ s (by simp [SymVal.containsSymB, hs]))
    | .box inner, hΓ | .borrowMut _ inner, hΓ => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
      exact os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys inner
        (fun s hs => hΓ s (by simp [SymVal.containsSymB, hs]))
    | .tuple fs, hΓ | .variant _ _ _ fs, hΓ | .array _ fs, hΓ | .slice _ fs, hΓ => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
      exact os_valSymBShrFracSumList_congr_symB ownsSnap L ℓ_phys fs fun f hf s hs => hΓ s (by
        simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨f, hf, hs⟩)
    | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _
    | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _
    | .borrowFake _, _ | .sym _ _, _ | .ignored _, _ => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
  termination_by v _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega
  theorem os_valSymBShrFracSumList_congr_symB (ownsSnap : LLBC.Loan → Bool)
      {Γ_symB₁ Γ_symB₂ : SymBValEnv} (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
      ∀ gs : List SymVal,
        (∀ g ∈ gs, ∀ s, g.containsSymB s = true → Γ_symB₁.get? s = Γ_symB₂.get? s) →
        valSymBShrFracSumList ownsSnap Γ_symB₁ L ℓ_phys gs =
          valSymBShrFracSumList ownsSnap Γ_symB₂ L ℓ_phys gs
    | [], _ => by simp [valSymBShrFracSumList.eq_def]
    | g :: gs, hgs => by
      rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only
      rw [os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys g (hgs g (.head _)),
        os_valSymBShrFracSumList_congr_symB ownsSnap L ℓ_phys gs (fun z hz => hgs z (.tail _ hz))]
  termination_by gs _ => (sizeOf gs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end
theorem os_absProjBorrowsShrFracSum_congr_symB (krate : Crate)
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (es : List AbsProjEntry)
    (hΓ : ∀ e ∈ es, ∀ s, ovsAbsEntryContainsSymB e s = true → Γ_symB₁.get? s = Γ_symB₂.get? s) :
    absProjBorrowsShrFracSum krate Γ_symB₁ L ℓ_phys es =
      absProjBorrowsShrFracSum krate Γ_symB₂ L ℓ_phys es := by
  unfold absProjBorrowsShrFracSum; congr 1; apply List.map_congr_left; intro e he
  cases e with
  | projBorrows s _ R => dsimp only; rw [hΓ (.projBorrows s _ R) he s (by simp [ovsAbsEntryContainsSymB])]
  | _ => rfl
theorem os_absEntriesSymBShrFracSum_congr_symB (ownsSnap : LLBC.Loan → Bool)
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, ∀ s, ovsAbsEntryContainsSymB e s = true → Γ_symB₁.get? s = Γ_symB₂.get? s) →
      absEntriesSymBShrFracSum ownsSnap Γ_symB₁ L es fs ℓ_phys =
        absEntriesSymBShrFracSum ownsSnap Γ_symB₂ L es fs ℓ_phys
  | [], _, _ | _, [], _ => by simp [absEntriesSymBShrFracSum]
  | e :: es, f :: fs, hΓ => by
    rw [absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_cons,
      os_absEntriesSymBShrFracSum_congr_symB ownsSnap L ℓ_phys es fs (fun g hg => hΓ g (.tail _ hg))]
    congr 1; cases e with
    | borrowMut _ v =>
      cases f with
      | sub _ =>
        cases v with
        | ignored _ => rfl
        | _ =>
          exact os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys _
            (fun s hs => hΓ (.borrowMut _ _) (.head _) s (by simpa [ovsAbsEntryContainsSymB] using hs))
      | _ => cases v <;> rfl
    | loanShr _ snap =>
      cases f with
      | sub _ =>
        dsimp only [absEntrySymBShrFracVal]; split ; { rfl }
        exact os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys snap
          (fun s hs => hΓ (.loanShr _ _) (.head _) s (by simpa [ovsAbsEntryContainsSymB] using hs))
      | _ => rfl
    | _ => cases f <;> rfl
theorem os_stateShrFracSumPhys_evac
    (ownsSnap : LLBC.Loan → Bool) (krate : Crate) (Ω : SymState)
    (Γ_symB Γ_symB' : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (ℓ_phys : LLBC.Loan) (complSyms : List SymId)
    (σ σ_ghost : SymId)
    (hΓ_active : ∀ s ∈ Ω.allSyms, Γ_symB'.get? s = Γ_symB.get? s)
    (hΓ_comp : ∀ s ∈ complSyms, Γ_symB'.get? (if s == σ then σ_ghost else s) = Γ_symB.get? s) :
    stateShrFracSumPhys ownsSnap krate Ω Γ_symB' L F_loc F_anon F_abs ℓ_phys
        (complSyms.map fun s => if s == σ then σ_ghost else s) =
      stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms := by
  unfold stateShrFracSumPhys
  rw [os_complSymsShrFracSum_evac krate Γ_symB Γ_symB' L ℓ_phys complSyms σ σ_ghost hΓ_comp]
  congr 1; congr 1
  · congr 1
    · refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, s⟩ hm => ?_
      cases s with
      | dead _ => rfl
      | live v =>
        dsimp only
        have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
        rw [os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys v (fun s' hs' =>
          hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inl ⟨x, v, hx, hs'⟩)))]
    · refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => ?_
      dsimp only
      have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
      rw [os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys v (fun s' hs' =>
        hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inl ⟨u, v, hu, hs'⟩))))]
  · refine os_rat_sum_eq Ω.abs _ _ fun A hA => ?_
    rw [os_absProjBorrowsShrFracSum_congr_symB krate L ℓ_phys A.entries (fun e he s' hs' =>
          hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs'⟩)))),
        os_absEntriesSymBShrFracSum_congr_symB ownsSnap L ℓ_phys A.entries (F_abs A.id) (fun e he s' hs' =>
          hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs'⟩))))]
theorem os_rootShrShadowed_evac
    (krate : Crate) (ownsSnap : LLBC.Loan → Bool) (Ω : SymState)
    (Γ_symB Γ_symB' : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (ℓ_root ℓ_phys : LLBC.Loan) (complSyms : List SymId)
    (σ σ_ghost : SymId)
    (hΓ_active : ∀ s ∈ Ω.allSyms, Γ_symB'.get? s = Γ_symB.get? s)
    (hΓ_comp : ∀ s ∈ complSyms, Γ_symB'.get? (if s == σ then σ_ghost else s) = Γ_symB.get? s)
    (hsh : RootShrShadowed krate ownsSnap Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms) :
    RootShrShadowed krate ownsSnap Ω Γ_symB' L F_loc F_anon F_abs ℓ_root ℓ_phys
      (complSyms.map fun s => if s == σ then σ_ghost else s) := by
  have heq_sym : ∀ ℓ_v, stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB' F_loc F_anon F_abs ℓ_v
        (complSyms.map fun s => if s == σ then σ_ghost else s) =
      stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB F_loc F_anon F_abs ℓ_v complSyms := fun ℓ_v =>
    os_stateShrFracSumPhys_evac (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB Γ_symB' id F_loc F_anon F_abs
      ℓ_v complSyms σ σ_ghost hΓ_active hΓ_comp
  obtain ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩ := hsh
  refine ⟨⟨fun x v hx => ?_, fun u v hu => ?_, fun A hA => ?_, ?_⟩,
    ⟨fun ℓ_v hne hL => ?_, hr⟩⟩
  · rw [os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys v (fun s' hs' =>
      hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inl ⟨x, v, hx, hs'⟩)))]; exact hl x v hx
  · rw [os_valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys v (fun s' hs' =>
      hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inl ⟨u, v, hu, hs'⟩))))]; exact ha u v hu
  · rw [os_absProjBorrowsShrFracSum_congr_symB krate L ℓ_phys A.entries (fun e he s' hs' =>
        hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs'⟩)))),
      os_absEntriesSymBShrFracSum_congr_symB ownsSnap L ℓ_phys A.entries (F_abs A.id) (fun e he s' hs' =>
        hΓ_active s' (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs'⟩))))]
    exact hab A hA
  · rw [os_complSymsShrFracSum_evac krate Γ_symB Γ_symB' L ℓ_phys complSyms σ σ_ghost hΓ_comp]; exact hcp
  · rw [heq_sym ℓ_v]; exact hs ℓ_v hne hL
private theorem os_evac_containsSymB_false_of_hasNoSymB :
    ∀ (v : SymVal), v.hasNoSymB = true → ∀ σ, v.containsSymB σ = false
  | .symB _ _, h, _ => by simp [SymVal.hasNoSymB] at h
  | .borrowMut _ inner, h, σ | .loanShr _ inner, h, σ | .box inner, h, σ => by
    simpa [SymVal.containsSymB] using os_evac_containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .tuple fs, h, σ | .variant _ _ _ fs, h, σ | .array _ fs, h, σ | .slice _ fs, h, σ => by
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
    simp only [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _
    have hno : f.hasNoSymB = true := by
      cases hb : f.hasNoSymB with | true => rfl | false => have := h ⟨f, hf⟩ (List.mem_attach _ _); simp [hb] at this
    rw [os_evac_containsSymB_false_of_hasNoSymB f hno σ]; decide
  | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _ | .boxDerefPtr _ _, _, _ | .bot _, _, _
  | .loanMut _ _, _, _ | .borrowShr _ _, _, _ | .borrowRes _ _, _, _ | .borrowFake _, _, _ | .sym _ _, _, _ | .ignored _, _, _ => by
    simp [SymVal.containsSymB]
termination_by v => sizeOf v
/-! ## Section 1: Ghost Relocation of Retired `complSyms` (`CharonStateInterp_evacuateComplSym`) -/
/-- Relocate any retired `σ ∈ wit.complSyms` colliding with a fresh `.symB σ` (`hfresh : Ω.SymFresh σ`)
    to a fresh ghost id `σ_ghost`, preserving `Ω`, `env_exec`, `L`, `S`, `vals_symB`, `anonTy?`,
    `anonApp?`, `F_loc`, `F_anon`, `F_abs`, `dynStatRes`, `localShrSide`, `absShrSide`, and `extPin`. -/
theorem CharonStateInterpBody_evacuateComplSym_uncond (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState)
    (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec) (σ : SymId)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) (avoid : List SymId := []) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω env_exec,
        ⌜σ ∉ wit'.complSyms ∧ wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.vals_symB = wit.vals_symB ∧
          wit'.S = wit.S ∧ wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧ wit'.F_abs = wit.F_abs ∧
          wit'.F_abs_free = wit.F_abs_free ∧ wit'.callShrBag ≍ wit.callShrBag ∧
          wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧ wit'.U = wit.U ∧
          wit'.slotRes = wit.slotRes ∧ wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧
          wit'.extShrRetired = wit.extShrRetired ∧
          wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
          wit'.localShrSide = wit.localShrSide ∧ wit'.absShrSide = wit.absShrSide ∧
          wit'.placePin = wit.placePin ∧ wit'.extShrLoans = wit.extShrLoans ∧
          (∀ x ∈ avoid, x ∉ wit.complSyms → x ∉ wit'.complSyms)⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  by_cases hmem : σ ∈ wit.complSyms
  · let gKeys := wit.Γ_symB.map.toList.map Prod.fst
    let gFreeKeys := wit.Γ_symB_free.map.toList.map Prod.fst
    let subpinSyms := wit.callShrBag.subpins.map (·.σ)
    let snapSyms := wit.ledger.entries.flatMap fun e => symBsInVal e.snap
    let allUsed := Ω.allSyms ++ wit.complSyms ++ gKeys ++ gFreeKeys ++ subpinSyms ++ (snapSyms ++ avoid)
    let σ_ghost : SymId := listMaxNat allUsed + 1
    have hlt : listMaxNat allUsed < σ_ghost := Nat.lt_succ_self _
    have hnot_all := not_mem_of_listMaxNat_lt hlt
    have hng_avoid : ∀ x ∈ avoid, σ_ghost ≠ x := fun x hx heq =>
      hnot_all (heq ▸ List.mem_append_right _ (List.mem_append_right _ hx))
    have hng_Ω : σ_ghost ∉ Ω.allSyms := fun h => hnot_all (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))))
    have hng_comp : σ_ghost ∉ wit.complSyms := fun h => hnot_all (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))
    have hng_gkeys : σ_ghost ∉ gKeys := fun h => hnot_all (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))
    have hng_gFreeKeys : σ_ghost ∉ gFreeKeys := fun h => hnot_all (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
    have hng_subpins : ∀ s ∈ wit.callShrBag.subpins, s.σ ≠ σ_ghost := fun s hs heq => hnot_all (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, heq⟩)))
    have hne_σ_ghost : σ_ghost ≠ σ := fun heq => hng_comp (heq ▸ hmem)
    let complSyms' := wit.complSyms.map fun s => if s == σ then σ_ghost else s
    let Γ_symB' := match wit.Γ_symB.get? σ with | some e => wit.Γ_symB.insert σ_ghost e | none => wit.Γ_symB
    let Γ_symB_free' := match wit.Γ_symB.get? σ with | some e => wit.Γ_symB_free.insert σ_ghost e | none => wit.Γ_symB_free
    have hnot_mem' : σ ∉ complSyms' := by
      intro hc; rw [List.mem_map] at hc; rcases hc with ⟨s₀, _, heq⟩
      by_cases hs : s₀ = σ
      · simp only [hs, beq_self_eq_true, ↓reduceIte] at heq; exact hne_σ_ghost heq
      · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte] at heq; exact hs heq
    have hΓ_ne_ghost : ∀ s, s ≠ σ_ghost → Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hne => by
      dsimp only [Γ_symB']; cases wit.Γ_symB.get? σ with | none => rfl | some e => exact SymBValEnv.get?_insert_ne wit.Γ_symB hne e
    have hΓ_free_ne_ghost : ∀ s, s ≠ σ_ghost → Γ_symB_free'.get? s = wit.Γ_symB_free.get? s := fun s hne => by
      dsimp only [Γ_symB_free']; cases wit.Γ_symB.get? σ with | none => rfl | some e => exact SymBValEnv.get?_insert_ne wit.Γ_symB_free hne e
    have hΓ_active : ∀ s ∈ Ω.allSyms, Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs =>
      hΓ_ne_ghost s (fun heq => hng_Ω (heq ▸ hs))
    have hΓ_free_active : ∀ s ∈ Ω.allSyms, Γ_symB_free'.get? s = wit.Γ_symB_free.get? s := fun s hs =>
      hΓ_free_ne_ghost s (fun heq => hng_Ω (heq ▸ hs))
    have hΓ_comp : ∀ s ∈ wit.complSyms,
        Γ_symB'.get? (if s == σ then σ_ghost else s) = wit.Γ_symB.get? s := fun s hs => by
      by_cases hsq : s = σ
      · rw [hsq]; simp only [beq_self_eq_true, ↓reduceIte]; dsimp only [Γ_symB']
        cases hget : wit.Γ_symB.get? σ with
        | none => exact os_get?_eq_none_of_not_mem_fst hng_gkeys
        | some e => exact SymBValEnv.get?_insert_self wit.Γ_symB σ_ghost e
      · simp only [beq_false_of_ne hsq, Bool.false_eq_true, ↓reduceIte]
        exact hΓ_ne_ghost s (fun heq => hng_comp (heq ▸ hs))
    let trLed : ∀ e ∈ wit.ledger.entries, LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ Γ_symB' wit.S γt Ω
        wit.F_loc wit.F_anon wit.F_abs complSyms' := fun e _ =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
        F_snap := e.F_snap, ownSnapRel := e.ownSnapRel, hosted := e.hosted, hL := e.hL, hS := e.hS
        hsnap_noLoans := e.hsnap_noLoans, hsnap_noBdp := e.hsnap_noBdp, howns_noBor := e.howns_noBor
        hsum := by
          rw [os_stateShrFracSumPhys_evac wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB Γ_symB'
            wit.L wit.F_loc wit.F_anon wit.F_abs e.ℓ_phys wit.complSyms σ σ_ghost hΓ_active hΓ_comp]
          exact e.hsum
        hshadow := os_rootShrShadowed_evac sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB Γ_symB'
          wit.L wit.F_loc wit.F_anon wit.F_abs e.ℓ_root e.ℓ_phys wit.complSyms σ σ_ghost hΓ_active hΓ_comp e.hshadow
        unshareWand := e.unshareWand
        ownSnapToFrac := fun v' => by
          have hsn_in := os_localLedgerEntry_snap_syms_in_state e
          refine (e.ownSnapToFrac v').trans (OwnValLoanFrac_congr_ctx sc.env γt (fun _ _ => rfl) (fun _ _ => rfl)
            (fun σ₀ hs₀ => (hΓ_active σ₀ (hsn_in.2.1 σ₀ hs₀)).symm)
            (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
            (fun _ _ => rfl) (fun _ _ => rfl)).1 }
    obtain ⟨ledger', hLedgerTrans, hsn_eq, hled_entries⟩ := os_localLedger_transport_full wit.ledger
      trLed (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => h)
    iintro Hbody
    unfold CharonStateInterpBody
    icases Hbody with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
      #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    have hdag_repack : ([∗list] A ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
      iintro Hlist; unfold InterpAbsDag; isplitr
      · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩
      · iexact Hlist
    ihave Hdag0 := hdag_repack $$ HdagL
    obtain ⟨absLedger', hAbsTrans, habs_entries⟩ := wit.absLedger.transport_congr_full
      (L₂ := wit.L) (Γ_symB₂ := Γ_symB') (S₂ := wit.S) (Ω₂ := Ω)
      (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
      (shrReqs₂ := wit.shrReqs) (complSyms₂ := complSyms')
      (fun _ h => h) (fun e _ => e.hL) (fun e _ => e.hS) (fun e _ _ => e.hosted) (fun e _ => e.hq_tot)
      (fun e _ => congrArg (· + _) (os_stateShrFracSumPhys_evac (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB Γ_symB'
        id wit.F_loc wit.F_anon wit.F_abs e.ℓ_root wit.complSyms σ σ_ghost hΓ_active hΓ_comp))
    have hqret' : ∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true := fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_entries e' he'; exact hqret e he
    have hlocSide' : wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) :=
      hlocSide.transport_ledger fun e' he' => by
        obtain ⟨e, he, rfl⟩ := hled_entries e' he'
        exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit.callShrBag.addrPins) :=
      AbsShrSidecar.Covers.of_addrPins (fun p hp => by
        simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
        obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_entries e' he'
        obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.lookup (List.mem_map_of_mem he)
        exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩) habsSide.2
    have hsymBFree' : CallShrWandsBag.symBFreeCoherent Γ_symB' Γ_symB_free' wit.callShrBag := by
      refine ⟨hsymBFree.1, hsymBFree.2.1, fun s => ⟨fun hno => ?_, fun sub hsub heq => ?_⟩⟩
      · by_cases hsg : s = σ_ghost
        · subst hsg; dsimp only [Γ_symB', Γ_symB_free']
          cases hget : wit.Γ_symB.get? σ with
          | none =>
            exact (os_get?_eq_none_of_not_mem_fst hng_gFreeKeys).trans
              (os_get?_eq_none_of_not_mem_fst hng_gkeys).symm
          | some e =>
            exact (SymBValEnv.get?_insert_self wit.Γ_symB_free σ_ghost e).trans
              (SymBValEnv.get?_insert_self wit.Γ_symB σ_ghost e).symm
        · rw [hΓ_free_ne_ghost s hsg, hΓ_ne_ghost s hsg]
          exact (hsymBFree.2.2 s).1 hno
      · have hne : s ≠ σ_ghost := fun h0 => hng_subpins sub hsub (heq.trans h0)
        rw [hΓ_ne_ghost s hne, hΓ_free_ne_ghost s hne]
        exact (hsymBFree.2.2 s).2 sub hsub heq
    have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wit.Γ Γ_symB' wit.S wit.L env_exec wit.vals_symB wit.extShrLoans :=
      { hcoh with
        symBCoherent := fun s τ' hc => by
          have hmem_s : s ∈ Ω.allSyms := by
            rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨A, hA, ⟨ℓ, v, hbm, hs⟩ | ⟨ℓ, snap, hsn, hs⟩⟩
            · exact os_containsSymB_implies_mem_allSyms (Or.inl ⟨x, v, hx, os_containsSymB_of_symValContains hs⟩)
            · exact os_containsSymB_implies_mem_allSyms (Or.inr (Or.inl ⟨u, v, hu, os_containsSymB_of_symValContains hs⟩))
            · exact os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, .borrowMut ℓ v, hbm,
                by simpa [ovsAbsEntryContainsSymB] using os_containsSymB_of_symValContains hs⟩))
            · exact os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, .loanShr ℓ snap, hsn,
                by simpa [ovsAbsEntryContainsSymB] using os_containsSymB_of_symValContains hs⟩))
          rcases hcoh.symBCoherent s τ' hc with
            ⟨e, a_l1, heq, hget, heq_orig, hvis, hev⟩ |
            ⟨elemTy', len, e, a_sl, a_arr, heq, rfl, heq_orig, hget, hsl, harr, hlen, hca, hev⟩
          · exact Or.inl ⟨e, a_l1, heq, (hΓ_active s hmem_s).trans hget, heq_orig, hvis, hev⟩
          · exact Or.inr ⟨elemTy', len, e, a_sl, a_arr, heq, rfl, heq_orig, (hΓ_active s hmem_s).trans hget,
              hsl, harr, hlen, hca, hev⟩
        symBPlainSymCoherent := fun σ_b e s τ₀ hΩ hget hcs =>
          hcoh.symBPlainSymCoherent σ_b e s τ₀ hΩ
            ((hΓ_active σ_b (os_symStateContainsSymB_mem_allSyms hΩ)).symm.trans hget) hcs
        symBInnerCoherent := fun σ_b e hΩ hget =>
          hcoh.symBInnerCoherent σ_b e hΩ ((hΓ_active σ_b (os_symStateContainsSymB_mem_allSyms hΩ)).symm.trans hget) }
    have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ Γ_symB' wit.vals_symB env_exec :=
      ⟨hsbLeaf.1, hsbLeaf.2.1, fun s e hs hg =>
        hsbLeaf.2.2 s e hs ((hΓ_active s (os_symStateContainsSymB_mem_allSyms hs)).symm.trans hg)⟩
    have hpin_all' : AllShrRefLoansPinned Ω Γ_symB' wit.S wit.L (ledger'.entries.map (·.snap)) complSyms' := by
      refine ⟨hpin_all.1, hpin_all.2.1, hpin_all.2.2.1, fun s e hc hg => ?_, hsn_eq ▸ hpin_all.2.2.2.2⟩
      rcases hc with hsΩ | hs_comp
      · have hm := os_symStateContainsSymB_mem_allSyms hsΩ
        exact hpin_all.2.2.2.1 s e (Or.inl hsΩ) ((hΓ_active s hm).symm.trans hg)
      · rw [List.mem_map] at hs_comp
        rcases hs_comp with ⟨s₀, hs₀, rfl⟩
        exact hpin_all.2.2.2.1 s₀ e (Or.inr hs₀) ((hΓ_comp s₀ hs₀).symm.trans hg)
    ihave Hdag' := (InterpAbsDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB Γ_symB' wit.S wit.S
        (fun _ _ => rfl) hsr_d) $$ Hdag0
    let wit' : CharonStateWit sc γt Ω env_exec :=
      { wit with
        Γ_symB := Γ_symB', Γ_symB_free := Γ_symB_free', complSyms := complSyms'
        ledger := ledger', absLedger := absLedger' }
    have hp6' : CharonPass6Coh sc γt Ω env_exec wit' :=
      { slotResWitSome := hp6.slotResWitSome
        ledgerPolyCompat := fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_entries e' he'; exact hp6.ledgerPolyCompat e he
        absShrAligned := fun A hA ℓ snap hsn s hs hsr => by
          obtain ⟨h1, hno_sb, htop⟩ := hp6.absShrAligned A hA ℓ snap hsn s hs hsr
          exact ⟨h1, hno_sb, fun ht =>
            let ⟨c1, c2, c3, c4, c5, _, c7⟩ := htop ht
            ⟨c1, c2, c3, c4, c5, fun σ₀ hσ₀ => absurd hσ₀ (by rw [os_evac_containsSymB_false_of_hasNoSymB snap hno_sb σ₀]; decide), c7⟩⟩
        endableFlatMut := hp6.endableFlatMut
        opaqueBagCoh := hp6.opaqueBagCoh }
    iexists wit'
    isplitr; { ipureintro; exact ⟨hnot_mem', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x hx hnin hmem_c => by
      rw [List.mem_map] at hmem_c; rcases hmem_c with ⟨s₀, hs₀, heq⟩
      split at heq; { exact hng_avoid x hx heq }; { exact hnin (heq ▸ hs₀) }⟩ }
    isplitr; { ipureintro; exact hwf }
    isplitr; { ipureintro; exact hcoh' }
    isplitr; { ipureintro; exact hinj }
    isplitr; { ipureintro; exact ⟨hwire, hpin_all', huns, hsbLeaf', hqret', hlocSide', habsSide', hsymBFree', hfAbsFree, hp6', hextPin⟩ }
    isplitr; { iexact Hsglob }
    isplitl [Hloc]; { iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc Ω (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun x v hx s hs => (hΓ_active s (os_containsSymB_implies_mem_allSyms (Or.inl ⟨x, v, hx, hs⟩))).symm) (fun _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1; iexact Hloc }
    isplitl [Han]; { iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon Ω (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun u v hu s hs => (hΓ_active s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inl ⟨u, v, hu, hs⟩)))).symm) (fun _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1; iexact Han }
    isplitl [Hpoly]; { iexact Hpoly }
    isplitl [HanonMut]; { iexact HanonMut }
    isplitr; { iexact Hbdp }
    isplitl [Hdag']; { irevert Hdag'; unfold InterpAbsDag; iintro ⟨%hh, Hl⟩; isplitr; { ipureintro; exact hh }; iexact Hl }
    isplitl [HshrDag]; { iapply (InterpAbsShrDagEager_congr_ctx wit.Γ wit.Γ wit.Γ_symB_free Γ_symB_free' wit.S wit.S (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun A hA e he s hs => (hΓ_free_active s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs⟩)))).symm) (fun _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ _ _ _ _ => rfl)).1; iexact HshrDag }
    isplitl [Hbag]; { iexact Hbag }
    isplitl [Hled]; { iapply hLedgerTrans; iexact Hled }
    isplitl [HabsLed]; { iapply hAbsTrans; iexact HabsLed }
    isplitl [Hstat]; { iexact Hstat }
    isplitl [Hdyn]; { iexact Hdyn }
    isplitl [Hcomp]; { iapply (os_complSymsTokBag_evac sc.env.krate wit.L wit.Γ_symB Γ_symB' wit.S γt wit.complSyms σ σ_ghost hΓ_comp).1; iexact Hcomp }
    iframe Hlb Hret
  · iintro H; iexists wit
    isplitr; { ipureintro; exact ⟨hmem, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h⟩ }
    iexact H
theorem CharonStateInterpBody_evacuateComplSym (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {σ : SymId} (_hfresh : Ω.SymFresh σ)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) (avoid : List SymId := []) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω env_exec,
        ⌜σ ∉ wit'.complSyms ∧ wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.vals_symB = wit.vals_symB ∧
          wit'.S = wit.S ∧ wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧ wit'.F_abs = wit.F_abs ∧
          wit'.F_abs_free = wit.F_abs_free ∧ wit'.callShrBag ≍ wit.callShrBag ∧
          wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧ wit'.U = wit.U ∧
          wit'.slotRes = wit.slotRes ∧ wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧
          wit'.extShrRetired = wit.extShrRetired ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
          wit'.localShrSide = wit.localShrSide ∧ wit'.absShrSide = wit.absShrSide ∧
          wit'.placePin = wit.placePin ∧ wit'.extShrLoans = wit.extShrLoans ∧
          (∀ x ∈ avoid, x ∉ wit.complSyms → x ∉ wit'.complSyms)⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin :=
  CharonStateInterpBody_evacuateComplSym_uncond sc γt γf fr Ω env_exec wit σ extPin avoid
theorem CharonStateInterp_evacuateComplSym (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState)
    (env_exec : SymExecEnv sc.ctx) {σ : SymId} (hfresh : Ω.SymFresh σ)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω env_exec,
        ⌜σ ∉ wit'.complSyms⌝ ∗ CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  refine CharonStateInterp_elim fun wit => ?_
  refine (CharonStateInterpBody_evacuateComplSym sc γt γf fr Ω env_exec wit hfresh extPin).trans ?_
  iintro ⟨%wit', %hm, Hb⟩
  iexists wit'; isplitr; { ipureintro; exact hm.1 }
  iexact Hb
/-! ## Section 2: Ghost Alpha-Renaming of Retired `.sym` Leaves (`CharonStateInterpBody_evacuateFreshSyms`) -/
private theorem os_absEntry_not_containsSym_of_fresh {Ω : SymState} {σ : SymId}
    (hΩ : ¬ Ω.containsSym σ) {A : RegionAbs} (hA : A ∈ Ω.abs) {e : AbsProjEntry} (he : e ∈ A.entries) :
    e.containsSym σ = false :=
  Bool.eq_false_iff.mpr fun hc => hΩ (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩))
private theorem os_interpAbsShrDagEager_evacuatePlainSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (shrReqs : AbsId → List (LLBC.Loan × Qp)) (F_abs : AbsId → List AbsEntryFrac)
    (Ω : SymState) (σ_new σ_old : SymId) (hΩ : ¬ Ω.containsSym σ_new)
    (hgb : ∀ σ e, Γ_symB.get? σ = some e →
      e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      InterpAbsShrDagEager env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt shrReqs F_abs Ω := by
  unfold InterpAbsShrDagEager
  iintro ⟨%hp, Hlist⟩; isplitr; { ipureintro; exact hp }
  istop; refine BigSepL.bigSepL_mono fun {_} {A} hm => ?_
  have hA := List.mem_of_getElem? hm
  have hL_ent : ∀ e ∈ A.entries, ∀ f,
      InterpAbsEntryF env L Γ Γ_symB S γt e f ⊢@{IProp GF}
        InterpAbsEntryF env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt e f :=
    fun e he f =>
      (InterpAbsEntryF_evacuatePlainSym env L Γ Γ_symB S γt e f σ_new σ_old
        (os_absEntry_not_containsSym_of_fresh hΩ hA he) (fun σ entry _ hg => hgb σ entry hg)).2
  have hfilter : ∀ pred : (AbsProjEntry × AbsEntryFrac) → Bool,
      ([∗list] p ∈ (A.entries.zip (F_abs A.id)).filter pred, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
      ([∗list] p ∈ (A.entries.zip (F_abs A.id)).filter pred,
        InterpAbsEntryF env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt p.1 p.2) :=
    fun pred => BigSepL.bigSepL_mono fun {_} {p} hm' =>
      hL_ent p.1 (List.of_mem_zip (List.mem_filter.mp (List.mem_of_getElem? hm')).1).1 p.2
  unfold OwnAbsShrEntryEager
  cases hreq : shrReqs A.id with
  | nil =>
    dsimp only; iintro ⟨%hl, Hl, Hnl⟩
    isplitr; { ipureintro; exact hl }
    isplitl [Hl]; { iapply (hfilter (fun p => p.1.isLoanShr)); iexact Hl }
    iapply (hfilter (fun p => !p.1.isLoanShr)); iexact Hnl
  | cons p reqs =>
    dsimp only; iintro ⟨%hl, Hl, Hw⟩
    isplitr; { ipureintro; exact hl }
    isplitl [Hl]; { iapply (hfilter (fun p => p.1.isLoanShr)); iexact Hl }
    iintro Hpool Hreqs
    imod Hw $$ Hpool Hreqs with ⟨Hpool', Hents⟩
    imodintro; isplitl [Hpool']; { iexact Hpool' }
    iapply (hfilter (fun p => !p.1.isLoanShr)); iexact Hents
private def os_evacInnerSyms : SymBInnerSnap → List SymId
  | .none => []
  | .shr v_in _ sub _ _ _ => symsInVal v_in ++ os_evacInnerSyms sub
  | .fields fs => fs.attach.flatMap fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      os_evacInnerSyms f
termination_by s => sizeOf s
private theorem os_evacInnerSyms_map_attach (fs : List SymBInnerSnap) :
    (fs.attach.flatMap fun ⟨f, _⟩ => os_evacInnerSyms f) = fs.flatMap os_evacInnerSyms := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [List.attach_cons, List.flatMap_map, ih]
private theorem os_mem_evacInnerSyms_of_containsPlainSym {σ : SymId} :
    ∀ {s : SymBInnerSnap}, s.containsPlainSym σ = true → σ ∈ os_evacInnerSyms s := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro h; simp at h
  | shr v_in _ sub _ _ _ ih =>
    intro h; rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true] at h
    rw [os_evacInnerSyms.eq_def]
    rcases h with hv | hs
    · exact List.mem_append_left _ ((mem_symsInVal_iff σ v_in).mpr hv)
    · exact List.mem_append_right _ (ih hs)
  | fields fs ih =>
    intro h; rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_true] at h
    rcases h with ⟨⟨f, hf⟩, _, hcf⟩
    rw [os_evacInnerSyms.eq_def]; dsimp only; rw [os_evacInnerSyms_map_attach, List.mem_flatMap]
    exact ⟨f, hf, ih f hf hcf⟩
private theorem os_inner_renamePlainSym_containsPlainSymTy_rev {σ_g σ_old : SymId} :
    ∀ {s : SymBInnerSnap} {t : SymId} {τ₀ : SymTy},
      s.containsPlainSym σ_g = false →
      (s.renamePlainSym σ_g σ_old).ContainsPlainSymTy t τ₀ →
      s.ContainsPlainSymTy (if t == σ_g then σ_old else t) τ₀ := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro _ _ _ h; rw [SymBInnerSnap.renamePlainSym.eq_def] at h; dsimp only at h; simp [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy] at h
  | shr v_in _ sub _ _ _ ih =>
    intro t τ₀ hfr h
    rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_false_iff] at hfr
    rw [SymBInnerSnap.renamePlainSym.eq_def] at h; dsimp only at h
    rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy] at h ⊢
    rcases h with hv | hs
    · exact Or.inl (osib_renamePlainSym_containsSymTy_rev v_in hfr.1 hv)
    · exact Or.inr (ih hfr.2 hs)
  | fields fs ih =>
    intro t τ₀ hfr h
    rw [SymBInnerSnap.renamePlainSym.eq_def] at h; dsimp only at h; rw [SymBInnerSnap.map_attach_renamePlainSym] at h
    rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy] at h ⊢
    rcases h with ⟨_, hm, hcf⟩
    rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
    exact ⟨f, hf, ih f hf (SymBInnerSnap.containsPlainSym_fields_false hfr f hf) hcf⟩
private theorem os_inner_renamePlainSym_containsSym_old_false {σ_g σ_old : SymId}
    (hne : σ_g ≠ σ_old) :
    ∀ s : SymBInnerSnap, (s.renamePlainSym σ_g σ_old).containsPlainSym σ_old = false := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only; rw [SymBInnerSnap.containsPlainSym.eq_def]
  | shr v_in _ sub hns _ _ ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only; rw [SymBInnerSnap.containsPlainSym.eq_def]
    simp [osib_renamePlainSym_containsSym_old_false hne v_in hns, ih]
  | fields fs ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only; rw [SymBInnerSnap.map_attach_renamePlainSym,
      SymBInnerSnap.containsPlainSym.eq_def]; dsimp only; rw [List.any_eq_false]
    rintro ⟨_, hm⟩ _; rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; simp [ih f hf]
private theorem os_inner_renamePlainSym_containsPlainSym_ne {σ_g σ_old t : SymId}
    (hne1 : t ≠ σ_g) (hne2 : t ≠ σ_old) :
    ∀ s : SymBInnerSnap, (s.renamePlainSym σ_g σ_old).containsPlainSym t = s.containsPlainSym t := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => rw [SymBInnerSnap.renamePlainSym.eq_def]
  | shr v_in _ sub _ _ _ ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only; rw [SymBInnerSnap.containsPlainSym.eq_def,
      SymBInnerSnap.containsPlainSym.eq_def]
    simp [osib_renamePlainSym_containsSym_ne hne1 hne2, ih]
  | fields fs ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only; rw [SymBInnerSnap.map_attach_renamePlainSym,
      SymBInnerSnap.containsPlainSym.eq_def, SymBInnerSnap.containsPlainSym.eq_def]; dsimp only
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
    exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf) ▸ hc⟩,
      fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).symm ▸ hc⟩⟩
private theorem os_inner_renamePlainSym_containsBorrowShrRes_iff (σ_g σ_old : SymId) (ℓ : LLBC.Loan) :
    ∀ s : SymBInnerSnap,
      (s.renamePlainSym σ_g σ_old).containsBorrowShrRes ℓ = s.containsBorrowShrRes ℓ := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => rw [SymBInnerSnap.renamePlainSym.eq_def]
  | shr v_in _ sub _ _ _ ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only; rw [SymBInnerSnap.containsBorrowShrRes.eq_def,
      SymBInnerSnap.containsBorrowShrRes.eq_def]
    simp [osib_renamePlainSym_containsBorrowShrRes_iff, ih]
  | fields fs ih =>
    rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only; rw [SymBInnerSnap.map_attach_renamePlainSym,
      SymBInnerSnap.containsBorrowShrRes.eq_def, SymBInnerSnap.containsBorrowShrRes.eq_def]; dsimp only
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
    exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf) ▸ hc⟩,
      fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).symm ▸ hc⟩⟩
private theorem os_symBLeafCoherent_step {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {vals_symB : SymValEnv ctx} {env_exec : SymExecEnv ctx}
    (hsb : SymBLeafCoherent env ctx bridge Ω Γ Γ_symB vals_symB env_exec)
    (σ_g σ_old : SymId) (hΩ : ¬ Ω.containsSym σ_g)
    (hgb : ∀ σ e, Γ_symB.get? σ = some e →
      e.valSym.containsSym σ_g = false ∧ e.inner.containsPlainSym σ_g = false) :
    SymBLeafCoherent env ctx bridge Ω (Γ.copyKey σ_g σ_old) (Γ_symB.renamePlainSym σ_g σ_old)
      (vals_symB.aliasSym σ_old σ_g) env_exec := by
  have hne_Ω : ∀ s ∈ Ω.allSyms, s ≠ σ_g := fun s hs heq => hΩ (heq ▸ (mem_allSyms_iff_containsSym Ω s).mp hs)
  have hbind_step : ∀ s τ₀, SymBindingCoherent env ctx bridge Γ vals_symB (if s == σ_g then σ_old else s) τ₀ →
      SymBindingCoherent env ctx bridge (Γ.copyKey σ_g σ_old) (vals_symB.aliasSym σ_old σ_g) s τ₀ := fun s τ₀ hb => by
    by_cases hsg : s = σ_g
    · subst hsg; simp only [beq_self_eq_true, ↓reduceIte] at hb
      rcases hb with ⟨H, hres, a_hi, a_l1, hB, hv, hrel⟩ |
          ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hB, hsl, harr, hl, hc, hrel⟩
      · exact Or.inl ⟨H, hres, a_hi, a_l1, (SymValTypedEnv.binds_copyKey_self Γ _ σ_old).mpr hB,
          by simpa [SymValEnv.aliasSym_sym] using hv, hrel⟩
      · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, (SymValTypedEnv.binds_copyKey_self Γ _ σ_old).mpr hB,
          by simpa [SymValEnv.aliasSym_sym] using hsl, by simpa [SymValEnv.aliasSym_sym] using harr, hl, hc, hrel⟩
    · simp only [beq_false_of_ne hsg, Bool.false_eq_true, ↓reduceIte] at hb
      rcases hb with ⟨H, hres, a_hi, a_l1, hB, hv, hrel⟩ |
          ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hB, hsl, harr, hl, hc, hrel⟩
      · exact Or.inl ⟨H, hres, a_hi, a_l1, (SymValTypedEnv.binds_copyKey_ne Γ σ_g σ_old hsg).mpr hB,
          by simpa [SymValEnv.aliasSym_sym, beq_false_of_ne hsg] using hv, hrel⟩
      · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, (SymValTypedEnv.binds_copyKey_ne Γ σ_g σ_old hsg).mpr hB,
          by simpa [SymValEnv.aliasSym_sym, beq_false_of_ne hsg] using hsl,
          by simpa [SymValEnv.aliasSym_sym, beq_false_of_ne hsg] using harr, hl, hc, hrel⟩
  refine ⟨fun s hs τ => by simp [SymValEnv.aliasSym_sym, beq_false_of_ne (hne_Ω s hs), hsb.1 s hs τ],
    hsb.2.1, fun σ e' hσ hg' => ?_⟩
  rw [SymBValEnv.get?_renamePlainSym, Option.map_eq_some_iff] at hg'
  rcases hg' with ⟨e, hg, rfl⟩
  have hb0 := hsb.2.2 σ e hσ hg
  have hg0 := hgb σ e hg
  refine ⟨fun s τ₀ hcs => hbind_step s τ₀ (hb0.1 _ τ₀ (osib_renamePlainSym_containsSymTy_rev e.valSym hg0.1 hcs)),
    fun s τ₀ hcs => hbind_step s τ₀ (hb0.2 _ τ₀ (os_inner_renamePlainSym_containsPlainSymTy_rev hg0.2 hcs))⟩
private theorem os_allShrRefLoansPinned_step {Ω : SymState} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {snaps : List SymVal} {complSyms : List SymId} (σ_g σ_old : SymId)
    (hpin : AllShrRefLoansPinned Ω Γ_symB S L snaps complSyms) :
    AllShrRefLoansPinned Ω (Γ_symB.renamePlainSym σ_g σ_old) S L snaps complSyms := by
  refine ⟨hpin.1, hpin.2.1, hpin.2.2.1, fun σ e' hc hg' => ?_, hpin.2.2.2.2⟩
  rw [SymBValEnv.get?_renamePlainSym, Option.map_eq_some_iff] at hg'
  rcases hg' with ⟨e, hg, rfl⟩
  have h0 := hpin.2.2.2.1 σ e hc hg
  refine ⟨fun ℓ hb => h0.1 ℓ (by simpa [SymBValEntry.renamePlainSym, osib_renamePlainSym_containsBorrowShrRes_iff] using hb),
    fun ℓ hlr => h0.2 ℓ (hlr.imp
      (fun h => by rw [symBInnerSnap_containsLoanShr_false] at h; cases h)
      (fun h => by simpa [SymBValEntry.renamePlainSym, os_inner_renamePlainSym_containsBorrowShrRes_iff] using h))⟩
private def os_evacSymFreshAbove {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (Ω : SymState) (Γ_symB Γ_symB_free : SymBValEnv)
    (complSyms : List SymId) (snaps : List SymVal) (allAvoid : List SymId)
    (subpins : List (SubpinShrParkEntry T GF Eff pc S γt)) : SymId :=
  1 + (Ω.allSyms ++ complSyms ++ allAvoid ++ snaps.flatMap symsInVal ++
    (Γ_symB.map.toList.flatMap fun (_, e) => symsInVal e.valSym ++ os_evacInnerSyms e.inner) ++
    (Γ_symB_free.map.toList.flatMap fun (_, e) => symsInVal e.valSym ++ os_evacInnerSyms e.inner) ++
    (subpins.flatMap fun s => symsInVal s.e_full.valSym ++ os_evacInnerSyms s.e_full.inner ++
      symsInVal s.e_half.valSym ++ os_evacInnerSyms s.e_half.inner)).foldl max 0
private theorem os_evacSymFreshAbove_spec {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (Ω : SymState) (Γ_symB Γ_symB_free : SymBValEnv)
    (complSyms : List SymId) (snaps : List SymVal) (allAvoid : List SymId)
    (subpins : List (SubpinShrParkEntry T GF Eff pc S γt)) :
    let σ_g := os_evacSymFreshAbove Ω Γ_symB Γ_symB_free complSyms snaps allAvoid subpins
    ¬ Ω.containsSym σ_g ∧ σ_g ∉ complSyms ∧ (∀ s ∈ allAvoid, σ_g ≠ s) ∧
    (∀ sn ∈ snaps, sn.containsSym σ_g = false) ∧
    (∀ σ e, Γ_symB.get? σ = some e → e.valSym.containsSym σ_g = false ∧ e.inner.containsPlainSym σ_g = false) ∧
    (∀ σ e, Γ_symB_free.get? σ = some e → e.valSym.containsSym σ_g = false ∧ e.inner.containsPlainSym σ_g = false) := by
  have hle_max : ∀ (xs : List Nat) (init : Nat), init ≤ xs.foldl max init := fun xs => by
    induction xs with | nil => intro _; exact Nat.le_refl _ | cons x xs ih => intro init; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  have hmem_max : ∀ {xs : List Nat} {x init : Nat}, x ∈ xs → x ≤ xs.foldl max init := by
    intro xs; induction xs with | nil => intro _ _ h; cases h | cons y ys ih =>
      intro x init hx; rcases List.mem_cons.mp hx with rfl | htl
      · exact Nat.le_trans (Nat.le_max_right _ _) (hle_max ys _)
      · exact ih htl
  dsimp only [os_evacSymFreshAbove]
  let xs := Ω.allSyms ++ complSyms ++ allAvoid ++ snaps.flatMap symsInVal ++
    (Γ_symB.map.toList.flatMap fun (_, e) => symsInVal e.valSym ++ os_evacInnerSyms e.inner) ++
    (Γ_symB_free.map.toList.flatMap fun (_, e) => symsInVal e.valSym ++ os_evacInnerSyms e.inner) ++
    (subpins.flatMap fun s => symsInVal s.e_full.valSym ++ os_evacInnerSyms s.e_full.inner ++
      symsInVal s.e_half.valSym ++ os_evacInnerSyms s.e_half.inner)
  have hnin : ∀ s ∈ xs, 1 + xs.foldl max 0 ≠ s := fun s hs => by
    have h := hmem_max (init := 0) hs
    exact Nat.ne_of_gt (by rw [Nat.add_comm]; exact Nat.lt_succ_of_le h)
  generalize 1 + xs.foldl max 0 = σ_g at hnin ⊢
  refine ⟨fun hc => hnin _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ((mem_allSyms_iff_containsSym Ω _).mpr hc))))))) rfl,
    fun hc => hnin _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc)))))) rfl,
    fun s hs => hnin s (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs))))),
    fun sn hsn => Bool.eq_false_iff.mpr fun hc =>
      hnin _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨sn, hsn, (mem_symsInVal_iff _ _).mpr hc⟩))))) rfl,
    fun σ e hg => ?_, fun σ e hg => ?_⟩
  · have hm := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hg
    refine ⟨Bool.eq_false_iff.mpr fun hc => hnin _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_left _ ((mem_symsInVal_iff _ _).mpr hc)⟩)))) rfl,
      Bool.eq_false_iff.mpr fun hc => hnin _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_right _ (os_mem_evacInnerSyms_of_containsPlainSym hc)⟩)))) rfl⟩
  · have hm := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hg
    refine ⟨Bool.eq_false_iff.mpr fun hc => hnin _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_left _ ((mem_symsInVal_iff _ _).mpr hc)⟩))) rfl,
      Bool.eq_false_iff.mpr fun hc => hnin _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_right _ (os_mem_evacInnerSyms_of_containsPlainSym hc)⟩))) rfl⟩
private def os_evacPlainSymsWithBagAux {krate : Crate} {fd : FunDecl}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (complSyms : List SymId) (snaps : List SymVal)
    (allAvoid : List SymId) :
    List SymId → SymValTypedEnv T GF Eff pc → SymBValEnv → SymBValEnv →
      SymValEnv ctx → List (SubpinShrParkEntry T GF Eff pc S γt) →
      SymValTypedEnv T GF Eff pc × SymBValEnv × SymBValEnv ×
        SymValEnv ctx × List (SubpinShrParkEntry T GF Eff pc S γt)
  | [], Γ, Γ_symB, Γ_symB_free, vals_symB, subpins =>
    (Γ, Γ_symB, Γ_symB_free, vals_symB, subpins)
  | σ_old :: rest, Γ, Γ_symB, Γ_symB_free, vals_symB, subpins =>
    let σ_g := os_evacSymFreshAbove Ω Γ_symB Γ_symB_free complSyms snaps allAvoid subpins
    os_evacPlainSymsWithBagAux ctx Ω complSyms snaps allAvoid rest
      (Γ.copyKey σ_g σ_old) (Γ_symB.renamePlainSym σ_g σ_old)
      (Γ_symB_free.renamePlainSym σ_g σ_old) (vals_symB.aliasSym σ_old σ_g)
      (subpins.map fun s =>
        { s with e_full := s.e_full.renamePlainSym σ_g σ_old, e_half := s.e_half.renamePlainSym σ_g σ_old })
private theorem os_evacPlainSymsWithBag_sound {krate : Crate} {fd : FunDecl} {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {γf : GName} {fr : StackFrame (BasicMem T)}
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId} {argCount : Nat}
    {F_loc : LocalId → BorShrFracMap} {dropRoot? : Option (DropGlueRootSlotCfg env)}
    {llbcLoc : LocalId → LLBCVal} {anonTy? : LLBC.Unnamed → Option SymTy}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {F_abs F_abs_free : AbsId → List AbsEntryFrac} {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {env_exec : SymExecEnv ctx} {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (Ω : SymState) (complSyms allAvoid : List SymId) :
    ∀ (todo : List SymId) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB_free : SymBValEnv)
      (vals_symB : SymValEnv ctx) (bag : CallShrWandsBag T GF Eff pc S L γt)
      (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms),
      SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans →
      SymBLeafCoherent env ctx bridge Ω Γ Γ_symB vals_symB env_exec →
      AllShrRefLoansPinned Ω Γ_symB S L (ledger.entries.map (·.snap)) complSyms →
      CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag →
      (∀ s ∈ bag.subpins,
        (∀ ℓ, s.e_half.valSym.containsBorrowShrRes ℓ = true → (S.get? (L ℓ)).isSome = true) ∧
        (∀ ℓ, (s.e_half.inner.containsLoanShr ℓ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ = true) →
          (S.get? (L ℓ)).isSome = true)) →
      (∀ r ∈ todo, r ∈ allAvoid) →
      let res := os_evacPlainSymsWithBagAux ctx Ω complSyms (ledger.entries.map (·.snap)) allAvoid
        todo Γ Γ_symB Γ_symB_free vals_symB bag.subpins
      let bag' : CallShrWandsBag T GF Eff pc S L γt := { bag with subpins := res.2.2.2.2 }
      (∀ s ∈ bag'.subpins,
        (∀ ℓ, s.e_half.valSym.containsBorrowShrRes ℓ = true → (S.get? (L ℓ)).isSome = true) ∧
        (∀ ℓ, (s.e_half.inner.containsLoanShr ℓ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ = true) →
          (S.get? (L ℓ)).isSome = true)) ∧
      (∀ r ∈ todo, ∀ σ e', res.2.1.get? σ = some e' → e'.valSym.containsSym r = false ∧
        ∀ τ₀, ¬ e'.inner.ContainsPlainSymTy r τ₀) ∧
      (∀ s ∈ allAvoid, (∀ σ e, Γ_symB.get? σ = some e → e.valSym.containsSym s = false ∧
          e.inner.containsPlainSym s = false) →
        ∀ σ e', res.2.1.get? σ = some e' → e'.valSym.containsSym s = false ∧
          e'.inner.containsPlainSym s = false) ∧
      (∀ σ, Ω.containsSym σ → res.1.get? σ = Γ.get? σ) ∧
      (∀ s ∈ Ω.allSyms, ∀ τ, res.2.2.2.1 s τ = vals_symB s τ) ∧
      (∀ (L₀ : LLBC.Loan → LLBC.Loan) owns ℓ_p, stateShrFracSumPhys owns env.krate Ω res.2.1 L₀ F_loc F_anon F_abs ℓ_p complSyms =
        stateShrFracSumPhys owns env.krate Ω Γ_symB L₀ F_loc F_anon F_abs ℓ_p complSyms) ∧
      (ComplSymsTokBag env.krate L res.2.1 S γt complSyms = ComplSymsTokBag env.krate L Γ_symB S γt complSyms) ∧
      SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω res.1 res.2.1 S L env_exec res.2.2.2.1 extShrLoans ∧
      SymBLeafCoherent env ctx bridge Ω res.1 res.2.1 res.2.2.2.1 env_exec ∧
      AllShrRefLoansPinned Ω res.2.1 S L (ledger.entries.map (·.snap)) complSyms ∧
      CallShrWandsBag.symBFreeCoherent res.2.1 res.2.2.1 bag' ∧
      (OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
        OwnLocalSlots env L res.1 res.2.1 S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω) ∧
      (OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ⊢@{IProp GF}
        OwnAnonSlots env L res.1 res.2.1 S γt anonTy? F_anon llbcAnon Ω) ∧
      (InterpAbsShrDagEager env L Γ Γ_symB_free S γt shrReqs F_abs_free Ω ⊢@{IProp GF}
        InterpAbsShrDagEager env L res.1 res.2.2.1 S γt shrReqs F_abs_free Ω) ∧
      ∃ ledger' : LocalShrLoanLedger T GF Eff pc env L res.1 res.2.1 S γt Ω F_loc F_anon F_abs complSyms,
        (ledger.inv ⊢@{IProp GF} ledger'.inv) ∧
        ledger'.entries.map (·.snap) = ledger.entries.map (·.snap) ∧
        (∀ e' ∈ ledger'.entries, ∃ e ∈ ledger.entries,
          e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.place = e.place ∧
          e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy ∧ e'.snap = e.snap ∧ e'.F_snap = e.F_snap ∧
          e'.pin = e.pin ∧ e'.q_ret = e.q_ret ∧ (∀ v, e'.ownSnapRel v = e.ownSnapRel v))
  | [], Γ, Γ_symB, Γ_symB_free, vals_symB, bag, ledger, coh, hsb, hpin, hbf, hsp, _ =>
    ⟨hsp, (fun _ h => by cases h), fun _ _ h σ e' hg => h σ e' hg,
     fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl,
     coh, hsb, hpin, hbf, .rfl, .rfl, .rfl, ledger, .rfl, rfl,
     fun e' he' => ⟨e', he', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩
  | σ_old :: rest, Γ, Γ_symB, Γ_symB_free, vals_symB, bag, ledger, coh, hsb, hpin, hbf, hsp, hsub => by
    dsimp only [os_evacPlainSymsWithBagAux]
    let snaps := ledger.entries.map (·.snap)
    let σ_g := os_evacSymFreshAbove Ω Γ_symB Γ_symB_free complSyms snaps allAvoid bag.subpins
    obtain ⟨hΩ, hcp, hav, hsn, hgb, hgb_free⟩ :=
      os_evacSymFreshAbove_spec Ω Γ_symB Γ_symB_free complSyms snaps allAvoid bag.subpins
    have hsn' : ∀ e ∈ ledger.entries, e.snap.containsSym σ_g = false :=
      fun e he => hsn e.snap (List.mem_map_of_mem he)
    have hloc_fr : ∀ x s, Ω.getLocal? x = some s → s.containsSym σ_g = false := fun x s hx => by
      cases s with | dead _ => simp [LocalSlot.containsSym] | live v =>
        exact Bool.eq_false_iff.mpr fun hc => hΩ (Or.inl ⟨x, v, hx, by simpa [LocalSlot.containsSym] using hc⟩)
    have han_fr : ∀ u v, Ω.getAnon? u = some v → v.containsSym σ_g = false := fun u v hu =>
      Bool.eq_false_iff.mpr fun hc => hΩ (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
    let Γ₁ := Γ.copyKey σ_g σ_old
    let Γ_symB₁ := Γ_symB.renamePlainSym σ_g σ_old
    let Γ_symB_free₁ := Γ_symB_free.renamePlainSym σ_g σ_old
    let vals_symB₁ := vals_symB.aliasSym σ_old σ_g
    let bag₁ : CallShrWandsBag T GF Eff pc S L γt :=
      { bag with subpins := bag.subpins.map fun s =>
          { s with e_full := s.e_full.renamePlainSym σ_g σ_old, e_half := s.e_half.renamePlainSym σ_g σ_old } }
    have hbf₁ : CallShrWandsBag.symBFreeCoherent Γ_symB₁ Γ_symB_free₁ bag₁ := by
      refine ⟨by simpa [bag₁] using hbf.1, by dsimp only [bag₁]; rw [List.map_map]; exact hbf.2.1,
        fun σ => ⟨fun hno => ?_, fun s' hs' heq => ?_⟩⟩
      · simp only [Γ_symB_free₁, Γ_symB₁, SymBValEnv.get?_renamePlainSym]
        rw [(hbf.2.2 σ).1 fun s hs => fun heq => hno { s with e_full := s.e_full.renamePlainSym σ_g σ_old, e_half := s.e_half.renamePlainSym σ_g σ_old } (List.mem_map_of_mem hs) heq]
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
        have ⟨h1, h2⟩ := (hbf.2.2 σ).2 s hs heq
        simp [Γ_symB₁, Γ_symB_free₁, SymBValEnv.get?_renamePlainSym, h1, h2]
    let trLed₁ : ∀ e ∈ ledger.entries, LocalShrLoanLedgerEntry T GF Eff pc env L Γ₁ Γ_symB₁ S γt Ω
        F_loc F_anon F_abs complSyms := fun e he =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
        F_snap := e.F_snap, ownSnapRel := e.ownSnapRel, hosted := e.hosted
        hL := e.hL, hS := e.hS
        hsnap_noLoans := e.hsnap_noLoans, hsnap_noBdp := e.hsnap_noBdp, howns_noBor := e.howns_noBor
        hsum := by rw [stateShrFracSumPhys_evacuatePlainSym]; exact e.hsum
        hshadow := (RootShrShadowed_evacuatePlainSym env.krate S.ownsSnapFn Ω Γ_symB L
          F_loc F_anon F_abs e.ℓ_root e.ℓ_phys complSyms σ_g σ_old).mpr e.hshadow
        unshareWand := e.unshareWand
        ownSnapToFrac := fun v' =>
          (e.ownSnapToFrac v').trans
            (OwnValLoanFrac_evacuatePlainSym env L Γ Γ_symB S γt e.F_snap e.snap e.τ_snap v'
              σ_g σ_old (hsn' e he) (fun σ entry _ hget => hgb σ entry hget)).2 }
    obtain ⟨ledger₁, hLed₁, hsn_eq₁, hEnt₁⟩ := os_localLedger_transport_full ledger trLed₁
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => h)
    have hcoh₁ := SymEnvCoherence_evacuatePlainSym coh σ_g σ_old hΩ hgb
    have hsb₁ := os_symBLeafCoherent_step hsb σ_g σ_old hΩ hgb
    have hpin₁ := os_allShrRefLoansPinned_step σ_g σ_old hpin
    have hsp₁ : ∀ s ∈ bag₁.subpins,
        (∀ ℓ, s.e_half.valSym.containsBorrowShrRes ℓ = true → (S.get? (L ℓ)).isSome = true) ∧
        (∀ ℓ, (s.e_half.inner.containsLoanShr ℓ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ = true) →
          (S.get? (L ℓ)).isSome = true) := fun s' hs' => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
      have h0 := hsp s hs
      refine ⟨fun ℓ hb => h0.1 ℓ (by simpa [SymBValEntry.renamePlainSym, osib_renamePlainSym_containsBorrowShrRes_iff] using hb),
        fun ℓ hlr => h0.2 ℓ (hlr.imp (fun h => by rw [symBInnerSnap_containsLoanShr_false] at h; cases h)
          (fun h => by simpa [SymBValEntry.renamePlainSym, os_inner_renamePlainSym_containsBorrowShrRes_iff] using h))⟩
    have ih := os_evacPlainSymsWithBag_sound (γf := γf) (fr := fr) (localTy? := localTy?)
      (localPty? := localPty?) (argCount := argCount) (dropRoot? := dropRoot?) (llbcLoc := llbcLoc)
      (anonTy? := anonTy?) (llbcAnon := llbcAnon) (F_abs_free := F_abs_free) (shrReqs := shrReqs)
      Ω complSyms allAvoid rest Γ₁ Γ_symB₁ Γ_symB_free₁ vals_symB₁
      bag₁ ledger₁ hcoh₁ hsb₁ (hsn_eq₁ ▸ hpin₁) hbf₁ hsp₁ (fun r hr => hsub r (.tail _ hr))
    rw [hsn_eq₁] at ih
    rcases ih with ⟨h_sp, h_rest, h_keep, h_Γ_Ω, h_vals, h_sum, h_comp, h_coh, h_sb, h_pin, h_bf, h_loc, h_an, h_shr,
      ledger', h_led, h_snf, h_ent⟩
    have hne_Ω : ∀ s ∈ Ω.allSyms, s ≠ σ_g := fun s hs heq =>
      hΩ (by have h := (mem_allSyms_iff_containsSym Ω s).mp hs; rwa [heq] at h)
    have h_step_old : ∀ σ e₁, Γ_symB₁.get? σ = some e₁ → e₁.valSym.containsSym σ_old = false ∧
        e₁.inner.containsPlainSym σ_old = false := by
      intro σ e₁ hg₁; rw [SymBValEnv.get?_renamePlainSym, Option.map_eq_some_iff] at hg₁
      rcases hg₁ with ⟨e, _, rfl⟩
      have hne : σ_g ≠ σ_old := hav σ_old (hsub σ_old (.head _))
      exact ⟨osib_renamePlainSym_containsSym_old_false hne e.valSym e.noSymB,
        os_inner_renamePlainSym_containsSym_old_false hne e.inner⟩
    refine ⟨h_sp, ?_, ?_, ?_, ?_, ?_, ?_, h_coh, h_sb, h_pin, h_bf, ?_, ?_, ?_, ledger',
      hLed₁.trans h_led, h_snf, fun e' he' => ?_⟩
    · intro r hr σ e' hg'
      rcases List.mem_cons.mp hr with rfl | htl
      · have h0 := h_keep r (hsub r (.head _)) h_step_old σ e' hg'
        exact ⟨h0.1, fun τ₀ hty => by have hc := SymBInnerSnap.containsPlainSym_of_ContainsPlainSymTy hty; rw [h0.2] at hc; cases hc⟩
      · exact h_rest r htl σ e' hg'
    · intro s hs h_orig σ e' hg'
      refine h_keep s hs (fun σ₀ e₁ hg₁ => ?_) σ e' hg'
      rw [SymBValEnv.get?_renamePlainSym, Option.map_eq_some_iff] at hg₁
      rcases hg₁ with ⟨e, hge, rfl⟩
      by_cases hso : s = σ_old
      · subst hso; exact h_step_old σ₀ _ (by simp [Γ_symB₁, hge])
      · refine ⟨?_, ?_⟩
        · rw [SymBValEntry.renamePlainSym, osib_renamePlainSym_containsSym_ne (hav s hs).symm hso]
          exact (h_orig σ₀ e hge).1
        · dsimp only [SymBValEntry.renamePlainSym]
          rw [os_inner_renamePlainSym_containsPlainSym_ne (hav s hs).symm hso]
          exact (h_orig σ₀ e hge).2
    · intro σ hσ
      have hne : σ ≠ σ_g := fun heq => hΩ (by rwa [heq] at hσ)
      exact (h_Γ_Ω σ hσ).trans (SymValTypedEnv.get?_copyKey_ne Γ σ_g σ_old hne)
    · intro s hs τ
      exact (h_vals s hs τ).trans (by simp [vals_symB₁, SymValEnv.aliasSym_sym, beq_false_of_ne (hne_Ω s hs)])
    · intro L₀ owns ℓ_p
      exact (h_sum L₀ owns ℓ_p).trans (stateShrFracSumPhys_evacuatePlainSym owns env.krate Ω Γ_symB L₀ F_loc F_anon F_abs ℓ_p complSyms σ_g σ_old)
    · rw [h_comp, ComplSymsTokBag_evacuatePlainSym]
    · exact (OwnLocalSlots_evacuatePlainSym env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
        F_loc dropRoot? llbcLoc Ω σ_g σ_old hloc_fr (fun _ _ _ σ e _ hg => hgb σ e hg)).2.trans h_loc
    · exact (OwnAnonSlots_evacuatePlainSym env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω σ_g σ_old
        han_fr (fun _ _ _ σ e _ hg => hgb σ e hg)).2.trans h_an
    · exact (os_interpAbsShrDagEager_evacuatePlainSym env L Γ Γ_symB_free S γt shrReqs F_abs_free Ω σ_g σ_old hΩ hgb_free).trans h_shr
    · obtain ⟨e₁, he₁, a1, a2, a3, a4, a4b, a5, a6, a7, a8, a9⟩ := h_ent e' he'
      obtain ⟨e, he, rfl⟩ := hEnt₁ e₁ he₁
      exact ⟨e, he, a1, a2, a3, a4, a4b, a5, a6, a7, a8, a9⟩
/-- Zero-step ghost witness alpha-renaming of retired `.sym` leaves in `Γ_symB`/`Γ_symB_free`. -/
theorem CharonStateInterpBody_evacuateSyms (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState)
    (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec) (σs : List SymId)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω env_exec,
        ⌜(∀ σ₀ e, wit'.Γ_symB.get? σ₀ = some e → ∀ s ∈ σs,
            e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀) ∧
          (∀ s ∈ Ω.allSyms, wit'.Γ.get? s = wit.Γ.get? s ∧
            ∀ τ, wit'.vals_symB s τ = wit.vals_symB s τ) ∧
          wit'.L = wit.L ∧ wit'.S = wit.S ∧ wit'.anonTy? = wit.anonTy? ∧
          wit'.anonApp? = wit.anonApp? ∧
          wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧ wit'.F_abs = wit.F_abs ∧
          wit'.F_abs_free = wit.F_abs_free ∧
          wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
          wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧ wit'.U = wit.U ∧
          wit'.slotRes = wit.slotRes ∧ wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧
          wit'.extShrRetired = wit.extShrRetired ∧
          wit'.localShrSide = wit.localShrSide ∧ wit'.absShrSide = wit.absShrSide ∧
          wit'.placePin = wit.placePin ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  iintro Hbody
  unfold CharonStateInterpBody
  icases Hbody with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  let snaps := wit.ledger.entries.map (·.snap)
  let res := os_evacPlainSymsWithBagAux sc.ctx Ω wit.complSyms snaps σs σs
    wit.Γ wit.Γ_symB wit.Γ_symB_free wit.vals_symB wit.callShrBag.subpins
  obtain ⟨h_sp, h_rest, _, h_Γ_Ω, h_vals, h_sum, h_comp, h_coh, h_sb, h_pin, h_bf, h_loc, h_an, h_shr,
      ledger', h_led, h_snf, h_ent⟩ :=
    os_evacPlainSymsWithBag_sound (shrReqs := wit.shrReqs) (F_abs_free := wit.F_abs_free)
      Ω wit.complSyms σs σs wit.Γ wit.Γ_symB wit.Γ_symB_free wit.vals_symB wit.callShrBag
      wit.ledger hcoh hsbLeaf hpin_all hsymBFree wit.callShrSubpinsPinned (fun _ h => h)
  have hΓ_allSyms : ∀ s ∈ Ω.allSyms, res.1.get? s = wit.Γ.get? s := fun s hs =>
    h_Γ_Ω s ((mem_allSyms_iff_containsSym Ω s).mp hs)
  have hphys_sym : ∀ ℓ_r,
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω res.2.1
        wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms =
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB
        wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms := fun ℓ_r =>
    h_sum id (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) ℓ_r
  let bag' : CallShrWandsBag T GF Eff pc wit.S wit.L γt := { wit.callShrBag with subpins := res.2.2.2.2 }
  obtain ⟨absLedger', hAbsTrans, habs_entries⟩ := wit.absLedger.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := res.2.1) (S₂ := wit.S) (Ω₂ := Ω)
    (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms) (cancelledSym₂ := bag'.cancelledFracSym)
    (fun _ h => h) (fun e _ => e.hL) (fun e _ => e.hS) (fun e _ _ => e.hosted) (fun e _ => e.hq_tot)
    (fun e _ => congrArg (· + _) (hphys_sym e.ℓ_root))
  have hqret' : ∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true := fun e' he' => by
    obtain ⟨e, he, _, _, _, _, _, _, _, _, hq, _⟩ := h_ent e' he'; exact hq ▸ hqret e he
  have hlocSide' : wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) :=
    hlocSide.transport_ledger fun e' he' => by
      obtain ⟨e, he, a1, a2, a3, a4, _, a5, a6, a7, _, a9⟩ := h_ent e' he'
      exact ⟨e, he, a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, a7.symm, fun v => (a9 v).symm⟩
  have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) :=
    AbsShrSidecar.Covers.of_addrPins (fun p hp => by
      simp only [List.mem_map] at hp; rcases hp with ⟨e', he', rfl⟩
      obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_entries e' he'
      obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, s1.trans h1.symm, s2.trans h2.symm, s3.trans h3.symm, s4.trans h4.symm⟩) habsSide.2
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  have hdag_repack : ([∗list] A ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
    iintro Hlist; unfold InterpAbsDag; isplitr
    · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩
    · iexact Hlist
  ihave Hdag0 := hdag_repack $$ HdagL
  ihave Hdag' := (InterpAbsDag_congr_ctx wit.Γ res.1 wit.Γ_symB res.2.1 wit.S wit.S (fun _ _ => rfl) hsr_d) $$ Hdag0
  let wit' : CharonStateWit sc γt Ω env_exec :=
    { wit with
      Γ := res.1, vals_symB := res.2.2.2.1, Γ_symB := res.2.1, Γ_symB_free := res.2.2.1
      callShrBag := bag', callShrBagRetPinned := wit.callShrBagRetPinned
      callShrSubpinsPinned := h_sp, ledger := ledger', absLedger := absLedger' }
  have hp6' : CharonPass6Coh sc γt Ω env_exec wit' :=
    { slotResWitSome := hp6.slotResWitSome
      ledgerPolyCompat := fun e' he' => by
        obtain ⟨e, he, _, _, _, a4, a4b, _⟩ := h_ent e' he'
        rw [a4, a4b]; exact hp6.ledgerPolyCompat e he
      absShrAligned := fun A hA ℓ snap hsn s hs hsr => by
        obtain ⟨h1, hno_sb, htop⟩ := hp6.absShrAligned A hA ℓ snap hsn s hs hsr
        refine ⟨h1, hno_sb, fun ht => ?_⟩
        obtain ⟨c1, c2, c3, c4, c5, _, c7⟩ := htop ht
        refine ⟨c1, c2, c3, c4, fun σ hσ => ?_, fun σ hσ => absurd hσ (by rw [os_evac_containsSymB_false_of_hasNoSymB snap hno_sb σ]; decide), c7⟩
        exact (h_Γ_Ω σ (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ snap, hsn, by simpa [AbsProjEntry.containsSym] using hσ⟩⟩))).trans (c5 σ hσ)
      endableFlatMut := hp6.endableFlatMut
      opaqueBagCoh := hp6.opaqueBagCoh }
  iexists wit'
  isplitr
  · ipureintro; exact ⟨fun σ₀ e hg s hs => h_rest s hs σ₀ e hg, fun s hs => ⟨hΓ_allSyms s hs, h_vals s hs⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  isplitr; { ipureintro; exact hwf }
  isplitr; { ipureintro; exact h_coh }
  isplitr; { ipureintro; exact hinj }
  isplitr; { ipureintro; exact ⟨hwire, h_snf ▸ h_pin, huns, h_sb, hqret', hlocSide', habsSide', h_bf, hfAbsFree, hp6', hextPin⟩ }
  isplitr; { iexact Hsglob }
  isplitl [Hloc]; { iapply h_loc; iexact Hloc }
  isplitl [Han]; { iapply h_an; iexact Han }
  isplitl [Hpoly]; { iexact Hpoly }
  isplitl [HanonMut]; { iexact HanonMut }
  isplitr; { iexact Hbdp }
  isplitl [Hdag']
  · irevert Hdag'; unfold InterpAbsDag; iintro ⟨%hh, Hl⟩; isplitr; { ipureintro; exact hh }; iexact Hl
  isplitl [HshrDag]; { iapply h_shr; iexact HshrDag }
  isplitl [Hbag]; { unfold CallShrWandsBag.inv; dsimp only [wit', bag']; iexact Hbag }
  isplitl [Hled]; { dsimp only [wit']; iapply h_led; iexact Hled }
  isplitl [HabsLed]; { dsimp only [wit']; iapply hAbsTrans; iexact HabsLed }
  isplitl [Hstat]; { iexact Hstat }
  isplitl [Hdyn]; { iexact Hdyn }
  isplitl [Hcomp]; { rw [h_comp]; iexact Hcomp }
  iframe Hlb Hret
theorem CharonStateInterpBody_evacuateFreshSyms (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState)
    (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {σs : List SymId} (_hfresh : ∀ s ∈ σs, Ω.SymFresh s)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω env_exec,
        ⌜(∀ σ₀ e, wit'.Γ_symB.get? σ₀ = some e → ∀ s ∈ σs,
            e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀) ∧
          (∀ s ∈ Ω.allSyms, wit'.Γ.get? s = wit.Γ.get? s ∧
            ∀ τ, wit'.vals_symB s τ = wit.vals_symB s τ) ∧
          wit'.L = wit.L ∧ wit'.S = wit.S ∧ wit'.anonTy? = wit.anonTy? ∧
          wit'.anonApp? = wit.anonApp? ∧
          wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧ wit'.F_abs = wit.F_abs ∧
          wit'.F_abs_free = wit.F_abs_free ∧
          wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
          wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧ wit'.U = wit.U ∧
          wit'.slotRes = wit.slotRes ∧ wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧
          wit'.extShrRetired = wit.extShrRetired ∧
          wit'.localShrSide = wit.localShrSide ∧ wit'.absShrSide = wit.absShrSide ∧
          wit'.placePin = wit.placePin ∧ wit'.extShrLoans = wit.extShrLoans⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin :=
  CharonStateInterpBody_evacuateSyms sc γt γf fr Ω env_exec wit σs extPin
theorem CharonStateInterp_evacuateFreshSyms (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState)
    (env_exec : SymExecEnv sc.ctx) {σs : List SymId} (hfresh : ∀ s ∈ σs, Ω.SymFresh s)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω env_exec,
        ⌜∀ σ₀ e, wit'.Γ_symB.get? σ₀ = some e → ∀ s ∈ σs, e.valSym.containsSym s = false⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  refine CharonStateInterp_elim fun wit => ?_
  refine (CharonStateInterpBody_evacuateFreshSyms sc γt γf fr Ω env_exec wit hfresh extPin).trans ?_
  iintro ⟨%wit', %hm, Hb⟩
  iexists wit'; isplitr; { ipureintro; exact fun σ₀ e hg s hs => (hm.1 σ₀ e hg s hs).1 }
  iexact Hb
private theorem os_evac_map_attach_fn {α β : Type _} (f : α → β) (xs : List α) :
    (xs.attach.map fun ⟨x, _⟩ => f x) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (f x :: ·) ih
private theorem os_evac_substSymB_eq_self_of_hasNoSymB (σ_g σ_old : SymId) :
    ∀ (v : SymVal), v.hasNoSymB = true → v.substSymB σ_g σ_old = v := by
  intro v; induction v using SymVal.ind with
  | symB _ _ => intro h; simp [SymVal.hasNoSymB] at h
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih =>
    intro h; simp [SymVal.substSymB, ih (by simpa [SymVal.hasNoSymB] using h)]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
    rw [SymVal.substSymB.eq_def]; dsimp only; rw [os_evac_map_attach_fn]
    congr 1; refine List.ext_getElem (by simp) fun i _ h2 => ?_
    simp only [List.getElem_map]; have hf := fs.getElem_mem h2
    exact ih fs[i] hf (by cases hb : fs[i].hasNoSymB with | true => rfl | false => exfalso; exact h ⟨fs[i], hf⟩ (List.mem_attach _ _) (by simp [hb]))
  | _ => intro _; simp [SymVal.substSymB]
private theorem os_evac_substSymB_containsSymB_old_false {σ_g σ_old : SymId} (hne : σ_g ≠ σ_old) :
    ∀ v : SymVal, (v.substSymB σ_g σ_old).containsSymB σ_old = false
  | .symB s _ => by
    rw [SymVal.substSymB.eq_def]; dsimp only; simp only [SymVal.containsSymB]
    by_cases h : s = σ_old
    · subst h; simp [beq_false_of_ne hne.symm]
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  | .borrowMut _ inner | .loanShr _ inner | .box inner => by
    simpa [SymVal.substSymB, SymVal.containsSymB] using
      os_evac_substSymB_containsSymB_old_false hne inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs => by
    rw [SymVal.substSymB.eq_def, SymVal.containsSymB, List.any_eq_false]
    rintro ⟨_, hm⟩ _
    rw [os_evac_map_attach_fn (SymVal.substSymB σ_g σ_old), List.mem_map] at hm
    rcases hm with ⟨f, _, rfl⟩
    have ih := os_evac_substSymB_containsSymB_old_false hne f
    simp [ih]
  | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .bot _
  | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .borrowFake _ | .sym _ _ | .ignored _ => by
    simp [SymVal.substSymB, SymVal.containsSymB]
/-- Zero-step evacuation of any stale `.symB σ_new` out of `wit.absShrSide` (`s.snap` & `s.Γ_symB₀`),
    enabling `CharonStateInterp_substSymB` with zero `wit`-internal freshness premises (`[03:04:47 #4]`). -/
theorem CharonStateInterpBody_evacuateAbsShrSideSym_withExtPin (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState)
    (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec) (σ_new : SymId)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω env_exec,
        ⌜(∀ s ∈ wit'.absShrSide.entries, s.snap.containsSymB σ_new = false) ∧
          wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB ∧
          wit'.Γ_symB_free = wit.Γ_symB_free ∧ wit'.vals_symB = wit.vals_symB ∧ wit'.S = wit.S ∧
          wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧ wit'.F_abs = wit.F_abs ∧
          wit'.F_abs_free = wit.F_abs_free ∧ wit'.callShrBag ≍ wit.callShrBag ∧
          wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
          wit'.slotRes = wit.slotRes ∧ wit'.U = wit.U ∧ wit'.ectx = wit.ectx ∧
          wit'.edges = wit.edges ∧ wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧
          wit'.ledger ≍ wit.ledger ∧ wit'.absLedger ≍ wit.absLedger ∧
          wit'.statRes ≍ wit.statRes ∧ wit'.dynStatRes ≍ wit.dynStatRes ∧
          wit'.extShrRetired = wit.extShrRetired ∧ wit'.localShrSide = wit.localShrSide ∧
          wit'.placePin = wit.placePin ∧ wit'.slotResWit ≍ wit.slotResWit ∧
          wit'.extShrLoans = wit.extShrLoans⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  let allSyms := σ_new :: wit.absShrSide.entries.flatMap fun s =>
    symBsInVal s.snap ++ s.Γ_symB₀.map.toList.flatMap fun p => [p.1]
  let σ_ghost : SymId := listMaxNat allSyms + 1
  have hlt : listMaxNat allSyms < σ_ghost := Nat.lt_succ_self _
  have hnot_all := not_mem_of_listMaxNat_lt hlt
  have hne_gn : σ_ghost ≠ σ_new := fun heq => hnot_all (heq ▸ .head _)
  have hfr_ghost : ∀ s ∈ wit.absShrSide.entries, s.snap.containsSymB σ_ghost = false := fun s hs =>
    Bool.eq_false_iff.mpr fun hc => hnot_all (.tail _ (List.mem_flatMap.mpr
      ⟨s, hs, List.mem_append_left _ ((mem_symBsInVal_iff σ_ghost s.snap).mpr hc)⟩))
  have hng_keys : ∀ s ∈ wit.absShrSide.entries, σ_ghost ∉ s.Γ_symB₀.map.toList.map Prod.fst := fun s hs hm => by
    obtain ⟨p, hkv, heq_p⟩ := List.mem_map.mp hm
    rw [← heq_p] at hnot_all
    exact hnot_all (.tail _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hkv, .head _⟩)⟩))
  let Γ_sb_tr : ∀ s ∈ wit.absShrSide.entries, SymBValEnv := fun s _ =>
    match s.Γ_symB₀.get? σ_new with
    | some e => s.Γ_symB₀.insert σ_ghost e
    | none => s.Γ_symB₀
  have hΓ_sb' : ∀ s (hs : s ∈ wit.absShrSide.entries) σ, σ ≠ σ_ghost →
      (Γ_sb_tr s hs).get? (if σ == σ_new then σ_ghost else σ) = s.Γ_symB₀.get? σ := fun s hs σ hne => by
    dsimp only [Γ_sb_tr]
    by_cases hsn : σ = σ_new
    · subst hsn; simp only [beq_self_eq_true, ↓reduceIte]
      cases hg : s.Γ_symB₀.get? σ with
      | none => exact os_get?_eq_none_of_not_mem_fst (hng_keys s hs)
      | some e => exact SymBValEnv.get?_insert_self s.Γ_symB₀ σ_ghost e
    · simp only [beq_false_of_ne hsn, Bool.false_eq_true, ↓reduceIte]
      cases hg : s.Γ_symB₀.get? σ_new with
      | none => rfl
      | some e => exact SymBValEnv.get?_insert_ne s.Γ_symB₀ hne e
  let absShrSide' := wit.absShrSide.substSymB σ_ghost σ_new Γ_sb_tr hΓ_sb' hfr_ghost
  have hno_new : ∀ s ∈ absShrSide'.entries, s.snap.containsSymB σ_new = false := fun s hs => by
    dsimp only [absShrSide', AbsShrSidecar.substSymB] at hs
    rw [List.mem_map] at hs; rcases hs with ⟨⟨s₀, hs₀⟩, _, rfl⟩
    exact os_evac_substSymB_containsSymB_old_false hne_gn s₀.snap
  let wit' : CharonStateWit sc γt Ω env_exec := { wit with absShrSide := absShrSide' }
  unfold CharonStateInterpBody
  iintro Hbody
  icases Hbody with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩, Hrest⟩
  have habsSide' : absShrSide'.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) :=
    AbsShrSidecar.Covers.substSymB habsSide σ_ghost σ_new Γ_sb_tr hΓ_sb' hfr_ghost
  have hp6' : CharonPass6Coh sc γt Ω env_exec wit' :=
    { slotResWitSome := hp6.slotResWitSome
      ledgerPolyCompat := hp6.ledgerPolyCompat
      absShrAligned := fun A hA ℓ snap hsn s hs hsr => by
        dsimp only [wit', absShrSide', AbsShrSidecar.substSymB] at hs
        rw [List.mem_map] at hs; rcases hs with ⟨⟨s₀, hs₀⟩, _, rfl⟩
        dsimp only [AbsShrSidecarEntry.substSymB] at hsr ⊢
        obtain ⟨h1, hno_sb, htop⟩ := hp6.absShrAligned A hA ℓ snap hsn s₀ hs₀ hsr
        refine ⟨(congrArg (SymVal.substSymB σ_ghost σ_new) h1).trans (os_evac_substSymB_eq_self_of_hasNoSymB σ_ghost σ_new snap hno_sb), hno_sb, fun ht => ?_⟩
        obtain ⟨c1, c2, c3, c4, c5, _, c7⟩ := htop ht
        exact ⟨c1, c2, c3, c4, c5, fun σ hσ => absurd hσ (by rw [os_evac_containsSymB_false_of_hasNoSymB snap hno_sb σ]; decide), c7⟩
      endableFlatMut := hp6.endableFlatMut
      opaqueBagCoh := hp6.opaqueBagCoh }
  iexists wit'
  isplitr
  · ipureintro; exact ⟨hno_new, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, rfl, rfl, HEq.rfl, rfl⟩
  isplitr; { ipureintro; exact hwf }
  isplitr; { ipureintro; exact hcoh }
  isplitr; { ipureintro; exact hinj }
  isplitr; { ipureintro; exact ⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide', hsymBFree, hfAbsFree, hp6', hextPin⟩ }
  iexact Hrest
/-! ## Section 3: Zero-Step Ghost Loan Evacuation (`CharonStateInterp_evacuateFreshLoan`, `[66423a45 P1-5B]`) -/
private theorem os_evac_containsLoan_list_false {ℓ : LLBC.Loan} {fs : List SymVal}
    (h : (fs.attach.any fun ⟨f, _⟩ => f.containsLoan ℓ) = false) :
    ∀ f ∈ fs, f.containsLoan ℓ = false := by
  rw [List.any_eq_false] at h
  intro f hf; exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))
private theorem os_evac_ownValCore_false_substLoan (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (e : SymBValEntry) (τ : SymTy) (v_llbc : LLBCVal)
    (ℓ_g ℓ_n : LLBC.Loan) (hLg : L' ℓ_g = L ℓ_n) (hLne : ∀ ℓ, ℓ ≠ ℓ_g → L' ℓ = L ℓ) (hfr : e.valSym.containsLoan ℓ_g = false) :
    ownValLoanFracCore env L' Γ (Γ_symB.substLoan ℓ_g ℓ_n) S γt false (e.fracMap.renameLoan ℓ_g ℓ_n) (e.valSym.substLoan ℓ_g ℓ_n) τ v_llbc ⊣⊢@{IProp GF}
      ownValLoanFracCore env L Γ Γ_symB S γt false e.fracMap e.valSym τ v_llbc :=
  (ownValLoanFracCore_congr_ctx env (Γ_symB₁ := Γ_symB.substLoan ℓ_g ℓ_n) (Γ_symB₂ := Γ_symB) γt false (fun _ _ => rfl) (fun _ _ => rfl)
    (fun s h => by have hc := os_evac_containsSymB_false_of_hasNoSymB _ (e.substLoan ℓ_g ℓ_n).noSymB s; dsimp only [SymBValEntry.substLoan] at hc; rw [hc] at h; cases h)
    (fun s _ h _ => by have hc := os_evac_containsSymB_false_of_hasNoSymB _ (e.substLoan ℓ_g ℓ_n).noSymB s; dsimp only [SymBValEntry.substLoan] at hc; rw [hc] at h; cases h) (fun _ _ => rfl) (fun _ _ => rfl)).trans
  (ownValLoanFracCore_substLoan env Γ Γ_symB S γt false e.valSym τ v_llbc ℓ_g ℓ_n hLg hLne hfr
    (fun s _ h _ => by simp [os_evac_containsSymB_false_of_hasNoSymB e.valSym e.noSymB s] at h)
    fun p ℓ hne => by by_cases h : ℓ = ℓ_n; { subst h; simp }; { simp [beq_false_of_ne h, beq_false_of_ne hne] })
mutual
  private theorem os_ownValLoanFrac_evacLoan_symB (env : HiTypeEnv T GF Eff pc)
      {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (ℓ_ghost ℓ_new : LLBC.Loan)
      (hL_ghost : L' ℓ_ghost = L ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ)
      (hfr_sb : ∀ σ e, Γ_symB.get? σ = some e →
        e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false) :
      ∀ (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        v_sym.containsLoan ℓ_ghost = false →
        OwnValLoanFrac env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F v_sym τ v_llbc ⊣⊢@{IProp GF}
          OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc
    | F, .bool _, τ, v_llbc, _ | F, .int _ _, τ, v_llbc, _ | F, .char _, τ, v_llbc, _
    | F, .fnDef _, τ, v_llbc, _ | F, .boxDerefPtr _ _, τ, v_llbc, _ | F, .bot _, τ, v_llbc, _
    | F, .borrowFake _, τ, v_llbc, _ | F, .sym _ _, τ, v_llbc, _ | F, .ignored _, τ, v_llbc, _ =>
      OwnValLoanFrac_congr_ctx env γt (fun _ h => by simp [SymVal.containsLoan] at h) (fun _ _ => rfl)
        (fun _ h => by simp [SymVal.containsSymB] at h) (fun _ _ h _ => by simp [SymVal.containsSymB] at h)
        (fun _ h => by simp [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] at h) (fun _ _ => rfl)
    | F, .loanMut ℓ _, τ, v_llbc, hfr => by
      simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hfr
      exact OwnValLoanFrac_congr_ctx env γt
        (fun ℓ' h => by simp only [SymVal.containsLoan, beq_iff_eq] at h; subst h; exact hL_ne ℓ' hfr.symm)
        (fun _ _ => rfl) (fun _ h => by simp [SymVal.containsSymB] at h)
        (fun _ _ h _ => by simp [SymVal.containsSymB] at h)
        (fun _ h => by simp [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] at h) (fun _ _ => rfl)
    | F, .borrowShr ℓ _, τ, v_llbc, hfr | F, .borrowRes ℓ _, τ, v_llbc, hfr => by
      simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hfr
      exact OwnValLoanFrac_congr_ctx env γt
        (fun ℓ' h => by simp only [SymVal.containsLoan, beq_iff_eq] at h; subst h; exact hL_ne ℓ' hfr.symm)
        (fun _ _ => rfl) (fun _ h => by simp [SymVal.containsSymB] at h)
        (fun _ _ h _ => by simp [SymVal.containsSymB] at h)
        (fun ℓ' h => by
          rcases h with h1 | h2
          · simp [SymVal.containsLoanShr] at h1
          · simp only [SymVal.containsBorrowShrRes, beq_iff_eq] at h2; subst h2; rw [hL_ne ℓ' hfr.symm]) (fun _ _ => rfl)
    | F, .symB σ τ_b, τ, v_llbc, _ => by
      refine (OwnValLoanFrac_symB_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F σ τ_b τ v_llbc).trans
        (.trans ?_ (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ τ_b τ v_llbc).symm)
      rw [SymBValEnv.get?_substLoan]; isplit <;> iintro ⟨%e, %hg, Hval, Hin⟩
      · rcases Option.map_eq_some_iff.mp hg with ⟨e₀, hg₀, rfl⟩
        iexists e₀; isplitr; { ipureintro; exact hg₀ }
        irevert Hval Hin; dsimp only [SymBValEntry.substLoan]; iintro Hval Hin; have hfg := hfr_sb σ e₀ hg₀
        isplitl [Hval]
        · iapply (os_evac_ownValCore_false_substLoan env (L := L) (L' := L') Γ Γ_symB S γt e₀ τ v_llbc ℓ_ghost ℓ_new hL_ghost hL_ne hfg.1).1; iexact Hval
        · iapply (OwnSymBInner_substLoan env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne e₀.inner e₀.valSym e₀.origTy hfg.2).mp
          iapply (OwnSymBInner_congr_ctx env (Γ_symB₁ := Γ_symB.substLoan ℓ_ghost ℓ_new) (Γ_symB₂ := Γ_symB) γt (e₀.inner.substLoan ℓ_ghost ℓ_new) (e₀.valSym.substLoan ℓ_ghost ℓ_new) e₀.origTy (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).mp; iexact Hin
      · iexists e.substLoan ℓ_ghost ℓ_new; isplitr; { ipureintro; simp [hg] }
        dsimp only [SymBValEntry.substLoan]; have hfg := hfr_sb σ e hg
        isplitl [Hval]
        · iapply (os_evac_ownValCore_false_substLoan env (L := L) (L' := L') Γ Γ_symB S γt e τ v_llbc ℓ_ghost ℓ_new hL_ghost hL_ne hfg.1).2; iexact Hval
        · iapply (OwnSymBInner_congr_ctx env (Γ_symB₁ := Γ_symB.substLoan ℓ_ghost ℓ_new) (Γ_symB₂ := Γ_symB) γt (e.inner.substLoan ℓ_ghost ℓ_new) (e.valSym.substLoan ℓ_ghost ℓ_new) e.origTy (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).mpr
          iapply (OwnSymBInner_substLoan env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne e.inner e.valSym e.origTy hfg.2).mpr; iexact Hin
    | F, .box inner, τ, v_llbc, hfr => by
      have hnot : ∀ t ℓ σ snap, SymVal.box inner ≠ .bot t ∧ SymVal.box inner ≠ .loanMut ℓ t ∧ SymVal.box inner ≠ .ignored t ∧ SymVal.box inner ≠ .sym σ t ∧ SymVal.box inner ≠ .symB σ t ∧ SymVal.box inner ≠ .loanShr ℓ snap := fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F (.box inner) v_llbc hnot τ).trans (.trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box inner) v_llbc hnot τ).symm)
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        cases v_llbc with
        | box p_h iv =>
          refine (OwnValLoanFrac_box_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F inner innerTy p_h iv).trans (.trans ?_ (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_h iv).symm)
          exact os_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F.atInner inner innerTy iv (by simpa [SymVal.containsLoan] using hfr)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .borrowMut ℓ inner, τ, v_llbc, hfr => by
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
      have hL_eq : L' ℓ = L ℓ := hL_ne ℓ hfr.1.symm
      have hnot : ∀ t ℓ' σ snap, SymVal.borrowMut ℓ inner ≠ .bot t ∧ SymVal.borrowMut ℓ inner ≠ .loanMut ℓ' t ∧ SymVal.borrowMut ℓ inner ≠ .ignored t ∧ SymVal.borrowMut ℓ inner ≠ .sym σ t ∧ SymVal.borrowMut ℓ inner ≠ .symB σ t ∧ SymVal.borrowMut ℓ inner ≠ .loanShr ℓ' snap := fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F (.borrowMut ℓ inner) v_llbc hnot τ).trans (.trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowMut ℓ inner) v_llbc hnot τ).symm)
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        cases k with
        | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
        | Mut =>
          have ih := fun v_in => os_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F.atInner inner innerTy v_in hfr.2
          cases huns : isUnsizedTarget env innerTy with
          | false =>
            refine (OwnValLoanFrac_borrowMut_sized_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F ℓ inner ρ innerTy v_llbc huns).trans (.trans ?_ (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc huns).symm)
            rw [hL_eq]; isplit <;> iintro ⟨%v_in, %hv, H⟩ <;> iexists v_in <;> (isplitr; { ipureintro; exact hv })
            · iapply (ih v_in).mp; iexact H
            · iapply (ih v_in).mpr; iexact H
          | true =>
            cases hsem : env.resolveSem? innerTy with
            | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [huns, ↓reduceIte, hsem]; exact .rfl
            | some I =>
              have hunsized : I.resolvedTy.pointee.layout.isSized = false := by simpa [isUnsizedTarget, hsem] using huns
              refine (OwnValLoanFrac_borrowMut_unsized_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F ℓ inner ρ innerTy v_llbc hsem hunsized).trans (.trans ?_ (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc hsem hunsized).symm)
              rw [hL_eq]
              isplit <;> iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hrec⟩ <;>
                iexists ℓ_w, p', v_in <;> (isplitr; { ipureintro; exact hv }) <;> (isplitr; { iexact Ha }) <;>
                (isplitl [Hdisj]; { iexact Hdisj }) <;> (isplitl [Hpl]; { iexact Hpl })
              · iapply (ih v_in).mp; iexact Hrec
              · iapply (ih v_in).mpr; iexact Hrec
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .loanShr ℓ snap, τ, v_llbc, hfr => by
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
      have hL_eq : L' ℓ = L ℓ := hL_ne ℓ hfr.1.symm
      cases hp : S.get? (L ℓ) with
      | none =>
        have hp' : S.get? (L' ℓ) = none := by rw [hL_eq, hp]
        refine (OwnValLoanFrac_loanShr_unfolded_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F ℓ snap τ v_llbc hp').trans (.trans ?_ (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp).symm)
        rw [hL_eq]; have ih := fun u_s => os_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F.atInner snap τ u_s hfr.2
        isplit <;> iintro ⟨%u_s, %hv, H⟩ <;> iexists u_s <;> (isplitr; { ipureintro; exact hv })
        · iapply (ih u_s).mp; iexact H
        · iapply (ih u_s).mpr; iexact H
      | some e =>
        have hp' : S.get? (L' ℓ) = some e := by rw [hL_eq, hp]
        cases hos : e.ownsSnap with
        | true =>
          refine (OwnValLoanFrac_loanShr_pinned_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F ℓ snap τ v_llbc hp' hos).trans (.trans ?_ (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm)
          rw [hL_eq]; exact .rfl
        | false =>
          refine (OwnValLoanFrac_loanShr_compound_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F ℓ snap τ v_llbc hp' hos).trans (.trans ?_ (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm)
          rw [hL_eq]; exact BI.sep_congr .rfl (os_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F.atInner snap τ e.valLlbc hfr.2)
    | F, .tuple fs, τ, v_llbc, hfr => by
      rw [SymVal.containsLoan] at hfr; have hm := os_evac_containsLoan_list_false hfr
      have hnot : ∀ t ℓ σ snap, SymVal.tuple fs ≠ .bot t ∧ SymVal.tuple fs ≠ .loanMut ℓ t ∧ SymVal.tuple fs ≠ .ignored t ∧ SymVal.tuple fs ≠ .sym σ t ∧ SymVal.tuple fs ≠ .symB σ t ∧ SymVal.tuple fs ≠ .loanShr ℓ snap := fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F (.tuple fs) v_llbc hnot τ).trans (.trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.tuple fs) v_llbc hnot τ).symm)
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | tuple τs =>
        cases v_llbc with
        | tuple vs =>
          refine (OwnValLoanFrac_tuple_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F fs τs vs).trans (.trans ?_ (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).symm)
          exact BI.sep_congr .rfl (os_ownValLoanFracList_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F 0 fs τs vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          cases hst : structFieldSymTys? env.krate id rs ts cs trs with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [hst]; exact .rfl
          | some fTys =>
            refine (OwnValLoanFrac_struct_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F fs id rs ts cs trs vs hst).trans (.trans ?_ (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).symm)
            exact BI.sep_congr .rfl (os_ownValLoanFracList_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F 0 fs fTys vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .variant tyId vid disc fs, τ, v_llbc, hfr => by
      rw [SymVal.containsLoan] at hfr; have hm := os_evac_containsLoan_list_false hfr
      have hnot : ∀ t ℓ σ snap, SymVal.variant tyId vid disc fs ≠ .bot t ∧ SymVal.variant tyId vid disc fs ≠ .loanMut ℓ t ∧ SymVal.variant tyId vid disc fs ≠ .ignored t ∧ SymVal.variant tyId vid disc fs ≠ .sym σ t ∧ SymVal.variant tyId vid disc fs ≠ .symB σ t ∧ SymVal.variant tyId vid disc fs ≠ .loanShr ℓ snap := fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F (.variant tyId vid disc fs) v_llbc hnot τ).trans (.trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.variant tyId vid disc fs) v_llbc hnot τ).symm)
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          by_cases h1 : tyId = tyId'
          · by_cases h2 : disc = d'
            · subst h1 h2
              cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hen]; exact .rfl
              | some vTys =>
                refine (OwnValLoanFrac_variant_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F tyId vid disc fs rs ts cs trs vs hen).trans (.trans ?_ (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs hen).symm)
                exact BI.sep_congr .rfl (os_ownValLoanFracList_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F 0 fs vTys vs hm)
            · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_false_of_ne h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact .rfl
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_false_of_ne h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact .rfl
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .array elemTy es, τ, v_llbc, hfr => by
      rw [SymVal.containsLoan] at hfr; have hm := os_evac_containsLoan_list_false hfr
      have hnot : ∀ t ℓ σ snap, SymVal.array elemTy es ≠ .bot t ∧ SymVal.array elemTy es ≠ .loanMut ℓ t ∧ SymVal.array elemTy es ≠ .ignored t ∧ SymVal.array elemTy es ≠ .sym σ t ∧ SymVal.array elemTy es ≠ .symB σ t ∧ SymVal.array elemTy es ≠ .loanShr ℓ snap := fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F (.array elemTy es) v_llbc hnot τ).trans (.trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.array elemTy es) v_llbc hnot τ).symm)
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_array_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F elemTy elemTy' es len vs).trans (.trans ?_ (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm)
          exact BI.sep_congr .rfl (os_ownValLoanFracList_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F 0 es (List.replicate es.length elemTy') vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .slice elemTy es, τ, v_llbc, hfr => by
      rw [SymVal.containsLoan] at hfr; have hm := os_evac_containsLoan_list_false hfr
      have hnot : ∀ t ℓ σ snap, SymVal.slice elemTy es ≠ .bot t ∧ SymVal.slice elemTy es ≠ .loanMut ℓ t ∧ SymVal.slice elemTy es ≠ .ignored t ∧ SymVal.slice elemTy es ≠ .sym σ t ∧ SymVal.slice elemTy es ≠ .symB σ t ∧ SymVal.slice elemTy es ≠ .loanShr ℓ snap := fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F (.slice elemTy es) v_llbc hnot τ).trans (.trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.slice elemTy es) v_llbc hnot τ).symm)
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | slice elemTy' =>
        cases v_llbc with
        | slice vs =>
          refine (OwnValLoanFrac_slice_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F elemTy elemTy' es vs).trans (.trans ?_ (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).symm)
          exact BI.sep_congr .rfl (os_ownValLoanFracList_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F 0 es (List.replicate es.length elemTy') vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_slice_at_array_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F elemTy elemTy' es len vs).trans (.trans ?_ (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm)
          exact BI.sep_congr .rfl (os_ownValLoanFracList_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F 0 es (List.replicate es.length elemTy') vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  termination_by _ v_sym _ _ => (sizeOf v_sym, 0)
  decreasing_by all_goals simp_wf; all_goals omega
  private theorem os_ownValLoanFracList_evacLoan_symB (env : HiTypeEnv T GF Eff pc)
      {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (ℓ_ghost ℓ_new : LLBC.Loan)
      (hL_ghost : L' ℓ_ghost = L ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ)
      (hfr_sb : ∀ σ e, Γ_symB.get? σ = some e → e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.containsLoan ℓ_ghost = false) →
        OwnValLoanFracList env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F k fs τs vs ⊣⊢@{IProp GF}
          OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs
    | _, _, [], [], [], _ => by
      unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
    | F, k, [], [], _ :: _, _ | F, k, [], _ :: _, _, _
    | F, k, _ :: _, [], _, _ | F, k, _ :: _, _ :: _, [], _ =>
      (OwnValLoanFracList_mismatch_len_false env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F k _ _ _ (by simp)).trans
        (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k _ _ _ (by simp)).symm
    | F, k, f :: fs', t :: ts, v :: vs', hfr => by
      refine (OwnValLoanFracList_cons_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F k f fs' t ts v vs').trans ?_
      refine .trans ?_ (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs' t ts v vs').symm
      exact BI.sep_congr
        (os_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb (F.atIdx k) f t v (hfr f (.head _)))
        (os_ownValLoanFracList_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F (k + 1) fs' ts vs' (fun g hg => hfr g (.tail _ hg)))
  termination_by _ _ fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end
private theorem os_valShrFracSum_congr_F_noLoan (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_ghost ℓ_new ℓ_phys : LLBC.Loan) {F₁ F₂ : BorShrFracMap}
    (hF : ∀ p ℓ, ℓ ≠ ℓ_ghost → ℓ ≠ ℓ_new → F₁.get? p ℓ = F₂.get? p ℓ) :
    ∀ v : SymVal, v.containsLoan ℓ_ghost = false → v.containsLoan ℓ_new = false →
      valShrFracSum ownsSnap L F₁ ℓ_phys v = valShrFracSum ownsSnap L F₂ ℓ_phys v := by
  intro v; induction v using SymVal.ind generalizing F₁ F₂ with
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    intro h1 h2; simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at h1 h2
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    rw [hF [] ℓ h1.symm h2.symm]
  | loanShr ℓ snap ih =>
    intro h1 h2; simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at h1 h2
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only; split
    · rfl
    · exact ih (fun p ℓ' h => hF (0 :: p) ℓ' h) h1.2 h2.2
  | box _ ih =>
    intro h1 h2; rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    exact ih (fun p ℓ' h => hF (0 :: p) ℓ' h) (by simpa [SymVal.containsLoan] using h1) (by simpa [SymVal.containsLoan] using h2)
  | borrowMut _ _ ih =>
    intro h1 h2; simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at h1 h2
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    exact ih (fun p ℓ' h => hF (0 :: p) ℓ' h) h1.2 h2.2
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h1 h2
    rw [SymVal.containsLoan] at h1 h2
    have hm1 := os_evac_containsLoan_list_false h1
    have hm2 := os_evac_containsLoan_list_false h2
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    suffices ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ F₁' F₂', (∀ p ℓ, ℓ ≠ ℓ_ghost → ℓ ≠ ℓ_new → F₁'.get? p ℓ = F₂'.get? p ℓ) →
          valShrFracSum ownsSnap L F₁' ℓ_phys g = valShrFracSum ownsSnap L F₂' ℓ_phys g) →
        valShrFracSumList ownsSnap L F₁ ℓ_phys k gs = valShrFracSumList ownsSnap L F₂ ℓ_phys k gs from
      this 0 fs fun g hg F₁' F₂' hF' => ih g hg hF' (hm1 g hg) (hm2 g hg)
    intro k gs hih; induction gs generalizing k with
    | nil => rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]
    | cons g gs ih_g =>
      rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
      rw [hih g (.head _) (F₁.atIdx k) (F₂.atIdx k) (fun p ℓ' h => hF (k :: p) ℓ' h),
          ih_g (k + 1) (fun z hz => hih z (.tail _ hz))]
  | _ => intro _ _; rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
private theorem os_valResFracSum_congr_F_noLoan (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_ghost ℓ_new ℓ_phys : LLBC.Loan) {F₁ F₂ : BorShrFracMap}
    (hF : ∀ p ℓ, ℓ ≠ ℓ_ghost → ℓ ≠ ℓ_new → F₁.get? p ℓ = F₂.get? p ℓ) :
    ∀ v : SymVal, v.containsLoan ℓ_ghost = false → v.containsLoan ℓ_new = false →
      valResFracSum ownsSnap L F₁ ℓ_phys v = valResFracSum ownsSnap L F₂ ℓ_phys v := by
  intro v; induction v using SymVal.ind generalizing F₁ F₂ with
  | borrowRes ℓ _ =>
    intro h1 h2; simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at h1 h2
    rw [valResFracSum.eq_def, valResFracSum.eq_def]; dsimp only
    rw [hF [] ℓ h1.symm h2.symm]
  | loanShr ℓ snap ih =>
    intro h1 h2; simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at h1 h2
    rw [valResFracSum.eq_def, valResFracSum.eq_def]; dsimp only; split
    · rfl
    · exact ih (fun p ℓ' h => hF (0 :: p) ℓ' h) h1.2 h2.2
  | box _ ih =>
    intro h1 h2; rw [valResFracSum.eq_def, valResFracSum.eq_def]
    exact ih (fun p ℓ' h => hF (0 :: p) ℓ' h) (by simpa [SymVal.containsLoan] using h1) (by simpa [SymVal.containsLoan] using h2)
  | borrowMut _ _ ih =>
    intro h1 h2; simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at h1 h2
    rw [valResFracSum.eq_def, valResFracSum.eq_def]
    exact ih (fun p ℓ' h => hF (0 :: p) ℓ' h) h1.2 h2.2
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h1 h2
    rw [SymVal.containsLoan] at h1 h2
    have hm1 := os_evac_containsLoan_list_false h1
    have hm2 := os_evac_containsLoan_list_false h2
    rw [valResFracSum.eq_def, valResFracSum.eq_def]
    suffices ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ F₁' F₂', (∀ p ℓ, ℓ ≠ ℓ_ghost → ℓ ≠ ℓ_new → F₁'.get? p ℓ = F₂'.get? p ℓ) →
          valResFracSum ownsSnap L F₁' ℓ_phys g = valResFracSum ownsSnap L F₂' ℓ_phys g) →
        valResFracSumList ownsSnap L F₁ ℓ_phys k gs = valResFracSumList ownsSnap L F₂ ℓ_phys k gs from
      this 0 fs fun g hg F₁' F₂' hF' => ih g hg hF' (hm1 g hg) (hm2 g hg)
    intro k gs hih; induction gs generalizing k with
    | nil => rw [valResFracSumList.eq_def, valResFracSumList.eq_def]
    | cons g gs ih_g =>
      rw [valResFracSumList.eq_def, valResFracSumList.eq_def]; dsimp only
      rw [hih g (.head _) (F₁.atIdx k) (F₂.atIdx k) (fun p ℓ' h => hF (k :: p) ℓ' h),
          ih_g (k + 1) (fun z hz => hih z (.tail _ hz))]
  | _ => intro _ _; rw [valResFracSum.eq_def, valResFracSum.eq_def]
private theorem os_absEntries_congr_ren_noLoan (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_ghost ℓ_new ℓ_phys : LLBC.Loan) (hne : ℓ_ghost ≠ ℓ_new) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      (∀ e ∈ es, e.containsLoan ℓ_ghost = false ∧ e.containsLoan ℓ_new = false) →
      absEntriesShrFracSum ownsSnap L es (fs.map (AbsEntryFrac.substLoan ℓ_ghost ℓ_new)) ℓ_phys =
        absEntriesShrFracSum ownsSnap L es fs ℓ_phys ∧
      absEntriesSymBShrFracSum ownsSnap Γ_symB L es (fs.map (AbsEntryFrac.substLoan ℓ_ghost ℓ_new)) ℓ_phys =
        absEntriesSymBShrFracSum ownsSnap Γ_symB L es fs ℓ_phys ∧
      absEntriesResFracSum ownsSnap L es (fs.map (AbsEntryFrac.substLoan ℓ_ghost ℓ_new)) ℓ_phys =
        absEntriesResFracSum ownsSnap L es fs ℓ_phys
  | [], _, _ | _, [], _ => by simp [absEntriesShrFracSum, absEntriesSymBShrFracSum, absEntriesResFracSum]
  | e :: es, f :: fs, hfr => by
    have ih := os_absEntries_congr_ren_noLoan ownsSnap Γ_symB L ℓ_ghost ℓ_new ℓ_phys hne es fs (fun g hg => hfr g (.tail _ hg))
    simp only [List.map_cons, absEntriesShrFracSum_cons, absEntriesSymBShrFracSum_cons, absEntriesResFracSum_cons,
      ih.1, ih.2.1, ih.2.2]
    have he := hfr e (.head _)
    have hF_eq : ∀ (F : BorShrFracMap) p ℓ, ℓ ≠ ℓ_ghost → ℓ ≠ ℓ_new → (F.renameLoan ℓ_ghost ℓ_new).get? p ℓ = F.get? p ℓ :=
      fun F p ℓ h1 _ => by simp [beq_false_of_ne h1]
    refine ⟨congrArg (· + _) ?_, congrArg (· + _) ?_, congrArg (· + _) ?_⟩
    · cases e with
      | borrowShr ℓ _ => cases f <;> rfl
      | borrowMut _ v =>
        simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he
        cases f with
        | sub F_in =>
          have hval := os_valShrFracSum_congr_F_noLoan ownsSnap L ℓ_ghost ℓ_new ℓ_phys (hF_eq F_in) v he.1.2 he.2.2
          cases v <;> first | rfl | exact hval
        | _ => cases v <;> rfl
      | loanShr ℓ snap =>
        simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he
        cases f with
        | sub F_in =>
          dsimp only [AbsEntryFrac.substLoan, absEntryFracVal]; split
          · rfl
          · exact os_valShrFracSum_congr_F_noLoan ownsSnap L ℓ_ghost ℓ_new ℓ_phys (hF_eq F_in) snap he.1.2 he.2.2
        | _ => rfl
      | _ => cases f <;> rfl
    · cases e <;> cases f <;> rfl
    · cases e with
      | borrowMut _ v =>
        simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he
        cases f with
        | sub F_in =>
          have hval := os_valResFracSum_congr_F_noLoan ownsSnap L ℓ_ghost ℓ_new ℓ_phys (hF_eq F_in) v he.1.2 he.2.2
          cases v <;> first | rfl | exact hval
        | _ => cases v <;> rfl
      | loanShr ℓ snap =>
        simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he
        cases f with
        | sub F_in =>
          dsimp only [AbsEntryFrac.substLoan, absEntryResFracVal]; split
          · rfl
          · exact os_valResFracSum_congr_F_noLoan ownsSnap L ℓ_ghost ℓ_new ℓ_phys (hF_eq F_in) snap he.1.2 he.2.2
        | _ => rfl
      | _ => cases f <;> rfl
private theorem os_stateShrFracSumPhys_congr_F_noLoan (ownsSnap : LLBC.Loan → Bool) (krate : Crate)
    (Ω : SymState) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_ghost ℓ_new ℓ_phys : LLBC.Loan) (complSyms : List SymId) (hne : ℓ_ghost ≠ ℓ_new)
    (hfresh_g : Ω.LoanFresh ℓ_ghost) (hfresh_n : Ω.LoanFresh ℓ_new) :
    stateShrFracSumPhys ownsSnap krate Ω Γ_symB L
        (fun y => (F_loc y).renameLoan ℓ_ghost ℓ_new)
        (fun u => (F_anon u).renameLoan ℓ_ghost ℓ_new)
        (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_ghost ℓ_new)) ℓ_phys complSyms =
      stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms := by
  have hF_eq : ∀ (F : BorShrFracMap) p ℓ, ℓ ≠ ℓ_ghost → ℓ ≠ ℓ_new → (F.renameLoan ℓ_ghost ℓ_new).get? p ℓ = F.get? p ℓ :=
    fun F p ℓ h1 _ => by simp [beq_false_of_ne h1]
  unfold stateShrFracSumPhys
  congr 1
  · congr 1
    · congr 1
      · refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, s⟩ hm => ?_
        cases s with | dead _ => rfl | live v =>
          have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
          have hg := Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inl ⟨x, v, hx, hc⟩)
          have hn := Bool.eq_false_iff.mpr fun hc => hfresh_n (Or.inl ⟨x, v, hx, hc⟩)
          dsimp only; rw [os_valShrFracSum_congr_F_noLoan ownsSnap L ℓ_ghost ℓ_new ℓ_phys (hF_eq (F_loc x)) v hg hn]
      · refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => ?_
        have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
        have hg := Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
        have hn := Bool.eq_false_iff.mpr fun hc => hfresh_n (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
        dsimp only; rw [os_valShrFracSum_congr_F_noLoan ownsSnap L ℓ_ghost ℓ_new ℓ_phys (hF_eq (F_anon u)) v hg hn]
    · refine os_rat_sum_eq Ω.abs _ _ fun A hA => ?_
      have hA_fr : ∀ e ∈ A.entries, e.containsLoan ℓ_ghost = false ∧ e.containsLoan ℓ_new = false := fun e he =>
        ⟨Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩))),
         Bool.eq_false_iff.mpr fun hc => hfresh_n (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))⟩
      have ha := os_absEntries_congr_ren_noLoan ownsSnap Γ_symB L ℓ_ghost ℓ_new ℓ_phys hne A.entries (F_abs A.id) hA_fr
      rw [ha.1, ha.2.1]
private theorem os_rootShrShadowed_congr_F_noLoan (krate : Crate) (ownsSnap : LLBC.Loan → Bool)
    (Ω : SymState) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_ghost ℓ_new ℓ_root ℓ_phys : LLBC.Loan) (complSyms : List SymId) (hne : ℓ_ghost ≠ ℓ_new)
    (hfresh_g : Ω.LoanFresh ℓ_ghost) (hfresh_n : Ω.LoanFresh ℓ_new)
    (hsh : RootShrShadowed krate ownsSnap Ω Γ_symB L
      (fun y => (F_loc y).renameLoan ℓ_ghost ℓ_new)
      (fun u => (F_anon u).renameLoan ℓ_ghost ℓ_new)
      (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_ghost ℓ_new)) ℓ_root ℓ_phys complSyms) :
    RootShrShadowed krate ownsSnap Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms := by
  have hF_eq : ∀ (F : BorShrFracMap) p ℓ, ℓ ≠ ℓ_ghost → ℓ ≠ ℓ_new → (F.renameLoan ℓ_ghost ℓ_new).get? p ℓ = F.get? p ℓ :=
    fun F p ℓ h1 _ => by simp [beq_false_of_ne h1]
  obtain ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩ := hsh
  refine ⟨⟨hl, ha, fun A hA => ?_, hcp⟩, ⟨fun ℓ_v hne_r hL => ?_, fun ℓ_v hne_r hL => ?_⟩⟩
  · have hA_fr : ∀ e ∈ A.entries, e.containsLoan ℓ_ghost = false ∧ e.containsLoan ℓ_new = false := fun e he =>
      ⟨Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩))),
       Bool.eq_false_iff.mpr fun hc => hfresh_n (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))⟩
    have h1 := (os_absEntries_congr_ren_noLoan ownsSnap Γ_symB L ℓ_ghost ℓ_new ℓ_phys hne A.entries (F_abs A.id) hA_fr).2.1
    rw [← h1]; exact hab A hA
  · rw [show stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB F_loc F_anon F_abs ℓ_v complSyms =
        stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB
          (fun y => (F_loc y).renameLoan ℓ_ghost ℓ_new) (fun u => (F_anon u).renameLoan ℓ_ghost ℓ_new)
          (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_ghost ℓ_new)) ℓ_v complSyms from
      (os_stateShrFracSumPhys_congr_F_noLoan (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB id F_loc F_anon F_abs
        ℓ_ghost ℓ_new ℓ_v complSyms hne hfresh_g hfresh_n).symm]
    exact hs ℓ_v hne_r hL
  · have hres_eq : stateResOnlyFracSum (fun ℓ => ownsSnap (L ℓ)) Ω id F_loc F_anon F_abs ℓ_v =
        stateResOnlyFracSum (fun ℓ => ownsSnap (L ℓ)) Ω id
          (fun y => (F_loc y).renameLoan ℓ_ghost ℓ_new) (fun u => (F_anon u).renameLoan ℓ_ghost ℓ_new)
          (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_ghost ℓ_new)) ℓ_v := by
      unfold stateResOnlyFracSum; congr 1
      · congr 1
        · refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, s⟩ hm => ?_
          cases s with | dead _ => rfl | live v =>
            have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
            have hg := Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inl ⟨x, v, hx, hc⟩)
            have hn := Bool.eq_false_iff.mpr fun hc => hfresh_n (Or.inl ⟨x, v, hx, hc⟩)
            exact (os_valResFracSum_congr_F_noLoan (fun ℓ => ownsSnap (L ℓ)) id ℓ_ghost ℓ_new ℓ_v (hF_eq (F_loc x)) v hg hn).symm
        · refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => ?_
          have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
          have hg := Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
          have hn := Bool.eq_false_iff.mpr fun hc => hfresh_n (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
          exact (os_valResFracSum_congr_F_noLoan (fun ℓ => ownsSnap (L ℓ)) id ℓ_ghost ℓ_new ℓ_v (hF_eq (F_anon u)) v hg hn).symm
      · refine os_rat_sum_eq Ω.abs _ _ fun A hA => ?_
        have hA_fr : ∀ e ∈ A.entries, e.containsLoan ℓ_ghost = false ∧ e.containsLoan ℓ_new = false := fun e he =>
          ⟨Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩))),
           Bool.eq_false_iff.mpr fun hc => hfresh_n (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))⟩
        exact (os_absEntries_congr_ren_noLoan (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ_ghost ℓ_new ℓ_v hne A.entries (F_abs A.id) hA_fr).2.2.symm
    rw [hres_eq]; exact hr ℓ_v hne_r hL
private theorem os_interpAbsShrDagEager_evacFreshLoan (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (shrReqs : AbsId → List (LLBC.Loan × Qp)) (F_abs : AbsId → List AbsEntryFrac)
    (Ω : SymState) (ℓ_ghost ℓ_new : LLBC.Loan)
    (hfresh_g : Ω.LoanFresh ℓ_ghost) (hfresh_n : Ω.LoanFresh ℓ_new)
    (hL_ghost : L' ℓ_ghost = L ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      InterpAbsShrDagEager env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt shrReqs F_abs Ω := by
  unfold InterpAbsShrDagEager
  iintro ⟨%hp, Hlist⟩; isplitr; { ipureintro; exact hp }
  istop; refine BigSepL.bigSepL_mono fun {_} {A} hm => ?_
  have hA := List.mem_of_getElem? hm
  have hL_ent : ∀ e ∈ A.entries, ∀ f,
      InterpAbsEntryF env L Γ Γ_symB S γt e f ⊢@{IProp GF}
        InterpAbsEntryF env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt e f := fun e he f => by
    have he_g : e.containsLoan ℓ_ghost = false := Bool.eq_false_iff.mpr fun hc =>
      hfresh_g (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
    have he_n : e.containsLoan ℓ_new = false := Bool.eq_false_iff.mpr fun hc =>
      hfresh_n (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
    unfold InterpAbsEntryF
    cases e with
    | borrowShr ℓ _ =>
      dsimp only
      simp only [AbsProjEntry.containsLoan, beq_eq_false_iff_ne] at he_g
      rw [hL_ne ℓ he_g.symm]
    | loanMut _ _ | projLoans _ _ _ | symProj _ _ _ _ => exact .rfl
    | borrowMut ℓ v =>
      cases v with | ignored _ => exact .rfl | _ =>
        cases f with
        | sub F_in =>
          simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he_g
          iintro ⟨%τ_v, %v_llbc, Hfrac⟩; iexists τ_v, v_llbc
          iapply (os_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne
            hfr_sb F_in _ τ_v v_llbc he_g.2).2
          iexact Hfrac
        | _ => exact .rfl
    | loanShr ℓ snap =>
      dsimp only
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he_g
      rw [hL_ne ℓ he_g.1.symm]
      cases S.get? (L ℓ) with
      | none =>
        cases f with
        | sub F_in =>
          iintro ⟨%τ_s, %u_s, Hfrac⟩; iexists τ_s, u_s
          iapply (os_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne
            hfr_sb F_in snap τ_s u_s he_g.2).2
          iexact Hfrac
        | _ => exact .rfl
      | some pin =>
        dsimp only
        cases pin.ownsSnap with
        | true => simp only [↓reduceIte]; exact .rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases f with
          | sub F_in =>
            iintro ⟨%τ_s, Hfrac⟩; iexists τ_s
            iapply (os_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne
              hfr_sb F_in snap τ_s pin.valLlbc he_g.2).2
            iexact Hfrac
          | _ => exact .rfl
    | projBorrows σ _ R =>
      unfold InterpAbsEntry; dsimp only; rw [SymBValEnv.get?_substLoan]
      cases hget : Γ_symB.get? σ with
      | none => exact .rfl
      | some entry =>
        dsimp only [Option.map_some]
        have hfg := hfr_sb σ entry hget
        have hbr1 : entry.valSym.containsBorrowShrRes ℓ_ghost = false := Bool.eq_false_iff.mpr fun h => by
          have hc := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hfg.1] at hc; cases hc
        have hbr2 : entry.inner.containsBorrowShrRes ℓ_ghost = false := Bool.eq_false_iff.mpr fun h => by
          have hc := SymBInnerSnap.containsLoan_of_containsBorrowShrRes h; rw [hfg.2] at hc; cases hc
        rw [symBInnerTokBag_substLoan env.krate S γt R entry ℓ_ghost ℓ_new hL_ghost hL_ne hbr2]
        dsimp only [SymBValEntry.substLoan]
        rw [typedValShrTokBag_substLoan env.krate S γt R entry.fracMap ℓ_ghost ℓ_new hL_ghost hL_ne entry.valSym entry.origTy hbr1]
  have hfilter : ∀ pred : (AbsProjEntry × AbsEntryFrac) → Bool,
      ([∗list] p ∈ (A.entries.zip (F_abs A.id)).filter pred, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
      ([∗list] p ∈ (A.entries.zip (F_abs A.id)).filter pred,
        InterpAbsEntryF env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt p.1 p.2) :=
    fun pred => BigSepL.bigSepL_mono fun {_} {p} hm' =>
      hL_ent p.1 (List.of_mem_zip (List.mem_filter.mp (List.mem_of_getElem? hm')).1).1 p.2
  have hreq_congr : ∀ p ∈ shrReqs A.id, L' p.1 = L p.1 := fun p hmem => by
    obtain ⟨sn, hsn⟩ := hp.2.1 A hA p hmem
    have hne : p.1 ≠ ℓ_ghost := fun heq => hfresh_g (heq ▸ Or.inr (Or.inr (Or.inr ⟨A, hA,
      List.any_eq_true.mpr ⟨_, hsn, by simp [AbsProjEntry.containsLoan]⟩⟩)))
    exact hL_ne p.1 hne
  have hreq_bag : InterpAbsLoanShrIn S L γt (shrReqs A.id) ⊣⊢@{IProp GF}
      InterpAbsLoanShrIn S L' γt (shrReqs A.id) :=
    InterpAbsLoanShrIn_congr_ctx γt (shrReqs A.id) (fun p hmem => (hreq_congr p hmem).symm)
      (fun p hmem => by rw [hreq_congr p hmem])
  unfold OwnAbsShrEntryEager
  cases hreq : shrReqs A.id with
  | nil =>
    dsimp only; iintro ⟨%hl, Hl, Hnl⟩
    isplitr; { ipureintro; exact hl }
    isplitl [Hl]; { iapply (hfilter (fun p => p.1.isLoanShr)); iexact Hl }
    iapply (hfilter (fun p => !p.1.isLoanShr)); iexact Hnl
  | cons p reqs =>
    dsimp only; iintro ⟨%hl, Hl, Hw⟩
    isplitr; { ipureintro; exact hl }
    isplitl [Hl]; { iapply (hfilter (fun p => p.1.isLoanShr)); iexact Hl }
    iintro Hpool Hreqs
    rw [hreq] at hreq_bag
    ihave Hreqs0 := hreq_bag.2 $$ Hreqs
    imod Hw $$ Hpool Hreqs0 with ⟨Hpool', Hents⟩
    imodintro; isplitl [Hpool']; { iexact Hpool' }
    iapply (hfilter (fun p => !p.1.isLoanShr)); iexact Hents
private theorem os_evac_valShrFracSum_sym_substLoan_ne (ownsSnap : LLBC.Loan → Bool)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_ghost ℓ_new ℓ_root : LLBC.Loan)
    (hne_g : ℓ_root ≠ ℓ_ghost) (hne_n : ℓ_root ≠ ℓ_new)
    (hL_ghost : L' ℓ_ghost = L ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ) :
    ∀ (F : BorShrFracMap) (v : SymVal),
      v.containsLoan ℓ_ghost = false →
      valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (F.renameLoan ℓ_ghost ℓ_new) ℓ_root (v.substLoan ℓ_ghost ℓ_new) =
        valShrFracSum (fun ℓ => ownsSnap (L ℓ)) id F ℓ_root v := by
  intro F v hfr
  induction v using SymVal.ind generalizing F with
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hfr
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan, id]
    have h1 : ((if ℓ == ℓ_new then ℓ_ghost else ℓ) == ℓ_root) = (ℓ == ℓ_root) := by
      by_cases h0 : ℓ = ℓ_new
      · subst h0; simp [beq_false_of_ne hne_g.symm, beq_false_of_ne hne_n.symm]
      · simp [beq_false_of_ne h0]
    have h2 : (F.renameLoan ℓ_ghost ℓ_new).get? [] (if ℓ == ℓ_new then ℓ_ghost else ℓ) = F.get? [] ℓ := by
      by_cases h0 : ℓ = ℓ_new <;> simp [h0, BorShrFracMap.renameLoan, hfr.symm]
    simp only [h1, h2]
  | loanShr ℓ snap ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan, id]
    have hL_eq : L' (if ℓ == ℓ_new then ℓ_ghost else ℓ) = L ℓ :=
      osib_substLoan_loan_eq hL_ghost hL_ne hfr.1.symm
    simp only [hL_eq]; split
    · rfl
    · exact ih F.atInner hfr.2
  | box _ ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan]
    exact ih F.atInner (by simpa [SymVal.containsLoan] using hfr)
  | borrowMut _ _ ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan]
    exact ih F.atInner hfr.2
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.containsLoan] at hfr
    have hm := os_evac_containsLoan_list_false hfr
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan]
    rw [os_evac_map_attach_fn (SymVal.substLoan ℓ_ghost ℓ_new)]
    suffices ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ F', g.containsLoan ℓ_ghost = false →
          valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (F'.renameLoan ℓ_ghost ℓ_new) ℓ_root
            (g.substLoan ℓ_ghost ℓ_new) = valShrFracSum (fun ℓ => ownsSnap (L ℓ)) id F' ℓ_root g) →
        (∀ g ∈ gs, g.containsLoan ℓ_ghost = false) →
        valShrFracSumList (fun ℓ => ownsSnap (L' ℓ)) id (F.renameLoan ℓ_ghost ℓ_new) ℓ_root k
            (gs.map (SymVal.substLoan ℓ_ghost ℓ_new)) =
          valShrFracSumList (fun ℓ => ownsSnap (L ℓ)) id F ℓ_root k gs from
      this 0 fs ih hm
    intro k gs hih hgs; induction gs generalizing k with
    | nil => simp [valShrFracSumList.eq_def]
    | cons g gs ih_g =>
      rw [List.map_cons, valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
      have hrn : (F.renameLoan ℓ_ghost ℓ_new).atIdx k = (F.atIdx k).renameLoan ℓ_ghost ℓ_new := rfl
      rw [hrn, hih g (.head _) (F.atIdx k) (hgs g (.head _)),
          ih_g (k + 1) (fun z hz => hih z (.tail _ hz)) (fun z hz => hgs z (.tail _ hz))]
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp [SymVal.substLoan]
private theorem os_evac_typedValShrFracSum_ne (krate : Crate)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_ghost ℓ_new ℓ_root : LLBC.Loan)
    (hne_g : ℓ_root ≠ ℓ_ghost) (hne_n : ℓ_root ≠ ℓ_new)
    (hL_ghost : L' ℓ_ghost = L ℓ_new) (_hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ)
    (R : List RegionVar) (F : BorShrFracMap) (v : SymVal) (τ : SymTy)
    (hfr : v.containsLoan ℓ_ghost = false) :
    typedValShrFracSum krate id R (F.renameLoan ℓ_ghost ℓ_new) ℓ_root (v.substLoan ℓ_ghost ℓ_new) τ =
      typedValShrFracSum krate id R F ℓ_root v τ := by
  have hF_eq : ∀ p ℓ, ℓ ≠ ℓ_ghost → (F.renameLoan ℓ_ghost ℓ_new).get? p (if ℓ == ℓ_new then ℓ_ghost else ℓ) = F.get? p ℓ := by
    intro p ℓ hne; by_cases h0 : ℓ = ℓ_new <;> simp [h0, BorShrFracMap.renameLoan, hne]
  have hlist : ∀ (F₁ F₂ : BorShrFracMap),
      (∀ p ℓ, ℓ ≠ ℓ_ghost → F₁.get? p (if ℓ == ℓ_new then ℓ_ghost else ℓ) = F₂.get? p ℓ) →
      ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F₁' F₂' τ', g.containsLoan ℓ_ghost = false →
          (∀ p ℓ, ℓ ≠ ℓ_ghost → F₁'.get? p (if ℓ == ℓ_new then ℓ_ghost else ℓ) = F₂'.get? p ℓ) →
          typedValShrFracSum krate id R F₁' ℓ_root (g.substLoan ℓ_ghost ℓ_new) τ' =
            typedValShrFracSum krate id R F₂' ℓ_root g τ') →
        (∀ g ∈ gs, g.containsLoan ℓ_ghost = false) →
        typedValShrFracSumList krate id R F₁ ℓ_root k (gs.map (SymVal.substLoan ℓ_ghost ℓ_new)) τs =
          typedValShrFracSumList krate id R F₂ ℓ_root k gs τs := by
    intro F₁ F₂ hF k gs; induction gs generalizing k with
    | nil => intro τs _ _; cases τs <;> simp [typedValShrFracSumList.eq_def]
    | cons g gs ihg =>
      intro τs hih hgs; cases τs with
      | nil => simp [typedValShrFracSumList.eq_def]
      | cons t ts =>
        rw [List.map_cons, typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; dsimp only
        rw [hih g (.head _) (F₁.atIdx k) (F₂.atIdx k) t (hgs g (.head _)) (fun p ℓ h => hF (k :: p) ℓ h),
            ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (fun z hz => hgs z (.tail _ hz))]
  have aux : ∀ (F₁ F₂ : BorShrFracMap) (v : SymVal) (τ : SymTy),
      v.containsLoan ℓ_ghost = false →
      (∀ p ℓ, ℓ ≠ ℓ_ghost → F₁.get? p (if ℓ == ℓ_new then ℓ_ghost else ℓ) = F₂.get? p ℓ) →
      typedValShrFracSum krate id R F₁ ℓ_root (v.substLoan ℓ_ghost ℓ_new) τ =
        typedValShrFracSum krate id R F₂ ℓ_root v τ := by
    intro F₁ F₂ v τ hfv hF
    induction v using SymVal.ind generalizing F₁ F₂ τ with
    | borrowShr ℓ _ =>
      simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hfv
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan, id]
      cases ovsStripPatterns τ with
      | ref ρ _ k =>
        cases k with | Mut => rfl | Shared =>
          dsimp only
          have h1 : ((if ℓ == ℓ_new then ℓ_ghost else ℓ) == ℓ_root) = (ℓ == ℓ_root) := by
            by_cases h0 : ℓ = ℓ_new
            · subst h0; simp [beq_false_of_ne hne_g.symm, beq_false_of_ne hne_n.symm]
            · simp [beq_false_of_ne h0]
          rw [hF [] ℓ hfv.symm]; simp only [h1]
      | _ => rfl
    | box _ ih =>
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan]
      cases ovsStripPatterns τ with
      | box iTy => exact ih F₁.atInner F₂.atInner iTy (by simpa [SymVal.containsLoan] using hfv) (fun p ℓ h => hF (0 :: p) ℓ h)
      | _ => rfl
    | tuple fs ih =>
      rw [SymVal.containsLoan] at hfv; have hm := os_evac_containsLoan_list_false hfv
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan]
      rw [os_evac_map_attach_fn (SymVal.substLoan ℓ_ghost ℓ_new)]
      cases ovsStripPatterns τ with
      | tuple τs => exact hlist F₁ F₂ hF 0 fs τs ih hm
      | adt id rs ts cs trs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl | some fTys => exact hlist F₁ F₂ hF 0 fs fTys ih hm
      | _ => rfl
    | variant tyId vid disc fs ih =>
      rw [SymVal.containsLoan] at hfv; have hm := os_evac_containsLoan_list_false hfv
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan]
      rw [os_evac_map_attach_fn (SymVal.substLoan ℓ_ghost ℓ_new)]
      cases ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => rfl | some vTys => exact hlist F₁ F₂ hF 0 fs vTys ih hm
        · rfl
      | _ => rfl
    | array _ es ih =>
      rw [SymVal.containsLoan] at hfv; have hm := os_evac_containsLoan_list_false hfv
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan]
      rw [os_evac_map_attach_fn (SymVal.substLoan ℓ_ghost ℓ_new)]
      cases ovsStripPatterns τ with
      | array elemTy' _ => dsimp only; rw [List.length_map]; exact hlist F₁ F₂ hF 0 es _ ih hm
      | _ => rfl
    | slice _ es ih =>
      rw [SymVal.containsLoan] at hfv; have hm := os_evac_containsLoan_list_false hfv
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan]
      rw [os_evac_map_attach_fn (SymVal.substLoan ℓ_ghost ℓ_new)]
      cases ovsStripPatterns τ with
      | array elemTy' _ | slice elemTy' => dsimp only; rw [List.length_map]; exact hlist F₁ F₂ hF 0 es _ ih hm
      | _ => rfl
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowRes _ _
    | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp [SymVal.substLoan]
  exact aux (F.renameLoan ℓ_ghost ℓ_new) F v τ hfr hF_eq
private theorem os_evac_symBInnerFracSumCore_ne (krate : Crate)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_ghost ℓ_new ℓ_root : LLBC.Loan)
    (hne_g : ℓ_root ≠ ℓ_ghost) (hne_n : ℓ_root ≠ ℓ_new)
    (hL_ghost : L' ℓ_ghost = L ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ)
    (R : List RegionVar) :
    ∀ (snap : SymBInnerSnap) (v : SymVal) (τ : SymTy),
      snap.containsLoan ℓ_ghost = false →
      symBInnerFracSumCore krate id R ℓ_root (snap.substLoan ℓ_ghost ℓ_new)
          (v.substLoan ℓ_ghost ℓ_new) τ =
        symBInnerFracSumCore krate id R ℓ_root snap v τ := by
  intro snap v τ hfr
  induction snap using SymBInnerSnap.ind generalizing v τ with
  | none =>
    simp only [SymBInnerSnap.substLoan_none, symBInnerFracSumCore.eq_def]
  | shr v_in F_in sub _ _ _ ih =>
    rw [SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_false_iff] at hfr
    rw [SymBInnerSnap.substLoan.eq_def, symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]
    dsimp only
    cases ovsStripPatterns τ with
    | ref _ innerTy rk =>
      cases rk with
      | Mut => rfl
      | Shared =>
        dsimp only
        rw [os_evac_typedValShrFracSum_ne krate (L := L) (L' := L') ℓ_ghost ℓ_new ℓ_root hne_g hne_n
            hL_ghost hL_ne R F_in v_in innerTy hfr.1,
          ih v_in innerTy hfr.2]
    | _ => rfl
  | fields ss ih =>
    rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
    rw [SymBInnerSnap.map_attach_substLoan,
      symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]
    dsimp only
    have hfr_ss := SymBInnerSnap.containsLoan_fields_false hfr
    have hlist : ∀ (xs : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ x ∈ xs, ∀ v' τ', x.containsLoan ℓ_ghost = false →
          symBInnerFracSumCore krate id R ℓ_root (x.substLoan ℓ_ghost ℓ_new) (v'.substLoan ℓ_ghost ℓ_new) τ' =
            symBInnerFracSumCore krate id R ℓ_root x v' τ') →
        (∀ x ∈ xs, x.containsLoan ℓ_ghost = false) →
        symBInnerFracSumListCore krate id R ℓ_root
            (xs.map (SymBInnerSnap.substLoan ℓ_ghost ℓ_new)) (fs.map (SymVal.substLoan ℓ_ghost ℓ_new)) τs =
          symBInnerFracSumListCore krate id R ℓ_root xs fs τs := by
      intro xs; induction xs with
      | nil =>
        intro fs τs _ _; cases fs with
        | nil => rfl
        | cons _ _ => dsimp only [List.map]; rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]
      | cons x xs ihx =>
        intro fs τs hih hxs; cases fs with
        | nil => dsimp only [List.map]; rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]
        | cons f fs => cases τs with
          | nil => dsimp only [List.map]; rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]
          | cons t ts =>
            dsimp only [List.map]
            rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]; dsimp only
            rw [hih x (.head _) f t (hxs x (.head _)),
              ihx fs ts (fun z hz => hih z (.tail _ hz)) (fun z hz => hxs z (.tail _ hz))]
    cases v with
    | box inner =>
      simp only [SymVal.substLoan]; cases ovsStripPatterns τ with
      | box innerTy =>
        cases ss with | nil => rfl | cons s ss' => cases ss' with
          | nil => exact ih s (.head _) inner innerTy (hfr_ss s (.head _)) | cons _ _ => rfl
      | _ => rfl
    | borrowMut _ inner =>
      simp only [SymVal.substLoan]; cases ovsStripPatterns τ with
      | ref _ innerTy rk =>
        cases rk with | Shared => rfl | Mut =>
          cases ss with | nil => rfl | cons s ss' => cases ss' with
            | nil => exact ih s (.head _) inner innerTy (hfr_ss s (.head _)) | cons _ _ => rfl
      | _ => rfl
    | tuple fs =>
      simp only [SymVal.substLoan, os_evac_map_attach_fn]; cases ovsStripPatterns τ with
      | tuple τs => dsimp only; simp only [List.length_map]; split ; { exact hlist ss fs τs ih hfr_ss }; { rfl }
      | adt id rs ts cs trs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl | some fTys => dsimp only; simp only [List.length_map]; split ; { exact hlist ss fs fTys ih hfr_ss }; { rfl }
      | _ => rfl
    | variant tyId vid disc fs =>
      simp only [SymVal.substLoan, os_evac_map_attach_fn]; cases ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => rfl | some vTys => dsimp only; simp only [List.length_map]; split ; { exact hlist ss fs vTys ih hfr_ss }; { rfl }
        · rfl
      | _ => rfl
    | array _ es =>
      simp only [SymVal.substLoan, os_evac_map_attach_fn]; cases ovsStripPatterns τ with
      | array elemTy' _ => dsimp only; simp only [List.length_map]; split ; { exact hlist ss es _ ih hfr_ss }; { rfl }
      | _ => rfl
    | slice _ es =>
      simp only [SymVal.substLoan, os_evac_map_attach_fn]; cases ovsStripPatterns τ with
      | array elemTy' _ | slice elemTy' => dsimp only; simp only [List.length_map]; split ; { exact hlist ss es _ ih hfr_ss }; { rfl }
      | _ => rfl
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _
    | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      simp only [SymVal.substLoan]
private theorem os_evac_symBInner_shrFracSum_ne (ownsSnap : LLBC.Loan → Bool)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_ghost ℓ_new ℓ_root : LLBC.Loan)
    (hne_g : ℓ_root ≠ ℓ_ghost) (hne_n : ℓ_root ≠ ℓ_new)
    (hL_ghost : L' ℓ_ghost = L ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ) :
    ∀ s : SymBInnerSnap, s.containsLoan ℓ_ghost = false →
      (s.substLoan ℓ_ghost ℓ_new).shrFracSum (fun ℓ => ownsSnap (L' ℓ)) id ℓ_root =
        s.shrFracSum (fun ℓ => ownsSnap (L ℓ)) id ℓ_root := by
  intro s hfr; induction s using SymBInnerSnap.ind with
  | none => rw [SymBInnerSnap.substLoan.eq_def, SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]
  | shr v_in F_in sub _ _ _ ih =>
    rw [SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_false_iff] at hfr
    rw [SymBInnerSnap.substLoan.eq_def, SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
    rw [os_evac_valShrFracSum_sym_substLoan_ne ownsSnap ℓ_ghost ℓ_new ℓ_root hne_g hne_n hL_ghost hL_ne F_in v_in hfr.1, ih hfr.2]
  | fields ss ih =>
    have hm := SymBInnerSnap.containsLoan_fields_false hfr
    clear hfr
    rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
    rw [SymBInnerSnap.map_attach_substLoan, SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
    induction ss with
    | nil => dsimp only [List.map]; rw [SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]
    | cons s ss ihs =>
      dsimp only [List.map]; rw [SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
      rw [ih s (.head _) (hm s (.head _)), ihs (fun g hg => ih g (.tail _ hg)) (fun g hg => hm g (.tail _ hg))]
private theorem os_stateShrFracSumSym_evacFreshLoan (ownsSnap : LLBC.Loan → Bool) (krate : Crate)
    (Ω : SymState) (Γ_symB : SymBValEnv) {L L' : LLBC.Loan → LLBC.Loan}
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_ghost ℓ_new ℓ_root : LLBC.Loan) (complSyms : List SymId)
    (hne_g : ℓ_root ≠ ℓ_ghost) (hne_n : ℓ_root ≠ ℓ_new)
    (hfresh_g : Ω.LoanFresh ℓ_ghost)
    (hL_ghost : L' ℓ_ghost = L ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false) :
    stateShrFracSumSym (fun ℓ => ownsSnap (L' ℓ)) krate Ω (Γ_symB.substLoan ℓ_ghost ℓ_new)
        F_loc F_anon F_abs ℓ_root complSyms =
      stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB F_loc F_anon F_abs ℓ_root complSyms := by
  have hO_eq : ∀ {v : SymVal}, v.containsLoan ℓ_ghost = false →
      ∀ ℓ, v.containsLoanShr ℓ = true → ownsSnap (L' ℓ) = ownsSnap (L ℓ) := fun hv ℓ hls => by
    have hne : ℓ ≠ ℓ_ghost := fun heq => by subst heq; have hc := SymVal.containsLoan_of_containsLoanShr hls; rw [hv] at hc; cases hc
    rw [hL_ne ℓ hne]
  have hO_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ, e.containsLoanShr ℓ = true → ownsSnap (L' ℓ) = ownsSnap (L ℓ) :=
    fun A hA e he ℓ hc => congrArg ownsSnap (hL_ne ℓ fun heq => hfresh_g (heq ▸ Or.inr (Or.inr (Or.inr
      ⟨A, hA, List.any_eq_true.mpr ⟨e, he, by
        cases e <;> simp_all [AbsProjEntry.containsLoanShr, AbsProjEntry.containsLoan, SymVal.containsLoan_of_containsLoanShr]
        exact hc.imp id SymVal.containsLoan_of_containsLoanShr⟩⟩))))
  have hsymB_val : ∀ v : SymVal, v.containsLoan ℓ_ghost = false →
      valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_root v =
        valSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ_root v := by
    intro v hv; induction v using SymVal.ind with
    | symB σ _ =>
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
      rw [SymBValEnv.get?_substLoan]; cases hg : Γ_symB.get? σ with
      | none => rfl | some e =>
        dsimp only [Option.map_some, SymBValEntry.substLoan]
        rw [os_evac_valShrFracSum_sym_substLoan_ne ownsSnap ℓ_ghost ℓ_new ℓ_root hne_g hne_n hL_ghost hL_ne e.fracMap e.valSym (hfr_sb σ e hg).1,
          os_evac_symBInner_shrFracSum_ne ownsSnap ℓ_ghost ℓ_new ℓ_root hne_g hne_n hL_ghost hL_ne e.inner (hfr_sb σ e hg).2]
    | loanShr ℓ snap ih =>
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; simp only [id, hL_ne ℓ hv.1.symm]; split ; { rfl }; { exact ih hv.2 }
    | box _ ih =>
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact ih (by simpa [SymVal.containsLoan] using hv)
    | borrowMut _ _ ih =>
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hv
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact ih hv.2
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      rw [SymVal.containsLoan] at hv; have hm := os_evac_containsLoan_list_false hv
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
      suffices ∀ gs : List SymVal, (∀ g ∈ gs, g.containsLoan ℓ_ghost = false) →
          (∀ g ∈ gs, g.containsLoan ℓ_ghost = false →
            valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_root g =
              valSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ_root g) →
          valSymBShrFracSumList (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_root gs =
            valSymBShrFracSumList (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ_root gs from
        this fs hm ih
      intro gs hgs hih; induction gs with
      | nil => simp [valSymBShrFracSumList.eq_def]
      | cons g gs ihg =>
        rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only
        rw [hih g (.head _) (hgs g (.head _)), ihg (fun z hz => hgs z (.tail _ hz)) (fun z hz => hih z (.tail _ hz))]
    | _ => rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
  have hcomp_one : ∀ σ, (match (Γ_symB.substLoan ℓ_ghost ℓ_new).get? σ with
      | some e => typedValShrFracSum krate id [.erased] e.fracMap ℓ_root e.valSym e.origTy + symBInnerFracSum krate id [.erased] ℓ_root e
      | none => 0) =
      (match Γ_symB.get? σ with
      | some e => typedValShrFracSum krate id [.erased] e.fracMap ℓ_root e.valSym e.origTy + symBInnerFracSum krate id [.erased] ℓ_root e
      | none => 0) := fun σ => by
    rw [SymBValEnv.get?_substLoan]; cases hg : Γ_symB.get? σ with
    | none => rfl | some entry =>
      dsimp only [Option.map_some]
      have h1 := os_evac_typedValShrFracSum_ne krate (L := L) (L' := L') ℓ_ghost ℓ_new ℓ_root hne_g hne_n hL_ghost hL_ne [.erased] entry.fracMap entry.valSym entry.origTy (hfr_sb σ entry hg).1
      have h2 : symBInnerFracSum krate id [.erased] ℓ_root (entry.substLoan ℓ_ghost ℓ_new) = symBInnerFracSum krate id [.erased] ℓ_root entry := by
        unfold symBInnerFracSum; dsimp only [SymBValEntry.substLoan]
        exact os_evac_symBInnerFracSumCore_ne krate (L := L) (L' := L') ℓ_ghost ℓ_new ℓ_root hne_g hne_n hL_ghost hL_ne
          [.erased] entry.inner entry.valSym entry.origTy (hfr_sb σ entry hg).2
      rw [h2]; dsimp only [SymBValEntry.substLoan]; rw [h1]
  unfold stateShrFracSumSym stateShrFracSumPhys
  congr 1
  · congr 1
    · congr 1
      · refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, s⟩ hm => ?_
        cases s with | dead _ => rfl | live v =>
          have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
          have hfr_v : v.containsLoan ℓ_ghost = false := Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inl ⟨x, v, hx, hc⟩)
          dsimp only
          rw [os_valShrFracSum_congr_ownsSnap (fun ℓ => ownsSnap (L' ℓ)) (fun ℓ => ownsSnap (L ℓ)) id (F_loc x) ℓ_root v (hO_eq hfr_v), hsymB_val v hfr_v]
      · refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => ?_
        have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
        have hfr_v : v.containsLoan ℓ_ghost = false := Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
        dsimp only
        rw [os_valShrFracSum_congr_ownsSnap (fun ℓ => ownsSnap (L' ℓ)) (fun ℓ => ownsSnap (L ℓ)) id (F_anon u) ℓ_root v (hO_eq hfr_v), hsymB_val v hfr_v]
    · refine os_rat_sum_eq Ω.abs _ _ fun A hA => ?_
      have h1 := (os_absEntries_congr_ownsSnap (fun ℓ => ownsSnap (L' ℓ)) (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ_root A.entries (F_abs A.id) (hO_abs A hA)).1
      have hpb : absProjBorrowsShrFracSum krate (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_root A.entries =
          absProjBorrowsShrFracSum krate Γ_symB id ℓ_root A.entries := by
        unfold absProjBorrowsShrFracSum; congr 1; apply List.map_congr_left; intro e _
        cases e with
        | projBorrows σ _ R =>
          dsimp only; rw [SymBValEnv.get?_substLoan]; cases hg : Γ_symB.get? σ with
          | none => rfl
          | some entry =>
            dsimp only [Option.map_some]
            have ha := os_evac_typedValShrFracSum_ne krate (L := L) (L' := L') ℓ_ghost ℓ_new ℓ_root hne_g hne_n hL_ghost hL_ne R entry.fracMap entry.valSym entry.origTy (hfr_sb σ entry hg).1
            have hb : symBInnerFracSum krate id R ℓ_root (entry.substLoan ℓ_ghost ℓ_new) = symBInnerFracSum krate id R ℓ_root entry := by
              unfold symBInnerFracSum; dsimp only [SymBValEntry.substLoan]
              exact os_evac_symBInnerFracSumCore_ne krate (L := L) (L' := L') ℓ_ghost ℓ_new ℓ_root hne_g hne_n hL_ghost hL_ne
                R entry.inner entry.valSym entry.origTy (hfr_sb σ entry hg).2
            rw [hb]; dsimp only [SymBValEntry.substLoan]; rw [ha]
        | _ => rfl
      have hsb_e : absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id A.entries (F_abs A.id) ℓ_root =
          absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id A.entries (F_abs A.id) ℓ_root := by
        have aux_e : ∀ es fs, (∀ e ∈ es, ∀ ℓ, e.containsLoanShr ℓ = true → ownsSnap (L' ℓ) = ownsSnap (L ℓ)) →
            (∀ e ∈ es, e.containsLoan ℓ_ghost = false) →
            absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id es fs ℓ_root =
              absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id es fs ℓ_root := by
          intro es fs; induction es generalizing fs with
          | nil => intro _ _; cases fs <;> simp [absEntriesSymBShrFracSum]
          | cons e es ih =>
            intro ho hfr; cases fs with
            | nil => simp [absEntriesSymBShrFracSum]
            | cons f fs =>
              rw [absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_cons,
                ih fs (fun g hg => ho g (.tail _ hg)) (fun g hg => hfr g (.tail _ hg))]
              congr 1; have he := hfr e (.head _)
              cases e with
              | borrowMut _ v =>
                simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he
                cases f with
                | sub _ =>
                  have hval := hsymB_val v he.2
                  cases v with | ignored _ => rfl | _ => exact hval
                | _ => cases v <;> rfl
              | loanShr ℓ snap =>
                simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
                cases f with
                | sub _ =>
                  simp only [absEntrySymBShrFracVal, id, hL_ne ℓ he.1.symm]
                  split ; { rfl }; { exact hsymB_val snap he.2 }
                | _ => rfl
              | _ => cases f <;> rfl
        exact aux_e A.entries (F_abs A.id) (hO_abs A hA) fun e he => Bool.eq_false_iff.mpr fun hc =>
          hfresh_g (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
      rw [h1, hpb, hsb_e]
  · unfold complSymsShrFracSum; congr 1; exact List.map_congr_left fun σ _ => hcomp_one σ
mutual
  private theorem os_nestedInnerAddrPinsStep_congr_L (krate : Crate) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
      (io : LLBC.Loan → LLBC.Loan) (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan) :
      ∀ (v : SymVal) (τ : SymTy) (nextIdx : RegionVar → Nat),
        (∀ ℓ, v.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        NestedInnerAddrPinsStep (GF := GF) krate L₁ io placePin ℓ_outer nextIdx v τ =
          NestedInnerAddrPinsStep (GF := GF) krate L₂ io placePin ℓ_outer nextIdx v τ
    | v, .pattern τ_in _, nextIdx, hL => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      exact os_nestedInnerAddrPinsStep_congr_L krate io placePin ℓ_outer v τ_in nextIdx hL
    | v, .box τ_in, nextIdx, hL => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      cases hv : v with
      | box w =>
        rw [hv] at hL
        exact os_nestedInnerAddrPinsStep_congr_L krate io placePin ℓ_outer w τ_in nextIdx
          (fun ℓ h => hL ℓ (by simpa [SymVal.containsLoan] using h))
      | _ => rfl
    | v, .ref r τ_in kd, nextIdx, hL => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      cases kd with
      | Shared => rfl
      | Mut =>
        cases hv : v with
        | borrowMut ℓ_in w_in =>
          rw [hv] at hL; dsimp only
          have hL_in : L₁ ℓ_in = L₂ ℓ_in := hL ℓ_in (by simp [SymVal.containsLoan])
          rw [hL_in]
          cases τ_in.hasBorrows with
          | false => rfl
          | true =>
            rw [os_nestedInnerAddrPinsStep_congr_L krate io placePin ℓ_outer w_in τ_in _
              (fun ℓ h => hL ℓ (by simp [SymVal.containsLoan, h]))]
        | _ => rfl
    | v, .tuple τs, nextIdx, hL => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      cases hv : v with
      | tuple vs =>
        rw [hv] at hL
        exact os_nestedInnerAddrPinsList_congr_L krate io placePin ℓ_outer vs τs nextIdx
          (fun w hw ℓ h => hL ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
      | _ => rfl
    | v, .adt id rs ts cs trs, nextIdx, hL => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      cases hv : v with
      | tuple vs =>
        rw [hv] at hL; dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl
        | some fTys =>
          exact os_nestedInnerAddrPinsList_congr_L krate io placePin ℓ_outer vs fTys nextIdx
            (fun w hw ℓ h => hL ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
      | variant tyId vid disc vs =>
        rw [hv] at hL; dsimp only; split
        · cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | none => rfl
          | some vTys =>
            exact os_nestedInnerAddrPinsList_congr_L krate io placePin ℓ_outer vs vTys nextIdx
              (fun w hw ℓ h => hL ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
        · rfl
      | _ => rfl
    | v, .array elemTy _, nextIdx, hL | v, .slice elemTy, nextIdx, hL => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      cases hv : v with
      | array _ es | slice _ es =>
        rw [hv] at hL
        exact os_nestedInnerAddrPinsList_congr_L krate io placePin ℓ_outer es (es.map fun _ => elemTy) nextIdx
          (fun w hw ℓ h => hL ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
      | _ => rfl
    | _, .scalar _, _, _ | _, .rawPtr _ _, _, _ | _, .fnPtr _ _, _, _
    | _, .fnDef _ _, _, _ | _, .typeVar _, _, _ | _, .traitType _ _, _, _ | _, .never, _, _ => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
  termination_by v τ _ => (sizeOf v, sizeOf τ)
  decreasing_by
    all_goals try rw [hv]
    all_goals simp_wf
    all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)
  private theorem os_nestedInnerAddrPinsList_congr_L (krate : Crate) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
      (io : LLBC.Loan → LLBC.Loan) (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan) :
      ∀ (vs : List SymVal) (τs : List SymTy) (nextIdx : RegionVar → Nat),
        (∀ w ∈ vs, ∀ ℓ, w.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        NestedInnerAddrPinsList (GF := GF) krate L₁ io placePin ℓ_outer nextIdx vs τs =
          NestedInnerAddrPinsList (GF := GF) krate L₂ io placePin ℓ_outer nextIdx vs τs
    | v :: vs, τ :: τs, nextIdx, hL => by
      rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; dsimp only
      rw [os_nestedInnerAddrPinsStep_congr_L krate io placePin ℓ_outer v τ nextIdx (hL v (.head _)),
          os_nestedInnerAddrPinsList_congr_L krate io placePin ℓ_outer vs τs _ (fun w hw => hL w (.tail _ hw))]
    | [], _, _, _ | _ :: _, [], _, _ => by
      rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]
  termination_by vs _ _ => (sizeOf vs, 0)
  decreasing_by
    all_goals simp_wf
    all_goals (apply Prod.Lex.left; omega)
end
mutual
  private theorem os_anonValMutPayloads_congr_L {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
      (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace) :
      ∀ (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        (∀ ℓ, v.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        AnonValMutPayloads env ctx bridge L₁ γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc =
          AnonValMutPayloads env ctx bridge L₂ γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc
    | v, .pattern τ_in _, v_llbc, hL => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact os_anonValMutPayloads_congr_L env ctx bridge γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ_in v_llbc hL
    | v, .box τ_in, v_llbc, hL => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases hv : v with
      | box w =>
        rw [hv] at hL
        exact os_anonValMutPayloads_congr_L env ctx bridge γt slotRes U opaqueAdts sglobSig Ω env_exec placePin w τ_in _
          (fun ℓ h => hL ℓ (by simpa [SymVal.containsLoan] using h))
      | _ => rfl
    | v, .ref _ τ_in kd, _, hL => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases kd with | Shared => rfl | Mut =>
        cases hv : v with
        | borrowMut ℓ w =>
          rw [hv] at hL; dsimp only
          have hL_eq : L₁ ℓ = L₂ ℓ := hL ℓ (by simp [SymVal.containsLoan])
          have hw_eq : ∀ ℓ₀, w.containsLoan ℓ₀ = true → L₁ ℓ₀ = L₂ ℓ₀ :=
            fun ℓ₀ h => hL ℓ₀ (by simp [SymVal.containsLoan, h])
          have hpin_eq : NestedInnerAddrPins (GF := GF) krate L₁ env_exec.innerOrigin placePin ℓ (fun _ => 0) w τ_in =
              NestedInnerAddrPins (GF := GF) krate L₂ env_exec.innerOrigin placePin ℓ (fun _ => 0) w τ_in :=
            congrArg Prod.fst (os_nestedInnerAddrPinsStep_congr_L krate env_exec.innerOrigin placePin ℓ w τ_in (fun _ => 0) hw_eq)
          cases isUnsizedTarget env τ_in with
          | true => simp only [↓reduceIte, hpin_eq]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases env.resolve? τ_in with
            | some _ => dsimp only; simp only [hL_eq, hpin_eq]
            | none =>
              dsimp only
              have hpred : ∀ (L' : LLBC.Loan → LLBC.Loan),
                  (∀ ℓ₀, w.containsLoan ℓ₀ = true → L' ℓ₀ = L₁ ℓ₀) ↔
                    (∀ ℓ₀, w.containsLoan ℓ₀ = true → L' ℓ₀ = L₂ ℓ₀) :=
                fun L' => ⟨fun h ℓ₀ hc => (h ℓ₀ hc).trans (hw_eq ℓ₀ hc),
                  fun h ℓ₀ hc => (h ℓ₀ hc).trans (hw_eq ℓ₀ hc).symm⟩
              have hlm : ∀ a_in, LoanMutSlotPayload env ctx bridge L₁ γt slotRes U (.loan ℓ) τ_in a_in =
                  LoanMutSlotPayload env ctx bridge L₂ γt slotRes U (.loan ℓ) τ_in a_in := fun a_in => by
                unfold LoanMutSlotPayload; dsimp only; split <;> simp only [hL_eq]
              simp only [hpred, hlm, hpin_eq]
        | _ => rfl
    | v, .tuple τs, v_llbc, hL => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases hv : v with
      | tuple vs =>
        rw [hv] at hL
        exact os_anonValMutPayloadsList_congr_L env ctx bridge γt slotRes U opaqueAdts sglobSig Ω env_exec placePin vs τs _
          (fun w hw ℓ h => hL ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
      | _ => rfl
    | v, .adt id rs ts cs trs, v_llbc, hL => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases hv : v with
      | tuple vs =>
        rw [hv] at hL; dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl | some fTys =>
          exact os_anonValMutPayloadsList_congr_L env ctx bridge γt slotRes U opaqueAdts sglobSig Ω env_exec placePin vs fTys _
            (fun w hw ℓ h => hL ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
      | variant tyId vid disc vs =>
        rw [hv] at hL; dsimp only; split
        · cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | none => rfl | some vTys =>
            exact os_anonValMutPayloadsList_congr_L env ctx bridge γt slotRes U opaqueAdts sglobSig Ω env_exec placePin vs vTys _
              (fun w hw ℓ h => hL ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
        · rfl
      | _ => rfl
    | v, .array elemTy _, v_llbc, hL | v, .slice elemTy, v_llbc, hL => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases hv : v with
      | array _ es | slice _ es =>
        rw [hv] at hL
        exact os_anonValMutPayloadsList_congr_L env ctx bridge γt slotRes U opaqueAdts sglobSig Ω env_exec placePin es (es.map fun _ => elemTy) _
          (fun w hw ℓ h => hL ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
      | _ => rfl
    | _, .scalar _, _, _ | _, .rawPtr _ _, _, _ | _, .fnPtr _ _, _, _
    | _, .fnDef _ _, _, _ | _, .typeVar _, _, _ | _, .traitType _ _, _, _ | _, .never, _, _ => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  termination_by v τ => (sizeOf v, sizeOf τ)
  decreasing_by
    all_goals try rw [hv]
    all_goals simp_wf
    all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)
  private theorem os_anonValMutPayloadsList_congr_L {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
      (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace) :
      ∀ (vs : List SymVal) (τs : List SymTy) (vs_l : List LLBCVal),
        (∀ w ∈ vs, ∀ ℓ, w.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        AnonValMutPayloadsList env ctx bridge L₁ γt slotRes U opaqueAdts sglobSig Ω env_exec placePin vs τs vs_l =
          AnonValMutPayloadsList env ctx bridge L₂ γt slotRes U opaqueAdts sglobSig Ω env_exec placePin vs τs vs_l
    | v :: vs, τ :: τs, vs_l, hL => by
      rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; dsimp only
      rw [os_anonValMutPayloads_congr_L env ctx bridge γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ (vs_l.headD .unit) (hL v (.head _)),
          os_anonValMutPayloadsList_congr_L env ctx bridge γt slotRes U opaqueAdts sglobSig Ω env_exec placePin vs τs vs_l.tail (fun w hw => hL w (.tail _ hw))]
    | [], _, _, _ | _ :: _, [], _, _ => by
      rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
  termination_by vs _ => (sizeOf vs, 0)
  decreasing_by
    all_goals simp_wf
    all_goals (apply Prod.Lex.left; omega)
end
private theorem os_anonMutPayloads_congr_L {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon : LLBC.Unnamed → LLBCVal)
    (hL : ∀ ℓ ∈ Ω.allLoans, L₁ ℓ = L₂ ℓ) :
    AnonMutPayloads env ctx bridge L₁ γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L₂ γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon := by
  unfold AnonMutPayloads
  apply BigSepL.bigSepL_mono; intro _ ⟨u, v⟩ hm
  have hp := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hm)
  unfold AnonMutSlot
  cases anonTy? u <;> cases anonApp? u <;> try exact .rfl
  dsimp only
  rw [os_anonValMutPayloads_congr_L env ctx bridge γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v _ (llbcAnon u)
    (fun ℓ hl => hL ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, hp, hl⟩))))]
private theorem os_evac_substLoan_containsSymTy_rev (ℓ_new ℓ_old : LLBC.Loan) (σ : SymId) (τ₀ : SymTy) :
    ∀ v : SymVal, symValContainsSymTy σ τ₀ (v.substLoan ℓ_new ℓ_old) → symValContainsSymTy σ τ₀ v
  | .sym _ _, h => by simpa [SymVal.substLoan] using h
  | .box _, h => by
    simp only [SymVal.substLoan] at h; cases h with | box h' => exact .box (os_evac_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ _ h')
  | .borrowMut _ _, h => by
    simp only [SymVal.substLoan] at h; cases h with | borrowMut h' => exact .borrowMut (os_evac_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ _ h')
  | .loanShr _ _, h => by
    simp only [SymVal.substLoan] at h; cases h with | loanShr h' => exact .loanShr (os_evac_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ _ h')
  | .tuple fs, h => by
    simp only [SymVal.substLoan, os_evac_map_attach_fn] at h; cases h with
    | tuple hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .tuple hf (os_evac_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ f h')
  | .variant _ _ _ fs, h => by
    simp only [SymVal.substLoan, os_evac_map_attach_fn] at h; cases h with
    | variant hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .variant hf (os_evac_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ f h')
  | .array _ fs, h => by
    simp only [SymVal.substLoan, os_evac_map_attach_fn] at h; cases h with
    | array hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .array hf (os_evac_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ f h')
  | .slice _ fs, h => by
    simp only [SymVal.substLoan, os_evac_map_attach_fn] at h; cases h with
    | slice hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .slice hf (os_evac_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ f h')
  | .bool _, h | .int _ _, h | .char _, h | .fnDef _, h | .boxDerefPtr _ _, h | .bot _, h
  | .loanMut _ _, h | .borrowShr _ _, h | .borrowRes _ _, h | .borrowFake _, h | .symB _ _, h | .ignored _, h => by
    simp only [SymVal.substLoan] at h; cases h
theorem os_evac_substLoan_containsBorrowShrRes_rev (ℓ_new ℓ_old ℓ' : LLBC.Loan) :
    ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ' = true →
      ∃ ℓ₀, v.containsBorrowShrRes ℓ₀ = true ∧ ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
  intro v; induction v using SymVal.ind with
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    intro h; exact ⟨ℓ₀, by simp [SymVal.containsBorrowShrRes],
      by simpa [SymVal.substLoan, SymVal.containsBorrowShrRes] using h.symm⟩
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; obtain ⟨ℓ₀, h0, he⟩ := ih (by simpa [SymVal.substLoan, SymVal.containsBorrowShrRes] using h)
    exact ⟨ℓ₀, by simpa [SymVal.containsBorrowShrRes] using h0, he⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h
    simp only [SymVal.substLoan, os_evac_map_attach_fn, SymVal.containsBorrowShrRes,
      List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
    rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩; obtain ⟨ℓ₀, h0, he⟩ := ih f hf hc
    exact ⟨ℓ₀, by simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h0⟩, he⟩
  | _ => intro h; simp [SymVal.substLoan, SymVal.containsBorrowShrRes] at h
private theorem os_evac_symValHasLoanMutAt_containsLoan {ℓ : LLBC.Loan} {ty : SymTy} :
    ∀ {v : SymVal}, SymValHasLoanMutAt ℓ ty v → v.containsLoan ℓ = true
  | _, .loanMut => by simp [SymVal.containsLoan]
  | _, .borrowMut h | _, .loanShr h => by
    simp only [SymVal.containsLoan, Bool.or_eq_true]; exact Or.inr (os_evac_symValHasLoanMutAt_containsLoan h)
  | _, .box h => by
    simpa [SymVal.containsLoan] using os_evac_symValHasLoanMutAt_containsLoan h
  | _, .tuple hm h | _, .variant hm h | _, .array hm h | _, .slice hm h => by
    simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, os_evac_symValHasLoanMutAt_containsLoan h⟩
private def os_loansInInner : SymBInnerSnap → List LLBC.Loan
  | .none => []
  | .shr v_in _ sub _ _ _ => loansInVal v_in ++ os_loansInInner sub
  | .fields fs => fs.attach.flatMap fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      os_loansInInner f
termination_by s => sizeOf s
private theorem os_loansInInner_map_attach (fs : List SymBInnerSnap) :
    (fs.attach.flatMap fun x => os_loansInInner x.val) = fs.flatMap os_loansInInner := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [List.attach_cons, List.flatMap_map, ih]
private theorem os_mem_loansInInner_of_containsLoan {ℓ : LLBC.Loan} :
    ∀ {s : SymBInnerSnap}, s.containsLoan ℓ = true → ℓ ∈ os_loansInInner s := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro h; simp at h
  | shr v_in _ sub _ _ _ ih =>
    intro h; rw [SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_true] at h
    rw [os_loansInInner.eq_def]
    exact h.elim (fun h1 => List.mem_append_left _ ((mem_loansInVal_iff ℓ v_in).mpr h1))
      (fun h2 => List.mem_append_right _ (ih h2))
  | fields fs ih =>
    intro h; rw [SymBInnerSnap.containsLoan.eq_def, List.any_eq_true] at h
    rcases h with ⟨⟨f, hf⟩, _, hcf⟩
    rw [os_loansInInner.eq_def]; dsimp only; rw [os_loansInInner_map_attach, List.mem_flatMap]
    exact ⟨f, hf, ih f hf hcf⟩
private theorem os_evac_inner_containsLoan_substLoan_ne {ℓ_g ℓ_old : LLBC.Loan} (hne : ℓ_g ≠ ℓ_old) :
    ∀ s : SymBInnerSnap, (s.substLoan ℓ_g ℓ_old).containsLoan ℓ_old = false := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => rw [SymBInnerSnap.substLoan.eq_def, SymBInnerSnap.containsLoan.eq_def]
  | shr v_in _ sub _ _ _ ih =>
    rw [SymBInnerSnap.substLoan.eq_def, SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_false_iff]
    exact ⟨osis_substLoan_val_ne_of_ne hne v_in, ih⟩
  | fields fs ih =>
    rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
    rw [SymBInnerSnap.map_attach_substLoan, SymBInnerSnap.containsLoan.eq_def]; dsimp only
    rw [List.any_eq_false]
    rintro ⟨_, hm⟩ _; rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; simp [ih f hf]
theorem os_evac_inner_substLoan_containsBorrowShrRes_rev (ℓ_new ℓ_old ℓ' : LLBC.Loan) :
    ∀ s : SymBInnerSnap, (s.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ' = true →
      ∃ ℓ₀, s.containsBorrowShrRes ℓ₀ = true ∧ ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro h; simp at h
  | shr v_in _ sub _ _ _ ih =>
    intro h; rw [SymBInnerSnap.substLoan.eq_def, SymBInnerSnap.containsBorrowShrRes.eq_def, Bool.or_eq_true] at h
    rcases h with hv | hs
    · obtain ⟨ℓ₀, h0, he⟩ := os_evac_substLoan_containsBorrowShrRes_rev ℓ_new ℓ_old ℓ' v_in hv
      exact ⟨ℓ₀, by rw [SymBInnerSnap.containsBorrowShrRes.eq_def, Bool.or_eq_true]; exact Or.inl h0, he⟩
    · obtain ⟨ℓ₀, h0, he⟩ := ih hs
      exact ⟨ℓ₀, by rw [SymBInnerSnap.containsBorrowShrRes.eq_def, Bool.or_eq_true]; exact Or.inr h0, he⟩
  | fields fs ih =>
    intro h
    rw [SymBInnerSnap.substLoan.eq_def] at h; dsimp only at h
    rw [SymBInnerSnap.map_attach_substLoan, SymBInnerSnap.containsBorrowShrRes.eq_def] at h; dsimp only at h
    rw [List.any_eq_true] at h
    rcases h with ⟨⟨_, hm⟩, _, hc⟩; rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
    obtain ⟨ℓ₀, h0, he⟩ := ih f hf hc
    exact ⟨ℓ₀, by rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; dsimp only; rw [List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, h0⟩, he⟩
theorem os_evac_inner_containsLoanShr_false (ℓ : LLBC.Loan) :
    ∀ s : SymBInnerSnap, s.containsLoanShr ℓ = false := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => rw [SymBInnerSnap.containsLoanShr.eq_def]
  | shr v_in _ sub _ hnl _ ih =>
    rw [SymBInnerSnap.containsLoanShr.eq_def, Bool.or_eq_false_iff]
    exact ⟨os_containsLoanShr_imp_hasLoans_false hnl ℓ, ih⟩
  | fields fs ih =>
    rw [SymBInnerSnap.containsLoanShr.eq_def]; dsimp only; rw [List.any_eq_false]
    rintro ⟨f, hf⟩ _; rw [ih f hf]; decide
theorem os_evac_inner_substLoan_ContainsPlainSymTy_rev (ℓ_new ℓ_old : LLBC.Loan)
    (σ : SymId) (τ₀ : SymTy) :
    ∀ s : SymBInnerSnap, (s.substLoan ℓ_new ℓ_old).ContainsPlainSymTy σ τ₀ → s.ContainsPlainSymTy σ τ₀ := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro h; simp [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy] at h
  | shr v_in _ sub _ _ _ ih =>
    intro h; rw [SymBInnerSnap.substLoan.eq_def] at h; dsimp only at h
    rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy] at h ⊢
    rcases h with hv | hs
    · exact Or.inl (os_evac_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ v_in hv)
    · exact Or.inr (ih hs)
  | fields fs ih =>
    intro h; rw [SymBInnerSnap.substLoan.eq_def] at h; dsimp only at h
    rw [SymBInnerSnap.map_attach_substLoan] at h
    rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy] at h ⊢
    rcases h with ⟨_, hm, hc⟩; rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
    exact ⟨f, hf, ih f hf hc⟩
theorem os_callShrWandsBag_evacLoan {S : ShrLoanPin T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} (bag : CallShrWandsBag T GF Eff pc S L γt)
    (ℓ_ghost ℓ_new : LLBC.Loan) (hne_gn : ℓ_ghost ≠ ℓ_new)
    (hL_ghost : L' ℓ_ghost = L ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ)
    (hfr : (∀ w ∈ bag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_ghost) ∧
        (∀ p ∈ w.retCollected, p.1 ≠ ℓ_ghost) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_ghost)) ∧
      (∀ r ∈ bag.relays, r.ℓ_root ≠ ℓ_ghost))
    (hret : ∀ w ∈ bag.wands, ∀ p ∈ w.retCollected, (S.get? (L p.1)).isSome = true)
    (hpark : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true) :
    ∃ bag' : CallShrWandsBag T GF Eff pc S L' γt,
      (bag.inv ⊢@{IProp GF} bag'.inv) ∧
      ((∀ w' ∈ bag'.wands, (∀ p ∈ w'.retLoans, p.1 ≠ ℓ_new) ∧
          (∀ p ∈ w'.retCollected, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w'.parkedIn, p.ℓ_in ≠ ℓ_new)) ∧
        (∀ r ∈ bag'.relays, r.ℓ_root ≠ ℓ_new)) ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.retCollected, (S.get? (L' p.1)).isSome = true) ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.parkedIn, (S.get? (L' p.ℓ_in)).isSome = true) ∧
      (∀ Γ_symB Γ_symB_free, CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag →
        CallShrWandsBag.symBFreeCoherent (Γ_symB.substLoan ℓ_ghost ℓ_new) (Γ_symB_free.substLoan ℓ_ghost ℓ_new) bag') ∧
      (∀ Ω F_abs F_abs_free, Ω.LoanFresh ℓ_new → Ω.LoanFresh ℓ_ghost →
        CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag →
        CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag') ∧
      (∀ s' ∈ bag'.subpins, ∃ s ∈ bag.subpins, s'.e_half = s.e_half.substLoan ℓ_ghost ℓ_new) ∧
      (∀ ℓ_r, ℓ_r ≠ ℓ_new → ℓ_r ≠ ℓ_ghost → bag'.cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r) ∧
      bag'.addrPins = bag.addrPins ∧
      (∀ r ∈ bag.relays, ∃ r' ∈ bag'.relays, r'.ℓ_phys = r.ℓ_phys ∧ r'.q_tot = r.q_tot ∧ r'.pin = r.pin) := by
  let ren_g := fun ℓ : LLBC.Loan => if ℓ == ℓ_new then ℓ_ghost else ℓ
  have hL_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → L' (ren_g ℓ) = L ℓ := fun ℓ hne => osib_substLoan_loan_eq hL_ghost hL_ne hne
  let trW : ∀ w ∈ bag.wands, CallShrRegionWand T GF Eff pc S L' γt := fun w hw =>
    { ownerAid := w.ownerAid, retLoans := w.retLoans.map fun p => (ren_g p.1, p.2)
      retCollected := w.retCollected.map fun p => (ren_g p.1, p.2)
      parkedIn := w.parkedIn.map fun p => { p with ℓ_in := ren_g p.ℓ_in }
      held := w.held, inTokensProp := w.inTokensProp
      wand := by
        iintro Hh Hp Hreqs; ihave H1 := w.wand $$ Hh; ihave H2 := H1 $$ Hp
        iapply H2; iapply (os_interpAbsLoanShrIn_substLoan γt ℓ_ghost ℓ_new hL_ghost hL_ne w.retLoans (hfr.1 w hw).1).1; iexact Hreqs
      hinTokens := w.hinTokens.trans (by
        have hmap : ((w.parkedIn.map fun p => { p with ℓ_in := ren_g p.ℓ_in }).map fun p => (p.ℓ_in, p.q_in)) =
            (w.parkedIn.map fun p => (p.ℓ_in, p.q_in)).map fun p => (ren_g p.1, p.2) := by
          simp only [List.map_map]; rfl
        rw [hmap]; exact (os_interpAbsLoanShrIn_substLoan γt ℓ_ghost ℓ_new hL_ghost hL_ne _ fun q hq => by
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact (hfr.1 w hw).2.2 p hp).2) }
  let trS : SubpinShrParkEntry T GF Eff pc S γt → SubpinShrParkEntry T GF Eff pc S γt := fun s =>
    { s with e_full := s.e_full.substLoan ℓ_ghost ℓ_new, e_half := s.e_half.substLoan ℓ_ghost ℓ_new }
  let trR : ∀ r ∈ bag.relays, CallRelayLedgerEntry T GF Eff pc S L' γt := fun r hr =>
    { ℓ_root := ren_g r.ℓ_root, ℓ_phys := r.ℓ_phys, pin := r.pin, q_ret := r.q_ret, q_tot := r.q_tot
      hL := (hL_ren r.ℓ_root (hfr.2 r hr)).trans r.hL, hS := r.hS }
  let bag' : CallShrWandsBag T GF Eff pc S L' γt :=
    { wands := bag.wands.attach.map fun p => trW p.1 p.2
      subpins := bag.subpins.map trS, relays := bag.relays.attach.map fun p => trR p.1 p.2
      addrPins := bag.addrPins }
  have hcanc_ren : ∀ ℓ_r, ℓ_r ≠ ℓ_ghost → bag'.cancelledFracSym (ren_g ℓ_r) = bag.cancelledFracSym ℓ_r := fun ℓ_r hne_g =>
    CallShrWandsBag.cancelledFracSym_substLoan bag bag' ℓ_ghost ℓ_new ℓ_r (by
      dsimp only [bag']; rw [List.map_map]
      suffices h : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
          (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
          (∀ w hw, (tw w hw).parkedIn = w.parkedIn.map fun p => { p with ℓ_in := ren_g p.ℓ_in }) →
          (ws.attach.map fun p => (tw p.1 p.2).parkedIn) = ws.map fun w => w.parkedIn.map fun p => { p with ℓ_in := ren_g p.ℓ_in } from
        h bag.wands trW fun _ _ => rfl
      intro ws; induction ws with | nil => intro _ _; rfl | cons w ws ih =>
        intro tw hp; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hp w (.head _)]
        exact congrArg _ (ih (fun z hz => tw z (.tail _ hz)) (fun z hz => hp z (.tail _ hz))))
      (fun w hw => (hfr.1 w hw).2.2) hne_g
  have hcanc_eq : ∀ ℓ_r, ℓ_r ≠ ℓ_new → ℓ_r ≠ ℓ_ghost → bag'.cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r :=
    fun ℓ_r hne_n hne_g => by simpa only [ren_g, beq_false_of_ne hne_n, Bool.false_eq_true, ↓reduceIte] using hcanc_ren ℓ_r hne_g
  have hpark_frac_eq : ∀ aid idx, bag'.parkedActiveFracAt aid idx = bag.parkedActiveFracAt aid idx :=
    os_bag_parkedActiveFracAt_congr bag' bag (by
      dsimp only [bag']; rw [List.map_map]
      suffices h : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
          (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
          (∀ w hw, (tw w hw).parkedIn = w.parkedIn.map fun p => { p with ℓ_in := ren_g p.ℓ_in }) →
          (ws.attach.map fun p => (tw p.1 p.2).parkedIn.map fun q => (q.isCancelled, q.aid, q.idx, q.q_in)) =
            ws.map fun w => w.parkedIn.map fun q => (q.isCancelled, q.aid, q.idx, q.q_in) from
        h bag.wands trW fun _ _ => rfl
      intro ws; induction ws with
      | nil => intro _ _; rfl
      | cons w ws ih =>
        intro tw hp; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hp w (.head _)]
        exact congrArg _ (ih (fun z hz => tw z (.tail _ hz)) (fun z hz => hp z (.tail _ hz))))
  refine ⟨bag', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcanc_eq, rfl,
    fun r hr => ⟨trR r hr, List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩, rfl, rfl, rfl⟩⟩
  · unfold CallShrWandsBag.inv; dsimp only [bag']
    refine BI.sep_mono ?_ (BI.sep_mono ?_ .rfl)
    · rw [BigSepL.bigSepL_map]
      suffices haux : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
          (hfr_ws : ∀ w ∈ ws, ∀ p ∈ w.retCollected, p.1 ≠ ℓ_ghost)
          (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
          (∀ w hw, (tw w hw).held = w.held ∧ (tw w hw).retCollected = w.retCollected.map fun p => (ren_g p.1, p.2)) →
          ([∗list] w ∈ ws, w.inv) ⊢@{IProp GF} ([∗list] p ∈ ws.attach, (tw p.1 p.2).inv) from
        haux bag.wands (fun w hw => (hfr.1 w hw).2.1) trW (fun _ _ => ⟨rfl, rfl⟩)
      intro ws; induction ws with | nil => intro _ _ _; exact .rfl | cons w ws ih =>
        intro hfr_ws tw htw; simp only [List.attach_cons]; iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hw, Hws⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hw]
        · unfold CallShrRegionWand.inv; rw [(htw w (.head _)).1, (htw w (.head _)).2]
          iapply (BI.sep_mono .rfl (os_interpAbsLoanShrIn_substLoan γt ℓ_ghost ℓ_new hL_ghost hL_ne w.retCollected (hfr_ws w (.head _))).2) $$ Hw
        · rw [BigSepL.bigSepL_map]
          iapply (ih (fun z hz => hfr_ws z (.tail _ hz)) (fun z hz => tw z (.tail _ hz)) (fun z hz => htw z (.tail _ hz))); iexact Hws
    · rw [BigSepL.bigSepL_map]
      suffices haux : ∀ (rs : List (CallRelayLedgerEntry T GF Eff pc S L γt))
          (tr : ∀ r ∈ rs, CallRelayLedgerEntry T GF Eff pc S L' γt),
          (∀ r hr, (tr r hr).retTok = r.retTok) →
          ([∗list] r ∈ rs, r.retTok) ⊢@{IProp GF} ([∗list] p ∈ rs.attach, (tr p.1 p.2).retTok) from
        haux bag.relays trR fun _ _ => rfl
      intro rs; induction rs with | nil => intro _ _; exact .rfl | cons r rs ih =>
        intro tr htr; simp only [List.attach_cons]; iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hr, Hrs⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hr]; { rw [htr r (.head _)]; iexact Hr }
        · rw [BigSepL.bigSepL_map]; iapply (ih (fun z hz => tr z (.tail _ hz)) (fun z hz => htr z (.tail _ hz))); iexact Hrs
  · refine ⟨fun w' hw' => ?_, fun r' hr' => ?_⟩
    · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'; rcases hw' with ⟨w, _, rfl⟩
      refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
      · rcases List.mem_map.mp hp with ⟨p₀, _, rfl⟩; dsimp only [ren_g]; by_cases h0 : p₀.1 = ℓ_new <;> simp [h0, hne_gn]
      · rcases List.mem_map.mp hp with ⟨p₀, _, rfl⟩; dsimp only [ren_g]; by_cases h0 : p₀.1 = ℓ_new <;> simp [h0, hne_gn]
      · rcases List.mem_map.mp hp with ⟨p₀, _, rfl⟩; dsimp only [ren_g]; by_cases h0 : p₀.ℓ_in = ℓ_new <;> simp [h0, hne_gn]
    · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hr'; rcases hr' with ⟨r, _, rfl⟩
      dsimp only [trR, ren_g]; by_cases h0 : r.ℓ_root = ℓ_new <;> simp [h0, hne_gn]
  · intro w' hw' p hp; simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; dsimp only [trW] at hp; rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    rw [hL_ren p₀.1 ((hfr.1 w hw).2.1 p₀ hp₀)]; exact hret w hw p₀ hp₀
  · intro w' hw' p hp; simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; dsimp only [trW] at hp; rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    rw [hL_ren p₀.ℓ_in ((hfr.1 w hw).2.2 p₀ hp₀)]; exact hpark w hw p₀ hp₀
  · intro Γ_symB Γ_symB_free ⟨hsub, hnd, hsym⟩
    refine ⟨by simp [bag', hsub], by dsimp only [bag', trS]; rw [List.map_map]; exact hnd, fun σ => ⟨fun hno => ?_, fun s' hs' heq => ?_⟩⟩
    · simp only [SymBValEnv.get?_substLoan, (hsym σ).1 fun s hs => hno (trS s) (List.mem_map_of_mem hs)]
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
      have ⟨h1, h2⟩ := (hsym σ).2 s hs heq; simp [trS, SymBValEnv.get?_substLoan, h1, h2]
  · intro Ω F_abs F_abs_free hfn hfg ⟨hpk, ⟨hndr, hrrel⟩, hf, hwl⟩
    have hnd_r' : (bag'.relays.map (·.ℓ_root)).Nodup := by
      have hmap : bag'.relays.map (·.ℓ_root) = (bag.relays.map (·.ℓ_root)).map ren_g := by
        dsimp only [bag']; rw [List.map_map, List.map_map]
        suffices h : ∀ (rs : List (CallRelayLedgerEntry T GF Eff pc S L γt)) (tr : ∀ r ∈ rs, CallRelayLedgerEntry T GF Eff pc S L' γt),
            (∀ r hr, (tr r hr).ℓ_root = ren_g r.ℓ_root) → (rs.attach.map fun p => (tr p.1 p.2).ℓ_root) = rs.map fun r => ren_g r.ℓ_root from
          h bag.relays trR fun _ _ => rfl
        intro rs; induction rs with | nil => intro _ _; rfl | cons r rs ih =>
          intro tr hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr r (.head _)]
          exact congrArg _ (ih (fun z hz => tr z (.tail _ hz)) (fun z hz => hr z (.tail _ hz)))
      rw [hmap]; exact os_nodup_ren_loan hndr ℓ_ghost ℓ_new fun x hx => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; exact hfr.2 r hr
    have hren_act : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, p.isCancelled = false → ren_g p.ℓ_in = p.ℓ_in := fun w hw p hp hnc => by
      obtain ⟨A, hA, _, ty, he⟩ := hpk w hw p hp hnc
      have hne : p.ℓ_in ≠ ℓ_new := fun heq => hfn (Or.inr (Or.inr (Or.inr ⟨A, hA,
        List.any_eq_true.mpr ⟨.borrowShr p.ℓ_in ty, List.mem_of_getElem? he, by simp [AbsProjEntry.containsLoan, heq]⟩⟩)))
      dsimp only [ren_g]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    have hren_inj : ∀ {a b : LLBC.Loan}, a ≠ ℓ_ghost → b ≠ ℓ_ghost → ren_g a = ren_g b → a = b := fun {a b} ha hb heq => by
      dsimp only [ren_g] at heq
      by_cases ca : a = ℓ_new <;> by_cases cb : b = ℓ_new <;> simp_all [beq_false_of_ne, Ne.symm]
    have hwl' : CallShrWandsBag.WandListWf Ω bag'.wands bag'.relays := by
      have haux : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)) (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
          (∀ w hw, (tw w hw).ownerAid = w.ownerAid ∧ (tw w hw).retLoans = (w.retLoans.map fun p => (ren_g p.1, p.2)) ∧
            (tw w hw).retCollected = (w.retCollected.map fun p => (ren_g p.1, p.2)) ∧
            (tw w hw).parkedIn = w.parkedIn.map fun p => { p with ℓ_in := ren_g p.ℓ_in }) →
          (∀ w ∈ ws, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_ghost) ∧ (∀ p ∈ w.retCollected, p.1 ≠ ℓ_ghost) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_ghost)) →
          CallShrWandsBag.WandListWf Ω ws bag.relays → CallShrWandsBag.WandListWf Ω (ws.attach.map fun p => tw p.1 p.2) bag'.relays := by
        intro ws; induction ws with | nil => intro _ _ _ _; trivial | cons w ws ih =>
          intro tw htw hfrw hw_w
          obtain ⟨ho, hrl, hrc, hpk_w⟩ := htw w (.head _)
          have hfw := hfrw w (.head _)
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
          refine ⟨⟨by
                rw [hrl]
                have h1 : ((w.retLoans.map fun p => (ren_g p.1, p.2)).map Prod.fst) = (w.retLoans.map Prod.fst).map ren_g := by
                  simp [List.map_map]
                rw [h1]
                exact os_nodup_ren_loan hw_w.1.1 ℓ_ghost ℓ_new fun ℓ hℓ => by
                  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hℓ; exact hfw.1 p hp,
              fun p' hp' => by
                rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
                obtain ⟨h1, pin, hpin, hsc⟩ := hw_w.1.2 p hp
                exact ⟨h1, pin, (hL_ren p.1 (hfw.1 p hp)).symm ▸ hpin, hsc⟩⟩,
            fun p' hp' w' hw' q' hq' => by
              rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
              rw [List.mem_map] at hw'; rcases hw' with ⟨⟨u, hu⟩, _, rfl⟩
              rw [(htw u (.tail _ hu)).2.1, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
              exact fun he => hw_w.2.1 p hp u hu q hq (hren_inj ((hfrw u (.tail _ hu)).1 q hq) (hfw.1 p hp) he),
            fun p' hp' => by
              rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
              refine ⟨fun q' hq' => by
                  rw [hpk_w, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
                  exact fun he => (hw_w.2.2.1 p hp).1 q hq (hren_inj (hfw.2.2 q hq) (hfw.1 p hp) he),
                fun u' hu' q' hq' => by
                  rw [List.mem_map] at hu'; rcases hu' with ⟨⟨u, hu⟩, _, rfl⟩
                  rw [(htw u (.tail _ hu)).2.2.2, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
                  exact fun he => (hw_w.2.2.1 p hp).2 u hu q hq (hren_inj ((hfrw u (.tail _ hu)).2.2 q hq) (hfw.1 p hp) he)⟩,
            fun q' hq' hnc => by rw [hpk_w, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩; rw [ho]; exact hw_w.2.2.2.1 q hq hnc,
            fun q' hq' hqc => by
              rw [hpk_w, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
              obtain ⟨hsrc, hown⟩ := hw_w.2.2.2.2.1 q hq hqc
              refine ⟨hsrc.elim (fun ⟨A, hA, hid, sn, hsn⟩ => ?_) (fun ⟨r, hr, h1⟩ => ?_), fun u' hu' pr' hpr' hnc_pr' he => ?_⟩
              · have hne : q.ℓ_in ≠ ℓ_new := fun he => hfn (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hsn, by simp [AbsProjEntry.containsLoan, he]⟩⟩)))
                refine Or.inl ⟨A, hA, hid.trans ho.symm, sn, ?_⟩
                dsimp only [ren_g]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hsn
              · exact Or.inr ⟨trR r hr, by simp [bag', List.mem_map]; exact ⟨r, hr, rfl⟩, by simp [trR, h1]⟩
              · rw [List.mem_map] at hu'; rcases hu' with ⟨⟨u, hu⟩, _, rfl⟩
                rw [(htw u (.tail _ hu)).2.1, List.mem_map] at hpr'; rcases hpr' with ⟨pr, hpr, rfl⟩
                have hnc : pr ∉ u.retCollected := fun hm => hnc_pr' (by rw [(htw u (.tail _ hu)).2.2.1]; exact List.mem_map_of_mem hm)
                exact (htw u (.tail _ hu)).1.trans ((hown u hu pr hpr hnc (hren_inj ((hfrw u (.tail _ hu)).1 pr hpr) (hfw.2.2 q hq) he)).trans ho.symm),
            by
              rw [hrc]
              have h1 : ((w.retCollected.map fun p => (ren_g p.1, p.2)).map Prod.fst) = (w.retCollected.map Prod.fst).map ren_g := by
                simp [List.map_map]
              rw [h1]
              exact os_nodup_ren_loan hw_w.2.2.2.2.2.1 ℓ_ghost ℓ_new fun ℓ hℓ => by
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hℓ; exact hfw.2.1 p hp,
            fun c' hc' => by rw [hrc, List.mem_map] at hc'; rcases hc' with ⟨c, hc, rfl⟩; rw [hrl]; exact List.mem_map_of_mem (hw_w.2.2.2.2.2.2.1 c hc),
            fun p' hp' hnc => by
              rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
              have hpn : p ∉ w.retCollected := fun hm => hnc (by rw [hrc]; exact List.mem_map_of_mem hm)
              rcases hw_w.2.2.2.2.2.2.2.1 p hp hpn with ⟨A, hA, hid, sn, hsn⟩ | ⟨r, hr, h1, h2⟩
              · have hne : p.1 ≠ ℓ_new := fun he => hfn (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hsn, by simp [AbsProjEntry.containsLoan, he]⟩⟩)))
                refine Or.inl ⟨A, hA, hid.trans ho.symm, sn, ?_⟩
                dsimp only [ren_g]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hsn
              · exact Or.inr ⟨trR r hr, by simp [bag', List.mem_map]; exact ⟨r, hr, rfl⟩, by simp [trR, h1], h2⟩,
            ih (fun z hz => tw z (.tail _ hz)) (fun z hz => htw z (.tail _ hz)) (fun z hz => hfrw z (.tail _ hz)) hw_w.2.2.2.2.2.2.2.2⟩
      exact haux bag.wands trW (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) hfr.1 hwl
    refine ⟨fun w' hw' p' hp' hnc => ?_, ⟨hnd_r', fun r' hr' => ?_⟩, fun A hA => ?_, hwl'⟩
    · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
      rcases hw' with ⟨w, hw, rfl⟩; dsimp only [trW] at hp'; rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
      rw [hren_act w hw p hp hnc]; exact hpk w hw p hp hnc
    · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hr'
      rcases hr' with ⟨r, hr, rfl⟩; obtain ⟨hnc, hsm⟩ := hrrel r hr
      refine ⟨fun hc => ?_, ?_⟩
      · dsimp only [trR, ren_g] at hc; split at hc
        · exact hfg ((mem_allLoans_iff_containsLoan Ω ℓ_ghost).mp (by rw [mem_allLoans_iff_containsLoan]; exact hc))
        · exact hnc hc
      · dsimp only [trR]; rw [hcanc_ren r.ℓ_root (hfr.2 r hr)]; exact hsm
    · obtain ⟨hnp, hl1, hl2, hloop⟩ := hf A hA
      refine ⟨hnp, hl1, hl2, fun idx e he => ?_⟩; have h0 := hloop idx e he
      cases e with
      | borrowShr ℓ_in _ =>
        refine ⟨fun w' hw' p' hp' hnc ha hi => ?_, ?_⟩
        · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
          rcases hw' with ⟨w, hw, rfl⟩; dsimp only [trW] at hp'; rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
          rw [hren_act w hw p hp hnc]; exact h0.1 w hw p hp hnc ha hi
        · rw [hpark_frac_eq A.id idx]; exact h0.2
      | _ => exact h0
  · intro s' hs'; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'; exact ⟨s, hs, rfl⟩
private theorem os_absEntry_containsLoan_of_loanShr {e : AbsProjEntry} {ℓ : LLBC.Loan} (h : e.containsLoanShr ℓ = true) :
    e.containsLoan ℓ = true := by
  cases e <;> simp only [AbsProjEntry.containsLoanShr, AbsProjEntry.containsLoan, Bool.or_eq_true] at h ⊢ <;>
    first | exact Or.inr (SymVal.containsLoan_of_containsLoanShr h) | exact h.imp id SymVal.containsLoan_of_containsLoanShr | cases h
private theorem os_absEntry_containsLoan_of_borrowMut {e : AbsProjEntry} {ℓ : LLBC.Loan} (h : e.containsBorrowMut ℓ = true) :
    e.containsLoan ℓ = true := by
  cases e <;> simp only [AbsProjEntry.containsBorrowMut, AbsProjEntry.containsLoan, Bool.or_eq_true] at h ⊢ <;>
    first | exact Or.inr (SymVal.containsLoan_of_containsBorrowMut h) | exact h.imp id SymVal.containsLoan_of_containsBorrowMut | cases h
private theorem os_absEntry_containsLoan_of_borrowShrRes {e : AbsProjEntry} {ℓ : LLBC.Loan} (h : e.containsBorrowShrRes ℓ = true) :
    e.containsLoan ℓ = true := by
  cases e <;> simp only [AbsProjEntry.containsBorrowShrRes, AbsProjEntry.containsLoan, Bool.or_eq_true] at h ⊢ <;>
    first | exact h | exact Or.inr (SymVal.containsLoan_of_containsBorrowShrRes h) | cases h
private theorem os_evacFreshLoan_pick_ghost (sc : CharonStateCtx T GF Eff pc krate fd)
    {γt : LLBCThreadId} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec) (ℓ_new : LLBC.Loan) :
    ∃ ℓ_ghost : LLBC.Loan,
      Ω.LoanFresh ℓ_ghost ∧
      (∀ σ e, wit.Γ_symB.get? σ = some e → e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false) ∧
      (∀ σ e, wit.Γ_symB_free.get? σ = some e → e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false) ∧
      ℓ_ghost ≠ ℓ_new ∧
      ((∀ w ∈ wit.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_ghost) ∧
          (∀ p ∈ w.retCollected, p.1 ≠ ℓ_ghost) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_ghost)) ∧
        (∀ r ∈ wit.callShrBag.relays, r.ℓ_root ≠ ℓ_ghost)) ∧
      (∀ ℓ ∈ sc.ext.mutLoans ++ sc.ext.shrLoans, ℓ ≠ ℓ_ghost) ∧
      (∀ x ∈ wit.extShrRetired, ℓ_ghost ≠ x.1 ∧ ℓ_ghost ≠ x.2.1) ∧
      (∀ x ∈ wit.statRes.entries, x.1.1 ≠ ℓ_ghost) ∧
      (∀ e ∈ sc.sglob.entries, e.staticLoan ≠ ℓ_ghost) ∧
      (∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_ghost) ∧
      (∀ x ∈ wit.dynStatRes.entries, x.1.1 ≠ ℓ_ghost) ∧
      (∀ s ∈ wit.absShrSide.entries, s.ℓ_root ≠ ℓ_ghost) ∧
      (∀ s ∈ wit.absShrSide.entries, s.snap.containsLoan ℓ_ghost = false) ∧
      (∀ s ∈ wit.absShrSide.entries, ∀ σ entry, s.snap.containsSymB σ = true →
        s.Γ_symB₀.get? σ = some entry → entry.valSym.containsLoan ℓ_ghost = false ∧ entry.inner.containsLoan ℓ_ghost = false) ∧
      (∀ w, wit.slotResWit = some w → ℓ_ghost ∉ w.loanSupp) := by
  let srwLoans := match wit.slotResWit with | some w => w.loanSupp | none => []
  let absSideLoans := wit.absShrSide.entries.flatMap fun s =>
    s.ℓ_root :: s.ℓ_phys :: loansInVal s.snap ++
      s.Γ_symB₀.map.toList.flatMap fun (_, e) => loansInVal e.valSym ++ os_loansInInner e.inner
  let locSideLoans := wit.localShrSide.entries.flatMap fun s => s.ℓ_root :: s.ℓ_phys :: loansInVal s.snap
  let statResLoans := wit.statRes.entries.map (·.1.1); let sglobLoans := sc.sglob.entries.map (·.staticLoan)
  let dropLoans := match sc.dropRoot? with | some cfg => [cfg.ptrLoan] | none => []
  let dynLoans := wit.dynStatRes.entries.map (·.1.1); let extRetLoans := wit.extShrRetired.flatMap fun r => [r.1, r.2.1]
  let bagLoans := (wit.callShrBag.wands.flatMap fun w => w.retLoans.map (·.1) ++ w.retCollected.map (·.1) ++ w.parkedIn.map (·.ℓ_in)) ++ wit.callShrBag.relays.map (·.ℓ_root)
  let sbLoans := wit.Γ_symB.map.toList.flatMap fun (_, e) => loansInVal e.valSym ++ os_loansInInner e.inner
  let sbfLoans := wit.Γ_symB_free.map.toList.flatMap fun (_, e) => loansInVal e.valSym ++ os_loansInInner e.inner
  let allAvoidLoans := ℓ_new :: (Ω.allLoans ++ sbLoans ++ sbfLoans ++ bagLoans ++
    sc.ext.mutLoans ++ sc.ext.shrLoans ++ extRetLoans ++ statResLoans ++ sglobLoans ++ dropLoans ++ dynLoans ++ locSideLoans ++ absSideLoans ++ srwLoans)
  let ℓ_ghost := listMaxNat allAvoidLoans + 1
  have hnot_ex : ∀ x ∈ allAvoidLoans, ℓ_ghost ≠ x := fun x hx heq => by
    rw [← heq] at hx; exact not_mem_of_listMaxNat_lt (Nat.lt_succ_self (listMaxNat allAvoidLoans)) hx
  refine ⟨ℓ_ghost, fun hc => hnot_ex ℓ_ghost (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, (mem_allLoans_iff_containsLoan Ω _).mpr hc, true_or, or_true]) rfl,
    fun σ e hg => ?_, fun σ e hg => ?_, hnot_ex ℓ_new (.head _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hg
    exact ⟨Bool.eq_false_iff.mpr fun hc => by
        have hm' : ℓ_ghost ∈ sbLoans := List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_left _ ((mem_loansInVal_iff _ _).mpr hc)⟩
        exact hnot_ex ℓ_ghost (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm', true_or, or_true]) rfl,
      Bool.eq_false_iff.mpr fun hc => by
        have hm' : ℓ_ghost ∈ sbLoans := List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_right _ (os_mem_loansInInner_of_containsLoan hc)⟩
        exact hnot_ex ℓ_ghost (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm', true_or, or_true]) rfl⟩
  · have hm := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hg
    exact ⟨Bool.eq_false_iff.mpr fun hc => by
        have hm' : ℓ_ghost ∈ sbfLoans := List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_left _ ((mem_loansInVal_iff _ _).mpr hc)⟩
        exact hnot_ex ℓ_ghost (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm', true_or, or_true]) rfl,
      Bool.eq_false_iff.mpr fun hc => by
        have hm' : ℓ_ghost ∈ sbfLoans := List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_right _ (os_mem_loansInInner_of_containsLoan hc)⟩
        exact hnot_ex ℓ_ghost (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm', true_or, or_true]) rfl⟩
  · exact ⟨fun w hw => ⟨fun p hp heq => by have hm : p.1 ∈ bagLoans := List.mem_append_left _ (List.mem_flatMap.mpr ⟨w, hw, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp))⟩); exact hnot_ex p.1 (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm, true_or, or_true]) heq.symm,
       fun p hp heq => by have hm : p.1 ∈ bagLoans := List.mem_append_left _ (List.mem_flatMap.mpr ⟨w, hw, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp))⟩); exact hnot_ex p.1 (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm, true_or, or_true]) heq.symm,
       fun p hp heq => by have hm : p.ℓ_in ∈ bagLoans := List.mem_append_left _ (List.mem_flatMap.mpr ⟨w, hw, List.mem_append_right _ (List.mem_map_of_mem hp)⟩); exact hnot_ex p.ℓ_in (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm, true_or, or_true]) heq.symm⟩,
     fun r hr heq => by have hm : r.ℓ_root ∈ bagLoans := List.mem_append_right _ (List.mem_map_of_mem hr); exact hnot_ex r.ℓ_root (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm, true_or, or_true]) heq.symm⟩
  · exact fun ℓ hℓ heq => (List.mem_append.mp hℓ).elim (fun hm => hnot_ex ℓ (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm, true_or, or_true]) heq.symm) (fun hs => hnot_ex ℓ (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hs, true_or, or_true]) heq.symm)
  · exact fun x hx => ⟨by have hm : x.1 ∈ extRetLoans := List.mem_flatMap.mpr ⟨x, hx, by simp⟩; exact hnot_ex x.1 (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm, true_or, or_true]),
     by have hm : x.2.1 ∈ extRetLoans := List.mem_flatMap.mpr ⟨x, hx, by simp⟩; exact hnot_ex x.2.1 (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm, true_or, or_true])⟩
  · exact fun x hx heq => by have hm : x.1.1 ∈ statResLoans := List.mem_map_of_mem hx; exact hnot_ex x.1.1 (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm, true_or, or_true]) heq.symm
  · exact fun e he heq => by have hm : e.staticLoan ∈ sglobLoans := List.mem_map_of_mem he; exact hnot_ex e.staticLoan (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm, true_or, or_true]) heq.symm
  · exact fun cfg hcfg heq => hnot_ex cfg.ptrLoan (by simp only [allAvoidLoans, dropLoans, hcfg, List.mem_cons, List.mem_append, true_or, or_true]) heq.symm
  · exact fun x hx heq => by have hm : x.1.1 ∈ dynLoans := List.mem_map_of_mem hx; exact hnot_ex x.1.1 (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm, true_or, or_true]) heq.symm
  · exact fun s hs heq => by have hm : s.ℓ_root ∈ absSideLoans := List.mem_flatMap.mpr ⟨s, hs, .head _⟩; exact hnot_ex s.ℓ_root (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm, true_or, or_true]) heq.symm
  · exact fun s hs => Bool.eq_false_iff.mpr fun hc => by
      have hm : ℓ_ghost ∈ absSideLoans := List.mem_flatMap.mpr ⟨s, hs, .tail _ (.tail _ (List.mem_append_left _ ((mem_loansInVal_iff ℓ_ghost s.snap).mpr hc)))⟩
      exact hnot_ex ℓ_ghost (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm, true_or, or_true]) rfl
  · exact fun s hs σ entry _ hg =>
      ⟨Bool.eq_false_iff.mpr fun hc => by
          have hm : ℓ_ghost ∈ absSideLoans := List.mem_flatMap.mpr ⟨s, hs, .tail _ (.tail _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨(σ, entry), (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hg, List.mem_append_left _ ((mem_loansInVal_iff ℓ_ghost entry.valSym).mpr hc)⟩)))⟩
          exact hnot_ex ℓ_ghost (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm, true_or, or_true]) rfl,
       Bool.eq_false_iff.mpr fun hc => by
          have hm : ℓ_ghost ∈ absSideLoans := List.mem_flatMap.mpr ⟨s, hs, .tail _ (.tail _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨(σ, entry), (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hg, List.mem_append_right _ (os_mem_loansInInner_of_containsLoan hc)⟩)))⟩
          exact hnot_ex ℓ_ghost (by simp only [allAvoidLoans, List.mem_cons, List.mem_append, hm, true_or, or_true]) rfl⟩
  · exact fun w hw hm => hnot_ex ℓ_ghost (by simp only [allAvoidLoans, srwLoans, hw, List.mem_cons, List.mem_append, hm, or_true]) rfl
private theorem os_evacFreshLoan_slots_and_comp (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState)
    {env_exec : SymExecEnv sc.ctx} (wit : CharonStateWit sc γt Ω env_exec)
    {L' : LLBC.Loan → LLBC.Loan} (ℓ_ghost ℓ_new : LLBC.Loan)
    (hL'_ghost : L' ℓ_ghost = wit.L ℓ_new) (hL'_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = wit.L ℓ)
    (hloc_fr : ∀ x s, Ω.getLocal? x = some s → s.containsLoan ℓ_ghost = false)
    (han_fr : ∀ u v, Ω.getAnon? u = some v → v.containsLoan ℓ_ghost = false)
    (hfr_sb_g : ∀ σ e, wit.Γ_symB.get? σ = some e → e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false)
    (hnot_drop : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_ghost) :
    (OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount
        wit.F_loc sc.dropRoot? wit.llbcLoc Ω ⊢@{IProp GF}
      OwnLocalSlots sc.env L' wit.Γ (wit.Γ_symB.substLoan ℓ_ghost ℓ_new) wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount
        wit.F_loc sc.dropRoot? wit.llbcLoc Ω) ∧
    (OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ⊢@{IProp GF}
      OwnAnonSlots sc.env L' wit.Γ (wit.Γ_symB.substLoan ℓ_ghost ℓ_new) wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω) ∧
    (ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms ⊢@{IProp GF}
      ComplSymsTokBag sc.env.krate L' (wit.Γ_symB.substLoan ℓ_ghost ℓ_new) wit.S γt wit.complSyms) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold OwnLocalSlots; apply BigSepL.bigSepL_mono; intro _ ⟨x, s⟩ hm
    have hx := (Ω.getLocal?_eq_some_iff_mem_toList x s).mpr (List.mem_of_getElem? hm)
    have hfr_s := hloc_fr x s hx
    unfold OwnLocalSlot
    by_cases hdg : x = 1 ∧ sc.dropRoot?.isSome
    · simp only [ite_eq_left hdg]
      cases hdr : sc.dropRoot? with
      | none => simp [hdr] at hdg
      | some cfg =>
        refine (BI.sep_congr .rfl ?_).1; unfold DropGlueRootSlot
        rw [hL'_ne cfg.ptrLoan (hnot_drop cfg hdr)]
        refine BI.sep_congr .rfl (BI.sep_congr .rfl ?_)
        cases s with
        | dead _ => exact .rfl
        | live v =>
          cases v with
          | borrowMut ℓ v_in =>
            refine BI.sep_congr .rfl (BI.exists_congr fun v_in_llbc => BI.sep_congr .rfl ?_)
            simp only [LocalSlot.containsLoan, SymVal.containsLoan, Bool.or_eq_false_iff] at hfr_s
            exact (os_ownValLoanFrac_evacLoan_symB sc.env wit.Γ wit.Γ_symB wit.S γt
              ℓ_ghost ℓ_new hL'_ghost hL'_ne hfr_sb_g (wit.F_loc 1).atInner v_in cfg.innerSymTy v_in_llbc hfr_s.2).symm
          | _ => exact .rfl
    · simp only [ite_eq_right hdg]
      cases sc.localTy? x with
      | none => exact .rfl
      | some τ_x =>
        cases sc.localPty? x with
        | none => exact .rfl
        | some pty =>
          cases s with
          | dead _ => exact .rfl
          | live v =>
            refine (BI.exists_congr fun id => BI.exists_congr fun ba => BI.exists_congr fun sz =>
              BI.exists_congr fun al => BI.exists_congr fun rty =>
              BI.sep_congr .rfl (BI.sep_congr .rfl (BI.sep_congr .rfl ?_))).1
            exact (os_ownValLoanFrac_evacLoan_symB sc.env wit.Γ wit.Γ_symB wit.S γt
              ℓ_ghost ℓ_new hL'_ghost hL'_ne hfr_sb_g (wit.F_loc x) v _ (wit.llbcLoc x) hfr_s).symm
  · unfold OwnAnonSlots; apply BigSepL.bigSepL_mono; intro _ ⟨u, v⟩ hm
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hm)
    unfold OwnAnonSlot; cases wit.anonTy? u with
    | none => exact .rfl
    | some τ_a =>
      exact (os_ownValLoanFrac_evacLoan_symB sc.env wit.Γ wit.Γ_symB wit.S γt
        ℓ_ghost ℓ_new hL'_ghost hL'_ne hfr_sb_g (wit.F_anon u) v τ_a (wit.llbcAnon u) (han_fr u v hu)).2
  · unfold ComplSymsTokBag; apply BigSepL.bigSepL_mono; intro _ σ _
    unfold ComplSymTokEntry; rw [SymBValEnv.get?_substLoan]
    cases hget : wit.Γ_symB.get? σ with
    | none => exact .rfl
    | some entry =>
      dsimp only [Option.map_some]; have hfg := hfr_sb_g σ entry hget
      have hbr1 : entry.valSym.containsBorrowShrRes ℓ_ghost = false := Bool.eq_false_iff.mpr fun h => by
        have hc := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hfg.1] at hc; cases hc
      have hbr2 : entry.inner.containsBorrowShrRes ℓ_ghost = false := Bool.eq_false_iff.mpr fun h => by
        have hc := SymBInnerSnap.containsLoan_of_containsBorrowShrRes h; rw [hfg.2] at hc; cases hc
      rw [symBInnerTokBag_substLoan sc.env.krate wit.S γt [.erased] entry ℓ_ghost ℓ_new hL'_ghost hL'_ne hbr2]
      dsimp only [SymBValEntry.substLoan]
      rw [typedValShrTokBag_substLoan sc.env.krate wit.S γt [.erased] entry.fracMap ℓ_ghost ℓ_new hL'_ghost hL'_ne
        entry.valSym entry.origTy hbr1]
/-- Zero-step ghost loan evacuation (`[66423a45 P1-5B]`) for any `hfresh : Ω.LoanFresh ℓ_new`. -/
theorem CharonStateInterpBody_evacuateFreshLoan_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {ℓ_new : LLBC.Loan} (hfresh : Ω.LoanFresh ℓ_new)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ L' : LLBC.Loan → LLBC.Loan,
      (∀ ℓ, (ℓ ∈ Ω.allLoans ∨ ℓ ∈ sc.ext.mutLoans ++ sc.ext.shrLoans ∨
          (∃ x ∈ wit.extShrRetired, ℓ = x.1 ∨ ℓ = x.2.1)) → L' ℓ = wit.L ℓ) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω L' wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω env_exec,
        ⌜(∀ ℓ ∈ Ω.allLoans, wit'.L ℓ = wit.L ℓ) ∧
          (∀ ℓ ∈ sc.ext.mutLoans ++ sc.ext.shrLoans, wit'.L ℓ = wit.L ℓ) ∧
          (∀ x ∈ wit.extShrRetired, wit'.L x.1 = wit.L x.1 ∧ wit'.L x.2.1 = wit.L x.2.1) ∧
          (∀ σ e, wit'.Γ_symB.get? σ = some e →
            e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) ∧
          (∀ e ∈ wit'.ledger.entries, e.snap.containsLoan ℓ_new = false ∧
            ∀ σ entry, e.snap.containsSymB σ = true → wit'.Γ_symB.get? σ = some entry →
              entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false) ∧
          (∀ s ∈ wit'.localShrSide.entries, s.ℓ_root ≠ ℓ_new) ∧
          (∀ s ∈ wit'.absShrSide.entries, s.ℓ_root ≠ ℓ_new ∧ s.snap.containsLoan ℓ_new = false ∧
            ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
              entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false) ∧
          (∀ σ e, wit'.Γ_symB_free.get? σ = some e →
            e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) ∧
          (∀ w ∈ wit'.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_new) ∧
              (∀ p ∈ w.retCollected, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_new)) ∧
            (∀ r ∈ wit'.callShrBag.relays, r.ℓ_root ≠ ℓ_new) ∧
          wit'.Γ = wit.Γ ∧ wit'.vals_symB = wit.vals_symB ∧ wit'.S = wit.S ∧
          wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧ wit'.F_loc = wit.F_loc ∧
          wit'.F_anon = wit.F_anon ∧ wit'.F_abs = wit.F_abs ∧ wit'.F_abs_free = wit.F_abs_free ∧
          wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
          wit'.slotRes = wit.slotRes ∧ wit'.U = wit.U ∧ wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧
          wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧ wit'.extShrRetired = wit.extShrRetired ∧
          wit'.placePin = wit.placePin ∧ wit'.extShrLoans = wit.extShrLoans ∧
          (∀ w', wit'.slotResWit = some w' → ∀ ℓ ty_mr pt, w'.loanResKind ℓ ≠ .nestedShell ℓ_new ty_mr pt)⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  obtain ⟨ℓ_ghost, hfresh_g, hfr_sb_g, hfr_sbf_g, hne_gn, hnot_bag, hnot_ext, hnot_extRet,
      hnot_statRes, hnot_sglob, hnot_drop, hnot_dyn, hnot_absSide_root, hnot_absSide_snap, hnot_absSide_sb, hnot_srw⟩ :=
    os_evacFreshLoan_pick_ghost sc wit ℓ_new
  let L' : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_ghost then wit.L ℓ_new else wit.L ℓ
  let Γ_symB' := wit.Γ_symB.substLoan ℓ_ghost ℓ_new
  let Γ_symB_free' := wit.Γ_symB_free.substLoan ℓ_ghost ℓ_new
  have hL'_ghost : L' ℓ_ghost = wit.L ℓ_new := by dsimp only [L']; simp
  have hL'_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = wit.L ℓ := fun ℓ hne => by
    dsimp only [L']; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  have hL'_Ω : ∀ ℓ ∈ Ω.allLoans, L' ℓ = wit.L ℓ := fun ℓ hℓ =>
    hL'_ne ℓ (fun heq => hfresh_g (by have h := (mem_allLoans_iff_containsLoan Ω ℓ).mp hℓ; rwa [heq] at h))
  have hsb'_no_new : ∀ σ e, Γ_symB'.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false := by
    intro σ e hg'
    rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg'
    rcases hg' with ⟨e₀, _, rfl⟩
    exact ⟨osis_substLoan_val_ne_of_ne hne_gn e₀.valSym, os_evac_inner_containsLoan_substLoan_ne hne_gn e₀.inner⟩
  have hsbf'_no_new : ∀ σ e, Γ_symB_free'.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false := by
    intro σ e hg'
    rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg'
    rcases hg' with ⟨e₀, _, rfl⟩
    exact ⟨osis_substLoan_val_ne_of_ne hne_gn e₀.valSym, os_evac_inner_containsLoan_substLoan_ne hne_gn e₀.inner⟩
  have hfr_sb_sr : ∀ σ e, Ω.containsSymB σ → wit.Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_ghost = false ∧ e.valSym.containsBorrowShrRes ℓ_ghost = false := fun σ e _ hg =>
    ⟨Bool.eq_false_iff.mpr fun h => (by have := SymVal.containsLoan_of_containsLoanShr h; rw [(hfr_sb_g σ e hg).1] at this; cases this),
     Bool.eq_false_iff.mpr fun h => (by have := SymVal.containsLoan_of_containsBorrowShrRes h; rw [(hfr_sb_g σ e hg).1] at this; cases this)⟩
  have hfr_sb_all_sr : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_ghost = false ∧ e.valSym.containsBorrowShrRes ℓ_ghost = false := fun σ e _ hg =>
    ⟨Bool.eq_false_iff.mpr fun h => (by have := SymVal.containsLoan_of_containsLoanShr h; rw [(hfr_sb_g σ e hg).1] at this; cases this),
     Bool.eq_false_iff.mpr fun h => (by have := SymVal.containsLoan_of_containsBorrowShrRes h; rw [(hfr_sb_g σ e hg).1] at this; cases this)⟩
  have hfr_in_all_sr : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      e.inner.containsLoanShr ℓ_ghost = false ∧ e.inner.containsBorrowShrRes ℓ_ghost = false := fun σ e _ hg =>
    ⟨os_evac_inner_containsLoanShr_false ℓ_ghost e.inner,
     Bool.eq_false_iff.mpr fun h => (by have := SymBInnerSnap.containsLoan_of_containsBorrowShrRes h; rw [(hfr_sb_g σ e hg).2] at this; cases this)⟩
  have hΩ_eq : Ω.substLoan ℓ_ghost ℓ_new = Ω := osis_substLoan_state_eq_self hfresh
  have hloc_fr : ∀ x s, Ω.getLocal? x = some s → s.containsLoan ℓ_ghost = false := fun x s hx => by
    cases s with | dead _ => rfl | live v => exact Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inl ⟨x, v, hx, hc⟩)
  have han_fr : ∀ u v, Ω.getAnon? u = some v → v.containsLoan ℓ_ghost = false := fun u v hu =>
    Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
  have hphys_eq : ∀ ℓ_phys,
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω Γ_symB' L' wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms =
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_phys wit.complSyms := by
    intro ℓ_phys
    have h1 := os_stateShrFracSumPhys_substLoan sc.env.krate wit.S.ownsSnapFn
      (L := wit.L) (L' := L') (Γ_symB := wit.Γ_symB) (Ω := Ω)
      (F_loc := wit.F_loc) (F_anon := wit.F_anon) (F_abs := wit.F_abs) (complSyms := wit.complSyms)
      ℓ_ghost ℓ_new hfresh_g hL'_ghost hL'_ne hfr_sb_all_sr hfr_in_all_sr ℓ_phys
    rw [hΩ_eq, os_stateShrFracSumPhys_congr_F_noLoan wit.S.ownsSnapFn sc.env.krate Ω Γ_symB' L'
      wit.F_loc wit.F_anon wit.F_abs ℓ_ghost ℓ_new ℓ_phys wit.complSyms hne_gn hfresh_g hfresh] at h1
    exact h1
  have hsh_tr : ∀ ℓ_root ℓ_phys, ℓ_root ≠ ℓ_ghost → ℓ_root ≠ ℓ_new → wit.L ℓ_root = ℓ_phys →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_root ℓ_phys wit.complSyms →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω Γ_symB' L' wit.F_loc wit.F_anon wit.F_abs ℓ_root ℓ_phys wit.complSyms := by
    intro ℓ_root ℓ_phys hne_g hne_r hL_r hsh
    have h1 := os_rootShrShadowed_substLoan sc.env.krate wit.S.ownsSnapFn ℓ_ghost ℓ_new hfresh_g
      hL'_ghost hL'_ne hfr_sb_all_sr hfr_in_all_sr ℓ_root ℓ_phys hne_g hL_r hsh
    simp only [hΩ_eq, beq_false_of_ne hne_r, Bool.false_eq_true, ↓reduceIte] at h1
    exact os_rootShrShadowed_congr_F_noLoan sc.env.krate wit.S.ownsSnapFn Ω Γ_symB' L'
      wit.F_loc wit.F_anon wit.F_abs ℓ_ghost ℓ_new ℓ_root ℓ_phys wit.complSyms hne_gn hfresh_g hfresh h1
  let trLed : ∀ e ∈ wit.ledger.entries, LocalShrLoanLedgerEntry T GF Eff pc sc.env L' wit.Γ Γ_symB' wit.S γt Ω
      wit.F_loc wit.F_anon wit.F_abs wit.complSyms := fun e _ =>
    have hne_g_e : e.ℓ_root ≠ ℓ_ghost := fun heq => by
      obtain ⟨h, hr⟩ := e.hosted; rw [heq] at hr; have := osib_hole_read?_fresh hfresh_g hr; simp [SymVal.containsLoan] at this
    have hne_n_e : e.ℓ_root ≠ ℓ_new := fun heq => by
      obtain ⟨h, hr⟩ := e.hosted; rw [heq] at hr; have := osib_hole_read?_fresh hfresh hr; simp [SymVal.containsLoan] at this
    have hsn_g_e : e.snap.containsLoan ℓ_ghost = false := by
      obtain ⟨h, hr⟩ := e.hosted; have hfr := osib_hole_read?_fresh hfresh_g hr
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr; exact hfr.2
    { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
      place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
      F_snap := e.F_snap, ownSnapRel := e.ownSnapRel, hosted := e.hosted
      hL := (hL'_ne e.ℓ_root hne_g_e).trans e.hL, hS := e.hS
      hsnap_noLoans := e.hsnap_noLoans, hsnap_noBdp := e.hsnap_noBdp, howns_noBor := e.howns_noBor
      hsum := by rw [hphys_eq e.ℓ_phys]; exact e.hsum
      hshadow := hsh_tr e.ℓ_root e.ℓ_phys hne_g_e hne_n_e e.hL e.hshadow
      unshareWand := e.unshareWand
      ownSnapToFrac := fun v' =>
        (e.ownSnapToFrac v').trans
          (os_ownValLoanFrac_evacLoan_symB sc.env wit.Γ wit.Γ_symB wit.S γt
            ℓ_ghost ℓ_new hL'_ghost hL'_ne hfr_sb_g e.F_snap e.snap e.τ_snap v' hsn_g_e).2 }
  obtain ⟨ledger', hLedTrans, hsn_eq, hled_entries⟩ := os_localLedger_transport_full wit.ledger
    trLed (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => h)
  have habs_ne_g : ∀ e ∈ wit.absLedger.entries, e.ℓ_root ≠ ℓ_ghost := fun e _ heq => by
    obtain ⟨A, hA, _, sn, hsn⟩ := e.hosted; rw [heq] at hsn
    exact hfresh_g (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hsn, by simp [AbsProjEntry.containsLoan]⟩⟩)))
  have habs_ne_n : ∀ e ∈ wit.absLedger.entries, e.ℓ_root ≠ ℓ_new := fun e _ heq => by
    obtain ⟨A, hA, _, sn, hsn⟩ := e.hosted; rw [heq] at hsn
    exact hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hsn, by simp [AbsProjEntry.containsLoan]⟩⟩)))
  obtain ⟨bag', hBagTrans, hbag'_no, hbag'_ret, hbag'_park, hbag_sb, hbag_fa, hbag'_sub, hbag_canc, hbag_addr, hbag_rel⟩ :=
    os_callShrWandsBag_evacLoan wit.callShrBag ℓ_ghost ℓ_new hne_gn hL'_ghost hL'_ne hnot_bag
      wit.callShrBagRetPinned wit.callShrBagParkedPinned
  obtain ⟨absLedger', hAbsTrans, habs_entries⟩ := wit.absLedger.transport_congr_full
    (L₂ := L') (Γ_symB₂ := Γ_symB') (S₂ := wit.S) (Ω₂ := Ω)
    (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := wit.F_abs)
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms) (cancelledSym₂ := bag'.cancelledFracSym)
    (fun _ h => h) (fun e he => (hL'_ne e.ℓ_root (habs_ne_g e he)).trans e.hL)
    (fun e _ => e.hS) (fun e _ _ => e.hosted) (fun e _ => e.hq_tot)
    (fun e he => by
      rw [hbag_canc e.ℓ_root (habs_ne_n e he) (habs_ne_g e he)]
      exact congrArg (· + _) (os_stateShrFracSumSym_evacFreshLoan wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB
        wit.F_loc wit.F_anon wit.F_abs ℓ_ghost ℓ_new e.ℓ_root wit.complSyms
        (habs_ne_g e he) (habs_ne_n e he) hfresh_g hL'_ghost hL'_ne hfr_sb_g))
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S L' γt (Ω.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans
      staticL := fun x hx => (hL'_ne x.1.1 (hnot_statRes x hx)).trans (wit.statRes.staticL x hx)
      inView := wit.statRes.inView, covers := wit.statRes.covers }
  let localShrSide' := wit.localShrSide.eraseRoot ℓ_new
  let absSideEr := wit.absShrSide.eraseRoot ℓ_new
  let L₀_tr' : ∀ s ∈ absSideEr.entries, LLBC.Loan → LLBC.Loan := fun s _ ℓ =>
    if ℓ == ℓ_ghost then s.L₀ ℓ_new else s.L₀ ℓ
  have hL₀_new : ∀ s (hs : s ∈ absSideEr.entries), L₀_tr' s hs ℓ_ghost = s.L₀ ℓ_new := fun _ _ => by
    dsimp only [L₀_tr']; simp
  have hL₀_ne : ∀ s (hs : s ∈ absSideEr.entries) ℓ, ℓ ≠ ℓ_ghost → L₀_tr' s hs ℓ = s.L₀ ℓ :=
    fun _ _ ℓ hne => by dsimp only [L₀_tr']; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  have habsEr_root : ∀ s ∈ absSideEr.entries, s.ℓ_root ≠ ℓ_ghost := fun s hs =>
    hnot_absSide_root s (List.mem_filter.mp hs).1
  have habsEr_snap : ∀ s ∈ absSideEr.entries, s.snap.containsLoan ℓ_ghost = false := fun s hs =>
    hnot_absSide_snap s (List.mem_filter.mp hs).1
  have habsEr_sb : ∀ s ∈ absSideEr.entries, ∀ σ entry, s.snap.containsSymB σ = true →
      s.Γ_symB₀.get? σ = some entry → entry.valSym.containsLoan ℓ_ghost = false ∧ entry.inner.containsLoan ℓ_ghost = false := fun s hs =>
    hnot_absSide_sb s (List.mem_filter.mp hs).1
  let absShrSide' := absSideEr.retargetRoot ℓ_ghost ℓ_new L₀_tr' hL₀_new hL₀_ne habsEr_root habsEr_snap habsEr_sb
  let slotResWit' : Option (CharonSlotResWit sc.env sc.ctx sc.bridge L' γt wit.slotRes) :=
    match hsrw : wit.slotResWit with
    | some w => some (w.evacLoan ℓ_ghost ℓ_new hL'_ghost hL'_ne (hnot_srw w hsrw))
    | none => none
  have hsrw'_no_new : ∀ w', slotResWit' = some w' → ∀ ℓ ty_mr pt, w'.loanResKind ℓ ≠ .nestedShell ℓ_new ty_mr pt := by
    intro w' hw'; dsimp only [slotResWit'] at hw'
    split at hw'
    · rename_i w hsrw; injection hw' with hw'; subst hw'
      exact w.evacLoan_no_nestedShell_new ℓ_ghost ℓ_new hne_gn hL'_ghost hL'_ne (hnot_srw w hsrw)
    · cases hw'
  iintro Hbody
  unfold CharonStateInterpBody
  icases Hbody with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  obtain ⟨dynStatRes', hDynTrans⟩ := wit.dynStatRes.transport_congr
    (fun _ _ h _ => h) (fun p e hm => hL'_ne p.1 (hnot_dyn ⟨p, e⟩ hm))
    (fun p e hm => by rw [hL'_ne p.1 (hnot_dyn ⟨p, e⟩ hm)]; exact e.hpin)
    (fun _ e _ => e.hstat) wit.dynStatRes.statUniq
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ Γ_symB' wit.S L' env_exec wit.vals_symB wit.extShrLoans := by
    have hext_g := os_extShrLoans_none_of_loanFresh hwf wit.extShrLoansSub hfresh_g
    have hext_n := os_extShrLoans_none_of_loanFresh hwf wit.extShrLoansSub hfresh
    have h0 := SymEnvCoherence_substLoan hcoh ℓ_ghost ℓ_new hwf.partialWF.uniqueLoanDefs hfresh_g
      hL'_ghost hL'_ne hfresh.getStaticLoan?_eq_none
      (fun σ e hc hg => ⟨hfr_sb_sr σ e hc hg, hfr_in_all_sr σ e (Or.inl hc) hg⟩) hext_g hext_n
    rwa [hΩ_eq] at h0
  have hhole_all : ∀ (sh : SymHole) (v : SymVal), sh.read? Ω = some v →
      ∀ ℓ, v.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun sh v hr ℓ hv =>
    Classical.byContradiction fun hnot => by
      have hfr : Ω.LoanFresh ℓ := fun hc => hnot ((mem_allLoans_iff_containsLoan Ω ℓ).mpr hc)
      have h0 := osib_hole_read?_fresh hfr hr
      rw [hv] at h0; cases h0
  have hroot_allLoans : ∀ ℓ, IsExtPhysicalRootLoan sc.ext Ω sc.sglob ℓ → ℓ ∈ Ω.allLoans := fun ℓ hr => by
    rcases hr with ⟨sh, sn, hr⟩ | hst | ⟨sh, ty, hr⟩ | ⟨_, hbm⟩
    · exact hhole_all sh (.loanShr ℓ sn) hr ℓ (by simp [SymVal.containsLoan])
    · exact (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inl hst)))
    · exact hhole_all sh (.loanMut ℓ ty) hr ℓ (by simp [SymVal.containsLoan])
    · rw [mem_allLoans_iff_containsLoan]
      rcases hbm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ha⟩
      · exact Or.inl ⟨x, v, hx, SymVal.containsLoan_of_containsBorrowMut hv⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, SymVal.containsLoan_of_containsBorrowMut hv⟩)
      · obtain ⟨e, he, hc⟩ := List.any_eq_true.mp ha
        exact Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, os_absEntry_containsLoan_of_borrowMut hc⟩⟩))
  have hns_allLoans : ∀ ℓ, (SymHoleHostedLoanShr Ω ℓ ∨ SymHoleHostedLoanMut Ω ℓ ∨ ExtMutInState sc.ext Ω ℓ) →
      ℓ ∈ Ω.allLoans := fun ℓ hns => hroot_allLoans ℓ (by
    rcases hns with h1 | h2 | h3 ; { exact Or.inl h1 }; { exact Or.inr (Or.inr (Or.inl h2)) }; { exact Or.inr (Or.inr (Or.inr h3)) })
  have hinj' : ExtRootLoanMapInj sc.ext Ω sc.sglob L' :=
    { staticId := fun e he ty h => by
        rw [hL'_ne e.staticLoan (hnot_sglob e he)]; exact hinj.staticId e he ty h
      rootInj := fun ℓ₁ ℓ₂ h1 h2 heq => by
        rw [hL'_Ω ℓ₁ (hroot_allLoans ℓ₁ h1), hL'_Ω ℓ₂ (hroot_allLoans ℓ₂ h2)] at heq
        exact hinj.rootInj ℓ₁ ℓ₂ h1 h2 heq
      nonStaticDisj := fun ℓ hns e he => by
        rw [hL'_Ω ℓ (hns_allLoans ℓ hns)]; exact hinj.nonStaticDisj ℓ hns e he
      symAbsPhysDisj := fun ℓ₁ ℓ₂ h1 ⟨A, hA, sn, hs⟩ => by
        have hl1 : ℓ₁ ∈ Ω.allLoans := hroot_allLoans ℓ₁ (Or.inl h1)
        have hl2 : ℓ₂ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ₂).mpr
          (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ₂ sn, hs, by simp [AbsProjEntry.containsLoan]⟩⟩)))
        rw [hL'_Ω ℓ₁ hl1, hL'_Ω ℓ₂ hl2]
        exact hinj.symAbsPhysDisj ℓ₁ ℓ₂ h1 ⟨A, hA, sn, hs⟩ }
  have hpin_all' : AllShrRefLoansPinned Ω Γ_symB' wit.S L' (ledger'.entries.map (·.snap)) wit.complSyms := by
    refine ⟨fun x v hx ℓ hlr => ?_, fun u v hu ℓ hlr => ?_, fun A hA e he ℓ hlr => ?_, fun σ e hc hg => ?_, fun sn hsn ℓ hlr => ?_⟩
    · have hl : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, v, hx,
        hlr.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes⟩)
      rw [hL'_Ω ℓ hl]; exact hpin_all.1 x v hx ℓ hlr
    · have hl : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu,
        hlr.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes⟩))
      rw [hL'_Ω ℓ hl]; exact hpin_all.2.1 u v hu ℓ hlr
    · have hl : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA,
        List.any_eq_true.mpr ⟨e, he, hlr.elim os_absEntry_containsLoan_of_loanShr os_absEntry_containsLoan_of_borrowShrRes⟩⟩)))
      rw [hL'_Ω ℓ hl]; exact hpin_all.2.2.1 A hA e he ℓ hlr
    · rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg
      rcases hg with ⟨e₀, hg₀, rfl⟩
      have h0 := hpin_all.2.2.2.1 σ e₀ hc hg₀
      have hfg₀ := hfr_sb_g σ e₀ hg₀
      refine ⟨fun ℓ hb => ?_, fun ℓ hlr => ?_⟩
      · obtain ⟨ℓ₀, hb₀, rfl⟩ := os_evac_substLoan_containsBorrowShrRes_rev ℓ_ghost ℓ_new ℓ e₀.valSym hb
        have hne₀ : ℓ₀ ≠ ℓ_ghost := fun heq => by
          subst heq; have hc0 := SymVal.containsLoan_of_containsBorrowShrRes hb₀; rw [hfg₀.1] at hc0; cases hc0
        rw [osib_substLoan_loan_eq hL'_ghost hL'_ne hne₀]; exact h0.1 ℓ₀ hb₀
      · dsimp only [SymBValEntry.substLoan] at hlr
        rcases hlr with h | h
        · rw [os_evac_inner_containsLoanShr_false] at h; cases h
        · obtain ⟨ℓ₀, h0', rfl⟩ := os_evac_inner_substLoan_containsBorrowShrRes_rev ℓ_ghost ℓ_new ℓ e₀.inner h
          have hne₀ : ℓ₀ ≠ ℓ_ghost := fun heq => by
            subst heq; have hc0 := SymBInnerSnap.containsLoan_of_containsBorrowShrRes h0'; rw [hfg₀.2] at hc0; cases hc0
          rw [osib_substLoan_loan_eq hL'_ghost hL'_ne hne₀]; exact h0.2 ℓ₀ (Or.inr h0')
    · rw [hsn_eq] at hsn
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hsn
      have hsn_g : e.snap.containsLoan ℓ_ghost = false := by
        obtain ⟨h, hr⟩ := e.hosted; have hfr := osib_hole_read?_fresh hfresh_g hr
        simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr; exact hfr.2
      have hne : ℓ ≠ ℓ_ghost := fun heq => by
        subst heq; have hc0 := hlr.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
        rw [hsn_g] at hc0; cases hc0
      rw [hL'_ne ℓ hne]; exact hpin_all.2.2.2.2 e.snap (List.mem_map_of_mem he) ℓ hlr
  have hhas_mut_all : ∀ ℓ ty, hasLoanMutAt Ω ℓ ty → ℓ ∈ Ω.allLoans := fun ℓ ty hm => by
    rw [mem_allLoans_iff_containsLoan]
    rcases hm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hs⟩
    · exact Or.inl ⟨x, v, hx, os_evac_symValHasLoanMutAt_containsLoan hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, os_evac_symValHasLoanMutAt_containsLoan hv⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, by
        rcases hs with rfl | ⟨_, _, rfl, hv⟩ | ⟨_, _, rfl, hv⟩
        · simp [AbsProjEntry.containsLoan]
        · simp [AbsProjEntry.containsLoan, os_evac_symValHasLoanMutAt_containsLoan hv]
        · simp [AbsProjEntry.containsLoan, os_evac_symValHasLoanMutAt_containsLoan hv]⟩⟩))
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes L' wit.U Ω :=
    ⟨fun ℓ e₁ e₂ len ⟨hℓ, ℓ_a, e_a, l_a, hm_a, hL⟩ hU =>
       huns.1 ℓ e₁ e₂ len ⟨hℓ, ℓ_a, e_a, l_a, hm_a, by rw [← hL'_Ω ℓ hℓ, ← hL'_Ω ℓ_a (hhas_mut_all _ _ hm_a)]; exact hL⟩
         (by rwa [← hL'_Ω ℓ hℓ]),
     fun ℓ_a e_a l_a hm hu B hB =>
       let h1 := huns.2.1 ℓ_a e_a l_a hm (by rwa [← hL'_Ω ℓ_a (hhas_mut_all _ _ hm)]) B hB
       ⟨fun ℓ' ty e_sl he hsl heq => h1.1 ℓ' ty e_sl he hsl (by
          have hl' : ℓ' ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ').mpr (Or.inr (Or.inr (Or.inr ⟨B, hB,
            List.any_eq_true.mpr ⟨.loanMut ℓ' ty, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
          rw [← hL'_Ω ℓ' hl', ← hL'_Ω ℓ_a (hhas_mut_all _ _ hm)]; exact heq),
        fun ℓ' v τ e_sl he hpt hsl heq => h1.2 ℓ' v τ e_sl he hpt hsl (by
          have hl' : ℓ' ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ').mpr (Or.inr (Or.inr (Or.inr ⟨B, hB,
            List.any_eq_true.mpr ⟨.borrowMut ℓ' v, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
          rw [← hL'_Ω ℓ' hl', ← hL'_Ω ℓ_a (hhas_mut_all _ _ hm)]; exact heq)⟩,
     fun ℓ e_a l_a n hm hU => huns.2.2.1 ℓ e_a l_a n hm (by rwa [← hL'_Ω ℓ (hhas_mut_all _ _ hm)]),
     fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ hm₁ hm₂ heq => huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ hm₁ hm₂
       (by rw [← hL'_Ω ℓ₁ (hhas_mut_all _ _ hm₁), ← hL'_Ω ℓ₂ (hhas_mut_all _ _ hm₂)]; exact heq)⟩
  have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wit.Γ Γ_symB' wit.vals_symB env_exec :=
    ⟨hsbLeaf.1, hsbLeaf.2.1, fun σ e' hσ hg' => by
      rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg'
      rcases hg' with ⟨e, hg, rfl⟩
      have h0 := hsbLeaf.2.2 σ e hσ hg
      refine ⟨fun s τ₀ hs => h0.1 s τ₀ (os_evac_substLoan_containsSymTy_rev ℓ_ghost ℓ_new s τ₀ e.valSym hs),
        fun s τ₀ hs => h0.2 s τ₀ (os_evac_inner_substLoan_ContainsPlainSymTy_rev ℓ_ghost ℓ_new s τ₀ e.inner hs)⟩⟩
  have hqret' : ∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := hled_entries e' he'; exact hqret e he
  have hlocSide' : localShrSide'.Covers ledger' (some bag'.addrPins) := by
    rw [hbag_addr]
    exact hlocSide.eraseRoot ℓ_new fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_entries e' he'
      have hne_n : e.ℓ_root ≠ ℓ_new := fun heq => by
        obtain ⟨h, hr⟩ := e.hosted; rw [heq] at hr; have := osib_hole_read?_fresh hfresh hr; simp [SymVal.containsLoan] at this
      exact ⟨hne_n, e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have habsSide' : absShrSide'.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some bag'.addrPins) := by
    have hcov_er : absSideEr.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some bag'.addrPins) := by
      rw [hbag_addr]
      exact AbsShrSidecar.Covers.of_addrPins (fun p hp => by
        simp only [List.mem_map] at hp; rcases hp with ⟨e, he, rfl⟩
        obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.lookup (List.mem_map_of_mem he)
        refine ⟨s, List.mem_filter.mpr ⟨hs, bne_iff_ne.mpr (by rw [s2]; exact habs_ne_n e he)⟩, s1, s2, s3, s4⟩)
        (fun s hs q hq => habsSide.2 s (List.mem_filter.mp hs).1 q hq)
    refine AbsShrSidecar.Covers.retargetRoot hcov_er ℓ_ghost ℓ_new L₀_tr' hL₀_new hL₀_ne
      habsEr_root habsEr_snap habsEr_sb fun p' hp' => ?_
    simp only [List.mem_map] at hp'; rcases hp' with ⟨e', he', rfl⟩
    obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_entries e' he'
    refine ⟨(e.aid, e.ℓ_root, e.ℓ_phys, e.pin), List.mem_map_of_mem he, h1, ?_, h3, h4⟩
    rw [h2, beq_false_of_ne (habs_ne_n e he)]; rfl
  have hlocSide'_no : ∀ s ∈ localShrSide'.entries, s.ℓ_root ≠ ℓ_new := fun s hs heq => by
    have hf := (List.mem_filter.mp hs).2; simp [heq] at hf
  have habsSide'_no : ∀ s ∈ absShrSide'.entries, s.ℓ_root ≠ ℓ_new ∧ s.snap.containsLoan ℓ_new = false ∧
      ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
        entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false := by
    intro s hs; dsimp only [absShrSide', AbsShrSidecar.retargetRoot] at hs
    rw [List.mem_map] at hs; rcases hs with ⟨⟨s₀, hs₀⟩, _, rfl⟩
    have hno₀ : s₀.ℓ_root ≠ ℓ_new := fun heq => by have hf := (List.mem_filter.mp hs₀).2; simp [heq] at hf
    refine ⟨by dsimp only [AbsShrSidecarEntry.substLoan]; rw [beq_false_of_ne hno₀]; exact hno₀,
      osis_substLoan_val_ne_of_ne hne_gn s₀.snap, fun σ entry _ hg => ?_⟩
    dsimp only [AbsShrSidecarEntry.substLoan] at hg
    rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg
    rcases hg with ⟨e₀, _, rfl⟩
    exact ⟨osis_substLoan_val_ne_of_ne hne_gn e₀.valSym, os_evac_inner_containsLoan_substLoan_ne hne_gn e₀.inner⟩
  have hled'_no : ∀ e ∈ ledger'.entries, e.snap.containsLoan ℓ_new = false ∧
      ∀ σ entry, e.snap.containsSymB σ = true → Γ_symB'.get? σ = some entry →
        entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false := by
    intro e' he'; obtain ⟨e, _, rfl⟩ := hled_entries e' he'
    refine ⟨?_, fun σ entry _ hg => hsb'_no_new σ entry hg⟩
    obtain ⟨h, hr⟩ := e.hosted; have hfr := osib_hole_read?_fresh hfresh hr
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr; exact hfr.2
  have hextPin' := hExtPin L' (fun ℓ hor => by
    rcases hor with hΩ | hex | ⟨x, hx, h1 | h2⟩
    · exact hL'_Ω ℓ hΩ
    · exact hL'_ne ℓ (hnot_ext ℓ hex)
    · exact hL'_ne ℓ (by subst h1; exact (hnot_extRet x hx).1.symm)
    · exact hL'_ne ℓ (by subst h2; exact (hnot_extRet x hx).2.symm)) hextPin
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  have hdag_repack : ([∗list] A ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
    iintro Hlist; unfold InterpAbsDag; isplitr
    · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩
    · iexact Hlist
  ihave hdag0 := hdag_repack $$ HdagL
  have hsr' : SlotResEraseCoherent sc.ctx wit.slotRes L' wit.U (· ∈ Ω.allLoans) :=
    ⟨hsr_d.1, fun ℓ e₁ e₂ len hact heq her hnb a₁ a₂ hU hlen hcast =>
      hsr_d.2 ℓ e₁ e₂ len hact heq her hnb a₁ a₂ (by rwa [← hL'_Ω ℓ hact]) hlen hcast⟩
  ihave Hdag' := InterpAbsDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB Γ_symB' wit.S wit.S
    (fun ℓ hℓ => (hL'_Ω ℓ hℓ).symm) hsr' (fun A hA ℓ τ hor _ => by
      have hl : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA,
        by rcases hor with hm | ⟨v, hm, _⟩ <;> exact List.any_eq_true.mpr ⟨_, hm, by simp [AbsProjEntry.containsLoan]⟩⟩)))
      rw [hL'_Ω ℓ hl]) $$ hdag0
  obtain ⟨hloc', han', hcomp'⟩ := os_evacFreshLoan_slots_and_comp sc γt γf fr Ω wit ℓ_ghost ℓ_new
    hL'_ghost hL'_ne hloc_fr han_fr hfr_sb_g hnot_drop
  let wit' : CharonStateWit sc γt Ω env_exec :=
    { wit with
      L := L', Γ_symB := Γ_symB', Γ_symB_free := Γ_symB_free'
      callShrBag := bag', callShrBagRetPinned := hbag'_ret, callShrBagParkedPinned := hbag'_park
      callShrSubpinsPinned := fun s' hs' => by
        obtain ⟨s, hs, he_half⟩ := hbag'_sub s' hs'
        have hg := (hsymBFree.2.2 s.σ).2 s hs rfl
        have hfg := hfr_sbf_g s.σ s.e_half hg.2
        have hpin_s := wit.callShrSubpinsPinned s hs
        refine ⟨fun ℓ' hb => ?_, fun ℓ' hlr => ?_⟩
        · rw [he_half] at hb; dsimp only [SymBValEntry.substLoan] at hb
          obtain ⟨ℓ₀, h0, rfl⟩ := os_evac_substLoan_containsBorrowShrRes_rev ℓ_ghost ℓ_new ℓ' s.e_half.valSym hb
          have hne₀ : ℓ₀ ≠ ℓ_ghost := fun heq => by
            subst heq; have hc0 := SymVal.containsLoan_of_containsBorrowShrRes h0; rw [hfg.1] at hc0; cases hc0
          rw [osib_substLoan_loan_eq hL'_ghost hL'_ne hne₀]; exact hpin_s.1 ℓ₀ h0
        · rw [he_half] at hlr; dsimp only [SymBValEntry.substLoan] at hlr
          rcases hlr with h | h
          · rw [os_evac_inner_containsLoanShr_false] at h; cases h
          · obtain ⟨ℓ₀, h0', rfl⟩ := os_evac_inner_substLoan_containsBorrowShrRes_rev ℓ_ghost ℓ_new ℓ' s.e_half.inner h
            have hne₀ : ℓ₀ ≠ ℓ_ghost := fun heq => by
              subst heq; have hc0 := SymBInnerSnap.containsLoan_of_containsBorrowShrRes h0'; rw [hfg.2] at hc0; cases hc0
            rw [osib_substLoan_loan_eq hL'_ghost hL'_ne hne₀]; exact hpin_s.2 ℓ₀ (Or.inr h0')
      ledger := ledger', absLedger := absLedger'
      statRes := statRes', dynStatRes := dynStatRes'
      localShrSide := localShrSide', absShrSide := absShrSide'
      slotResWit := slotResWit' }
  have hp6' : CharonPass6Coh sc γt Ω env_exec wit' :=
    { slotResWitSome := by
        dsimp only [wit', slotResWit']; split
        · rfl
        · rename_i h; have := hp6.slotResWitSome; simp [h] at this
      ledgerPolyCompat := fun e' he' => by obtain ⟨e, he, rfl⟩ := hled_entries e' he'; exact hp6.ledgerPolyCompat e he
      absShrAligned := fun A hA ℓ snap hsn s hs hsr => by
        dsimp only [wit', absShrSide', AbsShrSidecar.retargetRoot] at hs
        rw [List.mem_map] at hs; rcases hs with ⟨⟨s₀, hs₀⟩, _, rfl⟩
        have hs₀_mem := (List.mem_filter.mp hs₀).1
        have hs₀_ne_n : s₀.ℓ_root ≠ ℓ_new := bne_iff_ne.mp (List.mem_filter.mp hs₀).2
        dsimp only [wit', AbsShrSidecarEntry.substLoan] at hsr ⊢
        simp only [beq_false_of_ne hs₀_ne_n, Bool.false_eq_true, ↓reduceIte] at hsr
        obtain ⟨h1, hno_sb, htop⟩ := hp6.absShrAligned A hA ℓ snap hsn s₀ hs₀_mem hsr
        have hfr_sn_n : snap.containsLoan ℓ_new = false := Bool.eq_false_iff.mpr fun hc =>
          hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ snap, hsn, by simp [AbsProjEntry.containsLoan, hc]⟩⟩)))
        have hfr_sn_g : snap.containsLoan ℓ_ghost = false := Bool.eq_false_iff.mpr fun hc =>
          hfresh_g (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ snap, hsn, by simp [AbsProjEntry.containsLoan, hc]⟩⟩)))
        refine ⟨(congrArg (SymVal.substLoan ℓ_ghost ℓ_new) h1).trans (osib_substLoan_eq_self ℓ_ghost ℓ_new snap hfr_sn_g hfr_sn_n), hno_sb, fun ht => ?_⟩
        obtain ⟨c1, c2, c3, c4, c5, _, c7⟩ := htop ht
        refine ⟨c1, c2, c3, fun ℓ₀ hl₀ => ?_, c5, fun σ hσ => absurd hσ (by rw [os_evac_containsSymB_false_of_hasNoSymB snap hno_sb σ]; decide), fun ℓ₀ hlr₀ => ?_⟩
        · have hne₀ : ℓ₀ ≠ ℓ_ghost := fun heq => by subst heq; rw [hfr_sn_g] at hl₀; cases hl₀
          rw [hL'_ne ℓ₀ hne₀, hL₀_ne s₀ hs₀ ℓ₀ hne₀]; exact c4 ℓ₀ hl₀
        · have hl₀ := hlr₀.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
          have hne₀ : ℓ₀ ≠ ℓ_ghost := fun heq => by subst heq; rw [hfr_sn_g] at hl₀; cases hl₀
          rw [hL'_ne ℓ₀ hne₀, hL₀_ne s₀ hs₀ ℓ₀ hne₀]; exact c7 ℓ₀ hlr₀
      endableFlatMut := hp6.endableFlatMut
      opaqueBagCoh := hp6.opaqueBagCoh }
  iexists wit'
  isplitr
  · ipureintro; exact ⟨hL'_Ω, fun ℓ hℓ => hL'_ne ℓ (hnot_ext ℓ hℓ),
      fun x hx => ⟨hL'_ne x.1 (hnot_extRet x hx).1.symm, hL'_ne x.2.1 (hnot_extRet x hx).2.symm⟩,
      hsb'_no_new, hled'_no, hlocSide'_no, habsSide'_no, hsbf'_no_new, hbag'_no.1, hbag'_no.2,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsrw'_no_new⟩
  isplitr; { ipureintro; exact hwf }
  isplitr; { ipureintro; exact hcoh' }
  isplitr; { ipureintro; exact hinj' }
  isplitr; { ipureintro; exact ⟨hwire, hpin_all', huns', hsbLeaf', hqret', hlocSide', habsSide',
    hbag_sb wit.Γ_symB wit.Γ_symB_free hsymBFree, hbag_fa Ω wit.F_abs wit.F_abs_free hfresh hfresh_g hfAbsFree, hp6', hextPin'⟩ }
  isplitr; { iexact Hsglob }
  isplitl [Hloc]; { iapply hloc'; iexact Hloc }
  isplitl [Han]; { iapply han'; iexact Han }
  isplitl [Hpoly]; { iexact Hpoly }
  isplitl [HanonMut]
  · iapply (os_anonMutPayloads_congr_L sc.env sc.ctx sc.bridge γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon
      (fun ℓ hℓ => (hL'_Ω ℓ hℓ).symm))
    iexact HanonMut
  isplitr; { iexact Hbdp }
  isplitl [Hdag']
  · irevert Hdag'; unfold InterpAbsDag; iintro ⟨%hh, Hl⟩; isplitr; { ipureintro; exact hh }; iexact Hl
  isplitl [HshrDag]
  · iapply (os_interpAbsShrDagEager_evacFreshLoan sc.env wit.Γ wit.Γ_symB_free wit.S γt
      wit.shrReqs wit.F_abs_free Ω ℓ_ghost ℓ_new hfresh_g hfresh hL'_ghost hL'_ne hfr_sbf_g)
    iexact HshrDag
  isplitl [Hbag]; { iapply hBagTrans; iexact Hbag }
  isplitl [Hled]; { iapply hLedTrans; iexact Hled }
  isplitl [HabsLed]; { iapply hAbsTrans; iexact HabsLed }
  isplitl [Hstat]; { unfold StaticShrLoanReserve.inv; dsimp only [wit', statRes']; iexact Hstat }
  isplitl [Hdyn]; { iapply hDynTrans; iexact Hdyn }
  isplitl [Hcomp]; { iapply hcomp'; iexact Hcomp }
  isplitr; { iexact Hlb }; iapply (CharonExtRetInv_congr fun r hr _ => hbag_rel r hr); iexact Hret
theorem CharonStateInterpBody_evacuateFreshLoan (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) {ℓ_new : LLBC.Loan} (hfresh : Ω.LoanFresh ℓ_new) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω env_exec,
        ⌜(∀ ℓ ∈ Ω.allLoans, wit'.L ℓ = wit.L ℓ) ∧
          (∀ ℓ ∈ sc.ext.mutLoans ++ sc.ext.shrLoans, wit'.L ℓ = wit.L ℓ) ∧
          (∀ x ∈ wit.extShrRetired, wit'.L x.1 = wit.L x.1 ∧ wit'.L x.2.1 = wit.L x.2.1) ∧
          (∀ σ e, wit'.Γ_symB.get? σ = some e →
            e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) ∧
          (∀ e ∈ wit'.ledger.entries, e.snap.containsLoan ℓ_new = false ∧
            ∀ σ entry, e.snap.containsSymB σ = true → wit'.Γ_symB.get? σ = some entry →
              entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false) ∧
          (∀ s ∈ wit'.localShrSide.entries, s.ℓ_root ≠ ℓ_new) ∧
          (∀ s ∈ wit'.absShrSide.entries, s.ℓ_root ≠ ℓ_new ∧ s.snap.containsLoan ℓ_new = false ∧
            ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
              entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false) ∧
          (∀ σ e, wit'.Γ_symB_free.get? σ = some e →
            e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) ∧
          (∀ w ∈ wit'.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_new) ∧
              (∀ p ∈ w.retCollected, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_new)) ∧
            (∀ r ∈ wit'.callShrBag.relays, r.ℓ_root ≠ ℓ_new) ∧
          wit'.Γ = wit.Γ ∧ wit'.vals_symB = wit.vals_symB ∧ wit'.S = wit.S ∧
          wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧ wit'.F_loc = wit.F_loc ∧
          wit'.F_anon = wit.F_anon ∧ wit'.F_abs = wit.F_abs ∧ wit'.F_abs_free = wit.F_abs_free ∧
          wit'.complSyms = wit.complSyms ∧ wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
          wit'.slotRes = wit.slotRes ∧ wit'.U = wit.U ∧ wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧
          wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧ wit'.extShrRetired = wit.extShrRetired ∧
          wit'.placePin = wit.placePin ∧ wit'.extShrLoans = wit.extShrLoans ∧
          (∀ w', wit'.slotResWit = some w' → ∀ ℓ ty_mr pt, w'.loanResKind ℓ ≠ .nestedShell ℓ_new ty_mr pt)⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' :=
  CharonStateInterpBody_evacuateFreshLoan_withExtPin sc γt γf fr Ω env_exec wit hfresh
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ h => h)
theorem CharonStateInterp_evacuateFreshLoan (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {ℓ_new : LLBC.Loan} (hfresh : Ω.LoanFresh ℓ_new)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hExtPin : ∀ (wit : CharonStateWit sc γt Ω env_exec) (L' : LLBC.Loan → LLBC.Loan),
      (∀ ℓ, (ℓ ∈ Ω.allLoans ∨ ℓ ∈ sc.ext.mutLoans ++ sc.ext.shrLoans ∨
          (∃ x ∈ wit.extShrRetired, ℓ = x.1 ∨ ℓ = x.2.1)) → L' ℓ = wit.L ℓ) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω L' wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω env_exec,
        ⌜∀ σ e, wit'.Γ_symB.get? σ = some e → e.valSym.containsLoan ℓ_new = false⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' extPin := by
  refine CharonStateInterp_elim fun wit => ?_
  refine (CharonStateInterpBody_evacuateFreshLoan_withExtPin sc γt γf fr Ω env_exec wit hfresh
    extPin (hExtPin wit)).trans ?_
  iintro ⟨%wit', %hm, Hb⟩
  iexists wit'; isplitr; { ipureintro; exact fun σ e hg => (hm.2.2.2.1 σ e hg).1 }
  iexact Hb
end EvacAPI
end Aeneas.IrisWP
