/-
  Wave-3B Soundness Target-Replacement & Bridge Helpers for ADT / Tuple / Box Expansions
  (`Aeneas.IrisWP.ReorgSoundExpandAdtTarget`, Milestone `M49a`).

  Splits Section 4a out of `ReorgSoundExpandAdt`:
  - `CharonStateInterpBody_evacuateAndClearSymBList`
  - `symExpand_replaceWithVal?_pure` & `valFracSums_plug_congr`
  - `ExpandSymBEnvCoherent`, `SymBExpandEntryReady`, & `ownValLoanFrac_plain_align`
  - `projSlotTyCoherent_replaceTarget` & `CharonStateInterpBody_replaceTarget`
  - `symEnvCoherence_replaceTarget`, `ExpandSymAdtProp`, `ExpandSymBAdtProp`, & `ReorgExpandAdtReady`
-/
import Proofs.Aeneas.IrisWP.ReorgSoundExpandAdtCore
import Proofs.Aeneas.IrisWP.OwnValReorgAux

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section ReorgSoundExpandAdtTargetSec

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Pointee-type preservation predicate for `.absHole aid idx C` rewrites (`expandSymStruct`, `expandSymBStruct`). -/
def AbsTargetPointeePreserved (Ω : SymState) (t : SymLoanTarget) (w : SymVal) : Prop :=
  ∀ aid idx C, t = .absHole aid idx C → ∀ A, Ω.findAbs? aid = some A →
    ∀ ℓ v, A.entries[idx]? = some (.borrowMut ℓ v) →
      ∃ v', C.plug w = .borrowMut ℓ v' ∧ v'.absBorrowMutPointeeTy? = v.absBorrowMutPointeeTy?

theorem AbsTargetPointeePreserved.of_symHole (Ω : SymState) (h : SymHole) (w : SymVal) :
    AbsTargetPointeePreserved Ω (.symHole h) w := fun _ _ _ he => by cases he

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem val_containsSym_of_containsSymB {s : SymId} (v : SymVal) (h : v.containsSymB s = true) :
    v.containsSym s = true := by
  induction v using SymVal.ind with
  | symB _ _ => simpa [SymVal.containsSymB, SymVal.containsSym] using h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymVal.containsSymB, SymVal.containsSym] using ih (by simpa [SymVal.containsSymB] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩; simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, ih f hf hcf⟩
  | _ => simp [SymVal.containsSymB] at h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem findAbs?_id {Ω : SymState} {aid : AbsId} {A : RegionAbs} (h : Ω.findAbs? aid = some A) :
    aid = A.id := by unfold SymState.findAbs? at h; exact (beq_iff_eq.mp (List.find?_some h)).symm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldl_erase_get? (Γ : SymBValEnv) :
    ∀ (xs : List SymId) (x : SymId), (xs.foldl SymBValEnv.erase Γ).get? x = if x ∈ xs then none else Γ.get? x
  | [], _ => rfl
  | s :: xs, x => by
    rw [List.foldl_cons, foldl_erase_get? (Γ.erase s) xs x]
    by_cases hm : x ∈ xs
    · simp [hm]
    · by_cases hxs : x = s
      · subst hxs; simp [hm, SymBValEnv.get?, SymBValEnv.erase]
      · simp only [hm, List.mem_cons, false_or, hxs, ↓reduceIte, SymBValEnv.get?, SymBValEnv.erase, Std.ExtTreeMap.getElem?_erase]
        split
        · rename_i h; exact absurd (Std.LawfulEqCmp.eq_of_compare h).symm hxs
        · rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
mutual
  theorem valSymBShrFracSum_congr_symB (ownsSnap : LLBC.Loan → Bool)
      {Γ₁ Γ₂ : SymBValEnv} (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
      ∀ v : SymVal, (∀ s, v.containsSymB s = true → Γ₁.get? s = Γ₂.get? s) →
        valSymBShrFracSum ownsSnap Γ₁ L ℓ_phys v = valSymBShrFracSum ownsSnap Γ₂ L ℓ_phys v
    | .symB s _, h => by rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only; rw [h s (by simp [SymVal.containsSymB])]
    | .loanShr _ snap, h => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
      split
      · rfl
      · exact valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys snap fun s hs => h s (by simp [SymVal.containsSymB, hs])
    | .box inner, h | .borrowMut _ inner, h => by rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys inner fun s hs => h s (by simp [SymVal.containsSymB, hs])
    | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact valSymBShrFracSumList_congr_symB ownsSnap L ℓ_phys fs fun f hf s hs => h s (by
        simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, hs⟩)
    | .bot _, _ | .loanMut _ _, _ | .ignored _, _ | .sym _ _, _ | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _ | .borrowFake _, _ => by
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
  termination_by v _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem valSymBShrFracSumList_congr_symB (ownsSnap : LLBC.Loan → Bool)
      {Γ₁ Γ₂ : SymBValEnv} (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
      ∀ fs : List SymVal, (∀ f ∈ fs, ∀ s, f.containsSymB s = true → Γ₁.get? s = Γ₂.get? s) →
        valSymBShrFracSumList ownsSnap Γ₁ L ℓ_phys fs = valSymBShrFracSumList ownsSnap Γ₂ L ℓ_phys fs
    | [], _ => by simp [valSymBShrFracSumList.eq_def]
    | f :: fs, h => by
      rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only
      rw [valSymBShrFracSum_congr_symB ownsSnap L ℓ_phys f (h f (.head _)), valSymBShrFracSumList_congr_symB ownsSnap L ℓ_phys fs fun g hg => h g (.tail _ hg)]
  termination_by fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- Simultaneous multi-symbol evacuation of `σs` from `wit.complSyms` + `wit.Γ_symB` clearing when `σs` is absent from snapshots. -/
theorem CharonStateInterpBody_evacuateAndClearSymBList
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {σs : List SymId} (hfresh : ∀ s ∈ σs, Ω.SymFresh s)
    (hsnap_noB : ∀ e ∈ wit.ledger.entries, ∀ s ∈ σs, e.snap.containsSymB s = false) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω env_exec,
        ⌜(∀ s ∈ σs, s ∉ wit'.complSyms ∧ wit'.Γ_symB.get? s = none) ∧
          (∀ s ∈ Ω.allSyms, wit'.Γ_symB.get? s = wit.Γ_symB.get? s) ∧
          wit'.ledger.entries.map (·.snap) = wit.ledger.entries.map (·.snap) ∧
          (∀ s₀ e₀, (Ω.containsSymB s₀ ∨ s₀ ∈ wit'.complSyms) → wit'.Γ_symB.get? s₀ = some e₀ →
            ∃ s₁, (Ω.containsSymB s₁ ∨ s₁ ∈ wit.complSyms) ∧ wit.Γ_symB.get? s₁ = some e₀) ∧
          wit'.L = wit.L ∧ wit'.Γ = wit.Γ ∧ wit'.S = wit.S ∧ wit'.anonTy? = wit.anonTy? ∧
          wit'.F_loc = wit.F_loc ∧ wit'.F_anon = wit.F_anon ∧ wit'.F_abs = wit.F_abs ∧
          wit'.ectx = wit.ectx ∧ wit'.edges = wit.edges ∧ wit'.U = wit.U ∧
          wit'.slotRes = wit.slotRes ∧ wit'.shrReqs = wit.shrReqs ∧ wit'.loanTy? = wit.loanTy? ∧
          wit'.extShrRetired = wit.extShrRetired⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit' := by
  let gKeys := wit.Γ_symB.map.toList.map Prod.fst; let snapSyms := wit.ledger.entries.flatMap fun e => symBsInVal e.snap
  let allUsed := Ω.allSyms ++ wit.complSyms ++ gKeys ++ snapSyms ++ σs; let σ_base : SymId := listMaxNat allUsed + 1
  have hlt : ∀ x ∈ allUsed, x < σ_base := fun x hx => Nat.lt_of_not_le fun h => not_mem_of_listMaxNat_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h) hx
  let complSyms' := wit.complSyms.map fun s => if s ∈ σs then σ_base + s else s
  let Γ_symB_ins := σs.foldl (fun acc s => match wit.Γ_symB.get? s with | some e => acc.insert (σ_base + s) e | none => acc) wit.Γ_symB
  let Γ_symB' := σs.foldl SymBValEnv.erase Γ_symB_ins
  have hnot_σs : ∀ s ∈ σs, s ∉ complSyms' ∧ Γ_symB'.get? s = none := fun s hs => by
    refine ⟨fun hc => ?_, by rw [foldl_erase_get? Γ_symB_ins σs s]; simp [hs]⟩
    obtain ⟨s₀, hmem₀, heq⟩ := List.mem_map.mp hc
    split at heq
    · have hlt0 := hlt s₀ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmem₀))))
      exact absurd heq (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hlt s (List.mem_append_right _ hs)) (Nat.le_add_right _ _)) (Nat.le_refl _)))
    · rename_i hno; exact hno (heq ▸ hs)
  have hΓ_lt : ∀ x, x < σ_base → x ∉ σs → Γ_symB'.get? x = wit.Γ_symB.get? x := fun x hlt_x hxns => by
    rw [foldl_erase_get? Γ_symB_ins σs x, ite_eq_right (fun h => absurd h hxns)]
    suffices h : ∀ (xs : List SymId) (acc : SymBValEnv), acc.get? x = wit.Γ_symB.get? x →
        (xs.foldl (fun a s => match wit.Γ_symB.get? s with | some e => a.insert (σ_base + s) e | none => a) acc).get? x = wit.Γ_symB.get? x from h σs wit.Γ_symB rfl
    intro xs acc ha; induction xs generalizing acc with | nil => exact ha | cons s xs ih =>
      rw [List.foldl_cons]; apply ih; cases wit.Γ_symB.get? s with | none => exact ha | some e =>
        have hne : x ≠ σ_base + s := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt_x (Nat.le_add_right _ _))
        exact (SymBValEnv.get?_insert_ne acc hne e).trans ha
  have hΓ_comp : ∀ s ∈ wit.complSyms, Γ_symB'.get? (if s ∈ σs then σ_base + s else s) = wit.Γ_symB.get? s := fun s hs => by
    by_cases hmem : s ∈ σs
    · have hif : (if s ∈ σs then σ_base + s else s) = σ_base + s := ite_eq_left.mpr fun _ => rfl
      rw [hif, foldl_erase_get? Γ_symB_ins σs (σ_base + s),
        ite_eq_right (fun hm => absurd (hlt _ (List.mem_append_right _ hm)) (Nat.not_lt_of_le (Nat.le_add_right _ _)))]
      have hnone0 : wit.Γ_symB.get? (σ_base + s) = none := by
        cases hg : wit.Γ_symB.get? (σ_base + s) with
        | none => rfl
        | some e =>
          have hlt_g := hlt _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨(σ_base + s, e), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hg, rfl⟩))))
          exact absurd hlt_g (Nat.not_lt_of_le (Nat.le_add_right _ _))
      suffices hs' : ∀ (xs : List SymId) (acc : SymBValEnv), s ∈ xs →
          (xs.foldl (fun a u => match wit.Γ_symB.get? u with | some e => a.insert (σ_base + u) e | none => a) acc).get? (σ_base + s) =
            match wit.Γ_symB.get? s with | some e => some e | none => acc.get? (σ_base + s) by
        have h1 := hs' σs wit.Γ_symB hmem; cases hg : wit.Γ_symB.get? s <;> simpa [hg, hnone0] using h1
      intro xs; induction xs with | nil => intro _ hc; cases hc | cons u xs ih =>
        intro acc hsm; rw [List.foldl_cons]; by_cases htl : s ∈ xs
        · have h1 := ih (match wit.Γ_symB.get? u with | some e => acc.insert (σ_base + u) e | none => acc) htl
          by_cases hsu : s = u
          · subst hsu; cases hg : wit.Γ_symB.get? s <;> simp_all [SymBValEnv.get?_insert_self]
          · cases wit.Γ_symB.get? u <;> simp_all [SymBValEnv.get?_insert_ne _ (by omega : σ_base + s ≠ σ_base + u)]
        · have hsu : s = u := (List.mem_cons.mp hsm).resolve_right htl; subst hsu
          have hpres : ∀ (ys : List SymId) (a₀ : SymBValEnv), s ∉ ys →
              (ys.foldl (fun a v => match wit.Γ_symB.get? v with | some e => a.insert (σ_base + v) e | none => a) a₀).get? (σ_base + s) = a₀.get? (σ_base + s) := by
            intro ys; induction ys with | nil => intros; rfl | cons v ys ihy =>
              intro a₀ hny; rw [List.foldl_cons, ihy _ fun hm => hny (.tail _ hm)]
              cases wit.Γ_symB.get? v with
              | none => rfl
              | some _ => exact SymBValEnv.get?_insert_ne _ (fun h => hny (by have : s = v := Nat.add_left_cancel h; subst this; exact .head _)) _
          rw [hpres xs _ htl]; cases wit.Γ_symB.get? s <;> simp [SymBValEnv.get?_insert_self]
    · rw [ite_eq_right (fun h => absurd h hmem)]
      exact hΓ_lt s (hlt s (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs))))) hmem
  have hΓ_active : ∀ s ∈ Ω.allSyms, Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs =>
    hΓ_lt s (hlt s (by simp [allUsed, hs])) (fun hm => hfresh s hm ((mem_allSyms_iff_containsSym Ω s).mp hs))
  have hcomp_sum : ∀ L' ℓ_p, complSymsShrFracSum sc.env.krate Γ_symB' L' ℓ_p complSyms' = complSymsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p wit.complSyms := fun L' ℓ_p => by
    unfold complSymsShrFracSum; rw [List.map_map]; congr 1; exact List.map_congr_left fun s hs => by dsimp only [Function.comp_def]; rw [hΓ_comp s hs]
  have hsymB_eq : ∀ o L' ℓ_p, (∀ x v, Ω.getLocal? x = some (.live v) → valSymBShrFracSum o Γ_symB' L' ℓ_p v = valSymBShrFracSum o wit.Γ_symB L' ℓ_p v) ∧
      (∀ u v, Ω.getAnon? u = some v → valSymBShrFracSum o Γ_symB' L' ℓ_p v = valSymBShrFracSum o wit.Γ_symB L' ℓ_p v) ∧
      (∀ A ∈ Ω.abs, absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p A.entries = absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p A.entries ∧
        absEntriesSymBShrFracSum o Γ_symB' L' A.entries (wit.F_abs A.id) ℓ_p = absEntriesSymBShrFracSum o wit.Γ_symB L' A.entries (wit.F_abs A.id) ℓ_p) := fun o L' ℓ_p => by
    refine ⟨fun x v hx => valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => hΓ_active s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB v hs⟩)),
      fun u v hu => valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => hΓ_active s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB v hs⟩))),
      fun A hA => ⟨by unfold absProjBorrowsShrFracSum; congr 1; apply List.map_congr_left; intro e he; cases e with
        | projBorrows s _ R => dsimp only; rw [hΓ_active s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, .projBorrows s _ R, he, by simp [ovsAbsEntryContainsSymB]⟩)))] | _ => rfl, ?_⟩⟩
    clear hnot_σs hΓ_lt hΓ_comp; suffices hs : ∀ es fs, (∀ e ∈ es, e ∈ A.entries) → absEntriesSymBShrFracSum o Γ_symB' L' es fs ℓ_p = absEntriesSymBShrFracSum o wit.Γ_symB L' es fs ℓ_p from hs A.entries (wit.F_abs A.id) (fun _ h => h)
    intro es; induction es with | nil => intros; rfl | cons e es ih =>
      intro fs hsub; cases fs with | nil => rfl | cons f fs =>
        rw [absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_cons, ih fs fun g hg => hsub g (.tail _ hg)]; congr 1
        cases e with
        | borrowMut _ v => cases f with
          | none | shr _ => cases v <;> rfl
          | sub _ =>
            cases v <;> try rfl
            all_goals exact valSymBShrFracSum_congr_symB o L' ℓ_p _ fun s hs =>
              hΓ_active s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, .borrowMut _ _, hsub _ (.head _), by simpa [ovsAbsEntryContainsSymB] using hs⟩)))
        | loanShr _ snap =>
          cases f with
          | none | shr _ => rfl
          | sub _ =>
            dsimp only [absEntrySymBShrFracVal]
            split
            · rfl
            · exact valSymBShrFracSum_congr_symB o L' ℓ_p snap fun s hs =>
                hΓ_active s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, .loanShr _ snap, hsub _ (.head _), by simpa [ovsAbsEntryContainsSymB] using hs⟩)))
        | _ => cases f <;> rfl
  have hsum_eq : ∀ o L' ℓ_p, stateShrFracSumPhys o sc.env.krate Ω Γ_symB' L' wit.F_loc wit.F_anon wit.F_abs ℓ_p complSyms' =
      stateShrFracSumPhys o sc.env.krate Ω wit.Γ_symB L' wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := fun o L' ℓ_p => by
    have hsb := hsymB_eq o L' ℓ_p; unfold stateShrFracSumPhys; rw [hcomp_sum L' ℓ_p]; congr 1; congr 1; congr 1
    · exact os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, sl⟩ hm => by cases sl with | dead _ => rfl | live v => dsimp only; rw [hsb.1 x v ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm)]
    · exact os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => by dsimp only; rw [hsb.2.1 u v ((Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm)]
    · exact os_rat_sum_eq Ω.abs _ _ fun A hA => by dsimp only; rw [(hsb.2.2 A hA).1, (hsb.2.2 A hA).2]
  have hphys_eq := fun ℓ_p => hsum_eq wit.S.ownsSnapFn wit.L ℓ_p
  have hsh_eq : ∀ ℓ_r ℓ_p, RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω Γ_symB' wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p complSyms' := fun ℓ_r ℓ_p ⟨hsb, hal⟩ => by
    have h1 := hsymB_eq wit.S.ownsSnapFn wit.L ℓ_p
    refine ⟨⟨fun x v hx => (h1.1 x v hx).symm ▸ hsb.1 x v hx, fun u v hu => (h1.2.1 u v hu).symm ▸ hsb.2.1 u v hu,
      fun A hA => by rw [(h1.2.2 A hA).1, (h1.2.2 A hA).2]; exact hsb.2.2.1 A hA, by rw [hcomp_sum wit.L ℓ_p]; exact hsb.2.2.2⟩, ⟨fun ℓ_v hne hL => ?_, hal.2⟩⟩
    exact (show stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω Γ_symB' wit.F_loc wit.F_anon wit.F_abs ℓ_v complSyms' =
      stateShrFracSumSym (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_v wit.complSyms from
      hsum_eq (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ_v) ▸ hal.1 ℓ_v hne hL
  obtain ⟨ledger', hLed, hsn_eq⟩ := os_localLedger_transport wit.ledger
    (fun e he => { e with hsum := (hphys_eq e.ℓ_phys).symm ▸ e.hsum, hshadow := hsh_eq e.ℓ_root e.ℓ_phys e.hshadow,
      ownSnapToFrac := fun L' Γ' Γ_symB₁' S' hL hΓ hΓB hS v' => e.ownSnapToFrac L' Γ' Γ_symB₁' S' hL hΓ (fun s hs =>
        (hΓB s hs).trans (hΓ_lt s (hlt s (by simp [allUsed, snapSyms]; right; exact ⟨e, he, (mem_symBsInVal_iff s e.snap).mpr hs⟩)) (fun hm => by rw [hsnap_noB e he s hm] at hs; cases hs))) hS v' })
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => h)
  obtain ⟨absLedger', hAbsLed⟩ := wit.absLedger.transport_congr wit.L Γ_symB' wit.S Ω wit.F_loc wit.F_anon wit.F_abs wit.shrReqs complSyms'
    (fun _ h => h) (fun e _ => e.hL) (fun e _ => e.hS) (fun e _ _ => e.hosted) (fun e _ => e.hq_tot)
    (fun e _ => (hphys_eq e.ℓ_phys).symm) (fun e _ => hsh_eq e.ℓ_root e.ℓ_phys)
  iintro Hbody; unfold CharonStateInterpBody
  icases Hbody with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns⟩, #Hsglob, Hloc, Han, #Hbdp, Hdag, HshrDag, Hled, HabsLed, Hstat, Hcomp, #Hlb, Hret⟩
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  have hdag0 : ([∗list] A ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
    iintro Hl; refine (InterpAbsDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB Γ_symB' wit.S wit.S (fun _ _ => rfl) hsr_d) $$ ?_
    unfold InterpAbsDag; isplitr; · { ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩ }; iexact Hl
  let wit' : CharonStateWit sc γt Ω env_exec := { wit with Γ_symB := Γ_symB', complSyms := complSyms', ledger := ledger', absLedger := absLedger' }
  iexists wit'; isplitr; · ipureintro; refine ⟨hnot_σs, hΓ_active, hsn_eq, fun s₀ e₀ hc hg => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases hc with hΩ | hcm
    · exact ⟨s₀, Or.inl hΩ, (hΓ_active s₀ (os_symStateContainsSymB_mem_allSyms hΩ)).symm.trans hg⟩
    · obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hcm; exact ⟨s₁, Or.inr hs₁, (hΓ_comp s₁ hs₁).symm.trans hg⟩
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact { hcoh with symBCoherent := fun s τ' hc => by
    obtain ⟨e, a_l1, heq, hg, hv, hev⟩ := hcoh.symBCoherent s τ' hc; simp only [crateStaticView_getLocal?, crateStaticView_getAnon?] at hc
    have hms : s ∈ Ω.allSyms := os_containsSymB_implies_mem_allSyms (by rcases hc with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩; · exact Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB v (os_containsSymB_of_symValContains hs)⟩ | · exact Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB v (os_containsSymB_of_symValContains hs)⟩))
    exact ⟨e, a_l1, heq, (hΓ_active s hms).trans hg, hv, hev⟩ }
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; refine ⟨hwire, ⟨hpin_all.1, hpin_all.2.1, hpin_all.2.2.1, fun s e hc hg => ?_, hsn_eq ▸ hpin_all.2.2.2.2⟩, huns⟩
    rcases hc with hΩ | hcm
    · exact hpin_all.2.2.2.1 s e (Or.inl hΩ) ((hΓ_active s ((mem_allSyms_iff_containsSym Ω s).mpr (by
        rcases hΩ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hAc⟩; · exact Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB v hv⟩ | · exact Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB v hv⟩)
        · obtain ⟨e₀, he₀, hc₀⟩ := List.any_eq_true.mp hAc; refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e₀, he₀, ?_⟩⟩)
          cases e₀ with | borrowMut _ v | loanShr _ v => simpa [AbsProjEntry.containsSymB, AbsProjEntry.containsSym] using val_containsSym_of_containsSymB v hc₀ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => simpa [AbsProjEntry.containsSymB, AbsProjEntry.containsSym] using hc₀ | _ => cases hc₀))).symm.trans hg)
    · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hcm; exact hpin_all.2.2.2.1 s₀ e (Or.inr hs₀) ((hΓ_comp s₀ hs₀).symm.trans hg)
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc Ω (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun x v hx s hs => (hΓ_active s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB v hs⟩))).symm) (fun _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1; iexact Hloc
  isplitl [Han]; · iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon Ω (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun u v hu s hs => (hΓ_active s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB v hs⟩)))).symm) (fun _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1; iexact Han
  isplitr; · iexact Hbdp
  isplitl [HdagL]; · ihave Hd := hdag0 $$ HdagL; irevert Hd; unfold InterpAbsDag; iintro ⟨%hh, Hl⟩; isplitr; · { ipureintro; exact hh }; iexact Hl
  isplitl [HshrDag]; · iapply (InterpAbsShrDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB Γ_symB' wit.S wit.S (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun A hA e he s hs => (hΓ_active s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs⟩)))).symm) (fun _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ _ _ _ _ => rfl)).1; iexact HshrDag
  isplitl [Hled]; · iapply hLed; iexact Hled
  isplitl [HabsLed]; · iapply hAbsLed; iexact HabsLed
  isplitl [Hstat]; · iexact Hstat
  isplitl [Hcomp]; · unfold ComplSymsTokBag; rw [BigSepL.bigSepL_map]; refine (expandCore_bigSepL_mono_mem fun s hs => ?_) $$ Hcomp; unfold ComplSymTokEntry; rw [hΓ_comp s hs]
  iframe Hlb Hret

/-! ### Pure Target-Replacement, `findLoanShr?`, & `EvalSymVal` Preservation -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem updSymCtx_disjoint_leaf_pres {v_t w v_f : SymVal}
    (hne1 : ∀ C_i : SymValCtx, C_i.plug v_f ≠ v_t)
    (hne2 : ∀ C_i : SymValCtx, C_i.insideLoanShr = false → C_i.plug v_t ≠ v_f) :
    ∀ (C₁ C₂ : SymValCtx), C₂.insideLoanShr = false → C₁.plug v_f = C₂.plug v_t →
      (updSymCtx w C₁ C₂).plug v_f = C₂.plug w := by
  have hdrop : ∀ (p q : List SymVal) (x : SymVal), (p ++ x :: q).drop (p.length + 1) = q := fun p q x => by
    rw [List.drop_append, List.drop_of_length_le (by omega)]; simp [show p.length + 1 - p.length = 1 by omega]
  intro C₁; induction C₁ with
  | hole => intro C₂ hns heq; exact False.elim (hne2 C₂ hns heq.symm)
  | box C₁' ih =>
    intro C₂ hns heq; cases C₂ with
    | hole => exact False.elim (hne1 (.box C₁') heq)
    | box C₂' => simp only [SymValCtx.plug, SymVal.box.injEq] at heq; simp [updSymCtx, SymValCtx.plug, ih C₂' hns heq]
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | _ => simp [SymValCtx.plug] at heq
  | borrowMut ℓ₁ C₁' ih =>
    intro C₂ hns heq; cases C₂ with
    | hole => exact False.elim (hne1 (.borrowMut ℓ₁ C₁') heq)
    | borrowMut ℓ₂ C₂' =>
      simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq; rcases heq with ⟨rfl, heq⟩
      simp [updSymCtx, SymValCtx.plug, ih C₂' hns heq]
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | _ => simp [SymValCtx.plug] at heq
  | loanShr ℓ₁ C₁' _ =>
    intro C₂ hns heq; cases C₂ with
    | hole => exact False.elim (hne1 (.loanShr ℓ₁ C₁') heq)
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | _ => simp [SymValCtx.plug] at heq
  | tuple p₁ C₁' q₁ ih =>
    intro C₂ hns heq; cases C₂ with
    | hole => exact False.elim (hne1 (.tuple p₁ C₁' q₁) heq)
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | tuple p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq; dsimp only [updSymCtx]
      rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug v_f) (C₂'.plug v_t) heq with ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
      · simp [SymValCtx.plug, ih C₂' hns hm]
      · rw [ite_eq_right (Nat.ne_of_lt hl), ite_eq_left hl, hdrop]; simp [SymValCtx.plug]
      · rw [ite_eq_right (Nat.ne_of_gt hl), ite_eq_right (Nat.not_lt_of_lt hl), hdrop]; simp [SymValCtx.plug]
    | _ => simp [SymValCtx.plug] at heq
  | variant t v d p₁ C₁' q₁ ih =>
    intro C₂ hns heq; cases C₂ with
    | hole => exact False.elim (hne1 (.variant t v d p₁ C₁' q₁) heq)
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | variant _ _ _ p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.variant.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, heq⟩; dsimp only [updSymCtx]
      rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug v_f) (C₂'.plug v_t) heq with ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
      · simp [SymValCtx.plug, ih C₂' hns hm]
      · rw [ite_eq_right (Nat.ne_of_lt hl), ite_eq_left hl, hdrop]; simp [SymValCtx.plug]
      · rw [ite_eq_right (Nat.ne_of_gt hl), ite_eq_right (Nat.not_lt_of_lt hl), hdrop]; simp [SymValCtx.plug]
    | _ => simp [SymValCtx.plug] at heq
  | array et p₁ C₁' q₁ ih =>
    intro C₂ hns heq; cases C₂ with
    | hole => exact False.elim (hne1 (.array et p₁ C₁' q₁) heq)
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | array _ p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, heq⟩; dsimp only [updSymCtx]
      rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug v_f) (C₂'.plug v_t) heq with ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
      · simp [SymValCtx.plug, ih C₂' hns hm]
      · rw [ite_eq_right (Nat.ne_of_lt hl), ite_eq_left hl, hdrop]; simp [SymValCtx.plug]
      · rw [ite_eq_right (Nat.ne_of_gt hl), ite_eq_right (Nat.not_lt_of_lt hl), hdrop]; simp [SymValCtx.plug]
    | _ => simp [SymValCtx.plug] at heq
  | slice et p₁ C₁' q₁ ih =>
    intro C₂ hns heq; cases C₂ with
    | hole => exact False.elim (hne1 (.slice et p₁ C₁' q₁) heq)
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | slice _ p₂ C₂' q₂ =>
      simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, heq⟩; dsimp only [updSymCtx]
      rcases list_append_cons_cases p₁ p₂ q₁ q₂ (C₁'.plug v_f) (C₂'.plug v_t) heq with ⟨hl, rfl, hm, rfl⟩ | ⟨hl, mid, rfl, rfl, _⟩ | ⟨hl, mid, rfl, rfl, _⟩
      · simp [SymValCtx.plug, ih C₂' hns hm]
      · rw [ite_eq_right (Nat.ne_of_lt hl), ite_eq_left hl, hdrop]; simp [SymValCtx.plug]
      · rw [ite_eq_right (Nat.ne_of_gt hl), ite_eq_right (Nat.not_lt_of_lt hl), hdrop]; simp [SymValCtx.plug]
    | _ => simp [SymValCtx.plug] at heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem findLoanShrInVal?_isSome_of_extract (ℓ : LLBC.Loan) (snap : SymVal) :
    ∀ (C : SymValCtx) (v : SymVal), C.extract? v = some (.loanShr ℓ snap) → (findLoanShrInVal? ℓ v).isSome = true := by
  have hlist : ∀ (pre : List SymVal) (mid : SymVal) (post : List SymVal),
      (findLoanShrInVal? ℓ mid).isSome = true → (findLoanShrInList? ℓ (pre ++ mid :: post)).isSome = true := by
    intro pre; induction pre with
    | nil => intro mid post hm; obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hm; simp [findLoanShrInList?, hC]
    | cons x xs ih =>
      intro mid post hm; simp only [List.cons_append, findLoanShrInList?]
      cases findLoanShrInVal? ℓ x with
      | none => simp [ih mid post hm]
      | some _ => rfl
  intro C; induction C with
  | hole => intro v hv; obtain rfl := SymValCtx.extract?_eq_some_iff.mp hv; simp [findLoanShrInVal?]
  | loanShr ℓ' C_i ih =>
    intro v hv
    cases v with
    | loanShr ℓ₀ v_i =>
      simp only [SymValCtx.extract?] at hv
      by_cases h : ℓ' = ℓ₀
      · subst h; simp only [beq_self_eq_true, ↓reduceIte] at hv
        simp only [findLoanShrInVal?]
        by_cases he : ℓ' = ℓ
        · simp [he]
        · simp [beq_false_of_ne he, ih _ hv]
      · simp [beq_false_of_ne h] at hv
    | _ => simp [SymValCtx.extract?] at hv
  | box C_i ih => intro v hv; cases v <;> simp [SymValCtx.extract?] at hv; simpa [findLoanShrInVal?, Option.isSome_map] using ih _ hv
  | borrowMut _ C_i ih => intro v hv; cases v <;> simp [SymValCtx.extract?] at hv; simpa [findLoanShrInVal?, Option.isSome_map] using ih _ hv.2
  | tuple pre C_i post ih | variant _ _ _ pre C_i post ih | array _ pre C_i post ih | slice _ pre C_i post ih =>
    intro v hv; rw [SymValCtx.extract?_eq_some_iff.mp hv]; simp only [SymValCtx.plug, findLoanShrInVal?]
    exact by simpa [Option.isSome_map] using hlist pre (C_i.plug (.loanShr ℓ snap)) post (ih _ (SymValCtx.extract?_eq_some_iff.mpr rfl))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem absHole_replace_cases {Ω Ω₁ : SymState} {aid idx : AbsId} {C : SymValCtx} {v_old w : SymVal}
    (hread : (SymLoanTarget.absHole aid idx C).read? Ω = some v_old) (hnonHole : C ≠ .hole) (hns : C.insideLoanShr = false)
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ)) (hupd : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω w = some Ω₁) :
    ∃ (A : RegionAbs) (ℓ : LLBC.Loan) (C_in : SymValCtx), Ω.findAbs? aid = some A ∧ C = .borrowMut ℓ C_in ∧
      A.entries[idx]? = some (.borrowMut ℓ (C_in.plug v_old)) ∧
      Ω₁ = Ω.updateAbsEntries aid (A.entries.set idx (.borrowMut ℓ (C_in.plug w))) := by
  cases hfa : Ω.findAbs? aid with
  | none => simp [SymLoanTarget.read?, hfa] at hread
  | some A =>
    simp only [SymLoanTarget.read?, hfa] at hread
    cases he : A.entries[idx]? with
    | none => simp [he] at hread
    | some e =>
      rw [he] at hread
      simp only [Option.bind_eq_some_iff] at hread; rcases hread with ⟨vr, hvr, hex⟩
      have hpl := SymValCtx.extract?_eq_some_iff.mp hex
      have hc : ∃ ℓ C_in, C = .borrowMut ℓ C_in ∧ e = .borrowMut ℓ (C_in.plug v_old) := by
        cases e <;> simp [AbsProjEntry.loanVal?] at hvr <;> subst hvr <;> cases C <;> simp [SymValCtx.plug, SymValCtx.insideLoanShr] at hns hnonHole hpl
        all_goals first
          | (rcases hleaf with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h] at hpl; done)
          | (rcases hpl with ⟨rfl, rfl⟩; exact ⟨_, _, rfl, rfl⟩)
      rcases hc with ⟨ℓ, C_in, rfl, rfl⟩
      have hex' : (SymValCtx.borrowMut ℓ C_in).extract? (.borrowMut ℓ (C_in.plug v_old)) = some v_old := SymValCtx.extract?_eq_some_iff.mpr rfl
      simp only [SymLoanTarget.replaceWithVal?, hfa, he, AbsProjEntry.loanVal?, SymValCtx.plug] at hupd
      rw [hex'] at hupd; simp only [Option.isSome_some, ↓reduceIte, Option.map_eq_some_iff] at hupd
      rcases hupd with ⟨e', he', rfl⟩; injection he' with rfl; exact ⟨A, ℓ, C_in, rfl, rfl, he, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem symHole_read?_disjoint_leaf_iff {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w v_f : SymVal}
    (ht_noShr : t.insideLoanShr = false)
    (h1 : ∀ C₁ C₂ : SymValCtx, C₂.insideLoanShr = false → C₁.plug v_f = C₂.plug v_old → (updSymCtx w C₁ C₂).plug v_f = C₂.plug w)
    (h2 : ∀ C₁ C₂ : SymValCtx, C₂.insideLoanShr = false → C₁.plug v_f = C₂.plug w → (updSymCtx v_old C₁ C₂).plug v_f = C₂.plug v_old)
    (hread : t.read? Ω = some v_old) (hupd : t.replaceWithVal? Ω w = some Ω₁) :
    (∃ h : SymHole, h.read? Ω₁ = some v_f) ↔ (∃ h : SymHole, h.read? Ω = some v_f) := by
  cases t with
  | absHole aid idx C =>
    simp only [SymLoanTarget.replaceWithVal?] at hupd
    cases hfa : Ω.findAbs? aid <;> simp [hfa] at hupd; rename_i A
    cases he : A.entries[idx]? <;> simp [he] at hupd; rename_i e
    cases hv : e.loanVal? <;> simp [hv] at hupd
    cases C with
    | hole =>
      simp only [SymLoanTarget.replaceWithVal?, hfa, he, hv] at hupd
      rcases hupd with ⟨_, hupd⟩; rcases Option.map_eq_some_iff.mp hupd with ⟨es, _, rfl⟩
      simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?]
    | box _ | borrowMut _ _ | loanShr _ _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ =>
      simp only [SymLoanTarget.replaceWithVal?, hfa, he, hv] at hupd
      split at hupd
      · rcases Option.map_eq_some_iff.mp hupd with ⟨e', _, rfl⟩
        simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?]
      · cases hupd
  | symHole h_u =>
    have hc := symHole_write?_cases hread hupd
    constructor
    · rintro ⟨h₀, hr⟩; cases h₀ with
      | localHole x C₁ =>
        rcases hc with ⟨x₂, C₂, _, rfl, hx, hrt, rfl⟩ | ⟨_, _, _, rfl, _, _, rfl⟩
        · by_cases hxy : x = x₂
          · subst hxy; simp [SymHole.read?, SymState.getLocal?_setLocal_self] at hr
            exact ⟨.localHole x (updSymCtx v_old C₁ C₂), by simp [SymHole.read?, hx, SymValCtx.extract?_eq_some_iff, hrt, h2 C₁ C₂ ht_noShr (SymValCtx.extract?_eq_some_iff.mp hr).symm]⟩
          · exact ⟨.localHole x C₁, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hr⟩
        · exact ⟨.localHole x C₁, hr⟩
      | anonHole u C₁ =>
        rcases hc with ⟨_, _, _, rfl, _, _, rfl⟩ | ⟨u₂, C₂, _, rfl, hu, hrt, rfl⟩
        · exact ⟨.anonHole u C₁, hr⟩
        · by_cases huv : u = u₂
          · subst huv; simp [SymHole.read?, SymState.getAnon?_setAnon_self] at hr
            exact ⟨.anonHole u (updSymCtx v_old C₁ C₂), by simp [SymHole.read?, hu, SymValCtx.extract?_eq_some_iff, hrt, h2 C₁ C₂ ht_noShr (SymValCtx.extract?_eq_some_iff.mp hr).symm]⟩
          · exact ⟨.anonHole u C₁, by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hr⟩
    · rintro ⟨h₀, hr⟩; cases h₀ with
      | localHole x C₁ =>
        rcases hc with ⟨x₂, C₂, _, rfl, hx, hrt, rfl⟩ | ⟨_, _, _, rfl, _, _, rfl⟩
        · by_cases hxy : x = x₂
          · subst hxy; simp [SymHole.read?, hx] at hr
            exact ⟨.localHole x (updSymCtx w C₁ C₂), by simp [SymHole.read?, SymState.getLocal?_setLocal_self, SymValCtx.extract?_eq_some_iff, (h1 C₁ C₂ ht_noShr ((SymValCtx.extract?_eq_some_iff.mp hr).symm.trans hrt.symm)).symm]⟩
          · exact ⟨.localHole x C₁, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hr⟩
        · exact ⟨.localHole x C₁, hr⟩
      | anonHole u C₁ =>
        rcases hc with ⟨_, _, _, rfl, _, _, rfl⟩ | ⟨u₂, C₂, _, rfl, hu, hrt, rfl⟩
        · exact ⟨.anonHole u C₁, hr⟩
        · by_cases huv : u = u₂
          · subst huv; simp [SymHole.read?, hu] at hr
            exact ⟨.anonHole u (updSymCtx w C₁ C₂), by simp [SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff, (h1 C₁ C₂ ht_noShr ((SymValCtx.extract?_eq_some_iff.mp hr).symm.trans hrt.symm)).symm]⟩
          · exact ⟨.anonHole u C₁, by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hr⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem val_plug_inv_props {v_old w : SymVal} (hnl_o : v_old.hasLoans = false) (hnl_w : w.hasLoans = false)
    (hnbsr_o : ∀ ℓ, v_old.containsBorrowShrRes ℓ = false) (hnbsr_w : ∀ ℓ, w.containsBorrowShrRes ℓ = false)
    (hnbm_o : ∀ ℓ, v_old.containsBorrowMut ℓ = false) (hnbm_w : ∀ ℓ, w.containsBorrowMut ℓ = false) :
    ∀ (C : SymValCtx),
      (∀ ℓ, (C.plug w).containsLoan ℓ = (C.plug v_old).containsLoan ℓ) ∧
      (∀ ℓ, (C.plug w).containsLoanShr ℓ = (C.plug v_old).containsLoanShr ℓ) ∧
      (∀ ℓ, (C.plug w).containsBorrowShrRes ℓ = (C.plug v_old).containsBorrowShrRes ℓ) ∧
      (∀ ℓ, (C.plug w).containsBorrowMut ℓ = (C.plug v_old).containsBorrowMut ℓ) ∧
      (∀ ℓ ty, SymValHasLoanMutAt ℓ ty (C.plug w) ↔ SymValHasLoanMutAt ℓ ty (C.plug v_old)) ∧
      (∀ ℓ τ₂, valLoanMutCompat ℓ τ₂ (C.plug w) = valLoanMutCompat ℓ τ₂ (C.plug v_old)) ∧
      (∀ ℓ, symValContainsBorrowShrLeaf ℓ (C.plug w) ↔ symValContainsBorrowShrLeaf ℓ (C.plug v_old)) := by
  have hcompat_list : ∀ (ℓ : LLBC.Loan) (τ₂ : SymTy) (xs : List SymVal),
      (∀ f ∈ xs, valLoanMutCompat ℓ τ₂ f = true) → valListLoanMutCompat ℓ τ₂ xs = true := fun ℓ τ₂ xs h => by
    induction xs with | nil => rfl | cons x xs ih => simp [valListLoanMutCompat, h x (.head _), ih fun z hz => h z (.tail _ hz)]
  have hl_f : ∀ v : SymVal, v.hasLoans = false → (∀ ℓ, v.containsBorrowShrRes ℓ = false) → (∀ ℓ, v.containsBorrowMut ℓ = false) →
      ∀ ℓ, v.containsLoan ℓ = false ∧ v.containsLoanShr ℓ = false ∧
      (∀ ty, ¬ SymValHasLoanMutAt ℓ ty v) ∧ ∀ τ₂, valLoanMutCompat ℓ τ₂ v = true := fun v hnl hnbsr hnbm ℓ => by
    induction v using SymVal.ind with
    | loanMut _ _ | loanShr _ _ => simp [SymVal.hasLoans] at hnl
    | borrowShr ℓ' _ =>
      have h1 := hnbsr ℓ; simp [SymVal.containsBorrowShrRes] at h1
      exact ⟨by simp [SymVal.containsLoan, h1], by simp [SymVal.containsLoanShr], (fun ty hm => by cases hm), (fun τ₂ => by simp [valLoanMutCompat])⟩
    | borrowRes ℓ' _ =>
      have h1 := hnbsr ℓ; simp [SymVal.containsBorrowShrRes] at h1
      exact ⟨by simp [SymVal.containsLoan, h1], by simp [SymVal.containsLoanShr], (fun ty hm => by cases hm), (fun τ₂ => by simp [valLoanMutCompat])⟩
    | box _ ih =>
      have h1 := ih (by simpa [SymVal.hasLoans] using hnl) (fun ℓ' => by simpa [SymVal.containsBorrowShrRes] using hnbsr ℓ') (fun ℓ' => by simpa [SymVal.containsBorrowMut] using hnbm ℓ')
      exact ⟨by simpa [SymVal.containsLoan] using h1.1, by simpa [SymVal.containsLoanShr] using h1.2.1,
        (fun ty hm => by cases hm with | box h => exact h1.2.2.1 ty h), (fun τ₂ => by simpa [valLoanMutCompat] using h1.2.2.2 τ₂)⟩
    | borrowMut ℓ' _ ih =>
      have hb0 := hnbm ℓ; simp only [SymVal.containsBorrowMut, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hb0
      have h1 := ih (by simpa [SymVal.hasLoans] using hnl) (fun ℓ'' => by simpa [SymVal.containsBorrowShrRes] using hnbsr ℓ'') (fun ℓ'' => by have := hnbm ℓ''; simp only [SymVal.containsBorrowMut, Bool.or_eq_false_iff] at this; exact this.2)
      exact ⟨by simp [SymVal.containsLoan, h1.1]; exact hb0.1, by simpa [SymVal.containsLoanShr] using h1.2.1,
        (fun ty hm => by cases hm with | borrowMut h => exact h1.2.2.1 ty h), (fun τ₂ => by simpa [valLoanMutCompat] using h1.2.2.2 τ₂)⟩
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      have hf : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by have := hnl; rw [SymVal.hasLoans, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
      have hbs : ∀ f ∈ fs, ∀ ℓ', f.containsBorrowShrRes ℓ' = false := fun f hf ℓ' => by have := hnbsr ℓ'; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
      have hbm : ∀ f ∈ fs, ∀ ℓ', f.containsBorrowMut ℓ' = false := fun f hf ℓ' => by have := hnbm ℓ'; rw [SymVal.containsBorrowMut, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
      have hl_mem : ∀ f ∈ fs, f.containsLoan ℓ = false ∧ f.containsLoanShr ℓ = false ∧ (∀ ty, ¬ SymValHasLoanMutAt ℓ ty f) ∧ ∀ τ₂, valLoanMutCompat ℓ τ₂ f = true := fun f hfm => ih f hfm (hf f hfm) (hbs f hfm) (hbm f hfm)
      refine ⟨?_, ?_, (fun ty hm => ?_), (fun τ₂ => ?_)⟩
      · simp only [SymVal.containsLoan, List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hfm⟩; simp [(hl_mem f hfm).1]
      · simp only [SymVal.containsLoanShr, List.any_eq_false, List.mem_attach, true_implies]; intro ⟨f, hfm⟩; simp [(hl_mem f hfm).2.1]
      · cases hm <;> exact (hl_mem _ ‹_›).2.2.1 ty ‹_›
      · exact hcompat_list ℓ τ₂ fs fun f hfm => (hl_mem f hfm).2.2.2 τ₂
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      exact ⟨by simp [SymVal.containsLoan], by simp [SymVal.containsLoanShr], (fun _ hm => by cases hm), (fun _ => rfl)⟩
  have hleaf_sh : ∀ v : SymVal, (∀ ℓ, v.containsBorrowShrRes ℓ = false) → ∀ ℓ, ¬ symValContainsBorrowShrLeaf ℓ v := fun v hb ℓ hs => by
    induction v using SymVal.ind with
    | borrowShr ℓ' _ => cases hs; have := hb ℓ; simp [SymVal.containsBorrowShrRes] at this
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => cases hs; exact ih (fun ℓ' => by simpa [SymVal.containsBorrowShrRes] using hb ℓ') ‹_›
    | tuple fs ih => cases hs with | tuple hf hsf => exact ih _ hf (fun ℓ' => by have := hb ℓ'; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨_, hf⟩ (List.mem_attach _ _) (by simpa using ht)) hsf
    | variant _ _ _ fs ih => cases hs with | variant hf hsf => exact ih _ hf (fun ℓ' => by have := hb ℓ'; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨_, hf⟩ (List.mem_attach _ _) (by simpa using ht)) hsf
    | array _ fs ih => cases hs with | array hf hsf => exact ih _ hf (fun ℓ' => by have := hb ℓ'; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨_, hf⟩ (List.mem_attach _ _) (by simpa using ht)) hsf
    | slice _ fs ih => cases hs with | slice hf hsf => exact ih _ hf (fun ℓ' => by have := hb ℓ'; rw [SymVal.containsBorrowShrRes, List.any_eq_false] at this; exact Bool.eq_false_iff.mpr fun ht => this ⟨_, hf⟩ (List.mem_attach _ _) (by simpa using ht)) hsf
    | _ => cases hs
  have hlo := hl_f v_old hnl_o hnbsr_o hnbm_o; have hlw := hl_f w hnl_w hnbsr_w hnbm_w
  have hcompat_app : ∀ (pre post : List SymVal) (a b : SymVal), (∀ ℓ τ₂, valLoanMutCompat ℓ τ₂ a = valLoanMutCompat ℓ τ₂ b) →
      ∀ ℓ τ₂, valListLoanMutCompat ℓ τ₂ (pre ++ a :: post) = valListLoanMutCompat ℓ τ₂ (pre ++ b :: post) := fun pre post a b heq ℓ τ₂ => by
    induction pre with | nil => simp [valListLoanMutCompat, heq ℓ τ₂] | cons p ps ihp => simp [valListLoanMutCompat, ihp]
  intro C; induction C with
  | hole => exact ⟨fun ℓ => by simp [(hlw ℓ).1, (hlo ℓ).1], fun ℓ => by simp [(hlw ℓ).2.1, (hlo ℓ).2.1], fun ℓ => by simp [hnbsr_w ℓ, hnbsr_o ℓ], fun ℓ => by simp [hnbm_w ℓ, hnbm_o ℓ],
      fun ℓ ty => ⟨fun h => absurd h ((hlw ℓ).2.2.1 ty), fun h => absurd h ((hlo ℓ).2.2.1 ty)⟩, fun ℓ τ₂ => by simp [(hlw ℓ).2.2.2 τ₂, (hlo ℓ).2.2.2 τ₂],
      fun ℓ => ⟨fun h => absurd h (hleaf_sh w hnbsr_w ℓ), fun h => absurd h (hleaf_sh v_old hnbsr_o ℓ)⟩⟩
  | box C_i ih | borrowMut _ C_i ih | loanShr _ C_i ih =>
    refine ⟨fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoan, ih.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoanShr, ih.2.1 ℓ],
      fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowShrRes, ih.2.2.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowMut, ih.2.2.2.1 ℓ],
      fun ℓ ty => ⟨fun h => by cases h; constructor; exact (ih.2.2.2.2.1 ℓ ty).mp ‹_›, fun h => by cases h; constructor; exact (ih.2.2.2.2.1 ℓ ty).mpr ‹_›⟩,
      fun ℓ τ₂ => by simp [SymValCtx.plug, valLoanMutCompat, ih.2.2.2.2.2.1 ℓ τ₂],
      fun ℓ => ⟨fun h => by cases h; constructor; exact (ih.2.2.2.2.2.2 ℓ).mp ‹_›, fun h => by cases h; constructor; exact (ih.2.2.2.2.2.2 ℓ).mpr ‹_›⟩⟩
  | tuple pre C_i post ih =>
    refine ⟨fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoan, List.any_append, ih.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoanShr, List.any_append, ih.2.1 ℓ],
      fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_append, ih.2.2.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowMut, List.any_append, ih.2.2.2.1 ℓ],
      fun ℓ ty => ⟨fun hm => by cases hm with | tuple h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .tuple (List.mem_append_left _ hp) hf; exact .tuple (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mp hf); exact .tuple (List.mem_append_right _ (.tail _ hq)) hf,
        fun hm => by cases hm with | tuple h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .tuple (List.mem_append_left _ hp) hf; exact .tuple (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mpr hf); exact .tuple (List.mem_append_right _ (.tail _ hq)) hf⟩,
      fun ℓ τ₂ => by simp [SymValCtx.plug, valLoanMutCompat]; exact hcompat_app pre post _ _ ih.2.2.2.2.2.1 ℓ τ₂,
      fun ℓ => ⟨fun hm => by cases hm with | tuple hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .tuple (by simp [hp]) hsf; exact .tuple (by simp) ((ih.2.2.2.2.2.2 ℓ).mp hsf); exact .tuple (by simp [hq]) hsf,
        fun hm => by cases hm with | tuple hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .tuple (by simp [hp]) hsf; exact .tuple (by simp) ((ih.2.2.2.2.2.2 ℓ).mpr hsf); exact .tuple (by simp [hq]) hsf⟩⟩
  | variant _ _ _ pre C_i post ih =>
    refine ⟨fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoan, List.any_append, ih.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoanShr, List.any_append, ih.2.1 ℓ],
      fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_append, ih.2.2.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowMut, List.any_append, ih.2.2.2.1 ℓ],
      fun ℓ ty => ⟨fun hm => by cases hm with | variant h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .variant (List.mem_append_left _ hp) hf; exact .variant (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mp hf); exact .variant (List.mem_append_right _ (.tail _ hq)) hf,
        fun hm => by cases hm with | variant h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .variant (List.mem_append_left _ hp) hf; exact .variant (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mpr hf); exact .variant (List.mem_append_right _ (.tail _ hq)) hf⟩,
      fun ℓ τ₂ => by simp [SymValCtx.plug, valLoanMutCompat]; exact hcompat_app pre post _ _ ih.2.2.2.2.2.1 ℓ τ₂,
      fun ℓ => ⟨fun hm => by cases hm with | variant hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .variant (by simp [hp]) hsf; exact .variant (by simp) ((ih.2.2.2.2.2.2 ℓ).mp hsf); exact .variant (by simp [hq]) hsf,
        fun hm => by cases hm with | variant hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .variant (by simp [hp]) hsf; exact .variant (by simp) ((ih.2.2.2.2.2.2 ℓ).mpr hsf); exact .variant (by simp [hq]) hsf⟩⟩
  | array _ pre C_i post ih =>
    refine ⟨fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoan, List.any_append, ih.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoanShr, List.any_append, ih.2.1 ℓ],
      fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_append, ih.2.2.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowMut, List.any_append, ih.2.2.2.1 ℓ],
      fun ℓ ty => ⟨fun hm => by cases hm with | array h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .array (List.mem_append_left _ hp) hf; exact .array (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mp hf); exact .array (List.mem_append_right _ (.tail _ hq)) hf,
        fun hm => by cases hm with | array h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .array (List.mem_append_left _ hp) hf; exact .array (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mpr hf); exact .array (List.mem_append_right _ (.tail _ hq)) hf⟩,
      fun ℓ τ₂ => by simp [SymValCtx.plug, valLoanMutCompat]; exact hcompat_app pre post _ _ ih.2.2.2.2.2.1 ℓ τ₂,
      fun ℓ => ⟨fun hm => by cases hm with | array hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .array (by simp [hp]) hsf; exact .array (by simp) ((ih.2.2.2.2.2.2 ℓ).mp hsf); exact .array (by simp [hq]) hsf,
        fun hm => by cases hm with | array hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .array (by simp [hp]) hsf; exact .array (by simp) ((ih.2.2.2.2.2.2 ℓ).mpr hsf); exact .array (by simp [hq]) hsf⟩⟩
  | slice _ pre C_i post ih =>
    refine ⟨fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoan, List.any_append, ih.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsLoanShr, List.any_append, ih.2.1 ℓ],
      fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_append, ih.2.2.1 ℓ], fun ℓ => by simp [SymValCtx.plug, SymVal.containsBorrowMut, List.any_append, ih.2.2.2.1 ℓ],
      fun ℓ ty => ⟨fun hm => by cases hm with | slice h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .slice (List.mem_append_left _ hp) hf; exact .slice (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mp hf); exact .slice (List.mem_append_right _ (.tail _ hq)) hf,
        fun hm => by cases hm with | slice h hf => simp only [List.mem_append, List.mem_cons] at h; rcases h with hp | rfl | hq; exact .slice (List.mem_append_left _ hp) hf; exact .slice (List.mem_append_right _ (.head _)) ((ih.2.2.2.2.1 ℓ ty).mpr hf); exact .slice (List.mem_append_right _ (.tail _ hq)) hf⟩,
      fun ℓ τ₂ => by simp [SymValCtx.plug, valLoanMutCompat]; exact hcompat_app pre post _ _ ih.2.2.2.2.2.1 ℓ τ₂,
      fun ℓ => ⟨fun hm => by cases hm with | slice hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .slice (by simp [hp]) hsf; exact .slice (by simp) ((ih.2.2.2.2.2.2 ℓ).mp hsf); exact .slice (by simp [hq]) hsf,
        fun hm => by cases hm with | slice hf hsf => simp only [List.mem_append, List.mem_cons] at hf; rcases hf with hp | rfl | hq; exact .slice (by simp [hp]) hsf; exact .slice (by simp) ((ih.2.2.2.2.2.2 ℓ).mpr hsf); exact .slice (by simp [hq]) hsf⟩⟩

/-- Bundle of pure `findLoanShr?` & state-invariant preservation facts across `replaceWithVal?` + projection-only `stepE`. -/
theorem symExpand_replaceWithVal?_pure {ext : ExtSigEnv} {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs) (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs)
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hnl_o : v_old.hasLoans = false) (hnbsr_o : ∀ ℓ, v_old.containsBorrowShrRes ℓ = false) (hnbm_o : ∀ ℓ, v_old.containsBorrowMut ℓ = false)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) (ht_noShr : t.insideLoanShr = false)
    (hw_nl : w.hasLoans = false) (hw_nbsr : ∀ ℓ, w.containsBorrowShrRes ℓ = false) (hw_nbm : ∀ ℓ, w.containsBorrowMut ℓ = false)
    (hupd : t.replaceWithVal? Ω w = some Ω₁) :
    let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    Ω'.staticLoans = Ω.staticLoans ∧
    (∀ ℓ, SymHoleHostedLoanShr Ω' ℓ ↔ SymHoleHostedLoanShr Ω ℓ) ∧
    (∀ ℓ, SymHoleHostedLoanMut Ω' ℓ ↔ SymHoleHostedLoanMut Ω ℓ) ∧
    (∀ ℓ, ExtMutInNonEndAbs ext Ω' ℓ → ExtMutInNonEndAbs ext Ω ℓ) ∧
    (∀ ℓ ty, hasLoanMutAt Ω' ℓ ty → hasLoanMutAt Ω ℓ ty) ∧
    (∀ ℓ τ₂, loanMutEraseTyCompat Ω ℓ τ₂ = true → loanMutEraseTyCompat Ω' ℓ τ₂ = true) ∧
    (∀ ℓ, ℓ ∈ Ω'.allLoans → ℓ ∈ Ω.allLoans) ∧
    (∀ ℓ, SymStateContainsBorrowShr Ω' ℓ → SymStateContainsBorrowShr Ω ℓ) ∧
    (PartialStateWF krate Ω' → ∀ {ℓ : LLBC.Loan} {t_l : SymReadTarget} {snap : SymVal},
      t_l.isHoleTarget = true → t_l.read? Ω = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap)) := by
  intro Ω'
  have hstat : Ω'.staticLoans = Ω.staticLoans := SymLoanTarget.replaceWithVal?_staticLoans_eq (Ω := Ω) (Ω' := Ω₁) hupd
  have hno_l : ∀ (C_i : SymValCtx) (ℓ : LLBC.Loan) (s : SymVal), C_i.plug (.loanShr ℓ s) ≠ v_old := fun C_i _ _ h => by
    rcases hleaf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases C_i <;> simp [SymValCtx.plug] at h
  have hno_m : ∀ (C_i : SymValCtx) (ℓ : LLBC.Loan) (ty : SymTy), C_i.plug (.loanMut ℓ ty) ≠ v_old := fun C_i _ _ h => by
    rcases hleaf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases C_i <;> simp [SymValCtx.plug] at h
  have hno_w : ∀ v_f, (∀ C_i : SymValCtx, C_i.plug v_f ≠ w) → ∀ (C_i : SymValCtx), C_i.insideLoanShr = false → C_i.plug w ≠ v_f := fun v_f hf C_i hns he => by
    cases C_i with
    | hole => exact hf .hole he.symm
    | _ => simp [SymValCtx.insideLoanShr, SymValCtx.plug] at hns he
  have hdis_shr : ∀ (C₁ C₂ : SymValCtx) ℓ snap, C₂.insideLoanShr = false → C₁.plug (.loanShr ℓ snap) = C₂.plug v_old → (updSymCtx w C₁ C₂).plug (.loanShr ℓ snap) = C₂.plug w :=
    fun C₁ C₂ ℓ snap => updSymCtx_disjoint_leaf_pres (fun C_i => hno_l C_i ℓ snap) (fun C_i hci he2 => by
      cases C_i with
      | hole => exact hno_l .hole ℓ snap he2.symm
      | _ => simp [SymValCtx.insideLoanShr, SymValCtx.plug] at hci he2) C₁ C₂
  have hdis_shr_b : ∀ (C₁ C₂ : SymValCtx) ℓ snap, C₂.insideLoanShr = false → C₁.plug (.loanShr ℓ snap) = C₂.plug w → (updSymCtx v_old C₁ C₂).plug (.loanShr ℓ snap) = C₂.plug v_old :=
    fun C₁ C₂ ℓ snap => updSymCtx_disjoint_leaf_pres (fun C_i h => by have hl := (mem_shrLoansInVal_plug C_i (.loanShr ℓ snap) ℓ).mpr (Or.inr (by simp [shrLoansInVal, collectInVal_loanShr])); rw [h, mem_shrLoansInVal_iff] at hl; have : w.hasLoans = true := by simp [SymVal.hasLoans, hl]; rw [hw_nl] at this; cases this)
      (fun C_i => hno_w (.loanShr ℓ snap) (fun Cj hj => by have hl := (mem_shrLoansInVal_plug Cj (.loanShr ℓ snap) ℓ).mpr (Or.inr (by simp [shrLoansInVal, collectInVal_loanShr])); rw [hj, mem_shrLoansInVal_iff] at hl; have : w.hasLoans = true := by simp [SymVal.hasLoans, hl]; rw [hw_nl] at this; cases this) C_i) C₁ C₂
  have hdis_mut : ∀ (C₁ C₂ : SymValCtx) ℓ ty, C₂.insideLoanShr = false → C₁.plug (.loanMut ℓ ty) = C₂.plug v_old → (updSymCtx w C₁ C₂).plug (.loanMut ℓ ty) = C₂.plug w :=
    fun C₁ C₂ ℓ ty => updSymCtx_disjoint_leaf_pres (fun C_i => hno_m C_i ℓ ty) (fun C_i hci he2 => by
      cases C_i with
      | hole => exact hno_m .hole ℓ ty he2.symm
      | _ => simp [SymValCtx.insideLoanShr, SymValCtx.plug] at hci he2) C₁ C₂
  have hdis_mut_b : ∀ (C₁ C₂ : SymValCtx) ℓ ty, C₂.insideLoanShr = false → C₁.plug (.loanMut ℓ ty) = C₂.plug w → (updSymCtx v_old C₁ C₂).plug (.loanMut ℓ ty) = C₂.plug v_old :=
    fun C₁ C₂ ℓ ty => updSymCtx_disjoint_leaf_pres (fun C_i h => by have : w.containsLoanMut ℓ = true := by rw [← h]; simp [SymVal.containsLoanMut]; have : w.hasLoans = true := by simp [SymVal.hasLoans, this]; rw [hw_nl] at this; cases this)
      (fun C_i => hno_w (.loanMut ℓ ty) (fun Cj hj => by have : w.containsLoanMut ℓ = true := by rw [← hj]; simp [SymVal.containsLoanMut]; have : w.hasLoans = true := by simp [SymVal.hasLoans, this]; rw [hw_nl] at this; cases this) C_i) C₁ C₂
  have hpl := val_plug_inv_props hnl_o hw_nl hnbsr_o hw_nbsr hnbm_o hw_nbm
  have hshr_rw : ∀ ℓ, SymHoleHostedLoanShr Ω' ℓ ↔ SymHoleHostedLoanShr Ω ℓ := fun ℓ =>
    ⟨fun ⟨h, snap, hr⟩ => (symHole_read?_disjoint_leaf_iff ht_noShr (fun C₁ C₂ => hdis_shr C₁ C₂ ℓ snap) (fun C₁ C₂ => hdis_shr_b C₁ C₂ ℓ snap) hread hupd).mp ⟨h, hr⟩ |>.imp fun h' hr' => ⟨snap, hr'⟩,
     fun ⟨h, snap, hr⟩ => (symHole_read?_disjoint_leaf_iff ht_noShr (fun C₁ C₂ => hdis_shr C₁ C₂ ℓ snap) (fun C₁ C₂ => hdis_shr_b C₁ C₂ ℓ snap) hread hupd).mpr ⟨h, hr⟩ |>.imp fun h' hr' => ⟨snap, hr'⟩⟩
  have hmut_rw : ∀ ℓ, SymHoleHostedLoanMut Ω' ℓ ↔ SymHoleHostedLoanMut Ω ℓ := fun ℓ =>
    ⟨fun ⟨h, ty, hr⟩ => (symHole_read?_disjoint_leaf_iff ht_noShr (fun C₁ C₂ => hdis_mut C₁ C₂ ℓ ty) (fun C₁ C₂ => hdis_mut_b C₁ C₂ ℓ ty) hread hupd).mp ⟨h, hr⟩ |>.imp fun h' hr' => ⟨ty, hr'⟩,
     fun ⟨h, ty, hr⟩ => (symHole_read?_disjoint_leaf_iff ht_noShr (fun C₁ C₂ => hdis_mut C₁ C₂ ℓ ty) (fun C₁ C₂ => hdis_mut_b C₁ C₂ ℓ ty) hread hupd).mpr ⟨h, hr⟩ |>.imp fun h' hr' => ⟨ty, hr'⟩⟩
  have habs_map_back : ∀ {A' : RegionAbs}, A' ∈ Ω'.abs → ∃ A₀ ∈ Ω.abs, A'.id = A₀.id ∧ A'.canEnd = A₀.canEnd ∧
      ∀ e' ∈ A'.entries, (e' ∈ A₀.entries) ∨ (∃ σ τ rs, e' = .projLoans σ τ rs) ∨
        (∃ aid idx ℓ C_in, t = .absHole aid idx (.borrowMut ℓ C_in) ∧ A₀.id = aid ∧ A₀.entries[idx]? = some (.borrowMut ℓ (C_in.plug v_old)) ∧ e' = .borrowMut ℓ (C_in.plug w)) := by
    intro A' hA'; obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
    have hstep_b : ∀ e' ∈ A₁.entries.flatMap (fun e => if pred e then rep e else [e]), e' ∈ A₁.entries ∨ ∃ σ τ rs, e' = .projLoans σ τ rs := fun e' he' => by
      obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he'; cases hp : pred e₀ with | false => simp [hp] at hm; exact Or.inl (hm ▸ he₀) | true => simp [hp] at hm; exact Or.inr (hrep e₀ hp e' hm)
    cases t with
    | symHole h_u => rw [SymHole.write?_abs_eq hupd] at hA₁; exact ⟨A₁, hA₁, rfl, rfl, fun e' he' => (hstep_b e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
    | absHole aid idx C =>
      obtain ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
      have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
      rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
      · refine ⟨A₀, List.mem_of_find?_eq_some hfa, rfl, rfl, fun e' he' => ?_⟩
        rcases hstep_b e' he' with h1 | h2
        · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
          rw [hset_eq] at h1; simp only [List.mem_append, List.mem_singleton] at h1; rcases h1 with (hl | rfl) | hr
          · exact Or.inl (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl))
          · exact Or.inr (Or.inr ⟨aid, idx, ℓ, C_in, rfl, (findAbs?_id hfa).symm, he₀, rfl⟩)
          · exact Or.inl (hA_eq ▸ List.mem_append_right _ hr)
        · exact Or.inr (Or.inl h2)
      · exact ⟨A₁, hpΩ.symm.subset (.tail _ hrem), rfl, rfl, fun e' he' => (hstep_b e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
  have hslot_map : (∀ x v', Ω'.getLocal? x = some (.live v') → ∃ v, Ω.getLocal? x = some (.live v) ∧ (v' = v ∨ ∃ C, v' = C.plug w ∧ v = C.plug v_old)) ∧
      (∀ x v, Ω.getLocal? x = some (.live v) → ∃ v', Ω'.getLocal? x = some (.live v') ∧ (v' = v ∨ ∃ C, v' = C.plug w ∧ v = C.plug v_old)) ∧
      (∀ u v', Ω'.getAnon? u = some v' → ∃ v, Ω.getAnon? u = some v ∧ (v' = v ∨ ∃ C, v' = C.plug w ∧ v = C.plug v_old)) ∧
      (∀ u v, Ω.getAnon? u = some v → ∃ v', Ω'.getAnon? u = some v' ∧ (v' = v ∨ ∃ C, v' = C.plug w ∧ v = C.plug v_old)) := by
    cases t with
    | absHole aid idx C => obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
      exact ⟨fun _ v' h => ⟨v', h, Or.inl rfl⟩, fun _ v h => ⟨v, h, Or.inl rfl⟩, fun _ v' h => ⟨v', h, Or.inl rfl⟩, fun _ v h => ⟨v, h, Or.inl rfl⟩⟩
    | symHole h_u => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · refine ⟨fun x v' h => ?_, fun x v h => ?_, fun _ v' h => ⟨v', h, Or.inl rfl⟩, fun _ v h => ⟨v, h, Or.inl rfl⟩⟩
        · by_cases hxy : x = x₂; · subst hxy; simp [Ω', SymState.getLocal?_setLocal_self] at h; subst h; exact ⟨v₀, hx, Or.inr ⟨C₂, rfl, hrt.symm⟩⟩
          · exact ⟨v', by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using h, Or.inl rfl⟩
        · by_cases hxy : x = x₂; · subst hxy; rw [hx] at h; cases h; exact ⟨C₂.plug w, by simp [Ω', SymState.getLocal?_setLocal_self], Or.inr ⟨C₂, rfl, hrt.symm⟩⟩
          · exact ⟨v, by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using h, Or.inl rfl⟩
      · refine ⟨fun _ v' h => ⟨v', h, Or.inl rfl⟩, fun _ v h => ⟨v, h, Or.inl rfl⟩, fun u v' h => ?_, fun u v h => ?_⟩
        · by_cases huv : u = u₂; · subst huv; simp [Ω', SymState.getAnon?_setAnon_self] at h; subst h; exact ⟨v₀, hu, Or.inr ⟨C₂, rfl, hrt.symm⟩⟩
          · exact ⟨v', by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using h, Or.inl rfl⟩
        · by_cases huv : u = u₂; · subst huv; rw [hu] at h; cases h; exact ⟨C₂.plug w, by simp [Ω', SymState.getAnon?_setAnon_self], Or.inr ⟨C₂, rfl, hrt.symm⟩⟩
          · exact ⟨v, by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using h, Or.inl rfl⟩
  have hhas_mut : ∀ ℓ ty, hasLoanMutAt Ω' ℓ ty → hasLoanMutAt Ω ℓ ty := fun ℓ ty hm => by
    rcases hm with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A', hA', e', he', hsub⟩
    · obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' hx'; exact Or.inl ⟨x, v, hx, hrel.elim (fun h => h ▸ hm) fun ⟨C, rfl, rfl⟩ => ((hpl C).2.2.2.2.1 ℓ ty).mp hm⟩
    · obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' hu'; exact Or.inr (Or.inl ⟨u, v, hu, hrel.elim (fun h => h ▸ hm) fun ⟨C, rfl, rfl⟩ => ((hpl C).2.2.2.2.1 ℓ ty).mp hm⟩)
    · obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'; rcases heb e' he' with h0 | ⟨_, _, _, rfl⟩ | ⟨_, _, ℓ_b, C_in, _, _, hm0, rfl⟩
      · exact Or.inr (Or.inr ⟨A₀, hA₀, e', h0, hsub⟩)
      · rcases hsub with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
      · rcases hsub with h | ⟨_, _, h, hm1⟩ | ⟨_, _, h, _⟩ <;> try cases h; injection h with h1 _; subst h1
        exact Or.inr (Or.inr ⟨A₀, hA₀, _, List.mem_of_getElem? hm0, Or.inr (Or.inl ⟨ℓ_b, C_in.plug v_old, rfl, ((hpl C_in).2.2.2.2.1 ℓ ty).mp hm1⟩)⟩)
  refine ⟨hstat, hshr_rw, hmut_rw, ?_, hhas_mut, ?_, ?_, ?_, ?_⟩
  · rintro ℓ ⟨h1, A', hA', hce, hcb⟩; obtain ⟨A₀, hA₀, _, hce0, heb⟩ := habs_map_back hA'
    obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp hcb; refine ⟨h1, A₀, hA₀, hce0 ▸ hce, List.any_eq_true.mpr ?_⟩
    rcases heb e' he' with h0 | ⟨_, _, _, rfl⟩ | ⟨_, _, ℓ_b, C_in, _, _, hm0, rfl⟩
    · exact ⟨e', h0, hc'⟩
    · simp [AbsProjEntry.containsBorrowMut] at hc'
    · refine ⟨.borrowMut ℓ_b (C_in.plug v_old), List.mem_of_getElem? hm0, ?_⟩
      simpa [AbsProjEntry.containsBorrowMut, (hpl C_in).2.2.2.1 ℓ] using hc'
  · intro ℓ τ₂ hc; simp only [loanMutEraseTyCompat, Bool.and_eq_true, List.all_eq_true] at hc ⊢; refine ⟨⟨fun ⟨x, s⟩ hm => ?_, fun ⟨u, v'⟩ hm => ?_⟩, fun A' hA' => List.all_eq_true.mpr fun e' he' => ?_⟩
    · cases s with | dead _ => rfl | live v' =>
      obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' ((Ω'.getLocal?_eq_some_iff_mem_toList x (.live v')).mpr hm)
      have h0 := hc.1.1 (x, .live v) ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
      exact hrel.elim (fun h => h ▸ h0) fun ⟨C, rfl, rfl⟩ => by dsimp only at h0 ⊢; rw [(hpl C).2.2.2.2.2.1 ℓ τ₂]; exact h0
    · obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' ((Ω'.getAnon?_eq_some_iff_mem_toList u v').mpr hm)
      have h0 := hc.1.2 (u, v) ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
      exact hrel.elim (fun h => h ▸ h0) fun ⟨C, rfl, rfl⟩ => by dsimp only at h0 ⊢; rw [(hpl C).2.2.2.2.2.1 ℓ τ₂]; exact h0
    · obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'; rcases heb e' he' with h0 | ⟨_, _, _, rfl⟩ | ⟨_, _, ℓ_b, C_in, _, _, hm0, rfl⟩
      · exact List.all_eq_true.mp (hc.2 A₀ hA₀) e' h0 | · rfl
      · have h0 := List.all_eq_true.mp (hc.2 A₀ hA₀) (.borrowMut ℓ_b (C_in.plug v_old)) (List.mem_of_getElem? hm0)
        simpa [(hpl C_in).2.2.2.2.2.1 ℓ τ₂] using h0
  · intro ℓ hℓ; rw [mem_allLoans_iff_containsLoan] at hℓ ⊢; rcases hℓ with ⟨x, v', hx', hv⟩ | ⟨u, v', hu', hv⟩ | hst | ⟨A', hA', ha⟩
    · obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' hx'; exact Or.inl ⟨x, v, hx, hrel.elim (fun h => h ▸ hv) fun ⟨C, rfl, rfl⟩ => ((hpl C).1 ℓ) ▸ hv⟩
    · obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' hu'; exact Or.inr (Or.inl ⟨u, v, hu, hrel.elim (fun h => h ▸ hv) fun ⟨C, rfl, rfl⟩ => ((hpl C).1 ℓ) ▸ hv⟩)
    · exact Or.inr (Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hstat] using hst)))
    · obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'; obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp ha
      refine Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ?_⟩)); rcases heb e' he' with h0 | ⟨_, _, _, rfl⟩ | ⟨_, _, ℓ_b, C_in, _, _, hm0, rfl⟩
      · exact ⟨e', h0, hc'⟩ | · simp [AbsProjEntry.containsLoan] at hc'
      · exact ⟨.borrowMut ℓ_b (C_in.plug v_old), List.mem_of_getElem? hm0, by simpa [AbsProjEntry.containsLoan, (hpl C_in).1 ℓ] using hc'⟩
  · intro ℓ h; rcases h with ⟨x, v', hx', hs⟩ | ⟨u, v', hu', hs⟩ | ⟨A', hA', e', he', hs⟩
    · obtain ⟨v, hx, hrel⟩ := hslot_map.1 x v' hx'; exact Or.inl ⟨x, v, hx, hrel.elim (fun h => h ▸ hs) fun ⟨C, rfl, rfl⟩ => ((hpl C).2.2.2.2.2.2 ℓ).mp hs⟩
    · obtain ⟨v, hu, hrel⟩ := hslot_map.2.2.1 u v' hu'; exact Or.inr (Or.inl ⟨u, v, hu, hrel.elim (fun h => h ▸ hs) fun ⟨C, rfl, rfl⟩ => ((hpl C).2.2.2.2.2.2 ℓ).mp hs⟩)
    · obtain ⟨A₀, hA₀, _, _, heb⟩ := habs_map_back hA'; rcases heb e' he' with h0 | ⟨_, _, _, rfl⟩ | ⟨_, _, ℓ_b, C_in, _, _, hm0, rfl⟩
      · exact Or.inr (Or.inr ⟨A₀, hA₀, e', h0, hs⟩) | · cases hs
      · exact Or.inr (Or.inr ⟨A₀, hA₀, _, List.mem_of_getElem? hm0, ((hpl C_in).2.2.2.2.2.2 ℓ).mp hs⟩)
  · intro hwf' ℓ t_l snap ht_l hr_l
    have hhas : (∃ x v C, Ω'.getLocal? x = some (.live v) ∧ C.extract? v = some (.loanShr ℓ snap)) ∨
        (∃ u v C, Ω'.getAnon? u = some v ∧ C.extract? v = some (.loanShr ℓ snap)) ∨
        (∃ B ∈ Ω'.abs, Ω'.findAbs? B.id = some B ∧ ∃ e ∈ B.entries, ∃ v C, e.val? = some v ∧ C.extract? v = some (.loanShr ℓ snap)) := by
      cases t_l with | staticLoan _ _ _ | global _ _ => cases ht_l
      | symHole h_l => obtain ⟨⟨x | u, C'⟩, hr'⟩ := (symHole_read?_disjoint_leaf_iff ht_noShr (fun C₁ C₂ => hdis_shr C₁ C₂ ℓ snap) (fun C₁ C₂ => hdis_shr_b C₁ C₂ ℓ snap) hread hupd).mp ⟨h_l, hr_l⟩
        · simp [SymHole.read?] at hr'; cases hx : Ω₁.getLocal? x <;> simp [hx] at hr'; rename_i sl; cases sl <;> simp at hr'; exact Or.inl ⟨x, _, C', hx, hr'⟩
        · simp [SymHole.read?] at hr'; cases hu : Ω₁.getAnon? u <;> simp [hu] at hr'; exact Or.inr (Or.inl ⟨u, _, C', hu, hr'⟩)
      | absHole aid₀ idx₀ C₀ =>
        simp only [SymReadTarget.read?] at hr_l; cases hfa₀ : Ω.findAbs? aid₀ with | none => simp [hfa₀] at hr_l | some A₀ =>
          rw [hfa₀] at hr_l; cases he₀ : A₀.entries[idx₀]? with | none => simp [he₀] at hr_l | some e₀ =>
            rw [he₀, Option.bind_eq_some_iff] at hr_l; rcases hr_l with ⟨v₀, hv₀, hex₀⟩
            have hA₀_mem := List.mem_of_find?_eq_some hfa₀; have he₀_mem := List.mem_of_getElem? he₀
            have hstep_b : ∀ {B : RegionAbs} {e : AbsProjEntry} {v : SymVal} {C : SymValCtx}, B ∈ Ω'.abs → e ∈ B.entries → e.val? = some v → C.extract? v = some (.loanShr ℓ snap) → _ :=
              fun {B e v C} hB he hv hcx => Or.inr (Or.inr ⟨B, hB, abs_find_of_mem_nodup hwf'.allUniqueAbs hB, e, he, v, C, hv, hcx⟩)
            have hflat_keep : ∀ {es : List AbsProjEntry} {e : AbsProjEntry}, e ∈ es → e.val?.isSome = true → e ∈ es.flatMap fun x => if pred x then rep x else [x] := fun he hvs =>
              List.mem_flatMap.mpr ⟨e, he, by cases hp : pred e <;> [simp [hp]; (obtain ⟨_, _, _, rfl⟩ := hpred e hp; simp [AbsProjEntry.val?] at hvs)]⟩
            cases t with
            | symHole h_u =>
              let B : RegionAbs := { A₀ with entries := A₀.entries.flatMap fun e => if pred e then rep e else [e] }
              have hB : B ∈ Ω'.abs := List.mem_map.mpr ⟨A₀, by rw [SymHole.write?_abs_eq hupd]; exact hA₀_mem, rfl⟩
              exact hstep_b hB (hflat_keep he₀_mem (by simp [hv₀])) hv₀ hex₀
            | absHole aid idx C_t =>
              obtain ⟨A_t, ℓ_b, C_in, hfa_t, rfl, he_t, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C_t rfl) ht_noShr hleaf hupd
              let A₁ := if aid₀ == aid then { A_t with entries := A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w)) } else A₀
              have hA₁ : A₁ ∈ Ω₁.abs := by
                have hp := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa_t (huniq aid rfl)
                by_cases hid : aid₀ = aid
                · subst hid; rw [hfa_t] at hfa₀; injection hfa₀ with rfl; exact hp.symm.subset (.head _)
                · have hne : A₀.id ≠ aid := fun h => hid (findAbs?_id hfa₀ |>.symm.trans h)
                  have hp0 := cntPerm_cons_removeAbs_of_findAbs? hfa_t (huniq aid rfl)
                  have hm0 := hp0.subset hA₀_mem; rw [List.mem_cons] at hm0
                  have hr0 := hm0.resolve_left fun h => hne (h ▸ (findAbs?_id hfa_t).symm)
                  simp only [A₁, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte]; exact hp.symm.subset (.tail _ hr0)
              let B : RegionAbs := { A₁ with entries := A₁.entries.flatMap fun e => if pred e then rep e else [e] }
              have hB : B ∈ Ω'.abs := List.mem_map.mpr ⟨A₁, hA₁, rfl⟩
              by_cases hid : aid₀ = aid
              · subst hid; rw [hfa_t] at hfa₀; injection hfa₀ with rfl; dsimp only [A₁] at hB
                by_cases hix : idx₀ = idx
                · subst hix; rw [he_t] at he₀; injection he₀ with rfl; simp only [AbsProjEntry.val?, Option.some.injEq] at hv₀; subst hv₀
                  cases C₀ with | hole => simp [SymValCtx.extract?] at hex₀ | borrowMut _ C₀' =>
                    simp only [SymValCtx.extract?] at hex₀
                    exact hstep_b hB (hflat_keep (List.getElem?_mem (by simp [List.getElem?_set_self (List.getElem?_isSome.mp (by simp [he_t]))])) rfl) rfl
                      (by simp only [SymValCtx.extract?, SymValCtx.extract?_eq_some_iff]; exact hdis_shr C₀' C_in ℓ snap ht_noShr (SymValCtx.extract?_eq_some_iff.mp hex₀))
                  | _ => simp [SymValCtx.extract?] at hex₀
                · exact hstep_b hB (hflat_keep (List.getElem?_mem (by rw [List.getElem?_set_ne _ _ (Ne.symm hix)]; exact he₀)) (by simp [hv₀])) hv₀ hex₀
              · simp only [A₁, beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hB
                exact hstep_b hB (hflat_keep he₀_mem (by simp [hv₀])) hv₀ hex₀
    have hnd_list : ∀ {xs : List SymVal} {pre : List SymVal} {mid : SymVal} {post : List SymVal},
        xs = pre ++ mid :: post → (findLoanShrInVal? ℓ mid).isSome = true → (findLoanShrInList? ℓ xs).isSome = true := by
      intro xs pre mid post rfl hm; induction pre with | nil => obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hm; simp [findLoanShrInList?, hC]
      | cons x xs ih => simp only [List.cons_append, findLoanShrInList?]; cases findLoanShrInVal? ℓ x <;> [simp [ih]; rfl]
    have hf_some : ∃ t', findLoanShr? Ω' ℓ = some t' := by
      unfold findLoanShr?; split; · exact ⟨_, rfl⟩ | · split; · exact ⟨_, rfl⟩ | · split; · exact ⟨_, rfl⟩ | ·
        exfalso; rename_i hn1 hn2 hn3; rcases hhas with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, hfb, e, he, v, C, hv, hex⟩
        · have hf := List.findSome?_eq_none_iff.mp hn1 (x, .live v) ((Ω'.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
          dsimp only at hf; rw [hx] at hf; have hs := findLoanShrInVal?_isSome_of_extract ℓ snap C v hex; obtain ⟨_, hC⟩ := Option.isSome_iff_exists.mp hs; simp [hC] at hf
        · have hf := List.findSome?_eq_none_iff.mp hn2 (u, v) ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)
          dsimp only at hf; rw [hu] at hf; have hs := findLoanShrInVal?_isSome_of_extract ℓ snap C v hex; obtain ⟨_, hC⟩ := Option.isSome_iff_exists.mp hs; simp [hC] at hf
        · have hf := List.findSome?_eq_none_iff.mp hn3 B hB; dsimp only at hf; rw [hfb] at hf; simp only [Option.map_eq_none_iff] at hf
          have hs := findLoanShrInVal?_isSome_of_extract ℓ snap C v hex; generalize B.entries = es at he hf
          revert hf; generalize (0 : Nat) = idx₀; intro hf; induction es generalizing idx₀ with | nil => cases he | cons e' rest ih =>
            conv at hf => lhs; whnf; rcases List.mem_cons.mp he with rfl | htl
            · obtain ⟨_, hC⟩ := Option.isSome_iff_exists.mp hs; simp [hv, hC] at hf
            · cases hv' : e'.val? <;> simp [hv'] at hf; · exact ih htl (idx₀ + 1) hf | · cases hc : findLoanShrInVal? ℓ _ <;> simp [hc] at hf; exact ih htl (idx₀ + 1) hf
    obtain ⟨t', ht'⟩ := hf_some
    have huniq_le := (nodup_iff_count_le_one Ω'.allLoanDefs).mp hwf'.uniqueLoanDefs ℓ; rw [SymState.count_allLoanDefs_eq Ω' ℓ] at huniq_le
    have hle_pos : 1 ≤ (Ω'.locals.toList.flatMap (fun p => p.2.shrLoans)).count ℓ + (Ω'.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ + (Ω'.abs.flatMap shrLoansInAbs).count ℓ := by
      rcases hhas with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, _, e, he, v, C, hv, hex⟩
      · have h1 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (by rw [← SymValCtx.extract?_eq_some_iff.mp hex]; simp [SymVal.containsLoanShr]))
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) ((Ω'.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
        have h3 : (Ω'.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ = (Ω'.locals.toList.map fun p => p.2.shrLoans.count ℓ).sum := by simp [count_flatMap_eq_sum]
        omega
      · have h1 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (by rw [← SymValCtx.extract?_eq_some_iff.mp hex]; simp [SymVal.containsLoanShr]))
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) ((Ω'.getAnon?_eq_some_iff_mem_toList u v).mp hu)
        have h3 : (Ω'.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ = (Ω'.anons.toList.map fun p => (shrLoansInVal p.2).count ℓ).sum := by simp [count_flatMap_eq_sum]
        omega
      · have h1 := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (by rw [← SymValCtx.extract?_eq_some_iff.mp hex]; simp [SymVal.containsLoanShr]))
        have h2 : (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := by cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> simp [shrLoansInAbsEntry]; omega
        have h3 := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he
        have h4 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB
        have h5 : (shrLoansInAbs B).count ℓ = (B.entries.map fun e₀ => (shrLoansInAbsEntry e₀).count ℓ).sum := by rw [shrLoansInAbs, count_flatMap_eq_sum]
        have h6 : (Ω'.abs.flatMap shrLoansInAbs).count ℓ = (Ω'.abs.map fun B₀ => (shrLoansInAbs B₀).count ℓ).sum := by simp [count_flatMap_eq_sum]
        omega
    rcases findLoanShr?_sound ht' with ⟨ht'_hole, snap', hr'⟩ | ⟨staticTy, hst', _⟩
    · refine ⟨t', ht', ht'_hole, ?_⟩
      suffices hsn : snap' = snap from hsn ▸ hr'
      have hroot : ∀ t₀ s₀, t₀.isHoleTarget = true → t₀.read? Ω' = some (.loanShr ℓ s₀) →
          ∃ tag : LocalId ⊕ LLBC.Unnamed ⊕ AbsProjEntry, ∃ v C,
            (match tag with | .inl x => Ω'.getLocal? x = some (.live v) | .inr (.inl u) => Ω'.getAnon? u = some v
              | .inr (.inr e) => ∃ B ∈ Ω'.abs, e ∈ B.entries ∧ e.val? = some v) ∧ C.extract? v = some (.loanShr ℓ s₀) := fun t₀ s₀ ht₀ hr₀ => by
        cases t₀ with | staticLoan _ _ _ | global _ _ => cases ht₀ | symHole h₀ => cases h₀ with
          | localHole x C => simp [SymReadTarget.read?, SymHole.read?] at hr₀; cases hx : Ω'.getLocal? x <;> simp [hx] at hr₀; rename_i sl; cases sl with | dead _ => simp at hr₀ | live _ => exact ⟨.inl x, _, C, hx, hr₀⟩
          | anonHole u C => simp [SymReadTarget.read?, SymHole.read?] at hr₀; cases hu : Ω'.getAnon? u <;> simp [hu] at hr₀; exact ⟨.inr (.inl u), _, C, hu, hr₀⟩
        | absHole aid idx C => simp [SymReadTarget.read?] at hr₀; cases hf : Ω'.findAbs? aid <;> simp [hf] at hr₀; rename_i B
          cases he : B.entries[idx]? <;> simp [he] at hr₀; rcases Option.bind_eq_some_iff.mp hr₀ with ⟨v, hv, hex⟩
          exact ⟨.inr (.inr _), v, C, ⟨B, List.mem_of_find?_eq_some hf, List.mem_of_getElem? he, hv⟩, hex⟩
      obtain ⟨tag₁, v₁, C₁, hm₁, hex₁⟩ := hroot t' snap' ht'_hole hr'
      have ⟨tag₂, v₂, C₂, hm₂, hex₂⟩ : ∃ tag : LocalId ⊕ LLBC.Unnamed ⊕ AbsProjEntry, ∃ v C,
          (match tag with | .inl x => Ω'.getLocal? x = some (.live v) | .inr (.inl u) => Ω'.getAnon? u = some v
            | .inr (.inr e) => ∃ B ∈ Ω'.abs, e ∈ B.entries ∧ e.val? = some v) ∧ C.extract? v = some (.loanShr ℓ snap) := by
        rcases hhas with ⟨x, v, C, hx, hex⟩ | ⟨u, v, C, hu, hex⟩ | ⟨B, hB, _, e, he, v, C, hv, hex⟩
        · exact ⟨.inl x, v, C, hx, hex⟩
        · exact ⟨.inr (.inl u), v, C, hu, hex⟩
        · exact ⟨.inr (.inr e), v, C, ⟨B, hB, he, hv⟩, hex⟩
      have hc1 : 1 ≤ (shrLoansInVal v₁).count ℓ := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v₁).mpr (by rw [← SymValCtx.extract?_eq_some_iff.mp hex₁]; simp [SymVal.containsLoanShr]))
      have hc2 : 1 ≤ (shrLoansInVal v₂).count ℓ := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v₂).mpr (by rw [← SymValCtx.extract?_eq_some_iff.mp hex₂]; simp [SymVal.containsLoanShr]))
      have hma : ∀ {e v}, e.val? = some v → (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := fun {e v} hv => by
        cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> simp [shrLoansInAbsEntry]; omega
      have hc_loc := (count_flatMap_eq_sum (Ω'.locals.toList) (fun p => p.2.shrLoans) ℓ)
      have hc_an := (count_flatMap_eq_sum (Ω'.anons.toList) (fun p => shrLoansInVal p.2) ℓ)
      have hc_abs := (count_flatMap_eq_sum Ω'.abs shrLoansInAbs ℓ)
      rcases tag₁ with x₁ | u₁ | e₁ <;> rcases tag₂ with x₂ | u₂ | e₂
      · have hm₁' := (Ω'.getLocal?_eq_some_iff_mem_toList x₁ _).mp hm₁; have hm₂' := (Ω'.getLocal?_eq_some_iff_mem_toList x₂ _).mp hm₂
        by_cases h : x₁ = x₂
        · subst h; dsimp at hm₁ hm₂; rw [hm₁] at hm₂; cases hm₂; have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) hm₁'
          exact shrLoansInVal_unique_snap C₁ C₂ v₁ snap' snap (by dsimp at hc_loc; omega) hex₁ hex₂
        · have h2 := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) hm₁' hm₂' (by intro he; cases he; exact h rfl); dsimp at hc_loc; omega
      · have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) ((Ω'.getLocal?_eq_some_iff_mem_toList x₁ _).mp hm₁)
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) ((Ω'.getAnon?_eq_some_iff_mem_toList u₂ _).mp hm₂); dsimp at hc_loc hc_an; omega
      · rcases hm₂ with ⟨B₂, hB₂, he₂, hv₂⟩; have := hma hv₂; have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) ((Ω'.getLocal?_eq_some_iff_mem_toList x₁ _).mp hm₁)
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₂; have h3 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB₂
        have hcB := count_flatMap_eq_sum B₂.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcB; dsimp at hc_loc hc_abs; omega
      · have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) ((Ω'.getAnon?_eq_some_iff_mem_toList u₁ _).mp hm₁)
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) ((Ω'.getLocal?_eq_some_iff_mem_toList x₂ _).mp hm₂); dsimp at hc_loc hc_an; omega
      · have hm₁' := (Ω'.getAnon?_eq_some_iff_mem_toList u₁ _).mp hm₁; have hm₂' := (Ω'.getAnon?_eq_some_iff_mem_toList u₂ _).mp hm₂
        by_cases h : u₁ = u₂
        · subst h; dsimp at hm₁ hm₂; rw [hm₁] at hm₂; cases hm₂; have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) hm₁'
          exact shrLoansInVal_unique_snap C₁ C₂ v₁ snap' snap (by dsimp at hc_an; omega) hex₁ hex₂
        · have h2 := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) hm₁' hm₂' (by intro he; cases he; exact h rfl); dsimp at hc_an; omega
      · rcases hm₂ with ⟨B₂, hB₂, he₂, hv₂⟩; have := hma hv₂; have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) ((Ω'.getAnon?_eq_some_iff_mem_toList u₁ _).mp hm₁)
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₂; have h3 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB₂
        have hcB := count_flatMap_eq_sum B₂.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcB; dsimp at hc_an hc_abs; omega
      · rcases hm₁ with ⟨B₁, hB₁, he₁, hv₁⟩; have := hma hv₁; have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LocalId × LocalSlot => p.2.shrLoans.count ℓ) ((Ω'.getLocal?_eq_some_iff_mem_toList x₂ _).mp hm₂)
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₁; have h3 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB₁
        have hcB := count_flatMap_eq_sum B₁.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcB; dsimp at hc_loc hc_abs; omega
      · rcases hm₁ with ⟨B₁, hB₁, he₁, hv₁⟩; have := hma hv₁; have h1 := ProjCoverageWF.cntLe_sum_of_mem (f := fun p : LLBC.Unnamed × SymVal => (shrLoansInVal p.2).count ℓ) ((Ω'.getAnon?_eq_some_iff_mem_toList u₂ _).mp hm₂)
        have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₁; have h3 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB₁
        have hcB := count_flatMap_eq_sum B₁.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcB; dsimp at hc_an hc_abs; omega
      · rcases hm₁ with ⟨B₁, hB₁, he₁, hv₁⟩; rcases hm₂ with ⟨B₂, hB₂, he₂, hv₂⟩; by_cases hB : B₁ = B₂
        · subst hB; have hcB := count_flatMap_eq_sum B₁.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcB; have h4 := ProjCoverageWF.cntLe_sum_of_mem (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB₁
          by_cases heq : e₁ = e₂
          · subst heq; rw [hv₁] at hv₂; cases hv₂; have h2 := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₁; have := hma hv₁
            exact shrLoansInVal_unique_snap C₁ C₂ v₁ snap' snap (by dsimp at hc_abs; omega) hex₁ hex₂
          · have h2 := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₁ he₂ heq; have m1 := hma hv₁; have m2 := hma hv₂; dsimp at hc_abs; omega
        · have h4 := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := fun B₀ => (shrLoansInAbs B₀).count ℓ) hB₁ hB₂ hB
          have h2a := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₁; have h2b := ProjCoverageWF.cntLe_sum_of_mem (f := fun e₀ => (shrLoansInAbsEntry e₀).count ℓ) he₂
          have hcBa := count_flatMap_eq_sum B₁.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcBa; have hcBb := count_flatMap_eq_sum B₂.entries shrLoansInAbsEntry ℓ; rw [← shrLoansInAbs] at hcBb
          have m1 := hma hv₁; have m2 := hma hv₂; dsimp at hc_abs; omega
    · simp [hst'] at huniq_le; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
mutual
  private theorem evalSymVal_replaceWithVal_pres {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
      (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
      (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) → ∀ σ, snap.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ₁ v τ a → (∀ σ, v.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) →
        (∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ₂ v τ a
    | _, _, _, .bool b, _, _ => .bool b | _, _, _, .uint u n u' h, _, _ => .uint u n u' h | _, _, _, .sint i n i' h, _, _ => .sint i n i' h
    | _, _, _, .char c, _, _ => .char c | _, _, _, .fnDef hf he, _, _ => .fnDef hf he | _, _, _, .boxDerefPtr ht he, _, _ => .boxDerefPtr ht he
    | _, _, _, .sym hg ht he, hΓ, _ => .sym (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) ht he
    | _, _, _, .symB hg ht he, hΓ, _ => .symB (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) ht he
    | _, _, _, .symSliceAsArray hg ht he, hΓ, _ => .symSliceAsArray (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) ht he
    | _, _, _, .symBSliceAsArray hg ht he, hΓ, _ => .symBSliceAsArray (by rw [hΓ _ (by simp [SymVal.containsSym]) _]; exact hg) ht he
    | _, _, _, .box hi, hΓ, hst => .box (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn hi (fun s hs => hΓ s (by simpa [SymVal.containsSym] using hs)) hst)
    | _, _, _, .borrowMut hi, hΓ, hst => .borrowMut (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn hi (fun s hs => hΓ s (by simpa [SymVal.containsSym] using hs)) hst)
    | _, _, _, .borrowShrLocal (ℓ := ℓ) (snap := snap) _ ht hr hs, _, hst => by
      obtain ⟨t', hf', ht', hr'⟩ := hfind ht hr
      exact .borrowShrLocal hf' ht' hr' (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn hs (hsn snap ⟨ℓ, _, ht, hr⟩) hst)
    | _, _, _, .borrowRes (ℓ := ℓ) (snap := snap) _ ht hr hs, _, hst => by
      obtain ⟨t', hf', ht', hr'⟩ := hfind ht hr
      exact .borrowRes hf' ht' hr' (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn hs (hsn snap ⟨ℓ, _, ht, hr⟩) hst)
    | _, _, _, .borrowShrStatic h1 h2 h3 h4, _, _ => .borrowShrStatic h1 h2 h3 h4
    | _, _, _, .borrowShrDynStatic h1 h2 h3 h4 h5, _, hst => .borrowShrDynStatic ((hstat_eq _).trans h1) h2 (by rw [hst]; exact h3) h4 h5
    | _, _, _, .loanShr hs, hΓ, hst => .loanShr (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn hs (fun s hs' => hΓ s (by simpa [SymVal.containsSym] using hs')) hst)
    | _, _, _, .array ht hl he, hΓ, hst => .array ht hl (evalSymValList_replaceWithVal_pres hstat_eq hfind hsn he (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst)
    | _, _, _, .slice ht he, hΓ, hst => .slice ht (evalSymValList_replaceWithVal_pres hstat_eq hfind hsn he (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst)
    | _, _, _, .arrayAsSlice ht he, hΓ, hst => .arrayAsSlice ht (evalSymValList_replaceWithVal_pres hstat_eq hfind hsn he (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst)
    | _, _, _, .sliceAsArray ht hl he, hΓ, hst => .sliceAsArray ht hl (evalSymValList_replaceWithVal_pres hstat_eq hfind hsn he (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst)
    | _, _, _, .tuple ht he ha, hΓ, hst => .tuple (evalSymValTuple_replaceWithVal_pres hstat_eq hfind hsn ht (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst) he ha
    | _, _, _, .pattern hb he, hΓ, hst => .pattern (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn hb hΓ hst) he
    | _, _, _, .structAdt hf ht hp, hΓ, hst => .structAdt hf (evalSymValTuple_replaceWithVal_pres hstat_eq hfind hsn ht (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst) hp
    | _, _, _, .enumAdt hf ht hp, hΓ, hst => .enumAdt hf (evalSymValTuple_replaceWithVal_pres hstat_eq hfind hsn ht (fun e h s hs => hΓ s (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, h, hs⟩)) hst) hp
  private theorem evalSymValList_replaceWithVal_pres {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
      (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
      (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) → ∀ σ, snap.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) :
      ∀ {es : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        EvalSymValList krate opaqueAdts ctx sglobSig Ω Γ₁ es elemTy as' → (∀ e ∈ es, ∀ σ, e.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) →
        (∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) →
        EvalSymValList krate opaqueAdts ctx sglobSig Ω' Γ₂ es elemTy as'
    | _, _, _, .nil _, _, _ => .nil _
    | _, _, _, .cons h1 h2, hΓ, hst => .cons (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn h1 (hΓ _ (.head _)) hst) (evalSymValList_replaceWithVal_pres hstat_eq hfind hsn h2 (fun g hg => hΓ g (.tail _ hg)) hst)
  private theorem evalSymValTuple_replaceWithVal_pres {opaqueAdts : List TypeDeclId}
      {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω Ω' : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hstat_eq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
      (hfind : ∀ {ℓ : LLBC.Loan} {t : SymReadTarget} {snap : SymVal}, t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
        ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
      (hsn : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t : SymReadTarget), t.isHoleTarget = true ∧ t.read? Ω = some (.loanShr ℓ snap)) → ∀ σ, snap.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ₁ vs τs tup → (∀ v ∈ vs, ∀ σ, v.containsSym σ = true → ∀ τ₀, Γ₂ σ τ₀ = Γ₁ σ τ₀) →
        (∀ ℓ τ₀, Γ₂.stat ℓ τ₀ = Γ₁.stat ℓ τ₀) →
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω' Γ₂ vs τs tup
    | _, _, _, .nil, _, _ => .nil
    | _, _, _, .single h1, hΓ, hst => .single (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn h1 (hΓ _ (.head _)) hst)
    | _, _, _, .cons h1 h2, hΓ, hst => .cons (evalSymVal_replaceWithVal_pres hstat_eq hfind hsn h1 (hΓ _ (.head _)) hst) (evalSymValTuple_replaceWithVal_pres hstat_eq hfind hsn h2 (fun g hg => hΓ g (.tail _ hg)) hst)
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem valFracSums_plug_congr (ownsSnap : LLBC.Loan → Bool) (Γ_symB Γ_symB' : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) {v_old w : SymVal}
    (h0o : ∀ F₀, valShrFracSum ownsSnap L F₀ ℓ_p v_old = 0 ∧ valResFracSum ownsSnap L F₀ ℓ_p v_old = 0)
    (h0w : ∀ F₀, valShrFracSum ownsSnap L F₀ ℓ_p w = 0 ∧ valResFracSum ownsSnap L F₀ ℓ_p w = 0)
    (hsb_eq : valSymBShrFracSum ownsSnap Γ_symB' L ℓ_p w = valSymBShrFracSum ownsSnap Γ_symB L ℓ_p v_old) :
    ∀ (C : SymValCtx) (F : BorShrFracMap),
      C.insideLoanShr = false → (∀ s ∈ symBsInCtx C, Γ_symB'.get? s = Γ_symB.get? s) →
      valShrFracSum ownsSnap L F ℓ_p (C.plug w) = valShrFracSum ownsSnap L F ℓ_p (C.plug v_old) ∧
      valResFracSum ownsSnap L F ℓ_p (C.plug w) = valResFracSum ownsSnap L F ℓ_p (C.plug v_old) ∧
      valSymBShrFracSum ownsSnap Γ_symB' L ℓ_p (C.plug w) = valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug v_old) := by
  have hsumL_rep : ∀ (f : Nat → SymVal → Rat) (fl : Nat → List SymVal → Rat),
      (∀ k x xs, fl k (x :: xs) = f k x + fl (k + 1) xs) →
      ∀ (k : Nat) (pre : List SymVal) (a b : SymVal) (post : List SymVal), f (k + pre.length) a = f (k + pre.length) b →
      fl k (pre ++ a :: post) = fl k (pre ++ b :: post) := fun f fl hrec k pre a b post hab => by
    induction pre generalizing k with
    | nil => simp only [List.nil_append, hrec]; exact congrArg (· + fl (k + 1) post) (by simpa using hab)
    | cons p ps ih => simp only [List.cons_append, hrec]; rw [ih (k + 1) ((by omega : k + 1 + ps.length = k + (ps.length + 1)) ▸ hab)]
  have hsbL_split : ∀ (Γ₀ : SymBValEnv) (pre : List SymVal) (mid : SymVal) (post : List SymVal),
      valSymBShrFracSumList ownsSnap Γ₀ L ℓ_p (pre ++ mid :: post) =
        valSymBShrFracSumList ownsSnap Γ₀ L ℓ_p pre + valSymBShrFracSum ownsSnap Γ₀ L ℓ_p mid +
          valSymBShrFracSumList ownsSnap Γ₀ L ℓ_p post := by
    intro Γ₀ pre mid post; induction pre with
    | nil => simp only [List.nil_append]; conv_rhs => rw [valSymBShrFracSumList.eq_def]; simp
    | cons p ps ih =>
      simp only [List.cons_append]
      rw [valSymBShrFracSumList.eq_def]
      conv_rhs => arg 1; arg 1; rw [valSymBShrFracSumList.eq_def]
      dsimp only; rw [ih]; linarith
  have hsbL_congr : ∀ (xs : List SymVal), (∀ x ∈ xs, ∀ s, x.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s) →
      valSymBShrFracSumList ownsSnap Γ_symB' L ℓ_p xs = valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p xs := by
    intro xs hx; induction xs with | nil => simp [valSymBShrFracSumList.eq_def] | cons x xs ih =>
      rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def,
        valSymBShrFracSum_congr_symB ownsSnap L ℓ_p x (hx x (.head _)), ih fun z hz => hx z (.tail _ hz)]
  intro C; induction C with
  | hole => intro F _ _; exact ⟨(h0w F).1.trans (h0o F).1.symm, (h0w F).2.trans (h0o F).2.symm, hsb_eq⟩
  | box C_i ih | borrowMut _ C_i ih =>
    intro F hns hsb; have h1 := ih F.atInner hns (by simpa [symBsInCtx, collectInCtx] using hsb)
    exact ⟨by simp [SymValCtx.plug, valShrFracSum.eq_def, h1.1], by simp [SymValCtx.plug, valResFracSum.eq_def, h1.2.1], by simp [SymValCtx.plug, valSymBShrFracSum.eq_def, h1.2.2]⟩
  | loanShr _ _ => intro _ hns _; simp [SymValCtx.insideLoanShr] at hns
  | tuple pre C_i post ih | variant _ _ _ pre C_i post ih | array _ pre C_i post ih | slice _ pre C_i post ih =>
    intro F hns hsb
    have hpre_b : ∀ x ∈ pre, ∀ s, x.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s := fun x hx s hs => hsb s (by simp [symBsInCtx, collectInCtx]; exact Or.inl ⟨x, hx, hs⟩)
    have hpost_b : ∀ x ∈ post, ∀ s, x.containsSymB s = true → Γ_symB'.get? s = Γ_symB.get? s := fun x hx s hs => hsb s (by simp [symBsInCtx, collectInCtx]; exact Or.inr (Or.inr ⟨x, hx, hs⟩))
    have hi := ih (F.atIdx pre.length) hns (fun s hs => hsb s (by simp [symBsInCtx, collectInCtx]; tauto))
    have heq1 : valShrFracSumList ownsSnap L F ℓ_p 0 (pre ++ C_i.plug w :: post) = valShrFracSumList ownsSnap L F ℓ_p 0 (pre ++ C_i.plug v_old :: post) :=
      hsumL_rep (fun k x => valShrFracSum ownsSnap L (F.atIdx k) ℓ_p x) (valShrFracSumList ownsSnap L F ℓ_p) (fun _ _ _ => valShrFracSumList.eq_def ..) 0 pre (C_i.plug w) (C_i.plug v_old) post (by simpa using hi.1)
    have heq2 : valResFracSumList ownsSnap L F ℓ_p 0 (pre ++ C_i.plug w :: post) = valResFracSumList ownsSnap L F ℓ_p 0 (pre ++ C_i.plug v_old :: post) :=
      hsumL_rep (fun k x => valResFracSum ownsSnap L (F.atIdx k) ℓ_p x) (valResFracSumList ownsSnap L F ℓ_p) (fun _ _ _ => valResFracSumList.eq_def ..) 0 pre (C_i.plug w) (C_i.plug v_old) post (by simpa using hi.2.1)
    have heq3 : valSymBShrFracSumList ownsSnap Γ_symB' L ℓ_p (pre ++ C_i.plug w :: post) = valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p (pre ++ C_i.plug v_old :: post) := by
      rw [hsbL_split Γ_symB' pre (C_i.plug w) post, hsbL_split Γ_symB pre (C_i.plug v_old) post, hsbL_congr pre hpre_b, hsbL_congr post hpost_b, hi.2.2]
    exact ⟨by simp [SymValCtx.plug, valShrFracSum.eq_def, heq1], by simp [SymValCtx.plug, valResFracSum.eq_def, heq2], by simp [SymValCtx.plug, valSymBShrFracSum.eq_def, heq3]⟩

/-! ### `.symB` Bridge Lemmas (`ExpandSymBEnvCoherent`, `SymBExpandEntryReady`, Plain Alignment) -/

def symValNoSlice : SymVal → Bool
  | .slice _ _ => false | .sym _ (.slice _) => false | .symB _ (.slice _) => false
  | .box inner | .borrowMut _ inner | .loanShr _ inner => symValNoSlice inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs => fs.attach.all fun ⟨f, hf⟩ =>
    have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
    symValNoSlice f
  | _ => true
termination_by v => sizeOf v

def symTyNoSlice : SymTy → Bool
  | .slice _ => false
  | .box i | .ref _ i _ | .array i _ | .pattern i _ => symTyNoSlice i
  | .tuple ts => ts.attach.all fun ⟨t, ht⟩ =>
    have : sizeOf t < sizeOf ts := list_mem_sizeOf_lt ht
    symTyNoSlice t
  | .adt id rs ts cs trs => ts.attach.all fun ⟨t, ht⟩ =>
    have : sizeOf t < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt ht
    symTyNoSlice t
  | _ => true
termination_by t => sizeOf t

/-- Pure `sc`-level resolver coherence needed to bridge plain `.symB` subfields via `OwnValLoanFrac_evalSymVal_to_hiOwnRel`. -/
structure ExpandSymBEnvCoherent (sc : CharonStateCtx T GF Eff pc krate fd) : Type 2 where
  adtCoh : AdtCodecBridgeCoh sc.opaqueAdts sc.env sc.ctx sc.bridge
  hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → sc.env.resolve? τ₁ = sc.env.resolve? τ₂
  hEraseCoh : ∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true) (hcar : sc.ctx.carrier τ₁ = sc.ctx.carrier τ₂)
    (H : HiTyRel T GF Eff pc) (h₁ : sc.env.resolve? τ₁ = some H) (h₂ : sc.env.resolve? τ₂ = some H) (a₁ : sc.ctx.carrier τ₁) (b : H.HiTy),
    sc.bridge.rel τ₁ H h₁ a₁ b → sc.bridge.rel τ₂ H h₂ (cast hcar a₁) b
  hPatternTy : ∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
    sc.env.resolve? base = some H_b → sc.env.resolve? (.pattern base pat) = some H_p → H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty
  hTupResolves : ∀ elems H, elems ≠ [] → sc.env.resolve? (.tuple elems) = some H →
    ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc) (br : TupleSemBridge pc fs tupSem),
      H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env elems fs
  hStructResolves : ∀ id rs ts cs trs fieldTys H,
    structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (none, fieldTys) →
    sc.env.resolve? (.adt id rs ts cs trs) = some H →
    ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc) (br : TupleSemBridge pc fs tupSem),
      structFieldSymTys? sc.env.krate id rs ts cs trs = some fieldTys ∧ H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved sc.env fieldTys fs
  hEnumResolves : ∀ id vid disc rs ts cs trs vd fieldTys H,
    enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid (some disc) sc.ctx.aliasFuel = some (vd, fieldTys) →
    sc.env.resolve? (.adt id rs ts cs trs) = some H →
    ∃ (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length) (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length),
      (vars[vidFin]).disc = disc ∧ enumVariantFieldSymTys? sc.env.krate id vid disc rs ts cs trs = some fieldTys ∧
      H = enumHiTyRelWithSem vars hne enumSem br ∧ FieldHiListResolved sc.env fieldTys (vars[vidFin]).fields
  resolve_noBorrows : ∀ τ : SymTy, τ.hasBorrows = false → ∃ H : HiTyRel T GF Eff pc, sc.env.resolve? τ = some H
  adt_fields_noBorrows : ∀ id rs ts cs trs var? fieldTys, (SymTy.adt id rs ts cs trs).hasBorrows = false →
    symTyNoSlice (.adt id rs ts cs trs) = true →
    structAdtFields? krate sc.opaqueAdts id rs ts cs trs sc.ctx.aliasFuel = some (var?, fieldTys) →
    ∀ t ∈ fieldTys, t.hasBorrows = false ∧ symTyNoSlice t = true
  enum_fields_noBorrows : ∀ id vid disc rs ts cs trs vd fieldTys, (SymTy.adt id rs ts cs trs).hasBorrows = false →
    symTyNoSlice (.adt id rs ts cs trs) = true →
    enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid (some disc) sc.ctx.aliasFuel = some (vd, fieldTys) →
    ∀ t ∈ fieldTys, t.hasBorrows = false ∧ symTyNoSlice t = true
  enum_fields_eq : ∀ id vid disc rs ts cs trs vd fieldTys,
    enumAdtVariantFields? krate sc.opaqueAdts id rs ts cs trs vid (some disc) sc.ctx.aliasFuel = some (vd, fieldTys) →
    enumVariantFieldSymTys? sc.env.krate id vid disc rs ts cs trs = some fieldTys
  resolve_pattern_eq : ∀ base pat, sc.env.resolve? (.pattern base pat) = sc.env.resolve? base
  aliasFuel_eq : sc.ctx.aliasFuel = 16

/-- Entry-shape & subfield readiness for `expandSymB{Box,Tuple,Struct}` on `.symB σ ty_old` (`[P1-EAT-1]` fixed: zipped subfields, `complSyms` check, no `symValNoLitTuple` restriction). -/
def SymBExpandEntryReady (Ω : SymState) (Γ_symB : SymBValEnv) (complSyms : List SymId)
    (σ : SymId) (ty_old : SymTy) (var? : Option (VariantId × Int)) (subTys : List SymTy) (newSyms : List SymId) : Prop :=
  (∀ s₀ e₀, (Ω.containsSymB s₀ ∨ s₀ ∈ complSyms) → Γ_symB.get? s₀ = some e₀ → ∀ s ∈ newSyms, e₀.valSym.containsSym s = false) ∧
  ∀ e : SymBValEntry, Γ_symB.get? σ = some e →
    e.origTy = ty_old ∧
    match ty_old, var? with
    | .box innerTy, _ => subTys = [innerTy] ∧ ∃ inner : SymVal, e.valSym = .box inner ∧
        (innerTy.hasBorrows = false → inner.isPlain = true ∧ boxDerefPtrPlacesInVal inner = [] ∧
          symValNoSlice inner = true ∧ symTyNoSlice innerTy = true ∧
          ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ inner → SymStateContainsEnvSymTy Ω σ₀ τ₀)
    | .tuple _, _ => ∃ fs : List SymVal, e.valSym = .tuple fs ∧ fs.length = subTys.length ∧
        ∀ p ∈ fs.zip subTys, let f := p.1; let ty := p.2;
          ty.hasBorrows = false → f.isPlain = true ∧ boxDerefPtrPlacesInVal f = [] ∧
            symValNoSlice f = true ∧ symTyNoSlice ty = true ∧
            ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ f → SymStateContainsEnvSymTy Ω σ₀ τ₀
    | .adt _ _ _ _ _, none => ∃ fs : List SymVal, e.valSym = .tuple fs ∧ fs.length = subTys.length ∧
        ∀ p ∈ fs.zip subTys, let f := p.1; let ty := p.2;
          ty.hasBorrows = false → f.isPlain = true ∧ boxDerefPtrPlacesInVal f = [] ∧
            symValNoSlice f = true ∧ symTyNoSlice ty = true ∧
            ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ f → SymStateContainsEnvSymTy Ω σ₀ τ₀
    | .adt id _ _ _ _, some (vid, disc) => ∃ fs : List SymVal, e.valSym = .variant id vid disc fs ∧ fs.length = subTys.length ∧
        ∀ p ∈ fs.zip subTys, let f := p.1; let ty := p.2;
          ty.hasBorrows = false → f.isPlain = true ∧ boxDerefPtrPlacesInVal f = [] ∧
            symValNoSlice f = true ∧ symTyNoSlice ty = true ∧
            ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ f → SymStateContainsEnvSymTy Ω σ₀ τ₀
    | _, _ => False

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem evalSymValTuple_adts_of_symB {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {Γ_l1 : SymValEnv ctx} :
    (∀ {fs elemTys} {a_tup : ctx.carrier (.tuple elemTys)},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ_l1 (.tuple fs) (.tuple elemTys) a_tup →
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ_l1 fs elemTys (cast (ctx.carrier_tuple elemTys) a_tup)) ∧
    (∀ {id rs ts cs trs fieldTys fs} {a_adt : ctx.carrier (.adt id rs ts cs trs)},
      structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (none, fieldTys) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ_l1 (.tuple fs) (.adt id rs ts cs trs) a_adt →
      ∃ tup, ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt = some tup ∧
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ_l1 fs fieldTys tup) ∧
    (∀ {id rs ts cs trs vid disc fieldTys fs} {a_adt : ctx.carrier (.adt id rs ts cs trs)},
      structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (some (vid, disc), fieldTys) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ_l1 (.variant id vid disc fs) (.adt id rs ts cs trs) a_adt →
      ∃ disc' tup, ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt = some (vid, disc', ⟨fieldTys, tup⟩) ∧
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ_l1 fs fieldTys tup) := by
  refine ⟨fun {fs elemTys a_tup} hev => ?_, fun {id rs ts cs trs fieldTys fs a_adt} hf hev => ?_,
    fun {id rs ts cs trs vid disc fieldTys fs a_adt} hf hev => ?_⟩
  · cases hev with | tuple ht he ha => subst ha; simp [ht]
  · cases hev with | structAdt h1 ht hpk => rw [h1] at hf; cases hf; exact ⟨_, ctx.adtCodec.struct_roundtrip _ _ _ _ _ _ _ _ hpk, ht⟩
  · cases hev with | enumAdt h1 ht hpk =>
      have hadt_ev : ∃ vd, enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel = some (vd, fieldTys) := by
        dsimp only [structAdtFields?] at hf
        split at hf
        · cases hf
        · dsimp only [bind, Option.bind] at hf
          cases htd : (krate.typeDecls[id]?).join with
          | none => rw [htd] at hf; cases hf
          | some td =>
            rw [htd] at hf; dsimp only at hf
            split at hf
            · cases hf
            · split at hf
              · cases hf
              · cases hkind : td.kind with
                | Enum vs =>
                  rw [hkind] at hf
                  cases vs with
                  | nil => cases hf
                  | cons vd tl =>
                    cases tl with
                    | cons _ _ => cases hf
                    | nil =>
                      dsimp only at hf
                      split at hf
                      · cases hf
                      · exact ⟨vd, by
                          simp only [enumAdtVariantFields?]
                          split; · contradiction
                          simp only [bind, Option.bind, htd]; split; · contradiction
                          split; · contradiction
                          simp only [hkind, *]⟩
                | Struct fields =>
                  rw [hkind] at hf; dsimp only at hf; split at hf <;> cases hf
                | _ => rw [hkind] at hf; cases hf
      obtain ⟨vd, hvd⟩ := hadt_ev; rw [hvd] at h1; injection h1 with h1'; cases h1'
      obtain ⟨disc', hunp⟩ := ctx.adtCodec.variant_roundtrip id rs ts cs trs vid _ _ _ hpk
      exact ⟨disc', _, hunp, ht⟩

theorem ownValLoanFrac_stripPatterns_mpr {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F : BorShrFracMap}
    (w : SymVal) (hw : (∀ σ τ₀, w ≠ .sym σ τ₀ ∧ w ≠ .symB σ τ₀) ∧ (∀ ℓ sn, w ≠ .loanShr ℓ sn) ∧ (∀ τ₀, w ≠ .ignored τ₀) ∧ (∀ b, w ≠ .bot b) ∧ (∀ ℓ τ₀, w ≠ .loanMut ℓ τ₀)) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      OwnValLoanFrac env L Γ Γ_symB S γt F w (ovsStripPatternsCore τ) v_llbc ⊢@{IProp GF} OwnValLoanFrac env L Γ Γ_symB S γt F w τ v_llbc
  | .pattern base pat, v_llbc =>
    have hnot : ∀ t ℓ σ snap, w ≠ .bot t ∧ w ≠ .loanMut ℓ t ∧ w ≠ .ignored t ∧
        w ≠ .sym σ t ∧ w ≠ .symB σ t ∧ w ≠ .loanShr ℓ snap := fun t ℓ σ snap =>
      ⟨hw.2.2.2.1 t, hw.2.2.2.2 ℓ t, hw.2.2.1 t, (hw.1 σ t).1, (hw.1 σ t).2, hw.2.1 ℓ snap⟩
    (ownValLoanFrac_stripPatterns_mpr w hw base v_llbc).trans (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F w base pat v_llbc hnot).2
  | .scalar _, _ | .tuple _, _ | .array _ _, _ | .slice _, _ | .adt _ _ _ _ _, _ | .box _, _
  | .ref _ _ _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .traitType _ _, _ | .never, _ => .rfl

theorem ownValLoanFrac_symList_resolve_congr {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F : BorShrFracMap} :
    ∀ (k : Nat) (σs : List SymId) (tys₁ tys₂ : List SymTy) (vs : List LLBCVal),
      σs.length = tys₁.length → tys₁.length = tys₂.length →
      (∀ i (h1 : i < tys₂.length) (h2 : i < tys₁.length), env.resolve? tys₂[i] = env.resolve? tys₁[i]) →
      OwnValLoanFracList env L Γ Γ_symB S γt F k ((σs.zip tys₁).map fun (σ', ty) => .sym σ' ty) tys₁ vs ⊢@{IProp GF}
        OwnValLoanFracList env L Γ Γ_symB S γt F k ((σs.zip tys₁).map fun (σ', ty) => .sym σ' ty) tys₂ vs := by
  intro k σs
  induction σs generalizing k with
  | nil =>
    intro tys₁ tys₂ vs h1 h2 _; cases tys₁ with | cons _ _ => cases h1 | nil =>
      cases tys₂ with | cons _ _ => cases h2 | nil =>
        cases vs with | nil => exact .rfl | cons _ _ =>
          exact (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k _ [] (_ :: _) (by simp)).1.trans (by iintro %hf; cases hf)
  | cons σ σs ih =>
    intro tys₁ tys₂ vs h1 h2 hres
    cases tys₁ with | nil => cases h1 | cons ty₁ tys₁ =>
      cases tys₂ with | nil => cases h2 | cons ty₂ tys₂ =>
        cases vs with
        | nil =>
          refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k _ (ty₁ :: tys₁) [] (by simp only [List.length_map, List.length_zip, h1, List.length_cons, min_self]; omega)).1.trans (by iintro %hf; cases hf)
        | cons v vs =>
          simp only [List.zip_cons_cons, List.map_cons]
          refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k _ _ ty₁ tys₁ v vs).1.trans
            (.trans (BI.sep_mono ?_ (ih (k + 1) tys₁ tys₂ vs (Nat.succ.inj h1) (Nat.succ.inj h2)
              fun i ha hb => hres (i + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb)))
              (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k _ _ ty₂ tys₂ v vs).2)
          have hr := hres 0 (by simp) (by simp)
          unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; rw [hr]; exact .rfl

theorem ownValLoanFrac_stripPatterns_mp {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {F : BorShrFracMap}
    (w : SymVal) (hw : (∀ σ τ₀, w ≠ .sym σ τ₀ ∧ w ≠ .symB σ τ₀) ∧ (∀ ℓ sn, w ≠ .loanShr ℓ sn) ∧ (∀ τ₀, w ≠ .ignored τ₀) ∧ (∀ b, w ≠ .bot b) ∧ (∀ ℓ τ₀, w ≠ .loanMut ℓ τ₀)) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      OwnValLoanFrac env L Γ Γ_symB S γt F w τ v_llbc ⊢@{IProp GF} OwnValLoanFrac env L Γ Γ_symB S γt F w (ovsStripPatternsCore τ) v_llbc
  | .pattern base pat, v_llbc =>
    have hnot : ∀ t ℓ σ snap, w ≠ .bot t ∧ w ≠ .loanMut ℓ t ∧ w ≠ .ignored t ∧
        w ≠ .sym σ t ∧ w ≠ .symB σ t ∧ w ≠ .loanShr ℓ snap := fun t ℓ σ snap =>
      ⟨hw.2.2.2.1 t, hw.2.2.2.2 ℓ t, hw.2.2.1 t, (hw.1 σ t).1, (hw.1 σ t).2, hw.2.1 ℓ snap⟩
    (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F w base pat v_llbc hnot).1.trans (ownValLoanFrac_stripPatterns_mp w hw base v_llbc)
  | .scalar _, _ | .tuple _, _ | .array _ _, _ | .slice _, _ | .adt _ _ _ _ _, _ | .box _, _
  | .ref _ _ _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .traitType _ _, _ | .never, _ => .rfl

private theorem ovsStripPatternsCore_ne_pattern : ∀ τ b p, ovsStripPatternsCore τ ≠ .pattern b p
  | .pattern base _, b, p => ovsStripPatternsCore_ne_pattern base b p
  | .scalar _, _, _ | .tuple _, _, _ | .array _ _, _, _ | .slice _, _, _ | .adt _ _ _ _ _, _, _ | .box _, _, _
  | .ref _ _ _, _, _ | .rawPtr _ _, _, _ | .fnDef _ _, _, _ | .fnPtr _ _, _, _ | .typeVar _, _, _ | .traitType _ _, _, _ | .never, _, _ => by
    simp [ovsStripPatternsCore]

theorem ownValLoanFrac_plain_align {sc : CharonStateCtx T GF Eff pc krate fd} (hbcoh : ExpandSymBEnvCoherent sc)
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig (Ω.crateStaticView sc.sglob) Γ Γ_symB S L env_exec) :
    ∀ {v : SymVal} {τ₁ τ₂ : SymTy} {a₁ : sc.ctx.carrier τ₁} {F : BorShrFracMap} {v_llbc : LLBCVal},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.crateStaticView sc.sglob) env_exec.vals v τ₁ a₁ →
      v.isPlain = true → boxDerefPtrPlacesInVal v = [] → τ₁.hasBorrows = false →
      symValNoSlice v = true → symTyNoSlice τ₁ = true →
      (∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω σ₀ τ₀) →
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F v τ₂ v_llbc ⊢@{IProp GF} OwnValLoanFrac sc.env L Γ Γ_symB S γt F v τ₁ v_llbc := by
  have hmain : ∀ {v : SymVal} {τ₁ : SymTy} {a₁ : sc.ctx.carrier τ₁},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.crateStaticView sc.sglob) env_exec.vals v τ₁ a₁ →
      ∀ (τ₂ : SymTy) (F : BorShrFracMap) (v_llbc : LLBCVal),
      v.isPlain = true → boxDerefPtrPlacesInVal v = [] → τ₁.hasBorrows = false → symValNoSlice v = true → symTyNoSlice τ₁ = true →
      (∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω σ₀ τ₀) →
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F v τ₂ v_llbc ⊢@{IProp GF} OwnValLoanFrac sc.env L Γ Γ_symB S γt F v τ₁ v_llbc := by
    refine @EvalSymVal.rec Eff krate sc.opaqueAdts fd sc.ctx sc.sglobSig (Ω.crateStaticView sc.sglob) env_exec.vals
      (fun v τ₁ a₁ _ => ∀ (τ₂ : SymTy) (F : BorShrFracMap) (v_llbc : LLBCVal),
        v.isPlain = true → boxDerefPtrPlacesInVal v = [] → τ₁.hasBorrows = false →
        symValNoSlice v = true → symTyNoSlice τ₁ = true → (∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω σ₀ τ₀) →
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F v τ₂ v_llbc ⊢@{IProp GF} OwnValLoanFrac sc.env L Γ Γ_symB S γt F v τ₁ v_llbc)
      (fun es el₁ as' _ => ∀ (el₂ : SymTy) (F : BorShrFracMap) (k : Nat) (vs : List LLBCVal),
        (∀ e ∈ es, e.isPlain = true ∧ boxDerefPtrPlacesInVal e = [] ∧ symValNoSlice e = true ∧ ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ e → SymStateContainsEnvSymTy Ω σ₀ τ₀) →
        el₁.hasBorrows = false → symTyNoSlice el₁ = true →
        OwnValLoanFracList sc.env L Γ Γ_symB S γt F k es (List.replicate es.length el₂) vs ⊢@{IProp GF}
          OwnValLoanFracList sc.env L Γ Γ_symB S γt F k es (List.replicate es.length el₁) vs)
      (fun fs τs₁ tup _ => ∀ (τs₂ : List SymTy) (F : BorShrFracMap) (k : Nat) (vs : List LLBCVal),
        (∀ f ∈ fs, f.isPlain = true ∧ boxDerefPtrPlacesInVal f = [] ∧ symValNoSlice f = true ∧ ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ f → SymStateContainsEnvSymTy Ω σ₀ τ₀) →
        (∀ t ∈ τs₁, t.hasBorrows = false ∧ symTyNoSlice t = true) →
        OwnValLoanFracList sc.env L Γ Γ_symB S γt F k fs τs₂ vs ⊢@{IProp GF}
          OwnValLoanFracList sc.env L Γ Γ_symB S γt F k fs τs₁ vs)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro b τ₂ F v_llbc _ _ _ _ _ _; refine (ownValLoanFrac_stripPatterns_mp (.bool b) (by simp) τ₂ v_llbc).trans ?_
      cases h : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | scalar sc₀ => cases sc₀ with | Bool => exact .rfl | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    · intro uty n _ _ τ₂ F v_llbc _ _ _ _ _ _; refine (ownValLoanFrac_stripPatterns_mp (.int (.Unsigned uty) n) (by simp) τ₂ v_llbc).trans ?_
      cases h : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | scalar sc₀ => cases sc₀ with
        | Integer ik => (cases ik with | Unsigned uty' => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %h0; rw [h0.1]; ipureintro; exact ⟨rfl, h0.2⟩ | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    · intro ity n _ _ τ₂ F v_llbc _ _ _ _ _ _; refine (ownValLoanFrac_stripPatterns_mp (.int (.Signed ity) n) (by simp) τ₂ v_llbc).trans ?_
      cases h : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | scalar sc₀ => cases sc₀ with
        | Integer ik => (cases ik with | Signed ity' => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %h0; rw [h0.1]; ipureintro; exact ⟨rfl, h0.2⟩ | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    · intro c τ₂ F v_llbc _ _ _ _ _ _; refine (ownValLoanFrac_stripPatterns_mp (.char c) (by simp) τ₂ v_llbc).trans ?_
      cases h : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | scalar sc₀ => cases sc₀ with | Char => exact .rfl | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    · intro fp fp' rs _ _ τ₂ F v_llbc _ _ _ _ _ _; refine (ownValLoanFrac_stripPatterns_mp (.fnDef fp) (by simp) τ₂ v_llbc).trans ?_
      cases h : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | fnDef _ _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    · intros; simp [boxDerefPtrPlacesInVal] at *
    · intro σ τ' τ₁ a' _ heqTy _ τ₂ F v_llbc _ _ hτ₁ hns _ hSyms
      have hSyms' : SymStateContainsEnvSymTy (Ω.crateStaticView sc.sglob) σ τ' := by simpa only [SymStateContainsEnvSymTy, crateStaticView_getLocal?, crateStaticView_getAnon?] using hSyms σ τ' .sym
      rcases hcoh.symCoherent σ τ' hSyms' with ⟨H₁, hres₁, a_hi₁, _, hb₁, _, _⟩ | ⟨_, _, _, _, _, _, _, rfl, _⟩
      · have hτ₁_res : sc.env.resolve? τ₁ = some H₁ := by rw [hbcoh.hEraseRes heqTy] at hres₁; exact hres₁
        unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
        cases hres₂ : sc.env.resolve? τ₂ with | none => iintro %hf; cases hf | some H₂ =>
          rw [hτ₁_res]; iintro ⟨%a₂, %hb₂, Hown⟩; rcases hb₁ with ⟨b₁, hg₁, rfl, rfl⟩; rcases hb₂ with ⟨b₂, hg₂, hH₂, rfl⟩; rw [hg₁] at hg₂; cases hg₂; cases hH₂
          iexists b₁.val; isplitr; · { ipureintro; exact ⟨b₁, hg₁, rfl, rfl⟩ }; iexact Hown
      · simp [symValNoSlice] at hns
    · intros; simp [SymVal.isPlain] at *
    · intros; simp [symValNoSlice] at *
    · intros; simp [SymVal.isPlain] at *
    · intro inner iT a_i _ ih τ₂ F v_llbc hpl hnbd hτ₁ hns htn hSyms; refine (ownValLoanFrac_stripPatterns_mp (.box inner) (by simp) τ₂ v_llbc).trans ?_
      cases h : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | box inner₂ => cases v_llbc with
        | box p_heap inner_v =>
          refine (OwnValLoanFrac_box_iff sc.env L Γ Γ_symB S γt F inner inner₂ p_heap inner_v).1.trans
            ((ih inner₂ F.atInner inner_v (by simpa [SymVal.isPlain] using hpl) (by simpa [boxDerefPtrPlacesInVal] using hnbd)
              (by simpa [SymTy.hasBorrows] using hτ₁) (by simpa [symValNoSlice] using hns) (by simpa [symTyNoSlice] using htn) (fun s t hs => hSyms s t (.box hs))).trans
              (OwnValLoanFrac_box_iff sc.env L Γ Γ_symB S γt F inner iT p_heap inner_v).2)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    · intros; simp [SymVal.isPlain] at *
    · intros; simp [SymVal.isPlain] at *
    · intros; simp [SymVal.isPlain] at *
    · intros; simp [SymVal.isPlain] at *
    · intros; simp [SymVal.isPlain] at *
    · intros; simp [SymVal.isPlain] at *
    · intro el et es len as' heqTy hlen helems ih τ₂ F v_llbc hpl hnbd hτ₁ hns htn hSyms; refine (ownValLoanFrac_stripPatterns_mp (.array el es) (by simp) τ₂ v_llbc).trans ?_
      cases h : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | array el₂ len₂ => cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_array_iff sc.env L Γ Γ_symB S γt F el el₂ es len₂ vs).1.trans ?_; iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
          iapply (OwnValLoanFrac_array_iff sc.env L Γ Γ_symB S γt F el et es len vs).2; isplitr; · { ipureintro; exact ⟨hlen, hl2⟩ }
          have Hlist' := ih el₂ F 0 vs (fun e he => ⟨by simp [SymVal.isPlain] at hpl; exact hpl ⟨e, he⟩, by simp [boxDerefPtrPlacesInVal] at hnbd; exact List.flatMap_eq_nil_iff.mp hnbd ⟨e, he⟩ (List.mem_attach _ _), by simp [symValNoSlice] at hns; exact hns ⟨e, he⟩, fun s t hs => hSyms s t (.array he hs)⟩)
            (by simpa [SymTy.hasBorrows] using hτ₁) (by simpa [symTyNoSlice] using htn)
          rw [hl2] at Hlist'; iapply Hlist'; iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    · intros; simp [symValNoSlice] at *
    · intros; simp [symTyNoSlice] at *
    · intros; simp [symValNoSlice] at *
    · intro vs τs tup a_tup htup heq ha ih τ₂ F v_llbc hpl hnbd hτ₁ hns htn hSyms
      refine (ownValLoanFrac_stripPatterns_mp (.tuple vs) (by simp) τ₂ v_llbc).trans ?_
      have hts_no : ∀ t ∈ τs, t.hasBorrows = false ∧ symTyNoSlice t = true := fun t ht => ⟨by simp [SymTy.hasBorrows] at hτ₁; exact hτ₁ ⟨t, ht⟩, by simp [symTyNoSlice] at htn; exact htn ⟨t, ht⟩⟩
      cases h : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | tuple τs₂ => cases v_llbc with
        | tuple lvs =>
          refine (OwnValLoanFrac_tuple_iff sc.env L Γ Γ_symB S γt F vs τs₂ lvs).1.trans ?_; iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
          iapply (OwnValLoanFrac_tuple_iff sc.env L Γ Γ_symB S γt F vs τs lvs).2; isplitr; · { ipureintro; exact ⟨by clear Hlist; induction htup <;> simp_all, hl2⟩ }
          iapply (ih τs₂ F 0 lvs (fun f hf => ⟨by simp [SymVal.isPlain] at hpl; exact hpl ⟨f, hf⟩, by simp [boxDerefPtrPlacesInVal] at hnbd; exact List.flatMap_eq_nil_iff.mp hnbd ⟨f, hf⟩ (List.mem_attach _ _), by simp [symValNoSlice] at hns; exact hns ⟨f, hf⟩, fun s t hs => hSyms s t (.tuple hf hs)⟩)
            hts_no); iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | adt id' rs' ts' cs' trs' => cases v_llbc with
        | tuple lvs => cases hst : structFieldSymTys? sc.env.krate id' rs' ts' cs' trs' with | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hst]; iintro %hf; cases hf
          | some fTys =>
            refine (OwnValLoanFrac_struct_iff sc.env L Γ Γ_symB S γt F vs id' rs' ts' cs' trs' lvs hst).1.trans ?_; iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
            iapply (OwnValLoanFrac_tuple_iff sc.env L Γ Γ_symB S γt F vs τs lvs).2; isplitr; · { ipureintro; exact ⟨by clear Hlist; induction htup <;> simp_all, hl2⟩ }
            iapply (ih fTys F 0 lvs (fun f hf => ⟨by simp [SymVal.isPlain] at hpl; exact hpl ⟨f, hf⟩, by simp [boxDerefPtrPlacesInVal] at hnbd; exact List.flatMap_eq_nil_iff.mp hnbd ⟨f, hf⟩ (List.mem_attach _ _), by simp [symValNoSlice] at hns; exact hns ⟨f, hf⟩, fun s t hs => hSyms s t (.tuple hf hs)⟩)
              hts_no); iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    · intro v base pat a hb he ih τ₂ F v_llbc hpl hnbd hτ₁ hns htn hSyms
      refine (ih τ₂ F v_llbc hpl hnbd (by simpa [SymTy.hasBorrows] using hτ₁) hns (by simpa [symTyNoSlice] using htn) hSyms).trans
        (OwnValLoanFrac_pattern_iff sc.env L Γ Γ_symB S γt F v base pat v_llbc ?_).2
      intro t ℓ σ snap; cases v <;> simp [SymVal.isPlain] at hpl <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
    · intro id rs ts cs trs fs fieldTys tup a hf htup hpk ih τ₂ F v_llbc hpl hnbd hτ₁ hns htn hSyms
      refine (ownValLoanFrac_stripPatterns_mp (.tuple fs) (by simp) τ₂ v_llbc).trans ?_
      have hst0 := structAdtFields?_to_fieldSymTys (krateEnv := krate) hf; rw [← sc.henv_krate] at hst0
      have hft_ok := hbcoh.adt_fields_noBorrows id rs ts cs trs none fieldTys hτ₁ htn hf
      cases h : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | tuple τs₂ => cases v_llbc with
        | tuple lvs =>
          refine (OwnValLoanFrac_tuple_iff sc.env L Γ Γ_symB S γt F fs τs₂ lvs).1.trans ?_; iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
          iapply (OwnValLoanFrac_struct_iff sc.env L Γ Γ_symB S γt F fs id rs ts cs trs lvs hst0).2; isplitr; · { ipureintro; exact ⟨by clear Hlist; induction htup <;> simp_all, hl2⟩ }
          iapply (ih τs₂ F 0 lvs (fun f hf' => ⟨by simp [SymVal.isPlain] at hpl; exact hpl ⟨f, hf'⟩, by simp [boxDerefPtrPlacesInVal] at hnbd; exact List.flatMap_eq_nil_iff.mp hnbd ⟨f, hf'⟩ (List.mem_attach _ _), by simp [symValNoSlice] at hns; exact hns ⟨f, hf'⟩, fun s t hs => hSyms s t (.tuple hf' hs)⟩)
            hft_ok); iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | adt id' rs' ts' cs' trs' => cases v_llbc with
        | tuple lvs => cases hst : structFieldSymTys? sc.env.krate id' rs' ts' cs' trs' with | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hst]; iintro %hf; cases hf
          | some fTys =>
            refine (OwnValLoanFrac_struct_iff sc.env L Γ Γ_symB S γt F fs id' rs' ts' cs' trs' lvs hst).1.trans ?_; iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
            iapply (OwnValLoanFrac_struct_iff sc.env L Γ Γ_symB S γt F fs id rs ts cs trs lvs hst0).2; isplitr; · { ipureintro; exact ⟨by clear Hlist; induction htup <;> simp_all, hl2⟩ }
            iapply (ih fTys F 0 lvs (fun f hf' => ⟨by simp [SymVal.isPlain] at hpl; exact hpl ⟨f, hf'⟩, by simp [boxDerefPtrPlacesInVal] at hnbd; exact List.flatMap_eq_nil_iff.mp hnbd ⟨f, hf'⟩ (List.mem_attach _ _), by simp [symValNoSlice] at hns; exact hns ⟨f, hf'⟩, fun s t hs => hSyms s t (.tuple hf' hs)⟩)
              hft_ok); iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    · intro id rs ts cs trs vid disc vs vd fieldTys tup a hf htup hpk ih τ₂ F v_llbc hpl hnbd hτ₁ hns htn hSyms
      refine (ownValLoanFrac_stripPatterns_mp (.variant id vid disc vs) (by simp) τ₂ v_llbc).trans ?_
      have hst0 := hbcoh.enum_fields_eq id vid disc rs ts cs trs vd fieldTys hf
      have hft_ok := hbcoh.enum_fields_noBorrows id vid disc rs ts cs trs vd fieldTys hτ₁ htn hf
      cases h : ovsStripPatternsCore τ₂ with
      | pattern _ _ => exact absurd h (ovsStripPatternsCore_ne_pattern τ₂ _ _)
      | adt id' rs' ts' cs' trs' => cases v_llbc with
        | variant d' lvs =>
          by_cases hc : id = id' ∧ disc = d'
          · rcases hc with ⟨rfl, rfl⟩; cases hst : enumVariantFieldSymTys? sc.env.krate id vid disc rs' ts' cs' trs' with
            | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hst]; iintro %hf; cases hf
            | some fTys =>
              refine (OwnValLoanFrac_variant_iff sc.env L Γ Γ_symB S γt F id vid disc vs rs' ts' cs' trs' lvs hst).1.trans ?_; iintro ⟨%⟨hl1, hl2⟩, Hlist⟩
              iapply (OwnValLoanFrac_variant_iff sc.env L Γ Γ_symB S γt F id vid disc vs rs ts cs trs lvs hst0).2; isplitr; · { ipureintro; exact ⟨by clear Hlist; induction htup <;> simp_all, hl2⟩ }
              iapply (ih fTys F 0 lvs (fun f hf' => ⟨by simp [SymVal.isPlain] at hpl; exact hpl ⟨f, hf'⟩, by simp [boxDerefPtrPlacesInVal] at hnbd; exact List.flatMap_eq_nil_iff.mp hnbd ⟨f, hf'⟩ (List.mem_attach _ _), by simp [symValNoSlice] at hns; exact hns ⟨f, hf'⟩, fun s t hs => hSyms s t (.variant hf' hs)⟩)
                hft_ok); iexact Hlist
          · have hf0 : (id == id' && disc == d') = false := by
              rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
              by_cases h1 : id = id'; · right; exact fun h2 => hc ⟨h1, h2⟩; · left; exact h1
            unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hf0]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    · intro el₂ _ k vs _ _ _; cases vs with | nil => exact .rfl | cons v vs =>
        refine (OwnValLoanFracList_mismatch_len_false sc.env L Γ Γ_symB S γt F k [] [] (v :: vs) (by simp)).1.trans (by iintro %hf; cases hf)
    · intro e es el a as' hhd htl ih_h ih_t el₂ F k vs h1 h2 h3
      cases vs with | nil => refine (OwnValLoanFracList_mismatch_len_false sc.env L Γ Γ_symB S γt F k (e :: es) (List.replicate (e :: es).length el₂) [] (by simp)).1.trans (by iintro %hf; cases hf)
      | cons v vs =>
        simp only [List.length_cons, List.replicate_succ]
        refine (OwnValLoanFracList_cons_iff sc.env L Γ Γ_symB S γt F k e es el₂ (List.replicate es.length el₂) v vs).1.trans
          (.trans (BI.sep_mono (ih_h el₂ (F.atIdx k) v (h1 e (.head _)).1 (h1 e (.head _)).2.1 h2 (h1 e (.head _)).2.2.1 h3 (h1 e (.head _)).2.2.2)
            (ih_t el₂ F (k + 1) vs (fun g hg => h1 g (.tail _ hg)) h2 h3))
            (OwnValLoanFracList_cons_iff sc.env L Γ Γ_symB S γt F k e es el₁ (List.replicate es.length el₁) v vs).2)
    · intro τs₂ F k vs _ _; cases τs₂ with | cons _ _ =>
        refine (OwnValLoanFracList_mismatch_len_false sc.env L Γ Γ_symB S γt F k [] (_ :: _) vs (by simp)).1.trans (by iintro %hf; cases hf)
      | nil => exact .rfl
    · intro v τ a hv ih τs₂ F k vs h1 h2
      cases τs₂ with | nil => refine (OwnValLoanFracList_mismatch_len_false sc.env L Γ Γ_symB S γt F k [v] [] vs (by simp)).1.trans (by iintro %hf; cases hf)
      | cons t₂ ts₂ => cases ts₂ with | cons _ _ => refine (OwnValLoanFracList_mismatch_len_false sc.env L Γ Γ_symB S γt F k [v] (t₂ :: _ :: _) vs (by simp)).1.trans (by iintro %hf; cases hf)
        | nil => cases vs with | nil => refine (OwnValLoanFracList_mismatch_len_false sc.env L Γ Γ_symB S γt F k [v] [t₂] [] (by simp)).1.trans (by iintro %hf; cases hf)
          | cons v₀ vs₀ => cases vs₀ with | cons _ _ => refine (OwnValLoanFracList_mismatch_len_false sc.env L Γ Γ_symB S γt F k [v] [t₂] (v₀ :: _ :: _) (by simp)).1.trans (by iintro %hf; cases hf)
            | nil => exact (OwnValLoanFracList_cons_iff sc.env L Γ Γ_symB S γt F k v [] t₂ [] v₀ []).1.trans
                (.trans (BI.sep_mono (ih t₂ (F.atIdx k) v₀ (h1 v (.head _)).1 (h1 v (.head _)).2.1 (h2 τ (.head _)).1 (h1 v (.head _)).2.2.1 (h2 τ (.head _)).2 (h1 v (.head _)).2.2.2) .rfl)
                  (OwnValLoanFracList_cons_iff sc.env L Γ Γ_symB S γt F k v [] τ [] v₀ []).2)
    · intro v₁ v₂ vs τ₁ τ₂ τs a₁ tl hhd htl ih_h ih_t τs₂ F k lvs h1 h2
      cases τs₂ with | nil => refine (OwnValLoanFracList_mismatch_len_false sc.env L Γ Γ_symB S γt F k (v₁ :: v₂ :: vs) [] lvs (by simp)).1.trans (by iintro %hf; cases hf)
      | cons t₂ ts₂ => cases ts₂ with | nil => refine (OwnValLoanFracList_mismatch_len_false sc.env L Γ Γ_symB S γt F k (v₁ :: v₂ :: vs) [t₂] lvs (by simp)).1.trans (by iintro %hf; cases hf)
        | cons t₂' ts₂' => cases lvs with | nil => refine (OwnValLoanFracList_mismatch_len_false sc.env L Γ Γ_symB S γt F k (v₁ :: v₂ :: vs) (t₂ :: t₂' :: ts₂') [] (by simp)).1.trans (by iintro %hf; cases hf)
          | cons lv lvs' =>
            exact (OwnValLoanFracList_cons_iff sc.env L Γ Γ_symB S γt F k v₁ (v₂ :: vs) t₂ (t₂' :: ts₂') lv lvs').1.trans
              (.trans (BI.sep_mono (ih_h t₂ (F.atIdx k) lv (h1 v₁ (.head _)).1 (h1 v₁ (.head _)).2.1 (h2 τ₁ (.head _)).1 (h1 v₁ (.head _)).2.2.1 (h2 τ₁ (.head _)).2 (h1 v₁ (.head _)).2.2.2)
                (ih_t (t₂' :: ts₂') F (k + 1) lvs' (fun g hg => h1 g (.tail _ hg)) (fun t ht => h2 t (.tail _ ht))))
                (OwnValLoanFracList_cons_iff sc.env L Γ Γ_symB S γt F k v₁ (v₂ :: vs) τ₁ (τ₂ :: τs) lv lvs').2)
  exact fun hev => hmain hev _ _ _

theorem boxDerefPtrCoherence_congr_abs (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId) (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    {Ω₁ Ω₂ : SymState} (hloc : Ω₁.locals = Ω₂.locals) (han : Ω₁.anons = Ω₂.anons) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₁ ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₂ := by
  have hres : ∀ {bp hb}, ResolvePlace Ω₁ bp hb → ResolvePlace Ω₂ bp hb := fun h => by
    induction h with
    | loc h => exact .loc (by simpa [SymState.getLocal?, hloc] using h)
    | fieldTuple _ hr hf ih => exact .fieldTuple ih (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hr ⊢ <;> exact hr) hf
    | fieldVariant _ hr hf ih => exact .fieldVariant ih (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hr ⊢ <;> exact hr) hf
    | indexArray _ hr hi ih => exact .indexArray ih (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hr ⊢ <;> exact hr) hi
    | indexSlice _ hr hi ih => exact .indexSlice ih (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hr ⊢ <;> exact hr) hi
    | derefMut _ hr ih => exact .derefMut ih (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hr ⊢ <;> exact hr)
    | derefBox _ hr ih => exact .derefBox ih (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hr ⊢ <;> exact hr)
    | derefBoxPtr _ hr _ hrb ih1 ih2 => exact .derefBoxPtr ih1 (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hr ⊢ <;> exact hr) ih2 (by cases ‹SymHole› <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hrb ⊢ <;> exact hrb)
  have hsub : Ω₂.allBoxDerefPtrPlaces = Ω₁.allBoxDerefPtrPlaces := by simp [SymState.allBoxDerefPtrPlaces, hloc, han]
  conv => lhs; unfold BoxDerefPtrCoherence
  iintro ⟨%hal, #Hl⟩
  iapply (BoxDerefPtrCoherence_of_preserve env (fr := fr) (fr' := fr) localPty?
    (llbcLoc := llbcLoc) (llbcAnon := llbcAnon) (llbcLoc' := llbcLoc) (llbcAnon' := llbcAnon)
    (halive' := fun bp hm => by
      obtain ⟨hb, inner, hrp, hrb⟩ := hal bp (hsub ▸ hm)
      exact ⟨hb, inner, hres hrp, by cases hb <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hrb ⊢ <;> exact hrb⟩)
    (fun bp hm => hsub ▸ hm) (fun bp hb inner p_heap inner_v _ hrp hrb hll hraw =>
      ⟨inner, inner_v, hres hrp, by cases hb <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hrb ⊢ <;> exact hrb, hll,
        fun h_src it hs => hraw h_src it (by cases h_src <;> simp [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] at hs ⊢ <;> exact hs),
        fun _ _ _ => ⟨rfl, rfl⟩,
        fun u C hhb => by
          subst hhb; simp only [SymHole.read?] at hrb
          cases hget : Ω₁.getAnon? u with
          | none => simp [hget] at hrb
          | some v => simp only [SymState.getAnon?, ← han]; exact Option.isSome_iff_exists.mpr ⟨v, hget⟩⟩))
  unfold BoxDerefPtrCoherence; isplitr; · { ipureintro; exact hal }; iexact Hl

theorem projSlotTyCoherent_replaceTarget {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    {σs : List SymId} (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hw_uniq_symB : ∀ σ₀ τ₀, symValContainsSymBTy σ₀ τ₀ w → σ₀ ∈ σs)
    (hw_fun_symB : ∀ σ₀ τ₁ τ₂, symValContainsSymBTy σ₀ τ₁ w → symValContainsSymBTy σ₀ τ₂ w → τ₁ = τ₂)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) (ht_noShr : t.insideLoanShr = false)
    (hupd : t.replaceWithVal? Ω w = some Ω₁) (hproj : ProjSlotTyCoherent Ω) :
    ProjSlotTyCoherent Ω₁ := by
  have hmem_plug : ∀ (C : SymValCtx) (v : SymVal) σ₀ τ₀,
      symValContainsSymBTy σ₀ τ₀ (C.plug v) → symValContainsSymBTy σ₀ τ₀ v ∨ symValContainsSymBTy σ₀ τ₀ (C.plug v_old) := by
    intro C v σ₀ τ₀ hm; induction C with
    | hole => exact Or.inl hm
    | box _ ih => cases hm with | box hcf => exact (ih hcf).imp id fun h => .box h
    | borrowMut _ _ ih => cases hm with | borrowMut hcf => exact (ih hcf).imp id fun h => .borrowMut h
    | loanShr _ _ ih => cases hm with | loanShr hcf => exact (ih hcf).imp id fun h => .loanShr h
    | tuple pre C post ih => cases hm with | tuple hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.tuple (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .tuple (by simp) h
      · exact Or.inr (.tuple (by simp [h2]) hcf)
    | variant _ _ _ pre C post ih => cases hm with | variant hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.variant (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .variant (by simp) h
      · exact Or.inr (.variant (by simp [h2]) hcf)
    | array _ pre C post ih => cases hm with | array hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.array (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .array (by simp) h
      · exact Or.inr (.array (by simp [h2]) hcf)
    | slice _ pre C post ih => cases hm with | slice hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.slice (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .slice (by simp) h
      · exact Or.inr (.slice (by simp [h2]) hcf)
  have hsymB_back : ∀ σ₀ τ₀, SymStateHasSymBTy Ω₁ σ₀ τ₀ →
      symValContainsSymBTy σ₀ τ₀ w ∨ SymStateHasSymBTy Ω σ₀ τ₀ := fun σ₀ τ₀ hs => by
    cases t with
    | symHole h_u =>
      rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · rcases hs with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A, hA, e, he, hsub⟩
        · by_cases hxy : x = x₂
          · subst hxy; simp [SymState.getLocal?_setLocal_self] at hx'; subst hx'
            rcases hmem_plug C₂ w σ₀ τ₀ hm with h1 | h2; exact Or.inl h1
            exact Or.inr (Or.inl ⟨x, v₀, hx, hrt ▸ h2⟩)
          · exact Or.inr (Or.inl ⟨x, v', by simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hm⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩))
      · rcases hs with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A, hA, e, he, hsub⟩
        · exact Or.inr (Or.inl ⟨x, v', hx', hm⟩)
        · by_cases huv : u = u₂
          · subst huv; simp [SymState.getAnon?_setAnon_self] at hu'; subst hu'
            rcases hmem_plug C₂ w σ₀ τ₀ hm with h1 | h2; exact Or.inl h1
            exact Or.inr (Or.inr (Or.inl ⟨u, v₀, hu, hrt ▸ h2⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨u, v', by simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hm⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨A, hA, e, he, hsub⟩))
    | absHole aid idx C =>
      obtain ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
      have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
      rcases hs with ⟨x, v', hx', hm⟩ | ⟨u, v', hu', hm⟩ | ⟨A', hA', e', he', hsub⟩
      · exact Or.inr (Or.inl ⟨x, v', hx', hm⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hm⟩))
      · rcases List.mem_cons.mp (hpΩ₁.subset hA') with rfl | hrem
        · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
          rw [hset_eq] at he'; simp only [List.mem_append, List.mem_singleton] at he'
          rcases he' with (hl | rfl) | hr
          · exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl), hsub⟩))
          · rcases hsub with ⟨ℓ', v', heq, hm⟩ | ⟨ℓ', s', heq, _⟩
            · cases heq; rcases hmem_plug C_in w σ₀ τ₀ hm with h1 | h2; exact Or.inl h1
              exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he₀, Or.inl ⟨ℓ, C_in.plug v_old, rfl, h2⟩⟩))
            · cases heq
          · exact Or.inr (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_right _ hr, hsub⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨A', hpΩ.symm.subset (.tail _ hrem), e', he', hsub⟩))
  have hnot_fresh : ∀ σ₀ r τ₀, SymStateProjTyAt Ω σ₀ r τ₀ → σ₀ ∈ Ω.allSyms := fun σ₀ r τ₀ hp => by
    rcases hp with ⟨A, hA, e, he, hm⟩ | ⟨hb, _⟩
    · refine (mem_allSyms_iff_containsSym Ω σ₀).mpr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩))
      cases e with
      | projLoans σ' τ' rs | projBorrows σ' τ' rs | symProj σ' τ' rs _ =>
        rcases hm with ⟨rfl, _, _⟩; simp [AbsProjEntry.containsSym]
      | _ => cases hm
    · refine (mem_allSyms_iff_containsSym Ω σ₀).mpr ?_
      rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
      · exact Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB v (os_containsSymB_of_symValContains hv)⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB v (os_containsSymB_of_symValContains hv)⟩)
      · refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
        rcases hsub with ⟨ℓ, v, rfl, hv⟩ | ⟨ℓ, s, rfl, hs⟩
        · exact val_containsSym_of_containsSymB v (os_containsSymB_of_symValContains hv)
        · exact val_containsSym_of_containsSymB s (os_containsSymB_of_symValContains hs)
  have hstep : ∀ σ₀ r τ₀, SymStateProjTyAt Ω₁ σ₀ r τ₀ →
      (∃ hm : symValContainsSymBTy σ₀ τ₀ w, σ₀ ∈ σs) ∨ SymStateProjTyAt Ω σ₀ r τ₀ := fun σ₀ r τ₀ hp => by
    rcases hp with ⟨A', hA', e', he', hm⟩ | ⟨hb, hreg⟩
    · refine Or.inr (Or.inl ?_)
      cases t with
      | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA'; exact ⟨A', hA', e', he', hm⟩
      | absHole aid idx C =>
        obtain ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
        have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
        have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        rcases List.mem_cons.mp (hpΩ₁.subset hA') with rfl | hrem
        · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
          rw [hset_eq] at he'; simp only [List.mem_append, List.mem_singleton] at he'
          rcases he' with (hl | rfl) | hr
          · exact ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl), hm⟩
          · cases hm
          · exact ⟨A₀, List.mem_of_find?_eq_some hfa, e', hA_eq ▸ List.mem_append_right _ hr, hm⟩
        · exact ⟨A', hpΩ.symm.subset (.tail _ hrem), e', he', hm⟩
    · rcases hsymB_back σ₀ τ₀ hb with hw | hb0
      · exact Or.inl ⟨hw, hw_uniq_symB σ₀ τ₀ hw⟩
      · exact Or.inr (Or.inr ⟨hb0, hreg⟩)
  intro σ₀ r τ₁ τ₂ h1 h2
  rcases hstep σ₀ r τ₁ h1 with ⟨hw1, hm1⟩ | hp1 <;> rcases hstep σ₀ r τ₂ h2 with ⟨hw2, hm2⟩ | hp2
  · rw [hw_fun_symB σ₀ τ₁ τ₂ hw1 hw2]
  · exact absurd ((mem_allSyms_iff_containsSym Ω σ₀).mp (hnot_fresh σ₀ r τ₂ hp2)) (hfresh_σs σ₀ hm1)
  · exact absurd ((mem_allSyms_iff_containsSym Ω σ₀).mp (hnot_fresh σ₀ r τ₁ hp1)) (hfresh_σs σ₀ hm2)
  · exact hproj σ₀ r τ₁ τ₂ hp1 hp2

/-- Sealed `CharonStateInterpBody` target-replacement updater covering `.localHole` (`live` & `dropRoot`),
    `.anonHole`, and `.absHole` plus `.projLoans`-only `stepE` projection expansion. -/
theorem CharonStateInterpBody_replaceTarget
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω₁ : SymState) (env_exec env' : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {t : SymLoanTarget} {v_old w : SymVal} {σs : List SymId}
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs)
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s) (hnot_comp : ∀ s ∈ σs, s ∉ wit.complSyms ∧ wit.Γ_symB.get? s = none)
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hnl_o : v_old.hasLoans = false) (hnbsr_o : ∀ ℓ, v_old.containsBorrowShrRes ℓ = false) (hnbm_o : ∀ ℓ, v_old.containsBorrowMut ℓ = false)
    (hw_nl : w.hasLoans = false) (hw_nbsr : ∀ ℓ, w.containsBorrowShrRes ℓ = false) (hw_nbm : ∀ ℓ, w.containsBorrowMut ℓ = false)
    (hw_nig : ∀ τ, w ≠ .ignored τ)
    (hw_uniq_symB : ∀ σ₀ τ₀, symValContainsSymBTy σ₀ τ₀ w → σ₀ ∈ σs)
    (hw_fun_symB : ∀ σ₀ τ₁ τ₂, symValContainsSymBTy σ₀ τ₁ w → symValContainsSymBTy σ₀ τ₂ w → τ₁ = τ₂)
    (hnobox : boxDerefPtrPlacesInVal w = [])
    (h0o : ∀ o L' ℓ_p, valShrFracSum o L' BorShrFracMap.empty ℓ_p v_old = 0 ∧ ∀ F₀, valShrFracSum o L' F₀ ℓ_p v_old = 0 ∧ valResFracSum o L' F₀ ℓ_p v_old = 0)
    (h0w : ∀ o L' ℓ_p F₀, valShrFracSum o L' F₀ ℓ_p w = 0 ∧ valResFracSum o L' F₀ ℓ_p w = 0)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) (ht_noShr : t.insideLoanShr = false)
    (ht_noAbsLoanShr : ∀ aid idx C, t = .absHole aid idx C → ∀ A, Ω.findAbs? aid = some A → ∀ ℓ snap, .loanShr ℓ snap ∉ A.entries)
    (habs_pt : AbsTargetPointeePreserved Ω t w)
    (hsnap_fresh : ∀ e ∈ wit.ledger.entries, ∀ s ∈ σs, e.snap.containsSym s = false ∧ e.snap.containsSymB s = false)
    (hnot_valSym : ∀ s₀ e₀, Ω.containsSymB s₀ → wit.Γ_symB.get? s₀ = some e₀ → ∀ s ∈ σs, e₀.valSym.containsSym s = false)
    (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (slotRes' : SlotResMap sc.ctx GF) (hslot_loan : ∀ ℓ τ a, slotRes' (.loan ℓ) τ a = wit.slotRes (.loan ℓ) τ a)
    (henv_pres : env'.innerOrigin = env_exec.innerOrigin ∧ env'.usedOrigins = env_exec.usedOrigins ∧
      (∀ aid, Ω₁.AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty sc.ctx)) ∧
      (∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ))
    (hwf' : StateWF krate sc.opaqueAdts sc.ext { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } })
    (habs_mut_compat : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
      MutLoanSlotTyCoherent sc.env wit.L wit.U { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } })
    (habs_mut_compat₁ : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω → MutLoanSlotTyCoherent sc.env wit.L wit.U Ω₁)
    (hval : ∀ (F_h : BorShrFracMap) (τ_h : SymTy) (v_sub : LLBCVal),
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_h v_old τ_h v_sub ⊢@{IProp GF}
        ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
          ⌜(∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) ∧
           SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
             (SymState.crateStaticView sc.sglob { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }) Γ' Γ_symB' wit.S wit.L env' ∧
           (∀ o L' ℓ_p, valSymBShrFracSum o Γ_symB' L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p v_old) ∧
           (∀ s e, (({ Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } : SymState).containsSymB s ∨ s ∈ wit.complSyms) →
             Γ_symB'.get? s = some e →
             (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
             (∀ v_in F_in ℓ, e.innerSnap? = some (v_in, F_in) → (v_in.containsLoanShr ℓ = true ∨ v_in.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true))⌝ ∗
          OwnValLoanFrac sc.env wit.L Γ' Γ_symB' wit.S γt F_h w τ_h v_sub)
    (hdag_lift : ∀ Γ' Γ_symB',
      let F_abs' : AbsId → List AbsEntryFrac := fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (wit.F_abs aid) | none => wit.F_abs aid
      let env_vals := env_exec.withVals (fun _ => env'.vals)
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω₁ env_vals ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt slotRes' wit.U wit.ectx wit.edges F_abs'
          { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } env') :
    let Ω' : SymState := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env', CharonStateInterpBody sc γt γf fr Ω' env' wit' := by
  intro Ω'
  let stepE : List AbsProjEntry → List AbsProjEntry := List.flatMap fun e => if pred e then rep e else [e]
  let F_abs' : AbsId → List AbsEntryFrac := fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (wit.F_abs aid) | none => wit.F_abs aid
  iintro Hbody; unfold CharonStateInterpBody
  icases Hbody with ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns⟩, #Hsglob, Hloc, Han, #Hbdp, Hdag, HshrDag, Hled, HabsLed, Hstat, Hcomp, #Hlb, Hret⟩
  icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF_len, Hdag⟩
  have hpure := symExpand_replaceWithVal?_pure (ext := sc.ext) (krate := krate) pred rep hpred hrep hleaf hnl_o hnbsr_o hnbm_o hread huniq hnonHole ht_noShr hw_nl hw_nbsr hw_nbm hupd
  obtain ⟨hstat_eq, hshr_rw, hmut_rw, hext_m, hhas_m, hcompat_m, hloans_sub, hborShr_sub, _⟩ := hpure
  have hpure₁ := symExpand_replaceWithVal?_pure (ext := sc.ext) (krate := krate) (fun _ => false) (fun e => [e]) (fun _ h => by cases h) (fun _ h => by cases h)
    hleaf hnl_o hnbsr_o hnbm_o hread huniq hnonHole ht_noShr hw_nl hw_nbsr hw_nbm hupd
  have hΩ₁_id_eq : { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if (false : Bool) then [e] else [e] } } = Ω₁ := by
    have hmap : (Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => [e] }) = Ω₁.abs := by
      clear hpure hpure₁; induction Ω₁.abs with | nil => rfl | cons A xs ih =>
        simp only [List.map_cons, ih]; congr 1; cases A; simp [List.flatMap_singleton_eq]
    cases Ω₁; simp [hmap]
  have hloans₁_sub : ∀ ℓ, ℓ ∈ Ω₁.allLoans → ℓ ∈ Ω.allLoans := fun ℓ hℓ => hpure₁.2.2.2.2.2.2.1 ℓ (by simpa [hΩ₁_id_eq] using hℓ)
  have hmut₁_rw : ∀ ℓ, SymHoleHostedLoanMut Ω₁ ℓ ↔ SymHoleHostedLoanMut Ω ℓ := fun ℓ => by simpa [hΩ₁_id_eq] using hpure₁.2.2.1 ℓ
  have hshr₁_rw : ∀ ℓ, SymHoleHostedLoanShr Ω₁ ℓ ↔ SymHoleHostedLoanShr Ω ℓ := fun ℓ => by simpa [hΩ₁_id_eq] using hpure₁.2.1 ℓ
  have hext₁_m : ∀ ℓ, ExtMutInNonEndAbs sc.ext Ω₁ ℓ → ExtMutInNonEndAbs sc.ext Ω ℓ := fun ℓ h => hpure₁.2.2.2.1 ℓ (by simpa [hΩ₁_id_eq] using h)
  have hmem_back : ∀ A ∈ Ω'.abs, ∃ A₀ ∈ Ω.abs, A.id = A₀.id ∧ A.canEnd = A₀.canEnd ∧ A.parents = A₀.parents ∧ A.regions = A₀.regions ∧
      ∀ e' ∈ A.entries, (e' ∈ A₀.entries) ∨ (∃ σ τ rs, e' = .projLoans σ τ rs) ∨
        (∃ aid idx ℓ C_in, t = .absHole aid idx (.borrowMut ℓ C_in) ∧ A₀.id = aid ∧ A₀.entries[idx]? = some (.borrowMut ℓ (C_in.plug v_old)) ∧ e' = .borrowMut ℓ (C_in.plug w)) := by
    intro A hA; obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA
    have hsb : ∀ e' ∈ stepE A₁.entries, e' ∈ A₁.entries ∨ ∃ σ τ rs, e' = .projLoans σ τ rs := fun e' he' => by
      obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he'; cases hp : pred e₀ <;> simp [hp] at hm; exact Or.inl (hm ▸ he₀); exact Or.inr (hrep e₀ hp e' hm)
    cases t with
    | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA₁; exact ⟨A₁, hA₁, rfl, rfl, rfl, rfl, fun e' he' => (hsb e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
    | absHole aid idx C =>
      obtain ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
      have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
      rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
      · refine ⟨A₀, List.mem_of_find?_eq_some hfa, rfl, rfl, rfl, rfl, fun e' he' => ?_⟩
        rcases hsb e' he' with h1 | h2
        · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
          rw [hset_eq] at h1; simp only [List.mem_append, List.mem_singleton] at h1; rcases h1 with (hl | rfl) | hr
          · exact Or.inl (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl))
          · exact Or.inr (Or.inr ⟨aid, idx, ℓ, C_in, rfl, (findAbs?_id hfa).symm, he₀, rfl⟩)
          · exact Or.inl (hA_eq ▸ List.mem_append_right _ hr)
        · exact Or.inr (Or.inl h2)
      · exact ⟨A₁, hpΩ.symm.subset (.tail _ hrem), rfl, rfl, rfl, rfl, fun e' he' => (hsb e' he').elim Or.inl fun h => Or.inr (Or.inl h)⟩
  have hhost_keep : ∀ A₀ ∈ Ω.abs, ∀ ℓ sn, .loanShr ℓ sn ∈ A₀.entries → ∃ A' ∈ Ω'.abs, A'.id = A₀.id ∧ A'.canEnd = A₀.canEnd ∧ .loanShr ℓ sn ∈ A'.entries := fun A₀ hA₀ ℓ sn hm => by
    have hstep_keep : ∀ A ∈ Ω₁.abs, .loanShr ℓ sn ∈ A.entries → ∃ A' ∈ Ω'.abs, A'.id = A.id ∧ A'.canEnd = A.canEnd ∧ .loanShr ℓ sn ∈ A'.entries := fun A hA hmA =>
      ⟨{ A with entries := stepE A.entries }, List.mem_map.mpr ⟨A, hA, rfl⟩, rfl, rfl, List.mem_flatMap.mpr ⟨.loanShr ℓ sn, hmA, by
        cases hp : pred (.loanShr ℓ sn) with | false => simp [hp] | true => obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno⟩⟩
    cases t with | symHole _ => exact hstep_keep A₀ (by rw [SymHole.write?_abs_eq hupd]; exact hA₀) hm
    | absHole aid idx C =>
      obtain ⟨A_t, ℓ_b, C_in, hfa, rfl, he_t, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
      have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
      by_cases hid : A₀.id = aid
      · have hAeq : A₀ = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hA₀ hid; subst hAeq
        refine hstep_keep _ (hpΩ₁.symm.subset (.head _)) ?_
        obtain ⟨k, hk, hmem_k⟩ := List.mem_iff_getElem?.mp hm
        by_cases hkx : k = idx
        · subst hkx; rw [he_t] at hmem_k; cases hmem_k
        · exact List.getElem?_mem (by rw [List.getElem?_set_ne _ _ (Ne.symm hkx)]; exact hmem_k)
      · have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
        have hrem := (List.mem_cons.mp (hpΩ.subset hA₀)).resolve_left fun h => hid (h ▸ (findAbs?_id hfa).symm)
        exact hstep_keep A₀ (hpΩ₁.symm.subset (.tail _ hrem)) hm
  have hctx_pres : ∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
      (∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) →
      (∀ s ∈ Ω.allSyms, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) := fun Γ' Γ_symB' hpr s hs =>
    hpr s fun hm => hfresh_σs s hm hs
  have hslot_map_all : (∀ x v', Ω'.getLocal? x = some (.live v') → ∃ v, Ω.getLocal? x = some (.live v) ∧ (v' = v ∨ ∃ C, C.insideLoanShr = false ∧ v' = C.plug w ∧ v = C.plug v_old)) ∧
      (∀ u v', Ω'.getAnon? u = some v' → ∃ v, Ω.getAnon? u = some v ∧ (v' = v ∨ ∃ C, C.insideLoanShr = false ∧ v' = C.plug w ∧ v = C.plug v_old)) := by
    cases t with
    | absHole aid idx C => obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
      exact ⟨fun _ v' h => ⟨v', h, Or.inl rfl⟩, fun _ v' h => ⟨v', h, Or.inl rfl⟩⟩
    | symHole h_u => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · refine ⟨fun x v' h => ?_, fun _ v' h => ⟨v', h, Or.inl rfl⟩⟩
        by_cases hxy : x = x₂; · subst hxy; simp [Ω', SymState.getLocal?_setLocal_self] at h; subst h; exact ⟨v₀, hx, Or.inr ⟨C₂, ht_noShr, rfl, hrt.symm⟩⟩
        · exact ⟨v', by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using h, Or.inl rfl⟩
      · refine ⟨fun _ v' h => ⟨v', h, Or.inl rfl⟩, fun u v' h => ?_⟩
        by_cases huv : u = u₂; · subst huv; simp [Ω', SymState.getAnon?_setAnon_self] at h; subst h; exact ⟨v₀, hu, Or.inr ⟨C₂, ht_noShr, rfl, hrt.symm⟩⟩
        · exact ⟨v', by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using h, Or.inl rfl⟩
  have hpost_all : ∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
      ((∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) ∧
       SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig (Ω'.crateStaticView sc.sglob) Γ' Γ_symB' wit.S wit.L env' ∧
       (∀ o L' ℓ_p, valSymBShrFracSum o Γ_symB' L' ℓ_p w = valSymBShrFracSum o wit.Γ_symB L' ℓ_p v_old) ∧
       (∀ s e, (Ω'.containsSymB s ∨ s ∈ wit.complSyms) → Γ_symB'.get? s = some e →
         (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit.S.get? (wit.L ℓ)).isSome = true) ∧
         (∀ v_in F_in ℓ, e.innerSnap? = some (v_in, F_in) → (v_in.containsLoanShr ℓ = true ∨ v_in.containsBorrowShrRes ℓ = true) → (wit.S.get? (wit.L ℓ)).isSome = true))) →
      (OwnLocalSlots sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω₁ ∗
       OwnAnonSlots sc.env wit.L Γ' Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω₁ ∗
       BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω₁ ∗
       InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω₁ (env_exec.withVals (fun _ => env'.vals)) ∗
       InterpAbsShrDag sc.env wit.L Γ' Γ_symB' wit.S γt wit.shrReqs wit.F_abs Ω₁ ∗
       wit.ledger.inv ∗ wit.absLedger.inv ∗ wit.statRes.inv ∗
       ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms) ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt Ω' env', CharonStateInterpBody sc γt γf fr Ω' env' wit' := by
    intro Γ' Γ_symB' ⟨hpres_ns, hcoh', hsb_w, hpinB'⟩
    have hpr_all := hctx_pres Γ' Γ_symB' hpres_ns
    have hsum_eq : ∀ o L' ℓ_p, stateShrFracSumPhys o sc.env.krate Ω' Γ_symB' L' wit.F_loc wit.F_anon F_abs' ℓ_p wit.complSyms =
        stateShrFracSumPhys o sc.env.krate Ω wit.Γ_symB L' wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := fun o L' ℓ_p => by
      have hloc_s : (Ω'.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o L' (wit.F_loc p.1) ℓ_p v + valSymBShrFracSum o Γ_symB' L' ℓ_p v).sum =
          (Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o L' (wit.F_loc p.1) ℓ_p v + valSymBShrFracSum o wit.Γ_symB L' ℓ_p v).sum := by
        cases t with
        | absHole aid idx C => obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
          refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, sl⟩ hm => by cases sl with | dead _ => rfl | live v =>
            dsimp only; rw [valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hm, val_containsSym_of_containsSymB v hs⟩))).2]
        | symHole h_u => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
          · have hperm := osf_extTreeMap_insert_some_perm Ω.locals (.live (C₂.plug w)) hx
            have hp_old := osf_extTreeMap_erase_cons_perm Ω.locals hx
            rw [(hperm.map _).sum_eq, (hp_old.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]
            have hplug := valFracSums_plug_congr o wit.Γ_symB Γ_symB' L' ℓ_p (fun F₀ => (h0o o L' ℓ_p).2 F₀) (h0w o L' ℓ_p) (hsb_w o L' ℓ_p) C₂ (wit.F_loc x₂) ht_noShr fun s hs =>
              (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x₂, v₀, hx, by rw [← hrt, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C₂ v_old s (.inl hs)⟩))).2
            have hrest : ((Ω.locals.erase x₂).toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o L' (wit.F_loc p.1) ℓ_p v + valSymBShrFracSum o Γ_symB' L' ℓ_p v).sum =
                ((Ω.locals.erase x₂).toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o L' (wit.F_loc p.1) ℓ_p v + valSymBShrFracSum o wit.Γ_symB L' ℓ_p v).sum :=
              os_rat_sum_eq _ _ _ fun ⟨x, sl⟩ hm => by
                have hg := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm; rw [Std.ExtTreeMap.getElem?_erase] at hg
                cases sl with | dead _ => rfl | live v => dsimp only; split at hg <;> cases hg; rename_i hne _
                  rw [valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, ‹_›, val_containsSym_of_containsSymB v hs⟩))).2]
            rw [hrt, hplug.1, hplug.2.2, hrest]
          · refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, sl⟩ hm => by cases sl with | dead _ => rfl | live v =>
              dsimp only; rw [valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hm, val_containsSym_of_containsSymB v hs⟩))).2]
      have han_s : (Ω'.anons.toList.map fun p => valShrFracSum o L' (wit.F_anon p.1) ℓ_p p.2 + valSymBShrFracSum o Γ_symB' L' ℓ_p p.2).sum =
          (Ω.anons.toList.map fun p => valShrFracSum o L' (wit.F_anon p.1) ℓ_p p.2 + valSymBShrFracSum o wit.Γ_symB L' ℓ_p p.2).sum := by
        cases t with
        | absHole aid idx C => obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
          refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => by
            dsimp only; rw [valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mp hm, val_containsSym_of_containsSymB v hs⟩)))).2]
        | symHole h_u => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
          · refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => by
              dsimp only; rw [valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mp hm, val_containsSym_of_containsSymB v hs⟩)))).2]
          · have hperm := osf_extTreeMap_insert_some_perm Ω.anons (C₂.plug w) hu; have hp_old := osf_extTreeMap_erase_cons_perm Ω.anons hu
            rw [(hperm.map _).sum_eq, (hp_old.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]
            have hplug := valFracSums_plug_congr o wit.Γ_symB Γ_symB' L' ℓ_p (fun F₀ => (h0o o L' ℓ_p).2 F₀) (h0w o L' ℓ_p) (hsb_w o L' ℓ_p) C₂ (wit.F_anon u₂) ht_noShr fun s hs =>
              (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u₂, v₀, hu, by rw [← hrt, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C₂ v_old s (.inl hs)⟩)))).2
            have hrest : ((Ω.anons.erase u₂).toList.map fun p => valShrFracSum o L' (wit.F_anon p.1) ℓ_p p.2 + valSymBShrFracSum o Γ_symB' L' ℓ_p p.2).sum =
                ((Ω.anons.erase u₂).toList.map fun p => valShrFracSum o L' (wit.F_anon p.1) ℓ_p p.2 + valSymBShrFracSum o wit.Γ_symB L' ℓ_p p.2).sum :=
              os_rat_sum_eq _ _ _ fun ⟨u, v⟩ hm => by
                have hg := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm; rw [Std.ExtTreeMap.getElem?_erase] at hg
                dsimp only; split at hg <;> cases hg; rename_i hne _
                rw [valSymBShrFracSum_congr_symB o L' ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, ‹_›, val_containsSym_of_containsSymB v hs⟩)))).2]
            rw [hrt, hplug.1, hplug.2.2, hrest]
      have hres_eq : ∀ o L' ℓ_p, stateResOnlyFracSum o Ω' L' wit.F_loc wit.F_anon F_abs' ℓ_p =
          stateResOnlyFracSum o Ω L' wit.F_loc wit.F_anon wit.F_abs ℓ_p := fun o L' ℓ_p => by
        have hloc_r : (Ω'.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valResFracSum o L' (wit.F_loc p.1) ℓ_p v).sum =
            (Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valResFracSum o L' (wit.F_loc p.1) ℓ_p v).sum := by
          cases t with
          | absHole aid idx C => obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd; rfl
          | symHole h_u => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨_, _, _, rfl, _, _, rfl⟩
            · have hperm := osf_extTreeMap_insert_some_perm Ω.locals (.live (C₂.plug w)) hx
              have hp_old := osf_extTreeMap_erase_cons_perm Ω.locals hx
              rw [(hperm.map _).sum_eq, (hp_old.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]
              have hplug := valFracSums_plug_congr o wit.Γ_symB Γ_symB' L' ℓ_p (fun F₀ => (h0o o L' ℓ_p).2 F₀) (h0w o L' ℓ_p) (hsb_w o L' ℓ_p) C₂ (wit.F_loc x₂) ht_noShr fun s hs =>
                (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x₂, v₀, hx, by rw [← hrt, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C₂ v_old s (.inl hs)⟩))).2
              rw [hrt, hplug.2.1]
            · rfl
        have han_r : (Ω'.anons.toList.map fun p => valResFracSum o L' (wit.F_anon p.1) ℓ_p p.2).sum =
            (Ω.anons.toList.map fun p => valResFracSum o L' (wit.F_anon p.1) ℓ_p p.2).sum := by
          cases t with
          | absHole aid idx C => obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd; rfl
          | symHole h_u => rcases symHole_write?_cases hread hupd with ⟨_, _, _, rfl, _, _, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
            · rfl
            · have hperm := osf_extTreeMap_insert_some_perm Ω.anons (C₂.plug w) hu; have hp_old := osf_extTreeMap_erase_cons_perm Ω.anons hu
              rw [(hperm.map _).sum_eq, (hp_old.map _).sum_eq]; simp only [List.map_cons, List.sum_cons]
              have hplug := valFracSums_plug_congr o wit.Γ_symB Γ_symB' L' ℓ_p (fun F₀ => (h0o o L' ℓ_p).2 F₀) (h0w o L' ℓ_p) (hsb_w o L' ℓ_p) C₂ (wit.F_anon u₂) ht_noShr fun s hs =>
                (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u₂, v₀, hu, by rw [← hrt, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C₂ v_old s (.inl hs)⟩)))).2
              rw [hrt, hplug.2.1]
        have habs_step : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac), es.length = fs.length →
            absEntriesResFracSum o L' (stepE es) (expandProjEntriesF pred rep es fs) ℓ_p = absEntriesResFracSum o L' es fs ℓ_p := by
          intro es fs hlen; induction es generalizing fs with
          | nil => cases fs <;> [rfl; cases hlen]
          | cons e es ih => cases fs with | nil => cases hlen | cons f fs =>
            have htl := ih fs (Nat.succ.inj hlen); simp only [stepE, List.flatMap_cons, expandProjEntriesF]
            cases hp : pred e with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, absEntriesResFracSum_cons, htl]
            | true =>
              simp only [↓reduceIte]; obtain ⟨σ, τ, rs, rfl⟩ := hpred e hp
              have hzero1 : absEntriesResFracSum o L' (rep (.projLoans σ τ rs)) ((rep (.projLoans σ τ rs)).map fun _ => AbsEntryFrac.none) ℓ_p = 0 := by
                suffices hs : ∀ xs, absEntriesResFracSum o L' xs (xs.map fun _ => AbsEntryFrac.none) ℓ_p = 0 from hs _
                intro xs; induction xs with | nil => rfl | cons x xs ihx => simp only [List.map_cons, absEntriesResFracSum_cons, ihx]; cases x <;> rfl
              have hlen_r : (rep (.projLoans σ τ rs)).length = ((rep (.projLoans σ τ rs)).map fun _ => AbsEntryFrac.none).length := by simp
              rw [absEntriesResFracSum, List.zip_append hlen_r, List.map_append, List.sum_append]
              change absEntriesResFracSum o L' (rep (.projLoans σ τ rs)) _ ℓ_p + absEntriesResFracSum o L' (stepE es) (expandProjEntriesF pred rep es fs) ℓ_p = _
              rw [hzero1, Rat.zero_add, htl, absEntriesResFracSum_cons]; cases f <;> simp [absEntryResFracVal, Rat.zero_add]
        have habs_r : (Ω'.abs.map fun A => absEntriesResFracSum o L' A.entries (F_abs' A.id) ℓ_p).sum =
            (Ω.abs.map fun A => absEntriesResFracSum o L' A.entries (wit.F_abs A.id) ℓ_p).sum := by
          cases t with
          | absHole aid idx C =>
            obtain ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
            have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
            have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
            have hnd₁ : (Ω₁.abs.map RegionAbs.id).Nodup := by
              have hp_id := (hpΩ₁.trans hpΩ.symm).map RegionAbs.id
              exact (List.Perm.nodup_iff hp_id).mpr (by simpa [findAbs?_id hfa] using hwf.allUniqueAbs)
            have hfa_upd : Ω₁.findAbs? aid = some { A₀ with entries := A₀.entries.set idx (.borrowMut ℓ (C_in.plug w)) } := by
              rw [findAbs?_id hfa]; exact abs_find_of_mem_nodup hnd₁ (hpΩ₁.symm.subset (.head _))
            have hfa_rem : ∀ B ∈ Ω.abs.removeAbs aid, Ω₁.findAbs? B.id = some B := fun B hB =>
              abs_find_of_mem_nodup hnd₁ (hpΩ₁.symm.subset (.tail _ hB))
            have hA₀_len := hF_len A₀ (List.mem_of_find?_eq_some hfa)
            have hf_aid : F_abs' aid = expandProjEntriesF pred rep (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) (wit.F_abs A₀.id) := by
              dsimp only [F_abs']; rw [hfa_upd, findAbs?_id hfa]
            have hhead_r : absEntriesResFracSum o L' (stepE (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w)))) (F_abs' A₀.id) ℓ_p =
                absEntriesResFracSum o L' A₀.entries (wit.F_abs A₀.id) ℓ_p := by
              rw [findAbs?_id hfa, hf_aid, habs_step _ _ (by simp [hA₀_len])]
              obtain ⟨k_lt, _⟩ := List.getElem?_eq_some_iff.mp he₀
              have hF_idx : idx < (wit.F_abs A₀.id).length := by omega
              generalize wit.F_abs A₀.id = fs at hA₀_len hF_idx
              obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
              have hF_split := (List.take_append_getElem fs hF_idx).symm
              have hlt1 : (A₀.entries.take idx).length = (fs.take idx).length := by simp; omega
              rw [hset_eq]; conv_rhs => rw [hA_eq]
              rw [hF_split]; simp only [absEntriesResFracSum, List.zip_append hlt1, List.zip_cons_cons, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
              have hhd_e : absEntryResFracVal o L' ℓ_p (.borrowMut ℓ (C_in.plug w)) fs[idx] =
                  absEntryResFracVal o L' ℓ_p (.borrowMut ℓ (C_in.plug v_old)) fs[idx] := by
                cases hf_i : fs[idx] with
                | none | shr _ => cases C_in.plug w <;> cases C_in.plug v_old <;> rfl
                | sub F₀ =>
                  have hno1 : ∀ τ, C_in.plug w ≠ .ignored τ := fun τ h => by
                    cases C_in with | hole => exact hw_nig τ h | _ => simp [SymValCtx.plug] at h
                  have hno2 : ∀ τ, C_in.plug v_old ≠ .ignored τ := fun τ h => by
                    cases C_in with | hole => rcases hleaf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h | _ => simp [SymValCtx.plug] at h
                  have hpr_in : ∀ s ∈ symBsInCtx C_in, Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs =>
                    (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he₀,
                      by simp only [ovsAbsEntryContainsSymB]; rw [← SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C_in v_old s (.inl hs)⟩)))).2
                  have hpl := valFracSums_plug_congr o wit.Γ_symB Γ_symB' L' ℓ_p (fun F₁ => (h0o o L' ℓ_p).2 F₁) (h0w o L' ℓ_p) (hsb_w o L' ℓ_p) C_in F₀ ht_noShr hpr_in
                  cases hw_c : C_in.plug w with
                  | ignored τ => exact absurd hw_c (hno1 τ)
                  | _ =>
                    cases ho_c : C_in.plug v_old with
                    | ignored τ => exact absurd ho_c (hno2 τ)
                    | _ =>
                      dsimp only [absEntryResFracVal]; rw [← hw_c, ← ho_c, hpl.2.1]
              rw [hhd_e]
            have hrem_r : ((Ω.abs.removeAbs aid).map fun B => absEntriesResFracSum o L' (stepE B.entries) (F_abs' B.id) ℓ_p).sum =
                ((Ω.abs.removeAbs aid).map fun B => absEntriesResFracSum o L' B.entries (wit.F_abs B.id) ℓ_p).sum :=
              os_rat_sum_eq _ _ _ fun B hB => by
                have hmB : B ∈ Ω.abs := hpΩ.symm.subset (.tail _ hB)
                have hfb : F_abs' B.id = expandProjEntriesF pred rep B.entries (wit.F_abs B.id) := by dsimp only [F_abs']; rw [hfa_rem B hB]
                rw [hfb, habs_step B.entries (wit.F_abs B.id) (hF_len B hmB)]
            rw [((hpΩ₁.map fun A => { A with entries := stepE A.entries }).map _).sum_eq, ((hpΩ.map _).sum_eq)]
            simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, findAbs?_id hfa, hhead_r, hrem_r]
          | symHole h_u =>
            have hΩ₁_abs : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd
            have hnd₁ : (Ω₁.abs.map RegionAbs.id).Nodup := hΩ₁_abs ▸ hwf.allUniqueAbs
            rw [List.map_map]; refine os_rat_sum_eq _ _ _ fun B hB => ?_
            have hB' : B ∈ Ω.abs := hΩ₁_abs ▸ hB
            have hfb : F_abs' B.id = expandProjEntriesF pred rep B.entries (wit.F_abs B.id) := by dsimp only [F_abs']; rw [abs_find_of_mem_nodup hnd₁ hB]
            dsimp only [Function.comp_def]; rw [hfb, habs_step B.entries (wit.F_abs B.id) (hF_len B hB')]
        unfold stateResOnlyFracSum; rw [hloc_r, han_r, habs_r]
      have habs_entry_eq : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac), es.length = fs.length →
          (∀ e ∈ es, ∀ s, ovsAbsEntryContainsSymB e s = true → Γ_symB'.get? s = wit.Γ_symB.get? s) →
          absEntriesShrFracSum o L' (stepE es) (expandProjEntriesF pred rep es fs) ℓ_p = absEntriesShrFracSum o L' es fs ℓ_p ∧
          absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p (stepE es) = absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p es ∧
          absEntriesSymBShrFracSum o Γ_symB' L' (stepE es) (expandProjEntriesF pred rep es fs) ℓ_p = absEntriesSymBShrFracSum o wit.Γ_symB L' es fs ℓ_p := by
        intro es fs hlen hgb; induction es generalizing fs with
        | nil => cases fs <;> [exact ⟨rfl, rfl, rfl⟩; cases hlen]
        | cons e es ih => cases fs with | nil => cases hlen | cons f fs =>
          have htl := ih fs (Nat.succ.inj hlen) (fun g hg => hgb g (.tail _ hg))
          simp only [stepE, List.flatMap_cons, expandProjEntriesF]
          cases hp : pred e with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append]
            refine ⟨?_, ?_, ?_⟩
            · simp only [absEntriesShrFracSum_cons, htl.1]
            · simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons] at htl ⊢
              rw [htl.2.1]; congr 1
              cases e with | projBorrows s _ _ => dsimp only; rw [hgb (.projBorrows s _ _) (.head _) s (by simp [ovsAbsEntryContainsSymB])] | _ => rfl
            · simp only [absEntriesSymBShrFracSum_cons, htl.2.2]; congr 1
              cases e with
              | borrowMut _ v => cases f with | none | shr _ => cases v <;> rfl | sub _ => cases v <;> try rfl; all_goals exact valSymBShrFracSum_congr_symB o L' ℓ_p _ fun s hs => hgb _ (.head _) s (by simpa [ovsAbsEntryContainsSymB] using hs)
              | loanShr _ sn => cases f with | none | shr _ => rfl | sub _ => dsimp only [absEntrySymBShrFracVal]; split <;> [rfl; exact valSymBShrFracSum_congr_symB o L' ℓ_p sn fun s hs => hgb _ (.head _) s (by simpa [ovsAbsEntryContainsSymB] using hs)]
              | _ => cases f <;> rfl
          | true =>
            simp only [↓reduceIte]; obtain ⟨σ, τ, rs, rfl⟩ := hpred e hp
            have hlen_r : (rep (.projLoans σ τ rs)).length = ((rep (.projLoans σ τ rs)).map fun _ => AbsEntryFrac.none).length := by simp
            have hzero : ∀ xs : List AbsProjEntry, (∀ x ∈ xs, ∃ σ τ rs, x = .projLoans σ τ rs) →
                absEntriesShrFracSum o L' xs (xs.map fun _ => AbsEntryFrac.none) ℓ_p = 0 ∧
                absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p xs = 0 ∧
                absEntriesSymBShrFracSum o Γ_symB' L' xs (xs.map fun _ => AbsEntryFrac.none) ℓ_p = 0 := fun xs hxs => by
              induction xs with | nil => exact ⟨rfl, rfl, rfl⟩ | cons x xs ihx =>
                obtain ⟨_, _, _, rfl⟩ := hxs x (.head _); have htx := ihx fun y hy => hxs y (.tail _ hy)
                exact ⟨by simp [absEntriesShrFracSum_cons, absEntryShrFracVal, htx.1],
                  by simp [absProjBorrowsShrFracSum, htx.2.1], by simp [absEntriesSymBShrFracSum_cons, absEntrySymBShrFracVal, htx.2.2]⟩
            have hz := hzero (rep (.projLoans σ τ rs)) (hrep _ hp)
            refine ⟨?_, ?_, ?_⟩
            · rw [absEntriesShrFracSum, List.zip_append hlen_r, List.map_append, List.sum_append]
              change absEntriesShrFracSum o L' _ _ ℓ_p + absEntriesShrFracSum o L' (stepE es) (expandProjEntriesF pred rep es fs) ℓ_p = _
              rw [hz.1, Rat.zero_add, htl.1, absEntriesShrFracSum_cons]; cases f <;> simp [absEntryShrFracVal, Rat.zero_add]
            · simp only [absProjBorrowsShrFracSum, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hz htl ⊢
              rw [hz.2.1, Rat.zero_add, htl.2.1, Rat.zero_add]
            · rw [absEntriesSymBShrFracSum, List.zip_append hlen_r, List.map_append, List.sum_append]
              change absEntriesSymBShrFracSum o Γ_symB' L' _ _ ℓ_p + absEntriesSymBShrFracSum o Γ_symB' L' (stepE es) (expandProjEntriesF pred rep es fs) ℓ_p = _
              rw [hz.2.2, Rat.zero_add, htl.2.2, absEntriesSymBShrFracSum_cons]; cases f <;> simp [absEntrySymBShrFracVal, Rat.zero_add]
      have habs_s : (Ω'.abs.map fun A => absEntriesShrFracSum o L' A.entries (F_abs' A.id) ℓ_p +
            absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p A.entries +
            absEntriesSymBShrFracSum o Γ_symB' L' A.entries (F_abs' A.id) ℓ_p).sum =
          (Ω.abs.map fun A => absEntriesShrFracSum o L' A.entries (wit.F_abs A.id) ℓ_p +
            absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p A.entries +
            absEntriesSymBShrFracSum o wit.Γ_symB L' A.entries (wit.F_abs A.id) ℓ_p).sum := by
        cases t with
        | symHole h_u =>
          have hΩ₁_abs : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd
          have hnd₁ : (Ω₁.abs.map RegionAbs.id).Nodup := hΩ₁_abs ▸ hwf.allUniqueAbs
          rw [List.map_map]; refine os_rat_sum_eq _ _ _ fun B hB => ?_
          have hB' : B ∈ Ω.abs := hΩ₁_abs ▸ hB
          have hfb : F_abs' B.id = expandProjEntriesF pred rep B.entries (wit.F_abs B.id) := by dsimp only [F_abs']; rw [abs_find_of_mem_nodup hnd₁ hB]
          have hgb : ∀ e ∈ B.entries, ∀ s, ovsAbsEntryContainsSymB e s = true → Γ_symB'.get? s = wit.Γ_symB.get? s := fun e he s hs =>
            (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨B, hB', e, he, hs⟩)))).2
          have heq := habs_entry_eq B.entries (wit.F_abs B.id) (hF_len B hB') hgb
          dsimp only [Function.comp_def]; rw [hfb, heq.1, heq.2.1, heq.2.2]
        | absHole aid idx C =>
          obtain ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
          have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
          have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
          have hnd₁ : (Ω₁.abs.map RegionAbs.id).Nodup := by
            have hp_id := (hpΩ₁.trans hpΩ.symm).map RegionAbs.id
            exact (List.Perm.nodup_iff hp_id).mpr (by simpa [findAbs?_id hfa] using hwf.allUniqueAbs)
          have hfa_upd : Ω₁.findAbs? aid = some { A₀ with entries := A₀.entries.set idx (.borrowMut ℓ (C_in.plug w)) } := by
            rw [findAbs?_id hfa]; exact abs_find_of_mem_nodup hnd₁ (hpΩ₁.symm.subset (.head _))
          have hfa_rem : ∀ B ∈ Ω.abs.removeAbs aid, Ω₁.findAbs? B.id = some B := fun B hB =>
            abs_find_of_mem_nodup hnd₁ (hpΩ₁.symm.subset (.tail _ hB))
          have hA₀_len := hF_len A₀ (List.mem_of_find?_eq_some hfa)
          have hf_aid : F_abs' A₀.id = expandProjEntriesF pred rep (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) (wit.F_abs A₀.id) := by
            dsimp only [F_abs']; rw [findAbs?_id hfa, hfa_upd]
          have hhead_s : absEntriesShrFracSum o L' (stepE (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w)))) (F_abs' A₀.id) ℓ_p +
                absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p (stepE (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w)))) +
                absEntriesSymBShrFracSum o Γ_symB' L' (stepE (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w)))) (F_abs' A₀.id) ℓ_p =
              absEntriesShrFracSum o L' A₀.entries (wit.F_abs A₀.id) ℓ_p +
                absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p A₀.entries +
                absEntriesSymBShrFracSum o wit.Γ_symB L' A₀.entries (wit.F_abs A₀.id) ℓ_p := by
            obtain ⟨k_lt, _⟩ := List.getElem?_eq_some_iff.mp he₀
            have hF_idx : idx < (wit.F_abs A₀.id).length := by omega
            generalize wit.F_abs A₀.id = fs at hA₀_len hF_idx
            obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
            have hF_split := (List.take_append_getElem fs hF_idx).symm
            have hlt1 : (A₀.entries.take idx).length = (fs.take idx).length := by simp; omega
            have hlt2 : (A₀.entries.drop (idx + 1)).length = (fs.drop (idx + 1)).length := by simp; omega
            have hmem_pre : ∀ e ∈ A₀.entries.take idx, e ∈ A₀.entries := fun e he => hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ he)
            have hmem_post : ∀ e ∈ A₀.entries.drop (idx + 1), e ∈ A₀.entries := fun e he => hA_eq ▸ List.mem_append_right _ he
            have hgb_pre := habs_entry_eq (A₀.entries.take idx) (fs.take idx) hlt1 fun e he s hs =>
              (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, e, hmem_pre e he, hs⟩)))).2
            have hgb_post := habs_entry_eq (A₀.entries.drop (idx + 1)) (fs.drop (idx + 1)) hlt2 fun e he s hs =>
              (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, e, hmem_post e he, hs⟩)))).2
            have hp_w : pred (.borrowMut ℓ (C_in.plug w)) = false := by
              cases hp : pred (.borrowMut ℓ (C_in.plug w)) <;> [rfl; (obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno)]
            have hexp_app : ∀ xs ys fx fy, xs.length = fx.length →
                expandProjEntriesF pred rep (xs ++ ys) (fx ++ fy) = expandProjEntriesF pred rep xs fx ++ expandProjEntriesF pred rep ys fy := by
              intro xs; induction xs with | nil => intro _ fx _ hl; cases fx <;> [rfl; cases hl] | cons x xs ihx =>
                intro ys fx fy hl; cases fx with | nil => cases hl | cons f fx =>
                  simp only [List.cons_append, expandProjEntriesF, List.append_assoc, ihx ys fx fy (Nat.succ.inj hl)]
            have hlen_st : ∀ xs, (stepE (A₀.entries.take idx)).length = (expandProjEntriesF pred rep (A₀.entries.take idx) (fs.take idx)).length :=
              fun _ => expandProjEntriesF_len pred rep _ _ hlt1
            have hstep_w_eq : stepE (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) =
                stepE (A₀.entries.take idx) ++ .borrowMut ℓ (C_in.plug w) :: stepE (A₀.entries.drop (idx + 1)) := by
              rw [hset_eq]; simp [stepE, List.flatMap_append, List.flatMap_cons, hp_w]
            have hf_w_eq : F_abs' A₀.id =
                expandProjEntriesF pred rep (A₀.entries.take idx) (fs.take idx) ++ fs[idx] :: expandProjEntriesF pred rep (A₀.entries.drop (idx + 1)) (fs.drop (idx + 1)) := by
              rw [hf_aid, hset_eq, hF_split, hexp_app _ _ _ _ hlt1]; simp [expandProjEntriesF, hp_w]
            have hzip_split : ∀ (Γ₀ : SymBValEnv) (es1 es2 : List AbsProjEntry) (fs1 fs2 : List AbsEntryFrac), es1.length = fs1.length →
                absEntriesShrFracSum o L' (es1 ++ es2) (fs1 ++ fs2) ℓ_p = absEntriesShrFracSum o L' es1 fs1 ℓ_p + absEntriesShrFracSum o L' es2 fs2 ℓ_p ∧
                absEntriesSymBShrFracSum o Γ₀ L' (es1 ++ es2) (fs1 ++ fs2) ℓ_p = absEntriesSymBShrFracSum o Γ₀ L' es1 fs1 ℓ_p + absEntriesSymBShrFracSum o Γ₀ L' es2 fs2 ℓ_p :=
              fun _ _ _ _ _ hl => ⟨by simp only [absEntriesShrFracSum, List.zip_append hl, List.map_append, List.sum_append],
                by simp only [absEntriesSymBShrFracSum, List.zip_append hl, List.map_append, List.sum_append]⟩
            have hhd_shr : absEntryShrFracVal o L' ℓ_p (.borrowMut ℓ (C_in.plug w)) fs[idx] =
                absEntryShrFracVal o L' ℓ_p (.borrowMut ℓ (C_in.plug v_old)) fs[idx] ∧
                absEntrySymBShrFracVal o Γ_symB' L' ℓ_p (.borrowMut ℓ (C_in.plug w)) fs[idx] =
                absEntrySymBShrFracVal o wit.Γ_symB L' ℓ_p (.borrowMut ℓ (C_in.plug v_old)) fs[idx] := by
              cases hf_i : fs[idx] with
              | none | shr _ => cases C_in.plug w <;> cases C_in.plug v_old <;> exact ⟨rfl, rfl⟩
              | sub F₀ =>
                have hno1 : ∀ τ, C_in.plug w ≠ .ignored τ := fun τ h => by
                  cases C_in with | hole => exact hw_nig τ h | _ => simp [SymValCtx.plug] at h
                have hno2 : ∀ τ, C_in.plug v_old ≠ .ignored τ := fun τ h => by
                  cases C_in with | hole => rcases hleaf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h | _ => simp [SymValCtx.plug] at h
                have hpr_in : ∀ s ∈ symBsInCtx C_in, Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs =>
                  (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, List.mem_of_find?_eq_some hfa, _, List.mem_of_getElem? he₀,
                    by simp only [ovsAbsEntryContainsSymB]; rw [← SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C_in v_old s (.inl hs)⟩)))).2
                have hpl := valFracSums_plug_congr o wit.Γ_symB Γ_symB' L' ℓ_p (fun F₁ => (h0o o L' ℓ_p).2 F₁) (h0w o L' ℓ_p) (hsb_w o L' ℓ_p) C_in F₀ ht_noShr hpr_in
                cases hw_c : C_in.plug w with
                | ignored τ => exact absurd hw_c (hno1 τ)
                | _ =>
                  cases ho_c : C_in.plug v_old with
                  | ignored τ => exact absurd ho_c (hno2 τ)
                  | _ =>
                    refine ⟨?_, ?_⟩ <;> [dsimp only [absEntryShrFracVal]; dsimp only [absEntrySymBShrFracVal]] <;>
                      [rw [← hw_c, ← ho_c, hpl.1]; rw [← hw_c, ← ho_c, hpl.2.2]]
            rw [hstep_w_eq, hf_w_eq]; conv_rhs => rw [hA_eq, hF_split]
            have hz1 := hzip_split Γ_symB' (stepE (A₀.entries.take idx)) (.borrowMut ℓ (C_in.plug w) :: stepE (A₀.entries.drop (idx + 1)))
              (expandProjEntriesF pred rep (A₀.entries.take idx) (fs.take idx)) (fs[idx] :: expandProjEntriesF pred rep (A₀.entries.drop (idx + 1)) (fs.drop (idx + 1))) (hlen_st ())
            have hz2 := hzip_split wit.Γ_symB (A₀.entries.take idx) (.borrowMut ℓ (C_in.plug v_old) :: A₀.entries.drop (idx + 1))
              (fs.take idx) (fs[idx] :: fs.drop (idx + 1)) hlt1
            rw [hz1.1, hz1.2, hz2.1, hz2.2]
            simp only [absEntriesShrFracSum_cons, absEntriesSymBShrFracSum_cons, absProjBorrowsShrFracSum, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
            rw [hgb_pre.1, hgb_pre.2.1, hgb_pre.2.2, hgb_post.1, hgb_post.2.1, hgb_post.2.2, hhd_shr.1, hhd_shr.2]
            change _ + _ + (absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p (stepE (A₀.entries.take idx)) +
              (0 + absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p (stepE (A₀.entries.drop (idx + 1))))) + _ = _
            have hpb_1 : absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p (stepE (A₀.entries.take idx)) =
                absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p (A₀.entries.take idx) := hgb_pre.2.1
            have hpb_2 : absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p (stepE (A₀.entries.drop (idx + 1))) =
                absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p (A₀.entries.drop (idx + 1)) := hgb_post.2.1
            dsimp only [absProjBorrowsShrFracSum] at hpb_1 hpb_2; rw [hpb_1, hpb_2]; ring
          have hrem_s : ((Ω.abs.removeAbs aid).map fun B => absEntriesShrFracSum o L' (stepE B.entries) (F_abs' B.id) ℓ_p +
                absProjBorrowsShrFracSum sc.env.krate Γ_symB' L' ℓ_p (stepE B.entries) +
                absEntriesSymBShrFracSum o Γ_symB' L' (stepE B.entries) (F_abs' B.id) ℓ_p).sum =
              ((Ω.abs.removeAbs aid).map fun B => absEntriesShrFracSum o L' B.entries (wit.F_abs B.id) ℓ_p +
                absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p B.entries +
                absEntriesSymBShrFracSum o wit.Γ_symB L' B.entries (wit.F_abs B.id) ℓ_p).sum :=
            os_rat_sum_eq _ _ _ fun B hB => by
              have hmB : B ∈ Ω.abs := hpΩ.symm.subset (.tail _ hB)
              have hfb : F_abs' B.id = expandProjEntriesF pred rep B.entries (wit.F_abs B.id) := by dsimp only [F_abs']; rw [hfa_rem B hB]
              have hgb : ∀ e ∈ B.entries, ∀ s, ovsAbsEntryContainsSymB e s = true → Γ_symB'.get? s = wit.Γ_symB.get? s := fun e he s hs =>
                (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨B, hmB, e, he, hs⟩)))).2
              have heq := habs_entry_eq B.entries (wit.F_abs B.id) (hF_len B hmB) hgb
              rw [hfb, heq.1, heq.2.1, heq.2.2]
          rw [((hpΩ₁.map fun A => { A with entries := stepE A.entries }).map _).sum_eq, (hpΩ.map _).sum_eq]
          simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, findAbs?_id hfa, hhead_s, hrem_s]
      have hcomp_s : complSymsShrFracSum sc.env.krate Γ_symB' L' ℓ_p wit.complSyms = complSymsShrFracSum sc.env.krate wit.Γ_symB L' ℓ_p wit.complSyms := by
        unfold complSymsShrFracSum; refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
        rw [(hpres_ns s fun hm => (hnot_comp s hm).1 hs).2]
      unfold stateShrFracSumPhys; rw [hloc_s, han_s, habs_s, hcomp_s]
    have hbor_bwd : ∀ ℓ, SymStateContainsBorrowShr Ω ℓ → SymStateContainsBorrowShr Ω' ℓ := fun ℓ ⟨h_b⟩ => by
      have hpl := val_plug_inv_props hnl_o hw_nl hnbsr_o hw_nbsr hnbm_o hw_nbm
      rcases h_b with ⟨x, v, hx, hs⟩ | ⟨u, v, hu, hs⟩ | ⟨A, hA, e, he, hs⟩
      · cases t with
        | absHole aid idx C => obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
          exact Or.inl ⟨x, v, hx, hs⟩
        | symHole h_u => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx₂, hrt₂, rfl⟩ | ⟨_, _, _, rfl, _, _, rfl⟩
          · by_cases hxy : x = x₂
            · subst hxy; rw [hx₂] at hx; cases hx
              exact Or.inl ⟨x, C₂.plug w, by simp [Ω', SymState.getLocal?_setLocal_self], ((hpl C₂).2.2.2.2.2.2 ℓ).mpr (by simpa [hrt₂] using hs)⟩
            · exact Or.inl ⟨x, v, by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx, hs⟩
          · exact Or.inl ⟨x, v, hx, hs⟩
      · cases t with
        | absHole aid idx C => obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
          exact Or.inr (Or.inl ⟨u, v, hu, hs⟩)
        | symHole h_u => rcases symHole_write?_cases hread hupd with ⟨_, _, _, rfl, _, _, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu₂, hrt₂, rfl⟩
          · exact Or.inr (Or.inl ⟨u, v, hu, hs⟩)
          · by_cases huv : u = u₂
            · subst huv; rw [hu₂] at hu; cases hu
              exact Or.inr (Or.inl ⟨u, C₂.plug w, by simp [Ω', SymState.getAnon?_setAnon_self], ((hpl C₂).2.2.2.2.2.2 ℓ).mpr (by simpa [hrt₂] using hs)⟩)
            · exact Or.inr (Or.inl ⟨u, v, by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu, hs⟩)
      · have hkeep_e : ∀ {A₁ : RegionAbs} {e₁ : AbsProjEntry}, A₁ ∈ Ω₁.abs → e₁ ∈ A₁.entries →
            (pred e₁ = false) → (∃ ℓ_a v_a, e₁ = .borrowMut ℓ_a v_a) ∨ (∃ ℓ_a s_a, e₁ = .loanShr ℓ_a s_a) →
            ∃ B ∈ Ω'.abs, ∃ e' ∈ B.entries, e' = e₁ := fun {A₁ e₁} hA₁ he₁ hp _ =>
          ⟨{ A₁ with entries := stepE A₁.entries }, List.mem_map.mpr ⟨A₁, hA₁, rfl⟩, e₁, List.mem_flatMap.mpr ⟨e₁, he₁, by simp [hp]⟩, rfl⟩
        have hnp_m : ∀ {ℓ_a v_a}, pred (.borrowMut ℓ_a v_a) = false := fun {ℓ_a v_a} => by
          cases hp : pred (.borrowMut ℓ_a v_a) <;> [rfl; (obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno)]
        have hnp_s : ∀ {ℓ_a s_a}, pred (.loanShr ℓ_a s_a) = false := fun {ℓ_a s_a} => by
          cases hp : pred (.loanShr ℓ_a s_a) <;> [rfl; (obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno)]
        cases t with
        | symHole _ =>
          have hA₁ : A ∈ Ω₁.abs := by rw [SymHole.write?_abs_eq hupd]; exact hA
          rcases hs with ⟨ℓ_a, v_a, rfl, h1⟩ | ⟨ℓ_a, s_a, rfl, h1⟩
          · obtain ⟨B, hB, e', he', rfl⟩ := hkeep_e hA₁ he hnp_m (Or.inl ⟨ℓ_a, v_a, rfl⟩)
            exact Or.inr (Or.inr ⟨B, hB, _, he', Or.inl ⟨ℓ_a, v_a, rfl, h1⟩⟩)
          · obtain ⟨B, hB, e', he', rfl⟩ := hkeep_e hA₁ he hnp_s (Or.inr ⟨ℓ_a, s_a, rfl⟩)
            exact Or.inr (Or.inr ⟨B, hB, _, he', Or.inr ⟨ℓ_a, s_a, rfl, h1⟩⟩)
        | absHole aid idx C =>
          obtain ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
          have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
          have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
          by_cases hid : A.id = aid
          · have hAe : A = A₀ := hwf.partialWF.abs_eq_of_findAbs? hfa hA hid; subst hAe
            have hAupd : { A₀ with entries := A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)) } ∈ Ω₁.abs := hpΩ₁.symm.subset (.head _)
            obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem?.mp he
            by_cases hkx : k = idx
            · subst hkx; rw [he₀] at hgk; injection hgk with rfl
              rcases hs with ⟨ℓ_a, v_a, heq, h1⟩ | ⟨ℓ_a, s_a, heq, _⟩ <;> try cases heq
              injection heq with rfl rfl
              have he_w : .borrowMut ℓ_b (C_in.plug w) ∈ (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) :=
                List.getElem?_mem (by simp [List.getElem?_set_self (List.getElem?_isSome.mp (by simp [he₀]))])
              obtain ⟨B, hB, e', he', rfl⟩ := hkeep_e hAupd he_w hnp_m (Or.inl ⟨ℓ_b, C_in.plug w, rfl⟩)
              exact Or.inr (Or.inr ⟨B, hB, _, he', Or.inl ⟨ℓ_b, C_in.plug w, rfl, ((hpl C_in).2.2.2.2.2.2 ℓ).mpr h1⟩⟩)
            · have hm_ne : e ∈ (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) :=
                List.getElem?_mem (by rw [List.getElem?_set_ne _ _ (Ne.symm hkx)]; exact hgk)
              rcases hs with ⟨ℓ_a, v_a, rfl, h1⟩ | ⟨ℓ_a, s_a, rfl, h1⟩
              · obtain ⟨B, hB, e', he', rfl⟩ := hkeep_e hAupd hm_ne hnp_m (Or.inl ⟨ℓ_a, v_a, rfl⟩)
                exact Or.inr (Or.inr ⟨B, hB, _, he', Or.inl ⟨ℓ_a, v_a, rfl, h1⟩⟩)
              · obtain ⟨B, hB, e', he', rfl⟩ := hkeep_e hAupd hm_ne hnp_s (Or.inr ⟨ℓ_a, s_a, rfl⟩)
                exact Or.inr (Or.inr ⟨B, hB, _, he', Or.inr ⟨ℓ_a, s_a, rfl, h1⟩⟩)
          · have hrem := (List.mem_cons.mp (hpΩ.subset hA)).resolve_left fun h => hid (h ▸ (findAbs?_id hfa).symm)
            have hA₁ : A ∈ Ω₁.abs := hpΩ₁.symm.subset (.tail _ hrem)
            rcases hs with ⟨ℓ_a, v_a, rfl, h1⟩ | ⟨ℓ_a, s_a, rfl, h1⟩
            · obtain ⟨B, hB, e', he', rfl⟩ := hkeep_e hA₁ he hnp_m (Or.inl ⟨ℓ_a, v_a, rfl⟩)
              exact Or.inr (Or.inr ⟨B, hB, _, he', Or.inl ⟨ℓ_a, v_a, rfl, h1⟩⟩)
            · obtain ⟨B, hB, e', he', rfl⟩ := hkeep_e hA₁ he hnp_s (Or.inr ⟨ℓ_a, s_a, rfl⟩)
              exact Or.inr (Or.inr ⟨B, hB, _, he', Or.inr ⟨ℓ_a, s_a, rfl, h1⟩⟩)
    have hsh_rw : ∀ ℓ_r ℓ_p, RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
        RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω' Γ_symB' wit.L wit.F_loc wit.F_anon F_abs' ℓ_r ℓ_p wit.complSyms := fun ℓ_r ℓ_p ⟨hsb, hal⟩ => by
      refine ⟨⟨fun x v' hx' => ?_, fun u v' hu' => ?_, fun A' hA' => ?_, ?_⟩, ⟨fun ℓ_v hne hL => ?_, fun ℓ_v hne hL => ?_⟩⟩
      · obtain ⟨v, hx, hrel⟩ := hslot_map_all.1 x v' hx'
        rcases hsb.1 x v hx with h0 | hbor
        · left; rcases hrel with rfl | ⟨C, hns, rfl, rfl⟩
          · rw [valSymBShrFracSum_congr_symB wit.S.ownsSnapFn wit.L ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB v hs⟩))).2]; exact h0
          · have hpl := valFracSums_plug_congr wit.S.ownsSnapFn wit.Γ_symB Γ_symB' wit.L ℓ_p (fun F₀ => (h0o wit.S.ownsSnapFn wit.L ℓ_p).2 F₀) (h0w wit.S.ownsSnapFn wit.L ℓ_p) (hsb_w wit.S.ownsSnapFn wit.L ℓ_p) C (wit.F_loc x) hns fun s hs =>
              (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, C.plug v_old, hx, by rw [mem_symBsInVal_iff]; exact mem_symBsInVal_plug C v_old s (.inl hs)⟩))).2
            rw [hpl.2.2]; exact h0
        · exact Or.inr (hbor_bwd ℓ_r hbor)
      · obtain ⟨v, hu, hrel⟩ := hslot_map_all.2 u v' hu'
        rcases hsb.2.1 u v hu with h0 | hbor
        · left; rcases hrel with rfl | ⟨C, hns, rfl, rfl⟩
          · rw [valSymBShrFracSum_congr_symB wit.S.ownsSnapFn wit.L ℓ_p v fun s hs => (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB v hs⟩)))).2]; exact h0
          · have hpl := valFracSums_plug_congr wit.S.ownsSnapFn wit.Γ_symB Γ_symB' wit.L ℓ_p (fun F₀ => (h0o wit.S.ownsSnapFn wit.L ℓ_p).2 F₀) (h0w wit.S.ownsSnapFn wit.L ℓ_p) (hsb_w wit.S.ownsSnapFn wit.L ℓ_p) C (wit.F_anon u) hns fun s hs =>
              (hpr_all s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, C.plug v_old, hu, by rw [mem_symBsInVal_iff]; exact mem_symBsInVal_plug C v_old s (.inl hs)⟩)))).2
            rw [hpl.2.2]; exact h0
        · exact Or.inr (hbor_bwd ℓ_r hbor)
      · obtain ⟨A₀, hA₀, hid, _, heb⟩ := hmem_back A' hA'
        rcases hsb.2.2.1 A₀ hA₀ with h0 | hbor
        · left; have hpb0 : absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p A₀.entries = 0 ∧
              absEntriesSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L A₀.entries (wit.F_abs A₀.id) ℓ_p = 0 := by
            have h1 : 0 ≤ absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p A₀.entries := by
              unfold absProjBorrowsShrFracSum; refine os_rat_sum_nonneg _ _ fun e _ => ?_
              cases e with | projBorrows σ _ R => dsimp only; cases wit.Γ_symB.get? σ with | none => exact Rat.le_refl | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg sc.env.krate wit.L R ℓ_p _ _ _) (symBInnerFracSum_nonneg sc.env.krate wit.L R ℓ_p _) | _ => exact Rat.le_refl
            have h2 := absEntriesSymBShrFracSum_nonneg wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p A₀.entries (wit.F_abs A₀.id)
            exact ⟨by grind, by grind⟩
          have hpb' : absProjBorrowsShrFracSum sc.env.krate Γ_symB' wit.L ℓ_p A'.entries = 0 := by
            unfold absProjBorrowsShrFracSum; refine os_rat_sum_eq_zero _ _ fun e' he' => ?_
            rcases heb e' he' with hm0 | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
            · cases e' with | projBorrows s _ R =>
                dsimp only; rw [(hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, hA₀, _, hm0, by simp [ovsAbsEntryContainsSymB]⟩)))).2]
                exact os_mem_le_rat_sum A₀.entries _ _ (fun x _ => by cases x with | projBorrows s₀ _ R₀ => dsimp only; cases wit.Γ_symB.get? s₀ with | none => exact Rat.le_refl | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg sc.env.krate wit.L R₀ ℓ_p _ _ _) (symBInnerFracSum_nonneg sc.env.krate wit.L R₀ ℓ_p _) | _ => exact Rat.le_refl) hm0 |>.trans hpb0.1 |> fun hle => by
                  have : 0 ≤ match wit.Γ_symB.get? s with | none => (0 : Rat) | some e => typedValShrFracSum sc.env.krate wit.L R ℓ_p e.valSym e.origTy e.fracMap + symBInnerFracSum sc.env.krate wit.L R ℓ_p e := by
                    cases wit.Γ_symB.get? s with | none => exact Rat.le_refl | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg sc.env.krate wit.L R ℓ_p _ _ _) (symBInnerFracSum_nonneg sc.env.krate wit.L R ℓ_p _)
                  linarith
              | _ => rfl
            · rfl | · rfl
          have hes' : absEntriesSymBShrFracSum wit.S.ownsSnapFn Γ_symB' wit.L A'.entries (F_abs' A'.id) ℓ_p = 0 := by
            obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
            have hfA' : F_abs' A₁.id = expandProjEntriesF pred rep A₁.entries (wit.F_abs A₁.id) := by
              dsimp only [F_abs']; cases t with
              | symHole _ => have hnd₁ : (Ω₁.abs.map RegionAbs.id).Nodup := (SymHole.write?_abs_eq hupd) ▸ hwf.allUniqueAbs; rw [abs_find_of_mem_nodup hnd₁ hA₁]
              | absHole aid idx C =>
                obtain ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
                have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
                have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
                have hnd₁ : (Ω₁.abs.map RegionAbs.id).Nodup := (List.Perm.nodup_iff ((hpΩ₁.trans hpΩ.symm).map RegionAbs.id)).mpr (by simpa [findAbs?_id hfa] using hwf.allUniqueAbs)
                rw [abs_find_of_mem_nodup hnd₁ hA₁]
            have hA₁_len : A₁.entries.length = (wit.F_abs A₁.id).length := by
              cases t with
              | symHole _ => rw [SymHole.write?_abs_eq hupd] at hA₁; exact hF_len A₁ hA₁
              | absHole aid idx C =>
                obtain ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
                have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
                have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
                rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
                · simp [findAbs?_id hfa, hF_len A_t (List.mem_of_find?_eq_some hfa)]
                · exact hF_len A₁ (hpΩ.symm.subset (.tail _ hrem))
            have hzip_mem : ∀ p ∈ (stepE A₁.entries).zip (F_abs' A₁.id), absEntrySymBShrFracVal wit.S.ownsSnapFn Γ_symB' wit.L ℓ_p p.1 p.2 = 0 := by
              rw [hfA']; clear hpb' hA' hmem_back
              intro p hp
              have hzip_step : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac), es.length = fs.length →
                  ∀ p ∈ (stepE es).zip (expandProjEntriesF pred rep es fs),
                    (∃ q ∈ es.zip fs, pred q.1 = false ∧ p = q) ∨ (∃ σ τ rs, p.1 = .projLoans σ τ rs ∧ p.2 = .none) := by
                intro es; induction es with | nil => intro fs hl p hp; cases fs <;> [cases hp; cases hl] | cons e es ih =>
                  intro fs hl p hp; cases fs with | nil => cases hl | cons f fs =>
                    simp only [stepE, List.flatMap_cons, expandProjEntriesF] at hp
                    cases hpe : pred e with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.zip_cons_cons, List.mem_cons] at hp
                      rcases hp with rfl | htl
                      · exact Or.inl ⟨(e, f), .head _, hpe, rfl⟩
                      · obtain ⟨q, hq, hq2⟩ | h2 := ih fs (Nat.succ.inj hl) p htl; exact Or.inl ⟨q, .tail _ hq, hq2⟩; exact Or.inr h2
                    | true =>
                      simp only [↓reduceIte] at hp
                      have hlen_r : (rep e).length = ((rep e).map fun _ => AbsEntryFrac.none).length := by simp
                      rw [List.zip_append hlen_r, List.mem_append] at hp; rcases hp with h1 | h2
                      · obtain ⟨σ, τ, rs, rfl⟩ := hpred e hpe
                        have hmem_m : ∀ xs : List AbsProjEntry, (∀ x ∈ xs, ∃ σ τ rs, x = .projLoans σ τ rs) →
                            ∀ p ∈ xs.zip (xs.map fun _ => AbsEntryFrac.none), ∃ σ τ rs, p.1 = .projLoans σ τ rs ∧ p.2 = .none := by
                          intro xs hxs q hq; induction xs with | nil => cases hq | cons x xs ihx =>
                            simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
                            rcases hq with rfl | hq'; obtain ⟨σ', τ', rs', rfl⟩ := hxs x (.head _); exact ⟨σ', τ', rs', rfl, rfl⟩
                            exact ihx (fun y hy => hxs y (.tail _ hy)) q hq'
                        exact Or.inr (hmem_m _ (hrep _ hpe) p h1)
                      · obtain ⟨q, hq, hq2⟩ | h2' := ih fs (Nat.succ.inj hl) p h2; exact Or.inl ⟨q, .tail _ hq, hq2⟩; exact Or.inr h2'
              rcases hzip_step A₁.entries (wit.F_abs A₁.id) hA₁_len p hp with ⟨⟨e₁, f₁⟩, hq, hnp, rfl⟩ | ⟨σ, τ, rs, h1, h2⟩
              swap; · rw [h1, h2]; rfl
              have hzero_old : ∀ (e₀ : AbsProjEntry) (f₀ : AbsEntryFrac), (e₀, f₀) ∈ A₀.entries.zip (wit.F_abs A₀.id) →
                  absEntrySymBShrFracVal wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p e₀ f₀ = 0 := fun e₀ f₀ hmem => by
                have := os_mem_le_rat_sum (A₀.entries.zip (wit.F_abs A₀.id)) _ (e₀, f₀) (fun ⟨a, b⟩ _ => absEntrySymBShrFracVal_nonneg wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p a b) hmem
                have := absEntrySymBShrFracVal_nonneg wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p e₀ f₀
                dsimp only [absEntriesSymBShrFracSum] at hpb0; linarith [hpb0.2]
              cases t with
              | symHole _ =>
                have hAeq : A₁ = A₀ := hwf.partialWF.abs_eq_of_findAbs? (abs_find_of_mem_nodup hwf.allUniqueAbs hA₀) (by rw [SymHole.write?_abs_eq hupd] at hA₁; exact hA₁) hid
                subst hAeq
                have hcz : absEntrySymBShrFracVal wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p e₁ f₁ = 0 := hzero_old e₁ f₁ hq
                have hmem_e₁ : e₁ ∈ A₀.entries := (List.of_mem_zip hq).1
                cases e₁ with
                | borrowMut _ v => cases f₁ with | none | shr _ => cases v <;> rfl | sub F_in =>
                  cases v <;> try rfl; all_goals (dsimp only [absEntrySymBShrFracVal] at hcz ⊢; rw [valSymBShrFracSum_congr_symB wit.S.ownsSnapFn wit.L ℓ_p _ fun s hs => (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, hA₀, _, hmem_e₁, by simpa [ovsAbsEntryContainsSymB] using hs⟩)))).2]; exact hcz)
                | loanShr _ sn => cases f₁ with | none | shr _ => rfl | sub F_in =>
                  dsimp only [absEntrySymBShrFracVal] at hcz ⊢; split <;> [rfl; (rw [valSymBShrFracSum_congr_symB wit.S.ownsSnapFn wit.L ℓ_p sn fun s hs => (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, hA₀, _, hmem_e₁, by simpa [ovsAbsEntryContainsSymB] using hs⟩)))).2]; exact hcz)]
                | _ => cases f₁ <;> rfl
              | absHole aid idx C =>
                obtain ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
                have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
                have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
                rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
                · have hAt_eq : A_t = A₀ := hwf.partialWF.abs_eq_of_findAbs? hfa hA₀ hid.symm; subst hAt_eq
                  rw [findAbs?_id hfa] at hA₁_len hq ⊢
                  obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ_b (C_in.plug v_old)) (.borrowMut ℓ_b (C_in.plug w)) he₀
                  obtain ⟨k_lt, _⟩ := List.getElem?_eq_some_iff.mp he₀
                  have hF_idx : idx < (wit.F_abs A₀.id).length := by have := hF_len A₀ hA₀; omega
                  have hF_split := (List.take_append_getElem (wit.F_abs A₀.id) hF_idx).symm
                  have hlt1 : (A₀.entries.take idx).length = ((wit.F_abs A₀.id).take idx).length := by have := hF_len A₀ hA₀; simp; omega
                  rw [hset_eq] at hq; conv at hq => arg 2; arg 2; rw [hF_split]
                  rw [List.zip_append hlt1, List.mem_append, List.zip_cons_cons, List.mem_cons] at hq
                  have hcongr_old : ∀ e₀ f₀, e₀ ∈ A₀.entries → absEntrySymBShrFracVal wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p e₀ f₀ = 0 →
                      absEntrySymBShrFracVal wit.S.ownsSnapFn Γ_symB' wit.L ℓ_p e₀ f₀ = 0 := fun e₀ f₀ hm0 hcz => by
                    cases e₀ with
                    | borrowMut _ v => cases f₀ with | none | shr _ => cases v <;> rfl | sub F_in =>
                      cases v <;> try rfl; all_goals (dsimp only [absEntrySymBShrFracVal] at hcz ⊢; rw [valSymBShrFracSum_congr_symB wit.S.ownsSnapFn wit.L ℓ_p _ fun s hs => (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, hA₀, _, hm0, by simpa [ovsAbsEntryContainsSymB] using hs⟩)))).2]; exact hcz)
                    | loanShr _ sn => cases f₀ with | none | shr _ => rfl | sub F_in =>
                      dsimp only [absEntrySymBShrFracVal] at hcz ⊢; split <;> [rfl; (rw [valSymBShrFracSum_congr_symB wit.S.ownsSnapFn wit.L ℓ_p sn fun s hs => (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, hA₀, _, hm0, by simpa [ovsAbsEntryContainsSymB] using hs⟩)))).2]; exact hcz)]
                    | _ => cases f₀ <;> rfl
                  rcases hq with hpre | rfl | hpost
                  · have hq0 : (e₁, f₁) ∈ A₀.entries.zip (wit.F_abs A₀.id) := by
                      conv => rhs; rw [hA_eq, hF_split]; rw [List.zip_append hlt1]; exact List.mem_append_left _ hpre
                    exact hcongr_old e₁ f₁ (hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ (List.of_mem_zip hpre).1)) (hzero_old e₁ f₁ hq0)
                  · have hq0 : (.borrowMut ℓ_b (C_in.plug v_old), (wit.F_abs A₀.id)[idx]) ∈ A₀.entries.zip (wit.F_abs A₀.id) := by
                      conv => rhs; rw [hA_eq, hF_split]; rw [List.zip_append hlt1]; exact List.mem_append_right _ (.head _)
                    have hcz := hzero_old _ _ hq0
                    cases hf_i : (wit.F_abs A₀.id)[idx] with
                    | none | shr _ => cases C_in.plug w <;> rfl
                    | sub F₀ =>
                      have hno1 : ∀ τ, C_in.plug w ≠ .ignored τ := fun τ h => by cases C_in with | hole => exact hw_nig τ h | _ => simp [SymValCtx.plug] at h
                      have hno2 : ∀ τ, C_in.plug v_old ≠ .ignored τ := fun τ h => by cases C_in with | hole => rcases hleaf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h | _ => simp [SymValCtx.plug] at h
                      have hpr_in : ∀ s ∈ symBsInCtx C_in, Γ_symB'.get? s = wit.Γ_symB.get? s := fun s hs =>
                        (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, hA₀, _, List.mem_of_getElem? he₀, by simp only [ovsAbsEntryContainsSymB]; rw [← SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C_in v_old s (.inl hs)⟩)))).2
                      have hpl := valFracSums_plug_congr wit.S.ownsSnapFn wit.Γ_symB Γ_symB' wit.L ℓ_p (fun F₁ => (h0o wit.S.ownsSnapFn wit.L ℓ_p).2 F₁) (h0w wit.S.ownsSnapFn wit.L ℓ_p) (hsb_w wit.S.ownsSnapFn wit.L ℓ_p) C_in F₀ ht_noShr hpr_in
                      cases hw_c : C_in.plug w with
                      | ignored τ => exact absurd hw_c (hno1 τ)
                      | _ =>
                        cases ho_c : C_in.plug v_old with
                        | ignored τ => exact absurd ho_c (hno2 τ)
                        | _ =>
                          dsimp only [absEntrySymBShrFracVal] at hcz ⊢; rw [hf_i] at hcz; dsimp only at hcz; rw [← hw_c, hpl.2.2, ho_c]; exact hcz
                  · have hq0 : (e₁, f₁) ∈ A₀.entries.zip (wit.F_abs A₀.id) := by
                      conv => rhs; rw [hA_eq, hF_split]; rw [List.zip_append hlt1]; exact List.mem_append_right _ (.tail _ hpost)
                    exact hcongr_old e₁ f₁ (hA_eq ▸ List.mem_append_right _ (List.of_mem_zip hpost).1) (hzero_old e₁ f₁ hq0)
                · have hAeq : A₁ = A₀ := by
                    have hm1 := hpΩ.symm.subset (.tail _ hrem)
                    exact hwf.partialWF.abs_eq_of_findAbs? (abs_find_of_mem_nodup hwf.allUniqueAbs hm1) hA₀ hid
                  subst hAeq
                  have hcz := hzero_old e₁ f₁ hq
                  have hmem_e₁ : e₁ ∈ A₀.entries := (List.of_mem_zip hq).1
                  cases e₁ with
                  | borrowMut _ v => cases f₁ with | none | shr _ => cases v <;> rfl | sub F_in =>
                    cases v <;> try rfl; all_goals (dsimp only [absEntrySymBShrFracVal] at hcz ⊢; rw [valSymBShrFracSum_congr_symB wit.S.ownsSnapFn wit.L ℓ_p _ fun s hs => (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, hA₀, _, hmem_e₁, by simpa [ovsAbsEntryContainsSymB] using hs⟩)))).2]; exact hcz)
                  | loanShr _ sn => cases f₁ with | none | shr _ => rfl | sub F_in =>
                    dsimp only [absEntrySymBShrFracVal] at hcz ⊢; split <;> [rfl; (rw [valSymBShrFracSum_congr_symB wit.S.ownsSnapFn wit.L ℓ_p sn fun s hs => (hpr_all s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A₀, hA₀, _, hmem_e₁, by simpa [ovsAbsEntryContainsSymB] using hs⟩)))).2]; exact hcz)]
                  | _ => cases f₁ <;> rfl
            unfold absEntriesSymBShrFracSum; refine os_rat_sum_eq_zero _ _ fun p hp => ?_; exact hzip_mem p hp
          rw [hpb', hes', Rat.add_zero]
        | Or.inr hbor => exact Or.inr (hbor_bwd ℓ_r hbor)
      · rcases hsb.2.2.2 with h0 | hbor; · left; rw [hcomp_s]; exact h0 | · exact Or.inr (hbor_bwd ℓ_r hbor)
      · rcases hal.1 ℓ_v hne hL with h0 | hbor
        · left; exact (hsum_eq (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ_v).trans h0
        · exact Or.inr (hbor_bwd ℓ_r hbor)
      · exact (hres_eq (fun ℓ => wit.S.ownsSnapFn (wit.L ℓ)) id ℓ_v).trans (hal.2 ℓ_v hne hL)
    obtain ⟨ledger', hLed, hsn_eq⟩ := os_localLedger_transport wit.ledger (fun e he => { e with
        hosted := (hshr_rw e.ℓ_root).mpr e.hosted, hsum := (hsum_eq wit.S.ownsSnapFn wit.L e.ℓ_phys).symm ▸ e.hsum
        hshadow := hsh_rw e.ℓ_root e.ℓ_phys e.hshadow
        ownSnapToFrac := fun L₁' Γ₁' Γ_symB₁' S₁' hL1 hΓ1 hΓB1 hS1 v' => e.ownSnapToFrac L₁' Γ₁' Γ_symB₁' S₁' hL1
          (fun s hs => (hΓ1 s hs).trans ((hpres_ns s fun hm => (hsnap_fresh e he s hm).1 ▸ by simp at hs).1))
          (fun s hs => (hΓB1 s hs).trans ((hpres_ns s fun hm => (hsnap_fresh e he s hm).2 ▸ by simp at hs).2)) hS1 v' })
      (fun _ _ => rfl) (fun _ _ => rfl) (fun ℓ h => (hshr_rw ℓ).mp h)
    obtain ⟨absLedger', hAbsLed⟩ := wit.absLedger.transport_congr wit.L Γ_symB' wit.S Ω' wit.F_loc wit.F_anon F_abs' wit.shrReqs wit.complSyms
      (fun ℓ_r ⟨A', hA', sn, he'⟩ => by obtain ⟨A₀, hA₀, _, _, heb⟩ := hmem_back A' hA'; rcases heb (.loanShr ℓ_r sn) he' with hm | ⟨_, _, _, hno⟩ | ⟨_, _, _, _, _, _, _, hno⟩ <;> try cases hno; exact ⟨A₀, hA₀, sn, hm⟩)
      (fun e _ => e.hL) (fun e _ => e.hS)
      (fun e _ ⟨A₀, hA₀, hid, sn, hm⟩ => by obtain ⟨A', hA', hid', _, he'⟩ := hhost_keep A₀ hA₀ e.ℓ_root sn hm; exact ⟨A', hA', hid'.trans hid, sn, he'⟩)
      (fun e _ => ⟨fun A' hA' hid hce => by obtain ⟨A₀, hA₀, hid', hce', _⟩ := hmem_back A' hA'; exact e.hq_tot.1 A₀ hA₀ (hid'.symm.trans hid) (hce'.symm.trans hce),
        fun A' hA' hid hce => by obtain ⟨A₀, hA₀, hid', hce', _⟩ := hmem_back A' hA'; exact e.hq_tot.2 A₀ hA₀ (hid'.symm.trans hid) (hce'.symm.trans hce)⟩)
      (fun e _ => (hsum_eq wit.S.ownsSnapFn wit.L e.ℓ_phys).symm) (fun e _ => hsh_rw e.ℓ_root e.ℓ_phys)
    let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglob) :=
      { wit.statRes with covers := fun ℓ ty h => wit.statRes.covers ℓ ty (by rw [crateStaticView_getStaticLoan?] at h ⊢; simpa [SymState.getStaticLoan?, hstat_eq] using h) }
    have hinj' : RootLoanMapInj sc.ext (Ω'.crateStaticView sc.sglob) sc.sglob wit.L := by
      have hshr_v : ∀ ℓ, SymHoleHostedLoanShr (Ω'.crateStaticView sc.sglob) ℓ → SymHoleHostedLoanShr (Ω.crateStaticView sc.sglob) ℓ := fun ℓ h => by
        simp only [SymHoleHostedLoanShr, SymHole.read?, crateStaticView_getLocal?, crateStaticView_getAnon?] at h ⊢; exact (hshr_rw ℓ).mp h
      have hmut_v : ∀ ℓ, SymHoleHostedLoanMut (Ω'.crateStaticView sc.sglob) ℓ → SymHoleHostedLoanMut (Ω.crateStaticView sc.sglob) ℓ := fun ℓ h => by
        simp only [SymHoleHostedLoanMut, SymHole.read?, crateStaticView_getLocal?, crateStaticView_getAnon?] at h ⊢; exact (hmut_rw ℓ).mp h
      have hext_v : ∀ ℓ, ExtMutInNonEndAbs sc.ext (Ω'.crateStaticView sc.sglob) ℓ → ExtMutInNonEndAbs sc.ext (Ω.crateStaticView sc.sglob) ℓ := fun ℓ h => by
        simpa only [ExtMutInNonEndAbs, crateStaticView_abs] using hext_m ℓ h
      refine os_rootLoanMapInj_of_sub hinj (fun ℓ ty h => by rw [crateStaticView_getStaticLoan?] at h ⊢; simpa [SymState.getStaticLoan?, hstat_eq] using h)
        (fun ℓ h => by rcases h with h | h | h | h; exact Or.inl (hshr_v ℓ h); exact Or.inr (Or.inl (by rw [crateStaticView_getStaticLoan?] at h ⊢; simpa [SymState.getStaticLoan?, hstat_eq] using h)); exact Or.inr (Or.inr (Or.inl (hmut_v ℓ h))); exact Or.inr (Or.inr (Or.inr (hext_v ℓ h))))
        (fun ℓ h => by rcases h with h | h | h; exact Or.inl (hshr_v ℓ h); exact Or.inr (Or.inl (hmut_v ℓ h)); exact Or.inr (Or.inr (hext_v ℓ h)))
    have hwire' : CharonWireCoherent Ω' env'.innerOrigin wit.ectx :=
      { outerPipeIn_backed := fun C' hC' x hx => by
          obtain ⟨C₀, hC₀, hid, _, hpar, _⟩ := hmem_back C' hC'
          obtain ⟨P₀, hP₀, hp1, hp2⟩ := hwire.outerPipeIn_backed C₀ hC₀ x (hid ▸ hx)
          obtain ⟨P', hP', hidP, _⟩ := by
            cases t with
            | symHole _ => exact ⟨P₀, List.mem_map.mpr ⟨P₀, by rw [SymHole.write?_abs_eq hupd]; exact hP₀, rfl⟩, rfl, rfl⟩
            | absHole aid idx C_t =>
              obtain ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C_t rfl) ht_noShr hleaf hupd
              have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
              have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
              by_cases hid₀ : P₀.id = aid
              · have hPe : P₀ = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hP₀ hid₀; subst hPe
                exact ⟨_, List.mem_map.mpr ⟨_, hpΩ₁.symm.subset (.head _), rfl⟩, rfl, rfl⟩
              · have hrem := (List.mem_cons.mp (hpΩ.subset hP₀)).resolve_left fun h => hid₀ (h ▸ (findAbs?_id hfa).symm)
                exact ⟨_, List.mem_map.mpr ⟨_, hpΩ₁.symm.subset (.tail _ hrem), rfl⟩, rfl, rfl⟩
          exact ⟨P', hP', hidP ▸ hpar ▸ hp1, hp2⟩
        innerIn_backed := fun C' hC' o r τ hm => by
          obtain ⟨C₀, hC₀, hid, _, hpar, hregs, _⟩ := hmem_back C' hC'
          obtain ⟨hr, hne, hbk⟩ := hwire.innerIn_backed C₀ hC₀ o r τ (hid ▸ hm)
          refine ⟨hregs ▸ hr, hne, ?_⟩
          have hfind_P : ∀ P₀ ∈ Ω.abs, ∃ P' ∈ Ω'.abs, P'.id = P₀.id ∧ P'.canEnd = P₀.canEnd ∧ P'.parents = P₀.parents := fun P₀ hP₀ => by
            cases t with
            | symHole _ => exact ⟨P₀, List.mem_map.mpr ⟨P₀, by rw [SymHole.write?_abs_eq hupd]; exact hP₀, rfl⟩, rfl, rfl, rfl⟩
            | absHole aid idx C_t =>
              obtain ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C_t rfl) ht_noShr hleaf hupd
              have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
              have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
              by_cases hid₀ : P₀.id = aid
              · have hPe : P₀ = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hP₀ hid₀; subst hPe
                exact ⟨_, List.mem_map.mpr ⟨_, hpΩ₁.symm.subset (.head _), rfl⟩, rfl, rfl, rfl⟩
              · have hrem := (List.mem_cons.mp (hpΩ.subset hP₀)).resolve_left fun h => hid₀ (h ▸ (findAbs?_id hfa).symm)
                exact ⟨_, List.mem_map.mpr ⟨_, hpΩ₁.symm.subset (.tail _ hrem), rfl⟩, rfl, rfl, rfl⟩
          rcases hbk with ⟨P₀, hP₀, hp1, ℓ₀, v₀, ty₀, hm₀, hpt₀, hhb₀, hio₀, hrest₀⟩ | ⟨M₀, hM₀, hp1, hdisj⟩
          · left; cases t with
            | symHole _ =>
              have hP' : { P₀ with entries := stepE P₀.entries } ∈ Ω'.abs := List.mem_map.mpr ⟨P₀, by rw [SymHole.write?_abs_eq hupd]; exact hP₀, rfl⟩
              have hm' : .borrowMut ℓ₀ v₀ ∈ stepE P₀.entries := List.mem_flatMap.mpr ⟨.borrowMut ℓ₀ v₀, hm₀, by
                cases hp : pred (.borrowMut ℓ₀ v₀) <;> [simp [hp]; (obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno)]⟩
              exact ⟨_, hP', hpar ▸ hp1, ℓ₀, v₀, ty₀, hm', hpt₀, hhb₀, henv_pres.1 ▸ hio₀, hrest₀⟩
            | absHole aid idx C_t =>
              obtain ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C_t rfl) ht_noShr hleaf hupd
              have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
              have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
              by_cases hid₀ : P₀.id = aid
              · have hPe : P₀ = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hP₀ hid₀; subst hPe
                let P₁ := { A_t with entries := A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w)) }
                have hP' : { P₁ with entries := stepE P₁.entries } ∈ Ω'.abs := List.mem_map.mpr ⟨P₁, hpΩ₁.symm.subset (.head _), rfl⟩
                obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem?.mp hm₀
                by_cases hkx : k = idx
                · subst hkx; rw [he₀] at hgk; injection hgk with hbm; injection hbm with rfl rfl
                  obtain ⟨v', hpl_w, hpt_w⟩ := habs_pt aid idx (.borrowMut ℓ_b C_in) rfl A_t hfa ℓ_b (C_in.plug v_old) he₀
                  simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hpl_w; rcases hpl_w with ⟨rfl, rfl⟩
                  have hm₁ : .borrowMut ℓ₀ v' ∈ P₁.entries := List.getElem?_mem (by simp [P₁, List.getElem?_set_self (List.getElem?_isSome.mp (by simp [he₀]))])
                  have hm' : .borrowMut ℓ₀ v' ∈ stepE P₁.entries := List.mem_flatMap.mpr ⟨.borrowMut ℓ₀ v', hm₁, by
                    cases hp : pred (.borrowMut ℓ₀ v') <;> [simp [hp]; (obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno)]⟩
                  exact ⟨_, hP', hpar ▸ hp1, ℓ₀, v', ty₀, hm', hpt_w.trans hpt₀, hhb₀, henv_pres.1 ▸ hio₀, hrest₀⟩
                · have hm₁ : .borrowMut ℓ₀ v₀ ∈ P₁.entries := List.getElem?_mem (by simp only [P₁]; rw [List.getElem?_set_ne _ _ (Ne.symm hkx)]; exact hgk)
                  have hm' : .borrowMut ℓ₀ v₀ ∈ stepE P₁.entries := List.mem_flatMap.mpr ⟨.borrowMut ℓ₀ v₀, hm₁, by
                    cases hp : pred (.borrowMut ℓ₀ v₀) <;> [simp [hp]; (obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno)]⟩
                  exact ⟨_, hP', hpar ▸ hp1, ℓ₀, v₀, ty₀, hm', hpt₀, hhb₀, henv_pres.1 ▸ hio₀, hrest₀⟩
              · have hrem := (List.mem_cons.mp (hpΩ.subset hP₀)).resolve_left fun h => hid₀ (h ▸ (findAbs?_id hfa).symm)
                have hP' : { P₀ with entries := stepE P₀.entries } ∈ Ω'.abs := List.mem_map.mpr ⟨P₀, hpΩ₁.symm.subset (.tail _ hrem), rfl⟩
                have hm' : .borrowMut ℓ₀ v₀ ∈ stepE P₀.entries := List.mem_flatMap.mpr ⟨.borrowMut ℓ₀ v₀, hm₀, by
                  cases hp : pred (.borrowMut ℓ₀ v₀) <;> [simp [hp]; (obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno)]⟩
                exact ⟨_, hP', hpar ▸ hp1, ℓ₀, v₀, ty₀, hm', hpt₀, hhb₀, henv_pres.1 ▸ hio₀, hrest₀⟩
          · right; obtain ⟨M', hM', hidM, hceM, hparM⟩ := hfind_P M₀ hM₀
            refine ⟨M', hM', hidM ▸ hpar ▸ hp1, ?_⟩
            rcases hdisj with hc | ⟨P_out, hPo, τ_out, hp_o, rest⟩; · exact Or.inl (hceM ▸ hc)
            · obtain ⟨P', hP', hidP, _⟩ := hfind_P P_out hPo; exact Or.inr ⟨P', hP', τ_out, hidM ▸ hp_o, hidP ▸ rest⟩
        innerOut_backed := fun P' hP' o r τ hm => by
          obtain ⟨P₀, hP₀, hid, _, hpar, hregs, _⟩ := hmem_back P' hP'
          obtain ⟨hr, hne, hbk⟩ := hwire.innerOut_backed P₀ hP₀ o r τ (hid ▸ hm)
          refine ⟨hregs ▸ hr, hne, ?_⟩
          have hfind_P : ∀ A₀ ∈ Ω.abs, ∃ A' ∈ Ω'.abs, A'.id = A₀.id ∧ A'.canEnd = A₀.canEnd ∧
              ∀ ℓ ty_in, .loanMut ℓ ty_in ∈ A₀.entries → .loanMut ℓ ty_in ∈ A'.entries := fun A₀ hA₀ => by
            have hstep_lm : ∀ A₁ ∈ Ω₁.abs, (∀ ℓ ty_in, .loanMut ℓ ty_in ∈ A₀.entries → .loanMut ℓ ty_in ∈ A₁.entries) →
                ∃ A' ∈ Ω'.abs, A'.id = A₁.id ∧ A'.canEnd = A₁.canEnd ∧ ∀ ℓ ty_in, .loanMut ℓ ty_in ∈ A₀.entries → .loanMut ℓ ty_in ∈ A'.entries := fun A₁ hA₁ hmA =>
              ⟨_, List.mem_map.mpr ⟨A₁, hA₁, rfl⟩, rfl, rfl, fun ℓ ty_in hm0 => List.mem_flatMap.mpr ⟨.loanMut ℓ ty_in, hmA ℓ ty_in hm0, by
                cases hp : pred (.loanMut ℓ ty_in) <;> [simp [hp]; (obtain ⟨_, _, _, hno⟩ := hpred _ hp; cases hno)]⟩⟩
            cases t with
            | symHole _ => exact hstep_lm A₀ (by rw [SymHole.write?_abs_eq hupd]; exact hA₀) (fun _ _ h => h)
            | absHole aid idx C_t =>
              obtain ⟨A_t, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C_t rfl) ht_noShr hleaf hupd
              have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
              have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
              by_cases hid₀ : A₀.id = aid
              · have hAe : A₀ = A_t := hwf.partialWF.abs_eq_of_findAbs? hfa hA₀ hid₀; subst hAe
                refine hstep_lm _ (hpΩ₁.symm.subset (.head _)) fun ℓ ty_in hm0 => ?_
                obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem?.mp hm0
                by_cases hkx : k = idx
                · subst hkx; rw [he₀] at hgk; cases hgk
                · exact List.getElem?_mem (by rw [List.getElem?_set_ne _ _ (Ne.symm hkx)]; exact hgk)
              · have hrem := (List.mem_cons.mp (hpΩ.subset hA₀)).resolve_left fun h => hid₀ (h ▸ (findAbs?_id hfa).symm)
                exact hstep_lm A₀ (hpΩ₁.symm.subset (.tail _ hrem)) (fun _ _ h => h)
          rcases hbk with ⟨A₀, hA₀, hp1, ℓ, ty_in, hm₀, hhb, hio, hrest⟩ | ⟨M₀, hM₀, hp1, hdisj⟩
          · obtain ⟨A', hA', hidA, _, hmA⟩ := hfind_P A₀ hA₀
            exact Or.inl ⟨A', hA', hidA ▸ hpar ▸ hp1, ℓ, ty_in, hmA ℓ ty_in hm₀, hhb, henv_pres.1 ▸ hio, hrest⟩
          · obtain ⟨M', hM', hidM, hceM, _⟩ := hfind_P M₀ hM₀
            refine Or.inr ⟨M', hM', hidM ▸ hpar ▸ hp1, ?_⟩
            rcases hdisj with hc | ⟨C_in, hCi, τ_in, hp_i, rest⟩; · exact Or.inl (hceM ▸ hc)
            · obtain ⟨C', hC', hidC, _⟩ := hfind_P C_in hCi; exact Or.inr ⟨C', hC', τ_in, hidM ▸ hp_i, hidC ▸ rest⟩
        loanMut_origin_ty_compat := fun A₁ hA₁ ℓ₁ ty₁ hm₁ A₂ hA₂ ℓ₂ ty₂ hm₂ hio r τ₁ τ₂ hg1 hg2 => by
          obtain ⟨A₁₀, hA₁₀, _, _, heb1⟩ := hmem_back A₁ hA₁; obtain ⟨A₂₀, hA₂₀, _, _, heb2⟩ := hmem_back A₂ hA₂
          have hm₁₀ : .loanMut ℓ₁ ty₁ ∈ A₁₀.entries := by rcases heb1 _ hm₁ with h | ⟨_, _, _, hno⟩ | ⟨_, _, _, _, _, _, _, hno⟩ <;> [exact h; cases hno; cases hno]
          have hm₂₀ : .loanMut ℓ₂ ty₂ ∈ A₂₀.entries := by rcases heb2 _ hm₂ with h | ⟨_, _, _, hno⟩ | ⟨_, _, _, _, _, _, _, hno⟩ <;> [exact h; cases hno; cases hno]
          exact hwire.loanMut_origin_ty_compat A₁₀ hA₁₀ ℓ₁ ty₁ hm₁₀ A₂₀ hA₂₀ ℓ₂ ty₂ hm₂₀ (by simpa [henv_pres.1] using hio) r τ₁ τ₂ hg1 hg2 }
    have hpin_all' : AllShrRefLoansPinned Ω' Γ_symB' wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms := by
      have hpl := val_plug_inv_props hnl_o hw_nl hnbsr_o hw_nbsr hnbm_o hw_nbm
      refine ⟨fun x v' hx' ℓ hlr => ?_, fun u v' hu' ℓ hlr => ?_, fun A' hA' e' he' ℓ hlr => ?_, hpinB', hsn_eq ▸ hpin_all.2.2.2.2⟩
      · obtain ⟨v, hx, hrel⟩ := hslot_map_all.1 x v' hx'
        rcases hrel with rfl | ⟨C, _, rfl, rfl⟩
        · exact hpin_all.1 x v hx ℓ hlr
        · exact hpin_all.1 x (C.plug v_old) hx ℓ (by simpa [(hpl C).2.1 ℓ, (hpl C).2.2.1 ℓ] using hlr)
      · obtain ⟨v, hu, hrel⟩ := hslot_map_all.2 u v' hu'
        rcases hrel with rfl | ⟨C, _, rfl, rfl⟩
        · exact hpin_all.2.1 u v hu ℓ hlr
        · exact hpin_all.2.1 u (C.plug v_old) hu ℓ (by simpa [(hpl C).2.1 ℓ, (hpl C).2.2.1 ℓ] using hlr)
      · obtain ⟨A₀, hA₀, _, _, heb⟩ := hmem_back A' hA'
        rcases heb e' he' with hm | ⟨_, _, _, rfl⟩ | ⟨_, _, ℓ_b, C_in, _, _, hm₀, rfl⟩
        · exact hpin_all.2.2.1 A₀ hA₀ e' hm ℓ hlr
        · simp [AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes] at hlr
        · exact hpin_all.2.2.1 A₀ hA₀ _ (List.mem_of_getElem? hm₀) ℓ (by simpa [AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes, (hpl C_in).2.1 ℓ, (hpl C_in).2.2.1 ℓ] using hlr)
    have huns' : UnsizeReadyInv sc.ctx slotRes' wit.L wit.U Ω' := by
      refine ⟨fun ℓ e₁ e₂ len hact hU heq her a₁ a₂ hlen hcast => ?_,
        fun ℓ_arr e_arr len_arr hm_arr hU A' hA' => ?_,
        fun ℓ e_arr len_arr n hm hU => huns.2.2.1 ℓ e_arr len_arr n (hhas_m ℓ (.array e_arr len_arr) hm) hU,
        fun ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ h1 h2 => huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ (hhas_m _ _ h1) (hhas_m _ _ h2)⟩
      · rw [hslot_loan, hslot_loan]; exact huns.1 ℓ e₁ e₂ len (hloans_sub ℓ hact) hU heq her a₁ a₂ hlen hcast
      · obtain ⟨A₀, hA₀, _, _, heb⟩ := hmem_back A' hA'
        have h0 := huns.2.1 ℓ_arr e_arr len_arr (hhas_m _ _ hm_arr) hU A₀ hA₀
        refine ⟨fun ℓ' ty e_sl hm hsl => ?_, fun ℓ' v' τ e_sl hm hpt hsl => ?_⟩
        · rcases heb _ hm with hm0 | ⟨_, _, _, hno⟩ | ⟨_, _, _, _, _, _, _, hno⟩ <;> try cases hno
          exact h0.1 ℓ' ty e_sl hm0 hsl
        · rcases heb _ hm with hm0 | ⟨_, _, _, hno⟩ | ⟨aid, idx, ℓ_b, C_in, rfl, rfl, hm₀, heq_e⟩ <;> try cases hno
          · exact h0.2 ℓ' v' τ e_sl hm0 hpt hsl
          · injection heq_e with rfl rfl
            obtain ⟨v'', hpl_w, hpt_w⟩ := habs_pt aid idx (.borrowMut ℓ_b C_in) rfl A₀ (abs_find_of_mem_nodup hwf.allUniqueAbs hA₀) ℓ_b (C_in.plug v_old) hm₀
            simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hpl_w; rcases hpl_w with ⟨rfl, rfl⟩
            exact h0.2 ℓ' (C_in.plug v_old) τ e_sl (List.mem_of_getElem? hm₀) (hpt_w.symm.trans hpt) hsl
    have hnd₁_abs : (Ω₁.abs.map RegionAbs.id).Nodup := by
      cases t with
      | symHole _ => rw [SymHole.write?_abs_eq hupd]; exact hwf.allUniqueAbs
      | absHole aid idx C =>
        obtain ⟨A_t, ℓ_b, C_in, hfa, rfl, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
        have hp_id := ((cntPerm_updateAbsEntries_of_findAbs? (A_t.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)).trans
          (cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)).symm).map RegionAbs.id
        exact (List.Perm.nodup_iff hp_id).mpr (by simpa [findAbs?_id hfa] using hwf.allUniqueAbs)
    iintro ⟨Hloc', Han', Hbdp', Hdag1, HshrDag1, Hled, HabsLed, Hstat, Hcomp⟩
    ihave Hdag' := hdag_lift Γ' Γ_symB' $$ Hdag1; ihave HshrDag' := InterpAbsShrDag_expandProjEntries pred rep hpred hrep hnd₁_abs $$ HshrDag1
    have hloc_eq : Ω'.locals = Ω₁.locals := rfl; have han_eq : Ω'.anons = Ω₁.anons := rfl
    let wit' : CharonStateWit sc γt Ω' env' := { wit with Γ := Γ', Γ_symB := Γ_symB', F_abs := F_abs', slotRes := slotRes', ledger := ledger', absLedger := absLedger', statRes := statRes' }
    iexists wit'; unfold CharonStateInterpBody
    isplitr; · ipureintro; exact hwf'
    isplitr; · ipureintro; exact hcoh'
    isplitr; · ipureintro; exact hinj'
    isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns'⟩
    isplitr; · iexact Hsglob
    isplitl [Hloc']; · rw [OwnLocalSlots_congr_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ hloc_eq]; iexact Hloc'
    isplitl [Han']; · rw [OwnAnonSlots_congr_abs _ _ _ _ _ _ _ _ _ _ han_eq]; iexact Han'
    isplitr; · iapply (boxDerefPtrCoherence_congr_abs sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon hloc_eq han_eq); iexact Hbdp'
    isplitl [Hdag']; · iexact Hdag'
    isplitl [HshrDag']; · iexact HshrDag'
    isplitl [Hled]; · iapply hLed; iexact Hled
    isplitl [HabsLed]; · iapply hAbsLed; iexact HabsLed
    isplitl [Hstat]; · iexact Hstat
    isplitl [Hcomp]; · unfold ComplSymsTokBag; refine (expandCore_bigSepL_mono_mem fun s hs => ?_) $$ Hcomp; unfold ComplSymTokEntry; rw [(hpres_ns s fun hm => (hnot_comp s hm).1 hs).2]
    iframe Hlb Hret
  have hctx_Γ_ΓB : ∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
      (∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) →
      (∀ x v, Ω.getLocal? x = some (.live v) → ∀ s, v.containsSym s = true → Γ'.get? s = wit.Γ.get? s) ∧
      (∀ x v, Ω.getLocal? x = some (.live v) → ∀ s, v.containsSymB s = true → Γ_symB'.get? s = wit.Γ_symB.get? s) ∧
      (∀ u v, Ω.getAnon? u = some v → ∀ s, v.containsSym s = true → Γ'.get? s = wit.Γ.get? s) ∧
      (∀ u v, Ω.getAnon? u = some v → ∀ s, v.containsSymB s = true → Γ_symB'.get? s = wit.Γ_symB.get? s) ∧
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ s, e.containsSym s = true → Γ'.get? s = wit.Γ.get? s) ∧
      (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ s, ovsAbsEntryContainsSymB e s = true → Γ_symB'.get? s = wit.Γ_symB.get? s) := fun Γ' Γ_symB' hpr =>
    ⟨fun x v hx s hs => (hctx_pres Γ' Γ_symB' hpr s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, hx, hs⟩))).1,
     fun x v hx s hs => (hctx_pres Γ' Γ_symB' hpr s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB v hs⟩))).2,
     fun u v hu s hs => (hctx_pres Γ' Γ_symB' hpr s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, hu, hs⟩)))).1,
     fun u v hu s hs => (hctx_pres Γ' Γ_symB' hpr s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB v hs⟩)))).2,
     fun A hA e he s hs => (hctx_pres Γ' Γ_symB' hpr s ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hs⟩⟩)))).1,
     fun A hA e he s hs => (hctx_pres Γ' Γ_symB' hpr s (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs⟩)))).2⟩
  have hsymB_ext_fn : ∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
      (∀ s ∉ σs, Γ'.get? s = wit.Γ.get? s ∧ Γ_symB'.get? s = wit.Γ_symB.get? s) →
      ∀ s e, Ω.containsSymB s → wit.Γ_symB.get? s = some e →
        (∀ ℓ, e.valSym.containsLoan ℓ = true → wit.L ℓ = wit.L ℓ) ∧
        (∀ s', e.valSym.containsSym s' = true → Γ'.get? s' = wit.Γ.get? s') ∧
        (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true) → wit.S.get? (wit.L ℓ) = wit.S.get? (wit.L ℓ)) := fun Γ' Γ_symB' hpr s e hcs hg =>
    ⟨fun _ _ => rfl, fun s' hs' => (hpr s' fun hm => by rw [hnot_valSym s e hcs hg s' hm] at hs'; cases hs').1, fun _ _ => rfl⟩
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  have hdag0_repack : ([∗list] A ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx env_exec wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec := by
    iintro Hl; unfold InterpAbsDag; isplitr; · { ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩ }; iexact Hl
  ihave Hdag0 := hdag0_repack $$ HdagL
  have hproj₁ : ProjSlotTyCoherent Ω₁ :=
    projSlotTyCoherent_replaceTarget hfresh_σs hleaf hw_uniq_symB hw_fun_symB hread huniq hnonHole ht_noShr hupd hcoh_d
  have hdag1_sym : ∀ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
      t.insideAbs = false →
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs
          Ω₁ (env_exec.withVals (fun _ => env'.vals)) := by
    intro Γ' Γ_symB' hna
    have hΩ₁_abs : Ω₁.abs = Ω.abs := by cases t with | symHole _ => exact SymHole.write?_abs_eq hupd | absHole _ _ _ => simp [SymLoanTarget.insideAbs] at hna
    have hmut_aux := habs_mut_compat₁ hmut_d
    refine (InterpAbsDag_congr_ctx Γ' Γ' Γ_symB' Γ_symB' wit.S wit.S (fun _ _ => rfl) (hsr_d.mono_active hloans₁_sub)).mp.comp ?_
    unfold InterpAbsDag; iintro ⟨%⟨hwc, hwe, hEv, _, _, _, hfr_0, hio_0, hwu_0, hru_0⟩, Hl⟩
    have hwc1 : EdgeResCtxWF Ω₁ wit.ectx := ⟨hΩ₁_abs ▸ hwc.1, hwc.2.1, fun P hP => by
        rw [hΩ₁_abs] at hP; obtain ⟨hnd, hiff⟩ := hwc.2.2.1 P hP
        exact ⟨hnd, fun cid => (hiff cid).trans ⟨fun ⟨C, hC, hc⟩ => ⟨C, hΩ₁_abs ▸ hC, hc⟩, fun ⟨C, hC, hc⟩ => ⟨C, hΩ₁_abs ▸ hC, hc⟩⟩⟩,
      fun P hP k hk => by rw [hΩ₁_abs] at hP; obtain ⟨h1, h2, h3⟩ := hwc.2.2.2.1 P hP k hk; exact ⟨h1, fun B hB => h2 B (hΩ₁_abs ▸ hB), fun B hB => h3 B (hΩ₁_abs ▸ hB)⟩,
      hΩ₁_abs ▸ hwc.2.2.2.2.1, hΩ₁_abs ▸ hwc.2.2.2.2.2.1,
      fun A hA B hB => hwc.2.2.2.2.2.2.1 A (hΩ₁_abs ▸ hA) B (hΩ₁_abs ▸ hB), fun aid ha => hwc.2.2.2.2.2.2.2 aid (hΩ₁_abs ▸ ha)⟩
    have hwe1 : HandoffEdgesWF Ω₁ wit.edges := fun e he => by simpa [HandoffEdgesWF, hΩ₁_abs] using hwe e he
    isplitr
    · ipureintro; refine ⟨hwc1, hwe1, hEv, hproj₁, hmut_aux, hsr_d.mono_active hloans₁_sub,
        fun aid ha => hfr_0 aid (by simpa [SymState.AbsIdFresh, hΩ₁_abs] using ha),
        fun ℓ hℓ => henv_pres.1 ▸ hio_0 ℓ (hloans₁_sub ℓ hℓ),
        fun A hA => hwu_0 A (hΩ₁_abs ▸ hA), fun A hA => hru_0 A (hΩ₁_abs ▸ hA)⟩
    · rw [hΩ₁_abs]; iapply (dag_bigSepL_congr fun A _ => (OwnAbsDagEntry_congr_ctx (Γ₂ := Γ') (Γ_symB₂ := Γ_symB') (S₂ := wit.S)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)).1.trans
        (OwnAbsDagEntry_congr_back (env₁ := env_exec) (env₂ := env_exec.withVals (fun _ => env'.vals)) rfl))
      iexact Hl
  cases t with
  | symHole h_u =>
    have hbdp1 : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω₁ :=
      BoxDerefPtrCoherence_write_symExpand sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon hleaf hread hupd hnobox $$ Hbdp
    rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
    · icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).1 $$ Hloc with ⟨Hx, Hloc_rem⟩
      by_cases hdg : x₂ = 1 ∧ sc.dropRoot?.isSome = true
      · obtain ⟨rfl, hsome_dg⟩ := hdg
        obtain ⟨cfg, hcfg⟩ := Option.isSome_iff_exists.mp hsome_dg
        rw [hcfg, OwnLocalSlot_dropRoot_eq] at Hx
        icases Hx with ⟨%hll1, Hdg⟩
        cases v₀ with | _ => unfold DropGlueRootSlot at Hdg; icases Hdg with %hf; cases hf | borrowMut ℓ_r v_in =>
          icases (DropGlueRootSlot_live_borrowMut_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr (wit.F_loc 1) cfg ℓ_r v_in).1 $$ Hdg with ⟨Hphys, #Haddr, %hℓ_eq, %v_in_llbc, Hpl, Hfrac⟩
          obtain ⟨C_in, rfl, hrt_in⟩ : ∃ C_in, C₂ = .borrowMut ℓ_r C_in ∧ C_in.plug v_old = v_in := by
            cases C₂ with | hole => rcases hleaf with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [SymValCtx.plug] at hrt <;> rw [← hrt] at h <;> cases h
            | borrowMut _ C_in => simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hrt; exact ⟨C_in, by simp [hrt.1], hrt.2⟩
            | _ => simp [SymValCtx.plug] at hrt
          have hno_in : ∀ ℓ, ctxEnclosesLoanShr ℓ C_in = true → wit.S.ownsSnapFn (wit.L ℓ) = false := fun ℓ hl => by
            have := ctxEnclosesLoanShr_false_of_not_inside C_in (by simpa [SymLoanTarget.insideLoanShr, SymHole.insideLoanShr, SymValCtx.insideLoanShr] using ht_noShr)
            rw [this] at hl; cases hl
          icases (expand_focus_ctx C_in wit.Γ wit.Γ_symB γt (wit.F_loc 1) v_old cfg.innerSymTy v_in_llbc hno_in) $$ Hfrac with ⟨%τ_sub, %v_sub, Hsub, Hwand⟩
          icases hval ((wit.F_loc 1).atCtx C_in) τ_sub v_sub $$ Hsub with ⟨%Γ', %Γ_symB', %hmeta, Hsub'⟩
          have hcg := hctx_Γ_ΓB Γ' Γ_symB' hmeta.1
          ihave Hfrac' := Hwand $$ %Γ' %Γ_symB' %w [] Hsub'
          · ipureintro; refine ⟨fun s hs => hmeta.1 s fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨1, .borrowMut ℓ_r v_in, hx, by rw [← hrt_in, mem_symsInVal_iff]; exact mem_symsInVal_plug C_in v_old s (.inl hs)⟩)),
              fun s hs => (hmeta.1 s fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨1, .borrowMut ℓ_r v_in, hx, by rw [← hrt_in, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C_in v_old s (.inl hs)⟩))).2,
              fun s e hs hg s' hs' => (hmeta.1 s' fun hm => by
                have hcB : Ω.containsSymB s := Or.inl ⟨1, .borrowMut ℓ_r v_in, hx, by rw [← hrt_in, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C_in v_old s (.inl hs)⟩
                rw [hnot_valSym s e hcB hg s' hm] at hs'; cases hs').1, hno_in⟩
          have Hloc_rem' : ([∗list] p ∈ (Ω.locals.erase 1).toList, OwnLocalSlot sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc p.1 p.2) := by
            refine (BigSepL.bigSepL_mono fun _ ⟨y, sy⟩ hm => ?_) $$ Hloc_rem
            have hg := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm; rw [Std.ExtTreeMap.getElem?_erase] at hg
            split at hg <;> cases hg; rename_i hy_ne _; have hy := (Ω.getLocal?_eq_some_iff_mem_toList y sy).mpr (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr ‹_›)
            exact (OwnLocalSlot_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc y sy
              (fun _ _ _ => rfl) (fun _ _ => rfl) (fun s hs => hcg.1 y _ (by cases sy <;> [simp [LocalSlot.containsSym] at hs; exact hy]) s hs)
              (fun s v hvy hs => hcg.2.1 y v (hvy ▸ hy) s hs)
              (fun s e v hvy hs hgB => hsymB_ext_fn Γ' Γ_symB' hmeta.1 s e (Or.inl ⟨y, v, hvy ▸ hy, hs⟩) hgB) (fun _ _ _ => rfl) (fun _ _ => rfl)).1
          have Hx' : OwnLocalSlot sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc 1 (.live (.borrowMut ℓ_r (C_in.plug w))) := by
            rw [hcfg, OwnLocalSlot_dropRoot_eq]; isplitr; · { ipureintro; exact hll1 }
            iapply (DropGlueRootSlot_live_borrowMut_iff sc.env wit.L Γ' Γ_symB' wit.S γt γf fr (wit.F_loc 1) cfg ℓ_r (C_in.plug w)).2
            isplitl [Hphys]; · iexact Hphys; isplitr; · iexact Haddr; isplitr; · { ipureintro; exact hℓ_eq }; iexists v_in_llbc; iframe Hpl Hfrac'
          have Hloc' : OwnLocalSlots sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (Ω.setLocal 1 (.live (.borrowMut ℓ_r (C_in.plug w)))) := by
            iapply (OwnLocalSlots_update_of_erased sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω (.live (.borrowMut ℓ_r (C_in.plug w))) hx).1
            iframe Hx' Hloc_rem'
          have Han' : OwnAnonSlots sc.env wit.L Γ' Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.setLocal 1 (.live (.borrowMut ℓ_r (C_in.plug w)))) := by
            iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon _ (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun u v hu => hcg.2.2.1 u v hu)
              (fun u v hu => hcg.2.2.2.1 u v hu) (fun u v hu s e hs => hsymB_ext_fn Γ' Γ_symB' hmeta.1 s e (Or.inr (Or.inl ⟨u, v, hu, hs⟩))) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1; iexact Han
          have HshrDag1 : InterpAbsShrDag sc.env wit.L Γ' Γ_symB' wit.S γt wit.shrReqs wit.F_abs (Ω.setLocal 1 (.live (.borrowMut ℓ_r (C_in.plug w)))) := by
            rw [InterpAbsShrDag_congr_abs _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)]
            iapply (InterpAbsShrDag_congr_ctx wit.Γ Γ' wit.Γ_symB Γ_symB' wit.S wit.S (fun _ _ => rfl) hcg.2.2.2.2.1 hcg.2.2.2.2.2
              (fun A hA e he s entry hs => hsymB_ext_fn Γ' Γ_symB' hmeta.1 s entry (Or.inr (Or.inr ⟨A, hA, e, he, hs⟩))) (fun _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ _ _ _ _ => rfl)).1
            iexact HshrDag
          have Hdag1 := hdag1_sym Γ' Γ_symB' rfl $$ Hdag0
          iapply (hpost_all Γ' Γ_symB' hmeta); iframe Hloc' Han' hbdp1 Hdag1 HshrDag1 Hled HabsLed Hstat Hcomp
      · have hndg : x₂ ≠ 1 ∨ sc.dropRoot? = none := by cases hdn : sc.dropRoot? <;> [exact Or.inr rfl; (left; intro h1; exact hdg ⟨h1, by simp [hdn]⟩)]
        cases hty : sc.localTy? x₂ with
        | none => unfold OwnLocalSlot at Hx; simp [show ¬ (x₂ = 1 ∧ sc.dropRoot?.isSome) from hdg, hty] at Hx; icases Hx with %hf; cases hf
        | some τ_x => cases hpty : sc.localPty? x₂ with
          | none => unfold OwnLocalSlot at Hx; simp [show ¬ (x₂ = 1 ∧ sc.dropRoot?.isSome) from hdg, hty, hpty] at Hx; icases Hx with %hf; cases hf
          | some pty =>
            rw [OwnLocalSlot_live_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.argCount wit.F_loc wit.llbcLoc hndg hty hpty v₀] at Hx
            icases Hx with ⟨%id_x, %ba, %sz, %al, %rty, %hlay, Hlp, Hlo, Hfrac⟩
            have hno_in : ∀ ℓ, ctxEnclosesLoanShr ℓ C₂ = true → wit.S.ownsSnapFn (wit.L ℓ) = false := fun ℓ hl => by
              have := ctxEnclosesLoanShr_false_of_not_inside C₂ (by simpa [SymLoanTarget.insideLoanShr, SymHole.insideLoanShr] using ht_noShr)
              rw [this] at hl; cases hl
            icases (expand_focus_ctx C₂ wit.Γ wit.Γ_symB γt (wit.F_loc x₂) v_old τ_x (wit.llbcLoc x₂) hno_in) $$ (hrt ▸ Hfrac) with ⟨%τ_sub, %v_sub, Hsub, Hwand⟩
            icases hval ((wit.F_loc x₂).atCtx C₂) τ_sub v_sub $$ Hsub with ⟨%Γ', %Γ_symB', %hmeta, Hsub'⟩
            have hcg := hctx_Γ_ΓB Γ' Γ_symB' hmeta.1
            ihave Hfrac' := Hwand $$ %Γ' %Γ_symB' %w [] Hsub'
            · ipureintro; refine ⟨fun s hs => hmeta.1 s fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x₂, v₀, hx, by rw [← hrt, mem_symsInVal_iff]; exact mem_symsInVal_plug C₂ v_old s (.inl hs)⟩)),
                fun s hs => (hmeta.1 s fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inl ⟨x₂, v₀, hx, by rw [← hrt, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C₂ v_old s (.inl hs)⟩))).2,
                fun s e hs hg s' hs' => (hmeta.1 s' fun hm => by
                  have hcB : Ω.containsSymB s := Or.inl ⟨x₂, v₀, hx, by rw [← hrt, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C₂ v_old s (.inl hs)⟩
                  rw [hnot_valSym s e hcB hg s' hm] at hs'; cases hs').1, hno_in⟩
            have Hloc_rem' : ([∗list] p ∈ (Ω.locals.erase x₂).toList, OwnLocalSlot sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc p.1 p.2) := by
              refine (BigSepL.bigSepL_mono fun _ ⟨y, sy⟩ hm => ?_) $$ Hloc_rem
              have hg := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm; rw [Std.ExtTreeMap.getElem?_erase] at hg
              split at hg <;> cases hg; rename_i hy_ne _; have hy := (Ω.getLocal?_eq_some_iff_mem_toList y sy).mpr (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr ‹_›)
              exact (OwnLocalSlot_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc y sy
                (fun _ _ _ => rfl) (fun _ _ => rfl) (fun s hs => hcg.1 y _ (by cases sy <;> [simp [LocalSlot.containsSym] at hs; exact hy]) s hs)
                (fun s v hvy hs => hcg.2.1 y v (hvy ▸ hy) s hs)
                (fun s e v hvy hs hgB => hsymB_ext_fn Γ' Γ_symB' hmeta.1 s e (Or.inl ⟨y, v, hvy ▸ hy, hs⟩) hgB) (fun _ _ _ => rfl) (fun _ _ => rfl)).1
            have Hx' : OwnLocalSlot sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc x₂ (.live (C₂.plug w)) := by
              rw [OwnLocalSlot_live_eq sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.argCount wit.F_loc wit.llbcLoc hndg hty hpty (C₂.plug w)]
              iexists id_x, ba, sz, al, rty; isplitr; · { ipureintro; exact hlay }; iframe Hlp Hlo Hfrac'
            have Hloc' : OwnLocalSlots sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (Ω.setLocal x₂ (.live (C₂.plug w))) := by
              iapply (OwnLocalSlots_update_of_erased sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω (.live (C₂.plug w)) hx).1
              iframe Hx' Hloc_rem'
            have Han' : OwnAnonSlots sc.env wit.L Γ' Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.setLocal x₂ (.live (C₂.plug w))) := by
              iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon _ (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun u v hu => hcg.2.2.1 u v hu)
                (fun u v hu => hcg.2.2.2.1 u v hu) (fun u v hu s e hs => hsymB_ext_fn Γ' Γ_symB' hmeta.1 s e (Or.inr (Or.inl ⟨u, v, hu, hs⟩))) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1; iexact Han
            have HshrDag1 : InterpAbsShrDag sc.env wit.L Γ' Γ_symB' wit.S γt wit.shrReqs wit.F_abs (Ω.setLocal x₂ (.live (C₂.plug w))) := by
              rw [InterpAbsShrDag_congr_abs _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)]
              iapply (InterpAbsShrDag_congr_ctx wit.Γ Γ' wit.Γ_symB Γ_symB' wit.S wit.S (fun _ _ => rfl) hcg.2.2.2.2.1 hcg.2.2.2.2.2
                (fun A hA e he s entry hs => hsymB_ext_fn Γ' Γ_symB' hmeta.1 s entry (Or.inr (Or.inr ⟨A, hA, e, he, hs⟩))) (fun _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ _ _ _ _ => rfl)).1
              iexact HshrDag
            have Hdag1 := hdag1_sym Γ' Γ_symB' rfl $$ Hdag0
            iapply (hpost_all Γ' Γ_symB' hmeta); iframe Hloc' Han' hbdp1 Hdag1 HshrDag1 Hled HabsLed Hstat Hcomp
    · icases (OwnAnonSlots_extract sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu).1 $$ Han with ⟨Hu, Han_rem⟩
      cases hty : wit.anonTy? u₂ with
      | none => unfold OwnAnonSlot at Hu; simp [hty] at Hu; icases Hu with %hf; cases hf
      | some τ_a =>
        rw [OwnAnonSlot_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.F_anon wit.llbcAnon hty v₀] at Hu
        have hno_in : ∀ ℓ, ctxEnclosesLoanShr ℓ C₂ = true → wit.S.ownsSnapFn (wit.L ℓ) = false := fun ℓ hl => by
          have := ctxEnclosesLoanShr_false_of_not_inside C₂ (by simpa [SymLoanTarget.insideLoanShr, SymHole.insideLoanShr] using ht_noShr)
          rw [this] at hl; cases hl
        icases (expand_focus_ctx C₂ wit.Γ wit.Γ_symB γt (wit.F_anon u₂) v_old τ_a (wit.llbcAnon u₂) hno_in) $$ (hrt ▸ Hu) with ⟨%τ_sub, %v_sub, Hsub, Hwand⟩
        icases hval ((wit.F_anon u₂).atCtx C₂) τ_sub v_sub $$ Hsub with ⟨%Γ', %Γ_symB', %hmeta, Hsub'⟩
        have hcg := hctx_Γ_ΓB Γ' Γ_symB' hmeta.1
        ihave Hu' := Hwand $$ %Γ' %Γ_symB' %w [] Hsub'
        · ipureintro; refine ⟨fun s hs => hmeta.1 s fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u₂, v₀, hu, by rw [← hrt, mem_symsInVal_iff]; exact mem_symsInVal_plug C₂ v_old s (.inl hs)⟩))),
            fun s hs => (hmeta.1 s fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inl ⟨u₂, v₀, hu, by rw [← hrt, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C₂ v_old s (.inl hs)⟩)))).2,
            fun s e hs hg s' hs' => (hmeta.1 s' fun hm => by
              have hcB : Ω.containsSymB s := Or.inr (Or.inl ⟨u₂, v₀, hu, by rw [← hrt, mem_symBsInVal_iff]; exact mem_symBsInVal_plug C₂ v_old s (.inl hs)⟩)
              rw [hnot_valSym s e hcB hg s' hm] at hs'; cases hs').1, hno_in⟩
        have Hloc' : OwnLocalSlots sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (Ω.setAnon u₂ (C₂.plug w)) := by
          iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc _ (fun _ _ => rfl) (fun _ _ _ _ => rfl)
            (fun x s hx => hcg.1 x _ (by cases s <;> [simp [LocalSlot.containsSym] at hx; exact hx])) (fun x v hx => hcg.2.1 x v hx)
            (fun x v hx s e hs => hsymB_ext_fn Γ' Γ_symB' hmeta.1 s e (Or.inl ⟨x, v, hx, hs⟩)) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)).1; iexact Hloc
        have Han_rem' : OwnAnonSlots sc.env wit.L Γ' Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.eraseAnon u₂) := by
          iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon (Ω.eraseAnon u₂) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
            (fun u v hu' => hcg.2.2.1 u v (by simp only [SymState.getAnon?, SymState.eraseAnon, Std.ExtTreeMap.getElem?_erase] at hu'; split at hu' <;> cases hu'; exact hu'))
            (fun u v hu' => hcg.2.2.2.1 u v (by simp only [SymState.getAnon?, SymState.eraseAnon, Std.ExtTreeMap.getElem?_erase] at hu'; split at hu' <;> cases hu'; exact hu'))
            (fun u v hu' s e hs => hsymB_ext_fn Γ' Γ_symB' hmeta.1 s e (Or.inr (Or.inl ⟨u, v, by simp only [SymState.getAnon?, SymState.eraseAnon, Std.ExtTreeMap.getElem?_erase] at hu'; split at hu' <;> cases hu'; exact hu', hs⟩)))
            (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1; iexact Han_rem
        have Han' : OwnAnonSlots sc.env wit.L Γ' Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.setAnon u₂ (C₂.plug w)) := by
          unfold OwnAnonSlots; dsimp only [SymState.setAnon, SymState.eraseAnon] at *
          iapply (osf_bigSepL_perm (osf_extTreeMap_insert_some_perm Ω.anons (C₂.plug w) hu) _).mpr
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [Hu']; · rw [OwnAnonSlot_eq sc.env wit.L Γ' Γ_symB' wit.S γt wit.F_anon wit.llbcAnon hty (C₂.plug w)]; iexact Hu'
          · iexact Han_rem'
        have HshrDag1 : InterpAbsShrDag sc.env wit.L Γ' Γ_symB' wit.S γt wit.shrReqs wit.F_abs (Ω.setAnon u₂ (C₂.plug w)) := by
          rw [InterpAbsShrDag_congr_abs _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)]
          iapply (InterpAbsShrDag_congr_ctx wit.Γ Γ' wit.Γ_symB Γ_symB' wit.S wit.S (fun _ _ => rfl) hcg.2.2.2.2.1 hcg.2.2.2.2.2
            (fun A hA e he s entry hs => hsymB_ext_fn Γ' Γ_symB' hmeta.1 s entry (Or.inr (Or.inr ⟨A, hA, e, he, hs⟩))) (fun _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ _ _ _ _ => rfl)).1
          iexact HshrDag
        have Hdag1 := hdag1_sym Γ' Γ_symB' rfl $$ Hdag0
        iapply (hpost_all Γ' Γ_symB' hmeta); iframe Hloc' Han' hbdp1 Hdag1 HshrDag1 Hled HabsLed Hstat Hcomp
  | absHole aid idx C =>
    obtain ⟨A₀, ℓ_b, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
    have hA₀_mem := List.mem_of_find?_eq_some hfa
    have hshr_nil : wit.shrReqs aid = [] := by
      irevert HshrDag; unfold InterpAbsShrDag; iintro ⟨%⟨_, hm_req, _⟩, _⟩
      cases hrs : wit.shrReqs aid with | nil => rfl | cons p _ =>
        exfalso; obtain ⟨snap, hsn⟩ := hm_req A₀ hA₀_mem p (by rw [hrs]; exact .head _)
        exact ht_noAbsLoanShr aid idx (.borrowMut ℓ_b C_in) rfl A₀ hfa p.1 snap hsn
    have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
    have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) hfa (huniq aid rfl)
    irevert HshrDag; unfold InterpAbsShrDag; iintro ⟨%⟨hnd_req, hm_req, hfr_req⟩, Hshr_list⟩
    ihave Hshr_perm := (BigSepL.bigSepL_perm (PROP := IProp GF) hpΩ).1 $$ Hshr_list
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hshr_perm with ⟨HA_shr, Hrem_shr⟩
    rw [hshr_nil, OwnAbsShrEntry_nil] at HA_shr
    obtain ⟨k_lt, _⟩ := List.getElem?_eq_some_iff.mp he₀
    have hA₀_len := hF_len A₀ hA₀_mem
    have hF_idx : idx < (wit.F_abs aid).length := by rw [← findAbs?_id hfa] at hA₀_len; omega
    obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ_b (C_in.plug v_old)) (.borrowMut ℓ_b (C_in.plug w)) he₀
    have hF_split := (List.take_append_getElem (wit.F_abs aid) hF_idx).symm
    have hlt1 : (A₀.entries.take idx).length = ((wit.F_abs aid).take idx).length := by simp; omega
    unfold InterpAbsEntriesF at HA_shr; icases HA_shr with ⟨_, HA_list⟩
    have hzip_o : A₀.entries.zip (wit.F_abs aid) =
        (A₀.entries.take idx).zip ((wit.F_abs aid).take idx) ++
        (.borrowMut ℓ_b (C_in.plug v_old), (wit.F_abs aid)[idx]) ::
        (A₀.entries.drop (idx + 1)).zip ((wit.F_abs aid).drop (idx + 1)) := by
      conv_lhs => rw [hA_eq, hF_split]; rw [List.zip_append hlt1, List.zip_cons_cons]
    rw [hzip_o] at HA_list
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ HA_list with ⟨Hpre_f, Htl_f⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Htl_f with ⟨He_f, Hpost_f⟩
    have hno_nv : ∀ τ, C_in.plug v_old ≠ .ignored τ := fun τ h => by
      cases C_in with | hole => rcases hleaf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h | _ => simp [SymValCtx.plug] at h
    cases hf_i : (wit.F_abs aid)[idx] with
    | none | shr _ =>
      unfold InterpAbsEntryF at He_f
      cases hcv : C_in.plug v_old with
      | ignored τ => exact absurd hcv (hno_nv τ)
      | _ => simp only [hf_i] at He_f; icases He_f with %hf; cases hf
    | sub F_in =>
      have hno_in : ∀ ℓ, ctxEnclosesLoanShr ℓ C_in = true → wit.S.ownsSnapFn (wit.L ℓ) = false := fun ℓ hl => by
        have := ctxEnclosesLoanShr_false_of_not_inside C_in (by simpa [SymLoanTarget.insideLoanShr, SymValCtx.insideLoanShr] using ht_noShr)
        rw [this] at hl; cases hl
      have Hfrac0 : ∃ (τ_v : SymTy) (v_llbc : LLBCVal), OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in (C_in.plug v_old) τ_v v_llbc := by
        unfold InterpAbsEntryF at He_f
        cases hcv : C_in.plug v_old with
        | ignored τ => exact absurd hcv (hno_nv τ)
        | _ => simp only [hf_i] at He_f; rw [← hcv] at He_f; exact He_f
      icases Hfrac0 with ⟨%τ_v, %v_llbc, Hfrac⟩
      icases (expand_focus_ctx C_in wit.Γ wit.Γ_symB γt F_in v_old τ_v v_llbc hno_in) $$ Hfrac with ⟨%τ_sub, %v_sub, Hsub, Hwand⟩
      icases hval (F_in.atCtx C_in) τ_sub v_sub $$ Hsub with ⟨%Γ', %Γ_symB', %hmeta, Hsub'⟩
      have hcg := hctx_Γ_ΓB Γ' Γ_symB' hmeta.1
      ihave Hfrac' := Hwand $$ %Γ' %Γ_symB' %w [] Hsub'
      · ipureintro; refine ⟨fun s hs => hmeta.1 s fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inr ⟨A₀, hA₀_mem, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? he₀, by simp only [AbsProjEntry.containsSym]; rw [← SymVal.containsSym_iff_mem_symsInVal]; exact mem_symsInVal_plug C_in v_old s (.inl hs)⟩⟩))),
          fun s hs => (hmeta.1 s fun hm => hfresh_σs s hm ((mem_allSyms_iff_containsSym Ω s).mpr (Or.inr (Or.inr ⟨A₀, hA₀_mem, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? he₀, by simp only [AbsProjEntry.containsSym]; rw [← SymVal.containsSym_iff_mem_symsInVal]; exact val_containsSym_of_containsSymB _ (by rw [SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C_in v_old s (.inl hs))⟩⟩)))).2,
          fun s e hs hg s' hs' => (hmeta.1 s' fun hm => by
            have hcB : Ω.containsSymB s := Or.inr (Or.inr ⟨A₀, hA₀_mem, _, List.mem_of_getElem? he₀, by simp only [AbsProjEntry.containsSymB]; rw [SymVal.containsSymB_iff_mem_symBsInVal]; exact mem_symBsInVal_plug C_in v_old s (.inl hs)⟩)
            rw [hnot_valSym s e hcB hg s' hm] at hs'; cases hs').1, hno_in⟩
      have hno_nw : ∀ τ, C_in.plug w ≠ .ignored τ := fun τ h => by cases C_in with | hole => exact hw_nig τ h | _ => simp [SymValCtx.plug] at h
      have He_f' : InterpAbsEntryF sc.env wit.L Γ' Γ_symB' wit.S γt (.borrowMut ℓ_b (C_in.plug w)) (.sub F_in) := by
        unfold InterpAbsEntryF; cases hcw : C_in.plug w with | ignored τ => exact absurd hcw (hno_nw τ) | _ =>
          iexists τ_v, v_llbc; rw [← hcw]; iexact Hfrac'
      have Hpre_f' : ([∗list] p ∈ (A₀.entries.take idx).zip ((wit.F_abs aid).take idx), InterpAbsEntryF sc.env wit.L Γ' Γ_symB' wit.S γt p.1 p.2) := by
        refine (BigSepL.bigSepL_mono fun _ ⟨e, f⟩ hm' => ?_) $$ Hpre_f
        have hmem_e : e ∈ A₀.entries := hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ (List.of_mem_zip (List.mem_of_getElem? hm')).1)
        exact (InterpAbsEntryF_congr_ctx sc.env γt f (fun _ _ => rfl) (hcg.2.2.2.2.1 A₀ hA₀_mem e hmem_e)
          (hcg.2.2.2.2.2 A₀ hA₀_mem e hmem_e) (fun s entry hs => hsymB_ext_fn Γ' Γ_symB' hmeta.1 s entry (Or.inr (Or.inr ⟨A₀, hA₀_mem, e, hmem_e, hs⟩)))
          (fun _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)).1
      have Hpost_f' : ([∗list] p ∈ (A₀.entries.drop (idx + 1)).zip ((wit.F_abs aid).drop (idx + 1)), InterpAbsEntryF sc.env wit.L Γ' Γ_symB' wit.S γt p.1 p.2) := by
        refine (BigSepL.bigSepL_mono fun _ ⟨e, f⟩ hm' => ?_) $$ Hpost_f
        have hmem_e : e ∈ A₀.entries := hA_eq ▸ List.mem_append_right _ (List.of_mem_zip (List.mem_of_getElem? hm')).1
        exact (InterpAbsEntryF_congr_ctx sc.env γt f (fun _ _ => rfl) (hcg.2.2.2.2.1 A₀ hA₀_mem e hmem_e)
          (hcg.2.2.2.2.2 A₀ hA₀_mem e hmem_e) (fun s entry hs => hsymB_ext_fn Γ' Γ_symB' hmeta.1 s entry (Or.inr (Or.inr ⟨A₀, hA₀_mem, e, hmem_e, hs⟩)))
          (fun _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ => rfl)).1
      let A_new : RegionAbs := { A₀ with entries := A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)) }
      have hupd_eq : Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w))) = Ω.updateAbs aid (fun _ => A_new) := by
        rw [SymState.updateAbsEntries_eq_updateAbs]; dsimp only [SymState.updateAbs]; congr 1; apply List.map_congr_left
        intro B hB; by_cases hid : B.id = aid
        · simp only [beq_iff_eq.mpr hid, ↓reduceIte, hwf.partialWF.abs_eq_of_findAbs? hfa hB hid, A_new]
        · simp [beq_false_of_ne hid]
      have HA_shr' : OwnAbsShrEntry sc.env wit.L Γ' Γ_symB' wit.S γt (wit.shrReqs aid) A_new (wit.F_abs aid) := by
        rw [hshr_nil, OwnAbsShrEntry_nil]; unfold InterpAbsEntriesF; isplitr; · { ipureintro; simp [A_new, ← findAbs?_id hfa, hA₀_len] }
        have hzip_n : A_new.entries.zip (wit.F_abs aid) =
            (A₀.entries.take idx).zip ((wit.F_abs aid).take idx) ++
            (.borrowMut ℓ_b (C_in.plug w), (wit.F_abs aid)[idx]) ::
            (A₀.entries.drop (idx + 1)).zip ((wit.F_abs aid).drop (idx + 1)) := by
          dsimp only [A_new]; conv_lhs => rw [hset_eq, hF_split]; rw [List.zip_append hlt1, List.zip_cons_cons]
        rw [hzip_n, hf_i]; iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [Hpre_f']; · iexact Hpre_f'
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe He_f' Hpost_f'
      have Hrem_shr' : ([∗list] B ∈ Ω.abs.removeAbs aid, OwnAbsShrEntry sc.env wit.L Γ' Γ_symB' wit.S γt (wit.shrReqs B.id) B (wit.F_abs B.id)) := by
        refine (BigSepL.bigSepL_mono fun _ B hm => ?_) $$ Hrem_shr
        have hB : B ∈ Ω.abs := hpΩ.symm.subset (.tail _ (List.mem_of_getElem? hm))
        exact (OwnAbsShrEntry_congr_ctx sc.env γt (wit.shrReqs B.id) B (wit.F_abs B.id) (fun _ _ => rfl) (fun _ _ => rfl)
          (hcg.2.2.2.2.1 B hB) (hcg.2.2.2.2.2 B hB) (fun e he s entry hs => hsymB_ext_fn Γ' Γ_symB' hmeta.1 s entry (Or.inr (Or.inr ⟨B, hB, e, he, hs⟩)))
          (fun _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ _ => rfl)).1
      have HshrDag1 : InterpAbsShrDag sc.env wit.L Γ' Γ_symB' wit.S γt wit.shrReqs wit.F_abs (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))) := by
        unfold InterpAbsShrDag; isplitr
        · ipureintro; refine ⟨?_, fun B hB p hp => ?_, fun bid hfr => ?_⟩
          · have hfm : ((Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))).abs.flatMap fun B => wit.shrReqs B.id).Perm
                (Ω.abs.flatMap fun B => wit.shrReqs B.id) := by
              refine ((hpΩ₁.trans hpΩ.symm).flatMap fun B => wit.shrReqs B.id) |> fun h => by
                simpa [findAbs?_id hfa] using h
            exact (List.Perm.nodup_iff (hfm.map Prod.fst)).mpr hnd_req
          · rcases List.mem_cons.mp (hpΩ₁.subset hB) with rfl | hrem
            · rw [findAbs?_id hfa, hshr_nil] at hp; cases hp
            · obtain ⟨snap, hsn⟩ := hm_req B (hpΩ.symm.subset (.tail _ hrem)) p hp; exact ⟨snap, hsn⟩
          · exact hfr_req bid fun ⟨B, hB, hid⟩ => by
              rcases List.mem_cons.mp (hpΩ.subset hB) with rfl | hrem
              · exact hfr ⟨A_new, hpΩ₁.symm.subset (.head _), hid⟩
              · exact hfr ⟨B, hpΩ₁.symm.subset (.tail _ hrem), hid⟩
        · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hpΩ₁).2
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          rw [findAbs?_id hfa]; isplitl [HA_shr']; · iexact HA_shr'; · iexact Hrem_shr'
      have Hdag0' := (InterpAbsDag_congr_ctx wit.Γ Γ' wit.Γ_symB Γ_symB' wit.S wit.S (fun _ _ => rfl) hsr_d) $$ Hdag0
      icases (InterpAbsDag_focus_abs hfa (huniq aid rfl)).1 $$ Hdag0' with ⟨HA_dag, Hdag_wand⟩
      have hmut_upd : MutLoanSlotTyCoherent sc.env wit.L wit.U (Ω.updateAbs aid fun _ => A_new) := by
        rw [← hupd_eq]; exact habs_mut_compat₁ hmut_d
      have hproj_upd : ProjSlotTyCoherent (Ω.updateAbs aid fun _ => A_new) := by
        rw [← hupd_eq]; exact hproj₁
      have HA_dag' : OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx (env_exec.withVals (fun _ => env'.vals)) wit.edges A_new (wit.F_abs aid) := by
        iapply (OwnAbsDagEntry_congr_back (ectx := wit.ectx) (env₁ := env_exec.preMapBack aid id) (env₂ := env_exec.withVals (fun _ => env'.vals)) rfl)
        iapply (OwnAbsDagEntry_preMap id (findAbs?_id hfa) rfl (by simp [A_new, ← findAbs?_id hfa, hA₀_len]) hwf_c.2.1 (Or.inl hwf_e) (fun _ _ _ _ => rfl) ?_ ?_ ?_)
        · iexact HA_dag
        · intro m_in; iintro Hin Hwin; isplitr [Hwin]; swap; · iexact Hwin
          unfold InterpAbsInEntries; rw [hset_eq, hA_eq]
          refine (BigSepL.bigSepL_append (PROP := IProp GF)).1.trans (.trans (BI.sep_mono .rfl ?_) (BigSepL.bigSepL_append (PROP := IProp GF)).2)
          exact (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans (.trans (BI.sep_mono .rfl .rfl) (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
        · intro m_out hdom; refine OutputKeyDom_mono (by simp [A_new]) (fun k hk => ?_) hdom
          rcases List.mem_append.mp hk with h1 | h2; swap; · exact List.mem_append_right _ h2
          obtain ⟨⟨k₀, τ₀⟩, hm₀, rfl⟩ := List.mem_map.mp h1; refine List.mem_map.mpr ⟨(k₀, τ₀), ?_, rfl⟩
          rcases List.mem_append.mp hm₀ with ha1 | hw1; swap; · exact List.mem_append_right _ hw1
          obtain ⟨e, he, hke⟩ := List.mem_flatMap.mp ha1; refine List.mem_flatMap.mpr ?_
          rw [hA_eq] at he; simp only [List.mem_append, List.mem_cons] at he
          rcases he with hp | rfl | hq
          · exact ⟨e, by simp [A_new, hset_eq, hp], hke⟩
          · obtain ⟨v', hpl_w, hpt_w⟩ := habs_pt aid idx (.borrowMut ℓ_b C_in) rfl A₀ hfa ℓ_b (C_in.plug v_old) he₀
            simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hpl_w; rcases hpl_w with ⟨rfl, rfl⟩
            exact ⟨.borrowMut ℓ_b (C_in.plug w), by simp [A_new, hset_eq], by simpa [absOutKeysOfEntry, hpt_w] using hke⟩
          · exact ⟨e, by simp [A_new, hset_eq, hq], hke⟩
        · intro m_out; unfold InterpAbsOutEntries; iintro ⟨%hl, Hl⟩; isplitr; · { ipureintro; simp [A_new, hl] }
          rw [hzip_o]; conv_rhs => rw [show A_new.entries.zip (wit.F_abs aid) =
            (A₀.entries.take idx).zip ((wit.F_abs aid).take idx) ++
            (.borrowMut ℓ_b (C_in.plug w), (wit.F_abs aid)[idx]) ::
            (A₀.entries.drop (idx + 1)).zip ((wit.F_abs aid).drop (idx + 1)) from by dsimp only [A_new]; conv_lhs => rw [hset_eq, hF_split]; rw [List.zip_append hlt1, List.zip_cons_cons]]
          refine ((BigSepL.bigSepL_append (PROP := IProp GF)).1.trans (.trans (BI.sep_mono .rfl ?_) (BigSepL.bigSepL_append (PROP := IProp GF)).2)) $$ Hl
          refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans (.trans (BI.sep_mono ?_ .rfl) (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
          obtain ⟨v', hpl_w, hpt_w⟩ := habs_pt aid idx (.borrowMut ℓ_b C_in) rfl A₀ hfa ℓ_b (C_in.plug v_old) he₀
          simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hpl_w; rcases hpl_w with ⟨rfl, rfl⟩
          simp [InterpAbsOutEntry, hpt_w]
      have Hdag1 : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L Γ' Γ_symB' wit.S γt wit.slotRes wit.U wit.ectx wit.edges wit.F_abs
          (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))) (env_exec.withVals (fun _ => env'.vals)) := by
        rw [hupd_eq]; iapply (Hdag_wand $$ %A_new %(env_exec.withVals (fun _ => env'.vals)) [] HA_dag')
        ipureintro; refine ⟨findAbs?_id hfa, rfl, hproj_upd, hmut_upd, fun ℓ hℓ => hloans₁_sub ℓ ?_, fun ℓ hℓ => ?_, fun _ h => h, fun _ _ => rfl⟩
        · rw [mem_allLoans_iff_containsLoan]; exact Or.inr (Or.inr (Or.inr ⟨A_new, hpΩ₁.symm.subset (.head _), List.any_eq_true.mpr (by
            have : ℓ ∈ loansInAbs A_new := hℓ
            simp only [loansInAbs, List.mem_flatMap] at this; obtain ⟨e, he, hle⟩ := this
            exact ⟨e, he, by cases e <;> simp [loansInAbsEntry, AbsProjEntry.containsLoan] at hle ⊢ <;> first | exact hle | exact (mem_loansInVal_iff ℓ _).mp hle⟩)⟩))
        · rw [← hupd_eq] at hℓ; exact hio_d ℓ (hloans₁_sub ℓ hℓ)
      have Hloc' : OwnLocalSlots sc.env wit.L Γ' Γ_symB' wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))) := by
        rw [OwnLocalSlots_congr_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rfl : (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))).locals = Ω.locals)]
        iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc Ω (fun _ _ => rfl) (fun _ _ _ _ => rfl)
          (fun x s hx => hcg.1 x _ (by cases s <;> [simp [LocalSlot.containsSym] at hx; exact hx])) (fun x v hx => hcg.2.1 x v hx)
          (fun x v hx s e hs => hsymB_ext_fn Γ' Γ_symB' hmeta.1 s e (Or.inl ⟨x, v, hx, hs⟩)) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)).1; iexact Hloc
      have Han' : OwnAnonSlots sc.env wit.L Γ' Γ_symB' wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))) := by
        rw [OwnAnonSlots_congr_abs _ _ _ _ _ _ _ _ _ _ (rfl : (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))).anons = Ω.anons)]
        iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon Ω (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun u v hu => hcg.2.2.1 u v hu)
          (fun u v hu => hcg.2.2.2.1 u v hu) (fun u v hu s e hs => hsymB_ext_fn Γ' Γ_symB' hmeta.1 s e (Or.inr (Or.inl ⟨u, v, hu, hs⟩))) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1; iexact Han
      have Hbdp1 : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon (Ω.updateAbsEntries aid (A₀.entries.set idx (.borrowMut ℓ_b (C_in.plug w)))) := by
        iapply (boxDerefPtrCoherence_congr_abs sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon rfl rfl); iexact Hbdp
      iapply (hpost_all Γ' Γ_symB' hmeta); iframe Hloc' Han' Hbdp1 Hdag1 HshrDag1 Hled HabsLed Hstat Hcomp
theorem symEnvCoherence_replaceTarget {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω Ω' : SymState} {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {env_exec env' : SymExecEnv sc.ctx}
    {σs : List SymId}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig (Ω.crateStaticView sc.sglob) Γ Γ_symB S L env_exec)
    (hstat_eq : Ω'.staticLoans = Ω.staticLoans)
    (hshr_snap : ∀ ℓ snap, (∃ h : SymHole, h.read? Ω' = some (.loanShr ℓ snap)) → ∃ h₀ : SymHole, h₀.read? Ω = some (.loanShr ℓ snap))
    (hfind : ∀ {ℓ : LLBC.Loan} {t_l : SymReadTarget} {snap : SymVal}, t_l.isHoleTarget = true → t_l.read? Ω = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap))
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    (hpres : ∀ s ∉ σs, Γ'.get? s = Γ.get? s ∧ Γ_symB'.get? s = Γ_symB.get? s)
    (henv_vals : ∀ s ∉ σs, ∀ τ, env'.vals s τ = env_exec.vals s τ)
    (hstat_vals : ∀ ℓ τ₀, env'.vals.stat ℓ τ₀ = env_exec.vals.stat ℓ τ₀)
    (hnot_valSym : ∀ s₀ e₀, Ω.containsSymB s₀ → Γ_symB.get? s₀ = some e₀ → ∀ s ∈ σs, e₀.valSym.containsSym s = false)
    (hw_sym : ∀ s₀ τ₀, SymStateContainsEnvSymTy Ω' s₀ τ₀ →
      (∃ H hres a_hi a_l1, Γ'.Binds s₀ H a_hi ∧ env'.vals s₀ τ₀ = some a_l1 ∧ sc.bridge.rel τ₀ H hres a_l1 a_hi) ∨
      (s₀ ∉ σs ∧ SymStateContainsEnvSymTy Ω s₀ τ₀))
    (hw_symB : ∀ s₀ τ₀, SymStateContainsEnvSymBTy Ω' s₀ τ₀ →
      (∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier τ₀) (heq : sc.ctx.carrier e.origTy = sc.ctx.carrier τ₀), Γ_symB'.get? s₀ = some e ∧ env'.vals s₀ τ₀ = some a_l1 ∧
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.crateStaticView sc.sglob) env_exec.vals e.valSym e.origTy (cast heq.symm a_l1) ∧
        ∀ s ∈ σs, e.valSym.containsSym s = false) ∨
      (s₀ ∉ σs ∧ SymStateContainsEnvSymBTy Ω s₀ τ₀))
    (hshr_back : ∀ ℓ, ((∃ x v', Ω'.getLocal? x = some (.live v') ∧ symValContainsBorrowShrLeaf ℓ v') ∨
        (∃ u v', Ω'.getAnon? u = some v' ∧ symValContainsBorrowShrLeaf ℓ v')) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrLeaf ℓ v) ∨
      (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrLeaf ℓ v))
    (hres_back : ∀ ℓ, ((∃ x v', Ω'.getLocal? x = some (.live v') ∧ v'.containsBorrowRes ℓ = true) ∨
        (∃ u v', Ω'.getAnon? u = some v' ∧ v'.containsBorrowRes ℓ = true)) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsBorrowRes ℓ = true) ∨
      (∃ u v, Ω.getAnon? u = some v ∧ v.containsBorrowRes ℓ = true)) :
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig (Ω'.crateStaticView sc.sglob) Γ' Γ_symB' S L env' := by
  have hfind_v : ∀ {ℓ : LLBC.Loan} {t_l : SymReadTarget} {snap : SymVal},
      t_l.isHoleTarget = true → t_l.read? (Ω.crateStaticView sc.sglob) = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? (Ω'.crateStaticView sc.sglob) ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? (Ω'.crateStaticView sc.sglob) = some (.loanShr ℓ snap) := by
    intro ℓ t_l snap ht hr
    have hr0 : t_l.read? Ω = some (.loanShr ℓ snap) := by
      cases t_l with | staticLoan _ _ _ | global _ _ => cases ht | symHole h => cases h <;> exact hr | absHole _ _ _ => exact hr
    obtain ⟨t', hf', ht', hr'⟩ := hfind ht hr0
    exact ⟨t', os_findLoanShr?_hole_congr_same (Ω₁ := Ω') (Ω₂ := Ω'.crateStaticView sc.sglob) rfl rfl rfl ht' hf', ht', by
      cases t' with | staticLoan _ _ _ | global _ _ => cases ht' | symHole h => cases h <;> exact hr' | absHole _ _ _ => exact hr'⟩
  have hsn_n : ∀ (snap : SymVal), (∃ (ℓ : LLBC.Loan) (t_l : SymReadTarget), t_l.isHoleTarget = true ∧ t_l.read? (Ω.crateStaticView sc.sglob) = some (.loanShr ℓ snap)) →
      ∀ σ, snap.containsSym σ = true → ∀ τ, env'.vals σ τ = env_exec.vals σ τ := fun snap ⟨ℓ, t_l, ht, hr⟩ σ hcs τ => by
    refine henv_vals σ (fun hm => hfresh_σs σ hm ?_) τ
    have hmem_t : ∀ {v_r}, t_l.read? Ω = some v_r → σ ∈ symsInVal v_r → Ω.containsSym σ := fun {v_r} htr hm_s => by
      cases t_l with
      | staticLoan _ _ _ | global _ _ => cases htr
      | symHole h_l =>
        cases h_l with
        | localHole x C =>
          simp only [SymReadTarget.read?, SymHole.read?] at htr
          cases hx : Ω.getLocal? x <;> simp [hx] at htr; rename_i sl; cases sl <;> simp at htr; rename_i v₀
          rw [SymValCtx.extract?_eq_some_iff] at htr
          exact Or.inl ⟨x, v₀, hx, (mem_symsInVal_iff σ v₀).mp (htr ▸ (mem_symsInVal_plug C v_r σ).mpr (.inr hm_s))⟩
        | anonHole u C =>
          simp only [SymReadTarget.read?, SymHole.read?] at htr
          cases hu : Ω.getAnon? u <;> simp [hu] at htr; rename_i v₀
          rw [SymValCtx.extract?_eq_some_iff] at htr
          exact Or.inr (Or.inl ⟨u, v₀, hu, (mem_symsInVal_iff σ v₀).mp (htr ▸ (mem_symsInVal_plug C v_r σ).mpr (.inr hm_s))⟩)
      | absHole aid idx C =>
        simp only [SymReadTarget.read?] at htr; cases hf : Ω.findAbs? aid <;> simp [hf] at htr; rename_i A
        cases he : A.entries[idx]? <;> simp [he] at htr; rename_i e; obtain ⟨vr, hvr, hex⟩ := Option.bind_eq_some_iff.mp htr
        rw [SymValCtx.extract?_eq_some_iff] at hex
        refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hf, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? he, ?_⟩⟩)
        have hm_vr := hex ▸ (mem_symsInVal_plug C v_r σ).mpr (.inr hm_s)
        cases e <;> simp [AbsProjEntry.val?] at hvr <;> subst hvr <;> simpa [AbsProjEntry.containsSym, mem_symsInVal_iff] using hm_vr
    have hr0 : t_l.read? Ω = some (.loanShr ℓ snap) := by
      cases t_l with | staticLoan _ _ _ | global _ _ => cases ht | symHole h => cases h <;> exact hr | absHole _ _ _ => exact hr
    exact hmem_t hr0 ((mem_symsInVal_iff σ (.loanShr ℓ snap)).mpr (by simpa [SymVal.containsSym] using hcs))
  have hstat_v : (Ω'.crateStaticView sc.sglob).staticLoans = (Ω.crateStaticView sc.sglob).staticLoans := by
    simp only [SymState.crateStaticView, hstat_eq]
  have hget_stat : ∀ ℓ, (Ω'.crateStaticView sc.sglob).getStaticLoan? ℓ = (Ω.crateStaticView sc.sglob).getStaticLoan? ℓ := fun ℓ => by
    rw [crateStaticView_getStaticLoan?, crateStaticView_getStaticLoan?]; simp [SymState.getStaticLoan?, hstat_eq]
  have hsig : StaticGlobalSigValid (Ω'.crateStaticView sc.sglob) sc.sglobSig := fun gid entry hg => by
    obtain ⟨h1, h2⟩ := hcoh.staticSigValid gid entry hg; exact ⟨by simpa [hget_stat] using h1, h2⟩
  refine
    { staticSigValid := hsig
      staticLoansWf := by simpa [hstat_v] using hcoh.staticLoansWf
      symCoherent := fun s₀ τ₀ hs => by
        simp only [SymStateContainsEnvSymTy, crateStaticView_getLocal?, crateStaticView_getAnon?] at hs
        rcases hw_sym s₀ τ₀ hs with ⟨H, hres, a_hi, a_l1, hb, hev, hrel⟩ | ⟨hns, hs0⟩
        · exact Or.inl ⟨H, hres, a_hi, a_l1, hb, hev, hrel⟩
        · have hs0' : SymStateContainsEnvSymTy (Ω.crateStaticView sc.sglob) s₀ τ₀ := by
            simpa only [SymStateContainsEnvSymTy, crateStaticView_getLocal?, crateStaticView_getAnon?] using hs0
          rcases hcoh.symCoherent s₀ τ₀ hs0' with ⟨H, hres, a_hi, a_l1, hb, hev, hrel⟩ | ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, hsl, harr, hl, hc, hrel⟩
          · obtain ⟨b₀, hg0, rfl, rfl⟩ := hb
            exact Or.inl ⟨H, hres, b₀.val, a_l1, ⟨b₀, (hpres s₀ hns).1.trans hg0, rfl, rfl⟩, (henv_vals s₀ hns τ₀).trans hev, hrel⟩
          · obtain ⟨b₀, hg0, rfl, rfl⟩ := hb
            exact Or.inr ⟨el, len, H, hres, b₀.val, a_sl, a_arr, rfl, ⟨b₀, (hpres s₀ hns).1.trans hg0, rfl, rfl⟩,
              (henv_vals s₀ hns (.slice el)).trans hsl, (henv_vals s₀ hns (.array el len)).trans harr, hl, hc, hrel⟩
      symBCoherent := fun s₀ τ₀ hs => by
        simp only [SymStateContainsEnvSymBTy, crateStaticView_getLocal?, crateStaticView_getAnon?] at hs
        rcases hw_symB s₀ τ₀ hs with ⟨e, a_l1, heq, hg, hev, heval, hfr⟩ | ⟨hns, hs0⟩
        · exact ⟨e, a_l1, heq, hg, hev, evalSymVal_replaceWithVal_pres hget_stat hfind_v hsn_n heval (fun s hs' => henv_vals s fun hm => by rw [hfr s hm] at hs'; cases hs') hstat_vals⟩
        · have hs0' : SymStateContainsEnvSymBTy (Ω.crateStaticView sc.sglob) s₀ τ₀ := by
            simpa only [SymStateContainsEnvSymBTy, crateStaticView_getLocal?, crateStaticView_getAnon?] using hs0
          obtain ⟨e, a_l1, heq, hg, hev, heval⟩ := hcoh.symBCoherent s₀ τ₀ hs0'
          have hcB : Ω.containsSymB s₀ := by rcases hs0 with ⟨x, v, hx, h⟩ | ⟨u, v, hu, h⟩; exact Or.inl ⟨x, v, hx, os_containsSymB_of_symValContains h⟩; exact Or.inr (Or.inl ⟨u, v, hu, os_containsSymB_of_symValContains h⟩)
          exact ⟨e, a_l1, heq, (hpres s₀ hns).2.trans hg, (henv_vals s₀ hns τ₀).trans hev,
            evalSymVal_replaceWithVal_pres hget_stat hfind_v hsn_n heval (fun s hs' => henv_vals s fun hm => by rw [hnot_valSym s₀ e hcB hg s hm] at hs'; cases hs') hstat_vals⟩
      pinCoherent := fun ℓ_root snap H a_hi w u ⟨h', hr'⟩ hpins => by
        have hr'_0 : h'.read? Ω' = some (.loanShr ℓ_root snap) := by cases h' <;> exact hr'
        obtain ⟨h₀, hr₀⟩ := hshr_snap ℓ_root snap ⟨h', hr'_0⟩
        have hr₀_v : h₀.read? (Ω.crateStaticView sc.sglob) = some (.loanShr ℓ_root snap) := by cases h₀ <;> exact hr₀
        obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ_root snap H a_hi w u ⟨h₀, hr₀_v⟩ hpins
        exact ⟨τ_s, hres, a_l1, hrel, evalSymVal_replaceWithVal_pres hget_stat hfind_v hsn_n hev (hsn_n snap ⟨ℓ_root, .symHole h₀, rfl, hr₀_v⟩) hstat_vals⟩
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ τ hl => by
        simp only [crateStaticView_getLocal?, crateStaticView_getAnon?] at hl
        have hl' : (∃ x v, (Ω.crateStaticView sc.sglob).getLocal? x = some (.live v) ∧ symValContainsBorrowShrLeaf ℓ v) ∨
            (∃ u v, (Ω.crateStaticView sc.sglob).getAnon? u = some v ∧ symValContainsBorrowShrLeaf ℓ v) := by
          simpa only [crateStaticView_getLocal?, crateStaticView_getAnon?] using hshr_back ℓ hl
        rcases hcoh.shrLoanSnapEval ℓ τ hl' with ⟨t_l, snap, _, ht, hr, a_sn, hev⟩ | hs_st
        · obtain ⟨t', hf', ht', hr'⟩ := hfind_v ht hr
          exact Or.inl ⟨t', snap, hf', ht', hr', a_sn, evalSymVal_replaceWithVal_pres hget_stat hfind_v hsn_n hev (hsn_n snap ⟨ℓ, t_l, ht, hr⟩) hstat_vals⟩
        · exact Or.inr hs_st
      resLoanSnapEval := fun ℓ τ hl => by
        simp only [crateStaticView_getLocal?, crateStaticView_getAnon?] at hl
        have hl' : (∃ x v, (Ω.crateStaticView sc.sglob).getLocal? x = some (.live v) ∧ v.containsBorrowRes ℓ = true) ∨
            (∃ u v, (Ω.crateStaticView sc.sglob).getAnon? u = some v ∧ v.containsBorrowRes ℓ = true) := by
          simpa only [crateStaticView_getLocal?, crateStaticView_getAnon?] using hres_back ℓ hl
        obtain ⟨t_l, snap, _, ht, hr, a_sn, hev⟩ := hcoh.resLoanSnapEval ℓ τ hl'
        obtain ⟨t', hf', ht', hr'⟩ := hfind_v ht hr
        exact ⟨t', snap, hf', ht', hr', a_sn, evalSymVal_replaceWithVal_pres hget_stat hfind_v hsn_n hev (hsn_n snap ⟨ℓ, t_l, ht, hr⟩) hstat_vals⟩ }

theorem mkSym_val_facts (σs : List SymId) (tys : List SymTy) (hlen : σs.length = tys.length) (hnodup : σs.Nodup) :
    let w := SymVal.tuple ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty)
    w.hasLoans = false ∧ (∀ ℓ, w.containsBorrowShrRes ℓ = false) ∧ (∀ ℓ, w.containsBorrowMut ℓ = false) ∧
    boxDerefPtrPlacesInVal w = [] ∧ (∀ τ, w ≠ .ignored τ) ∧
    (∀ σ₀ τ₀, symValContainsSymBTy σ₀ τ₀ w → σ₀ ∈ σs) ∧
    (∀ σ₀ τ₁ τ₂, symValContainsSymBTy σ₀ τ₁ w → symValContainsSymBTy σ₀ τ₂ w → τ₁ = τ₂) := by
  have hmk_f : ∀ s t, (SymVal.mkSym s t).hasLoans = false ∧ (∀ ℓ, (SymVal.mkSym s t).containsBorrowShrRes ℓ = false) ∧
      (∀ ℓ, (SymVal.mkSym s t).containsBorrowMut ℓ = false) ∧ boxDerefPtrPlacesInVal (SymVal.mkSym s t) = [] ∧
      (∀ σ₀ τ₀, symValContainsSymBTy σ₀ τ₀ (SymVal.mkSym s t) → σ₀ = s ∧ τ₀ = t ∧ t.hasBorrows = true) ∧
      (∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ (SymVal.mkSym s t) → σ₀ = s ∧ τ₀ = t ∧ t.hasBorrows = false) := fun s t => by
    cases hb : t.hasBorrows with
    | false => simp [SymVal.mkSym, hb, SymVal.hasLoans, SymVal.containsBorrowShrRes, SymVal.containsBorrowMut, boxDerefPtrPlacesInVal]
      exact ⟨fun _ _ h => by cases h, fun _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
    | true => simp [SymVal.mkSym, hb, SymVal.hasLoans, SymVal.containsBorrowShrRes, SymVal.containsBorrowMut, boxDerefPtrPlacesInVal]
      exact ⟨fun _ _ h => by cases h; exact ⟨rfl, rfl⟩, fun _ _ h => by cases h⟩
  have hnd_symB : ∀ (ss : List SymId) (ts : List SymTy), ss.length = ts.length → ss.Nodup →
      ∀ σ₀ τ₁ τ₂, (∃ f ∈ (ss.zip ts).map (fun p => SymVal.mkSym p.1 p.2), symValContainsSymBTy σ₀ τ₁ f) →
        (∃ f ∈ (ss.zip ts).map (fun p => SymVal.mkSym p.1 p.2), symValContainsSymBTy σ₀ τ₂ f) → τ₁ = τ₂ := by
    intro ss; induction ss with
    | nil => intro ts hl _ σ₀ τ₁ τ₂ ⟨f, hf, _⟩; simp at hf
    | cons s ss ih =>
      intro ts hl hnd σ₀ τ₁ τ₂ ⟨f₁, hf₁, hc₁⟩ ⟨f₂, hf₂, hc₂⟩
      cases ts with | nil => simp at hl | cons t ts =>
        rw [List.nodup_cons] at hnd; simp only [List.zip_cons_cons, List.map_cons, List.mem_cons, List.mem_map, Prod.exists] at hf₁ hf₂
        rcases hf₁ with rfl | ⟨s₁, t₁, hm₁, rfl⟩ <;> rcases hf₂ with rfl | ⟨s₂, t₂, hm₂, rfl⟩
        · obtain ⟨_, rfl, _⟩ := (hmk_f s t).2.2.2.2.1 σ₀ τ₁ hc₁; obtain ⟨_, rfl, _⟩ := (hmk_f s t).2.2.2.2.1 σ₀ τ₂ hc₂; rfl
        · obtain ⟨rfl, _⟩ := (hmk_f s t).2.2.2.2.1 σ₀ τ₁ hc₁; obtain ⟨rfl, _⟩ := (hmk_f s₁ t₁).2.2.2.2.1 σ₀ τ₂ hc₂; exact absurd (List.of_mem_zip hm₂).1 hnd.1
        · obtain ⟨rfl, _⟩ := (hmk_f s₁ t₁).2.2.2.2.1 σ₀ τ₁ hc₁; obtain ⟨rfl, _⟩ := (hmk_f s t).2.2.2.2.1 σ₀ τ₂ hc₂; exact absurd (List.of_mem_zip hm₁).1 hnd.1
        · exact ih ts (Nat.succ.inj hl) hnd.2 σ₀ τ₁ τ₂ ⟨_, List.mem_map.mpr ⟨(s₁, t₁), hm₁, rfl⟩, hc₁⟩ ⟨_, List.mem_map.mpr ⟨(s₂, t₂), hm₂, rfl⟩, hc₂⟩
  refine ⟨?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_, ?_⟩
  · simp [SymVal.hasLoans]; intro s t _; exact (hmk_f s t).1
  · intro ℓ; simp [SymVal.containsBorrowShrRes]; intro s t _; exact (hmk_f s t).2.1 ℓ
  · intro ℓ; simp [SymVal.containsBorrowMut]; intro s t _; exact (hmk_f s t).2.2.1 ℓ
  · simp [boxDerefPtrPlacesInVal]; intro _ s t _ hx; subst hx; exact (hmk_f s t).2.2.2.1
  · intro σ₀ τ₀ hc; cases hc with | tuple hf hc' =>
    obtain ⟨⟨s, t⟩, hm, rfl⟩ := List.mem_map.mp hf; obtain ⟨rfl, _, _⟩ := (hmk_f s t).2.2.2.2.1 σ₀ τ₀ hc'; exact (List.of_mem_zip hm).1
  · intro σ₀ τ₁ τ₂ hc1 hc2
    cases hc1 with | tuple hf₁ hc₁' => cases hc2 with | tuple hf₂ hc₂' =>
    exact hnd_symB σs tys hlen hnodup σ₀ τ₁ τ₂ ⟨_, hf₁, hc₁'⟩ ⟨_, hf₂, hc₂'⟩

theorem mkSym_variant_facts (id : TypeDeclId) (vid : VariantId) (disc : Int) (σs : List SymId) (tys : List SymTy)
    (hlen : σs.length = tys.length) (hnodup : σs.Nodup) :
    let w := SymVal.variant id vid disc ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty)
    w.hasLoans = false ∧ (∀ ℓ, w.containsBorrowShrRes ℓ = false) ∧ (∀ ℓ, w.containsBorrowMut ℓ = false) ∧
    boxDerefPtrPlacesInVal w = [] ∧ (∀ τ, w ≠ .ignored τ) ∧
    (∀ σ₀ τ₀, symValContainsSymBTy σ₀ τ₀ w → σ₀ ∈ σs) ∧
    (∀ σ₀ τ₁ τ₂, symValContainsSymBTy σ₀ τ₁ w → symValContainsSymBTy σ₀ τ₂ w → τ₁ = τ₂) := by
  have h := mkSym_val_facts σs tys hlen hnodup
  exact ⟨by simpa [SymVal.hasLoans] using h.1, fun ℓ => by simpa [SymVal.containsBorrowShrRes] using h.2.1 ℓ,
    fun ℓ => by simpa [SymVal.containsBorrowMut] using h.2.2.1 ℓ, by simpa [boxDerefPtrPlacesInVal] using h.2.2.2.1,
    (fun _ he => by cases he), fun σ₀ τ₀ hc => h.2.2.2.2.2.1 σ₀ τ₀ (by cases hc with | variant hf hcf => exact .tuple hf hcf),
    fun σ₀ τ₁ τ₂ hc1 hc2 => h.2.2.2.2.2.2 σ₀ τ₁ τ₂ (by cases hc1 with | variant hf hcf => exact .tuple hf hcf) (by cases hc2 with | variant hf hcf => exact .tuple hf hcf)⟩

theorem sym_list_facts (σs : List SymId) (tys : List SymTy) :
    let w := SymVal.tuple ((σs.zip tys).map fun (σ', ty) => SymVal.sym σ' ty)
    w.hasLoans = false ∧ (∀ ℓ, w.containsBorrowShrRes ℓ = false) ∧ (∀ ℓ, w.containsBorrowMut ℓ = false) ∧
    boxDerefPtrPlacesInVal w = [] ∧ (∀ τ, w ≠ .ignored τ) ∧
    (∀ σ₀ τ₀, ¬ symValContainsSymBTy σ₀ τ₀ w) := by
  refine ⟨?_, ?_, ?_, ?_, (fun _ h => by cases h), fun _ _ hc => ?_⟩
  · simp [SymVal.hasLoans]
  · intro ℓ; simp [SymVal.containsBorrowShrRes]
  · intro ℓ; simp [SymVal.containsBorrowMut]
  · simp [boxDerefPtrPlacesInVal]; intro _ _ _ _ hx; subst hx; rfl
  · cases hc with | tuple hf hcf =>
    obtain ⟨⟨s, t⟩, _, rfl⟩ := List.mem_map.mp hf; cases hcf

theorem mutLoanSlotTyCoherent_replaceTarget {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {U : LLBC.Loan → Option Nat} {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (_hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs)
    (hread : t.read? Ω = some v_old) (ht_noShr : t.insideLoanShr = false)
    (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (hhas_m : ∀ ℓ ty, hasLoanMutAt { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } ℓ ty → hasLoanMutAt Ω ℓ ty)
    (hcompat_m : ∀ ℓ τ₂, loanMutEraseTyCompat Ω ℓ τ₂ = true →
      loanMutEraseTyCompat { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } } ℓ τ₂ = true)
    (habs_ok : ∀ aid idx C, t = .absHole aid idx C →
      let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
      MutLoanSlotTyCoherent env L U Ω → MutLoanSlotTyCoherent env L U Ω') :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    MutLoanSlotTyCoherent env L U Ω → MutLoanSlotTyCoherent env L U Ω' := fun hmut => by
  cases t with
  | absHole aid idx C => exact habs_ok aid idx C rfl hmut
  | symHole h_u =>
    intro A₁ hA₁ e₁ he₁ ℓ v heq hnl
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA₁
    rw [SymHole.write?_abs_eq hupd] at hA₀
    have he₀ : e₁ ∈ A₀.entries := by
      obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he₁
      cases hp : pred e₀ with | false => simp [hp] at hm; exact hm ▸ he₀ | true =>
        simp [hp] at hm; obtain ⟨_, _, _, hno⟩ := hrep e₀ hp e₁ hm; subst heq; cases hno
    obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut A₀ hA₀ e₁ he₀ ℓ v heq hnl
    exact ⟨τ₂, hpt, hcompat_m ℓ τ₂ hcomp, hwf_sl, fun ty hty => hmatch ty (hhas_m ℓ ty hty)⟩

theorem replaceWithVal?_env_back {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    {σs : List SymId}
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hnl_o : v_old.hasLoans = false) (hnbsr_o : ∀ ℓ, v_old.containsBorrowShrRes ℓ = false) (hnbm_o : ∀ ℓ, v_old.containsBorrowMut ℓ = false)
    (hw_nl : w.hasLoans = false) (hw_nbsr : ∀ ℓ, w.containsBorrowShrRes ℓ = false) (hw_nbm : ∀ ℓ, w.containsBorrowMut ℓ = false)
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s)
    (hw_sy : ∀ s₀ τ₀, symValContainsSymTy s₀ τ₀ w → s₀ ∈ σs)
    (hw_syB : ∀ s₀ τ₀, symValContainsSymBTy s₀ τ₀ w → s₀ ∈ σs)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) (ht_noShr : t.insideLoanShr = false)
    (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (_hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (_hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs) :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    (∀ s₀ τ₀, SymStateContainsEnvSymTy Ω' s₀ τ₀ → s₀ ∈ σs ∨ (s₀ ∉ σs ∧ SymStateContainsEnvSymTy Ω s₀ τ₀)) ∧
    (∀ s₀ τ₀, SymStateContainsEnvSymBTy Ω' s₀ τ₀ → s₀ ∈ σs ∨ (s₀ ∉ σs ∧ SymStateContainsEnvSymBTy Ω s₀ τ₀)) ∧
    (∀ s₀ τ₀, SymStateContainsEnvSymTy Ω' s₀ τ₀ → s₀ ∈ σs → symValContainsSymTy s₀ τ₀ w) ∧
    (∀ s₀ τ₀, SymStateContainsEnvSymBTy Ω' s₀ τ₀ → s₀ ∈ σs → symValContainsSymBTy s₀ τ₀ w) ∧
    (∀ ℓ, ((∃ x v', Ω'.getLocal? x = some (.live v') ∧ symValContainsBorrowShrLeaf ℓ v') ∨ (∃ u v', Ω'.getAnon? u = some v' ∧ symValContainsBorrowShrLeaf ℓ v')) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrLeaf ℓ v) ∨ (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrLeaf ℓ v)) ∧
    (∀ ℓ, ((∃ x v', Ω'.getLocal? x = some (.live v') ∧ v'.containsBorrowRes ℓ = true) ∨ (∃ u v', Ω'.getAnon? u = some v' ∧ v'.containsBorrowRes ℓ = true)) →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsBorrowRes ℓ = true) ∨ (∃ u v, Ω.getAnon? u = some v ∧ v.containsBorrowRes ℓ = true)) := by
  intro Ω'
  have hpl := val_plug_inv_props hnl_o hw_nl hnbsr_o hw_nbsr hnbm_o hw_nbm
  have hs_plug : ∀ (C : SymValCtx) s₀ τ₀, symValContainsSymTy s₀ τ₀ (C.plug w) →
      symValContainsSymTy s₀ τ₀ w ∨ symValContainsSymTy s₀ τ₀ (C.plug v_old) := fun C s₀ τ₀ hc => by
    induction C with
    | hole => exact Or.inl hc
    | box _ ih => cases hc with | box hcf => exact (ih hcf).imp id fun h => .box h
    | borrowMut _ _ ih => cases hc with | borrowMut hcf => exact (ih hcf).imp id fun h => .borrowMut h
    | loanShr _ _ ih => cases hc with | loanShr hcf => exact (ih hcf).imp id fun h => .loanShr h
    | tuple pre C post ih => cases hc with | tuple hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.tuple (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .tuple (by simp) h
      · exact Or.inr (.tuple (by simp [h2]) hcf)
    | variant _ _ _ pre C post ih => cases hc with | variant hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.variant (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .variant (by simp) h
      · exact Or.inr (.variant (by simp [h2]) hcf)
    | array _ pre C post ih => cases hc with | array hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.array (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .array (by simp) h
      · exact Or.inr (.array (by simp [h2]) hcf)
    | slice _ pre C post ih => cases hc with | slice hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.slice (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .slice (by simp) h
      · exact Or.inr (.slice (by simp [h2]) hcf)
  have hsb_plug : ∀ (C : SymValCtx) s₀ τ₀, symValContainsSymBTy s₀ τ₀ (C.plug w) →
      symValContainsSymBTy s₀ τ₀ w ∨ symValContainsSymBTy s₀ τ₀ (C.plug v_old) := fun C s₀ τ₀ hc => by
    induction C with
    | hole => exact Or.inl hc
    | box _ ih => cases hc with | box hcf => exact (ih hcf).imp id fun h => .box h
    | borrowMut _ _ ih => cases hc with | borrowMut hcf => exact (ih hcf).imp id fun h => .borrowMut h
    | loanShr _ _ ih => cases hc with | loanShr hcf => exact (ih hcf).imp id fun h => .loanShr h
    | tuple pre C post ih => cases hc with | tuple hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.tuple (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .tuple (by simp) h
      · exact Or.inr (.tuple (by simp [h2]) hcf)
    | variant _ _ _ pre C post ih => cases hc with | variant hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.variant (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .variant (by simp) h
      · exact Or.inr (.variant (by simp [h2]) hcf)
    | array _ pre C post ih => cases hc with | array hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.array (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .array (by simp) h
      · exact Or.inr (.array (by simp [h2]) hcf)
    | slice _ pre C post ih => cases hc with | slice hf hcf =>
      simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
      · exact Or.inr (.slice (by simp [h1]) hcf)
      · exact (ih hcf).imp id fun h => .slice (by simp) h
      · exact Or.inr (.slice (by simp [h2]) hcf)
  have hres_plug : ∀ (C : SymValCtx) ℓ, (C.plug w).containsBorrowRes ℓ = (C.plug v_old).containsBorrowRes ℓ := fun C ℓ => by
    have hno_br : ∀ v : SymVal, (∀ ℓ', v.containsBorrowShrRes ℓ' = false) → v.containsBorrowRes ℓ = false := fun v hb =>
      Bool.eq_false_iff.mpr fun h => by
        have h0 := hb ℓ
        rw [SymVal.containsBorrowShrRes_of_containsBorrowRes h] at h0
        cases h0
    induction C with
    | hole => simp [hno_br w hw_nbsr, hno_br v_old hnbsr_o]
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [SymValCtx.plug, SymVal.containsBorrowRes, ih]
    | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
      simp [SymValCtx.plug, SymVal.containsBorrowRes, List.any_append, ih]
  have hcs_sy : ∀ {s₀ τ₀ v}, symValContainsSymTy s₀ τ₀ v → v.containsSym s₀ = true := by
    intro s₀ τ₀ v h
    induction h with
    | sym => simp [SymVal.containsSym]
    | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSym] using ih
    | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hf, ih⟩
  have hn_loc_sy : ∀ x v s₀ τ₀, Ω.getLocal? x = some (.live v) → symValContainsSymTy s₀ τ₀ v → s₀ ∉ σs := fun x v s₀ τ₀ hx hc hm =>
    hfresh_σs s₀ hm (Or.inl ⟨x, v, hx, hcs_sy hc⟩)
  have hn_an_sy : ∀ u v s₀ τ₀, Ω.getAnon? u = some v → symValContainsSymTy s₀ τ₀ v → s₀ ∉ σs := fun u v s₀ τ₀ hu hc hm =>
    hfresh_σs s₀ hm (Or.inr (Or.inl ⟨u, v, hu, hcs_sy hc⟩))
  have hn_loc_syB : ∀ x v s₀ τ₀, Ω.getLocal? x = some (.live v) → symValContainsSymBTy s₀ τ₀ v → s₀ ∉ σs := fun x v s₀ τ₀ hx hc hm =>
    hfresh_σs s₀ hm (Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB _ (os_containsSymB_of_symValContains hc)⟩)
  have hn_an_syB : ∀ u v s₀ τ₀, Ω.getAnon? u = some v → symValContainsSymBTy s₀ τ₀ v → s₀ ∉ σs := fun u v s₀ τ₀ hu hc hm =>
    hfresh_σs s₀ hm (Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB _ (os_containsSymB_of_symValContains hc)⟩))
  have h1 : ∀ s₀ τ₀, SymStateContainsEnvSymTy Ω' s₀ τ₀ → (symValContainsSymTy s₀ τ₀ w ∨ ∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsSymTy s₀ τ₀ v ∨ ∃ u v, Ω.getAnon? u = some v ∧ symValContainsSymTy s₀ τ₀ v) := by
    intro s₀ τ₀ hs
    cases t with
    | absHole aid idx C =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
      rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩; exact Or.inr ⟨x, v, Or.inl ⟨hx, hv⟩⟩; exact Or.inr ⟨0, .bool true, Or.inr ⟨u, v, hu, hv⟩⟩
    | symHole h_u =>
      rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · rcases hs with ⟨x, v, hx', hv⟩ | ⟨u, v, hu', hv⟩
        · by_cases hxy : x = x₂
          · subst hxy; dsimp only [Ω'] at hx'; rw [SymState.getLocal?_setLocal_self] at hx'; cases hx'
            rcases hs_plug C₂ s₀ τ₀ hv with h | h; exact Or.inl h; exact Or.inr ⟨x, v₀, Or.inl ⟨hx, hrt ▸ h⟩⟩
          · exact Or.inr ⟨x, v, Or.inl ⟨by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hv⟩⟩
        · exact Or.inr ⟨0, .bool true, Or.inr ⟨u, v, hu', hv⟩⟩
      · rcases hs with ⟨x, v, hx', hv⟩ | ⟨u, v, hu', hv⟩
        · exact Or.inr ⟨x, v, Or.inl ⟨hx', hv⟩⟩
        · by_cases huv : u = u₂
          · subst huv; dsimp only [Ω'] at hu'; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
            rcases hs_plug C₂ s₀ τ₀ hv with h | h; exact Or.inl h; exact Or.inr ⟨0, .bool true, Or.inr ⟨u, v₀, hu, hrt ▸ h⟩⟩
          · exact Or.inr ⟨0, .bool true, Or.inr ⟨u, v, by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hv⟩⟩
  have h2 : ∀ s₀ τ₀, SymStateContainsEnvSymBTy Ω' s₀ τ₀ → symValContainsSymBTy s₀ τ₀ w ∨ (s₀ ∉ σs ∧ SymStateContainsEnvSymBTy Ω s₀ τ₀) := by
    intro s₀ τ₀ hs
    cases t with
    | absHole aid idx C =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
      rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩; exact Or.inr ⟨hn_loc_syB x v s₀ τ₀ hx hv, Or.inl ⟨x, v, hx, hv⟩⟩; exact Or.inr ⟨hn_an_syB u v s₀ τ₀ hu hv, Or.inr ⟨u, v, hu, hv⟩⟩
    | symHole h_u =>
      rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · rcases hs with ⟨x, v, hx', hv⟩ | ⟨u, v, hu', hv⟩
        · by_cases hxy : x = x₂
          · subst hxy; dsimp only [Ω'] at hx'; rw [SymState.getLocal?_setLocal_self] at hx'; cases hx'
            rcases hsb_plug C₂ s₀ τ₀ hv with h | h; exact Or.inl h; exact Or.inr ⟨hn_loc_syB x v₀ s₀ τ₀ hx (hrt ▸ h), Or.inl ⟨x, v₀, hx, hrt ▸ h⟩⟩
          · have hx0 : Ω.getLocal? x = some (.live v) := by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx'
            exact Or.inr ⟨hn_loc_syB x v s₀ τ₀ hx0 hv, Or.inl ⟨x, v, hx0, hv⟩⟩
        · exact Or.inr ⟨hn_an_syB u v s₀ τ₀ hu' hv, Or.inr ⟨u, v, hu', hv⟩⟩
      · rcases hs with ⟨x, v, hx', hv⟩ | ⟨u, v, hu', hv⟩
        · exact Or.inr ⟨hn_loc_syB x v s₀ τ₀ hx' hv, Or.inl ⟨x, v, hx', hv⟩⟩
        · by_cases huv : u = u₂
          · subst huv; dsimp only [Ω'] at hu'; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
            rcases hsb_plug C₂ s₀ τ₀ hv with h | h; exact Or.inl h; exact Or.inr ⟨hn_an_syB u v₀ s₀ τ₀ hu (hrt ▸ h), Or.inr ⟨u, v₀, hu, hrt ▸ h⟩⟩
          · have hu0 : Ω.getAnon? u = some v := by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu'
            exact Or.inr ⟨hn_an_syB u v s₀ τ₀ hu0 hv, Or.inr ⟨u, v, hu0, hv⟩⟩
  refine ⟨fun s₀ τ₀ hs => by rcases h1 s₀ τ₀ hs with hw | ⟨x, v, ⟨hx, hv⟩ | ⟨u, v, hu, hv⟩⟩; exact Or.inl (hw_sy s₀ τ₀ hw); exact Or.inr ⟨hn_loc_sy x v s₀ τ₀ hx hv, Or.inl ⟨x, v, hx, hv⟩⟩; exact Or.inr ⟨hn_an_sy u v s₀ τ₀ hu hv, Or.inr ⟨u, v, hu, hv⟩⟩,
    fun s₀ τ₀ hs => (h2 s₀ τ₀ hs).imp (hw_syB s₀ τ₀) id,
    fun s₀ τ₀ hs hm => by rcases h1 s₀ τ₀ hs with hw | ⟨x, v, ⟨hx, hv⟩ | ⟨u, v, hu, hv⟩⟩; exact hw; exact absurd hm (hn_loc_sy x v s₀ τ₀ hx hv); exact absurd hm (hn_an_sy u v s₀ τ₀ hu hv),
    fun s₀ τ₀ hs hm => by rcases h2 s₀ τ₀ hs with hw | ⟨hns, _⟩; exact hw; exact absurd hm hns, ?_, ?_⟩
  · intro ℓ hr; cases t with
    | absHole aid idx C => obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd; exact hr
    | symHole h_u => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · rcases hr with ⟨x, v', hx', hs⟩ | ⟨u, v', hu', hs⟩
        · by_cases hxy : x = x₂
          · subst hxy; dsimp only [Ω'] at hx'; rw [SymState.getLocal?_setLocal_self] at hx'; cases hx'; exact Or.inl ⟨x, v₀, hx, hrt ▸ ((hpl C₂).2.2.2.2.2.2 ℓ).mp hs⟩
          · exact Or.inl ⟨x, v', by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hs⟩
        · exact Or.inr ⟨u, v', hu', hs⟩
      · rcases hr with ⟨x, v', hx', hs⟩ | ⟨u, v', hu', hs⟩
        · exact Or.inl ⟨x, v', hx', hs⟩
        · by_cases huv : u = u₂
          · subst huv; dsimp only [Ω'] at hu'; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'; exact Or.inr ⟨u, v₀, hu, hrt ▸ ((hpl C₂).2.2.2.2.2.2 ℓ).mp hs⟩
          · exact Or.inr ⟨u, v', by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hs⟩
  · intro ℓ hr; cases t with
    | absHole aid idx C => obtain ⟨_, _, _, _, _, _, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd; exact hr
    | symHole h_u => rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · rcases hr with ⟨x, v', hx', hs⟩ | ⟨u, v', hu', hs⟩
        · by_cases hxy : x = x₂
          · subst hxy; dsimp only [Ω'] at hx'; rw [SymState.getLocal?_setLocal_self] at hx'; cases hx'; rw [hres_plug C₂ ℓ, hrt] at hs; exact Or.inl ⟨x, v₀, hx, hs⟩
          · exact Or.inl ⟨x, v', by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hs⟩
        · exact Or.inr ⟨u, v', hu', hs⟩
      · rcases hr with ⟨x, v', hx', hs⟩ | ⟨u, v', hu', hs⟩
        · exact Or.inl ⟨x, v', hx', hs⟩
        · by_cases huv : u = u₂
          · subst huv; dsimp only [Ω'] at hu'; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'; rw [hres_plug C₂ ℓ, hrt] at hs; exact Or.inr ⟨u, v₀, hu, hs⟩
          · exact Or.inr ⟨u, v', by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hs⟩

/-- `ReorgExpandAdtReady` side-condition bundle for the 3 borrow-free `.sym` constructors (`expandSymBox`, `expandSymTuple`, `expandSymStruct`). -/
def ExpandSymAdtProp (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (_t : SymLoanTarget) (σ : SymId) (τ : SymTy) : Prop :=
  ∀ wit : CharonStateWit sc γt Ω env_exec,
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig (Ω.crateStaticView sc.sglob) wit.Γ wit.Γ_symB wit.S wit.L env_exec →
    ∃ (H : HiTyRel T GF Eff pc) (hres : sc.env.resolve? τ = some H) (a_hi : H.HiTy) (a_l1 : sc.ctx.carrier τ),
      wit.Γ.Binds σ H a_hi ∧ env_exec.vals σ τ = some a_l1 ∧ sc.bridge.rel τ H hres a_l1 a_hi

theorem ExpandSymAdtProp.of_symHole {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {h_u : SymHole} {σ : SymId} {τ : SymTy}
    (hlook : h_u.read? Ω = some (.sym σ τ)) (hns : ∀ el, τ ≠ .slice el) :
    ExpandSymAdtProp sc γt Ω env_exec (.symHole h_u) σ τ := fun wit hcoh => by
  have hs : ∀ C₀ : SymValCtx, symValContainsSymTy σ τ (C₀.plug (.sym σ τ)) := fun C₀ => by
    induction C₀ with
    | hole => exact .sym | box _ ih => exact .box ih | borrowMut _ _ ih => exact .borrowMut ih | loanShr _ _ ih => exact .loanShr ih
    | tuple _ _ _ ih => exact .tuple (by simp) ih | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih
    | array _ _ _ _ ih => exact .array (by simp) ih | slice _ _ _ _ ih => exact .slice (by simp) ih
  have hmem : SymStateContainsEnvSymTy (Ω.crateStaticView sc.sglob) σ τ := by
    simp only [SymStateContainsEnvSymTy, crateStaticView_getLocal?, crateStaticView_getAnon?]
    cases h_u with
    | localHole x C =>
      simp only [SymHole.read?] at hlook; cases hx : Ω.getLocal? x <;> simp [hx] at hlook; rename_i sl; cases sl <;> simp at hlook; rename_i v₀
      rw [SymValCtx.extract?_eq_some_iff] at hlook; exact Or.inl ⟨x, v₀, hx, hlook ▸ hs C⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hlook; cases hu : Ω.getAnon? u <;> simp [hu] at hlook; rename_i v₀
      rw [SymValCtx.extract?_eq_some_iff] at hlook; exact Or.inr ⟨u, v₀, hu, hlook ▸ hs C⟩
  rcases hcoh.symCoherent σ τ hmem with ⟨H, hres, a_hi, a_l1, hb, hev, hrel⟩ | ⟨el, _, _, _, _, _, _, rfl, _⟩
  · exact ⟨H, hres, a_hi, a_l1, hb, hev, hrel⟩
  · exact absurd rfl (hns el)

/-- Combined target-readiness bundle for all 6 `ReorgOneWithEnv` ADT/Tuple/Box constructors. -/
noncomputable def ReorgExpandAdtReady (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (t : SymLoanTarget) (w : SymVal) (σs : List SymId) : Prop :=
  t.insideLoanShr = false ∧
  (∀ aid idx C, t = .absHole aid idx C → ∀ A, Ω.findAbs? aid = some A → ∀ ℓ snap, .loanShr ℓ snap ∉ A.entries) ∧
  AbsTargetPointeePreserved Ω t w ∧
  (∀ aid idx C, t = .absHole aid idx C → ∀ (wit : CharonStateWit sc γt Ω env_exec) (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry),
    (∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs) → (∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs) →
    ∀ Ω₁, t.replaceWithVal? Ω w = some Ω₁ →
    MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
    MutLoanSlotTyCoherent sc.env wit.L wit.U { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }) ∧
  ∀ wit : CharonStateWit sc γt Ω env_exec,
    (∀ e ∈ wit.ledger.entries, ∀ s ∈ σs, e.snap.containsSym s = false ∧ e.snap.containsSymB s = false) ∧
    (∀ s₀ e₀, (Ω.containsSymB s₀ ∨ s₀ ∈ wit.complSyms) → wit.Γ_symB.get? s₀ = some e₀ → ∀ s ∈ σs, e₀.valSym.containsSym s = false)

theorem ReorgExpandAdtReady.of_symHole {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {h_u : SymHole} {w : SymVal} {σs : List SymId}
    (hns : h_u.insideLoanShr = false)
    (hwit : ∀ wit : CharonStateWit sc γt Ω env_exec,
      (∀ e ∈ wit.ledger.entries, ∀ s ∈ σs, e.snap.containsSym s = false ∧ e.snap.containsSymB s = false) ∧
      (∀ s₀ e₀, (Ω.containsSymB s₀ ∨ s₀ ∈ wit.complSyms) → wit.Γ_symB.get? s₀ = some e₀ → ∀ s ∈ σs, e₀.valSym.containsSym s = false)) :
    ReorgExpandAdtReady sc γt Ω env_exec (.symHole h_u) w σs :=
  ⟨hns, (fun _ _ _ h => by cases h), AbsTargetPointeePreserved.of_symHole Ω h_u w, (fun _ _ _ h => by cases h), hwit⟩

/-- `.symB` entry + prePack readiness for `expandSymB{Box,Tuple,Struct}`. -/
noncomputable def ExpandSymBAdtProp (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx) (_t : SymLoanTarget) (σ : SymId) (ty_old : SymTy)
    (var? : Option (VariantId × Int)) (subTys : List SymTy) (σs : List SymId) : Prop :=
  ∀ wit : CharonStateWit sc γt Ω env_exec,
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig (Ω.crateStaticView sc.sglob) wit.Γ wit.Γ_symB wit.S wit.L env_exec →
    (∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier ty_old) (heq : sc.ctx.carrier e.origTy = sc.ctx.carrier ty_old),
      wit.Γ_symB.get? σ = some e ∧ env_exec.vals σ ty_old = some a_l1 ∧
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.crateStaticView sc.sglob) env_exec.vals e.valSym e.origTy (cast heq.symm a_l1)) ∧
    SymBExpandEntryReady Ω wit.Γ_symB wit.complSyms σ ty_old var? subTys σs ∧
    match ty_old with
    | .box innerTy =>
        (∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
          (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans) ∧ (∀ r ∈ e.regions, innerTy.containsRegion r = true)) ∧
        (∀ A ∈ Ω₁.abs, ∀ bt R r, .projLoans σ (.box bt) R ∈ A.entries → r ∈ R →
          (SymTy.box bt).giveBackSlotTy? [r] = innerTy.giveBackSlotTy? [r])
    | .tuple elemTys =>
        subTys = elemTys ∧
        (∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true → ∃ ts' R, e = .projLoans σ (.tuple ts') R) ∧
        (∀ A ∈ Ω₁.abs, ∀ ts' R r, .projLoans σ (.tuple ts') R ∈ A.entries → r ∈ R →
          (SymTy.tuple ts').giveBackSlotTy? [r] = (SymTy.tuple elemTys).giveBackSlotTy? [r]) ∧
        (∀ a_tup : sc.ctx.carrier (.tuple subTys), env_exec.vals σ (.tuple subTys) = some a_tup →
          ExpandAdtTupleSlotRes sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U Ω₁.abs σ σs subTys (cast (sc.ctx.carrier_tuple subTys) a_tup))
    | .adt id rs ts cs trs =>
        (∀ A ∈ Ω₁.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true → ∃ id' rs' ts' cs' trs' R, e = .projLoans σ (.adt id' rs' ts' cs' trs') R) ∧
        (∀ a_adt : sc.ctx.carrier (.adt id rs ts cs trs), env_exec.vals σ (.adt id rs ts cs trs) = some a_adt →
          ∃ origTup, (match var? with
            | none => sc.ctx.adtCodec.unpackStruct? id rs ts cs trs subTys a_adt = some origTup ∧
                ExpandAdtPrePackAdtReady sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U Ω₁.abs σ id rs ts cs trs none subTys origTup σs
            | some (vid, _) => ∃ disc', sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt = some (vid, disc', ⟨subTys, origTup⟩) ∧
                ExpandAdtPrePackAdtReady sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U Ω₁.abs σ id rs ts cs trs (some vid) subTys origTup σs))
    | _ => True

theorem replaceWithVal?_containsSymB_back {Ω Ω₁ : SymState} {t : SymLoanTarget} {v_old w : SymVal}
    {σs : List SymId}
    (hleaf : (∃ σ τ, v_old = .sym σ τ) ∨ (∃ σ τ, v_old = .symB σ τ))
    (hfresh_σs : ∀ s ∈ σs, Ω.SymFresh s) (hw_syB : ∀ s₀ τ₀, symValContainsSymBTy s₀ τ₀ w → s₀ ∈ σs)
    (hread : t.read? Ω = some v_old) (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) (ht_noShr : t.insideLoanShr = false)
    (hupd : t.replaceWithVal? Ω w = some Ω₁)
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry)
    (_hpred : ∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs)
    (_hrep : ∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ τ rs, e' = .projLoans σ τ rs)
    (hrep_b : ∀ e s, pred e = true → ∀ e' ∈ rep e, e'.containsSymB s = true → s ∈ σs) :
    let Ω' := { Ω₁ with abs := Ω₁.abs.map fun A : RegionAbs => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] } }
    ∀ s, Ω'.containsSymB s → s ∈ σs ∨ (s ∉ σs ∧ Ω.containsSymB s) := by
  intro Ω' s hc
  have hw_b : ∀ s₀, w.containsSymB s₀ = true → s₀ ∈ σs := fun s₀ hs₀ => by
    suffices hx : ∀ v : SymVal, v.containsSymB s₀ = true → ∃ τ₀, symValContainsSymBTy s₀ τ₀ v by
      obtain ⟨τ₀, hτ⟩ := hx w hs₀; exact hw_syB s₀ τ₀ hτ
    intro v; induction v using SymVal.ind with
    | symB _ τ => intro h; simp only [SymVal.containsSymB, beq_iff_eq] at h; subst h; exact ⟨τ, .symB⟩
    | box _ ih => intro h; obtain ⟨τ, ht⟩ := ih (by simpa [SymVal.containsSymB] using h); exact ⟨τ, .box ht⟩
    | borrowMut _ _ ih => intro h; obtain ⟨τ, ht⟩ := ih (by simpa [SymVal.containsSymB] using h); exact ⟨τ, .borrowMut ht⟩
    | loanShr _ _ ih => intro h; obtain ⟨τ, ht⟩ := ih (by simpa [SymVal.containsSymB] using h); exact ⟨τ, .loanShr ht⟩
    | tuple fs ih => intro h; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; obtain ⟨f, hf, hcf⟩ := h; obtain ⟨τ, ht⟩ := ih f hf hcf; exact ⟨τ, .tuple hf ht⟩
    | variant _ _ _ fs ih => intro h; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; obtain ⟨f, hf, hcf⟩ := h; obtain ⟨τ, ht⟩ := ih f hf hcf; exact ⟨τ, .variant hf ht⟩
    | array _ fs ih => intro h; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; obtain ⟨f, hf, hcf⟩ := h; obtain ⟨τ, ht⟩ := ih f hf hcf; exact ⟨τ, .array hf ht⟩
    | slice _ fs ih => intro h; simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h; obtain ⟨f, hf, hcf⟩ := h; obtain ⟨τ, ht⟩ := ih f hf hcf; exact ⟨τ, .slice hf ht⟩
    | _ => intro h; simp [SymVal.containsSymB] at h
  have hcb_plug : ∀ (C : SymValCtx) v s, (C.plug v).containsSymB s = true → v.containsSymB s = true ∨ (C.plug v_old).containsSymB s = true := fun C v s h => by
    induction C with
    | hole => exact Or.inl h
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      exact (ih (by simpa [SymValCtx.plug, SymVal.containsSymB] using h)).imp id fun h' => by simpa [SymValCtx.plug, SymVal.containsSymB] using h'
    | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
      simp only [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_append, List.mem_cons] at h ⊢
      obtain ⟨f, hf, hcf⟩ := h; rcases hf with h1 | rfl | h2
      · exact Or.inr ⟨f, Or.inl h1, hcf⟩
      · exact (ih hcf).imp id fun h' => ⟨_, Or.inr (Or.inl rfl), h'⟩
      · exact Or.inr ⟨f, Or.inr (Or.inr h2), hcf⟩
  have hn_σ : Ω.containsSymB s → s ∉ σs := fun h hm => by
    have hcs : Ω.containsSym s := by
      rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ha⟩
      · exact Or.inl ⟨x, v, hx, val_containsSym_of_containsSymB v hv⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, val_containsSym_of_containsSymB v hv⟩)
      · obtain ⟨e₀, he₀, hc₀⟩ := List.any_eq_true.mp ha; refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e₀, he₀, ?_⟩⟩)
        cases e₀ with
        | borrowMut _ v | loanShr _ v => simpa [AbsProjEntry.containsSymB, AbsProjEntry.containsSym] using val_containsSym_of_containsSymB v hc₀
        | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => simpa [AbsProjEntry.containsSymB, AbsProjEntry.containsSym] using hc₀
        | _ => cases hc₀
    exact hfresh_σs s hm hcs
  have hstep_abs : ∀ (A₁ : RegionAbs) (ha' : (A₁.entries.flatMap fun e => if pred e then rep e else [e]).any (fun e => e.containsSymB s) = true)
      (hback_e : ∀ e' ∈ A₁.entries, (∃ A₀ ∈ Ω.abs, e' ∈ A₀.entries) ∨
        (∃ aid idx ℓ C_in A₀, t = .absHole aid idx (.borrowMut ℓ C_in) ∧ A₀ ∈ Ω.abs ∧ A₀.entries[idx]? = some (.borrowMut ℓ (C_in.plug v_old)) ∧ e' = .borrowMut ℓ (C_in.plug w))),
      s ∈ σs ∨ Ω.containsSymB s := fun A₁ ha' hback_e => by
    obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp ha'; obtain ⟨e₀, he₀, hm⟩ := List.mem_flatMap.mp he'
    cases hp : pred e₀ with
    | true => simp [hp] at hm; exact Or.inl (hrep_b e₀ s hp e' hm hc')
    | false =>
      simp [hp] at hm; subst hm
      rcases hback_e e' he₀ with ⟨A₀, hA₀, hm₀⟩ | ⟨aid, idx, ℓ, C_in, A₀, _, hA₀, he₀_idx, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨e', hm₀, hc'⟩⟩))
      · simp only [AbsProjEntry.containsSymB] at hc'
        rcases hcb_plug C_in w s hc' with hw | h0; exact Or.inl (hw_b s hw)
        exact Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨_, List.mem_of_getElem? he₀_idx, by simpa [AbsProjEntry.containsSymB] using h0⟩⟩))
  have hstep_b : Ω'.containsSymB s → s ∈ σs ∨ Ω.containsSymB s := fun h => by
    cases t with
    | symHole h_u =>
      rcases symHole_write?_cases hread hupd with ⟨x₂, C₂, v₀, rfl, hx, hrt, rfl⟩ | ⟨u₂, C₂, v₀, rfl, hu, hrt, rfl⟩
      · rcases h with ⟨x, v', hx', hv'⟩ | ⟨u, v', hu', hv'⟩ | ⟨A', hA', ha'⟩
        · by_cases hxy : x = x₂
          · subst hxy; dsimp only [Ω'] at hx'; rw [SymState.getLocal?_setLocal_self] at hx'; cases hx'
            exact (hcb_plug C₂ w s hv').imp (hw_b s) fun h0 => Or.inl ⟨x, v₀, hx, hrt ▸ h0⟩
          · exact Or.inr (Or.inl ⟨x, v', by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxy)] using hx', hv'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hv'⟩))
        · obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
          rw [SymHole.write?_abs_eq (h_u := h_u) (Ω' := Ω₁) hupd] at hA₁
          exact hstep_abs A₁ ha' fun e' he' => Or.inl ⟨A₁, hA₁, he'⟩
      · rcases h with ⟨x, v', hx', hv'⟩ | ⟨u, v', hu', hv'⟩ | ⟨A', hA', ha'⟩
        · exact Or.inr (Or.inl ⟨x, v', hx', hv'⟩)
        · by_cases huv : u = u₂
          · subst huv; dsimp only [Ω'] at hu'; rw [SymState.getAnon?_setAnon_self] at hu'; cases hu'
            exact (hcb_plug C₂ w s hv').imp (hw_b s) fun h0 => Or.inr (Or.inl ⟨u, v₀, hu, hrt ▸ h0⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨u, v', by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huv)] using hu', hv'⟩))
        · obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
          rw [SymHole.write?_abs_eq (h_u := h_u) (Ω' := Ω₁) hupd] at hA₁
          exact hstep_abs A₁ ha' fun e' he' => Or.inl ⟨A₁, hA₁, he'⟩
    | absHole aid idx C =>
      obtain ⟨A₀, ℓ, C_in, hfa, rfl, he₀, rfl⟩ := absHole_replace_cases hread (hnonHole aid idx C rfl) ht_noShr hleaf hupd
      have hpΩ₁ := cntPerm_updateAbsEntries_of_findAbs? (A₀.entries.set idx (.borrowMut ℓ (C_in.plug w))) hfa (huniq aid rfl)
      have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hfa (huniq aid rfl)
      rcases h with ⟨x, v', hx', hv'⟩ | ⟨u, v', hu', hv'⟩ | ⟨A', hA', ha'⟩
      · exact Or.inr (Or.inl ⟨x, v', hx', hv'⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨u, v', hu', hv'⟩))
      · obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hA'
        refine hstep_abs A₁ ha' fun e' he' => ?_
        rcases List.mem_cons.mp (hpΩ₁.subset hA₁) with rfl | hrem
        · obtain ⟨hA_eq, hset_eq⟩ := reorgWF_list_set_eq_take_drop A₀.entries idx (.borrowMut ℓ (C_in.plug v_old)) (.borrowMut ℓ (C_in.plug w)) he₀
          rw [hset_eq] at he'; simp only [List.mem_append, List.mem_singleton] at he'
          rcases he' with (hl | rfl) | hr
          · exact Or.inl ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_left _ (List.mem_append_left _ hl)⟩
          · exact Or.inr ⟨aid, idx, ℓ, C_in, A₀, rfl, List.mem_of_find?_eq_some hfa, he₀, rfl⟩
          · exact Or.inl ⟨A₀, List.mem_of_find?_eq_some hfa, hA_eq ▸ List.mem_append_right _ hr⟩
        · exact Or.inl ⟨A₁, hpΩ.symm.subset (.tail _ hrem), he'⟩
  rcases hstep_b hc with hm | h0; exact Or.inl hm; exact Or.inr ⟨hn_σ h0, h0⟩

theorem CharonStateInterpBody_peek_pure
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω ∧
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig (Ω.crateStaticView sc.sglob) wit.Γ wit.Γ_symB wit.S wit.L env_exec ∧
        ProjSlotTyCoherent Ω ∧
        AllShrRefLoansPinned Ω wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms ∧
        (∀ aid, Ω.AbsIdFresh aid → env_exec.backs aid = fun _ => pure (SlotValMap.empty sc.ctx))⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit := by
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %h3, #Hsglob, Hloc, Han, #Hbdp, Hdag, HshrDag, Hled, HabsLed, Hstat, Hcomp, #Hlb, Hret⟩
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%hdagp, HdagL⟩
  isplitr; · ipureintro; exact ⟨hwf, hcoh, hdagp.2.2.2.1, h3.2.1, hdagp.2.2.2.2.2.2.1⟩
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact h3
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · iexact Hloc
  isplitl [Han]; · iexact Han
  isplitr; · iexact Hbdp
  isplitl [HdagL]; · isplitr; · { ipureintro; exact hdagp }; iexact HdagL
  iframe HshrDag Hled HabsLed Hstat Hcomp Hlb Hret

theorem sym_bind_same_of_ownVal {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {F : BorShrFracMap} {σ : SymId} {τ₁ τ₂ : SymTy} {H₁ : HiTyRel T GF Eff pc} {a₁ : H₁.HiTy}
    {v_llbc : LLBCVal} (hres₁ : env.resolve? τ₁ = some H₁) (hb₁ : Γ.Binds σ H₁ a₁) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ τ₁) τ₂ v_llbc ⊢@{IProp GF}
      ⌜env.resolve? τ₂ = some H₁⌝ ∗ OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ τ₁) τ₁ v_llbc := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
  cases hres₂ : env.resolve? τ₂ with
  | none => iintro %hf; cases hf
  | some H₂ =>
    iintro ⟨%a₂, %hb₂, Hown⟩
    rcases hb₁ with ⟨b₁, hg₁, rfl, rfl⟩
    rcases hb₂ with ⟨b₂, hg₂, hH₂, rfl⟩
    rw [hg₁] at hg₂; cases hg₂; cases hH₂
    isplitr; · { ipureintro; rfl }
    have h_eq := (OwnValLoanFrac_sym_iff env L Γ Γ_symB S γt F σ τ₁ τ₁ v_llbc b₁.val hres₁ ⟨b₁, hg₁, rfl, rfl⟩).2
    unfold OwnValLoanFrac at h_eq; iapply h_eq; iexact Hown

theorem sym_fresh_singleton_elim {Ω : SymState} {σ' : SymId} (hfresh : Ω.SymFresh σ') :
    ∀ s ∈ [σ'], Ω.SymFresh s := fun s hs => by simp only [List.mem_singleton] at hs; exact hs ▸ hfresh

end ReorgSoundExpandAdtTargetSec

end Aeneas.IrisWP
