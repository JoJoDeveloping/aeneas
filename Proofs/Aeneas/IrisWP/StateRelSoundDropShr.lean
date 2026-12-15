/-
  Phase-2 Soundness for Dead Shared-Loan Drop (`absEndSharedLoanDrop`)
  (`Aeneas.IrisWP.StateRelSoundDropShr`, Milestone `M54`).

  Companion to `Proofs.Aeneas.IrisWP.StateRelSoundMergeCore` (`≤ 3,400` LoC, `0` `sorry`s,
  `0` banned tokens):
  - Consumes `(hnoSymB : Ω.hasSymBOrProjBorrows = false)` directly from `StateRelStepRel.absEndSharedLoanDrop`
    (`StateRelAndJoin.lean:2304`), deriving `valSymBShrFracSum = 0`, `absProjBorrowsShrFracSum = 0`,
    `absEntriesSymBShrFracSum = 0`, and `stateShrFracSumSym ... ℓ [] = 0`.
  - Drains `wit.complSyms` (`ComplSymsTokBag`) to `[]` and extracts `Hdrop` (`InterpAbsEntryF` for
    `.loanShr ℓ snap` with `snap.isShrDropVal = true`) via `OwnAbsShrEntryEager.extract_loanShr_split`,
    distributing all released fractions into:
    1. `r_self := [ℓ]` (`e_drop.retTok` + `Hcomp` on `ℓ` → `q_ret'`),
    2. `r_loc` (physical ledger `wit.ledger` via `sm_localLedger_deposit_list_by_phys`),
    3. `r_abs` (remaining `absLedger` entries `absRem` via `sm_absLedger_deposit_list_by_root`),
    4. `r_ext` (remaining non-hosted roots → `extShrRetired`).
  - Branches on `wit.callShrBag.cancelledFracSym ℓ == 0`:
    - `= 0`: `q_ret' = some e_drop.q_tot` → appends `(ℓ, e_drop.ℓ_phys, e_drop.q_tot, e_drop.pin)` to
      `extShrRetired` and keeps `bag' := sm_callShrWandsBag_dropAbsEntry wit.callShrBag A.id pre.length`.
    - `≠ 0`: pushes `CallRelayLedgerEntry` `{ ℓ_root := ℓ, ℓ_phys := e_drop.ℓ_phys, pin := e_drop.pin,
      q_ret := q_ret', q_tot := e_drop.q_tot, hL := e_drop.hL, hS := e_drop.hS }` onto `bag'₀.relays`.
-/
import Proofs.Aeneas.IrisWP.StateRelSoundMergeCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl TraitRef VariantDecl FieldDecl)
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Pure `isShrDropVal`, `hasSymBOrProjBorrows = false`, & `CallShrWandsBag` Helpers -/

section DropShrPureHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sds_map_attach_shrBorrowsInVal (fs : List SymVal) :
    (fs.attach.flatMap fun ⟨f, _⟩ => shrBorrowsInVal f) = fs.flatMap shrBorrowsInVal := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [List.attach_cons, List.flatMap_map, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Local root collector for `SymBInnerSnap` (`complSyms` entries). -/
def sdsSymBInnerLoans : SymBInnerSnap → List LLBC.Loan
  | .none => []
  | .shr v_in _ sub _ _ _ => shrBorrowsInVal v_in ++ sdsSymBInnerLoans sub
  | .fields ss => ss.attach.flatMap fun ⟨s, hs⟩ =>
      have := list_mem_sizeOf_lt hs
      sdsSymBInnerLoans s
termination_by s => sizeOf s

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sds_map_attach_symBInnerLoans (ss : List SymBInnerSnap) :
    (ss.attach.flatMap fun ⟨s, _⟩ => sdsSymBInnerLoans s) = ss.flatMap sdsSymBInnerLoans := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [List.attach_cons, List.flatMap_map, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sds_typedValShrFracSumList_nonneg (krate : Crate) (R : List RegionVar) (ℓ_r : LLBC.Loan) :
    ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (F : BorShrFracMap),
      0 ≤ typedValShrFracSumList krate id R F ℓ_r k fs τs
  | _, [], [], _ | _, [], _ :: _, _ | _, _ :: _, [], _ => by rw [typedValShrFracSumList.eq_def]; exact Rat.le_refl
  | k, f :: fs, t :: ts, F => by
    rw [typedValShrFracSumList.eq_def]
    exact Rat.add_nonneg (typedValShrFracSum_nonneg krate id R ℓ_r f (F.atIdx k) t)
      (sds_typedValShrFracSumList_nonneg krate R ℓ_r (k + 1) fs ts F)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sds_mem_shrBorrowsInVal_of_typedValShrFracSum_pos (krate : Crate)
    (R : List RegionVar) (ℓ_r : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      0 < typedValShrFracSum krate id R F ℓ_r v τ →
      ℓ_r ∈ shrBorrowsInVal v := by
  intro F v τ hpos; induction v using SymVal.ind generalizing F τ with
  | borrowShr ℓ₀ _ =>
    rw [typedValShrFracSum.eq_def] at hpos; dsimp only at hpos
    cases ovsStripPatterns τ with
    | ref _ _ rk =>
      cases rk with
      | Mut => exact absurd hpos (by decide)
      | Shared =>
        split at hpos
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; subst hc; simp [shrBorrowsInVal]
        · exact absurd hpos (by decide)
    | _ => exact absurd hpos (by decide)
  | box _ ih =>
    rw [typedValShrFracSum.eq_def] at hpos; dsimp only at hpos
    cases ovsStripPatterns τ with
    | box innerTy => simpa [shrBorrowsInVal] using ih F.atInner innerTy hpos
    | _ => exact absurd hpos (by decide)
  | tuple fs ih =>
    rw [typedValShrFracSum.eq_def] at hpos; dsimp only at hpos
    have hfl : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' t', 0 < typedValShrFracSum krate id R F' ℓ_r g t' → ℓ_r ∈ shrBorrowsInVal g) →
        0 < typedValShrFracSumList krate id R F ℓ_r k gs τs → ℓ_r ∈ gs.flatMap shrBorrowsInVal := by
      intro k gs τs hih hlp; induction gs generalizing k τs with
      | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] at hlp <;> exact absurd hlp (by decide)
      | cons g gs ihg =>
        cases τs with
        | nil => rw [typedValShrFracSumList.eq_def] at hlp; exact absurd hlp (by decide)
        | cons t ts =>
          rw [typedValShrFracSumList.eq_def] at hlp
          have ha := typedValShrFracSum_nonneg krate id R ℓ_r g (F.atIdx k) t
          have hb := sds_typedValShrFracSumList_nonneg krate R ℓ_r (k + 1) gs ts F
          rw [List.flatMap_cons, List.mem_append]
          by_cases hga : 0 < typedValShrFracSum krate id R (F.atIdx k) ℓ_r g t
          · exact Or.inl (hih g (.head _) _ _ hga)
          · exact Or.inr (ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (by grind))
    simp only [shrBorrowsInVal, sds_map_attach_shrBorrowsInVal]
    cases ovsStripPatterns τ with
    | tuple τs => exact hfl 0 fs τs ih hpos
    | adt id rs ts cs trs =>
      dsimp only at hpos; cases structFieldSymTys? krate id rs ts cs trs with
      | none => exact absurd hpos (by decide) | some fTys => exact hfl 0 fs fTys ih hpos
    | _ => exact absurd hpos (by decide)
  | variant tyId vid disc fs ih =>
    rw [typedValShrFracSum.eq_def] at hpos; dsimp only at hpos
    have hfl : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' t', 0 < typedValShrFracSum krate id R F' ℓ_r g t' → ℓ_r ∈ shrBorrowsInVal g) →
        0 < typedValShrFracSumList krate id R F ℓ_r k gs τs → ℓ_r ∈ gs.flatMap shrBorrowsInVal := by
      intro k gs τs hih hlp; induction gs generalizing k τs with
      | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] at hlp <;> exact absurd hlp (by decide)
      | cons g gs ihg =>
        cases τs with
        | nil => rw [typedValShrFracSumList.eq_def] at hlp; exact absurd hlp (by decide)
        | cons t ts =>
          rw [typedValShrFracSumList.eq_def] at hlp
          have ha := typedValShrFracSum_nonneg krate id R ℓ_r g (F.atIdx k) t
          have hb := sds_typedValShrFracSumList_nonneg krate R ℓ_r (k + 1) gs ts F
          rw [List.flatMap_cons, List.mem_append]
          by_cases hga : 0 < typedValShrFracSum krate id R (F.atIdx k) ℓ_r g t
          · exact Or.inl (hih g (.head _) _ _ hga)
          · exact Or.inr (ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (by grind))
    simp only [shrBorrowsInVal, sds_map_attach_shrBorrowsInVal]
    cases ovsStripPatterns τ with
    | adt tyId' rs ts cs trs =>
      dsimp only at hpos; split at hpos
      · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => exact absurd hpos (by decide) | some vTys => exact hfl 0 fs vTys ih hpos
      · exact absurd hpos (by decide)
    | _ => exact absurd hpos (by decide)
  | array _ es ih | slice _ es ih =>
    rw [typedValShrFracSum.eq_def] at hpos; dsimp only at hpos
    have hfl : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' t', 0 < typedValShrFracSum krate id R F' ℓ_r g t' → ℓ_r ∈ shrBorrowsInVal g) →
        0 < typedValShrFracSumList krate id R F ℓ_r k gs τs → ℓ_r ∈ gs.flatMap shrBorrowsInVal := by
      intro k gs τs hih hlp; induction gs generalizing k τs with
      | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] at hlp <;> exact absurd hlp (by decide)
      | cons g gs ihg =>
        cases τs with
        | nil => rw [typedValShrFracSumList.eq_def] at hlp; exact absurd hlp (by decide)
        | cons t ts =>
          rw [typedValShrFracSumList.eq_def] at hlp
          have ha := typedValShrFracSum_nonneg krate id R ℓ_r g (F.atIdx k) t
          have hb := sds_typedValShrFracSumList_nonneg krate R ℓ_r (k + 1) gs ts F
          rw [List.flatMap_cons, List.mem_append]
          by_cases hga : 0 < typedValShrFracSum krate id R (F.atIdx k) ℓ_r g t
          · exact Or.inl (hih g (.head _) _ _ hga)
          · exact Or.inr (ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (by grind))
    simp only [shrBorrowsInVal, sds_map_attach_shrBorrowsInVal]
    cases ovsStripPatterns τ with
    | array elemTy' _ | slice elemTy' =>
      try (exact hfl 0 es _ ih hpos)
      all_goals exact absurd hpos (by decide)
    | _ => exact absurd hpos (by decide)
  | _ => rw [typedValShrFracSum.eq_def] at hpos; exact absurd hpos (by decide)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sds_mem_symBInnerLoans_of_symBInnerFracSumCore_pos (krate : Crate)
    (R : List RegionVar) (ℓ_r : LLBC.Loan) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      0 < symBInnerFracSumCore krate id R ℓ_r snap v_sym τ →
      ℓ_r ∈ sdsSymBInnerLoans snap := by
  intro snap v_sym τ hpos
  induction snap using SymBInnerSnap.ind generalizing v_sym τ with
  | none => rw [symBInnerFracSumCore.eq_def] at hpos; exact absurd hpos (by decide)
  | shr v_in F_in sub _ _ _ ih =>
    rw [symBInnerFracSumCore.eq_def] at hpos; dsimp only at hpos
    cases ovsStripPatterns τ with
    | ref _ innerTy k =>
      cases k with
      | Mut => exact absurd hpos (by decide)
      | Shared =>
        rw [sdsSymBInnerLoans.eq_def, List.mem_append]
        have h1 := typedValShrFracSum_nonneg krate id R ℓ_r v_in F_in innerTy
        have h2 := symBInnerFracSumCore_nonneg krate id R ℓ_r sub v_in innerTy
        by_cases hp1 : 0 < typedValShrFracSum krate id R F_in ℓ_r v_in innerTy
        · exact Or.inl (sds_mem_shrBorrowsInVal_of_typedValShrFracSum_pos krate R ℓ_r F_in v_in innerTy hp1)
        · exact Or.inr (ih v_in innerTy (by grind))
    | _ => exact absurd hpos (by decide)
  | fields ss ih =>
    have hlist : ∀ (ss' : List SymBInnerSnap) (fs' : List SymVal) (τs' : List SymTy),
        (∀ s ∈ ss', s ∈ ss) → 0 < symBInnerFracSumListCore krate id R ℓ_r ss' fs' τs' →
        ℓ_r ∈ ss.flatMap sdsSymBInnerLoans := by
      intro ss' fs' τs' hsub hl; induction ss' generalizing fs' τs' with
      | nil => cases fs' <;> cases τs' <;> rw [symBInnerFracSumListCore.eq_def] at hl <;> exact absurd hl (by decide)
      | cons s ss₀ ihs =>
        cases fs' with | nil => rw [symBInnerFracSumListCore.eq_def] at hl; exact absurd hl (by decide) | cons f fs₀ =>
        cases τs' with | nil => rw [symBInnerFracSumListCore.eq_def] at hl; exact absurd hl (by decide) | cons t ts₀ =>
        rw [symBInnerFracSumListCore.eq_def] at hl
        have h1 := symBInnerFracSumCore_nonneg krate id R ℓ_r s f t
        have h2 := symBInnerFracSumListCore_nonneg krate id R ℓ_r ss₀ fs₀ ts₀
        by_cases hp1 : 0 < symBInnerFracSumCore krate id R ℓ_r s f t
        · exact List.mem_flatMap.mpr ⟨s, hsub s (.head _), ih s (hsub s (.head _)) f t hp1⟩
        · exact ihs fs₀ ts₀ (fun z hz => hsub z (.tail _ hz)) (by grind)
    rw [symBInnerFracSumCore.eq_def] at hpos; dsimp only at hpos
    rw [sdsSymBInnerLoans.eq_def, sds_map_attach_symBInnerLoans]
    cases v_sym <;> cases ovsStripPatterns τ <;> try exact absurd hpos (by decide)
    · rename_i inner innerTy; cases ss with | nil => exact absurd hpos (by decide) | cons s ss' =>
      cases ss' with | nil => simpa using ih s (.head _) inner innerTy hpos | cons _ _ => exact absurd hpos (by decide)
    · rename_i _ inner _ innerTy k; cases k; · exact absurd hpos (by decide)
      cases ss with | nil => exact absurd hpos (by decide) | cons s ss' =>
      cases ss' with | nil => simpa using ih s (.head _) inner innerTy hpos | cons _ _ => exact absurd hpos (by decide)
    · rename_i fs τs; dsimp only at hpos; split at hpos
      · exact hlist ss fs τs (fun _ h => h) hpos
      · exact absurd hpos (by decide)
    · rename_i fs id rs ts cs trs; dsimp only at hpos; cases structFieldSymTys? krate id rs ts cs trs with
      | none => exact absurd hpos (by decide)
      | some fTys =>
        dsimp only at hpos; split at hpos
        · exact hlist ss fs fTys (fun _ h => h) hpos
        · exact absurd hpos (by decide)
    · rename_i tyId vid disc fs tyId' rs ts cs trs; dsimp only at hpos; split at hpos
      · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => exact absurd hpos (by decide)
        | some vTys =>
          dsimp only at hpos; split at hpos
          · exact hlist ss fs vTys (fun _ h => h) hpos
          · exact absurd hpos (by decide)
      · exact absurd hpos (by decide)
    · rename_i _ es elemTy' _; dsimp only at hpos; split at hpos
      · exact hlist ss es _ (fun _ h => h) hpos
      · exact absurd hpos (by decide)
    · rename_i _ es elemTy' _; dsimp only at hpos; split at hpos
      · exact hlist ss es _ (fun _ h => h) hpos
      · exact absurd hpos (by decide)
    · rename_i _ es elemTy'; dsimp only at hpos; split at hpos
      · exact hlist ss es _ (fun _ h => h) hpos
      · exact absurd hpos (by decide)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sds_hasAnySymB_false_facts (Γ_symB : SymBValEnv) :
    ∀ v : SymVal, v.hasAnySymB = false →
      (∀ σ, v.containsSymB σ = false) ∧
      (∀ owns₀ L₀ ℓ_p, valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_p v = 0) := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    intro _; exact ⟨fun _ => by simp [SymVal.containsSymB], fun _ _ _ => by rw [valSymBShrFracSum.eq_def]⟩
  | symB _ _ => intro h; simp [SymVal.hasAnySymB] at h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; have ih' := ih (by simpa [SymVal.hasAnySymB] using h)
    refine ⟨fun σ => by simpa [SymVal.containsSymB] using ih'.1 σ, fun owns₀ L₀ ℓ_p => ?_⟩
    rw [valSymBShrFracSum.eq_def]; first | exact ih'.2 owns₀ L₀ ℓ_p | (dsimp only; split; { rfl }; { exact ih'.2 owns₀ L₀ ℓ_p })
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h
    simp only [SymVal.hasAnySymB, List.any_eq_false, List.mem_attach, true_implies] at h
    have hm : ∀ f ∈ fs, f.hasAnySymB = false := fun f hf =>
      Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ ht
    refine ⟨fun σ => by
      simp only [SymVal.containsSymB, List.any_eq_false, List.mem_attach, true_implies]
      intro ⟨f, hf⟩; simp [(ih f hf (hm f hf)).1 σ], fun owns₀ L₀ ℓ_p => ?_⟩
    rw [valSymBShrFracSum.eq_def]; dsimp only
    clear h; induction fs with
    | nil => rw [valSymBShrFracSumList.eq_def]
    | cons f fs ihf =>
      rw [valSymBShrFracSumList.eq_def]; dsimp only
      rw [(ih f (.head _) (hm f (.head _))).2 owns₀ L₀ ℓ_p,
          ihf (fun g hg => ih g (.tail _ hg)) (fun g hg => hm g (.tail _ hg)), Rat.add_zero]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sds_hasSymBOrProjBorrows_false_facts {Ω : SymState}
    (hno : Ω.hasSymBOrProjBorrows = false) :
    (∀ σ, ¬ Ω.containsSymB σ) ∧
    (∀ x v, Ω.getLocal? x = some (.live v) → ∀ owns₀ Γ_symB L₀ ℓ_p, valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_p v = 0) ∧
    (∀ u v, Ω.getAnon? u = some v → ∀ owns₀ Γ_symB L₀ ℓ_p, valSymBShrFracSum owns₀ Γ_symB L₀ ℓ_p v = 0) ∧
    (∀ B ∈ Ω.abs,
      (∀ e ∈ B.entries, (∀ σ τ R, e ≠ .projBorrows σ τ R) ∧
        (∀ σ, e.containsSymB σ = false)) ∧
      (∀ krate Γ_symB L₀ ℓ_p, absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_p B.entries = 0) ∧
      (∀ owns₀ Γ_symB L₀ fs ℓ_p, absEntriesSymBShrFracSum owns₀ Γ_symB L₀ B.entries fs ℓ_p = 0)) := by
  simp only [SymState.hasSymBOrProjBorrows, Bool.or_eq_false_iff, List.any_eq_false] at hno
  rcases hno with ⟨⟨hloc, han⟩, habs⟩
  have hloc_v : ∀ x v, Ω.getLocal? x = some (.live v) → v.hasAnySymB = false := fun x v hx => by
    have hf := hloc (x, .live v) ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
    exact Bool.eq_false_iff.mpr hf
  have han_v : ∀ u v, Ω.getAnon? u = some v → v.hasAnySymB = false := fun u v hu =>
    Bool.eq_false_iff.mpr (han (u, v) ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu))
  have habs_e : ∀ B ∈ Ω.abs, ∀ e ∈ B.entries,
      (∀ σ τ R, e ≠ .projBorrows σ τ R) ∧
      (∀ ℓ v, e = .borrowMut ℓ v → v.hasAnySymB = false) ∧
      (∀ ℓ sn, e = .loanShr ℓ sn → sn.hasAnySymB = false) ∧
      (∀ σ, e.containsSymB σ = false) := by
    intro B hB e he
    have hf := List.any_eq_false.mp (Bool.eq_false_iff.mp fun ht => habs B hB ht) e he
    cases e with
    | projBorrows σ τ R => simp at hf
    | borrowMut ℓ v =>
      have hv : v.hasAnySymB = false := Bool.eq_false_iff.mpr hf
      exact ⟨fun _ _ _ h => by cases h, fun _ _ heq => by cases heq; exact hv,
        fun _ _ h => by cases h, fun σ => by simpa [AbsProjEntry.containsSymB] using (sds_hasAnySymB_false_facts ∅ v hv).1 σ⟩
    | loanShr ℓ sn =>
      have hsn : sn.hasAnySymB = false := Bool.eq_false_iff.mpr hf
      exact ⟨fun _ _ _ h => by cases h, fun _ _ h => by cases h,
        fun _ _ heq => by cases heq; exact hsn, fun σ => by simpa [AbsProjEntry.containsSymB] using (sds_hasAnySymB_false_facts ∅ sn hsn).1 σ⟩
    | _ => exact ⟨fun _ _ _ h => by cases h, fun _ _ h => by cases h, fun _ _ h => by cases h, fun _ => rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro σ (⟨x, v, hx, hcv⟩ | ⟨u, v, hu, hcv⟩ | ⟨B, hB, hb⟩)
    · rw [(sds_hasAnySymB_false_facts ∅ v (hloc_v x v hx)).1 σ] at hcv; cases hcv
    · rw [(sds_hasAnySymB_false_facts ∅ v (han_v u v hu)).1 σ] at hcv; cases hcv
    · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hb
      rw [(habs_e B hB e he).2.2.2 σ] at hce; cases hce
  · intro x v hx owns₀ Γ_symB L₀ ℓ_p
    exact (sds_hasAnySymB_false_facts Γ_symB v (hloc_v x v hx)).2 owns₀ L₀ ℓ_p
  · intro u v hu owns₀ Γ_symB L₀ ℓ_p
    exact (sds_hasAnySymB_false_facts Γ_symB v (han_v u v hu)).2 owns₀ L₀ ℓ_p
  · intro B hB
    refine ⟨fun e he => ⟨(habs_e B hB e he).1, (habs_e B hB e he).2.2.2⟩, fun krate Γ_symB L₀ ℓ_p => ?_,
        fun owns₀ Γ_symB L₀ fs ℓ_p => ?_⟩
    · unfold absProjBorrowsShrFracSum; refine sm_rat_sum_eq_zero _ _ fun e he => ?_
      cases e with
      | projBorrows σ τ R => exact absurd rfl ((habs_e B hB (.projBorrows σ τ R) he).1 σ τ R)
      | _ => rfl
    · unfold absEntriesSymBShrFracSum; refine sm_rat_sum_eq_zero _ _ fun p hp => ?_
      have he := (List.of_mem_zip hp).1
      cases hp1 : p.1 with
      | borrowMut ℓ v =>
        cases p.2 <;> try rfl
        cases v with | ignored _ => rfl | _ =>
          exact (sds_hasAnySymB_false_facts Γ_symB _ ((habs_e B hB p.1 he).2.1 ℓ _ hp1)).2 owns₀ L₀ ℓ_p
      | loanShr ℓ sn =>
        cases p.2 <;> try rfl
        dsimp only [absEntrySymBShrFracVal]; split
        · rfl
        · exact (sds_hasAnySymB_false_facts Γ_symB sn ((habs_e B hB p.1 he).2.2.1 ℓ sn hp1)).2 owns₀ L₀ ℓ_p
      | _ => cases p.2 <;> rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sds_hasSymBOrProjBorrows_false_updateAbsEntries {Ω : SymState} {A : RegionAbs}
    {pre suf : List AbsProjEntry} {e_mid : AbsProjEntry}
    (hA : Ω.findAbs? A.id = some A) (hua : Ω.AllUniqueAbs)
    (hes : A.entries = pre ++ [e_mid] ++ suf)
    (hno : Ω.hasSymBOrProjBorrows = false) :
    (Ω.updateAbsEntries A.id (pre ++ suf)).hasSymBOrProjBorrows = false := by
  have hfacts := sds_hasSymBOrProjBorrows_false_facts hno
  have hsub_ent : ∀ e ∈ pre ++ suf, e ∈ A.entries := fun e he => by
    rw [hes]; exact (List.mem_append.mp he).elim (fun a => List.mem_append_left _ (List.mem_append_left _ a)) (fun b => List.mem_append_right _ b)
  simp only [SymState.hasSymBOrProjBorrows, Bool.or_eq_false_iff, List.any_eq_false] at hno ⊢
  refine ⟨⟨hno.1.1, hno.1.2⟩, fun B hB => ?_⟩
  simp only [SymState.updateAbsEntries, List.mem_map] at hB
  rcases hB with ⟨C, hC, rfl⟩
  by_cases hid : C.id = A.id
  · have hCA := hua.eq_of_findAbs? hA hC hid; subst hCA
    simp only [beq_self_eq_true, ↓reduceIte, List.any_eq_false]
    intro e he ht
    exact absurd ht (hno.2 C hC ▸ List.any_eq_false.mp (Bool.eq_false_iff.mp fun hz => hno.2 C hC hz) e (hsub_ent e he))
  · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte]
    exact hno.2 C hC

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sds_SymBShrReachableShadowed_of_hasSymB_false_nil
    (krate : Crate) (ownsSnap : LLBC.Loan → Bool) {Ω : SymState}
    (Γ_symB : SymBValEnv) (F_abs : AbsId → List AbsEntryFrac) (ℓ_r ℓ_p : LLBC.Loan)
    (hno : Ω.hasSymBOrProjBorrows = false) :
    SymBShrReachableShadowed krate ownsSnap Ω Γ_symB id F_abs ℓ_r ℓ_p [] := by
  have hf := sds_hasSymBOrProjBorrows_false_facts hno
  refine ⟨fun x v hx => Or.inl (hf.2.1 x v hx ownsSnap Γ_symB id ℓ_p),
    fun u v hu => Or.inl (hf.2.2.1 u v hu ownsSnap Γ_symB id ℓ_p),
    fun B hB => Or.inl (by
      rw [(hf.2.2.2 B hB).2.1 krate Γ_symB id ℓ_p, (hf.2.2.2 B hB).2.2 ownsSnap Γ_symB id (F_abs B.id) ℓ_p, Rat.add_zero]),
    Or.inl (by simp [complSymsShrFracSum])⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sds_isShrDropVal_facts :
    ∀ v : SymVal, v.isShrDropVal = true →
      (∀ ℓ', v.containsLoanShr ℓ' = false) ∧
      (∀ ℓ', v.containsBorrowRes ℓ' = false) ∧
      (∀ owns₀ L₀ F ℓ_p, valResFracSum owns₀ L₀ F ℓ_p v = 0) ∧
      (∀ ℓ_r owns₀ F, 0 < valShrFracSum owns₀ id F ℓ_r v → ℓ_r ∈ shrBorrowsInVal v) := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
  | bot _ | ignored _ | sym _ _ | borrowFake _ =>
    intro _; exact ⟨fun _ => by simp [SymVal.containsLoanShr], fun _ => by simp [SymVal.containsBorrowRes],
      fun _ _ _ _ => by rw [valResFracSum.eq_def], fun _ _ _ hp => by rw [valShrFracSum.eq_def] at hp; exact absurd hp (by decide)⟩
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowRes _ _ | symB _ _ =>
    intro h; simp [SymVal.isShrDropVal] at h
  | borrowShr ℓ₀ _ =>
    intro _; refine ⟨fun _ => by simp [SymVal.containsLoanShr], fun _ => by simp [SymVal.containsBorrowRes],
      fun _ _ _ _ => by rw [valResFracSum.eq_def], fun ℓ_r _ F hp => ?_⟩
    rw [valShrFracSum.eq_def] at hp; dsimp only at hp
    split at hp
    · rename_i hc; simp only [id, beq_iff_eq] at hc; subst hc; simp [shrBorrowsInVal]
    · exact absurd hp (by decide)
  | box inner ih =>
    intro h; have ih' := ih (by simpa [SymVal.isShrDropVal] using h)
    refine ⟨fun ℓ' => by simpa [SymVal.containsLoanShr] using ih'.1 ℓ',
      fun ℓ' => by simpa [SymVal.containsBorrowRes] using ih'.2.1 ℓ',
      fun owns₀ L₀ F ℓ_p => by rw [valResFracSum.eq_def]; exact ih'.2.2.1 owns₀ L₀ F.atInner ℓ_p,
      fun ℓ_r owns₀ F hp => by rw [valShrFracSum.eq_def] at hp; simpa [shrBorrowsInVal] using ih'.2.2.2 ℓ_r owns₀ F.atInner hp⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h
    simp only [SymVal.isShrDropVal, List.all_eq_true, List.mem_attach, true_implies] at h
    have hm : ∀ f ∈ fs, f.isShrDropVal = true := fun f hf => h ⟨f, hf⟩
    refine ⟨fun ℓ' => by
        simp only [SymVal.containsLoanShr, List.any_eq_false, List.mem_attach, true_implies]
        intro ⟨f, hf⟩; simp [(ih f hf (hm f hf)).1 ℓ'],
      fun ℓ' => by
        simp only [SymVal.containsBorrowRes, List.any_eq_false, List.mem_attach, true_implies]
        intro ⟨f, hf⟩; simp [(ih f hf (hm f hf)).2.1 ℓ'],
      fun owns₀ L₀ F ℓ_p => by
        rw [valResFracSum.eq_def]; dsimp only
        clear h; suffices ∀ (k : Nat) (gs : List SymVal),
            (∀ g ∈ gs, ∀ F', valResFracSum owns₀ L₀ F' ℓ_p g = 0) → valResFracSumList owns₀ L₀ F ℓ_p k gs = 0 from
          this 0 fs fun g hg F' => (ih g hg (hm g hg)).2.2.1 owns₀ L₀ F' ℓ_p
        intro k gs hg; induction gs generalizing k with
        | nil => rw [valResFracSumList.eq_def]
        | cons g gs ihg => rw [valResFracSumList.eq_def]; rw [hg g (.head _) (F.atIdx k), ihg (k + 1) (fun z hz => hg z (.tail _ hz)), Rat.add_zero],
      fun ℓ_r owns₀ F hp => by
        rw [valShrFracSum.eq_def] at hp; dsimp only at hp
        have hfl : ∀ (k : Nat) (gs : List SymVal),
            (∀ g ∈ gs, ∀ F', 0 < valShrFracSum owns₀ id F' ℓ_r g → ℓ_r ∈ shrBorrowsInVal g) →
            0 < valShrFracSumList owns₀ id F ℓ_r k gs → ℓ_r ∈ gs.flatMap shrBorrowsInVal := by
          intro k gs hih hlp; induction gs generalizing k with
          | nil => rw [valShrFracSumList.eq_def] at hlp; exact absurd hlp (by decide)
          | cons g gs ihg =>
            rw [valShrFracSumList.eq_def] at hlp
            have ha := valShrFracSum_nonneg owns₀ id ℓ_r (F.atIdx k) g
            have hb := valShrFracSumList_nonneg owns₀ id ℓ_r F (k + 1) gs
            rw [List.flatMap_cons, List.mem_append]
            by_cases hga : 0 < valShrFracSum owns₀ id (F.atIdx k) ℓ_r g
            · exact Or.inl (hih g (.head _) _ hga)
            · exact Or.inr (ihg (k + 1) (fun z hz => hih z (.tail _ hz)) (by grind))
        first
        | (simp only [shrBorrowsInVal, sds_map_attach_shrBorrowsInVal]; exact hfl 0 fs (fun g hg F' => (ih g hg (hm g hg)).2.2.2 ℓ_r owns₀ F') hp)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sds_rat_sum_map_add₀ {α : Type _} (f g : α → Rat) :
    ∀ xs : List α, (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.sum_cons, sds_rat_sum_map_add₀ f g xs]; grind

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sds_nodup_fst_eq {α β : Type _} :
    ∀ {xs : List (α × β)}, (xs.map Prod.fst).Nodup → ∀ {p q : α × β}, p ∈ xs → q ∈ xs → p.1 = q.1 → p = q
  | [], _, _, _, hp, _, _ => by cases hp
  | _ :: xs, hnd, _, _, hp, hq, hf => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | h1 <;> rcases List.mem_cons.mp hq with rfl | h2
    · rfl
    · exact absurd (hf ▸ List.mem_map_of_mem h2) hnd.1
    · exact absurd (hf.symm ▸ List.mem_map_of_mem h1) hnd.1
    · exact sds_nodup_fst_eq hnd.2 h1 h2 hf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sds_valShrFracSumList_filter_eq_L (owns₀ : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) (xs : List LLBC.Loan) (hnd : xs.Nodup) :
    ∀ (F : BorShrFracMap) (k : Nat) (vs : List SymVal),
      (∀ v ∈ vs, ∀ F', (∀ ℓ_r, 0 < valShrFracSum owns₀ id F' ℓ_r v → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
        (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then valShrFracSum owns₀ id F' ℓ_r v else 0).sum =
          valShrFracSum owns₀ L F' ℓ_p v) →
      (∀ ℓ_r, 0 < valShrFracSumList owns₀ id F ℓ_r k vs → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
      (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then valShrFracSumList owns₀ id F ℓ_r k vs else 0).sum =
        valShrFracSumList owns₀ L F ℓ_p k vs
  | F, k, [], _, _ => by
    rw [valShrFracSumList.eq_def]
    exact sm_rat_sum_eq_zero xs _ fun _ _ => by split; { rw [valShrFracSumList.eq_def] }; { rfl }
  | F, k, v :: vs, hrec, hcov => by
    rw [valShrFracSumList.eq_def]
    have ha : ∀ ℓ_r, 0 ≤ valShrFracSum owns₀ id (F.atIdx k) ℓ_r v := fun ℓ_r =>
      valShrFracSum_nonneg owns₀ id ℓ_r (F.atIdx k) v
    have hb : ∀ ℓ_r, 0 ≤ valShrFracSumList owns₀ id F ℓ_r (k + 1) vs := fun ℓ_r =>
      valShrFracSumList_nonneg owns₀ id ℓ_r F (k + 1) vs
    have h1 := hrec v (.head _) (F.atIdx k) fun ℓ_r hp hL =>
      hcov ℓ_r (by rw [valShrFracSumList.eq_def]; have := hb ℓ_r; grind) hL
    have h2 := sds_valShrFracSumList_filter_eq_L owns₀ L ℓ_p xs hnd F (k + 1) vs
      (fun z hz => hrec z (.tail _ hz)) fun ℓ_r hp hL =>
        hcov ℓ_r (by rw [valShrFracSumList.eq_def]; have := ha ℓ_r; grind) hL
    have hadd : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then valShrFracSumList owns₀ id F ℓ_r k (v :: vs) else 0) =
        (xs.map fun ℓ_r =>
          (if L ℓ_r == ℓ_p then valShrFracSum owns₀ id (F.atIdx k) ℓ_r v else 0) +
          (if L ℓ_r == ℓ_p then valShrFracSumList owns₀ id F ℓ_r (k + 1) vs else 0)) := by
      refine List.map_congr_left fun ℓ_r _ => ?_
      by_cases hL : L ℓ_r = ℓ_p <;> simp [hL, valShrFracSumList.eq_def]
    rw [hadd, sds_rat_sum_map_add₀, h1, h2]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sds_valShrFracSum_isShrDropVal_filter_eq_L (owns₀ : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) (xs : List LLBC.Loan) (hnd : xs.Nodup) :
    ∀ (F : BorShrFracMap) (v : SymVal),
      v.isShrDropVal = true →
      (∀ ℓ_r, 0 < valShrFracSum owns₀ id F ℓ_r v → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
      (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then valShrFracSum owns₀ id F ℓ_r v else 0).sum =
        valShrFracSum owns₀ L F ℓ_p v := by
  intro F v hv hcov; induction v using SymVal.ind generalizing F with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | ignored _ | sym _ _ | borrowFake _ =>
    rw [valShrFracSum.eq_def]
    exact sm_rat_sum_eq_zero xs _ fun _ _ => by split; { rw [valShrFracSum.eq_def] }; { rfl }
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowRes _ _ | symB _ _ =>
    simp [SymVal.isShrDropVal] at hv
  | borrowShr ℓ₀ _ =>
    rw [valShrFracSum.eq_def]; dsimp only
    by_cases hL : L ℓ₀ = ℓ_p
    · have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then valShrFracSum owns₀ id F ℓ_r (.borrowShr ℓ₀ _) else 0) =
          xs.map fun ℓ_r => if ℓ_r == ℓ₀ then optQpVal (F.get? [] ℓ₀) else 0 := by
        refine List.map_congr_left fun ℓ_r _ => ?_
        rw [valShrFracSum.eq_def]; dsimp only
        by_cases h1 : ℓ_r = ℓ₀
        · subst h1; simp [hL]
        · simp [beq_false_of_ne h1]; split <;> rfl
      rw [heq]; simp only [hL, beq_self_eq_true, ↓reduceIte]
      by_cases hpos : 0 < optQpVal (F.get? [] ℓ₀)
      · have hm : ℓ₀ ∈ xs := hcov ℓ₀ (by rw [valShrFracSum.eq_def]; simp [hpos]) hL
        suffices haux : ∀ ys : List LLBC.Loan, ys.Nodup → ℓ₀ ∈ ys →
            (ys.map fun ℓ_r => if ℓ_r == ℓ₀ then optQpVal (F.get? [] ℓ₀) else 0).sum = optQpVal (F.get? [] ℓ₀) from
          haux xs hnd hm
        intro ys hnd_y hm_y
        induction ys with | nil => cases hm_y | cons x ys ih =>
          rw [List.nodup_cons] at hnd_y; simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hm_y with rfl | htl
          · rw [sm_rat_sum_eq_zero ys _ fun y hy => by simp [beq_false_of_ne (fun h => hnd_y.1 (h ▸ hy))]]; simp
          · simp [beq_false_of_ne (fun h => hnd_y.1 (h ▸ htl)), ih hnd_y.2 htl]
      · have hz : optQpVal (F.get? [] ℓ₀) = 0 := by cases hq : F.get? [] ℓ₀ with | none => rfl | some q => exfalso; exact hpos q.2
        rw [hz]; exact sm_rat_sum_eq_zero xs _ fun _ _ => by split <;> rfl
    · simp only [beq_false_of_ne hL, Bool.false_eq_true, ↓reduceIte]
      exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by
        rw [valShrFracSum.eq_def]; dsimp only
        by_cases h1 : ℓ_r = ℓ₀
        · subst h1; simp [beq_false_of_ne hL]
        · simp [beq_false_of_ne h1]; split <;> rfl
  | box inner ih =>
    rw [valShrFracSum.eq_def]
    have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then valShrFracSum owns₀ id F ℓ_r (.box inner) else 0) =
        (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then valShrFracSum owns₀ id F.atInner ℓ_r inner else 0) :=
      List.map_congr_left fun ℓ_r _ => by split; { rw [valShrFracSum.eq_def] }; { rfl }
    rw [heq]; exact ih (by simpa [SymVal.isShrDropVal] using hv) F.atInner
      fun ℓ_r hp hL => hcov ℓ_r (by rw [valShrFracSum.eq_def]; exact hp) hL
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.isShrDropVal, List.all_eq_true, List.mem_attach, true_implies] at hv
    have hm : ∀ f ∈ fs, f.isShrDropVal = true := fun f hf => hv ⟨f, hf⟩
    rw [valShrFracSum.eq_def]
    have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then valShrFracSum owns₀ id F ℓ_r _ else 0) =
        (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then valShrFracSumList owns₀ id F ℓ_r 0 fs else 0) :=
      List.map_congr_left fun ℓ_r _ => by split; { rw [valShrFracSum.eq_def] }; { rfl }
    rw [heq]; exact sds_valShrFracSumList_filter_eq_L owns₀ L ℓ_p xs hnd F 0 fs
      (fun g hg F' hc => ih g hg (hm g hg) F' hc)
      (fun ℓ_r hp hL => hcov ℓ_r (by rw [valShrFracSum.eq_def]; exact hp) hL)

/-! ## Section 2: Root-Indexed `isShrDropVal` / `ComplSymsTokBag` Extraction & `CallShrWandsBag` Drop -/

theorem sm_ownValLoanFrac_isShrDropVal_extract_by_root
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓs : List LLBC.Loan) (hnd : ℓs.Nodup) (owns₀ : LLBC.Loan → Bool) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
      v.isShrDropVal = true →
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
        ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (valShrFracSum owns₀ id F ℓ_r v)) := by
  have hlist :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal) (F : BorShrFracMap),
        (∀ f ∈ fs, f.isShrDropVal = true) →
        (∀ f ∈ fs, ∀ F' τ' v', f.isShrDropVal = true →
          OwnValLoanFrac env L Γ Γ_symB S γt F' f τ' v' ⊢@{IProp GF}
            ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (valShrFracSum owns₀ id F' ℓ_r f))) →
        OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊢@{IProp GF}
          ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (valShrFracSumList owns₀ id F ℓ_r k fs)) := by
    intro k fs; induction fs generalizing k with
    | nil =>
      intro τs vs F _ _; cases τs <;> cases vs <;>
        (try (exact (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] _ _ (by simp)).1.trans
          (by iintro %hf; cases hf)))
      exact (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F k).1.trans
        (sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [valShrFracSumList.eq_def])
    | cons f fs ih =>
      intro τs vs F hm hrec
      cases τs with
      | nil =>
        exact (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs) [] vs (by simp)).1.trans
          (by iintro %hf; cases hf)
      | cons t ts =>
        cases vs with
        | nil =>
          exact (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs) (t :: ts) [] (by simp)).1.trans
            (by iintro %hf; cases hf)
        | cons v vs =>
          refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs t ts v vs).1.trans ?_
          iintro ⟨Hh, Ht⟩
          ihave Hh' := hrec f (.head _) (F.atIdx k) t v (hm f (.head _)) $$ Hh
          ihave Ht' := ih (k + 1) ts vs F (fun g hg => hm g (.tail _ hg)) (fun g hg => hrec g (.tail _ hg)) $$ Ht
          have heq_l := sm_optPinToks_congr_fn L S γt ℓs
            (fun ℓ_r => valShrFracSum owns₀ id (F.atIdx k) ℓ_r f + valShrFracSumList owns₀ id F ℓ_r (k + 1) fs)
            (fun ℓ_r => valShrFracSumList owns₀ id F ℓ_r k (f :: fs))
            (fun ℓ_r => by conv => rhs; rw [valShrFracSumList.eq_def])
          rw [← heq_l]
          iapply (sm_optPinToks_add L S γt _ _
            (fun ℓ_r => valShrFracSum_nonneg owns₀ id ℓ_r (F.atIdx k) f)
            (fun ℓ_r => valShrFracSumList_nonneg owns₀ id ℓ_r F (k + 1) fs) ℓs)
          iframe Hh' Ht'
  intro F v; induction v using SymVal.ind generalizing F with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | ignored _ | sym _ _ | borrowFake _ =>
    intro τ v_llbc _; iintro _
    iapply (sm_optPinToks_empty L S γt _ ℓs fun _ _ => by rw [valShrFracSum.eq_def]); itrivial
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowRes _ _ | symB _ _ =>
    intro _ _ hv; simp [SymVal.isShrDropVal] at hv
  | borrowShr ℓ tb =>
    intro τ v_llbc _
    have hnot : ∀ t ℓ' σ snap, SymVal.borrowShr ℓ tb ≠ .bot t ∧ SymVal.borrowShr ℓ tb ≠ .loanMut ℓ' t ∧
        SymVal.borrowShr ℓ tb ≠ .ignored t ∧ SymVal.borrowShr ℓ tb ≠ .sym σ t ∧
        SymVal.borrowShr ℓ tb ≠ .symB σ t ∧ SymVal.borrowShr ℓ tb ≠ .loanShr ℓ' snap :=
      fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowShr ℓ tb) v_llbc hnot τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | ref ρ innerTy k =>
      cases k with
      | Mut => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | Shared =>
        cases hp : S.get? (L ℓ) with
        | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hp]; iintro %hf; cases hf
        | some pin =>
          refine (OwnValLoanFrac_borrowShr_tokOf env L Γ Γ_symB S γt F ℓ tb ρ innerTy v_llbc hp).trans ?_
          iintro ⟨%ℓ_w, %q, %⟨_, hq⟩, Htok⟩
          have heq_l := sm_optPinToks_congr_fn L S γt ℓs
            (fun ℓ_r => if ℓ == ℓ_r then q.val else 0)
            (fun ℓ_r => valShrFracSum owns₀ id F ℓ_r (.borrowShr ℓ tb))
            (fun ℓ_r => by conv => rhs; rw [valShrFracSum.eq_def]; simp [hq])
          rw [← heq_l]; iapply (sm_optPinToks_extract_single L S γt ℓ pin q hp ℓs hnd); iexact Htok
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | box inner ih =>
    intro τ v_llbc hv
    have hv' : inner.isShrDropVal = true := by simpa [SymVal.isShrDropVal] using hv
    have hnot : ∀ t ℓ' σ snap, SymVal.box inner ≠ .bot t ∧ SymVal.box inner ≠ .loanMut ℓ' t ∧
        SymVal.box inner ≠ .ignored t ∧ SymVal.box inner ≠ .sym σ t ∧
        SymVal.box inner ≠ .symB σ t ∧ SymVal.box inner ≠ .loanShr ℓ' snap :=
      fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box inner) v_llbc hnot τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | box innerTy =>
      cases v_llbc with
      | box p_heap inner_v =>
        have heq_l := sm_optPinToks_congr_fn L S γt ℓs
          (fun ℓ_r => valShrFracSum owns₀ id F.atInner ℓ_r inner)
          (fun ℓ_r => valShrFracSum owns₀ id F ℓ_r (.box inner))
          (fun ℓ_r => by conv => rhs; rw [valShrFracSum.eq_def])
        rw [← heq_l]
        exact (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).1.trans
          (ih F.atInner innerTy inner_v hv')
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | tuple fs ih =>
    intro τ v_llbc hv
    simp only [SymVal.isShrDropVal, List.all_eq_true, List.mem_attach, true_implies] at hv
    have hm : ∀ f ∈ fs, f.isShrDropVal = true := fun f hf => hv ⟨f, hf⟩
    have hnot : ∀ t ℓ' σ snap, SymVal.tuple fs ≠ .bot t ∧ SymVal.tuple fs ≠ .loanMut ℓ' t ∧
        SymVal.tuple fs ≠ .ignored t ∧ SymVal.tuple fs ≠ .sym σ t ∧
        SymVal.tuple fs ≠ .symB σ t ∧ SymVal.tuple fs ≠ .loanShr ℓ' snap :=
      fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
    have heq_l := sm_optPinToks_congr_fn L S γt ℓs
      (fun ℓ_r => valShrFracSumList owns₀ id F ℓ_r 0 fs)
      (fun ℓ_r => valShrFracSum owns₀ id F ℓ_r (.tuple fs))
      (fun ℓ_r => by conv => rhs; rw [valShrFracSum.eq_def])
    rw [← heq_l]
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.tuple fs) v_llbc hnot τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | tuple τs =>
      cases v_llbc with
      | tuple vs =>
        refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).1.trans ?_
        iintro ⟨_, Hl⟩; iapply (hlist 0 fs τs vs F hm ih); iexact Hl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | adt id rs ts cs trs =>
      cases v_llbc with
      | tuple vs =>
        cases hst : structFieldSymTys? env.krate id rs ts cs trs with
        | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hst]; iintro %hf; cases hf
        | some fTys =>
          refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).1.trans ?_
          iintro ⟨_, Hl⟩; iapply (hlist 0 fs fTys vs F hm ih); iexact Hl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | variant tyId vid disc fs ih =>
    intro τ v_llbc hv
    simp only [SymVal.isShrDropVal, List.all_eq_true, List.mem_attach, true_implies] at hv
    have hm : ∀ f ∈ fs, f.isShrDropVal = true := fun f hf => hv ⟨f, hf⟩
    have hnot : ∀ t ℓ' σ snap, SymVal.variant tyId vid disc fs ≠ .bot t ∧
        SymVal.variant tyId vid disc fs ≠ .loanMut ℓ' t ∧ SymVal.variant tyId vid disc fs ≠ .ignored t ∧
        SymVal.variant tyId vid disc fs ≠ .sym σ t ∧ SymVal.variant tyId vid disc fs ≠ .symB σ t ∧
        SymVal.variant tyId vid disc fs ≠ .loanShr ℓ' snap :=
      fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
    have heq_l := sm_optPinToks_congr_fn L S γt ℓs
      (fun ℓ_r => valShrFracSumList owns₀ id F ℓ_r 0 fs)
      (fun ℓ_r => valShrFracSum owns₀ id F ℓ_r (.variant tyId vid disc fs))
      (fun ℓ_r => by conv => rhs; rw [valShrFracSum.eq_def])
    rw [← heq_l]
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.variant tyId vid disc fs) v_llbc hnot τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | adt tyId' rs ts cs trs =>
      cases v_llbc with
      | variant d' vs =>
        by_cases h1 : tyId = tyId'
        · by_cases h2 : disc = d'
          · subst h1 h2
            cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
            | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; cases hf
            | some vTys =>
              refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs hen).1.trans ?_
              iintro ⟨_, Hl⟩; iapply (hlist 0 fs vTys vs F hm ih); iexact Hl
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h2]; iintro %hf; cases hf
        · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h1]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | array elemTy es ih =>
    intro τ v_llbc hv
    simp only [SymVal.isShrDropVal, List.all_eq_true, List.mem_attach, true_implies] at hv
    have hm : ∀ f ∈ es, f.isShrDropVal = true := fun f hf => hv ⟨f, hf⟩
    have hnot : ∀ t ℓ' σ snap, SymVal.array elemTy es ≠ .bot t ∧ SymVal.array elemTy es ≠ .loanMut ℓ' t ∧
        SymVal.array elemTy es ≠ .ignored t ∧ SymVal.array elemTy es ≠ .sym σ t ∧
        SymVal.array elemTy es ≠ .symB σ t ∧ SymVal.array elemTy es ≠ .loanShr ℓ' snap :=
      fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
    have heq_l := sm_optPinToks_congr_fn L S γt ℓs
      (fun ℓ_r => valShrFracSumList owns₀ id F ℓ_r 0 es)
      (fun ℓ_r => valShrFracSum owns₀ id F ℓ_r (.array elemTy es))
      (fun ℓ_r => by conv => rhs; rw [valShrFracSum.eq_def])
    rw [← heq_l]
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.array elemTy es) v_llbc hnot τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | array elemTy' len =>
      cases v_llbc with
      | array vs =>
        refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).1.trans ?_
        iintro ⟨_, Hl⟩; iapply (hlist 0 es (List.replicate es.length elemTy') vs F hm ih); iexact Hl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | slice elemTy es ih =>
    intro τ v_llbc hv
    simp only [SymVal.isShrDropVal, List.all_eq_true, List.mem_attach, true_implies] at hv
    have hm : ∀ f ∈ es, f.isShrDropVal = true := fun f hf => hv ⟨f, hf⟩
    have hnot : ∀ t ℓ' σ snap, SymVal.slice elemTy es ≠ .bot t ∧ SymVal.slice elemTy es ≠ .loanMut ℓ' t ∧
        SymVal.slice elemTy es ≠ .ignored t ∧ SymVal.slice elemTy es ≠ .sym σ t ∧
        SymVal.slice elemTy es ≠ .symB σ t ∧ SymVal.slice elemTy es ≠ .loanShr ℓ' snap :=
      fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
    have heq_l := sm_optPinToks_congr_fn L S γt ℓs
      (fun ℓ_r => valShrFracSumList owns₀ id F ℓ_r 0 es)
      (fun ℓ_r => valShrFracSum owns₀ id F ℓ_r (.slice elemTy es))
      (fun ℓ_r => by conv => rhs; rw [valShrFracSum.eq_def])
    rw [← heq_l]
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.slice elemTy es) v_llbc hnot τ).1.trans ?_
    cases hs : ovsStripPatterns τ with
    | slice elemTy' =>
      cases v_llbc with
      | slice vs =>
        refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).1.trans ?_
        iintro ⟨_, Hl⟩; iapply (hlist 0 es (List.replicate es.length elemTy') vs F hm ih); iexact Hl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | array elemTy' len =>
      cases v_llbc with
      | array vs =>
        refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).1.trans ?_
        iintro ⟨_, Hl⟩; iapply (hlist 0 es (List.replicate es.length elemTy') vs F hm ih); iexact Hl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

theorem sm_complSymsTokBag_extract_by_root (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (ℓs : List LLBC.Loan) (hnd : ℓs.Nodup) :
    ∀ complSyms : List SymId,
      ComplSymsTokBag krate L Γ_symB S γt complSyms ⊢@{IProp GF}
        ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (complSymsShrFracSum krate Γ_symB id ℓ_r complSyms))
  | [] =>
    (ComplSymsTokBag_nil krate L Γ_symB S γt).1.trans
      (sm_optPinToks_empty L S γt _ ℓs fun _ _ => rfl)
  | σ :: rest => by
    refine (ComplSymsTokBag_cons krate L Γ_symB S γt σ rest).1.trans ?_
    iintro ⟨Hhd, Htl⟩
    ihave Htl' := sm_complSymsTokBag_extract_by_root krate L Γ_symB S γt ℓs hnd rest $$ Htl
    let hdFn : LLBC.Loan → Rat := fun ℓ_r => match Γ_symB.get? σ with
      | some e => typedValShrFracSum krate id [.erased] e.fracMap ℓ_r e.valSym e.origTy +
          symBInnerFracSum krate id [.erased] ℓ_r e
      | none => 0
    have hhd_nn : ∀ ℓ_r, 0 ≤ hdFn ℓ_r := fun ℓ_r => by
      dsimp only [hdFn]; cases Γ_symB.get? σ with
      | none => exact Rat.le_refl
      | some e => exact Rat.add_nonneg (typedValShrFracSum_nonneg ..) (symBInnerFracSum_nonneg ..)
    have htl_nn : ∀ ℓ_r, 0 ≤ complSymsShrFracSum krate Γ_symB id ℓ_r rest := fun ℓ_r =>
      sm_rat_sum_nonneg_loc rest _ fun s _ => by cases Γ_symB.get? s with
        | none => exact Rat.le_refl | some e => exact Rat.add_nonneg (typedValShrFracSum_nonneg ..) (symBInnerFracSum_nonneg ..)
    ihave Hhd' : ([∗list] ℓ_r ∈ ℓs, smOptPinTokByRoot L S γt ℓ_r (hdFn ℓ_r)) $$ [Hhd]
    · dsimp only [hdFn]; irevert Hhd; unfold ComplSymTokEntry
      cases hg : Γ_symB.get? σ with
      | none => iintro _; iapply (sm_optPinToks_empty L S γt _ ℓs fun _ _ => rfl); itrivial
      | some e =>
        iintro ⟨H1, H2⟩
        ihave H1' := sm_typedValShrTokBag_extract_by_root krate L S γt [.erased] ℓs hnd e.fracMap e.valSym e.origTy $$ H1
        ihave H2' := sm_symBInnerTokBag_extract_by_root krate L S γt [.erased] ℓs hnd e $$ H2
        iapply (sm_optPinToks_add L S γt _ _
          (fun ℓ_r => typedValShrFracSum_nonneg krate id [.erased] ℓ_r e.valSym e.fracMap e.origTy)
          (fun ℓ_r => symBInnerFracSum_nonneg krate id [.erased] ℓ_r e) ℓs)
        iframe H1' H2'
    have heq_l := sm_optPinToks_congr_fn L S γt ℓs
      (fun ℓ_r => hdFn ℓ_r + complSymsShrFracSum krate Γ_symB id ℓ_r rest)
      (fun ℓ_r => complSymsShrFracSum krate Γ_symB id ℓ_r (σ :: rest))
      (fun ℓ_r => by dsimp only [hdFn, complSymsShrFracSum]; simp)
    rw [← heq_l]
    iapply (sm_optPinToks_add L S γt _ _ hhd_nn htl_nn ℓs); iframe Hhd' Htl'

noncomputable def sm_callShrWandsBag_dropAbsEntry
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (k : Nat) :
    CallShrWandsBag T GF Eff pc S L γt :=
  { bag with
    wands := bag.wands.map fun w =>
      { w with
        parkedIn := w.parkedIn.map fun p =>
          if !p.isCancelled && (p.aid == aid) && (k < p.idx) then { p with idx := p.idx - 1 } else p
        hinTokens := by
          have hmap : (w.parkedIn.map fun p =>
              if !p.isCancelled && (p.aid == aid) && (k < p.idx) then { p with idx := p.idx - 1 } else p).map
                (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _
            dsimp only [Function.comp_def]; split <;> rfl
          rw [hmap]; exact w.hinTokens } }

theorem sm_callShrWandsBag_dropAbsEntry_inv
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (k : Nat) :
    (sm_callShrWandsBag_dropAbsEntry bag aid k).inv ⊣⊢@{IProp GF} bag.inv := by
  unfold CallShrWandsBag.inv sm_callShrWandsBag_dropAbsEntry; dsimp only
  refine BI.sep_congr ?_ .rfl
  rw [BigSepL.bigSepL_map]
  exact ⟨BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl), BigSepL.bigSepL_mono (fun {_} {_} _ => .rfl)⟩

theorem sm_callShrWandsBag_dropAbsEntry_cancelled
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (k : Nat) (ℓ_r : LLBC.Loan) :
    (sm_callShrWandsBag_dropAbsEntry bag aid k).cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r := by
  unfold CallShrWandsBag.cancelledFracSym sm_callShrWandsBag_dropAbsEntry; dsimp only
  congr 1; induction bag.wands with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
    rw [List.map_map]; apply List.map_congr_left; intro p _
    dsimp only [Function.comp_def]; split <;> rfl

private theorem sds_wandListWf_drop_base
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal}
    {pre suf : List AbsProjEntry}
    (hA : Ω.findAbs? aid = some A) (hua : Ω.AllUniqueAbs)
    (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    {relays relays' : List (CallRelayLedgerEntry T GF Eff pc S L γt)}
    (hrel_sub : ∀ r ∈ relays, r ∈ relays') :
    let Ω' := Ω.updateAbsEntries aid (pre ++ suf)
    let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
      if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx - 1 } else p
    let trW : CallShrRegionWand T GF Eff pc S L γt → CallShrRegionWand T GF Eff pc S L γt := fun w =>
      { w with
        parkedIn := w.parkedIn.map trP
        hinTokens := by
          have hmap : (w.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def, trP]; split <;> rfl
          rw [hmap]; exact w.hinTokens }
    ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)),
      CallShrWandsBag.WandListWf Ω ws relays →
      (∀ w ∈ ws, ∀ p ∈ w.parkedIn, p.isCancelled = true → p.ℓ_in = ℓ → ∃ r ∈ relays', r.ℓ_root = ℓ) →
      (∀ w ∈ ws, ∀ p ∈ w.retLoans, p ∉ w.retCollected → p.1 = ℓ →
        ∃ r ∈ relays', r.ℓ_root = p.1 ∧ r.q_tot = p.2) →
      CallShrWandsBag.WandListWf Ω' (ws.map trW) relays' := by
  intro Ω' trP trW ws
  have hAid := sm_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  let A' : RegionAbs := { A with entries := pre ++ suf }
  have hA'_mem : A' ∈ Ω'.abs := List.mem_map.mpr ⟨A, hA_mem, by simp [A', hAid]⟩
  have htrP_c : ∀ p : CallParkedBorrow, (trP p).isCancelled = p.isCancelled := fun p => by
    dsimp only [trP]; split <;> rfl
  have htrP_aid : ∀ p : CallParkedBorrow, (trP p).aid = p.aid := fun p => by
    dsimp only [trP]; split <;> rfl
  have htrP_l : ∀ p : CallParkedBorrow, (trP p).ℓ_in = p.ℓ_in := fun p => by
    dsimp only [trP]; split <;> rfl
  have hmap_abs_shr : ∀ {B₀ : RegionAbs} {ℓ₀ : LLBC.Loan} {sn₀ : SymVal},
      ℓ₀ ≠ ℓ → B₀ ∈ Ω.abs → .loanShr ℓ₀ sn₀ ∈ B₀.entries →
      ∃ B' ∈ Ω'.abs, B'.id = B₀.id ∧ .loanShr ℓ₀ sn₀ ∈ B'.entries := by
    intro B₀ ℓ₀ sn₀ hne hB₀ hsn
    by_cases hba : B₀.id = aid
    · have hBA := hua.eq_of_findAbs? hA hB₀ hba; subst hBA
      rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at hsn
      have hsn' : .loanShr ℓ₀ sn₀ ∈ A'.entries := by
        dsimp only [A']; rcases hsn with (h1 | hc) | h2
        · exact List.mem_append_left _ h1
        · cases hc; exact absurd rfl hne
        · exact List.mem_append_right _ h2
      exact ⟨A', hA'_mem, by simp [A', hAid, hba], hsn'⟩
    · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [beq_false_of_ne hba]⟩, rfl, hsn⟩
  induction ws with
  | nil => intro _ _ _; trivial
  | cons w ws ih =>
    intro hwf hpk hrt
    simp only [List.map_cons]
    refine ⟨hwf.1,
      (fun p hp w' hw' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact hwf.2.1 p hp w₀ hw₀),
      (fun p hp => ⟨fun q' hq' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]; exact (hwf.2.2.1 p hp).1 q hq,
        fun w' hw' q' hq' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
                                rw [htrP_l]; exact (hwf.2.2.1 p hp).2 w₀ hw₀ q hq⟩),
      (fun q' hq' hnc' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hnc'; rw [htrP_aid]; exact hwf.2.2.2.1 q hq hnc'),
      (fun q' hq' hqc' => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hqc'; rw [htrP_l]
        obtain ⟨hor, haid⟩ := hwf.2.2.2.2.1 q hq hqc'
        refine ⟨?_, fun w' hw' pr hpr_ret hnc_pr hpr => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact haid w₀ hw₀ pr hpr_ret hnc_pr hpr⟩
        by_cases hql : q.ℓ_in = ℓ
        · obtain ⟨r, hr, hr1⟩ := hpk w (.head _) q hq hqc' hql; exact Or.inr ⟨r, hr, hr1.trans hql.symm⟩
        · rcases hor with ⟨B₀, hB₀, hid, sn₀, hsn⟩ | ⟨r, hr, hrl⟩
          · obtain ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hql hB₀ hsn
            exact Or.inl ⟨B', hB', hid'.trans hid, sn₀, hsn'⟩
          · exact Or.inr ⟨r, hrel_sub r hr, hrl⟩),
      hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
      (fun p hp hnc => by
        by_cases hpl : p.1 = ℓ
        · exact Or.inr (hrt w (.head _) p hp hnc hpl)
        · rcases hwf.2.2.2.2.2.2.2.1 p hp hnc with ⟨B₀, hB₀, hid, sn₀, hsn⟩ | ⟨r, hr, hrl⟩
          · obtain ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hpl hB₀ hsn
            exact Or.inl ⟨B', hB', hid'.trans hid, sn₀, hsn'⟩
          · exact Or.inr ⟨r, hrel_sub r hr, hrl⟩),
      ih hwf.2.2.2.2.2.2.2.2 (fun z hz => hpk z (.tail _ hz)) (fun z hz => hrt z (.tail _ hz))⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private def sdsSplitFirst {α : Type _} (p : α → Bool) : List α → List α × List α
  | [] => ([], [])
  | x :: xs => if p x then ([], x :: xs) else let r := sdsSplitFirst p xs; (x :: r.1, r.2)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sdsSplitFirst_props {α : Type _} (p : α → Bool) :
    ∀ xs : List α,
      (sdsSplitFirst p xs).1 ++ (sdsSplitFirst p xs).2 = xs ∧
      (∀ x ∈ (sdsSplitFirst p xs).1, p x = false) ∧
      (∀ w post, (sdsSplitFirst p xs).2 = w :: post → p w = true)
  | [] => ⟨rfl, fun _ h => by cases h, fun _ _ h => by cases h⟩
  | x :: xs => by
    have ih := sdsSplitFirst_props p xs
    dsimp only [sdsSplitFirst]
    cases hx : p x
    · dsimp only
      refine ⟨congrArg (x :: ·) ih.1, fun y hy => ?_, ih.2.2⟩
      rcases List.mem_cons.mp hy with rfl | htl; exact hx; exact ih.2.1 y htl
    · dsimp only
      exact ⟨rfl, fun _ h => by cases h, fun w post h => by cases h; exact hx⟩

private theorem sds_wandListWf_upd_drop_to_deposit
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal}
    {pre suf : List AbsProjEntry}
    (hA : Ω.findAbs? aid = some A) (hua : Ω.AllUniqueAbs)
    (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    {relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)} :
    let Ω' := Ω.updateAbsEntries aid (pre ++ suf)
    let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
      if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx - 1 } else p
    let trW : CallShrRegionWand T GF Eff pc S L γt → CallShrRegionWand T GF Eff pc S L γt := fun w =>
      { w with
        parkedIn := w.parkedIn.map trP
        hinTokens := by
          have hmap : (w.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def, trP]; split <;> rfl
          rw [hmap]; exact w.hinTokens }
    ∀ (preW postW : List (CallShrRegionWand T GF Eff pc S L γt))
      (w : CallShrRegionWand T GF Eff pc S L γt),
      CallShrWandsBag.WandListWf Ω (preW ++ w :: postW) relays →
      (∀ u ∈ preW ++ w :: postW, ∀ p ∈ u.parkedIn, p.isCancelled = true → p.ℓ_in ≠ ℓ) →
      (∀ u ∈ preW, ∀ p ∈ u.retLoans, p ∉ u.retCollected → p.1 ≠ ℓ) →
      (ℓ, (1 : Qp)) ∈ w.retLoans → (ℓ, (1 : Qp)) ∉ w.retCollected →
      CallShrWandsBag.WandListWf Ω' (preW.map trW ++ (trW w).deposit ℓ 1 :: postW.map trW) relays := by
  intro Ω' trP trW preW postW w hwf hno_pk hpre_ne hmem_ret hnot_col
  have hAid := sm_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  let A' : RegionAbs := { A with entries := pre ++ suf }
  have hA'_mem : A' ∈ Ω'.abs := List.mem_map.mpr ⟨A, hA_mem, by simp [A', hAid]⟩
  have htrP_c : ∀ p : CallParkedBorrow, (trP p).isCancelled = p.isCancelled := fun p => by
    dsimp only [trP]; split <;> rfl
  have htrP_aid : ∀ p : CallParkedBorrow, (trP p).aid = p.aid := fun p => by
    dsimp only [trP]; split <;> rfl
  have htrP_l : ∀ p : CallParkedBorrow, (trP p).ℓ_in = p.ℓ_in := fun p => by
    dsimp only [trP]; split <;> rfl
  have hmap_abs_shr : ∀ {B₀ : RegionAbs} {ℓ₀ : LLBC.Loan} {sn₀ : SymVal},
      ℓ₀ ≠ ℓ → B₀ ∈ Ω.abs → .loanShr ℓ₀ sn₀ ∈ B₀.entries →
      ∃ B' ∈ Ω'.abs, B'.id = B₀.id ∧ .loanShr ℓ₀ sn₀ ∈ B'.entries := by
    intro B₀ ℓ₀ sn₀ hne hB₀ hsn
    by_cases hba : B₀.id = aid
    · have hBA := hua.eq_of_findAbs? hA hB₀ hba; subst hBA
      rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at hsn
      have hsn' : .loanShr ℓ₀ sn₀ ∈ A'.entries := by
        dsimp only [A']; rcases hsn with (h1 | hc) | h2
        · exact List.mem_append_left _ h1
        · cases hc; exact absurd rfl hne
        · exact List.mem_append_right _ h2
      exact ⟨A', hA'_mem, by simp [A', hAid, hba], hsn'⟩
    · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [beq_false_of_ne hba]⟩, rfl, hsn⟩
  induction preW with
  | nil =>
    simp only [List.nil_append, List.map_nil] at hwf hno_pk ⊢
    have hnd_ret : (w.retLoans.map Prod.fst).Nodup := hwf.1.1
    have hnot_fst : ℓ ∉ w.retCollected.map Prod.fst := by
      intro hm; obtain ⟨c, hc, hcf⟩ := List.mem_map.mp hm
      have hc_ret := hwf.2.2.2.2.2.2.1 c hc
      obtain ⟨c1, c2⟩ := c
      have h_fst_eq : (c1, c2).1 = (ℓ, (1 : Qp)).1 := hcf
      have heq_p : (c1, c2) = (ℓ, 1) := sds_nodup_fst_eq hnd_ret hc_ret hmem_ret h_fst_eq
      exact hnot_col (heq_p ▸ hc)
    have htl_wf : CallShrWandsBag.WandListWf Ω' (postW.map trW) relays :=
      sds_wandListWf_drop_base hA hua hes (fun _ h => h) postW hwf.2.2.2.2.2.2.2.2
        (fun u hu q hq hqc hql => absurd hql (hno_pk u (.tail _ hu) q hq hqc))
        (fun u hu p hp _ hpl => hwf.2.1 (ℓ, 1) hmem_ret u hu p hp hpl.symm)
    refine ⟨hwf.1,
      (fun p hp w' hw' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact hwf.2.1 p hp w₀ hw₀),
      (fun p hp => ⟨fun q' hq' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]; exact (hwf.2.2.1 p hp).1 q hq,
        fun w' hw' q' hq' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
                                rw [htrP_l]; exact (hwf.2.2.1 p hp).2 w₀ hw₀ q hq⟩),
      (fun q' hq' hnc' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hnc'; rw [htrP_aid]; exact hwf.2.2.2.1 q hq hnc'),
      (fun q' hq' hqc' => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hqc'; rw [htrP_l]
        have hne_l := hno_pk w (.head _) q hq hqc'
        obtain ⟨hor, haid⟩ := hwf.2.2.2.2.1 q hq hqc'
        exact ⟨hor.imp (fun ⟨B₀, hB₀, hid, sn₀, hsn⟩ => let ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hne_l hB₀ hsn; ⟨B', hB', hid'.trans hid, sn₀, hsn'⟩) id,
          fun w' hw' pr hpr_ret hnc_pr hpr => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact haid w₀ hw₀ pr hpr_ret hnc_pr hpr⟩),
      by simp only [CallShrRegionWand.deposit, List.map_cons, List.nodup_cons]; exact ⟨hnot_fst, hwf.2.2.2.2.2.1⟩,
      (fun c hc => by simp only [CallShrRegionWand.deposit, List.mem_cons] at hc; rcases hc with rfl | htl; exact hmem_ret; exact hwf.2.2.2.2.2.2.1 c htl),
      (fun p hp hnc => by
        have hne_p : p ≠ (ℓ, 1) := fun h => hnc (by simp [CallShrRegionWand.deposit, h])
        have hnc₀ : p ∉ w.retCollected := fun h => hnc (by simp [CallShrRegionWand.deposit, h])
        have hpl : p.1 ≠ ℓ := fun h =>
          hne_p (sds_nodup_fst_eq hnd_ret hp hmem_ret h)
        rcases hwf.2.2.2.2.2.2.2.1 p hp hnc₀ with ⟨B₀, hB₀, hid, sn₀, hsn⟩ | ⟨r, hr, hrl⟩
        · obtain ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hpl hB₀ hsn; exact Or.inl ⟨B', hB', hid'.trans hid, sn₀, hsn'⟩
        · exact Or.inr ⟨r, hr, hrl⟩),
      htl_wf⟩
  | cons u us ih =>
    simp only [List.cons_append, List.map_cons] at hwf hno_pk hpre_ne ⊢
    have hih := ih hwf.2.2.2.2.2.2.2.2 (fun z hz => hno_pk z (.tail _ hz)) (fun z hz => hpre_ne z (.tail _ hz))
    refine ⟨hwf.1,
      (fun p hp w' hw' => by
        simp only [List.mem_append, List.mem_cons, List.mem_map] at hw'
        rcases hw' with ⟨w₀, hw₀, rfl⟩ | (rfl | ⟨w₀, hw₀, rfl⟩)
        · exact hwf.2.1 p hp w₀ (List.mem_append_left _ hw₀)
        · exact hwf.2.1 p hp w (List.mem_append_right _ (.head _))
        · exact hwf.2.1 p hp w₀ (List.mem_append_right _ (.tail _ hw₀))),
      (fun p hp => ⟨fun q' hq' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]; exact (hwf.2.2.1 p hp).1 q hq,
        fun w' hw' q' hq' => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]
          simp only [List.mem_append, List.mem_cons, List.mem_map] at hw'
          rcases hw' with ⟨w₀, hw₀, rfl⟩ | (rfl | ⟨w₀, hw₀, rfl⟩)
          · exact (hwf.2.2.1 p hp).2 w₀ (List.mem_append_left _ hw₀) q hq
          · exact (hwf.2.2.1 p hp).2 w (List.mem_append_right _ (.head _)) q hq
          · exact (hwf.2.2.1 p hp).2 w₀ (List.mem_append_right _ (.tail _ hw₀)) q hq⟩),
      (fun q' hq' hnc' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hnc'; rw [htrP_aid]; exact hwf.2.2.2.1 q hq hnc'),
      (fun q' hq' hqc' => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hqc'; rw [htrP_l]
        have hne_l := hno_pk u (.head _) q hq hqc'
        obtain ⟨hor, haid⟩ := hwf.2.2.2.2.1 q hq hqc'
        refine ⟨hor.imp (fun ⟨B₀, hB₀, hid, sn₀, hsn⟩ => let ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hne_l hB₀ hsn; ⟨B', hB', hid'.trans hid, sn₀, hsn'⟩) id,
          fun w' hw' pr hpr_ret hnc_pr hpr => ?_⟩
        simp only [List.mem_append, List.mem_cons, List.mem_map] at hw'
        rcases hw' with ⟨w₀, hw₀, rfl⟩ | (rfl | ⟨w₀, hw₀, rfl⟩)
        · exact haid w₀ (List.mem_append_left _ hw₀) pr hpr_ret hnc_pr hpr
        · exact haid w (List.mem_append_right _ (.head _)) pr hpr_ret
            (fun hc => hnc_pr (by simp [CallShrRegionWand.deposit, hc])) hpr
        · exact haid w₀ (List.mem_append_right _ (.tail _ hw₀)) pr hpr_ret hnc_pr hpr),
      hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
      (fun p hp hnc => by
        have hpl := hpre_ne u (.head _) p hp hnc
        rcases hwf.2.2.2.2.2.2.2.1 p hp hnc with ⟨B₀, hB₀, hid, sn₀, hsn⟩ | ⟨r, hr, hrl⟩
        · obtain ⟨B', hB', hid', hsn'⟩ := hmap_abs_shr hpl hB₀ hsn; exact Or.inl ⟨B', hB', hid'.trans hid, sn₀, hsn'⟩
        · exact Or.inr ⟨r, hr, hrl⟩),
      hih⟩

theorem sm_callShrWandsBag_dropAbsEntry_fAbsFree_relay
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt)
    {Ω : SymState} {F_abs F_abs_free : AbsId → List AbsEntryFrac}
    {aid : AbsId} {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal}
    {pre suf : List AbsProjEntry} {fs_pre fs_suf gs_pre gs_suf : List AbsEntryFrac} {f_drop : AbsEntryFrac}
    (hA : Ω.findAbs? aid = some A) (hua : Ω.AllUniqueAbs)
    (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    (hfresh : (Ω.updateAbsEntries aid (pre ++ suf)).LoanFresh ℓ)
    (hf_eq : F_abs aid = fs_pre ++ [f_drop] ++ fs_suf) (hg_eq : F_abs_free aid = gs_pre ++ [f_drop] ++ gs_suf)
    (hf_p : fs_pre.length = pre.length) (hf_s : fs_suf.length = suf.length)
    (hg_p : gs_pre.length = pre.length) (hg_s : gs_suf.length = suf.length)
    (hf : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag)
    (bag' : CallShrWandsBag T GF Eff pc S L γt)
    (hact :
      let bag₀ := sm_callShrWandsBag_dropAbsEntry bag aid pre.length
      (bag.cancelledFracSym ℓ = 0 ∧
        ((bag' = bag₀ ∧ ∀ w ∈ bag.wands, ∀ p ∈ w.retLoans, p ∉ w.retCollected → p.1 ≠ ℓ) ∨
         (∃ preW w postW, bag.wands = preW ++ w :: postW ∧
           (∀ u ∈ preW, ∀ p ∈ u.retLoans, p ∉ u.retCollected → p.1 ≠ ℓ) ∧
           (ℓ, (1 : Qp)) ∈ w.retLoans ∧ (ℓ, (1 : Qp)) ∉ w.retCollected ∧
           let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
             if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx - 1 } else p
           let trW : CallShrRegionWand T GF Eff pc S L γt → CallShrRegionWand T GF Eff pc S L γt := fun u =>
             { u with
               parkedIn := u.parkedIn.map trP
               hinTokens := by
                 have hmap : (u.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) = u.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
                   rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def, trP]; split <;> rfl
                 rw [hmap]; exact u.hinTokens }
           bag' = { bag₀ with wands := preW.map trW ++ (trW w).deposit ℓ 1 :: postW.map trW }))) ∨
      (∃ r : CallRelayLedgerEntry T GF Eff pc S L γt,
        r.ℓ_root = ℓ ∧ optQpVal r.q_ret + bag.cancelledFracSym ℓ = r.q_tot.val ∧
        S.get? (L ℓ) = some r.pin ∧ (r.pin.isScaledHi = true → r.q_tot = 1) ∧
        bag' = { bag₀ with relays := r :: bag₀.relays })) :
    let Ω' := Ω.updateAbsEntries aid (pre ++ suf)
    let F_abs' := fun id => if id == aid then fs_pre ++ fs_suf else F_abs id
    let F_abs_free' := fun id => if id == aid then gs_pre ++ gs_suf else F_abs_free id
    CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag' := by
  intro Ω' F_abs' F_abs_free'
  let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
    if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx - 1 } else p
  let trW : CallShrRegionWand T GF Eff pc S L γt → CallShrRegionWand T GF Eff pc S L γt := fun w =>
    { w with
      parkedIn := w.parkedIn.map trP
      hinTokens := by
        have hmap : (w.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
          rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def, trP]; split <;> rfl
        rw [hmap]; exact w.hinTokens }
  let bag₀ := sm_callShrWandsBag_dropAbsEntry bag aid pre.length
  have hbag₀_wands : bag₀.wands = bag.wands.map trW := rfl
  let A' : RegionAbs := { A with entries := pre ++ suf }
  have hAid := sm_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hA'_mem : A' ∈ Ω'.abs := List.mem_map.mpr ⟨A, hA_mem, by simp [A', hAid]⟩
  have hsub_abs : ∀ B' ∈ Ω'.abs, (B' ∈ Ω.abs ∧ B'.id ≠ aid) ∨ B' = A' := fun B' hB' => by
    simp only [Ω', SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨C, hC, rfl⟩
    by_cases hc : C.id = aid
    · have hCA := hua.eq_of_findAbs? hA hC hc; subst hCA; right; simp [A', hAid]
    · left; exact ⟨hC, hc⟩
  have hloans_sub : ∀ ℓ₀, Ω'.containsLoan ℓ₀ → Ω.containsLoan ℓ₀ := fun ℓ₀ hl => by
    rcases hl with h1 | h2 | h3 | ⟨B', hB', hc⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · rcases hsub_abs B' hB' with ⟨hB, _⟩ | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨B', hB, hc⟩))
      · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc
        refine Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, ?_, hce⟩⟩))
        rw [hes]; exact (List.mem_append.mp he).elim (fun a => List.mem_append_left _ (List.mem_append_left _ a)) (fun b => List.mem_append_right _ b)
  have hget_shift : ∀ (xs : List AbsProjEntry) {α : Type _} (ys zs : List α) (mid : α) (j : Nat),
      ys.length = pre.length →
      (ys ++ zs)[j]? = (ys ++ [mid] ++ zs)[if j < pre.length then j else j + 1]? := by
    intro xs α ys zs mid j hy
    by_cases hlt : j < pre.length
    · simp only [hlt, ↓reduceIte, List.getElem?_append_left (hy ▸ hlt)]
      rw [List.append_assoc, List.getElem?_append_left (hy ▸ hlt)]
    · have hj : ys.length ≤ j := hy ▸ Nat.le_of_not_lt hlt
      simp only [hlt, ↓reduceIte, List.getElem?_append_right hj]
      rw [List.append_assoc, List.getElem?_append_right (by omega : ys.length ≤ j + 1)]
      cases hj' : j + 1 - ys.length with | zero => omega | succ d =>
        have hd : j - ys.length = d := by omega
        rw [hd]; rfl
  have hparked_eq_w : ∀ w : CallShrRegionWand T GF Eff pc S L γt,
      (w.deposit ℓ 1).parkedIn = w.parkedIn := fun _ => rfl
  have hbag_parked_mem : ∀ w' ∈ bag'.wands, ∃ w ∈ bag.wands, w'.parkedIn = (trW w).parkedIn := by
    intro w' hw'
    rcases hact with ⟨_, ⟨rfl, _⟩ | ⟨preW, w, postW, hw_sp, _, _, _, rfl⟩⟩ | ⟨r_new, _, _, _, _, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; exact ⟨w, hw, rfl⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_map] at hw'
      rcases hw' with ⟨u, hu, rfl⟩ | (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨u, hw_sp ▸ List.mem_append_left _ hu, rfl⟩
      · exact ⟨w, hw_sp ▸ List.mem_append_right _ (.head _), rfl⟩
      · exact ⟨u, hw_sp ▸ List.mem_append_right _ (.tail _ hu), rfl⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; exact ⟨w, hw, rfl⟩
  have hbag_wands_map_parked : bag'.wands.map (·.parkedIn) = bag₀.wands.map (·.parkedIn) := by
    rcases hact with ⟨_, ⟨rfl, _⟩ | ⟨preW, w, postW, hw_sp, _, _, _, rfl⟩⟩ | ⟨r_new, _, _, _, _, rfl⟩
    · rfl
    · simp only [bag₀, hbag₀_wands, hw_sp, List.map_append, List.map_cons]; rfl
    · rfl
  have hbag_canc_eq : ∀ ℓ_r, bag'.cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r := fun ℓ_r => by
    have h0 := sm_callShrWandsBag_dropAbsEntry_cancelled bag aid pre.length ℓ_r
    have h1 : bag'.cancelledFracSym ℓ_r = bag₀.cancelledFracSym ℓ_r := by
      unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs
      have : ∀ {α : Type _} (ws₁ ws₂ : List (CallShrRegionWand T GF Eff pc S L γt)),
          ws₁.map (·.parkedIn) = ws₂.map (·.parkedIn) →
          (ws₁.flatMap fun w => w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ_r) then p.q_in.val else 0) =
            (ws₂.flatMap fun w => w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ_r) then p.q_in.val else 0) := by
        intro α ws₁ ws₂ heq
        induction ws₁ generalizing ws₂ with
        | nil => cases ws₂ <;> simp at heq; rfl
        | cons a ws₁ ih => cases ws₂ with | nil => simp at heq | cons b ws₂ =>
          simp only [List.map_cons, List.cons.injEq] at heq
          simp only [List.flatMap_cons, heq.1, ih ws₂ heq.2]
      exact congrArg List.sum (this _ _ hbag_wands_map_parked)
    exact h1.trans h0
  have hpark_eq : ∀ bid idx,
      (bid ≠ aid → bag'.parkedActiveFracAt bid idx = bag.parkedActiveFracAt bid idx) ∧
      (bid = aid → bag'.parkedActiveFracAt aid idx =
        bag.parkedActiveFracAt aid (if idx < pre.length then idx else idx + 1)) := by
    intro bid idx
    have hpe : ∀ b i, bag'.parkedActiveFracAt b i = bag₀.parkedActiveFracAt b i := fun b i => by
      unfold CallShrWandsBag.parkedActiveFracAt
      have : ∀ (ws₁ ws₂ : List (CallShrRegionWand T GF Eff pc S L γt)),
          ws₁.map (·.parkedIn) = ws₂.map (·.parkedIn) →
          (ws₁.flatMap fun w => w.parkedIn.map fun p => if !p.isCancelled && (p.aid == b) && (p.idx == i) then p.q_in.val else 0) =
            (ws₂.flatMap fun w => w.parkedIn.map fun p => if !p.isCancelled && (p.aid == b) && (p.idx == i) then p.q_in.val else 0) := by
        intro ws₁ ws₂ heq
        induction ws₁ generalizing ws₂ with
        | nil => cases ws₂ <;> simp at heq; rfl
        | cons x ws₁ ih => cases ws₂ with | nil => simp at heq | cons y ws₂ =>
          simp only [List.map_cons, List.cons.injEq] at heq
          simp only [List.flatMap_cons, heq.1, ih ws₂ heq.2]
      exact congrArg List.sum (this _ _ hbag_wands_map_parked)
    rw [hpe bid idx]; constructor <;> intro hbid
    · unfold CallShrWandsBag.parkedActiveFracAt bag₀ sm_callShrWandsBag_dropAbsEntry; dsimp only
      congr 1; induction bag.wands with | nil => rfl | cons w ws ih =>
        simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
        rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]
        by_cases hc : (!p.isCancelled && (p.aid == aid) && (pre.length < p.idx)) = true
        · simp only [hc, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          have hne_b : (p.aid == bid) = false := beq_false_of_ne (hc.1.2.symm ▸ hbid.symm)
          simp [hne_b]
        · simp [Bool.eq_false_iff.mpr hc]
    · subst hbid; unfold CallShrWandsBag.parkedActiveFracAt bag₀ sm_callShrWandsBag_dropAbsEntry; dsimp only
      congr 1; induction bag.wands with | nil => rfl | cons w ws ih =>
        simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
        rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]
        by_cases hnc : p.isCancelled = false
        · by_cases ha : p.aid = aid
          · by_cases hlt : pre.length < p.idx
            · simp only [hnc, ha, hlt, Bool.not_false, beq_self_eq_true, Bool.and_self, decide_true, ↓reduceIte]
              by_cases hidx_lt : idx < pre.length
              · have h1 : (p.idx - 1 == idx) = false := beq_false_of_ne (by omega)
                have h2 : (p.idx == idx) = false := beq_false_of_ne (by omega)
                simp [hidx_lt, h1, h2]
              · have h1 : (p.idx - 1 == idx) = (p.idx == idx + 1) := Bool.eq_iff_iff.mpr ⟨fun h => by simp at h; omega, fun h => by simp at h; omega⟩
                simp [hidx_lt, h1]
            · simp only [hnc, ha, hlt, Bool.not_false, beq_self_eq_true, Bool.and_self, decide_false, Bool.and_false, ↓reduceIte]
              by_cases hidx_lt : idx < pre.length
              · simp [hidx_lt]
              · have hne1 : p.idx ≠ idx + 1 := by omega
                have hne0 : p.idx ≠ idx := by omega
                simp [hidx_lt, beq_false_of_ne hne1, beq_false_of_ne hne0]
          · simp [hnc, beq_false_of_ne ha]
        · have hct : p.isCancelled = true := by cases c : p.isCancelled <;> simp_all
          simp [hct]
  have hℓ_in : Ω.containsLoan ℓ :=
    Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨.loanShr ℓ snap, by rw [hes]; simp, by simp [AbsProjEntry.containsLoan]⟩⟩))
  have hcanc0_no_pk : bag.cancelledFracSym ℓ = 0 →
      ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, p.isCancelled = true → p.ℓ_in ≠ ℓ := by
    intro hc0 w hw p hp hpc hpl
    have hpos : 0 < bag.cancelledFracSym ℓ := by
      unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs
      have hterm : (if p.isCancelled && (p.ℓ_in == ℓ) then p.q_in.val else 0) = p.q_in.val := by simp [hpc, hpl]
      have hnonneg : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt),
          0 ≤ (ws.flatMap fun w₀ => w₀.parkedIn.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum := fun ws =>
        sm_rat_sum_nonneg_loc _ _ fun _ hx => by
          simp only [List.mem_flatMap, List.mem_map] at hx; rcases hx with ⟨_, _, q, _, rfl⟩
          split; { exact Rat.le_of_lt q.q_in.pos }; { exact Rat.le_refl }
      have hw_le : p.q_in.val ≤ (w.parkedIn.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum := by
        rw [← hterm]
        suffices haux : ∀ ps : List CallParkedBorrow, p ∈ ps →
            (if p.isCancelled && (p.ℓ_in == ℓ) then p.q_in.val else 0) ≤
              (ps.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum from
          haux w.parkedIn hp
        intro ps hps
        induction ps with
        | nil => cases hps
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          have hxs_nn : 0 ≤ (xs.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum :=
            sm_rat_sum_nonneg_loc xs _ fun q _ => by split; { exact Rat.le_of_lt q.q_in.pos }; { exact Rat.le_refl }
          have hx_nn : 0 ≤ (if x.isCancelled && (x.ℓ_in == ℓ) then x.q_in.val else 0) := by
            split; { exact Rat.le_of_lt x.q_in.pos }; { exact Rat.le_refl }
          rcases List.mem_cons.mp hps with rfl | htl
          · grind
          · have := ih htl; grind
      have hws_le : (w.parkedIn.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum ≤
          (bag.wands.flatMap fun w₀ => w₀.parkedIn.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum := by
        suffices haux : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt), w ∈ ws →
            (w.parkedIn.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum ≤
              (ws.flatMap fun w₀ => w₀.parkedIn.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum from
          haux bag.wands hw
        intro ws hws
        induction ws with
        | nil => cases hws
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.sum_append]
          have hx_nn : 0 ≤ (x.parkedIn.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum :=
            sm_rat_sum_nonneg_loc x.parkedIn _ fun q _ => by split; { exact Rat.le_of_lt q.q_in.pos }; { exact Rat.le_refl }
          have hxs_nn : 0 ≤ (xs.flatMap fun w₀ => w₀.parkedIn.map fun q => if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0).sum :=
            sm_rat_sum_nonneg_loc _ _ fun _ h => by
              simp only [List.mem_flatMap, List.mem_map] at h; rcases h with ⟨_, _, q, _, rfl⟩
              split; { exact Rat.le_of_lt q.q_in.pos }; { exact Rat.le_refl }
          rcases List.mem_cons.mp hws with rfl | htl
          · grind
          · have := ih htl; grind
      have hqp := p.q_in.2; grind
    rw [hc0] at hpos; exact absurd hpos (by decide)
  refine ⟨?_, ?_, fun B' hB' => ?_, ?_⟩
  · intro w' hw' p' hp' hnc'
    obtain ⟨w, hw, hpk_eq⟩ := hbag_parked_mem w' hw'
    rw [hpk_eq] at hp'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    have hnc : p.isCancelled = false := by
      cases hc : p.isCancelled; · rfl
      · have : (trP p).isCancelled = true := by dsimp only [trP]; simp [hc]
        rw [this] at hnc'; cases hnc'
    obtain ⟨A₀, hA₀, hid₀, ty, hget⟩ := hf.1 w hw p hp hnc
    by_cases ha : p.aid = aid
    · have hA_eq := hua.eq_of_findAbs? hA hA₀ (hid₀.trans ha); subst hA_eq
      have hne_len : p.idx ≠ pre.length := fun heq => by
        rw [hes, heq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
        cases hget
      by_cases hlt : pre.length < p.idx
      · have htr : trP p = { p with idx := p.idx - 1 } := by dsimp only [trP]; simp [hnc, ha, hlt]
        rw [htr]; refine ⟨A', hA'_mem, by simp [A', hAid, ha], ty, ?_⟩
        dsimp only [A']; rw [hget_shift [] pre suf (.loanShr ℓ snap) (p.idx - 1) rfl]
        have hgt : ¬ (p.idx - 1 < pre.length) := by omega
        simp only [hgt, ↓reduceIte, show p.idx - 1 + 1 = p.idx by omega]; rw [← hes]; exact hget
      · have hlt' : p.idx < pre.length := by omega
        have htr : trP p = p := by dsimp only [trP]; simp [hnc, ha, hlt]
        rw [htr]; refine ⟨A', hA'_mem, by simp [A', hAid, ha], ty, ?_⟩
        dsimp only [A']; rw [hget_shift [] pre suf (.loanShr ℓ snap) p.idx rfl]
        simp only [hlt', ↓reduceIte]; rw [← hes]; exact hget
    · have htr : trP p = p := by dsimp only [trP]; simp [hnc, beq_false_of_ne ha]
      rw [htr]; have hA₀_ne : A₀.id ≠ aid := hid₀.symm ▸ ha
      exact ⟨A₀, List.mem_map.mpr ⟨A₀, hA₀, by simp [beq_false_of_ne hA₀_ne]⟩, hid₀, ty, hget⟩
  · rcases hact with ⟨_, ⟨rfl, _⟩ | ⟨preW, w, postW, _, _, _, _, rfl⟩⟩ | ⟨r_new, hr_root, hr_sum, _, _, rfl⟩
    · refine ⟨hf.2.1.1, fun r hr => ?_⟩
      obtain ⟨hno, hsum⟩ := hf.2.1.2 r hr
      exact ⟨fun hc => hno (hloans_sub _ hc), by rw [hbag_canc_eq]; exact hsum⟩
    · refine ⟨hf.2.1.1, fun r hr => ?_⟩
      obtain ⟨hno, hsum⟩ := hf.2.1.2 r hr
      exact ⟨fun hc => hno (hloans_sub _ hc), by rw [hbag_canc_eq]; exact hsum⟩
    · refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hf.2.1.1⟩, fun r hr => ?_⟩
      · simp only [List.mem_map] at hm; rcases hm with ⟨r₀, hr₀, heq⟩
        have hnc0 := (hf.2.1.2 r₀ hr₀).1
        rw [hr_root] at hnc0; rw [← heq] at hℓ_in; exact hnc0 hℓ_in
      · rcases List.mem_cons.mp hr with rfl | htl
        · exact ⟨by rw [hr_root]; exact hfresh, by rw [hbag_canc_eq, hr_root]; exact hr_sum⟩
        · obtain ⟨hno, hsum⟩ := hf.2.1.2 r htl
          exact ⟨fun hc => hno (hloans_sub _ hc), by rw [hbag_canc_eq]; exact hsum⟩
  · rcases hsub_abs B' hB' with ⟨hB, hBne⟩ | rfl
    · obtain ⟨hnoPark_b, hl1, hl2, hloop⟩ := hf.2.2.1 B' hB
      simp only [F_abs', F_abs_free', beq_false_of_ne hBne, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hnoPark_b, hl1, hl2, fun idx e he => ?_⟩
      have h0 := hloop idx e he
      cases e with
      | borrowShr ℓ_in _ =>
        rw [(hpark_eq B'.id idx).1 hBne]
        refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, h0.2⟩
        obtain ⟨w, hw, hpk_eq⟩ := hbag_parked_mem w' hw'
        rw [hpk_eq] at hp'
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
        have hnc : p.isCancelled = false := by
          cases hc : p.isCancelled; · rfl
          · have : (trP p).isCancelled = true := by dsimp only [trP]; simp [hc]
            rw [this] at hnc'; cases hnc'
        by_cases ha : p.aid = aid
        · exfalso; have htr_aid : (trP p).aid = aid := by dsimp only [trP]; split <;> exact ha
          exact hBne (htr_aid.symm.trans hid')
        · have htr : trP p = p := by dsimp only [trP]; simp [hnc, beq_false_of_ne ha]
          rw [htr] at hid' hidx' ⊢; exact h0.1 w hw p hp hnc hid' hidx'
      | _ => exact h0
    · obtain ⟨hnoPark_a, hl1, hl2, hloop⟩ := hf.2.2.1 A hA_mem
      simp only [A', hAid, F_abs', F_abs_free', beq_self_eq_true, ↓reduceIte]
      have hnoPark' : ∀ f ∈ fs_pre ++ fs_suf, f ≠ .parked := fun f hf_m => by
        have hm0 : f ∈ F_abs aid := by rw [hf_eq]; exact (List.mem_append.mp hf_m).elim
          (fun a => List.mem_append_left _ (List.mem_append_left _ a)) (fun b => List.mem_append_right _ b)
        exact hnoPark_a f (hAid ▸ hm0)
      refine ⟨hnoPark', by simp [hf_p, hf_s], by simp [hg_p, hg_s], fun idx e he => ?_⟩
      let idx₀ := if idx < pre.length then idx else idx + 1
      have hA_get : A.entries[idx₀]? = some e := by
        rw [hes, ← hget_shift [] pre suf (.loanShr ℓ snap) idx rfl]; exact he
      have hf_get : (F_abs' aid)[idx]? = (F_abs aid)[idx₀]? := by
        dsimp only [F_abs']; simp only [beq_self_eq_true, ↓reduceIte, hf_eq]
        exact hget_shift [] fs_pre fs_suf f_drop idx hf_p
      have hg_get : (F_abs_free' aid)[idx]? = (F_abs_free aid)[idx₀]? := by
        dsimp only [F_abs_free']; simp only [beq_self_eq_true, ↓reduceIte, hg_eq]
        exact hget_shift [] gs_pre gs_suf f_drop idx hg_p
      have h0 := hloop idx₀ e (hAid ▸ hA_get)
      cases e with
      | borrowShr ℓ_in _ =>
        dsimp only [F_abs', F_abs_free'] at hf_get hg_get ⊢
        simp only [beq_self_eq_true, ↓reduceIte] at hf_get hg_get ⊢
        rw [hf_get, hg_get, (hpark_eq aid idx).2 rfl]
        refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, hAid ▸ h0.2⟩
        obtain ⟨w, hw, hpk_eq⟩ := hbag_parked_mem w' hw'
        rw [hpk_eq] at hp'
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
        have hnc : p.isCancelled = false := by
          cases hc : p.isCancelled; · rfl
          · have : (trP p).isCancelled = true := by dsimp only [trP]; simp [hc]
            rw [this] at hnc'; cases hnc'
        have ha : p.aid = aid := by
          by_cases ha0 : p.aid = aid; · exact ha0
          · have htr : trP p = p := by dsimp only [trP]; simp [hnc, beq_false_of_ne ha0]
            rw [htr] at hid'; exact absurd hid' ha0
        have hp_idx : p.idx = idx₀ := by
          by_cases hlt : pre.length < p.idx
          · have htr : trP p = { p with idx := p.idx - 1 } := by dsimp only [trP]; simp [hnc, ha, hlt]
            rw [htr] at hidx'; dsimp only at hidx'; subst hidx'
            dsimp only [idx₀]; split <;> omega
          · have htr : trP p = p := by dsimp only [trP]; simp [hnc, ha, hlt]
            rw [htr] at hidx'; subst hidx'
            obtain ⟨_, _, _, ty₀, hget₀⟩ := hf.1 w hw p hp hnc
            have hA_eq₀ := hua.eq_of_findAbs? hA ‹_› (‹_›.trans ha); subst hA_eq₀
            have hne_p : p.idx ≠ pre.length := fun heq => by
              rw [hes, heq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget₀
              cases hget₀
            have hlt' : p.idx < pre.length := by omega
            dsimp only [idx₀]; simp [hlt']
        have hℓ_tr : (trP p).ℓ_in = p.ℓ_in := by dsimp only [trP]; split <;> rfl
        rw [hℓ_tr]; exact h0.1 w hw p hp hnc (hAid ▸ ha) hp_idx
      | loanMut _ _ | borrowMut _ _ | loanShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
        dsimp only [F_abs', F_abs_free'] at hf_get hg_get ⊢
        simp only [beq_self_eq_true, ↓reduceIte] at hf_get hg_get ⊢
        rw [hf_get, hg_get]; exact hAid ▸ h0
  · rcases hact with ⟨hc0, ⟨rfl, hno_ret⟩ | ⟨preW, w, postW, hw_sp, hpre_ne, hmem_ret, hnot_col, rfl⟩⟩ |
        ⟨r_new, hr_root, _, hSr, hr_sc, rfl⟩
    · refine sds_wandListWf_drop_base hA hua hes (fun _ h => h) bag.wands hf.2.2.2
        (fun w hw q hq hqc hql => absurd hql (hcanc0_no_pk hc0 w hw q hq hqc))
        (fun w hw p hp hnc hpl => absurd hpl (hno_ret w hw p hp hnc))
    · refine sds_wandListWf_upd_drop_to_deposit hA hua hes preW postW w
        (hw_sp ▸ hf.2.2.2) (fun u hu q hq hqc => hcanc0_no_pk hc0 u (hw_sp ▸ hu) q hq hqc) hpre_ne hmem_ret hnot_col
    · have hwl_ws : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt),
          CallShrWandsBag.WandListWf Ω ws bag.relays →
          ∀ w ∈ ws, ∀ p ∈ w.retLoans, p ∉ w.retCollected → p.1 = ℓ → r_new.ℓ_root = p.1 ∧ r_new.q_tot = p.2 := by
        intro ws; induction ws with
        | nil => intro _ _ h; cases h
        | cons u us ih =>
          intro hwf u' hu' p hp _ hpl
          rcases List.mem_cons.mp hu' with rfl | htl
          · obtain ⟨hp2, pin', hSpin', hsc'⟩ := hwf.1.2 p hp
            rw [hpl, hSr, Option.some.injEq] at hSpin'; subst hSpin'
            exact ⟨hr_root.trans hpl.symm, (hr_sc (r_new.pin.isScaledHi_of_isCallRetHi hsc')).trans hp2.symm⟩
          · exact ih hwf.2.2.2.2.2.2.2.2 u' htl p hp ‹_› hpl
      exact sds_wandListWf_drop_base hA hua hes List.mem_cons_of_mem bag.wands hf.2.2.2
        (fun _ _ _ _ _ _ => ⟨r_new, .head _, hr_root⟩)
        (fun u hu p hp hnc hpl => ⟨r_new, .head _, hwl_ws bag.wands hf.2.2.2 u hu p hp hnc hpl⟩)

end DropShrPureHelpers

/-! ## Section 3: `StateRelSound_absEndSharedLoanDrop_p2` & `_lupd1_p2` -/

section DropShrStepSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem sds_absEntry_containsLoan_sub {ℓ : LLBC.Loan} {snap : SymVal}
    {pre suf : List AbsProjEntry} {e : AbsProjEntry} (he : e ∈ pre ++ suf) :
    e ∈ pre ++ [.loanShr ℓ snap] ++ suf := by
  rw [List.append_assoc]
  exact (List.mem_append.mp he).elim (fun a => List.mem_append_left _ a) (fun b => List.mem_append_right _ (.tail _ b))

private theorem sds_symBInnerFracSum_pos_impl (krate : Crate) (Γ_symB : SymBValEnv) (σ : SymId)
    (ℓ_r : LLBC.Loan) :
    0 < (match Γ_symB.get? σ with
      | some entry => typedValShrFracSum krate id [.erased] entry.fracMap ℓ_r entry.valSym entry.origTy +
          symBInnerFracSum krate id [.erased] ℓ_r entry
      | none => 0) →
    ℓ_r ∈ (match Γ_symB.get? σ with
      | some entry => shrBorrowsInVal entry.valSym ++ sdsSymBInnerLoans entry.inner
      | none => []) := by
  intro hp
  cases hg : Γ_symB.get? σ with
  | none => rw [hg] at hp; exact absurd hp (by decide)
  | some entry =>
    rw [hg] at hp ⊢; dsimp only at hp ⊢
    have h1 := typedValShrFracSum_nonneg krate id [.erased] ℓ_r entry.valSym entry.fracMap entry.origTy
    have h2 := symBInnerFracSum_nonneg krate id [.erased] ℓ_r entry
    rw [List.mem_append]
    by_cases hp1 : 0 < typedValShrFracSum krate id [.erased] entry.fracMap ℓ_r entry.valSym entry.origTy
    · exact Or.inl (sds_mem_shrBorrowsInVal_of_typedValShrFracSum_pos krate [.erased] ℓ_r entry.fracMap entry.valSym entry.origTy hp1)
    · exact Or.inr (sds_mem_symBInnerLoans_of_symBInnerFracSumCore_pos krate [.erased] ℓ_r entry.inner entry.valSym entry.origTy (by grind))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sds_rat_sum_unique_mem {α : Type _} [DecidableEq α] (a₀ : α) (q : Rat) :
    ∀ {xs : List α}, xs.Nodup → a₀ ∈ xs →
      (xs.map fun a => if a == a₀ then q else (0 : Rat)).sum = q := by
  intro xs hnd hm; induction xs with
  | nil => cases hm
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [sm_rat_sum_eq_zero xs _ fun y hy => by simp [beq_false_of_ne (fun h => hnd.1 (h ▸ hy))]]; simp
    · simp [beq_false_of_ne (fun h => hnd.1 (h ▸ htl)), ih hnd.2 htl]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sds_rat_sum_map_add {α : Type _} (xs : List α) (f g : α → Rat) :
    (xs.map fun a => f a + g a).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sds_typedValShrFracSum_filter_eq_L (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) (R : List RegionVar) (xs : List LLBC.Loan) (hnd : xs.Nodup) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      (∀ ℓ_r, 0 < typedValShrFracSum krate id R F ℓ_r v τ → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
      (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r v τ else 0).sum =
        typedValShrFracSum krate L R F ℓ_p v τ := by
  intro F v τ hcov
  induction v using SymVal.ind generalizing F τ with
  | borrowShr ℓ₀ _ =>
    rw [typedValShrFracSum.eq_def]
    cases hst : ovsStripPatterns τ with
    | ref ρ₀ _ rk =>
      cases rk with
      | Mut => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; { rfl }
      | Shared =>
        dsimp only; by_cases hc : R.contains ρ₀ = true ∧ L ℓ₀ = ℓ_p
        · have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.borrowShr ℓ₀ _) τ else 0) =
              xs.map fun ℓ_r => if ℓ_r == ℓ₀ then optQpVal (F.get? [] ℓ₀) else 0 := by
            refine List.map_congr_left fun ℓ_r _ => ?_
            rw [typedValShrFracSum.eq_def, hst]; dsimp only
            by_cases h1 : ℓ_r = ℓ₀
            · subst h1; simp [hc.1, hc.2]
            · simp [beq_false_of_ne h1, hc.1]; split <;> rfl
          rw [heq]; simp only [hc.1, hc.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          by_cases hpos : 0 < optQpVal (F.get? [] ℓ₀)
          · exact sds_rat_sum_unique_mem ℓ₀ _ hnd (hcov ℓ₀ (by rw [typedValShrFracSum.eq_def, hst]; simp [hc.1, hpos]) hc.2)
          · have hz : optQpVal (F.get? [] ℓ₀) = 0 := by cases hq : F.get? [] ℓ₀ with | none => rfl | some q => exfalso; exact hpos q.2
            rw [hz]; exact sm_rat_sum_eq_zero xs _ fun _ _ => by split <;> rfl
        · have hcond : (R.contains ρ₀ && (L ℓ₀ == ℓ_p)) = false :=
            Bool.eq_false_iff.mpr fun h => hc (by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h)
          rw [hcond]; dsimp only
          exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by
            rw [typedValShrFracSum.eq_def, hst]; dsimp only
            by_cases h1 : ℓ_r = ℓ₀
            · subst h1; by_cases hL : L ℓ_r = ℓ_p
              · simp [Bool.eq_false_iff.mpr fun hr => hc ⟨hr, hL⟩]
              · simp [beq_false_of_ne hL]
            · simp [beq_false_of_ne h1]; split <;> rfl
    | _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; { rfl }
  | box inner ih =>
    rw [typedValShrFracSum.eq_def]
    cases hst : ovsStripPatterns τ with
    | box innerTy =>
      have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.box inner) τ else 0) =
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F.atInner ℓ_r inner innerTy else 0) :=
        List.map_congr_left fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; { rfl }
      rw [heq]; exact ih F.atInner innerTy fun ℓ_r hp hL => hcov ℓ_r (by rw [typedValShrFracSum.eq_def, hst]; exact hp) hL
    | _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; { rfl }
  | tuple fs ih =>
    have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' t', (∀ ℓ_r, 0 < typedValShrFracSum krate id R F' ℓ_r g t' → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F' ℓ_r g t' else 0).sum =
            typedValShrFracSum krate L R F' ℓ_p g t') →
        (∀ ℓ_r, 0 < typedValShrFracSumList krate id R F ℓ_r k gs τs → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
        (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r k gs τs else 0).sum =
          typedValShrFracSumList krate L R F ℓ_p k gs τs := by
      intro k gs τs hih hlc; induction gs generalizing k τs with
      | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] <;> exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; { rfl }
      | cons g gs ihg => cases τs with
        | nil => rw [typedValShrFracSumList.eq_def]; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; { rfl }
        | cons t ts =>
          rw [typedValShrFracSumList.eq_def]
          have ha := fun ℓ_r => typedValShrFracSum_nonneg krate id R ℓ_r g (F.atIdx k) t
          have hb := fun ℓ_r => sds_typedValShrFracSumList_nonneg krate R ℓ_r (k + 1) gs ts F
          have h1 := hih g (.head _) (F.atIdx k) t fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := hb ℓ_r; grind) hL
          have h2 := ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := ha ℓ_r; grind) hL
          rw [← h1, ← h2, ← sds_rat_sum_map_add]; congr 1; refine List.map_congr_left fun ℓ_r _ => ?_
          by_cases hL : L ℓ_r = ℓ_p <;> simp [hL, typedValShrFracSumList.eq_def]
    rw [typedValShrFracSum.eq_def]; cases hst : ovsStripPatterns τ with
    | tuple τs =>
      have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.tuple fs) τ else 0) =
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r 0 fs τs else 0) :=
        List.map_congr_left fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; { rfl }
      rw [heq]; exact hlist 0 fs τs ih fun ℓ_r hp hL => hcov ℓ_r (by rw [typedValShrFracSum.eq_def, hst]; exact hp) hL
    | adt id rs ts cs trs =>
      dsimp only; cases hsf : structFieldSymTys? krate id rs ts cs trs with
      | none => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst]; simp [hsf] }; { rfl }
      | some fTys =>
        have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.tuple fs) τ else 0) =
            (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r 0 fs fTys else 0) :=
          List.map_congr_left fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst]; simp [hsf] }; { rfl }
        rw [heq]; exact hlist 0 fs fTys ih fun ℓ_r hp hL => hcov ℓ_r (by rw [typedValShrFracSum.eq_def, hst]; simp [hsf, hp]) hL
    | _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; { rfl }
  | variant tyId vid disc fs ih =>
    have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' t', (∀ ℓ_r, 0 < typedValShrFracSum krate id R F' ℓ_r g t' → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F' ℓ_r g t' else 0).sum =
            typedValShrFracSum krate L R F' ℓ_p g t') →
        (∀ ℓ_r, 0 < typedValShrFracSumList krate id R F ℓ_r k gs τs → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
        (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r k gs τs else 0).sum =
          typedValShrFracSumList krate L R F ℓ_p k gs τs := by
      intro k gs τs hih hlc; induction gs generalizing k τs with
      | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] <;> exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; { rfl }
      | cons g gs ihg => cases τs with
        | nil => rw [typedValShrFracSumList.eq_def]; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; { rfl }
        | cons t ts =>
          rw [typedValShrFracSumList.eq_def]
          have ha := fun ℓ_r => typedValShrFracSum_nonneg krate id R ℓ_r g (F.atIdx k) t
          have hb := fun ℓ_r => sds_typedValShrFracSumList_nonneg krate R ℓ_r (k + 1) gs ts F
          have h1 := hih g (.head _) (F.atIdx k) t fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := hb ℓ_r; grind) hL
          have h2 := ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := ha ℓ_r; grind) hL
          rw [← h1, ← h2, ← sds_rat_sum_map_add]; congr 1; refine List.map_congr_left fun ℓ_r _ => ?_
          by_cases hL : L ℓ_r = ℓ_p <;> simp [hL, typedValShrFracSumList.eq_def]
    rw [typedValShrFracSum.eq_def]; cases hst : ovsStripPatterns τ with
    | adt tyId' rs ts cs trs =>
      dsimp only; split
      · rename_i htid; cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst]; simp [htid, hen] }; { rfl }
        | some vTys =>
          have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.variant tyId vid disc fs) τ else 0) =
              (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r 0 fs vTys else 0) :=
            List.map_congr_left fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst]; simp [htid, hen] }; { rfl }
          rw [heq]; exact hlist 0 fs vTys ih fun ℓ_r hp hL => hcov ℓ_r (by rw [typedValShrFracSum.eq_def, hst]; simp [htid, hen, hp]) hL
      · rename_i htid; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst]; simp [htid] }; { rfl }
    | _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; { rfl }
  | array _ es ih =>
    have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' t', (∀ ℓ_r, 0 < typedValShrFracSum krate id R F' ℓ_r g t' → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F' ℓ_r g t' else 0).sum =
            typedValShrFracSum krate L R F' ℓ_p g t') →
        (∀ ℓ_r, 0 < typedValShrFracSumList krate id R F ℓ_r k gs τs → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
        (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r k gs τs else 0).sum =
          typedValShrFracSumList krate L R F ℓ_p k gs τs := by
      intro k gs τs hih hlc; induction gs generalizing k τs with
      | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] <;> exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; { rfl }
      | cons g gs ihg => cases τs with
        | nil => rw [typedValShrFracSumList.eq_def]; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; { rfl }
        | cons t ts =>
          rw [typedValShrFracSumList.eq_def]
          have ha := fun ℓ_r => typedValShrFracSum_nonneg krate id R ℓ_r g (F.atIdx k) t
          have hb := fun ℓ_r => sds_typedValShrFracSumList_nonneg krate R ℓ_r (k + 1) gs ts F
          have h1 := hih g (.head _) (F.atIdx k) t fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := hb ℓ_r; grind) hL
          have h2 := ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := ha ℓ_r; grind) hL
          rw [← h1, ← h2, ← sds_rat_sum_map_add]; congr 1; refine List.map_congr_left fun ℓ_r _ => ?_
          by_cases hL : L ℓ_r = ℓ_p <;> simp [hL, typedValShrFracSumList.eq_def]
    rw [typedValShrFracSum.eq_def]; cases hst : ovsStripPatterns τ with
    | array elemTy' _ =>
      have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.array _ es) τ else 0) =
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r 0 es _ else 0) :=
        List.map_congr_left fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; { rfl }
      rw [heq]; exact hlist 0 es _ ih fun ℓ_r hp hL => hcov ℓ_r (by rw [typedValShrFracSum.eq_def, hst]; exact hp) hL
    | _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; { rfl }
  | slice _ es ih =>
    have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
        (∀ g ∈ gs, ∀ F' t', (∀ ℓ_r, 0 < typedValShrFracSum krate id R F' ℓ_r g t' → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F' ℓ_r g t' else 0).sum =
            typedValShrFracSum krate L R F' ℓ_p g t') →
        (∀ ℓ_r, 0 < typedValShrFracSumList krate id R F ℓ_r k gs τs → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
        (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r k gs τs else 0).sum =
          typedValShrFracSumList krate L R F ℓ_p k gs τs := by
      intro k gs τs hih hlc; induction gs generalizing k τs with
      | nil => cases τs <;> rw [typedValShrFracSumList.eq_def] <;> exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; { rfl }
      | cons g gs ihg => cases τs with
        | nil => rw [typedValShrFracSumList.eq_def]; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSumList.eq_def] }; { rfl }
        | cons t ts =>
          rw [typedValShrFracSumList.eq_def]
          have ha := fun ℓ_r => typedValShrFracSum_nonneg krate id R ℓ_r g (F.atIdx k) t
          have hb := fun ℓ_r => sds_typedValShrFracSumList_nonneg krate R ℓ_r (k + 1) gs ts F
          have h1 := hih g (.head _) (F.atIdx k) t fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := hb ℓ_r; grind) hL
          have h2 := ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) fun ℓ_r hp hL => hlc ℓ_r (by rw [typedValShrFracSumList.eq_def]; have := ha ℓ_r; grind) hL
          rw [← h1, ← h2, ← sds_rat_sum_map_add]; congr 1; refine List.map_congr_left fun ℓ_r _ => ?_
          by_cases hL : L ℓ_r = ℓ_p <;> simp [hL, typedValShrFracSumList.eq_def]
    rw [typedValShrFracSum.eq_def]; cases hst : ovsStripPatterns τ with
    | slice elemTy' =>
      have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.slice _ es) τ else 0) =
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r 0 es _ else 0) :=
        List.map_congr_left fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; { rfl }
      rw [heq]; exact hlist 0 es _ ih fun ℓ_r hp hL => hcov ℓ_r (by rw [typedValShrFracSum.eq_def, hst]; exact hp) hL
    | array elemTy' _ =>
      have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSum krate id R F ℓ_r (.slice _ es) τ else 0) =
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then typedValShrFracSumList krate id R F ℓ_r 0 es _ else 0) :=
        List.map_congr_left fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; { rfl }
      rw [heq]; exact hlist 0 es _ ih fun ℓ_r hp hL => hcov ℓ_r (by rw [typedValShrFracSum.eq_def, hst]; exact hp) hL
    | _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def, hst] }; { rfl }
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowMut _ _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [typedValShrFracSum.eq_def] }; { rfl }

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sds_symBInnerFracSumCore_filter_eq_L (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) (R : List RegionVar) (xs : List LLBC.Loan) (hnd : xs.Nodup) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      (∀ ℓ_r, 0 < symBInnerFracSumCore krate id R ℓ_r snap v_sym τ → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
      (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r snap v_sym τ else 0).sum =
        symBInnerFracSumCore krate L R ℓ_p snap v_sym τ := by
  intro snap v_sym τ hcov
  induction snap using SymBInnerSnap.ind generalizing v_sym τ with
  | none => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def] }; { rfl }
  | shr v_in F_in sub _ _ _ ih =>
    rw [symBInnerFracSumCore.eq_def]; cases hst : ovsStripPatterns τ with
    | ref _ innerTy rk =>
      cases rk with
      | Mut => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; { rfl }
      | Shared =>
        dsimp only
        have ha := fun ℓ_r => typedValShrFracSum_nonneg krate id R ℓ_r v_in F_in innerTy
        have hb := fun ℓ_r => symBInnerFracSumCore_nonneg krate id R ℓ_r sub v_in innerTy
        have h1 := sds_typedValShrFracSum_filter_eq_L krate L ℓ_p R xs hnd F_in v_in innerTy fun ℓ_r hp hL =>
          hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; have := hb ℓ_r; grind) hL
        have h2 := ih v_in innerTy fun ℓ_r hp hL =>
          hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; have := ha ℓ_r; grind) hL
        rw [← h1, ← h2, ← sds_rat_sum_map_add]; congr 1; refine List.map_congr_left fun ℓ_r _ => ?_
        by_cases hL : L ℓ_r = ℓ_p <;> simp [hL, symBInnerFracSumCore.eq_def, hst]
    | _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; { rfl }
  | fields ss ih =>
    have hlist : ∀ (ss' : List SymBInnerSnap) (fs' : List SymVal) (τs' : List SymTy),
        (∀ s ∈ ss', ∀ v_s t_s, (∀ ℓ_r, 0 < symBInnerFracSumCore krate id R ℓ_r s v_s t_s → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
          (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r s v_s t_s else 0).sum =
            symBInnerFracSumCore krate L R ℓ_p s v_s t_s) →
        (∀ ℓ_r, 0 < symBInnerFracSumListCore krate id R ℓ_r ss' fs' τs' → L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
        (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumListCore krate id R ℓ_r ss' fs' τs' else 0).sum =
          symBInnerFracSumListCore krate L R ℓ_p ss' fs' τs' := by
      intro ss' fs' τs' hih hlc; induction ss' generalizing fs' τs' with
      | nil => cases fs' <;> cases τs' <;> rw [symBInnerFracSumListCore.eq_def] <;> exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumListCore.eq_def] }; { rfl }
      | cons s ss₀ ihs => cases fs' with
        | nil => rw [symBInnerFracSumListCore.eq_def]; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumListCore.eq_def] }; { rfl }
        | cons f fs₀ => cases τs' with
          | nil => rw [symBInnerFracSumListCore.eq_def]; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumListCore.eq_def] }; { rfl }
          | cons t ts₀ =>
            rw [symBInnerFracSumListCore.eq_def]
            have ha := fun ℓ_r => symBInnerFracSumCore_nonneg krate id R ℓ_r s f t
            have hb := fun ℓ_r => symBInnerFracSumListCore_nonneg krate id R ℓ_r ss₀ fs₀ ts₀
            have h1 := hih s (.head _) f t fun ℓ_r hp hL => hlc ℓ_r (by rw [symBInnerFracSumListCore.eq_def]; have := hb ℓ_r; grind) hL
            have h2 := ihs fs₀ ts₀ (fun z hz => hih z (.tail _ hz)) fun ℓ_r hp hL => hlc ℓ_r (by rw [symBInnerFracSumListCore.eq_def]; have := ha ℓ_r; grind) hL
            rw [← h1, ← h2, ← sds_rat_sum_map_add]; congr 1; refine List.map_congr_left fun ℓ_r _ => ?_
            by_cases hL : L ℓ_r = ℓ_p <;> simp [hL, symBInnerFracSumListCore.eq_def]
    rw [symBInnerFracSumCore.eq_def]
    cases hv : v_sym <;> cases hst : ovsStripPatterns τ
    all_goals try exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def]; simp [hv, hst] }; { rfl }
    · rename_i inner innerTy; cases ss with
      | nil => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; { rfl }
      | cons s ss' => cases ss' with
        | nil =>
          have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields [s]) (.box inner) τ else 0) =
              (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r s inner innerTy else 0) :=
            List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; { rfl }
          rw [heq]; exact ih s (.head _) inner innerTy fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; exact hp) hL
        | cons _ _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; { rfl }
    · rename_i _ inner _ innerTy rk; cases rk with
      | Shared => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; { rfl }
      | Mut => cases ss with
        | nil => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; { rfl }
        | cons s ss' => cases ss' with
          | nil =>
            have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields [s]) (.borrowMut _ inner) τ else 0) =
                (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r s inner innerTy else 0) :=
              List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; { rfl }
            rw [heq]; exact ih s (.head _) inner innerTy fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; exact hp) hL
          | cons _ _ => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst] }; { rfl }
    · rename_i fs τs; dsimp only; split
      · rename_i hlen
        have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.tuple fs) τ else 0) =
            (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumListCore krate id R ℓ_r ss fs τs else 0) :=
          List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; { rfl }
        rw [heq]; exact hlist ss fs τs ih fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen, hp]) hL
      · rename_i hlen; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; { rfl }
    · rename_i fs id rs ts cs trs; dsimp only; cases hsf : structFieldSymTys? krate id rs ts cs trs with
      | none => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [hsf] }; { rfl }
      | some fTys =>
        dsimp only; split
        · rename_i hlen
          have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.tuple fs) τ else 0) =
              (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumListCore krate id R ℓ_r ss fs fTys else 0) :=
            List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [hsf]; simp [hlen] }; { rfl }
          rw [heq]; exact hlist ss fs fTys ih fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [hsf]; simp [hlen, hp]) hL
        · rename_i hlen; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [hsf]; simp [hlen] }; { rfl }
    · rename_i tyId vid disc fs tyId' rs ts cs trs; dsimp only; split
      · rename_i htid; cases hen : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
        | none => exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [htid]; dsimp only; rw [hen] }; { rfl }
        | some vTys =>
          dsimp only; split
          · rename_i hlen
            have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.variant tyId vid disc fs) τ else 0) =
                (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumListCore krate id R ℓ_r ss fs vTys else 0) :=
              List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [htid]; dsimp only; rw [hen]; simp [hlen] }; { rfl }
            rw [heq]; exact hlist ss fs vTys ih fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [htid]; dsimp only; rw [hen]; simp [hlen, hp]) hL
          · rename_i hlen; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; dsimp only; rw [htid]; dsimp only; rw [hen]; simp [hlen] }; { rfl }
      · rename_i htid; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [htid] }; { rfl }
    · rename_i _ es elemTy' _; dsimp only; split
      · rename_i hlen
        have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.array _ es) τ else 0) =
            (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumListCore krate id R ℓ_r ss es _ else 0) :=
          List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; { rfl }
        rw [heq]; exact hlist ss es _ ih fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen, hp]) hL
      · rename_i hlen; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; { rfl }
    · rename_i _ es elemTy' _; dsimp only; split
      · rename_i hlen
        have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.slice _ es) τ else 0) =
            (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumListCore krate id R ℓ_r ss es _ else 0) :=
          List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; { rfl }
        rw [heq]; exact hlist ss es _ ih fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen, hp]) hL
      · rename_i hlen; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; { rfl }
    · rename_i _ es elemTy'; dsimp only; split
      · rename_i hlen
        have heq : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id R ℓ_r (.fields ss) (.slice _ es) τ else 0) =
            (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then symBInnerFracSumListCore krate id R ℓ_r ss es _ else 0) :=
          List.map_congr_left fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; { rfl }
        rw [heq]; exact hlist ss es _ ih fun ℓ_r hp hL => hcov ℓ_r (by rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen, hp]) hL
      · rename_i hlen; exact sm_rat_sum_eq_zero xs _ fun ℓ_r _ => by split; { rw [symBInnerFracSumCore.eq_def, hst]; simp [hlen] }; { rfl }

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sds_stateShrFracSumSym_nonneg (owns₀ : LLBC.Loan → Bool) (krate : Crate)
    (Ω : SymState) (Γ_symB : SymBValEnv) (F_loc : LocalId → BorShrFracMap)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_r : LLBC.Loan) (complSyms : List SymId) :
    0 ≤ stateShrFracSumSym owns₀ krate Ω Γ_symB F_loc F_anon F_abs ℓ_r complSyms := by
  unfold stateShrFracSumSym stateShrFracSumPhys
  refine Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg ?_ ?_) ?_) ?_
  · exact sm_rat_sum_nonneg_loc _ _ fun ⟨_, s⟩ _ => by cases s with | dead _ => exact Rat.le_refl | live _ => exact Rat.add_nonneg (valShrFracSum_nonneg ..) (valSymBShrFracSum_nonneg ..)
  · exact sm_rat_sum_nonneg_loc _ _ fun _ _ => Rat.add_nonneg (valShrFracSum_nonneg ..) (valSymBShrFracSum_nonneg ..)
  · exact sm_rat_sum_nonneg_loc _ _ fun _ _ => Rat.add_nonneg (Rat.add_nonneg (absEntriesShrFracSum_nonneg ..) (absProjBorrowsShrFracSum_nonneg ..)) (absEntriesSymBShrFracSum_nonneg ..)
  · exact sm_rat_sum_nonneg_loc _ _ fun σ _ => by cases Γ_symB.get? σ with | none => exact Rat.le_refl | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg ..) (symBInnerFracSum_nonneg ..)

private theorem sds_absRem_deposit_list_by_root
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω Ω' : SymState}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {complSyms : List SymId}
    {cancelledSym : LLBC.Loan → Rat}
    (f : LLBC.Loan → Rat) (hf_nn : ∀ ℓ_r, 0 ≤ f ℓ_r)
    (hcons : ∀ ℓ_r,
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω' Γ_symB F_loc F_anon F_abs' ℓ_r [] +
        cancelledSym ℓ_r + f ℓ_r =
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) env.krate Ω Γ_symB F_loc F_anon F_abs ℓ_r complSyms +
        cancelledSym ℓ_r) :
    ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)),
      (∀ e ∈ xs, ∃ A' ∈ Ω'.abs, A'.id = e.aid ∧ ∃ sn, .loanShr e.ℓ_root sn ∈ A'.entries) →
      (∀ e ∈ xs, ∀ A ∈ Ω'.abs, A.id = e.aid → A.canEnd = true → ∀ q, shrReqsLookup (shrReqs e.aid) e.ℓ_root = some q → q = e.q_tot) →
      ([∗list] ℓ_r ∈ xs.map (·.ℓ_root), smOptPinTokByRoot L S γt ℓ_r (f ℓ_r)) -∗
      ([∗list] e ∈ xs, e.retTok) -∗
      ∃ xs' : List (AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon F_abs' shrReqs [] cancelledSym),
        ⌜xs'.map (·.ℓ_root) = xs.map (·.ℓ_root) ∧
          (∀ e' ∈ xs', ∃ e ∈ xs, e'.aid = e.aid ∧ e'.ℓ_root = e.ℓ_root ∧
            e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin)⌝ ∗
        ([∗list] e' ∈ xs', e'.retTok)
  | [], _, _ => by
    iintro _ _; iexists []
    isplitr; · ipureintro; exact ⟨rfl, fun _ h => by cases h⟩
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | e :: xs, hhost, hqt => by
    iintro Htoks Hrets
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hrets with ⟨He, Htl⟩
    rw [List.map_cons]; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Htoks with ⟨Hpin_tok, Htoks_tl⟩
    icases sds_absRem_deposit_list_by_root f hf_nn hcons xs (fun z hz => hhost z (.tail _ hz)) (fun z hz => hqt z (.tail _ hz))
        $$ Htoks_tl Htl with ⟨%xs', %⟨hmr, hsub⟩, Hxs'⟩
    by_cases hpos : 0 < f e.ℓ_root
    · let q_add : Qp := ⟨f e.ℓ_root, hpos⟩
      have hpin_eq : smOptPinTokByRoot L S γt e.ℓ_root (f e.ℓ_root) = e.pin.tokOf γt q_add e.ℓ_phys := by
        unfold smOptPinTokByRoot smOptPinTokByPhys; simp only [hpos, ↓reduceDIte, e.hL, e.hS]; rfl
      let e' : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon F_abs' shrReqs [] cancelledSym :=
        { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
          q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add), q_tot := e.q_tot
          hosted := hhost e (.head _), hL := e.hL, hS := e.hS, hq_tot := hqt e (.head _), hscaledQtot := e.hscaledQtot
          hsum := by have hs := e.hsum; have hc := hcons e.ℓ_root; cases hqr : e.q_ret <;> simp [hqr, optQpVal, q_add] at hs ⊢ <;> grind }
      iexists (e' :: xs')
      isplitr
      · ipureintro; refine ⟨congrArg (e.ℓ_root :: ·) hmr, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | htl
        · exact ⟨e, .head _, rfl, rfl, rfl, rfl⟩
        · obtain ⟨e₀, he₀, hm⟩ := hsub z htl; exact ⟨e₀, .tail _ he₀, hm⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr [Hxs']
      · irevert Hpin_tok He; unfold AbsShrLoanLedgerEntry.retTok; dsimp only [e']; rw [hpin_eq]; iintro Hpin_tok He
        cases hqr : e.q_ret with
        | none => iexact Hpin_tok
        | some q => dsimp only; iapply ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q q_add).2; iframe He Hpin_tok
      · iexact Hxs'
    · have hf0 : f e.ℓ_root = 0 := sm_optPinTok_nonneg_of_not_pos (hf_nn e.ℓ_root) hpos
      let e' : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω' F_loc F_anon F_abs' shrReqs [] cancelledSym :=
        { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin
          q_ret := e.q_ret, q_tot := e.q_tot
          hosted := hhost e (.head _), hL := e.hL, hS := e.hS, hq_tot := hqt e (.head _), hscaledQtot := e.hscaledQtot
          hsum := by have hs := e.hsum; have hc := hcons e.ℓ_root; rw [hf0, Rat.add_zero] at hc; rw [hc]; exact hs }
      iexists (e' :: xs')
      isplitr
      · ipureintro; refine ⟨congrArg (e.ℓ_root :: ·) hmr, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | htl
        · exact ⟨e, .head _, rfl, rfl, rfl, rfl⟩
        · obtain ⟨e₀, he₀, hm⟩ := hsub z htl; exact ⟨e₀, .tail _ he₀, hm⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [He]; · irevert He; unfold AbsShrLoanLedgerEntry.retTok; dsimp only [e']; iintro He; iexact He
      · iexact Hxs'

private theorem sds_extract?_loanShr_containsBorrowShrRes (ℓ_drop : LLBC.Loan) :
    ∀ (C : SymValCtx) (v : SymVal) {ℓ' : LLBC.Loan} {snap : SymVal},
      C.extract? v = some (.loanShr ℓ' snap) → snap.containsBorrowShrRes ℓ_drop = true →
      v.containsBorrowShrRes ℓ_drop = true
  | .hole, v, _, snap, h, hs => by simp only [SymValCtx.extract?_hole, Option.some.injEq] at h; subst h; simpa [SymVal.containsBorrowShrRes] using hs
  | .box C, v, ℓ', snap, h, hs => by cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction; simpa [SymVal.containsBorrowShrRes] using sds_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ h hs
  | .borrowMut _ C, v, ℓ', snap, h, hs => by cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction; split at h <;> try contradiction; simpa [SymVal.containsBorrowShrRes] using sds_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ h hs
  | .loanShr _ C, v, ℓ', snap, h, hs => by cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction; split at h <;> try contradiction; simpa [SymVal.containsBorrowShrRes] using sds_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ h hs
  | .tuple pre C post, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h <;> try contradiction
    rcases h with ⟨mid, rfl, hm⟩; simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, sds_extract?_loanShr_containsBorrowShrRes ℓ_drop C mid hm hs⟩
  | .variant _ _ _ pre C post, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction; split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h; rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, sds_extract?_loanShr_containsBorrowShrRes ℓ_drop C mid hm hs⟩
  | .array _ pre C post, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction; split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h; rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, sds_extract?_loanShr_containsBorrowShrRes ℓ_drop C mid hm hs⟩
  | .slice _ pre C post, v, ℓ', snap, h, hs => by
    cases v <;> simp only [SymValCtx.extract?] at h <;> try contradiction; split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h; rcases h with ⟨mid, rfl, hm⟩
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨mid, by simp, sds_extract?_loanShr_containsBorrowShrRes ℓ_drop C mid hm hs⟩

private theorem sds_readTarget_loanShr_containsBorrowShrRes {Ω : SymState} {t : SymReadTarget}
    {ℓ' ℓ_drop : LLBC.Loan} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some (.loanShr ℓ' snap))
    (hs : snap.containsBorrowShrRes ℓ_drop = true) :
    Ω.containsBorrowShrRes ℓ_drop := by
  cases t with
  | symHole h =>
    cases h with
    | localHole x C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i s; cases s <;> simp only at hr <;> try contradiction
      exact Or.inl ⟨x, _, hx, sds_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ hr hs⟩
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      exact Or.inr (Or.inl ⟨u, _, hu, sds_extract?_loanShr_containsBorrowShrRes ℓ_drop C _ hr hs⟩)
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
    have hc := sds_extract?_loanShr_containsBorrowShrRes ℓ_drop C v hex hs
    refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
    cases e with
    | borrowMut _ _ | loanShr _ _ => simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv; simpa [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes] using hc
    | _ => simp [AbsProjEntry.val?] at hv
  | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht

private theorem sds_complSymsShrFracSum_filter_eq_L (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) (xs : List LLBC.Loan) (hnd : xs.Nodup) :
    ∀ complSyms : List SymId,
      (∀ σ ∈ complSyms, ∀ ℓ_r,
        0 < (match Γ_symB.get? σ with
          | some entry => typedValShrFracSum krate id [.erased] entry.fracMap ℓ_r entry.valSym entry.origTy +
              symBInnerFracSum krate id [.erased] ℓ_r entry
          | none => 0) →
        L ℓ_r = ℓ_p → ℓ_r ∈ xs) →
      (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then complSymsShrFracSum krate Γ_symB id ℓ_r complSyms else 0).sum =
        complSymsShrFracSum krate Γ_symB L ℓ_p complSyms
  | [], _ => sm_rat_sum_eq_zero xs _ fun _ _ => by split; { simp [complSymsShrFracSum] }; { rfl }
  | σ :: rest, hcov => by
    have hhd : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then
        (match Γ_symB.get? σ with
         | some entry => typedValShrFracSum krate id [.erased] entry.fracMap ℓ_r entry.valSym entry.origTy +
             symBInnerFracSum krate id [.erased] ℓ_r entry
         | none => 0) else 0).sum =
        (match Γ_symB.get? σ with
         | some entry => typedValShrFracSum krate L [.erased] entry.fracMap ℓ_p entry.valSym entry.origTy +
             symBInnerFracSum krate L [.erased] ℓ_p entry
         | none => 0) := by
      cases hg : Γ_symB.get? σ with
      | none => exact sm_rat_sum_eq_zero xs _ fun _ _ => by split <;> rfl
      | some entry =>
        have ha := fun ℓ_r => typedValShrFracSum_nonneg krate id [.erased] ℓ_r entry.valSym entry.fracMap entry.origTy
        have hb := fun ℓ_r => symBInnerFracSum_nonneg krate id [.erased] ℓ_r entry
        have h1 := sds_typedValShrFracSum_filter_eq_L krate L ℓ_p [.erased] xs hnd entry.fracMap entry.valSym entry.origTy fun ℓ_r hp hL =>
          hcov σ (.head _) ℓ_r (by simp [hg]; have := hb ℓ_r; grind) hL
        have h2 := sds_symBInnerFracSumCore_filter_eq_L krate L ℓ_p [.erased] xs hnd entry.inner entry.valSym entry.origTy fun ℓ_r hp hL =>
          hcov σ (.head _) ℓ_r (by simp [hg]; have := ha ℓ_r; grind) hL
        rw [← h1, ← h2]
        have hsplit : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then
              (match Γ_symB.get? σ with
               | some entry => typedValShrFracSum krate id [.erased] entry.fracMap ℓ_r entry.valSym entry.origTy +
                   symBInnerFracSum krate id [.erased] ℓ_r entry
               | none => 0) else 0) =
            (xs.map fun ℓ_r =>
              (if L ℓ_r == ℓ_p then typedValShrFracSum krate id [.erased] entry.fracMap ℓ_r entry.valSym entry.origTy else 0) +
              (if L ℓ_r == ℓ_p then symBInnerFracSumCore krate id [.erased] ℓ_r entry.inner entry.valSym entry.origTy else 0)) := by
          refine List.map_congr_left fun x _ => ?_
          rw [hg]; by_cases hL : L x = ℓ_p <;> simp [hL, symBInnerFracSum]
        rw [hsplit, sds_rat_sum_map_add]
    have htl := sds_complSymsShrFracSum_filter_eq_L krate Γ_symB L ℓ_p xs hnd rest
      fun s hs => hcov s (.tail _ hs)
    have hadd : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then complSymsShrFracSum krate Γ_symB id ℓ_r (σ :: rest) else 0).sum =
        (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then
          (match Γ_symB.get? σ with
           | some entry => typedValShrFracSum krate id [.erased] entry.fracMap ℓ_r entry.valSym entry.origTy +
               symBInnerFracSum krate id [.erased] ℓ_r entry
           | none => 0) else 0).sum +
        (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then complSymsShrFracSum krate Γ_symB id ℓ_r rest else 0).sum := by
      have hsplit : (xs.map fun ℓ_r => if L ℓ_r == ℓ_p then complSymsShrFracSum krate Γ_symB id ℓ_r (σ :: rest) else 0) =
          (xs.map fun ℓ_r =>
            (if L ℓ_r == ℓ_p then
              (match Γ_symB.get? σ with
               | some entry => typedValShrFracSum krate id [.erased] entry.fracMap ℓ_r entry.valSym entry.origTy +
                   symBInnerFracSum krate id [.erased] ℓ_r entry
               | none => 0) else 0) +
            (if L ℓ_r == ℓ_p then complSymsShrFracSum krate Γ_symB id ℓ_r rest else 0)) := by
        refine List.map_congr_left fun x _ => ?_
        by_cases hL : L x = ℓ_p <;> simp [hL, complSymsShrFracSum]
      rw [hsplit, sds_rat_sum_map_add]
    rw [hadd, hhd, htl]; simp only [complSymsShrFracSum, List.map_cons, List.sum_cons]

private theorem sds_extRetired_append_by_root
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (relays : List (CallRelayLedgerEntry T GF Eff pc S L γt))
    (f : LLBC.Loan → Rat) :
    ∀ (roots : List LLBC.Loan)
      (ret0 : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)),
      ([∗list] ℓ_r ∈ roots, smOptPinTokByRoot L S γt ℓ_r (f ℓ_r)) -∗
      ([∗list] r ∈ ret0, CharonExtRetEntryProp relays r) -∗
      ∃ ret' : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc),
        ⌜(∀ r ∈ ret0, r ∈ ret') ∧ (∀ r ∈ ret', r ∈ ret0 ∨ S.get? r.2.1 = some r.2.2.2)⌝ ∗
        ([∗list] r ∈ ret', CharonExtRetEntryProp relays r)
  | [], ret0 => by
    iintro _ Hret; iexists ret0
    isplitr; · { ipureintro; exact ⟨fun _ h => h, fun _ h => Or.inl h⟩ }
    iexact Hret
  | ℓ_r :: rest, ret0 => by
    iintro Htoks Hret
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Htoks with ⟨Hh, Ht⟩
    by_cases hpos : 0 < f ℓ_r
    · irevert Hh; unfold smOptPinTokByRoot smOptPinTokByPhys; simp only [hpos, ↓reduceDIte]
      cases hS : S.get? (L ℓ_r) with
      | none => iintro %hf; cases hf
      | some pin =>
        iintro Hh
        icases sds_extRetired_append_by_root L S γt relays f rest ((ℓ_r, L ℓ_r, ⟨f ℓ_r, hpos⟩, pin) :: ret0) $$ Ht
          [Hh Hret] with ⟨%ret', %⟨hsub, hnew⟩, Hret'⟩
        · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [Hh]; { unfold CharonExtRetEntryProp; ileft; iexact Hh }; { iexact Hret }
        · iexists ret'; isplitr
          · ipureintro; refine ⟨fun r hr => hsub r (.tail _ hr), fun r hr => ?_⟩
            rcases hnew r hr with hmem | hpin
            · rcases List.mem_cons.mp hmem with rfl | htl
              · exact Or.inr hS
              · exact Or.inl htl
            · exact Or.inr hpin
          · iexact Hret'
    · ihave Hgo := sds_extRetired_append_by_root L S γt relays f rest ret0 $$ Ht Hret
      iexact Hgo

/-- Phase-2 unconditional soundness of `.absEndSharedLoanDrop aid idx`, draining `wit.complSyms`
    (`ComplSymsTokBag`) to `[]` and branching on `wit.callShrBag.cancelledFracSym ℓ == 0`
    (`extShrRetired` push vs `CallRelayLedgerEntry` push onto `bag'.relays`). -/
theorem StateRelSound_absEndSharedLoanDrop_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    {aid : AbsId} {idx : Nat}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.absEndSharedLoanDrop aid idx) Ω')
    (hExtPin : ∀ (wit : CharonStateWit sc γt Ω env_exec)
      {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal} {pre suf : List AbsProjEntry}
      (F_abs' : AbsId → List AbsEntryFrac)
      (extShrRetired' : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag →
      Ω.findAbs? aid = some A →
      A.entries = pre ++ [.loanShr ℓ snap] ++ suf →
      Ω' = Ω.updateAbsEntries aid (pre ++ suf) →
      F_abs' = (fun id => if id == A.id then
        (wit.F_abs A.id).take pre.length ++ (wit.F_abs A.id).drop (pre.length + 1) else wit.F_abs id) →
      (∀ r ∈ wit.extShrRetired, r ∈ extShrRetired') →
      (∀ r ∈ extShrRetired', r ∈ wit.extShrRetired ∨ wit.S.get? r.2.1 = some r.2.2.2) →
      (∃ (q_tot : Qp) (pin : ShrLoanPinEntry T GF Eff pc),
        wit.S.get? (wit.L ℓ) = some pin ∧
        (pin.isScaledHi = true → q_tot = 1) ∧
        ((ℓ, wit.L ℓ, q_tot, pin) ∈ extShrRetired' ∨ pin.isCallRetHi = true)) →
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin₂ Ω' wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx F_abs' wit.shrReqs extShrRetired') :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
      NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr Ω' env' extPin₂ ∗
      Ψ env' := by
  cases hstep with
  | @absEndSharedLoanDrop _ A _ ℓ snap pre suf hA huniq hes _hlen hnoBor hdrop hfresh hbacked hnoSymB =>
    iintro Hint Hpool Hwp
    irevert Hwp; rw [Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
    icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hint with ⟨%wit, Hbody⟩
    irevert Hbody; unfold CharonStateInterpBody
    iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
      #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, ⟨Hret, Hsp_wire⟩⟩
    have hAid := sm_findAbs?_id hA
    have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
    let Ω_upd := Ω.updateAbsEntries A.id (pre ++ suf)
    have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω_upd :=
      hwf.stateRelStep (.absEndSharedLoanDrop hA huniq hes _hlen hnoBor hdrop hfresh hbacked hnoSymB)
    have hsb_facts := sds_hasSymBOrProjBorrows_false_facts hnoSymB
    have hnoSymB' := sds_hasSymBOrProjBorrows_false_updateAbsEntries hA hwf.partialWF.allUniqueAbs hes hnoSymB
    have hsb_facts' := sds_hasSymBOrProjBorrows_false_facts hnoSymB'
    have hdrop_facts := sds_isShrDropVal_facts snap hdrop
    let A' : RegionAbs := { A with entries := pre ++ suf }
    have hupd_eq : Ω_upd = Ω.updateAbs A.id (fun _ => A') :=
      sm_updateAbsEntries_eq_updateAbs (pre ++ suf) hwf.partialWF.allUniqueAbs hA
    have hA'_mem : A' ∈ Ω_upd.abs := by
      rw [hupd_eq]; exact List.mem_map.mpr ⟨A, hA_mem, by simp [A']⟩
    have hsub_abs : ∀ B ∈ Ω_upd.abs, B ∈ Ω.abs ∨ (B = A' ∧ A ∈ Ω.abs) := fun B hB => by
      rw [hupd_eq] at hB; simp only [SymState.updateAbs, List.mem_map] at hB
      rcases hB with ⟨C, hC, rfl⟩
      by_cases hid : C.id = A.id
      · exact Or.inr ⟨by simp [hid, hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hC hid, A'], hA_mem⟩
      · exact Or.inl (by simpa [beq_false_of_ne hid] using hC)
    have hsub_ent : ∀ e ∈ A'.entries, e ∈ A.entries := fun e he => by
      dsimp only [A'] at he; rw [hes]; exact sds_absEntry_containsLoan_sub he
    -- Split `F_abs A.id` and `F_abs_free A.id`
    have hlen_f : (wit.F_abs A.id).length = A.entries.length := (hfAbsFree.2.2.1 A hA_mem).2.1
    have hlen_g : (wit.F_abs_free A.id).length = A.entries.length := (hfAbsFree.2.2.1 A hA_mem).2.2.1
    have hn_lt : pre.length < A.entries.length := by rw [hes]; simp
    let fs_pre := (wit.F_abs A.id).take pre.length
    let f_drop := (wit.F_abs A.id)[pre.length]'(by rw [hlen_f]; exact hn_lt)
    let fs_suf := (wit.F_abs A.id).drop (pre.length + 1)
    have hlp_f : fs_pre.length = pre.length := by simp [fs_pre]; rw [hlen_f]; omega
    have hfs_eq : wit.F_abs A.id = fs_pre ++ [f_drop] ++ fs_suf := by
      have h1 := (List.take_append_drop pre.length (wit.F_abs A.id)).symm
      have h2 := List.drop_eq_getElem_cons (by rw [hlen_f]; exact hn_lt)
      rw [h1, h2]; simp [fs_pre, f_drop, fs_suf, List.append_assoc]
    have hls_f : fs_suf.length = suf.length := by
      have h1 := congrArg List.length hfs_eq; have h2 := congrArg List.length hes
      rw [hlen_f] at h1; simp at h1 h2; omega
    let gs_pre := (wit.F_abs_free A.id).take pre.length
    let g_drop := (wit.F_abs_free A.id)[pre.length]'(by rw [hlen_g]; exact hn_lt)
    let gs_suf := (wit.F_abs_free A.id).drop (pre.length + 1)
    have hlp_g : gs_pre.length = pre.length := by simp [gs_pre]; rw [hlen_g]; omega
    have hgs_eq : wit.F_abs_free A.id = gs_pre ++ [g_drop] ++ gs_suf := by
      have h1 := (List.take_append_drop pre.length (wit.F_abs_free A.id)).symm
      have h2 := List.drop_eq_getElem_cons (by rw [hlen_g]; exact hn_lt)
      rw [h1, h2]; simp [gs_pre, g_drop, gs_suf, List.append_assoc]
    have hls_g : gs_suf.length = suf.length := by
      have h1 := congrArg List.length hgs_eq; have h2 := congrArg List.length hes
      rw [hlen_g] at h1; simp at h1 h2; omega
    have hfg_drop : g_drop = f_drop := by
      have hget_A : A.entries[pre.length]? = some (.loanShr ℓ snap) := by
        rw [hes, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      have h0 := (hfAbsFree.2.2.1 A hA_mem).2.2.2 pre.length (.loanShr ℓ snap) hget_A
      dsimp only at h0
      rw [List.getElem?_eq_getElem (by rw [hlen_g]; exact hn_lt),
          List.getElem?_eq_getElem (by rw [hlen_f]; exact hn_lt), Option.some.injEq] at h0
      exact h0
    let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A.id then fs_pre ++ fs_suf else wit.F_abs id
    let F_abs_free' : AbsId → List AbsEntryFrac := fun id => if id == A.id then gs_pre ++ gs_suf else wit.F_abs_free id
    -- Eager `.loanShr` extraction + `InterpAbsShrDagEager` update
    icases (sm_interpAbsShrDagEager_focus_abs_update_F hA huniq) $$ HshrDag with ⟨HA_shr, Hshr_close⟩
    icases (OwnAbsShrEntryEager.extract_loanShr_split sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt
        (wit.shrReqs A.id) A (wit.F_abs_free A.id) hes hgs_eq hlp_g.symm) $$ HA_shr with ⟨Hdrop_f, HA_rem⟩
    irevert Hdrop_f; rw [hfg_drop]; iintro Hdrop_f
    have hΓ_free_eq : ∀ σ, wit.Γ_symB_free.get? σ = wit.Γ_symB.get? σ := fun σ =>
      (hsymBFree.2.2 σ).1 fun s hs => by rw [hsymBFree.1] at hs; cases hs
    ihave Hdrop := (InterpAbsEntryF_congr_ctx sc.env γt f_drop (fun _ _ => rfl) (fun _ _ => rfl)
      (fun σ _ => hΓ_free_eq σ) (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
      (fun _ _ => rfl)).1 $$ Hdrop_f
    have hshr_mem' : ∀ p ∈ wit.shrReqs A.id, ∃ sn, .loanShr p.1 sn ∈ A'.entries := fun p hp => by
      rw [wit.shrReqsNil A.id] at hp; cases hp
    ihave Hshr'_upd := Hshr_close $$ %A' %(gs_pre ++ gs_suf) %⟨rfl, hshr_mem'⟩ HA_rem
    ihave Hshr' : InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs F_abs_free' Ω_upd $$ [Hshr'_upd]
    · rw [hupd_eq]; iexact Hshr'_upd
    -- Split `wit.absLedger.entries` directly at `ℓ`
    have hhost : AbsHostedLoanShr Ω ℓ := ⟨A, hA_mem, snap, by rw [hes]; simp⟩
    obtain ⟨e_drop, he_drop_mem, he_drop_root⟩ := wit.absLedger.covers ℓ hhost
    obtain ⟨absPre, absPost, hsplit_abs⟩ := List.append_of_mem he_drop_mem
    let absRem := absPre ++ absPost
    have hnd_all := wit.absLedger.nodupRoot; rw [hsplit_abs, List.map_append, List.map_cons] at hnd_all
    have hperm_mid : (absPre.map (·.ℓ_root) ++ e_drop.ℓ_root :: absPost.map (·.ℓ_root)).Perm
        (e_drop.ℓ_root :: (absPre.map (·.ℓ_root) ++ absPost.map (·.ℓ_root))) := List.perm_middle
    have hnd_cons := List.nodup_cons.mp (hperm_mid.nodup_iff.mp hnd_all)
    have hnd_rem : (absRem.map (·.ℓ_root)).Nodup := by simpa [absRem, List.map_append] using hnd_cons.2
    have hne_rem : ∀ e' ∈ absRem, e'.ℓ_root ≠ ℓ := fun e' he' heq =>
      hnd_cons.1 (he_drop_root.symm ▸ heq ▸ by simpa [absRem, List.map_append] using List.mem_map_of_mem he')
    have hsub_rem : ∀ e' ∈ absRem, e' ∈ wit.absLedger.entries := fun e' he' => by
      rw [hsplit_abs]; rcases List.mem_append.mp he' with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (.tail _ h2)
    irevert HabsLed; unfold AbsShrLoanLedger.inv; rw [hsplit_abs]; iintro HabsLed
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ HabsLed with ⟨Habs_pre, Habs_cons⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Habs_cons with ⟨He_drop, Habs_post⟩
    ihave Hrem_tok := (BigSepL.bigSepL_append (PROP := IProp GF)).2 $$ [Habs_pre Habs_post]
    · iframe Habs_pre Habs_post
    -- Extract released tokens from `Hdrop` & `Hcomp`
    let owns₀ : LLBC.Loan → Bool := fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)
    let f_drop_val : LLBC.Loan → Rat := fun ℓ_r => absEntryFracVal owns₀ id ℓ_r (.loanShr ℓ snap) f_drop
    let f_comp_val : LLBC.Loan → Rat := fun ℓ_r => complSymsShrFracSum sc.env.krate wit.Γ_symB id ℓ_r wit.complSyms
    let f_rel : LLBC.Loan → Rat := fun ℓ_r => f_drop_val ℓ_r + f_comp_val ℓ_r
    have hf_drop_nn : ∀ ℓ_r, 0 ≤ f_drop_val ℓ_r := fun ℓ_r =>
      absEntryFracVal_nonneg owns₀ id ℓ_r (.loanShr ℓ snap) f_drop
    have hf_comp_nn : ∀ ℓ_r, 0 ≤ f_comp_val ℓ_r := fun ℓ_r =>
      sm_rat_sum_nonneg_loc wit.complSyms _ fun σ _ => by
        cases wit.Γ_symB.get? σ with | none => exact Rat.le_refl
        | some e => exact Rat.add_nonneg (typedValShrFracSum_nonneg ..) (symBInnerFracSum_nonneg ..)
    have hf_rel_nn : ∀ ℓ_r, 0 ≤ f_rel ℓ_r := fun ℓ_r => Rat.add_nonneg (hf_drop_nn ℓ_r) (hf_comp_nn ℓ_r)
    let p_loc := wit.ledger.entries.map (·.ℓ_phys)
    have hnd_p_loc : p_loc.Nodup := by
      dsimp only [p_loc]
      suffices haux : ∀ es : List (ShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω wit.F_loc wit.F_anon wit.F_abs wit.complSyms),
          (es.map (·.ℓ_root)).Nodup → (es.map (·.ℓ_phys)).Nodup from
        haux wit.ledger.entries wit.ledger.nodupRoot
      intro es hnd_r
      induction es with
      | nil => exact .nil
      | cons e es ih =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd_r ⊢
        refine ⟨fun ⟨e', he', heq⟩ => ?_, ih hnd_r.2⟩
        have h1 : IsExtPhysicalRootLoan sc.ext Ω sc.sglob e.ℓ_root := Or.inl e.hostedShr
        have h2 : IsExtPhysicalRootLoan sc.ext Ω sc.sglob e'.ℓ_root := Or.inl e'.hostedShr
        exact hnd_r.1 ⟨e', he', hinj.rootInj e'.ℓ_root e.ℓ_root h2 h1 (e'.hL.trans (heq.trans e.hL.symm))⟩
    let allRelRoots := (shrBorrowsInVal snap ++ wit.complSyms.flatMap fun σ =>
      match wit.Γ_symB.get? σ with
      | some e => shrBorrowsInVal e.valSym ++ sdsSymBInnerLoans e.inner
      | none => []).eraseDups
    have hnd_allRel : allRelRoots.Nodup := nodup_eraseDups_local _
    let r_self : List LLBC.Loan := [ℓ]
    let r_loc := allRelRoots.filter (fun ℓ_r => ℓ_r != ℓ && p_loc.contains (wit.L ℓ_r))
    let r_abs := allRelRoots.filter (fun ℓ_r => ℓ_r != ℓ && !p_loc.contains (wit.L ℓ_r) && (absRem.map (·.ℓ_root)).contains ℓ_r)
    let r_ext := allRelRoots.filter (fun ℓ_r => ℓ_r != ℓ && !p_loc.contains (wit.L ℓ_r) && !(absRem.map (·.ℓ_root)).contains ℓ_r)
    have hnd_self : r_self.Nodup := List.nodup_singleton ℓ
    have hnd_loc : r_loc.Nodup := hnd_allRel.filter _
    have hnd_abs : r_abs.Nodup := hnd_allRel.filter _
    have hnd_ext : r_ext.Nodup := hnd_allRel.filter _
    have hdisj_sl : r_self.Disjoint r_loc := fun x hx1 hx2 => by
      simp only [r_self, List.mem_singleton] at hx1; subst hx1
      simp only [r_loc, List.mem_filter, Bool.and_eq_true, bne_self_eq_false, Bool.false_and] at hx2
    have hdisj_sla : (r_self ++ r_loc).Disjoint r_abs := fun x hx1 hx2 => by
      simp only [r_abs, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hx2
      rcases List.mem_append.mp hx1 with hs | hl
      · rw [List.mem_singleton.mp hs] at hx2; exact hx2.1.1 rfl
      · simp only [r_loc, List.mem_filter, Bool.and_eq_true] at hl; rw [hl.2] at hx2; cases hx2.1.2
    have hdisj_slae : ((r_self ++ r_loc) ++ r_abs).Disjoint r_ext := fun x hx1 hx2 => by
      simp only [r_ext, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hx2
      rcases List.mem_append.mp hx1 with hsl | ha
      · rcases List.mem_append.mp hsl with hs | hl
        · rw [List.mem_singleton.mp hs] at hx2; exact hx2.1.1 rfl
        · simp only [r_loc, List.mem_filter, Bool.and_eq_true] at hl; rw [hl.2] at hx2; cases hx2.1.2
      · simp only [r_abs, List.mem_filter, Bool.and_eq_true] at ha; rw [ha.2] at hx2; cases hx2.2
    let ℓs_all := ((r_self ++ r_loc) ++ r_abs) ++ r_ext
    have hnd_all : ℓs_all.Nodup :=
      List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd_self, hnd_loc, hdisj_sl⟩, hnd_abs, hdisj_sla⟩, hnd_ext, hdisj_slae⟩
    ihave Hdrop_toks : ([∗list] ℓ_r ∈ ℓs_all, smOptPinTokByRoot wit.L wit.S γt ℓ_r (f_drop_val ℓ_r)) $$ [Hdrop]
    · dsimp only [f_drop_val]; irevert Hdrop; unfold InterpAbsEntryF; dsimp only
      cases hpS : wit.S.get? (wit.L ℓ) with
      | none =>
        cases f_drop with
        | none | parked | shr _ => iintro %hf; cases hf
        | sub F_in =>
          iintro ⟨%τ_s, %u_s, Hov⟩
          have hzero_os : ∀ ℓ_r, absEntryFracVal owns₀ id ℓ_r (.loanShr ℓ snap) (.sub F_in) =
              valShrFracSum owns₀ id F_in ℓ_r snap := fun ℓ_r => by
            dsimp only [absEntryFracVal, owns₀, ShrLoanPin.ownsSnapFn]; rw [hpS]; rfl
          rw [sm_optPinToks_congr_fn wit.L wit.S γt ℓs_all _ (fun ℓ_r => valShrFracSum owns₀ id F_in ℓ_r snap) hzero_os]
          iapply (sm_ownValLoanFrac_isShrDropVal_extract_by_root sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
            ℓs_all hnd_all owns₀ F_in snap τ_s u_s hdrop); iexact Hov
      | some pin =>
        dsimp only
        cases hos : pin.ownsSnap with
        | true =>
          simp only [hos, ↓reduceIte]
          iintro %hf; subst hf
          iapply (sm_optPinToks_empty wit.L wit.S γt _ ℓs_all fun _ _ => rfl); itrivial
        | false =>
          simp only [hos, Bool.false_eq_true, ↓reduceIte]
          cases f_drop with
          | none | parked | shr _ => iintro %hf; cases hf
          | sub F_in =>
            iintro ⟨%τ_s, Hov⟩
            have hzero_os : ∀ ℓ_r, absEntryFracVal owns₀ id ℓ_r (.loanShr ℓ snap) (.sub F_in) =
                valShrFracSum owns₀ id F_in ℓ_r snap := fun ℓ_r => by
              dsimp only [absEntryFracVal, owns₀, ShrLoanPin.ownsSnapFn]; rw [hpS]; simp [hos]
            rw [sm_optPinToks_congr_fn wit.L wit.S γt ℓs_all _ (fun ℓ_r => valShrFracSum owns₀ id F_in ℓ_r snap) hzero_os]
            iapply (sm_ownValLoanFrac_isShrDropVal_extract_by_root sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
              ℓs_all hnd_all owns₀ F_in snap τ_s pin.valLlbc hdrop); iexact Hov
    ihave Hcomp_toks := sm_complSymsTokBag_extract_by_root sc.env.krate wit.L wit.Γ_symB wit.S γt
      ℓs_all hnd_all wit.complSyms $$ Hcomp
    ihave Hrel_toks := sm_optPinToks_add wit.L wit.S γt f_drop_val f_comp_val hf_drop_nn hf_comp_nn ℓs_all $$
      [Hdrop_toks Hcomp_toks]
    · iframe Hdrop_toks Hcomp_toks
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hrel_toks with ⟨Hsla, Htoks_ext⟩
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hsla with ⟨Hsl, Htoks_abs⟩
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hsl with ⟨Htoks_self, Htoks_loc⟩
    -- 1. Physical `ledger'` update (`r_loc`)
    have hr_loc_in : ∀ ℓ_r ∈ r_loc, wit.L ℓ_r ∈ p_loc := fun ℓ_r hr => by
      simp only [r_loc, List.mem_filter, Bool.and_eq_true, List.contains_eq_mem] at hr; exact hr.2
    ihave Hphys_loc := sm_collect_optPinToks_by_phys wit.L wit.S γt f_rel hf_rel_nn p_loc hnd_p_loc r_loc hr_loc_in $$ Htoks_loc
    let fp_all : LLBC.Loan → Rat := fun ℓ_p =>
      absEntryFracVal wit.S.ownsSnapFn wit.L ℓ_p (.loanShr ℓ snap) f_drop +
        complSymsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p wit.complSyms
    have hfp_nn : ∀ ℓ_p, 0 ≤ fp_all ℓ_p := fun ℓ_p => Rat.add_nonneg (absEntryFracVal_nonneg ..)
      (sm_rat_sum_nonneg_loc wit.complSyms _ fun σ _ => by
        cases wit.Γ_symB.get? σ with | none => exact Rat.le_refl
        | some e => exact Rat.add_nonneg (typedValShrFracSum_nonneg ..) (symBInnerFracSum_nonneg ..))
    have hloc_match : ∀ ℓ_p ∈ p_loc, (r_loc.map fun ℓ_r => if wit.L ℓ_r == ℓ_p then f_rel ℓ_r else 0).sum = fp_all ℓ_p := by
      intro ℓ_p hp; obtain ⟨e_loc, he_loc, rfl⟩ := List.mem_map.mp hp
      have hne_self : wit.L ℓ ≠ e_loc.ℓ_phys := fun heq =>
        hinj.symAbsPhysDisj e_loc.ℓ_root ℓ e_loc.hostedShr hhost (e_loc.hL.trans heq.symm)
      have h1 : (r_loc.map fun ℓ_r => if wit.L ℓ_r == e_loc.ℓ_phys then f_drop_val ℓ_r else 0).sum =
          absEntryFracVal wit.S.ownsSnapFn wit.L e_loc.ℓ_phys (.loanShr ℓ snap) f_drop := by
        cases f_drop with
        | none | parked | shr _ =>
          exact sm_rat_sum_eq_zero r_loc _ fun _ _ => by split <;> rfl
        | sub F_in =>
          dsimp only [f_drop_val, absEntryFracVal, owns₀, ShrLoanPin.ownsSnapFn]
          split
          · exact sm_rat_sum_eq_zero r_loc _ fun _ _ => by split <;> rfl
          · refine sds_valShrFracSum_isShrDropVal_filter_eq_L owns₀ wit.L e_loc.ℓ_phys r_loc hnd_loc F_in snap hdrop fun ℓ_r hp hL => ?_
            have hm_sh := hdrop_facts.2.2.2 ℓ_r owns₀ F_in hp
            have hne_ℓ : ℓ_r ≠ ℓ := fun h => hne_self (h ▸ hL)
            refine List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_append_left _ hm_sh), by simp [hne_ℓ, List.contains_iff_mem.mpr (hL ▸ List.mem_map_of_mem he_loc)]⟩
      have h2 : (r_loc.map fun ℓ_r => if wit.L ℓ_r == e_loc.ℓ_phys then f_comp_val ℓ_r else 0).sum =
          complSymsShrFracSum sc.env.krate wit.Γ_symB wit.L e_loc.ℓ_phys wit.complSyms := by
        refine sds_complSymsShrFracSum_filter_eq_L sc.env.krate wit.Γ_symB wit.L e_loc.ℓ_phys r_loc hnd_loc wit.complSyms fun σ hσ ℓ_r hp hL => ?_
        have hne_ℓ : ℓ_r ≠ ℓ := fun h => hne_self (h ▸ hL)
        have hm_c := sds_symBInnerFracSum_pos_impl sc.env.krate wit.Γ_symB σ ℓ_r hp
        refine List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨σ, hσ, hm_c⟩)),
          by simp [hne_ℓ, List.contains_iff_mem.mpr (hL ▸ List.mem_map_of_mem he_loc)]⟩
      have hadd : (r_loc.map fun ℓ_r => if wit.L ℓ_r == e_loc.ℓ_phys then f_rel ℓ_r else 0).sum =
          (r_loc.map fun ℓ_r => if wit.L ℓ_r == e_loc.ℓ_phys then f_drop_val ℓ_r else 0).sum +
          (r_loc.map fun ℓ_r => if wit.L ℓ_r == e_loc.ℓ_phys then f_comp_val ℓ_r else 0).sum := by
        have hsplit : (r_loc.map fun ℓ_r => if wit.L ℓ_r == e_loc.ℓ_phys then f_rel ℓ_r else 0) =
            (r_loc.map fun ℓ_r =>
              (if wit.L ℓ_r == e_loc.ℓ_phys then f_drop_val ℓ_r else 0) +
              (if wit.L ℓ_r == e_loc.ℓ_phys then f_comp_val ℓ_r else 0)) := by
          refine List.map_congr_left fun x _ => ?_
          by_cases hL : wit.L x = e_loc.ℓ_phys <;> simp [hL, f_rel]
        rw [hsplit, sds_rat_sum_map_add]
      rw [hadd, h1, h2]
    ihave Hphys_loc' := (sm_optPinToks_congr_fn_phys wit.S γt p_loc _ fp_all hloc_match).1 $$ Hphys_loc
    have hpermΩ := cntPerm_cons_removeAbs_of_findAbs? hA huniq
    have hpermΩ' : Ω_upd.abs.Perm (A' :: (Ω.removeAbs A.id).abs) := by
      simpa [← hupd_eq] using cntPerm_updateAbsEntries_of_findAbs? (pre ++ suf) hA huniq
    have hloc_upd : Ω_upd.locals = Ω.locals := by rw [hupd_eq]; rfl
    have han_upd : Ω_upd.anons = Ω.anons := by rw [hupd_eq]; rfl
    have hsum_phys_eq : ∀ ℓ_p,
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω_upd wit.Γ_symB wit.L wit.F_loc wit.F_anon F_abs' ℓ_p [] + fp_all ℓ_p =
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := by
      intro ℓ_p; unfold stateShrFracSumPhys; rw [hloc_upd, han_upd]
      rw [os_rat_perm_sum_eq (hpermΩ'.map _), os_rat_perm_sum_eq (hpermΩ.map _), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      have hrem_eq : ((Ω.removeAbs A.id).abs.map fun B => absEntriesShrFracSum wit.S.ownsSnapFn wit.L B.entries (F_abs' B.id) ℓ_p +
            absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p B.entries +
            absEntriesSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L B.entries (F_abs' B.id) ℓ_p) =
          ((Ω.removeAbs A.id).abs.map fun B => absEntriesShrFracSum wit.S.ownsSnapFn wit.L B.entries (wit.F_abs B.id) ℓ_p +
            absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p B.entries +
            absEntriesSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L B.entries (wit.F_abs B.id) ℓ_p) := by
        refine List.map_congr_left fun B hB => ?_
        simp [F_abs', beq_false_of_ne (bne_iff_ne.mp (List.mem_filter.mp hB).2)]
      rw [hrem_eq]
      have hpb1 := (hsb_facts.2.2.2 A hA_mem).2.1 sc.env.krate wit.Γ_symB wit.L ℓ_p
      have hsb1 := (hsb_facts.2.2.2 A hA_mem).2.2 wit.S.ownsSnapFn wit.Γ_symB wit.L (wit.F_abs A.id) ℓ_p
      have hpb2 := (hsb_facts'.2.2.2 A' hA'_mem).2.1 sc.env.krate wit.Γ_symB wit.L ℓ_p
      have hsb2 := (hsb_facts'.2.2.2 A' hA'_mem).2.2 wit.S.ownsSnapFn wit.Γ_symB wit.L (F_abs' A'.id) ℓ_p
      have hA_shr_diff : absEntriesShrFracSum wit.S.ownsSnapFn wit.L A'.entries (F_abs' A'.id) ℓ_p +
            absEntryFracVal wit.S.ownsSnapFn wit.L ℓ_p (.loanShr ℓ snap) f_drop =
          absEntriesShrFracSum wit.S.ownsSnapFn wit.L A.entries (wit.F_abs A.id) ℓ_p := by
        dsimp only [A', F_abs']; simp only [beq_self_eq_true, ↓reduceIte]
        rw [hes, hfs_eq, absEntriesShrFracSum_append _ _ _ suf _ fs_suf ℓ_p (by simp [hlp_f]),
            absEntriesShrFracSum_append _ _ pre _ fs_pre _ ℓ_p hlp_f.symm,
            absEntriesShrFracSum_append _ _ pre suf fs_pre fs_suf ℓ_p hlp_f.symm,
            absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, Rat.add_zero]
        grind
      have hcomp0 : complSymsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p [] = 0 := rfl
      rw [hpb1, hsb1, hpb2, hsb2, hcomp0]; dsimp only [fp_all]; grind
    have hsum_res_eq : ∀ o L₀ ℓ_p, stateResOnlyFracSum o Ω_upd L₀ wit.F_loc wit.F_anon F_abs' ℓ_p =
        stateResOnlyFracSum o Ω L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p := by
      intro o L₀ ℓ_p; unfold stateResOnlyFracSum; rw [hloc_upd, han_upd]
      rw [os_rat_perm_sum_eq (hpermΩ'.map _), os_rat_perm_sum_eq (hpermΩ.map _), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      have hrem_eq : ((Ω.removeAbs A.id).abs.map fun B => absEntriesResFracSum o L₀ B.entries (F_abs' B.id) ℓ_p) =
          ((Ω.removeAbs A.id).abs.map fun B => absEntriesResFracSum o L₀ B.entries (wit.F_abs B.id) ℓ_p) := by
        refine List.map_congr_left fun B hB => ?_
        simp [F_abs', beq_false_of_ne (bne_iff_ne.mp (List.mem_filter.mp hB).2)]
      rw [hrem_eq]; congr 1
      dsimp only [A', F_abs']; simp only [beq_self_eq_true, ↓reduceIte]
      have hres_drop0 : absEntryResFracVal o L₀ ℓ_p (.loanShr ℓ snap) f_drop = 0 := by
        cases f_drop <;> try rfl
        dsimp only [absEntryResFracVal]; split; { rfl }; { exact hdrop_facts.2.2.1 o L₀ _ ℓ_p }
      rw [hes, hfs_eq, absEntriesResFracSum_append _ _ _ suf _ fs_suf ℓ_p (by simp [hlp_f]),
          absEntriesResFracSum_append _ _ pre _ fs_pre _ ℓ_p hlp_f.symm,
          absEntriesResFracSum_append _ _ pre suf fs_pre fs_suf ℓ_p hlp_f.symm,
          absEntriesResFracSum_cons, absEntriesResFracSum_nil, hres_drop0, Rat.add_zero, Rat.zero_add]
    have hsum_sym_eq : ∀ ℓ_r,
        stateShrFracSumSym owns₀ sc.env.krate Ω_upd wit.Γ_symB wit.F_loc wit.F_anon F_abs' ℓ_r [] +
          wit.callShrBag.cancelledFracSym ℓ_r + f_rel ℓ_r =
        stateShrFracSumSym owns₀ sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms +
          wit.callShrBag.cancelledFracSym ℓ_r := by
      intro ℓ_r; unfold stateShrFracSumSym stateShrFracSumPhys; rw [hloc_upd, han_upd]
      rw [os_rat_perm_sum_eq (hpermΩ'.map _), os_rat_perm_sum_eq (hpermΩ.map _), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      have hrem_eq : ((Ω.removeAbs A.id).abs.map fun B => absEntriesShrFracSum owns₀ id B.entries (F_abs' B.id) ℓ_r +
            absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB id ℓ_r B.entries +
            absEntriesSymBShrFracSum owns₀ wit.Γ_symB id B.entries (F_abs' B.id) ℓ_r) =
          ((Ω.removeAbs A.id).abs.map fun B => absEntriesShrFracSum owns₀ id B.entries (wit.F_abs B.id) ℓ_r +
            absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB id ℓ_r B.entries +
            absEntriesSymBShrFracSum owns₀ wit.Γ_symB id B.entries (wit.F_abs B.id) ℓ_r) := by
        refine List.map_congr_left fun B hB => ?_
        simp [F_abs', beq_false_of_ne (bne_iff_ne.mp (List.mem_filter.mp hB).2)]
      rw [hrem_eq]
      have hpb1 := (hsb_facts.2.2.2 A hA_mem).2.1 sc.env.krate wit.Γ_symB id ℓ_r
      have hsb1 := (hsb_facts.2.2.2 A hA_mem).2.2 owns₀ wit.Γ_symB id (wit.F_abs A.id) ℓ_r
      have hpb2 := (hsb_facts'.2.2.2 A' hA'_mem).2.1 sc.env.krate wit.Γ_symB id ℓ_r
      have hsb2 := (hsb_facts'.2.2.2 A' hA'_mem).2.2 owns₀ wit.Γ_symB id (F_abs' A'.id) ℓ_r
      have hA_shr_diff : absEntriesShrFracSum owns₀ id A'.entries (F_abs' A'.id) ℓ_r + f_drop_val ℓ_r =
          absEntriesShrFracSum owns₀ id A.entries (wit.F_abs A.id) ℓ_r := by
        dsimp only [A', F_abs', f_drop_val]; simp only [beq_self_eq_true, ↓reduceIte]
        rw [hes, hfs_eq, absEntriesShrFracSum_append _ _ _ suf _ fs_suf ℓ_r (by simp [hlp_f]),
            absEntriesShrFracSum_append _ _ pre _ fs_pre _ ℓ_r hlp_f.symm,
            absEntriesShrFracSum_append _ _ pre suf fs_pre fs_suf ℓ_r hlp_f.symm,
            absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, Rat.add_zero]
        grind
      have hcomp0 : complSymsShrFracSum sc.env.krate wit.Γ_symB id ℓ_r [] = 0 := rfl
      rw [hpb1, hsb1, hpb2, hsb2, hcomp0]; dsimp only [f_rel, f_comp_val]; grind
    have hshr_pres_ledger : ∀ ℓ_r, SymStateContainsBorrowShr Ω ℓ_r → SymStateContainsBorrowShr Ω_upd ℓ_r := by
      intro ℓ_r hsh; rcases hsh with h1 | h2 | ⟨B, hB, e, he, hm⟩
      · exact Or.inl (by simpa [SymState.getLocal?, hloc_upd] using h1)
      · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, han_upd] using h2))
      · by_cases hid : B.id = A.id
        · have hBA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB hid; subst hBA
          have hne_entry : e ≠ .loanShr ℓ snap := by
            intro heq; subst heq; dsimp only at hm
            exact hnoBor (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨.loanShr ℓ snap, he, by
              simp [AbsProjEntry.containsBorrowShrRes, os_containsBorrowShrRes_of_leaf hm]⟩⟩))
          rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at he
          have he' : e ∈ A'.entries := by
            dsimp only [A']; rcases he with (h1 | hc) | h2
            · exact List.mem_append_left _ h1
            · exact absurd hc hne_entry
            · exact List.mem_append_right _ h2
          exact Or.inr (Or.inr ⟨A', hA'_mem, e, he', hm⟩)
        · exact Or.inr (Or.inr ⟨B, hupd_eq ▸ List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hid]⟩, e, he, hm⟩)
    have hsh_pres : ∀ ℓ_r ℓ_p, SymHoleHostedLoanShr Ω ℓ_r →
        RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_r ℓ_p wit.complSyms →
        RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω_upd wit.Γ_symB wit.L wit.F_loc wit.F_anon F_abs' ℓ_r ℓ_p [] := by
      intro ℓ_r ℓ_p _ ⟨_, ⟨hs, hr⟩⟩
      refine ⟨⟨fun x v hx => Or.inl (hsb_facts'.2.1 x v hx _ _ _ _),
        fun u v hu => Or.inl (hsb_facts'.2.2.1 u v hu _ _ _ _),
        fun B hB => Or.inl (by
          rw [(hsb_facts'.2.2.2 B hB).2.1 sc.env.krate wit.Γ_symB wit.L ℓ_p,
              (hsb_facts'.2.2.2 B hB).2.2 wit.S.ownsSnapFn wit.Γ_symB wit.L (F_abs' B.id) ℓ_p, Rat.add_zero]),
        Or.inl rfl⟩,
       ⟨fun ℓ_v hne hL => by
          rcases hs ℓ_v hne hL with h0 | hsh
          · left
            have hsum := hsum_sym_eq ℓ_v
            have hnn1 := sds_stateShrFracSumSym_nonneg owns₀ sc.env.krate Ω_upd wit.Γ_symB wit.F_loc wit.F_anon F_abs' ℓ_v []
            have hnn2 := hf_rel_nn ℓ_v
            rw [h0] at hsum; grind
          · right; exact hshr_pres_ledger ℓ_r hsh,
        fun ℓ_v hne hL => by rw [hsum_res_eq _ id ℓ_v]; exact hr ℓ_v hne hL⟩⟩
    have hhost_loc : ∀ ℓ_r snap, (∃ h : SymHole, h.read? Ω = some (.loanShr ℓ_r snap)) →
        ∃ h : SymHole, h.read? Ω_upd = some (.loanShr ℓ_r snap) := fun ℓ_r snap ⟨h, hr⟩ =>
      ⟨h, by cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_upd, han_upd] using hr⟩
    icases sm_localLedger_deposit_list_by_phys fp_all hfp_nn hsum_phys_eq hsh_pres hhost_loc wit.ledger.entries
        $$ Hphys_loc' Hled with ⟨%led_entries', %⟨hmr_l, hms_l, hsub_l⟩, Hled'⟩
    let ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω_upd wit.F_loc wit.F_anon F_abs' [] :=
      { entries := led_entries', nodupRoot := hmr_l ▸ wit.ledger.nodupRoot
        covers := fun ℓ_r ⟨h, sn, hr⟩ => by
          have hr0 : h.read? Ω = some (.loanShr ℓ_r sn) := by
            cases h <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_upd, han_upd] using hr
          obtain ⟨e, he, rfl⟩ := wit.ledger.covers ℓ_r ⟨h, sn, hr0⟩
          have hm : e.ℓ_root ∈ wit.ledger.entries.map (·.ℓ_root) := List.mem_map_of_mem he
          rw [← hmr_l, List.mem_map] at hm; rcases hm with ⟨e', he', heq⟩; exact ⟨e', he', heq⟩ }
    have hsn_led : ledger'.entries.map (·.snap) = wit.ledger.entries.map (·.snap) := hms_l
    have hqret' : ∀ e ∈ ledger'.entries, e.q_ret.isSome = true := fun e' he' => by
      obtain ⟨e, he, _, _, _, _, _, _, _, _, hq, _⟩ := hsub_l e' he'; exact hq (hqret e he)
    have hlocSide' : wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) :=
      LocalShrSidecar.Covers.of_addrPins
        (fun e' he' => by
          obtain ⟨e, he, hr, hp, hpl, hτ, hsn, hF, hpin, hrel, _⟩ := hsub_l e' he'
          obtain ⟨s, hs, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hlocSide.1 e he
          exact ⟨s, hs, s1.trans hr, s2.trans hp, s3.trans hpl, s4.trans hτ, s5.trans hsn, s6.trans hF, s7.trans hpin, fun v => (s8 v).trans (hrel v), s9⟩)
        hlocSide.2
    -- 2. `absRem'` ledger (`r_abs`)
    have hr_abs_cov : ∀ ℓ_r ∈ absRem.map (·.ℓ_root), 0 < f_rel ℓ_r → ℓ_r ∈ r_abs := fun ℓ_r hm hpos => by
      obtain ⟨e_a, he_a, rfl⟩ := List.mem_map.mp hm
      have hne_a := hne_rem e_a he_a
      have hnot_loc : ¬ p_loc.contains (wit.L e_a.ℓ_root) := by
        rw [List.contains_eq_mem]; intro hm_p; obtain ⟨e_l, he_l, hLp⟩ := List.mem_map.mp hm_p
        have hhost_a : AbsHostedLoanShr Ω e_a.ℓ_root := let ⟨B, hB, _, sn, hs⟩ := e_a.hosted; ⟨B, hB, sn, hs⟩
        exact hinj.symAbsPhysDisj e_l.ℓ_root e_a.ℓ_root e_l.hostedShr hhost_a (e_l.hL.trans (hLp.symm.trans e_a.hL.symm))
      have hm_all : e_a.ℓ_root ∈ allRelRoots := by
        refine List.mem_eraseDups.mpr ?_
        have h1 := hf_drop_nn e_a.ℓ_root; have h2 := hf_comp_nn e_a.ℓ_root
        by_cases hp1 : 0 < f_drop_val e_a.ℓ_root
        · left; cases f_drop with
          | none | parked | shr _ => simp [f_drop_val, absEntryFracVal] at hp1
          | sub F_in =>
            dsimp only [f_drop_val, absEntryFracVal, owns₀, ShrLoanPin.ownsSnapFn] at hp1
            split at hp1
            · exact absurd hp1 (by decide)
            · exact hdrop_facts.2.2.2 e_a.ℓ_root owns₀ F_in hp1
        · right; rw [List.mem_flatMap]
          have hp2 : 0 < f_comp_val e_a.ℓ_root := by dsimp only [f_rel] at hpos; grind
          suffices haux : ∀ ss : List SymId,
              0 < complSymsShrFracSum sc.env.krate wit.Γ_symB id e_a.ℓ_root ss →
              ∃ s ∈ ss, e_a.ℓ_root ∈ match wit.Γ_symB.get? s with
                | some e => shrBorrowsInVal e.valSym ++ sdsSymBInnerLoans e.inner
                | none => [] from
            haux wit.complSyms hp2
          intro ss hss; dsimp only [complSymsShrFracSum] at hss
          induction ss with
          | nil => simp at hss
          | cons σ ss ih =>
            simp only [List.map_cons, List.sum_cons] at hss
            have ha : 0 ≤ match wit.Γ_symB.get? σ with
                | some e => typedValShrFracSum sc.env.krate id [.erased] e.fracMap e_a.ℓ_root e.valSym e.origTy + symBInnerFracSum sc.env.krate id [.erased] e_a.ℓ_root e
                | none => 0 := by cases wit.Γ_symB.get? σ with | none => exact Rat.le_refl | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg ..) (symBInnerFracSum_nonneg ..)
            have hb : 0 ≤ (ss.map fun s => match wit.Γ_symB.get? s with
                | some e => typedValShrFracSum sc.env.krate id [.erased] e.fracMap e_a.ℓ_root e.valSym e.origTy + symBInnerFracSum sc.env.krate id [.erased] e_a.ℓ_root e
                | none => 0).sum := sm_rat_sum_nonneg_loc ss _ fun s _ => by cases wit.Γ_symB.get? s with | none => exact Rat.le_refl | some _ => exact Rat.add_nonneg (typedValShrFracSum_nonneg ..) (symBInnerFracSum_nonneg ..)
            by_cases hpa : 0 < match wit.Γ_symB.get? σ with
                | some e => typedValShrFracSum sc.env.krate id [.erased] e.fracMap e_a.ℓ_root e.valSym e.origTy + symBInnerFracSum sc.env.krate id [.erased] e_a.ℓ_root e
                | none => 0
            · exact ⟨σ, .head _, sds_symBInnerFracSum_pos_impl sc.env.krate wit.Γ_symB σ e_a.ℓ_root hpa⟩
            · obtain ⟨s, hs, hm⟩ := ih (by grind); exact ⟨s, .tail _ hs, hm⟩
      exact List.mem_filter.mpr ⟨hm_all, by simp [hne_a, hnot_loc, List.contains_iff_mem.mpr (List.mem_map_of_mem he_a)]⟩
    ihave Hroot_abs := sm_optPinToks_by_root_expand wit.L wit.S γt f_rel hf_rel_nn (absRem.map (·.ℓ_root))
      r_abs hnd_rem hnd_abs hr_abs_cov $$ Htoks_abs
    -- 3. `extShrRetired` intermediate (`r_ext`)
    icases sds_extRetired_append_by_root wit.L wit.S γt wit.callShrBag.relays f_rel r_ext wit.extShrRetired $$ Htoks_ext Hret with
      ⟨%ret_ext, %⟨hret_sub0, hret_new0⟩, Hret_ext⟩
    -- 4. Build `absLedger'` over `absRem` (`r_abs`)
    have hhost_rem : ∀ e ∈ absRem, ∃ A' ∈ Ω_upd.abs, A'.id = e.aid ∧ ∃ sn, .loanShr e.ℓ_root sn ∈ A'.entries := by
      intro e he; have ⟨B, hB, hid, sn, hs⟩ := e.hosted; have hne_e := hne_rem e he
      by_cases hba : B.id = A.id
      · have hBA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB hba; subst hBA
        rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at hs
        have hs' : .loanShr e.ℓ_root sn ∈ A'.entries := by
          dsimp only [A']; rcases hs with (h1 | hc) | h2
          · exact List.mem_append_left _ h1
          · cases hc; exact absurd rfl hne_e
          · exact List.mem_append_right _ h2
        exact ⟨A', hA'_mem, by simp [A', hid], sn, hs'⟩
      · exact ⟨B, hupd_eq ▸ List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hba]⟩, hid, sn, hs⟩
    have hqt_rem : ∀ e ∈ absRem, ∀ B ∈ Ω_upd.abs, B.id = e.aid → B.canEnd = true →
        ∀ q, shrReqsLookup (wit.shrReqs e.aid) e.ℓ_root = some q → q = e.q_tot := by
      intro e _ _ _ _ _ q hlu; rw [wit.shrReqsNil e.aid] at hlu; simp [shrReqsLookup] at hlu
    icases sds_absRem_deposit_list_by_root f_rel hf_rel_nn hsum_sym_eq absRem hhost_rem hqt_rem
        $$ Hroot_abs Hrem_tok with ⟨%abs_entries', %⟨hmr_a, hsub_a⟩, HabsLed'⟩
    let bag₀ := sm_callShrWandsBag_dropAbsEntry wit.callShrBag A.id pre.length
    have hbag0_canc : ∀ ℓ_r, bag₀.cancelledFracSym ℓ_r = wit.callShrBag.cancelledFracSym ℓ_r :=
      sm_callShrWandsBag_dropAbsEntry_cancelled wit.callShrBag A.id pre.length
    have hbr_sub : ∀ ℓ', Ω_upd.containsBorrowShrRes ℓ' → Ω.containsBorrowShrRes ℓ' := by
      rintro ℓ' (h1 | h2 | ⟨B, hB, hb⟩)
      · exact Or.inl (by simpa [SymState.getLocal?, hloc_upd] using h1)
      · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, han_upd] using h2))
      · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr ⟨B, hB0, hb⟩)
        obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hb
        exact Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e, hsub_ent e he, hce⟩⟩)
    have hnoBor' : ¬ Ω_upd.containsBorrowShrRes ℓ := fun hc => hnoBor (hbr_sub ℓ hc)
    have hsym_upd0 : stateShrFracSumSym owns₀ sc.env.krate Ω_upd wit.Γ_symB wit.F_loc wit.F_anon F_abs' ℓ [] = 0 :=
      os_stateShrFracSumSym_eq_zero_of_not_containsBorrowShrRes owns₀ sc.env.krate Ω_upd wit.Γ_symB
        wit.F_loc wit.F_anon F_abs' ℓ [] hnoBor'
        (sds_SymBShrReachableShadowed_of_hasSymB_false_nil sc.env.krate owns₀ wit.Γ_symB F_abs' ℓ ℓ hnoSymB')
    have hf_rel_self : f_rel ℓ =
        stateShrFracSumSym owns₀ sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ wit.complSyms := by
      have hs := hsum_sym_eq ℓ; rw [hsym_upd0, Rat.zero_add] at hs; grind
    -- 5. Combine `Htoks_self` (`[ℓ]`) + `He_drop`
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Htoks_self with ⟨Hself_tok, _⟩
    let r_sum : Rat := optQpVal e_drop.q_ret + f_rel ℓ
    have hr_sum_nn : 0 ≤ r_sum := Rat.add_nonneg (optQpVal_nonneg _) (hf_rel_nn ℓ)
    have hr_sum_tot : r_sum + wit.callShrBag.cancelledFracSym ℓ = e_drop.q_tot.val := by
      have hs := e_drop.hsum; rw [he_drop_root] at hs; dsimp only [r_sum]; rw [hf_rel_self]; exact hs
    have Hphys_drop : e_drop.retTok ⊢@{IProp GF} smOptPinTokByPhys wit.S γt e_drop.ℓ_phys (optQpVal e_drop.q_ret) := by
      unfold AbsShrLoanLedgerEntry.retTok; cases hqr : e_drop.q_ret with
      | none => rw [optQpVal_none]; exact (sm_optPinTokByPhys_zero wit.S γt e_drop.ℓ_phys).2
      | some q => rw [optQpVal_some]; unfold smOptPinTokByPhys; simp only [q.2, ↓reduceDIte, e_drop.hS]; exact .rfl
    have Hself_phys : smOptPinTokByRoot wit.L wit.S γt ℓ (f_rel ℓ) ⊢@{IProp GF}
        smOptPinTokByPhys wit.S γt e_drop.ℓ_phys (f_rel ℓ) := by
      unfold smOptPinTokByRoot; rw [← he_drop_root, e_drop.hL]; exact .rfl
    ihave Hphys_sum := sm_optPinTokByPhys_add wit.S γt e_drop.ℓ_phys (optQpVal_nonneg e_drop.q_ret) (hf_rel_nn ℓ) $$
      [He_drop Hself_tok]
    · isplitl [He_drop]; · iapply Hphys_drop; iexact He_drop
      · iapply Hself_phys; iexact Hself_tok
    -- 6. Branch on `wit.callShrBag.cancelledFracSym ℓ == 0` -> `(bag', extShrRetired', Hbag', Hret', hfAbsFree')`
    let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
      if !p.isCancelled && (p.aid == A.id) && (pre.length < p.idx) then { p with idx := p.idx - 1 } else p
    let trW : CallShrRegionWand T GF Eff pc wit.S wit.L γt → CallShrRegionWand T GF Eff pc wit.S wit.L γt := fun w =>
      { w with
        parkedIn := w.parkedIn.map trP
        hinTokens := by
          have hmap : (w.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def, trP]; split <;> rfl
          rw [hmap]; exact w.hinTokens }
    let depPred : CallShrRegionWand T GF Eff pc wit.S wit.L γt → Bool := fun w =>
      w.retLoans.any (fun p => p.1 == ℓ) && w.retCollected.all (fun c => c.1 != ℓ)
    let sp := sdsSplitFirst depPred wit.callShrBag.wands
    have hsp_eq := (sdsSplitFirst_props depPred wit.callShrBag.wands).1
    have hsp_fst := (sdsSplitFirst_props depPred wit.callShrBag.wands).2.1
    have hsp_snd := (sdsSplitFirst_props depPred wit.callShrBag.wands).2.2
    let bag' : CallShrWandsBag T GF Eff pc wit.S wit.L γt :=
      if wit.callShrBag.cancelledFracSym ℓ == 0 then
        match sp.2 with
        | w :: postW => { bag₀ with wands := sp.1.map trW ++ (trW w).deposit ℓ 1 :: postW.map trW }
        | [] => bag₀
      else
        let q_ret' : Option Qp := if hpos : 0 < r_sum then some ⟨r_sum, hpos⟩ else none
        { bag₀ with
          relays := { ℓ_root := ℓ, ℓ_phys := e_drop.ℓ_phys, pin := e_drop.pin
                      q_ret := q_ret', q_tot := e_drop.q_tot, hL := he_drop_root ▸ e_drop.hL, hS := e_drop.hS } :: bag₀.relays }
    let extShrRetired' : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc) :=
      if (wit.callShrBag.cancelledFracSym ℓ == 0 && sp.2.isEmpty) || !e_drop.pin.isCallRetHi then
        (ℓ, e_drop.ℓ_phys, e_drop.q_tot, e_drop.pin) :: ret_ext
      else ret_ext
    have hbag_wands_map_parked : bag'.wands.map (·.parkedIn) = bag₀.wands.map (·.parkedIn) := by
      dsimp only [bag']; split
      · cases h2 : sp.2 with
        | nil => rfl
        | cons w postW =>
          have hbag₀_eq : bag₀.wands = sp.1.map trW ++ (trW w) :: postW.map trW := by
            have := congrArg (List.map trW) hsp_eq
            rw [h2, List.map_append, List.map_cons] at this
            exact this.symm
          simp only [hbag₀_eq, List.map_append, List.map_cons]; rfl
      · rfl
    have hbag'_canc : bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym := by
      funext ℓ_r
      have h1 : bag'.cancelledFracSym ℓ_r = bag₀.cancelledFracSym ℓ_r := by
        unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs
        have aux : ∀ (ws₁ ws₂ : List (CallShrRegionWand T GF Eff pc wit.S wit.L γt)),
            ws₁.map (·.parkedIn) = ws₂.map (·.parkedIn) →
            (ws₁.flatMap fun w => w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ_r) then p.q_in.val else 0) =
              (ws₂.flatMap fun w => w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ_r) then p.q_in.val else 0) := by
          intro ws₁ ws₂ heq; induction ws₁ generalizing ws₂ with
          | nil => cases ws₂ <;> simp at heq; rfl
          | cons a ws₁ ih => cases ws₂ with | nil => simp at heq | cons b ws₂ =>
            simp only [List.map_cons, List.cons.injEq] at heq; simp only [List.flatMap_cons, heq.1, ih ws₂ heq.2]
        exact congrArg List.sum (aux _ _ hbag_wands_map_parked)
      exact h1.trans (hbag0_canc ℓ_r)
    have hdep_equiv : ∀ (ws : List (CallShrRegionWand T GF Eff pc wit.S wit.L γt)),
        CallShrWandsBag.WandListWf Ω ws wit.callShrBag.relays →
        ∀ w ∈ ws, depPred w = true ↔ ∃ p ∈ w.retLoans, p.1 = ℓ ∧ p ∉ w.retCollected := by
      intro ws; induction ws with
      | nil => intro _ _ h; cases h
      | cons u us ih =>
        intro hwf w hw
        rcases List.mem_cons.mp hw with rfl | htl
        · constructor
          · intro hd
            simp only [depPred, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne] at hd
            obtain ⟨p, hp, hpl⟩ := hd.1
            exact ⟨p, hp, hpl, fun hc => hd.2 p hc hpl⟩
          · rintro ⟨p, hp, hpl, hnc⟩
            simp only [depPred, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne]
            refine ⟨⟨p, hp, hpl⟩, fun c hc hcl => hnc ?_⟩
            have hc_ret := hwf.2.2.2.2.2.2.1 c hc
            have hnd := hwf.1.1
            have : c = p := sds_nodup_fst_eq hnd hc_ret hp (hcl.trans hpl.symm)
            exact this ▸ hc
        · exact ih hwf.2.2.2.2.2.2.2.2 w htl
    have hq1_of_ret : ∀ (ws : List (CallShrRegionWand T GF Eff pc wit.S wit.L γt)),
        CallShrWandsBag.WandListWf Ω ws wit.callShrBag.relays →
        ∀ w ∈ ws, ∀ p ∈ w.retLoans, p.1 = ℓ → p = (ℓ, 1) ∧ e_drop.q_tot = 1 ∧ e_drop.pin.isCallRetHi = true := by
      intro ws; induction ws with
      | nil => intro _ _ h; cases h
      | cons u us ih =>
        intro hwf w hw p hp hpl
        rcases List.mem_cons.mp hw with rfl | htl
        · obtain ⟨hp2, pin', hSpin', hsc'⟩ := hwf.1.2 p hp
          have hSpin_e : wit.S.get? (wit.L p.1) = some e_drop.pin := by
            rw [hpl, ← he_drop_root, e_drop.hL]; exact e_drop.hS
          rw [hSpin_e, Option.some.injEq] at hSpin'; subst hSpin'
          exact ⟨Prod.ext hpl hp2, e_drop.hscaledQtot (e_drop.pin.isScaledHi_of_isCallRetHi hsc'), hsc'⟩
        · exact ih hwf.2.2.2.2.2.2.2.2 w htl p hp hpl
    have hfAbsFree' : CallShrWandsBag.fAbsFreeCoherent Ω_upd F_abs' F_abs_free' bag' := by
      refine sm_callShrWandsBag_dropAbsEntry_fAbsFree_relay wit.callShrBag hA hwf.partialWF.allUniqueAbs hes hfresh
        hfs_eq hgs_eq hlp_f hls_f hlp_g hls_g hfAbsFree bag' ?_
      by_cases hcanc : (wit.callShrBag.cancelledFracSym ℓ == 0) = true
      · left; refine ⟨beq_iff_eq.mp hcanc, ?_⟩
        cases h2 : sp.2 with
        | nil =>
          left; refine ⟨by dsimp only [bag']; simp [hcanc, h2], fun w hw p hp hnc hpl => ?_⟩
          have hw₁ : w ∈ sp.1 := by have h1 := hsp_eq; rw [h2, List.append_nil] at h1; rwa [← h1]
          have hd_f := hsp_fst w hw₁
          have h_eq := (hdep_equiv wit.callShrBag.wands hfAbsFree.2.2.2 w hw).mpr ⟨p, hp, hpl, hnc⟩
          rw [hd_f] at h_eq; cases h_eq
        | cons w₀ postW₀ =>
          have hw_sp0 : wit.callShrBag.wands = sp.1 ++ w₀ :: postW₀ := by rw [← hsp_eq, h2]
          have hpre_ne : ∀ u ∈ sp.1, ∀ p ∈ u.retLoans, p ∉ u.retCollected → p.1 ≠ ℓ := fun u hu p hp hnc hpl => by
            have hu_mem : u ∈ wit.callShrBag.wands := hw_sp0 ▸ List.mem_append_left _ hu
            have hd_f := hsp_fst u hu
            have h_eq := (hdep_equiv wit.callShrBag.wands hfAbsFree.2.2.2 u hu_mem).mpr ⟨p, hp, hpl, hnc⟩
            rw [hd_f] at h_eq; cases h_eq
          have hw₀_mem : w₀ ∈ wit.callShrBag.wands := hw_sp0 ▸ List.mem_append_right _ (.head _)
          obtain ⟨p₀, hp₀, hp0l, hp0nc⟩ := (hdep_equiv wit.callShrBag.wands hfAbsFree.2.2.2 w₀ hw₀_mem).mp (hsp_snd w₀ postW₀ h2)
          obtain ⟨rfl_p, _, _⟩ := hq1_of_ret wit.callShrBag.wands hfAbsFree.2.2.2 w₀ hw₀_mem p₀ hp₀ hp0l
          right; refine ⟨sp.1, w₀, postW₀, hw_sp0, hpre_ne, hp₀, hp0nc, ?_⟩
          dsimp only [bag']; simp only [hcanc, ↓reduceIte, h2]; rfl
      · right
        refine ⟨_, rfl, ?_, he_drop_root ▸ e_drop.hL ▸ e_drop.hS, e_drop.hscaledQtot, by dsimp only [bag']; simp [hcanc]⟩
        dsimp only; split
        · rw [optQpVal_some]; exact hr_sum_tot
        · rename_i hnp; have hr0 : r_sum = 0 := sm_optPinTok_nonneg_of_not_pos hr_sum_nn hnp
          rw [optQpVal_none]; rw [hr0] at hr_sum_tot; exact hr_sum_tot
    ihave Hbag_ret : iprop(bag'.inv ∗ [∗list] r ∈ extShrRetired', CharonExtRetEntryProp bag'.relays r) $$
      [Hbag Hphys_sum Hret_ext]
    · by_cases hcanc : (wit.callShrBag.cancelledFracSym ℓ == 0) = true
      · have hcanc0 : wit.callShrBag.cancelledFracSym ℓ = 0 := beq_iff_eq.mp hcanc
        have hsum_eq_qt : r_sum = e_drop.q_tot.val := by rw [hcanc0, Rat.add_zero] at hr_sum_tot; exact hr_sum_tot
        ihave Htok_qt : e_drop.pin.tokOf γt e_drop.q_tot e_drop.ℓ_phys $$ [Hphys_sum]
        · irevert Hphys_sum; rw [hsum_eq_qt]; unfold smOptPinTokByPhys
          simp only [e_drop.q_tot.2, ↓reduceDIte, e_drop.hS]
          have hqt_mk : (⟨e_drop.q_tot.val, e_drop.q_tot.2⟩ : Qp) = e_drop.q_tot := Subtype.ext rfl
          rw [hqt_mk]; iintro H; iexact H
        cases h2 : sp.2 with
        | nil =>
          have hbag_eq : bag' = bag₀ := by dsimp only [bag']; simp [hcanc, h2]
          have hext_eq : extShrRetired' = (ℓ, e_drop.ℓ_phys, e_drop.q_tot, e_drop.pin) :: ret_ext := by
            simp [extShrRetired', hcanc, h2]
          rw [hbag_eq, hext_eq]
          isplitl [Hbag]
          · iapply (sm_callShrWandsBag_dropAbsEntry_inv wit.callShrBag A.id pre.length).1; iexact Hbag
          · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
            isplitl [Htok_qt]; { unfold CharonExtRetEntryProp; ileft; iexact Htok_qt }; { iexact Hret_ext }
        | cons w₀ postW₀ =>
          have hbag_eq : bag' = { bag₀ with wands := sp.1.map trW ++ (trW w₀).deposit ℓ 1 :: postW₀.map trW } := by
            dsimp only [bag']; simp [hcanc, h2]
          have hw₀_mem : w₀ ∈ wit.callShrBag.wands := by rw [← hsp_eq, h2]; exact List.mem_append_right _ (.head _)
          obtain ⟨p₀, hp₀, hp0l, _⟩ := (hdep_equiv wit.callShrBag.wands hfAbsFree.2.2.2 w₀ hw₀_mem).mp (hsp_snd w₀ postW₀ h2)
          obtain ⟨_, hqt_1, hcr_w₀⟩ := hq1_of_ret wit.callShrBag.wands hfAbsFree.2.2.2 w₀ hw₀_mem p₀ hp₀ hp0l
          have hext_eq : extShrRetired' = ret_ext := by simp [extShrRetired', hcanc, h2, hcr_w₀]
          ihave Htok_1 : e_drop.pin.tokOf γt 1 (wit.L ℓ) $$ [Htok_qt]
          · rw [← he_drop_root, e_drop.hL, ← hqt_1]; iexact Htok_qt
          ihave Hbag₀ : bag₀.inv $$ [Hbag]
          · iapply (sm_callShrWandsBag_dropAbsEntry_inv wit.callShrBag A.id pre.length).1; iexact Hbag
          have hbag₀_sp : bag₀.wands = sp.1.map trW ++ (trW w₀) :: postW₀.map trW := by
            have := congrArg (List.map trW) hsp_eq; rw [h2, List.map_append, List.map_cons] at this; exact this.symm
          ihave Hbag₀_sp : ({ wands := sp.1.map trW ++ (trW w₀) :: postW₀.map trW,
              subpins := bag₀.subpins, relays := bag₀.relays, addrPins := bag₀.addrPins } :
              CallShrWandsBag T GF Eff pc wit.S wit.L γt).inv $$ [Hbag₀]
          · rw [← hbag₀_sp]; iexact Hbag₀
          rw [hbag_eq, hext_eq]
          isplitr [Hret_ext]
          · iapply (CallShrWandsBag.depositAt (pre := sp.1.map trW) (post := postW₀.map trW) (w := trW w₀)
              (subpins := bag₀.subpins) (relays := bag₀.relays) (addrPins := bag₀.addrPins)
              (ℓ_ret := ℓ) (q_ret := 1) (pin := e_drop.pin) (he_drop_root ▸ e_drop.hL ▸ e_drop.hS))
            iframe Hbag₀_sp Htok_1
          · iexact Hret_ext
      · let q_ret' : Option Qp := if hpos : 0 < r_sum then some ⟨r_sum, hpos⟩ else none
        let r_new : CallRelayLedgerEntry T GF Eff pc wit.S wit.L γt :=
          { ℓ_root := ℓ, ℓ_phys := e_drop.ℓ_phys, pin := e_drop.pin, q_ret := q_ret', q_tot := e_drop.q_tot
            hL := he_drop_root ▸ e_drop.hL, hS := e_drop.hS }
        ihave Hr_tok : r_new.retTok $$ [Hphys_sum]
        · irevert Hphys_sum; dsimp only [CallRelayLedgerEntry.retTok, r_new, q_ret']
          by_cases hpos : 0 < r_sum
          · simp only [hpos, ↓reduceDIte]; unfold smOptPinTokByPhys; simp only [hpos, ↓reduceDIte, e_drop.hS]; iintro H; iexact H
          · simp only [hpos, ↓reduceDIte]; iintro _; itrivial
        have hbag_eq : bag' = { bag₀ with relays := r_new :: bag₀.relays } := by
          dsimp only [bag']; simp [hcanc, r_new, q_ret']
        rw [hbag_eq]
        ihave Hret_ext' := (CharonExtRetList_congr_relays (relays₁ := wit.callShrBag.relays)
          (relays₂ := r_new :: bag₀.relays) ret_ext (fun rel hrel _ => ⟨rel, .tail _ hrel, rfl, rfl, rfl⟩)) $$ Hret_ext
        isplitr [Hret_ext']
        · unfold CallShrWandsBag.inv; dsimp only
          icases Hbag with ⟨Hw, Hrl, Hadd⟩
          isplitl [Hw]
          · irevert Hw; unfold sm_callShrWandsBag_dropAbsEntry; dsimp only; rw [BigSepL.bigSepL_map]
            iintro Hw; iapply (BigSepL.bigSepL_mono fun {_} {_} _ => .rfl); iexact Hw
          · isplitr [Hadd]
            · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hr_tok Hrl
            · iexact Hadd
        · dsimp only
          cases hcr : e_drop.pin.isCallRetHi
          · have hext_eq : extShrRetired' = (ℓ, e_drop.ℓ_phys, e_drop.q_tot, e_drop.pin) :: ret_ext := by
              simp [extShrRetired', hcanc, hcr]
            rw [hext_eq]; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
            isplitr [Hret_ext']
            · unfold CharonExtRetEntryProp; iright; ipureintro; exact ⟨hcr, r_new, .head _, rfl, rfl, rfl⟩
            · iexact Hret_ext'
          · have hext_eq : extShrRetired' = ret_ext := by simp [extShrRetired', hcanc, hcr]
            rw [hext_eq]; iexact Hret_ext'
    icases Hbag_ret with ⟨Hbag', Hret'⟩
    -- 7. Remaining `CharonStateInterpBody` components
    have hbagRet' : ∀ w ∈ bag'.wands, ∀ p ∈ w.retCollected, (wit.S.get? (wit.L p.1)).isSome = true := by
      intro w hw p hp
      dsimp only [bag'] at hw; split at hw
      · cases h2 : sp.2 with
        | nil => rw [h2] at hw; obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw; exact wit.callShrBagRetPinned w₀ hw₀ p hp
        | cons w₀ postW₀ =>
          rw [h2] at hw; simp only [List.mem_append, List.mem_cons, List.mem_map] at hw
          rcases hw with ⟨u, hu, rfl⟩ | (rfl | ⟨u, hu, rfl⟩)
          · exact wit.callShrBagRetPinned u (by rw [← hsp_eq]; exact List.mem_append_left _ hu) p hp
          · simp only [CallShrRegionWand.deposit, List.mem_cons] at hp
            rcases hp with rfl | htl
            · rw [← he_drop_root, e_drop.hL, e_drop.hS]; rfl
            · exact wit.callShrBagRetPinned w₀ (by rw [← hsp_eq, h2]; exact List.mem_append_right _ (.head _)) p htl
          · exact wit.callShrBagRetPinned u (by rw [← hsp_eq, h2]; exact List.mem_append_right _ (.tail _ hu)) p hp
      · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw; exact wit.callShrBagRetPinned w₀ hw₀ p hp
    have hbagParked' : ∀ w ∈ bag'.wands, ∀ p ∈ w.parkedIn, (wit.S.get? (wit.L p.ℓ_in)).isSome = true := by
      intro w hw p hp
      dsimp only [bag'] at hw; split at hw
      · cases h2 : sp.2 with
        | nil =>
          rw [h2] at hw; obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
          have hℓ_eq : (if !p₀.isCancelled && (p₀.aid == A.id) && (pre.length < p₀.idx) then { p₀ with idx := p₀.idx - 1 } else p₀).ℓ_in = p₀.ℓ_in := by split <;> rfl
          rw [hℓ_eq]; exact wit.callShrBagParkedPinned w₀ hw₀ p₀ hp₀
        | cons w₀ postW₀ =>
          rw [h2] at hw; simp only [List.mem_append, List.mem_cons, List.mem_map] at hw
          rcases hw with ⟨u, hu, rfl⟩ | (rfl | ⟨u, hu, rfl⟩)
          · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
            have hℓ_eq : (trP p₀).ℓ_in = p₀.ℓ_in := by dsimp only [trP]; split <;> rfl
            rw [hℓ_eq]; exact wit.callShrBagParkedPinned u (by rw [← hsp_eq]; exact List.mem_append_left _ hu) p₀ hp₀
          · simp only [CallShrRegionWand.deposit, List.mem_map] at hp; obtain ⟨p₀, hp₀, rfl⟩ := hp
            have hℓ_eq : (trP p₀).ℓ_in = p₀.ℓ_in := by dsimp only [trP]; split <;> rfl
            rw [hℓ_eq]; exact wit.callShrBagParkedPinned w₀ (by rw [← hsp_eq, h2]; exact List.mem_append_right _ (.head _)) p₀ hp₀
          · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
            have hℓ_eq : (trP p₀).ℓ_in = p₀.ℓ_in := by dsimp only [trP]; split <;> rfl
            rw [hℓ_eq]; exact wit.callShrBagParkedPinned u (by rw [← hsp_eq, h2]; exact List.mem_append_right _ (.tail _ hu)) p₀ hp₀
      · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
        have hℓ_eq : (if !p₀.isCancelled && (p₀.aid == A.id) && (pre.length < p₀.idx) then { p₀ with idx := p₀.idx - 1 } else p₀).ℓ_in = p₀.ℓ_in := by split <;> rfl
        rw [hℓ_eq]; exact wit.callShrBagParkedPinned w₀ hw₀ p₀ hp₀
    have hbagSub' : ∀ s ∈ bag'.subpins,
        (∀ ℓ₀, s.e_half.valSym.containsBorrowShrRes ℓ₀ = true → (wit.S.get? (wit.L ℓ₀)).isSome = true) ∧
        (∀ ℓ₀, (s.e_half.inner.containsLoanShr ℓ₀ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ₀ = true) →
          (wit.S.get? (wit.L ℓ₀)).isSome = true) := by
      rw [show bag'.subpins = wit.callShrBag.subpins from by dsimp only [bag']; split; { cases sp.2 <;> rfl }; { rfl }]
      exact wit.callShrSubpinsPinned
    have hsymBFree' : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free bag' := by
      have hsp_eq' : bag'.subpins = wit.callShrBag.subpins := by dsimp only [bag']; split; { cases sp.2 <;> rfl }; { rfl }
      exact ⟨hsp_eq' ▸ hsymBFree.1, hsp_eq' ▸ hsymBFree.2.1, hsp_eq' ▸ hsymBFree.2.2⟩
    have hsb_sub : ∀ σ, Ω_upd.containsSymB σ → Ω.containsSymB σ := fun σ hc =>
      False.elim (hsb_facts'.1 σ hc)
    have hsyms_sub : ∀ s ∈ Ω_upd.allSyms, s ∈ Ω.allSyms := fun s hs => by
      rw [mem_allSyms_iff_containsSym] at hs ⊢
      rcases hs with h1 | h2 | ⟨B, hB, ha⟩
      · exact Or.inl (by simpa [SymState.getLocal?, hloc_upd] using h1)
      · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, han_upd] using h2))
      · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact Or.inr (Or.inr ⟨B, hB0, ha⟩)
        obtain ⟨e, he, hce⟩ := List.any_eq_true.mp ha
        exact Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e, hsub_ent e he, hce⟩⟩)
    have habs_sub : ∀ B ∈ Ω_upd.abs, ∀ e ∈ B.entries, ∃ B₀ ∈ Ω.abs, e ∈ B₀.entries := fun B hB e he => by
      rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact ⟨B, hB0, he⟩; exact ⟨A, hA0, hsub_ent e he⟩
    have habs_shr : ∀ ℓ' aid₀ idx₀ C₀ sn₀, ℓ' ≠ ℓ →
        findLoanShr? Ω ℓ' = some (.absHole aid₀ idx₀ C₀) →
        (SymReadTarget.absHole aid₀ idx₀ C₀).read? Ω = some (.loanShr ℓ' sn₀) →
        ∃ t', findLoanShr? Ω_upd ℓ' = some t' ∧ t'.isHoleTarget = true ∧
          t'.read? Ω_upd = some (.loanShr ℓ' sn₀) := fun ℓ' aid₀ idx₀ C₀ sn₀ hne hf0 hr0 => by
      refine os_findLoanShr?_abs_preserve hloc_upd.symm han_upd.symm hwf'.partialWF.allUniqueAbs hwf'.partialWF.uniqueLoanDefs hf0 ?_
      simp only [SymReadTarget.read?] at hr0
      cases hfa : Ω.findAbs? aid₀ <;> simp only [hfa] at hr0 <;> try contradiction
      rename_i A₀; cases hent : A₀.entries[idx₀]? <;> simp only [hent] at hr0 <;> try contradiction
      rename_i e₀; simp only [Option.bind_eq_some_iff] at hr0; rcases hr0 with ⟨v₀, hv₀, hex₀⟩
      have hA₀_mem := List.mem_of_find?_eq_some hfa
      by_cases ha : A₀.id = A.id
      · have hA_eq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hA₀_mem ha; subst hA_eq
        have hne_len : idx₀ ≠ pre.length := fun heq => by
          subst heq
          have he_eq : e₀ = .loanShr ℓ snap := by
            rw [hes, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hent
            cases hent; rfl
          subst he_eq; simp only [AbsProjEntry.val?, Option.some.injEq] at hv₀; subst hv₀
          cases C₀ with
          | hole => simp only [SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanShr.injEq] at hex₀; exact hne hex₀.1.symm
          | loanShr _ C' =>
            simp only [SymValCtx.extract?] at hex₀; split at hex₀ <;> try contradiction
            have hcon : snap.containsLoanShr ℓ' = true := SymVal.containsLoanShr_of_extract? C' snap sn₀ hex₀
            rw [hdrop_facts.1 ℓ'] at hcon; cases hcon
          | _ => simp [SymValCtx.extract?] at hex₀
        by_cases hlt : idx₀ < pre.length
        · refine ⟨A', hA'_mem, idx₀, C₀, ?_⟩
          dsimp only [A']; rw [List.getElem?_append_left hlt]
          have he_pre : pre[idx₀]? = some e₀ := by
            rw [hes, List.getElem?_append_left (by simp; omega), List.getElem?_append_left hlt] at hent; exact hent
          rw [he_pre]; simp [hv₀, hex₀]
        · refine ⟨A', hA'_mem, idx₀ - 1, C₀, ?_⟩
          dsimp only [A']; rw [List.getElem?_append_right (by omega)]
          have he_suf : suf[idx₀ - 1 - pre.length]? = some e₀ := by
            rw [hes, List.append_assoc, List.getElem?_append_right (by omega)] at hent
            cases hd : idx₀ - pre.length with
            | zero => omega
            | succ d => rw [hd] at hent; simp only [List.getElem?_cons_succ] at hent; simpa [show idx₀ - 1 - pre.length = d by omega] using hent
          rw [he_suf]; simp [hv₀, hex₀]
      · refine ⟨A₀, ?_, idx₀, C₀, ?_⟩
        · rw [hupd_eq]; simp only [SymState.updateAbs, List.mem_map]; exact ⟨A₀, hA₀_mem, by simp [beq_false_of_ne ha]⟩
        · rw [hent]; simp [hv₀, hex₀]
    have hnoSymB_e : ∀ σ e, Ω.containsSymB σ → wit.Γ_symB.get? σ = some e →
        e.valSym.containsBorrowShrRes ℓ = false ∧ e.inner.containsBorrowShrRes ℓ = false :=
      fun σ _ hc => False.elim (hsb_facts.1 σ hc)
    have hcoh' := os_symEnvCoherence_congr_p2_ne ℓ hloc_upd.symm han_upd.symm rfl hnoBor hsb_sub habs_sub hnoSymB_e habs_shr rfl hcoh
    have hsbLeaf' := os_symBLeafCoherent_congr_merge rfl hsyms_sub hsb_sub hsbLeaf
    have hbm_iff : ∀ ℓ₀ v₀, AbsProjEntry.borrowMut ℓ₀ v₀ ∈ A'.entries ↔ AbsProjEntry.borrowMut ℓ₀ v₀ ∈ A.entries :=
      fun ℓ₀ v₀ => ⟨fun h => hsub_ent _ h, fun h => by
        rw [hes] at h; exact (List.mem_append.mp h).elim
          (fun h1 => (List.mem_append.mp h1).elim (fun a => List.mem_append_left _ a) (fun b => by simp at b))
          (fun h2 => List.mem_append_right _ h2)⟩
    have hlm_iff : ∀ ℓ₀ ty₀, AbsProjEntry.loanMut ℓ₀ ty₀ ∈ A'.entries ↔ AbsProjEntry.loanMut ℓ₀ ty₀ ∈ A.entries :=
      fun ℓ₀ ty₀ => ⟨fun h => hsub_ent _ h, fun h => by
        rw [hes] at h; exact (List.mem_append.mp h).elim
          (fun h1 => (List.mem_append.mp h1).elim (fun a => List.mem_append_left _ a) (fun b => by simp at b))
          (fun h2 => List.mem_append_right _ h2)⟩
    have hwire' : CharonWireCoherent Ω_upd env_exec.innerOrigin wit.ectx := by
      refine ⟨hwire.outerPipeIn_backed, fun C hC o r τ hm => ?_, fun P hP o r τ hm => ?_,
        fun A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ ℓ₂ ty₂ he₂ heq => ?_,
        fun A₁ hA₁ hc₁ ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hne => ?_,
        fun Ao hAo ℓ₀ ty_in he htb r τ hne hcr hgb ⟨P₀, hP₀, hp0, hr0⟩ => ?_,
        fun P hP hcP ℓ₀ v₀ ty₀ he hpt htb r τ hne hcr hgb ⟨C₀, hC₀, hp0, hr0⟩ => ?_⟩
      · have ⟨C₀, hC₀, hCid, hCreg, hCpar, _⟩ : ∃ C₀ ∈ Ω.abs, C₀.id = C.id ∧ C₀.regions = C.regions ∧ C₀.parents = C.parents := by
          rcases hsub_abs C hC with hC0 | ⟨rfl, hA0⟩; exact ⟨C, hC0, rfl, rfl, rfl⟩; exact ⟨A, hA0, rfl, rfl, rfl⟩
        rw [← hCid] at hm; obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerIn_backed C₀ hC₀ o r τ hm
        refine ⟨hCreg ▸ hr1, hr2, ?_⟩
        rcases hdisj with ⟨P, hP, hp1, ℓ₁, v₁, ty₁, he_p, rest⟩ | ⟨M, hM, hmpar, hcM⟩
        · left; by_cases hp_id : P.id = A.id
          · have hPA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hP hp_id; subst hPA
            exact ⟨A', hA'_mem, hCpar ▸ hp1, ℓ₁, v₁, ty₁, (hbm_iff ℓ₁ v₁).mpr he_p, rest⟩
          · exact ⟨P, hupd_eq ▸ List.mem_map.mpr ⟨P, hP, by simp [beq_false_of_ne hp_id]⟩, hCpar ▸ hp1, ℓ₁, v₁, ty₁, he_p, rest⟩
        · right; by_cases hm_id : M.id = A.id
          · have hMA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hM hm_id; subst hMA
            exact ⟨A', hA'_mem, hCpar ▸ hmpar, hcM⟩
          · exact ⟨M, hupd_eq ▸ List.mem_map.mpr ⟨M, hM, by simp [beq_false_of_ne hm_id]⟩, hCpar ▸ hmpar, hcM⟩
      · have ⟨P₀, hP₀, hPid, hPreg, hPpar⟩ : ∃ P₀ ∈ Ω.abs, P₀.id = P.id ∧ P₀.regions = P.regions ∧ P₀.parents = P.parents := by
          rcases hsub_abs P hP with hP0 | ⟨rfl, hA0⟩; exact ⟨P, hP0, rfl, rfl, rfl⟩; exact ⟨A, hA0, rfl, rfl, rfl⟩
        rw [← hPid] at hm; obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerOut_backed P₀ hP₀ o r τ hm
        refine ⟨hPreg ▸ hr1, hr2, ?_⟩
        rcases hdisj with ⟨Al, hAl, hpa, ℓ₁, ty₁, hm_al, rest⟩ | ⟨M, hM, hmpar, hcM⟩
        · left; by_cases ha_id : Al.id = A.id
          · have hAlA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hAl ha_id; subst hAlA
            exact ⟨A', hA'_mem, hPpar ▸ hpa, ℓ₁, ty₁, (hlm_iff ℓ₁ ty₁).mpr hm_al, rest⟩
          · exact ⟨Al, hupd_eq ▸ List.mem_map.mpr ⟨Al, hAl, by simp [beq_false_of_ne ha_id]⟩, hPpar ▸ hpa, ℓ₁, ty₁, hm_al, rest⟩
        · right; by_cases hm_id : M.id = A.id
          · have hMA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hM hm_id; subst hMA
            exact ⟨A', hA'_mem, hPpar ▸ hmpar, hcM⟩
          · exact ⟨M, hupd_eq ▸ List.mem_map.mpr ⟨M, hM, by simp [beq_false_of_ne hm_id]⟩, hPpar ▸ hmpar, hcM⟩
      · obtain ⟨A₁₀, hA₁₀, he₁₀⟩ := habs_sub A₁ hA₁ (.loanMut ℓ₁ ty₁) he₁
        obtain ⟨A₂₀, hA₂₀, he₂₀⟩ := habs_sub A₂ hA₂ (.loanMut ℓ₂ ty₂) he₂
        exact hwire.loanMut_origin_ty_compat A₁₀ hA₁₀ ℓ₁ ty₁ he₁₀ A₂₀ hA₂₀ ℓ₂ ty₂ he₂₀ heq
      · have ⟨A₁₀, hA₁₀, hc₁₀, he₁₀, he₂₀⟩ :
            ∃ A₁₀ ∈ Ω.abs, A₁₀.canEnd = true ∧ .borrowMut ℓ₁ v₁ ∈ A₁₀.entries ∧ .borrowMut ℓ₂ v₂ ∈ A₁₀.entries := by
          rcases hsub_abs A₁ hA₁ with h0 | ⟨rfl, hA0⟩
          · exact ⟨A₁, h0, hc₁, he₁, he₂⟩
          · exact ⟨A, hA0, hc₁, hsub_ent _ he₁, hsub_ent _ he₂⟩
        exact hwire.borrowMut_origin_inj A₁₀ hA₁₀ hc₁₀ ℓ₁ v₁ ty₁ he₁₀ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂₀ hpt₂ htb₂ hne
      · have ⟨Ao₀, hAo₀, hAoid, he₀⟩ : ∃ Ao₀ ∈ Ω.abs, Ao₀.id = Ao.id ∧ .loanMut ℓ₀ ty_in ∈ Ao₀.entries := by
          rcases hsub_abs Ao hAo with h0 | ⟨rfl, hA0⟩; exact ⟨Ao, h0, rfl, he⟩; exact ⟨A, hA0, rfl, hsub_ent _ he⟩
        have ⟨P₀', hP₀', hP0par, hP0reg⟩ : ∃ P₀' ∈ Ω.abs, Ao₀.id ∈ P₀'.parents ∧ r ∈ P₀'.regions := by
          rcases hsub_abs P₀ hP₀ with h0 | ⟨rfl, hA0⟩; exact ⟨P₀, h0, hAoid ▸ hp0, hr0⟩; exact ⟨A, hA0, hAoid ▸ hp0, hr0⟩
        obtain ⟨Pt, hPt, hp_t, hr_t, hin_t, hex_t⟩ :=
          hwire.innerOut_unsplit_complete_exact Ao₀ hAo₀ ℓ₀ ty_in he₀ htb r τ hne hcr hgb ⟨P₀', hP₀', hP0par, hP0reg⟩
        by_cases hpt_id : Pt.id = A.id
        · have hPtA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hPt hpt_id; subst hPtA
          exact ⟨A', hA'_mem, hAoid ▸ hp_t, hr_t, hin_t, hex_t⟩
        · exact ⟨Pt, hupd_eq ▸ List.mem_map.mpr ⟨Pt, hPt, by simp [beq_false_of_ne hpt_id]⟩, hAoid ▸ hp_t, hr_t, hin_t, hex_t⟩
      · have ⟨P₀, hP₀, hP0id, hP0can, he₀⟩ : ∃ P₀ ∈ Ω.abs, P₀.id = P.id ∧ P₀.canEnd = true ∧ .borrowMut ℓ₀ v₀ ∈ P₀.entries := by
          rcases hsub_abs P hP with h0 | ⟨rfl, hA0⟩; exact ⟨P, h0, rfl, hcP, he⟩; exact ⟨A, hA0, rfl, hcP, hsub_ent _ he⟩
        have ⟨C₀', hC₀', hC0par, hC0reg⟩ : ∃ C₀' ∈ Ω.abs, P₀.id ∈ C₀'.parents ∧ r ∈ C₀'.regions := by
          rcases hsub_abs C₀ hC₀ with h0 | ⟨rfl, hA0⟩; exact ⟨C₀, h0, hP0id ▸ hp0, hr0⟩; exact ⟨A, hA0, hP0id ▸ hp0, hr0⟩
        obtain ⟨Ct, hCt, hp_t, hr_t, hin_t, hex_t⟩ :=
          hwire.innerIn_unreleased_complete_exact P₀ hP₀ hP0can ℓ₀ v₀ ty₀ he₀ hpt htb r τ hne hcr hgb ⟨C₀', hC₀', hC0par, hC0reg⟩
        by_cases hct_id : Ct.id = A.id
        · have hCtA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hCt hct_id; subst hCtA
          exact ⟨A', hA'_mem, hP0id ▸ hp_t, hr_t, hin_t, hex_t⟩
        · exact ⟨Ct, hupd_eq ▸ List.mem_map.mpr ⟨Ct, hCt, by simp [beq_false_of_ne hct_id]⟩, hP0id ▸ hp_t, hr_t, hin_t, hex_t⟩
    have hpin_all' : AllShrRefLoansPinned Ω_upd wit.Γ_symB wit.S wit.L (ledger'.entries.map (·.snap)) [] :=
      ⟨by simpa [SymState.getLocal?, hloc_upd] using hpin_all.1,
       by simpa [SymState.getAnon?, han_upd] using hpin_all.2.1,
       fun B hB e he ℓ' hc => by obtain ⟨B₀, hB₀, he₀⟩ := habs_sub B hB e he; exact hpin_all.2.2.1 B₀ hB₀ e he₀ ℓ' hc,
       fun σ e hc _ => by exfalso; rcases hc with hc | hc; exact hsb_facts'.1 σ hc; cases hc,
       hsn_led ▸ hpin_all.2.2.2.2⟩
    have hloans_sub : ∀ ℓ₀ ∈ Ω_upd.allLoans, ℓ₀ ∈ Ω.allLoans := fun ℓ₀ hℓ₀ => by
      rw [mem_allLoans_iff_containsLoan] at hℓ₀ ⊢
      rcases hℓ₀ with h | h | h | ⟨B, hB, hc⟩
      · exact Or.inl (by simpa [SymState.getLocal?, hloc_upd] using h)
      · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, han_upd] using h))
      · exact Or.inr (Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hupd_eq] using h)))
      · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc; obtain ⟨B₀, hB₀, he₀⟩ := habs_sub B hB e he
        exact Or.inr (Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he₀, hce⟩⟩))
    have hlm_sub : ∀ ℓ₀ ty₀, hasLoanMutAt Ω_upd ℓ₀ ty₀ → hasLoanMutAt Ω ℓ₀ ty₀ := fun ℓ₀ ty₀ hm => by
      rcases hm with h | h | ⟨B, hB, e, he, hs⟩
      · exact Or.inl (by simpa [SymState.getLocal?, hloc_upd] using h)
      · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, han_upd] using h))
      · obtain ⟨B₀, hB₀, he₀⟩ := habs_sub B hB e he; exact Or.inr (Or.inr ⟨B₀, hB₀, e, he₀, hs⟩)
    have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω_upd :=
      os_unsizeReadyInv_mono hloans_sub hlm_sub
        (fun B hB => ⟨fun ℓ' ty hm => habs_sub B hB _ hm, fun ℓ' v hm => habs_sub B hB _ hm⟩) huns
    have hinj' : ExtRootLoanMapInj sc.ext Ω_upd sc.sglob wit.L :=
      os_extRootLoanMapInj_of_sub hinj (fun e _ ty h => by simpa [SymState.getStaticLoan?, hupd_eq] using h)
        (fun ℓ₀ hr => by
          rcases hr with ⟨sh, sn, hr⟩ | ⟨eg, heg, heq, hst⟩ | ⟨sh, ty, hr⟩ | ⟨he, hbm⟩
          · exact Or.inl ⟨sh, sn, by cases sh <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_upd, han_upd] using hr⟩
          · exact Or.inr (Or.inl ⟨eg, heg, heq, by simpa [SymState.getStaticLoan?, hupd_eq] using hst⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨sh, ty, by cases sh <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_upd, han_upd] using hr⟩))
          · refine Or.inr (Or.inr (Or.inr ⟨he, ?_⟩))
            rcases hbm with h | h | ⟨B, hB, hm⟩
            · exact Or.inl (by simpa [SymState.getLocal?, hloc_upd] using h)
            · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, han_upd] using h))
            · obtain ⟨e, he', hce⟩ := List.any_eq_true.mp hm; obtain ⟨B₀, hB₀, he₀⟩ := habs_sub B hB e he'
              exact Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he₀, hce⟩⟩))
        (fun ℓ₀ hns => by
          rcases hns with ⟨sh, sn, hr⟩ | ⟨sh, ty, hr⟩ | ⟨he, hbm⟩
          · exact Or.inl ⟨sh, sn, by cases sh <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_upd, han_upd] using hr⟩
          · exact Or.inr (Or.inl ⟨sh, ty, by cases sh <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_upd, han_upd] using hr⟩)
          · refine Or.inr (Or.inr ⟨he, ?_⟩)
            rcases hbm with h | h | ⟨B, hB, hm⟩
            · exact Or.inl (by simpa [SymState.getLocal?, hloc_upd] using h)
            · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, han_upd] using h))
            · obtain ⟨e, he', hce⟩ := List.any_eq_true.mp hm; obtain ⟨B₀, hB₀, he₀⟩ := habs_sub B hB e he'
              exact Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he₀, hce⟩⟩))
        (fun ℓ₀ ⟨sh, sn, hr⟩ => ⟨sh, sn, by cases sh <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_upd, han_upd] using hr⟩)
        (fun ℓ₀ ⟨B, hB, sn, hs⟩ => let ⟨B₀, hB₀, hs₀⟩ := habs_sub B hB _ hs; ⟨B₀, hB₀, sn, hs₀⟩)
    -- Update `InterpAbsDag` (`Hdag'`)
    irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwc, hwe, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    have hdag_repack : ([∗list] B ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
          wit.slotRes wit.U wit.ectx env_exec wit.edges B (wit.F_abs B.id)) ⊢@{IProp GF}
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U
          wit.ectx wit.edges wit.F_abs Ω env_exec := by
      iintro Hl; unfold InterpAbsDag; isplitr; · ipureintro; exact ⟨hwc, hwe, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩; · iexact Hl
    ihave Hdag0 := hdag_repack $$ HdagL
    icases (InterpAbsDag_focus_abs_update_F hA huniq) $$ Hdag0 with ⟨HA_dag, Hdag_close⟩
    have hsub_proj : ∀ σ r τ, SymStateProjTyAt Ω_upd σ r τ → SymStateProjTyAt Ω σ r τ := fun σ r τ hp => by
      rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
      · obtain ⟨B₀, hB₀, he₀⟩ := habs_sub B hB e he; exact Or.inl ⟨B₀, hB₀, e, he₀, hm⟩
      · refine Or.inr ⟨?_, hreg⟩; rcases hb with h1 | h2 | ⟨B, hB, e, he, hsub⟩
        · exact Or.inl (by simpa [SymState.getLocal?, hloc_upd] using h1)
        · exact Or.inr (Or.inl (by simpa [SymState.getAnon?, han_upd] using h2))
        · obtain ⟨B₀, hB₀, he₀⟩ := habs_sub B hB e he; exact Or.inr (Or.inr ⟨B₀, hB₀, e, he₀, hsub⟩)
    have hcoh_upd : ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => A')) := fun σ r τ₁ τ₂ h1 h2 =>
      hcoh_d σ r τ₁ τ₂ (hsub_proj σ r τ₁ (hupd_eq ▸ h1)) (hsub_proj σ r τ₂ (hupd_eq ▸ h2))
    have hmut_upd : MutLoanSlotTyCoherent sc.env wit.L wit.U (Ω.updateAbs A.id (fun _ => A')) := fun B hB e he ℓ₀ v₀ heq hv => by
      rw [← hupd_eq] at hB; obtain ⟨B₀, hB₀, he₀⟩ := habs_sub B hB e he
      obtain ⟨τ₂, hpt, hcomp_m, hwf_sl, hmatch⟩ := hmut_d B₀ hB₀ e he₀ ℓ₀ v₀ heq hv
      refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty (by rw [← hupd_eq] at hty; exact hlm_sub ℓ₀ ty hty)⟩
      unfold loanMutEraseTyCompat at hcomp_m ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hcomp_m ⊢
      refine ⟨hcomp_m.1, fun C hC => ?_⟩; rw [← hupd_eq] at hC
      rcases hsub_abs C hC with hC0 | ⟨rfl, hA0⟩; exact hcomp_m.2 C hC0
      simp only [AbsProjEntry.loanMutEraseTyCompat, List.all_eq_true]
      exact fun e₁ he₁ => (List.all_eq_true.mp (hcomp_m.2 A hA0)) e₁ (hsub_ent e₁ he₁)
    have hloans_A' : ∀ ℓ' ∈ loansInAbs A', ℓ' ∈ Ω.allLoans := fun ℓ' hℓ' => by
      rw [mem_loansInAbs_iff] at hℓ'; rw [mem_allLoans_iff_containsLoan]
      simp only [RegionAbs.containsLoan, List.any_eq_true] at hℓ'; rcases hℓ' with ⟨e, he, hce⟩
      exact Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, hsub_ent e he, hce⟩⟩))
    have hio_upd : ∀ ℓ' ∈ (Ω.updateAbs A.id (fun _ => A')).allLoans, env_exec.innerOrigin ℓ' ∈ env_exec.usedOrigins := fun ℓ' hℓ' =>
      hio_d ℓ' (hloans_sub ℓ' (hupd_eq ▸ hℓ'))
    ihave HA_dag' : OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_exec wit.edges A' (fs_pre ++ fs_suf) $$ [HA_dag]
    · irevert HA_dag; unfold OwnAbsDagEntry InterpAbsDagWand
      iintro ⟨%held, Hheld, %_, Hw⟩
      iexists held; isplitl [Hheld]; · iexact Hheld
      isplitr; · ipureintro; dsimp only [A']; simp [hlp_f, hls_f]
      iintro %m_in %TermPost %Ψ Hh Hpool_i Hin Hwin Hpar HexIn Hwp
      have Hin_full : InterpAbsInEntries sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U m_in A'.entries ⊢@{IProp GF}
          InterpAbsInEntries sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U m_in A.entries := by
        rw [hes]; dsimp only [A']; unfold InterpAbsInEntries
        iintro H; icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ H with ⟨Hp, Hs⟩
        iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [Hp]
        · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [Hp]; · iexact Hp
          iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; unfold InterpAbsInEntry; itrivial
        · iexact Hs
      irevert Hpar HexIn; dsimp only [A']; iintro Hpar HexIn
      ihave Hin' := Hin_full $$ Hin
      imod Hw $$ %m_in %TermPost %Ψ Hh Hpool_i Hin' Hwin Hpar HexIn Hwp with
        ⟨%m_out, %hdom, Hpool_o, Hout, Hwout, Hcons, HexOut, Hψ⟩
      imodintro; iexists m_out
      have hdom' : OutputKeyDom A' (wit.ectx.outWiresOf A'.id) (wit.ectx.retiredWires A'.id) m_out :=
        OutputKeyDom_mono (A := A) (A' := A') rfl (fun k hk => by
          have hout_eq : absOutKeys A = absOutKeys A' := by dsimp only [absOutKeys, A']; rw [hes]; simp [List.flatMap_append, absOutKeysOfEntry]
          rwa [← hout_eq]) hdom
      isplitr; · ipureintro; exact hdom'
      iframe Hpool_o Hwout Hcons HexOut Hψ
      irevert Hout; rw [hes, hfs_eq]; iintro Hout
      icases (InterpAbsOutEntries_append sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes
          (U := wit.U) m_out (pre ++ [.loanShr ℓ snap]) suf (fs_pre ++ [f_drop]) fs_suf (by simp [hlp_f])).mp $$ Hout with ⟨H12, H3⟩
      icases (InterpAbsOutEntries_append sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes
          (U := wit.U) m_out pre [.loanShr ℓ snap] fs_pre [f_drop] hlp_f.symm).mp $$ H12 with ⟨H1', _⟩
      iapply (InterpAbsOutEntries_append sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes
        (U := wit.U) m_out pre suf fs_pre fs_suf hlp_f.symm).mpr; iframe H1' H3
    ihave Hdag_upd := Hdag_close $$ %A' %(fs_pre ++ fs_suf) %env_exec %⟨rfl, rfl, hcoh_upd, hmut_upd, hloans_A', hio_upd, (fun _ h => h), (fun _ _ => rfl)⟩ HA_dag'
    have hperm_dag : (Ω.updateAbs A.id (fun _ => A')).abs.Perm Ω_upd.abs := by rw [hupd_eq]
    ihave Hdag' := InterpAbsDag_absPerm rfl rfl rfl hperm_dag $$ Hdag_upd
    -- Final `absLedger'` + `HanonMut'` + `statRes'` + `dynStatRes'`
    let absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_upd wit.F_loc wit.F_anon F_abs' wit.shrReqs [] bag'.cancelledFracSym :=
      { entries := by rw [hbag'_canc]; exact abs_entries'
        nodupRoot := by rw [hbag'_canc, hmr_a]; exact hnd_rem
        covers := fun ℓ_r ⟨B, hB, sn, hs⟩ => by
          have hne_r : ℓ_r ≠ ℓ := fun heq => by
            subst heq; exact hfresh (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.loanShr ℓ_r sn, hs, by simp [AbsProjEntry.containsLoan]⟩⟩)))
          have hhost0 : AbsHostedLoanShr Ω ℓ_r := by
            rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩; exact ⟨B, hB0, sn, hs⟩; exact ⟨A, hA0, sn, hsub_ent _ hs⟩
          obtain ⟨e, he, rfl⟩ := wit.absLedger.covers ℓ_r hhost0
          have hm_rem : e ∈ absRem := by
            rw [hsplit_abs, List.mem_append, List.mem_cons] at he
            rcases he with h1 | rfl | h2
            · exact List.mem_append_left _ h1
            · exact absurd rfl hne_r
            · exact List.mem_append_right _ h2
          have hm_map : e.ℓ_root ∈ absRem.map (·.ℓ_root) := List.mem_map_of_mem hm_rem
          rw [← hmr_a, List.mem_map] at hm_map; rcases hm_map with ⟨e', he', heq⟩
          exact ⟨by rw [hbag'_canc]; exact e', by revert he'; cases hbag'_canc; exact id, heq⟩ }
    ihave HabsLed'' : absLedger'.inv $$ [HabsLed']
    · unfold AbsShrLoanLedger.inv; dsimp only [absLedger']; rw [hbag'_canc]; iexact HabsLed'
    have habsSide' : wit.absShrSide.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (some wit.callShrBag.addrPins) :=
      AbsShrSidecar.Covers.of_addrPins (fun p' hp' => by
        simp only [List.mem_map] at hp'; rcases hp' with ⟨e', he', rfl⟩
        dsimp only [absLedger'] at he'; revert he'; rw [hbag'_canc]; intro he'
        obtain ⟨e, he, haid, hr, hp, hpin⟩ := hsub_a e' he'
        obtain ⟨s, hs, s1, s2, s3, s4⟩ := habsSide.1 (e.aid, e.ℓ_root, e.ℓ_phys, e.pin) (List.mem_map_of_mem (hsub_rem e he))
        exact ⟨s, hs, s1.trans haid.symm, s2.trans hr.symm, s3.trans hp.symm, s4.trans hpin.symm⟩) habsSide.2
    ihave HanonMut' := AnonMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge γt wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy?
      (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
      (fun _ _ _ _ _ hbr hev => os_evalSymVal_congr_loc_an_stat_guarded_p2 hloc_upd.symm han_upd.symm rfl
        (fun ℓ' => ℓ' ≠ ℓ)
        (fun ℓ' aid₀ idx₀ C₀ sn₀ hne hf0 hr0 => habs_shr ℓ' aid₀ idx₀ C₀ sn₀ hne hf0 hr0)
        (fun t ℓ' snap₀ ℓ₀ ht hr hs heq => hnoBor (heq ▸ sds_readTarget_loanShr_containsBorrowShrRes ht hr hs))
        rfl hev (fun ℓ₀ hc heq => hnoBor (heq ▸ hbr ℓ₀ hc)))
      (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ => .rfl)
      han_upd.symm wit.anonApp? wit.llbcAnon $$ HanonMut
    let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω_upd.crateStaticView sc.sglobSig) :=
      { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
        inView := fun x hx => by simpa [SymState.getStaticLoan?, hupd_eq] using wit.statRes.inView x hx
        covers := fun ℓ₀ τ₀ hs => wit.statRes.covers ℓ₀ τ₀ (by simpa [SymState.crateStaticView, SymState.getStaticLoan?, hupd_eq] using hs) }
    obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
      (fun _ _ h _ => by simpa [SymState.getStaticLoan?, hupd_eq] using h) (fun _ _ _ => rfl) (fun _ _ h => h.hpin) (fun _ _ h => h.hstat)
    let wit' : CharonStateWit sc γt Ω_upd env_exec :=
      { wit with F_abs := F_abs', F_abs_free := F_abs_free', complSyms := [],
        callShrBag := bag', callShrBagRetPinned := hbagRet', callShrBagParkedPinned := hbagParked',
        callShrSubpinsPinned := hbagSub', ledger := ledger', absLedger := absLedger',
        statRes := statRes', dynStatRes := dynStatRes', extShrRetired := extShrRetired' }
    have hp6' : CharonPass6Coh sc γt Ω_upd env_exec wit' :=
      { slotResWitSome := hp6.slotResWitSome
        ledgerPolyCompat := fun e' he' => by
          obtain ⟨e, he, _, _, _, hτ, _, _, _, _, _, hpty⟩ := hsub_l e' he'
          rw [← hτ, ← hpty]; exact hp6.ledgerPolyCompat e he
        absShrAligned := fun B hB ℓ' sn' hsn => by
          rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
          · exact hp6.absShrAligned B hB0 ℓ' sn' hsn
          · exact hp6.absShrAligned A hA0 ℓ' sn' (hsub_ent _ hsn)
        endableFlatMut := fun B hB hce ℓ' v' ty' hm => by
          rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
          · exact hp6.endableFlatMut B hB0 hce ℓ' v' ty' hm
          · exact hp6.endableFlatMut A hA0 hce ℓ' v' ty' (hsub_ent _ hm)
        opaqueBagCoh := hp6.opaqueBagCoh }
    have hret_sub : ∀ r ∈ wit.extShrRetired, r ∈ extShrRetired' := by
      intro r hr; dsimp only [extShrRetired']; split
      · exact List.mem_cons_of_mem _ (hret_sub0 r hr)
      · exact hret_sub0 r hr
    have hret_pin_or : ∀ r ∈ extShrRetired', r ∈ wit.extShrRetired ∨ wit.S.get? r.2.1 = some r.2.2.2 := by
      intro r hr; dsimp only [extShrRetired'] at hr; split at hr
      · rcases List.mem_cons.mp hr with rfl | htl
        · exact Or.inr e_drop.hS
        · exact hret_new0 r htl
      · exact hret_new0 r hr
    have hdrop_case : ∃ (q_tot : Qp) (pin : ShrLoanPinEntry T GF Eff pc),
        wit.S.get? (wit.L ℓ) = some pin ∧
        (pin.isScaledHi = true → q_tot = 1) ∧
        ((ℓ, wit.L ℓ, q_tot, pin) ∈ extShrRetired' ∨ pin.isCallRetHi = true) := by
      refine ⟨e_drop.q_tot, e_drop.pin, he_drop_root ▸ e_drop.hL ▸ e_drop.hS, e_drop.hscaledQtot, ?_⟩
      cases hcr : e_drop.pin.isCallRetHi
      · left
        have hLp_eq : wit.L ℓ = e_drop.ℓ_phys := he_drop_root ▸ e_drop.hL
        rw [hLp_eq]; simp [extShrRetired', hcr]
      · exact Or.inr rfl
    have hbag_addr : bag'.addrPins = wit.callShrBag.addrPins := by
      dsimp only [bag']; split; { cases sp.2 <;> rfl }; { rfl }
    imodintro; iexists env_exec; iframe Hpool Hψ
    have hΩ'_eq : Ω.updateAbsEntries aid (pre ++ suf) = Ω_upd := by rw [← hAid]
    rw [hΩ'_eq]
    iapply (CharonStateInterp_intro wit'); unfold CharonStateInterpBody
    isplitr; · ipureintro; exact hwf'
    isplitr; · ipureintro; exact hcoh'
    isplitr; · ipureintro; exact hinj'
    isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns', hsbLeaf', hqret', hbag_addr ▸ hlocSide', hbag_addr ▸ habsSide', hsymBFree', hfAbsFree', hp6',
      by simpa only [← hAid] using hExtPin wit F_abs' extShrRetired' hwf hfAbsFree hA hes rfl rfl hret_sub hret_pin_or hdrop_case hextPin⟩
    isplitr; · iexact Hsglob
    isplitl [Hloc]; · iexact Hloc
    isplitl [Han]; · iexact Han
    isplitl [Hpoly]; · iexact Hpoly
    isplitl [HanonMut']; · iexact HanonMut'
    isplitr; · iapply (os_boxDerefPtrCoherence_congr_loc_an sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon hloc_upd.symm han_upd.symm); iexact Hbdp
    isplitl [Hdag']; · iexact Hdag'
    isplitl [Hshr']; · iexact Hshr'
    isplitl [Hbag']; · iexact Hbag'
    isplitl [Hled']; · iexact Hled'
    isplitl [HabsLed'']; · iexact HabsLed''
    isplitl [Hstat]; · iexact Hstat
    isplitl [Hdyn]; · iapply hDyn; iexact Hdyn
    isplitr []; · iapply (ComplSymsTokBag_nil sc.env.krate wit.L wit.Γ_symB wit.S γt).mpr; itrivial
    isplitr; · iexact Hlb
    · unfold CharonExtRetInv; dsimp only [wit']; iframe Hret' Hsp_wire

theorem StateRelSound_absEndSharedLoanDrop_lupd1_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hExtPin : ∀ {γt : LLBCThreadId} {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx}
      {aid : AbsId} (wit : CharonStateWit sc γt Ω env_exec)
      {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal} {pre suf : List AbsProjEntry}
      (F_abs' : AbsId → List AbsEntryFrac)
      (extShrRetired' : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag →
      Ω.findAbs? aid = some A →
      A.entries = pre ++ [.loanShr ℓ snap] ++ suf →
      Ω' = Ω.updateAbsEntries aid (pre ++ suf) →
      F_abs' = (fun id => if id == A.id then
        (wit.F_abs A.id).take pre.length ++ (wit.F_abs A.id).drop (pre.length + 1) else wit.F_abs id) →
      (∀ r ∈ wit.extShrRetired, r ∈ extShrRetired') →
      (∀ r ∈ extShrRetired', r ∈ wit.extShrRetired ∨ wit.S.get? r.2.1 = some r.2.2.2) →
      (∃ (q_tot : Qp) (pin : ShrLoanPinEntry T GF Eff pc),
        wit.S.get? (wit.L ℓ) = some pin ∧
        (pin.isScaledHi = true → q_tot = 1) ∧
        ((ℓ, wit.L ℓ, q_tot, pin) ∈ extShrRetired' ∨ pin.isCallRetHi = true)) →
      extHook Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extHook Ω' wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx F_abs' wit.shrReqs extShrRetired' :=
      by intros; trivial)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {aid : AbsId} {idx : Nat}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.absEndSharedLoanDrop aid idx) Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  have hfupd := StateRelSound_absEndSharedLoanDrop_p2 sc extHook extHook γt γf fr Ω Ω' env_exec hstep
    (fun wit F_abs' extShrRetired' => hExtPin wit F_abs' extShrRetired')
  unfold LUpd1 LUpd; iintro Hst Hwp Hframe Hpool
  imod (hfupd $$ Hst Hpool Hwp) with ⟨%env', Hpool', Hst', Hψ⟩
  imodintro; iframe Hframe Hpool'; iexists env'; iframe Hψ Hst'

end DropShrStepSound

end Aeneas.IrisWP
