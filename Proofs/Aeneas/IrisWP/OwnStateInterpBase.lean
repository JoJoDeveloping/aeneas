/-
  Wave-3A Plain-Sym Ghost Alpha-Evacuation (`renamePlainSym` & `evacuatePlainSyms`,
  `Aeneas.IrisWP.OwnStateInterpBase`, Milestone `M47a3` companion to `OwnStateInterpBaseCore`).
-/
import Proofs.Aeneas.IrisWP.OwnStateInterpBaseCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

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

/-! ### 2.4 Plain-Sym Ghost Alpha-Evacuation (`renamePlainSym` & `evacuatePlainSyms`) -/

section PlainSymGhostEvacuation

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem osib_map_attach_renamePlainSym (σ_new σ_old : SymId) (fs : List SymVal) :
    (fs.attach.map fun x => x.val.renamePlainSym σ_new σ_old) =
      fs.map (SymVal.renamePlainSym σ_new σ_old) := by
  induction fs with | nil => rfl | cons _ _ _ => simp [List.attach_cons]

theorem osib_renamePlainSym_hasNoSymB (σ_new σ_old : SymId) :
    ∀ v : SymVal, v.hasNoSymB = true → (v.renamePlainSym σ_new σ_old).hasNoSymB = true :=
  ovsRenamePlainSymHasNoSymB σ_new σ_old

theorem osib_renamePlainSym_hasLoans (σ_new σ_old : SymId) :
    ∀ v : SymVal, v.hasLoans = false → (v.renamePlainSym σ_new σ_old).hasLoans = false :=
  ovsRenamePlainSymHasLoans σ_new σ_old

theorem osib_renamePlainSym_canMove (σ_new σ_old : SymId) :
    ∀ v : SymVal, v.canMove = true → (v.renamePlainSym σ_new σ_old).canMove = true :=
  ovsRenamePlainSymCanMove σ_new σ_old

theorem osib_renamePlainSym_containsSymB_iff (σ_new σ_old σ : SymId) :
    ∀ v : SymVal, (v.renamePlainSym σ_new σ_old).containsSymB σ = v.containsSymB σ := by
  intro v; apply Bool.eq_iff_iff.mpr; constructor <;>
  · induction v using SymVal.ind with
    | symB _ _ => simp [SymVal.renamePlainSym, SymVal.containsSymB]
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      simp [SymVal.renamePlainSym, SymVal.containsSymB]; exact ih
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro h; simp only [SymVal.renamePlainSym, osib_map_attach_renamePlainSym, SymVal.containsSymB,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h ⊢
      first | (rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩; exact ⟨f, hf, (ih f hf) hc⟩)
            | (rcases h with ⟨f, hf, hc⟩; exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf) hc⟩)
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
      simp [SymVal.renamePlainSym, SymVal.containsSymB]

theorem osib_renamePlainSym_containsLoan_iff (σ_new σ_old : SymId) (ℓ : LLBC.Loan) :
    ∀ v : SymVal, (v.renamePlainSym σ_new σ_old).containsLoan ℓ = v.containsLoan ℓ := by
  intro v; apply Bool.eq_iff_iff.mpr; constructor <;>
  · induction v using SymVal.ind with
    | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
      simp [SymVal.renamePlainSym, SymVal.containsLoan]
    | box _ ih =>
      simp [SymVal.renamePlainSym, SymVal.containsLoan]; exact ih
    | borrowMut _ _ ih | loanShr _ _ ih =>
      simp [SymVal.renamePlainSym, SymVal.containsLoan]; exact Or.imp_right ih
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro h; simp only [SymVal.renamePlainSym, osib_map_attach_renamePlainSym, SymVal.containsLoan,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h ⊢
      first | (rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩; exact ⟨f, hf, (ih f hf) hc⟩)
            | (rcases h with ⟨f, hf, hc⟩; exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf) hc⟩)
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      simp [SymVal.renamePlainSym, SymVal.containsLoan]

theorem osib_renamePlainSym_containsLoanShr_iff (σ_new σ_old : SymId) (ℓ : LLBC.Loan) :
    ∀ v : SymVal, (v.renamePlainSym σ_new σ_old).containsLoanShr ℓ = v.containsLoanShr ℓ := by
  intro v; apply Bool.eq_iff_iff.mpr; constructor <;>
  · induction v using SymVal.ind with
    | box _ ih | borrowMut _ _ ih =>
      simp [SymVal.renamePlainSym, SymVal.containsLoanShr]; exact ih
    | loanShr _ _ ih =>
      simp [SymVal.renamePlainSym, SymVal.containsLoanShr]; exact Or.imp_right ih
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro h; simp only [SymVal.renamePlainSym, osib_map_attach_renamePlainSym, SymVal.containsLoanShr,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h ⊢
      first | (rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩; exact ⟨f, hf, (ih f hf) hc⟩)
            | (rcases h with ⟨f, hf, hc⟩; exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf) hc⟩)
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      simp [SymVal.renamePlainSym, SymVal.containsLoanShr]

theorem osib_renamePlainSym_containsBorrowShrRes_iff (σ_new σ_old : SymId) (ℓ : LLBC.Loan) :
    ∀ v : SymVal, (v.renamePlainSym σ_new σ_old).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  intro v; apply Bool.eq_iff_iff.mpr; constructor <;>
  · induction v using SymVal.ind with
    | borrowShr _ _ | borrowRes _ _ =>
      simp [SymVal.renamePlainSym, SymVal.containsBorrowShrRes]
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      simp [SymVal.renamePlainSym, SymVal.containsBorrowShrRes]; exact ih
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro h; simp only [SymVal.renamePlainSym, osib_map_attach_renamePlainSym, SymVal.containsBorrowShrRes,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h ⊢
      first | (rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩; exact ⟨f, hf, (ih f hf) hc⟩)
            | (rcases h with ⟨f, hf, hc⟩; exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf) hc⟩)
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      simp [SymVal.renamePlainSym, SymVal.containsBorrowShrRes]

private theorem osib_not_atom (v : SymVal)
    (h : match v with | .bot _ | .loanMut _ _ | .ignored _ | .sym _ _ | .symB _ _ | .loanShr _ _ => False | _ => True) :
    ∀ t ℓ σ snap, v ≠ .bot t ∧ v ≠ .loanMut ℓ t ∧ v ≠ .ignored t ∧ v ≠ .sym σ t ∧ v ≠ .symB σ t ∧ v ≠ .loanShr ℓ snap := by
  intro t ℓ σ snap; cases v <;> simp at h ⊢

theorem osib_renamePlainSym_containsSym_old_false {σ_new σ_old : SymId} (hne : σ_new ≠ σ_old) :
    ∀ v : SymVal, v.hasNoSymB = true → (v.renamePlainSym σ_new σ_old).containsSym σ_old = false := by
  intro v; induction v using SymVal.ind with
  | sym σ _ =>
    intro _; rw [SymVal.renamePlainSym.eq_def]; simp only [SymVal.containsSym]
    by_cases h : σ = σ_old
    · subst h; simp [hne.symm]
    · simp [beq_false_of_ne h, Ne.symm h]
  | symB _ _ => intro h; simp [SymVal.hasNoSymB] at h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; simpa [SymVal.renamePlainSym, SymVal.containsSym] using ih (by simpa [SymVal.hasNoSymB] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
    simp only [SymVal.renamePlainSym, osib_map_attach_renamePlainSym, SymVal.containsSym, List.any_eq_false, List.mem_attach]
    rintro ⟨_, hm⟩ _; simp only [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
    have hf_no : f.hasNoSymB = true := by
      cases hb : f.hasNoSymB with | true => rfl | false => have := h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩); simp [hb] at this
    rw [ih f hf hf_no]; decide
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    intro _; simp [SymVal.renamePlainSym, SymVal.containsSym]

theorem osib_renamePlainSym_not_symValContainsSymTy_old {σ_new σ_old : SymId} (hne : σ_new ≠ σ_old) :
    ∀ {v : SymVal} {τ₀ : SymTy}, ¬ symValContainsSymTy σ_old τ₀ (v.renamePlainSym σ_new σ_old) := by
  intro v τ₀ h
  induction v using SymVal.ind generalizing τ₀ with
  | sym σ _ =>
    rw [SymVal.renamePlainSym.eq_def] at h; dsimp only at h
    by_cases he : σ = σ_old
    · subst he; simp only [beq_self_eq_true, ↓reduceIte] at h; cases h; exact hne rfl
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at h; cases h; exact he rfl
  | box _ ih => rw [SymVal.renamePlainSym.eq_def] at h; cases h with | box h' => exact ih h'
  | borrowMut _ _ ih => rw [SymVal.renamePlainSym.eq_def] at h; cases h with | borrowMut h' => exact ih h'
  | loanShr _ _ ih => rw [SymVal.renamePlainSym.eq_def] at h; cases h with | loanShr h' => exact ih h'
  | tuple fs ih =>
    rw [SymVal.renamePlainSym.eq_def] at h; simp only [osib_map_attach_renamePlainSym] at h
    cases h with | tuple hm h' =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact ih f hf h'
  | variant _ _ _ fs ih =>
    rw [SymVal.renamePlainSym.eq_def] at h; simp only [osib_map_attach_renamePlainSym] at h
    cases h with | variant hm h' =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact ih f hf h'
  | array _ fs ih =>
    rw [SymVal.renamePlainSym.eq_def] at h; simp only [osib_map_attach_renamePlainSym] at h
    cases h with | array hm h' =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact ih f hf h'
  | slice _ fs ih =>
    rw [SymVal.renamePlainSym.eq_def] at h; simp only [osib_map_attach_renamePlainSym] at h
    cases h with | slice hm h' =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact ih f hf h'
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ | ignored _ =>
    rw [SymVal.renamePlainSym.eq_def] at h; cases h

theorem osib_renamePlainSym_containsSymTy_iff_ne {σ_new σ_old σ : SymId} {τ₀ : SymTy}
    (hne1 : σ ≠ σ_new) (hne2 : σ ≠ σ_old) :
    ∀ v : SymVal, symValContainsSymTy σ τ₀ (v.renamePlainSym σ_new σ_old) ↔ symValContainsSymTy σ τ₀ v := by
  intro v; constructor
  · intro h; induction v using SymVal.ind generalizing τ₀ with
    | sym σ₀ _ =>
      rw [SymVal.renamePlainSym.eq_def] at h; dsimp only at h
      by_cases he : σ₀ = σ_old
      · subst he; simp only [beq_self_eq_true, ↓reduceIte] at h; cases h; exact absurd rfl hne1
      · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at h; cases h; exact .sym
    | box _ ih => rw [SymVal.renamePlainSym.eq_def] at h; cases h with | box h' => exact .box (ih h')
    | borrowMut _ _ ih => rw [SymVal.renamePlainSym.eq_def] at h; cases h with | borrowMut h' => exact .borrowMut (ih h')
    | loanShr _ _ ih => rw [SymVal.renamePlainSym.eq_def] at h; cases h with | loanShr h' => exact .loanShr (ih h')
    | tuple fs ih =>
      rw [SymVal.renamePlainSym.eq_def] at h; simp only [osib_map_attach_renamePlainSym] at h
      cases h with | tuple hm h' =>
        rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .tuple hf (ih f hf h')
    | variant _ _ _ fs ih =>
      rw [SymVal.renamePlainSym.eq_def] at h; simp only [osib_map_attach_renamePlainSym] at h
      cases h with | variant hm h' =>
        rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .variant hf (ih f hf h')
    | array _ fs ih =>
      rw [SymVal.renamePlainSym.eq_def] at h; simp only [osib_map_attach_renamePlainSym] at h
      cases h with | array hm h' =>
        rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .array hf (ih f hf h')
    | slice _ fs ih =>
      rw [SymVal.renamePlainSym.eq_def] at h; simp only [osib_map_attach_renamePlainSym] at h
      cases h with | slice hm h' =>
        rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .slice hf (ih f hf h')
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ | ignored _ =>
      rw [SymVal.renamePlainSym.eq_def] at h; cases h
  · intro h; induction v using SymVal.ind generalizing τ₀ with
    | sym σ₀ _ =>
      cases h; rw [SymVal.renamePlainSym.eq_def]; simp only [beq_false_of_ne hne2, Bool.false_eq_true, ↓reduceIte]; exact .sym
    | box _ ih => rw [SymVal.renamePlainSym.eq_def]; cases h with | box h' => exact .box (ih h')
    | borrowMut _ _ ih => rw [SymVal.renamePlainSym.eq_def]; cases h with | borrowMut h' => exact .borrowMut (ih h')
    | loanShr _ _ ih => rw [SymVal.renamePlainSym.eq_def]; cases h with | loanShr h' => exact .loanShr (ih h')
    | tuple fs ih =>
      rcases h with _|_|_|_|⟨hf, h'⟩
      rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
      exact .tuple (List.mem_map_of_mem hf) (ih _ hf h')
    | variant _ _ _ fs ih =>
      rcases h with _|_|_|_|_|⟨hf, h'⟩
      rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
      exact .variant (List.mem_map_of_mem hf) (ih _ hf h')
    | array _ fs ih =>
      rcases h with _|_|_|_|_|_|⟨hf, h'⟩
      rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
      exact .array (List.mem_map_of_mem hf) (ih _ hf h')
    | slice _ fs ih =>
      rcases h with _|_|_|_|_|_|_|⟨hf, h'⟩
      rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
      exact .slice (List.mem_map_of_mem hf) (ih _ hf h')
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ | ignored _ => cases h

theorem osib_renamePlainSym_containsSym_ne {σ_new σ_old σ : SymId}
    (hne1 : σ ≠ σ_new) (hne2 : σ ≠ σ_old) :
    ∀ v : SymVal, (v.renamePlainSym σ_new σ_old).containsSym σ = v.containsSym σ := by
  intro v; apply Bool.eq_iff_iff.mpr; constructor <;>
  · induction v using SymVal.ind with
    | sym σ₀ _ =>
      simp only [SymVal.renamePlainSym, SymVal.containsSym, beq_iff_eq]
      by_cases h : σ₀ = σ_old
      · subst h; simp [hne1, hne2]
      · simp [h]
    | symB _ _ => simp [SymVal.renamePlainSym, SymVal.containsSym]
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      simp [SymVal.renamePlainSym, SymVal.containsSym]; exact ih
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro h; simp only [SymVal.renamePlainSym, osib_map_attach_renamePlainSym, SymVal.containsSym,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h ⊢
      first | (rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩; exact ⟨f, hf, (ih f hf) hc⟩)
            | (rcases h with ⟨f, hf, hc⟩; exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf) hc⟩)
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
      simp [SymVal.renamePlainSym, SymVal.containsSym]

theorem osib_renamePlainSym_containsSymTy_rev {σ_new σ_old σ : SymId} {τ₀ : SymTy} :
    ∀ v : SymVal, v.containsSym σ_new = false →
      SymValContainsSymTy σ τ₀ (v.renamePlainSym σ_new σ_old) →
      SymValContainsSymTy (if σ == σ_new then σ_old else σ) τ₀ v := by
  intro v; induction v using SymVal.ind with
  | sym σ₀ _ =>
    intro hfr hs; rw [SymVal.renamePlainSym.eq_def] at hs; dsimp only at hs
    simp only [SymVal.containsSym, beq_eq_false_iff_ne] at hfr
    by_cases h : σ₀ = σ_old
    · subst h; simp only [beq_self_eq_true, ↓reduceIte] at hs; cases hs; simp; exact .sym
    · have hne : σ₀ ≠ σ_new := fun heq => hfr heq.symm
      simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
      simp [beq_false_of_ne hne]; exact .sym
  | box _ ih =>
    intro hfr hs; rw [SymVal.renamePlainSym.eq_def] at hs; cases hs with | box h' =>
      exact .box (ih (by simpa [SymVal.containsSym] using hfr) h')
  | borrowMut _ _ ih =>
    intro hfr hs; rw [SymVal.renamePlainSym.eq_def] at hs; cases hs with | borrowMut h' =>
      exact .borrowMut (ih (by simpa [SymVal.containsSym] using hfr) h')
  | loanShr _ _ ih =>
    intro hfr hs; rw [SymVal.renamePlainSym.eq_def] at hs; cases hs with | loanShr h' =>
      exact .loanShr (ih (by simpa [SymVal.containsSym] using hfr) h')
  | tuple fs ih =>
    intro hfr hs; rw [SymVal.renamePlainSym.eq_def] at hs; simp only [osib_map_attach_renamePlainSym] at hs
    cases hs with | tuple hm h' =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
      rw [SymVal.containsSym, List.any_eq_false] at hfr
      have hf_fr : f.containsSym σ_new = false := Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))
      exact .tuple hf (ih f hf hf_fr h')
  | variant _ _ _ fs ih =>
    intro hfr hs; rw [SymVal.renamePlainSym.eq_def] at hs; simp only [osib_map_attach_renamePlainSym] at hs
    cases hs with | variant hm h' =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
      rw [SymVal.containsSym, List.any_eq_false] at hfr
      have hf_fr : f.containsSym σ_new = false := Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))
      exact .variant hf (ih f hf hf_fr h')
  | array _ fs ih =>
    intro hfr hs; rw [SymVal.renamePlainSym.eq_def] at hs; simp only [osib_map_attach_renamePlainSym] at hs
    cases hs with | array hm h' =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
      rw [SymVal.containsSym, List.any_eq_false] at hfr
      have hf_fr : f.containsSym σ_new = false := Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))
      exact .array hf (ih f hf hf_fr h')
  | slice _ fs ih =>
    intro hfr hs; rw [SymVal.renamePlainSym.eq_def] at hs; simp only [osib_map_attach_renamePlainSym] at hs
    cases hs with | slice hm h' =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
      rw [SymVal.containsSym, List.any_eq_false] at hfr
      have hf_fr : f.containsSym σ_new = false := Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))
      exact .slice hf (ih f hf hf_fr h')
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ | ignored _ =>
    intro _ hs; rw [SymVal.renamePlainSym.eq_def] at hs; cases hs

theorem osib_renamePlainSym_slice_match_iff (σ_new σ_old : SymId) (v : SymVal) (N : Nat) :
    (match v.renamePlainSym σ_new σ_old with
      | .slice _ es => es.length = N | _ => True) ↔
      (match v with
      | .slice _ es => es.length = N | _ => True) := by
  cases v with
  | slice _ es => rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym, List.length_map]
  | _ => rw [SymVal.renamePlainSym.eq_def]; try (dsimp only; split <;> rfl)

/-- Rename plain `.sym σ_old ↦ σ_new` inside a `SymBValEntry` (`valSym` and `inner`). -/
def _root_.Aeneas.IrisWP.SymBValEntry.renamePlainSym (σ_new σ_old : SymId) (e : SymBValEntry) :
    SymBValEntry :=
  { valSym := e.valSym.renamePlainSym σ_new σ_old
    origTy := e.origTy
    fracMap := e.fracMap
    noSymB := osib_renamePlainSym_hasNoSymB σ_new σ_old e.valSym e.noSymB
    noLoans := osib_renamePlainSym_hasLoans σ_new σ_old e.valSym e.noLoans
    canMove := osib_renamePlainSym_canMove σ_new σ_old e.valSym e.canMove
    inner := e.inner.renamePlainSym σ_new σ_old }

/-- Pointwise `renamePlainSym σ_new σ_old` over `SymBValEnv`. -/
def _root_.Aeneas.IrisWP.SymBValEnv.renamePlainSym (σ_new σ_old : SymId) (Γ_symB : SymBValEnv) :
    SymBValEnv :=
  ⟨Γ_symB.map.map fun _ e => e.renamePlainSym σ_new σ_old⟩

@[simp] theorem _root_.Aeneas.IrisWP.SymBValEnv.get?_renamePlainSym (σ_new σ_old : SymId)
    (Γ_symB : SymBValEnv) (σ : SymId) :
    (Γ_symB.renamePlainSym σ_new σ_old).get? σ =
      (Γ_symB.get? σ).map (SymBValEntry.renamePlainSym σ_new σ_old) := by
  simp [SymBValEnv.get?, SymBValEnv.renamePlainSym, Std.ExtTreeMap.getElem?_map]

/-- Copy `Γ`'s Layer-2 binding at `σ_old` to ghost symbol `σ_new`, keeping all `σ ≠ σ_new` unchanged. -/
def _root_.Aeneas.IrisWP.SymValTypedEnv.copyKey (Γ : SymValTypedEnv T GF Eff pc)
    (σ_new σ_old : SymId) : SymValTypedEnv T GF Eff pc :=
  ⟨fun σ => if σ == σ_new then Γ.get? σ_old else Γ.get? σ⟩

@[simp] theorem _root_.Aeneas.IrisWP.SymValTypedEnv.get?_copyKey_self (Γ : SymValTypedEnv T GF Eff pc)
    (σ_new σ_old : SymId) :
    (Γ.copyKey σ_new σ_old).get? σ_new = Γ.get? σ_old := by
  simp [SymValTypedEnv.copyKey]

theorem _root_.Aeneas.IrisWP.SymValTypedEnv.get?_copyKey_ne (Γ : SymValTypedEnv T GF Eff pc)
    (σ_new σ_old : SymId) {σ : SymId} (hne : σ ≠ σ_new) :
    (Γ.copyKey σ_new σ_old).get? σ = Γ.get? σ := by
  simp [SymValTypedEnv.copyKey, hne]

theorem _root_.Aeneas.IrisWP.SymValTypedEnv.binds_copyKey_self (Γ : SymValTypedEnv T GF Eff pc)
    (σ_new σ_old : SymId) {H : HiTyRel T GF Eff pc} {a : H.HiTy} :
    (Γ.copyKey σ_new σ_old).Binds σ_new H a ↔ Γ.Binds σ_old H a := by
  simp [SymValTypedEnv.Binds]

theorem _root_.Aeneas.IrisWP.SymValTypedEnv.binds_copyKey_ne (Γ : SymValTypedEnv T GF Eff pc)
    (σ_new σ_old : SymId) {σ : SymId} (hne : σ ≠ σ_new) {H : HiTyRel T GF Eff pc} {a : H.HiTy} :
    (Γ.copyKey σ_new σ_old).Binds σ H a ↔ Γ.Binds σ H a := by
  simp [SymValTypedEnv.Binds, SymValTypedEnv.get?_copyKey_ne Γ σ_new σ_old hne]

private def SymBInnerSnap.symsInInner : SymBInnerSnap → List SymId
  | .none => []
  | .shr v_in _ sub _ _ _ => symsInVal v_in ++ sub.symsInInner
  | .fields ss => ss.attach.flatMap fun ⟨s, hs⟩ =>
      have : sizeOf s < sizeOf ss := list_mem_sizeOf_lt hs
      s.symsInInner
termination_by s => sizeOf s

private theorem osib_map_attach_symsInInner (ss : List SymBInnerSnap) :
    (ss.attach.flatMap fun ⟨s, _⟩ => SymBInnerSnap.symsInInner s) = ss.flatMap SymBInnerSnap.symsInInner := by
  induction ss with | nil => rfl | cons _ _ _ => simp [List.attach_cons, List.flatMap_map]

private theorem SymBInnerSnap.mem_symsInInner_of_containsPlainSym {σ : SymId} :
    ∀ {s : SymBInnerSnap}, s.containsPlainSym σ = true → σ ∈ s.symsInInner := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro h; simp at h
  | shr v_in _ sub _ _ _ ih =>
    intro h; rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true] at h
    rw [SymBInnerSnap.symsInInner.eq_def]
    rcases h with hv | hs
    · exact List.mem_append_left _ ((mem_symsInVal_iff σ v_in).mpr hv)
    · exact List.mem_append_right _ (ih hs)
  | fields ss ih =>
    intro h; rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_true] at h
    rcases h with ⟨⟨f, hf⟩, _, hcf⟩
    rw [SymBInnerSnap.symsInInner.eq_def]; dsimp only
    have hfl := osib_map_attach_symsInInner ss
    rw [hfl, List.mem_flatMap]
    exact ⟨f, hf, ih f hf hcf⟩

/-- Fresh symbolic ID strictly above `Ω.allSyms`, all keys and payloads in `Γ_symB`,
    `complSyms`, `snaps`, and `avoid`. -/
def freshSymAbove (Ω : SymState) (Γ_symB : SymBValEnv) (complSyms : List SymId)
    (snaps : List SymVal) (avoid : List SymId) : SymId :=
  1 + (Ω.allSyms ++ complSyms ++ avoid ++
    snaps.flatMap symsInVal ++
    Γ_symB.map.toList.flatMap (fun p =>
      p.1 :: symsInVal p.2.valSym ++ p.2.inner.symsInInner)).foldl max 0

private theorem osib_le_foldl_max : ∀ (xs : List Nat) (init : Nat), init ≤ xs.foldl max init
  | [], _init => Nat.le_refl _
  | x :: xs, init => Nat.le_trans (Nat.le_max_left init x) (osib_le_foldl_max xs (max init x))

private theorem osib_mem_le_foldl_max : ∀ {xs : List Nat} {x init : Nat}, x ∈ xs → x ≤ xs.foldl max init
  | [], _, _ => fun h => by cases h
  | y :: ys, x, init => fun h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right init x) (osib_le_foldl_max ys (max init x))
    · exact osib_mem_le_foldl_max (init := max init y) htl

theorem freshSymAbove_spec (Ω : SymState) (Γ_symB : SymBValEnv) (complSyms : List SymId)
    (snaps : List SymVal) (avoid : List SymId) :
    let σ_g := freshSymAbove Ω Γ_symB complSyms snaps avoid
    ¬ Ω.containsSym σ_g ∧
    σ_g ∉ complSyms ∧
    (∀ x ∈ avoid, σ_g ≠ x) ∧
    (∀ sn ∈ snaps, sn.containsSym σ_g = false) ∧
    (∀ σ e, Γ_symB.get? σ = some e →
      σ ≠ σ_g ∧ e.valSym.containsSym σ_g = false ∧ e.inner.containsPlainSym σ_g = false) := by
  let xs := Ω.allSyms ++ complSyms ++ avoid ++ snaps.flatMap symsInVal ++
    Γ_symB.map.toList.flatMap (fun p => p.1 :: symsInVal p.2.valSym ++ p.2.inner.symsInInner)
  have hfg : freshSymAbove Ω Γ_symB complSyms snaps avoid = 1 + xs.foldl max 0 := rfl
  dsimp only; rw [hfg]
  have hnin : ∀ x ∈ xs, 1 + xs.foldl max 0 ≠ x := fun x hx =>
    Nat.ne_of_gt (Nat.lt_of_le_of_lt (osib_mem_le_foldl_max (init := 0) hx)
      (Nat.lt_add_of_pos_left Nat.zero_lt_one))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hc
    have hm := (mem_allSyms_iff_containsSym Ω (1 + xs.foldl max 0)).mpr hc
    exact hnin _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))) rfl
  · intro hm
    exact hnin _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm)))) rfl
  · intro x hx heq
    exact hnin x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) heq
  · intro sn hsn
    refine Bool.eq_false_iff.mpr fun hc => ?_
    have hm := (mem_symsInVal_iff (1 + xs.foldl max 0) sn).mpr hc
    exact hnin _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨sn, hsn, hm⟩))) rfl
  · intro σ e hget
    have hmem_l : (σ, e) ∈ Γ_symB.map.toList :=
      (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hget
    refine ⟨fun heq => hnin σ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨(σ, e), hmem_l, List.mem_append_left _ (List.mem_cons_self ..)⟩)) heq.symm,
      Bool.eq_false_iff.mpr fun hc => by
        have hm := (mem_symsInVal_iff (1 + xs.foldl max 0) e.valSym).mpr hc
        exact hnin _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨(σ, e), hmem_l, List.mem_append_left _ (List.mem_cons_of_mem _ hm)⟩)) rfl,
      Bool.eq_false_iff.mpr fun hc => by
        have hm := SymBInnerSnap.mem_symsInInner_of_containsPlainSym hc
        exact hnin _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨(σ, e), hmem_l, List.mem_append_right _ hm⟩)) rfl⟩

theorem osib_not_containsSym_of_symHole_read? {Ω : SymState} {σ : SymId}
    (hfresh : ¬ Ω.containsSym σ) {h : SymHole} {w : SymVal} (hr : h.read? Ω = some w) :
    w.containsSym σ = false := by
  refine Bool.eq_false_iff.mpr fun hc => hfresh ?_
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr
    cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
    rename_i slot; cases slot <;> simp only at hr <;> try contradiction
    rename_i v; rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
    exact Or.inl ⟨x, C.plug w, hx, (mem_symsInVal_iff σ _).mp ((mem_symsInVal_plug C w σ).mpr
      (Or.inr ((mem_symsInVal_iff σ w).mpr hc)))⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hr
    cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
    rename_i v; rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
    exact Or.inr (Or.inl ⟨u, C.plug w, hu, (mem_symsInVal_iff σ _).mp ((mem_symsInVal_plug C w σ).mpr
      (Or.inr ((mem_symsInVal_iff σ w).mpr hc)))⟩)

theorem osib_not_containsSym_of_readTarget? {Ω : SymState} {σ : SymId}
    (hfresh : ¬ Ω.containsSym σ) {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some (.loanShr ℓ snap)) :
    snap.containsSym σ = false := by
  refine Bool.eq_false_iff.mpr fun hc => hfresh ?_
  have hc_ls : (SymVal.loanShr ℓ snap).containsSym σ = true := by simpa [SymVal.containsSym] using hc
  cases t with
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
  | symHole h =>
    have hf := osib_not_containsSym_of_symHole_read? hfresh hr
    rw [hf] at hc_ls; cases hc_ls
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr
    rcases hr with ⟨v, hv, hex⟩
    have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hfa
    have he_mem : e ∈ A.entries := List.mem_of_getElem? he
    rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex
    have hcv : (C.plug (.loanShr ℓ snap)).containsSym σ = true :=
      (mem_symsInVal_iff σ _).mp ((mem_symsInVal_plug C (.loanShr ℓ snap) σ).mpr
        (Or.inr ((mem_symsInVal_iff σ _).mpr hc_ls)))
    refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he_mem, ?_⟩⟩)
    cases e <;> simp only [AbsProjEntry.val?, Option.some.injEq] at hv <;> try contradiction
    all_goals (rw [← hv] at hcv; simpa [AbsProjEntry.containsSym, SymVal.containsSym] using hcv)

mutual
  theorem typedValShrTokBag_renamePlainSym (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar) (F : BorShrFracMap)
      (σ_new σ_old : SymId) :
      ∀ (v : SymVal) (τ : SymTy),
        typedValShrTokBag krate L S γt R F (v.renamePlainSym σ_new σ_old) τ =
          typedValShrTokBag krate L S γt R F v τ
    | .box inner, τ => by
      rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]; simp only [SymVal.renamePlainSym]
      cases ovsStripPatterns τ with
      | box innerTy => exact typedValShrTokBag_renamePlainSym krate L S γt R F.atInner σ_new σ_old inner innerTy
      | _ => rfl
    | .tuple fs, τ => by
      rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]
      simp only [SymVal.renamePlainSym, osib_map_attach_renamePlainSym]
      cases ovsStripPatterns τ with
      | tuple τs => exact typedValShrTokBagList_renamePlainSym krate L S γt R F σ_new σ_old 0 fs τs
      | adt id rs ts cs trs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl
        | some fTys => exact typedValShrTokBagList_renamePlainSym krate L S γt R F σ_new σ_old 0 fs fTys
      | _ => rfl
    | .variant tyId vid disc fs, τ => by
      rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]
      simp only [SymVal.renamePlainSym, osib_map_attach_renamePlainSym]
      cases ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => rfl
          | some vTys => exact typedValShrTokBagList_renamePlainSym krate L S γt R F σ_new σ_old 0 fs vTys
        · rfl
      | _ => rfl
    | .array _ es, τ => by
      rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]
      simp only [SymVal.renamePlainSym, osib_map_attach_renamePlainSym, List.length_map]
      cases ovsStripPatterns τ with
      | array elemTy' _ => exact typedValShrTokBagList_renamePlainSym krate L S γt R F σ_new σ_old 0 es _
      | _ => rfl
    | .slice _ es, τ => by
      rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]
      simp only [SymVal.renamePlainSym, osib_map_attach_renamePlainSym, List.length_map]
      cases ovsStripPatterns τ with
      | slice elemTy' => exact typedValShrTokBagList_renamePlainSym krate L S γt R F σ_new σ_old 0 es _
      | array elemTy' _ => exact typedValShrTokBagList_renamePlainSym krate L S γt R F σ_new σ_old 0 es _
      | _ => rfl
    | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _
    | .bot _, _ | .loanMut _ _, _ | .borrowMut _ _, _ | .loanShr _ _, _
    | .borrowShr _ _, _ | .borrowRes _ _, _ | .borrowFake _, _ | .sym _ _, _ | .symB _ _, _
    | .ignored _, _ => by
      rw [SymVal.renamePlainSym.eq_def]; try (dsimp only; rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def])
  termination_by v _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem typedValShrTokBagList_renamePlainSym (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar) (F : BorShrFracMap)
      (σ_new σ_old : SymId) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy),
        typedValShrTokBagList krate L S γt R F k (fs.map (SymVal.renamePlainSym σ_new σ_old)) τs =
          typedValShrTokBagList krate L S γt R F k fs τs
    | _, [], [] | _, [], _ :: _ | _, _ :: _, [] => by
      simp only [List.map_nil, List.map_cons]
      try rw [typedValShrTokBagList.eq_def, typedValShrTokBagList.eq_def]
    | k, f :: fs, t :: ts => by
      simp only [List.map_cons]
      rw [typedValShrTokBagList.eq_def, typedValShrTokBagList.eq_def]; dsimp only
      rw [typedValShrTokBag_renamePlainSym krate L S γt R (F.atIdx k) σ_new σ_old f t,
          typedValShrTokBagList_renamePlainSym krate L S γt R F σ_new σ_old (k + 1) fs ts]
  termination_by _ fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  theorem symBInnerTokBagCore_renamePlainSym (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar) (σ_new σ_old : SymId) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        symBInnerTokBagCore krate L S γt R (snap.renamePlainSym σ_new σ_old)
            (v_sym.renamePlainSym σ_new σ_old) τ =
          symBInnerTokBagCore krate L S γt R snap v_sym τ
    | .none, _, _ => by simp [SymBInnerSnap.renamePlainSym_none, symBInnerTokBagCore.eq_def]
    | .shr v_in F_in sub _ _ _, _, τ => by
      rw [SymBInnerSnap.renamePlainSym.eq_def, symBInnerTokBagCore.eq_def, symBInnerTokBagCore.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | ref _ innerTy k =>
        cases k with
        | Mut => rfl
        | Shared =>
          dsimp only
          rw [typedValShrTokBag_renamePlainSym krate L S γt R F_in σ_new σ_old v_in innerTy,
              symBInnerTokBagCore_renamePlainSym krate L S γt R σ_new σ_old sub v_in innerTy]
      | _ => rfl
    | .fields ss, v_sym, τ => by
      rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only
      have hmap := SymBInnerSnap.map_attach_renamePlainSym σ_new σ_old ss
      rw [hmap, symBInnerTokBagCore.eq_def, symBInnerTokBagCore.eq_def]; dsimp only
      cases v_sym with
      | tuple fs =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases ovsStripPatterns τ with
        | tuple τs =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerTokBagListCore_renamePlainSym krate L S γt R σ_new σ_old ss _ _
          · rfl
        | adt id rs ts cs trs =>
          dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
          | none => rfl
          | some fTys =>
            dsimp only; simp only [List.length_map]; split
            · exact symBInnerTokBagListCore_renamePlainSym krate L S γt R σ_new σ_old ss _ _
            · rfl
        | _ => rfl
      | variant tyId vid disc fs =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases ovsStripPatterns τ with
        | adt tyId' rs ts cs trs =>
          dsimp only; split
          · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none => rfl
            | some vTys =>
              dsimp only; simp only [List.length_map]; split
              · exact symBInnerTokBagListCore_renamePlainSym krate L S γt R σ_new σ_old ss _ _
              · rfl
          · rfl
        | _ => rfl
      | array _ es =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases ovsStripPatterns τ with
        | array elemTy' _ =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerTokBagListCore_renamePlainSym krate L S γt R σ_new σ_old ss _ _
          · rfl
        | _ => rfl
      | slice _ es =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases ovsStripPatterns τ with
        | slice elemTy' =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerTokBagListCore_renamePlainSym krate L S γt R σ_new σ_old ss _ _
          · rfl
        | array elemTy' _ =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerTokBagListCore_renamePlainSym krate L S γt R σ_new σ_old ss _ _
          · rfl
        | _ => rfl
      | box inner =>
        rw [SymVal.renamePlainSym.eq_def]; dsimp only
        cases ovsStripPatterns τ with
        | box innerTy =>
          dsimp only
          cases h1 : ss with
          | nil => rfl
          | cons s ss' =>
            cases h2 : ss' with
            | nil =>
              have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
              dsimp only [List.map]
              exact symBInnerTokBagCore_renamePlainSym krate L S γt R σ_new σ_old s inner innerTy
            | cons _ _ => rfl
        | _ => rfl
      | borrowMut _ inner =>
        rw [SymVal.renamePlainSym.eq_def]; dsimp only
        cases ovsStripPatterns τ with
        | ref _ innerTy k =>
          cases k with
          | Shared => rfl
          | Mut =>
            dsimp only
            cases h1 : ss with
            | nil => rfl
            | cons s ss' =>
              cases h2 : ss' with
              | nil =>
                have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
                dsimp only [List.map]
                exact symBInnerTokBagCore_renamePlainSym krate L S γt R σ_new σ_old s inner innerTy
              | cons _ _ => rfl
        | _ => rfl
      | _ => rw [SymVal.renamePlainSym.eq_def]; try (dsimp only; cases ovsStripPatterns τ <;> (try dsimp only) <;> try rfl)
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem symBInnerTokBagListCore_renamePlainSym (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar) (σ_new σ_old : SymId) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        symBInnerTokBagListCore krate L S γt R (ss.map (SymBInnerSnap.renamePlainSym σ_new σ_old))
            (fs.map (SymVal.renamePlainSym σ_new σ_old)) τs =
          symBInnerTokBagListCore krate L S γt R ss fs τs
    | [], [], [] | [], _ :: _, _ | [], [], _ :: _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by
      simp only [List.map_nil, List.map_cons]
      try rw [symBInnerTokBagListCore.eq_def, symBInnerTokBagListCore.eq_def]
    | s :: ss, f :: fs, t :: ts => by
      simp only [List.map_cons]
      rw [symBInnerTokBagListCore.eq_def, symBInnerTokBagListCore.eq_def]; dsimp only
      rw [symBInnerTokBagCore_renamePlainSym krate L S γt R σ_new σ_old s f t,
          symBInnerTokBagListCore_renamePlainSym krate L S γt R σ_new σ_old ss fs ts]
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem symBInnerTokBag_renamePlainSym (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
    (e : SymBValEntry) (σ_new σ_old : SymId) :
    symBInnerTokBag krate L S γt R (e.renamePlainSym σ_new σ_old) = symBInnerTokBag krate L S γt R e :=
  symBInnerTokBagCore_renamePlainSym krate L S γt R σ_new σ_old e.inner e.valSym e.origTy

theorem ComplSymsTokBag_evacuatePlainSym (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (complSyms : List SymId) (σ_new σ_old : SymId) :
    ComplSymsTokBag krate L (Γ_symB.renamePlainSym σ_new σ_old) S γt complSyms =
      ComplSymsTokBag krate L Γ_symB S γt complSyms := by
  unfold ComplSymsTokBag
  suffices h : ∀ σ,
      ComplSymTokEntry krate L (Γ_symB.renamePlainSym σ_new σ_old) S γt σ =
        ComplSymTokEntry krate L Γ_symB S γt σ by
    simp only [h]
  intro σ; unfold ComplSymTokEntry; rw [SymBValEnv.get?_renamePlainSym]
  cases Γ_symB.get? σ with
  | none => rfl
  | some entry =>
    dsimp only [Option.map_some]
    rw [symBInnerTokBag_renamePlainSym, SymBValEntry.renamePlainSym, typedValShrTokBag_renamePlainSym]

mutual
  theorem valShrFracSum_renamePlainSym (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) (σ_new σ_old : SymId) :
      ∀ (F : BorShrFracMap) (v : SymVal),
        valShrFracSum ownsSnap L F ℓ_phys (v.renamePlainSym σ_new σ_old) = valShrFracSum ownsSnap L F ℓ_phys v
    | F, .loanShr ℓ snap => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.renamePlainSym]
      split
      · rfl
      · exact valShrFracSum_renamePlainSym ownsSnap L ℓ_phys σ_new σ_old F.atInner snap
    | F, .box inner | F, .borrowMut _ inner => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.renamePlainSym]
      exact valShrFracSum_renamePlainSym ownsSnap L ℓ_phys σ_new σ_old F.atInner inner
    | F, .tuple fs | F, .variant _ _ _ fs | F, .array _ fs | F, .slice _ fs => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
      simp only [SymVal.renamePlainSym, osib_map_attach_renamePlainSym]
      exact valShrFracSumList_renamePlainSym ownsSnap L ℓ_phys σ_new σ_old F 0 fs
    | _, .bool _ | _, .int _ _ | _, .char _ | _, .fnDef _ | _, .boxDerefPtr _ _ | _, .bot _
    | _, .loanMut _ _ | _, .borrowShr _ _ | _, .borrowRes _ _ | _, .borrowFake _
    | _, .sym _ _ | _, .symB _ _ | _, .ignored _ => by
      rw [SymVal.renamePlainSym.eq_def]; try (dsimp only; rw [valShrFracSum.eq_def, valShrFracSum.eq_def])
  termination_by _ v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem valShrFracSumList_renamePlainSym (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) (σ_new σ_old : SymId) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal),
        valShrFracSumList ownsSnap L F ℓ_phys k (fs.map (SymVal.renamePlainSym σ_new σ_old)) =
          valShrFracSumList ownsSnap L F ℓ_phys k fs
    | _, _, [] => by simp only [List.map_nil]; try rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]
    | F, k, f :: fs => by
      simp only [List.map_cons]
      rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
      rw [valShrFracSum_renamePlainSym ownsSnap L ℓ_phys σ_new σ_old (F.atIdx k) f,
          valShrFracSumList_renamePlainSym ownsSnap L ℓ_phys σ_new σ_old F (k + 1) fs]
  termination_by _ _ fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  theorem typedValShrFracSum_renamePlainSym (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (R : List RegionVar) (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) (σ_new σ_old : SymId) :
      ∀ (v : SymVal) (τ : SymTy),
        typedValShrFracSum krate L R F ℓ_phys (v.renamePlainSym σ_new σ_old) τ =
          typedValShrFracSum krate L R F ℓ_phys v τ
    | .box inner, τ => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.renamePlainSym]
      cases ovsStripPatterns τ with
      | box innerTy => exact typedValShrFracSum_renamePlainSym krate L R F.atInner ℓ_phys σ_new σ_old inner innerTy
      | _ => rfl
    | .tuple fs, τ => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]
      simp only [SymVal.renamePlainSym, osib_map_attach_renamePlainSym]
      cases ovsStripPatterns τ with
      | tuple τs => exact typedValShrFracSumList_renamePlainSym krate L R F ℓ_phys σ_new σ_old 0 fs τs
      | adt id rs ts cs trs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl | some fTys => exact typedValShrFracSumList_renamePlainSym krate L R F ℓ_phys σ_new σ_old 0 fs fTys
      | _ => rfl
    | .variant tyId vid disc fs, τ => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]
      simp only [SymVal.renamePlainSym, osib_map_attach_renamePlainSym]
      cases ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => rfl | some vTys => exact typedValShrFracSumList_renamePlainSym krate L R F ℓ_phys σ_new σ_old 0 fs vTys
        · rfl
      | _ => rfl
    | .array _ es, τ => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]
      simp only [SymVal.renamePlainSym, osib_map_attach_renamePlainSym, List.length_map]
      cases ovsStripPatterns τ with
      | array elemTy' _ => exact typedValShrFracSumList_renamePlainSym krate L R F ℓ_phys σ_new σ_old 0 es _
      | _ => rfl
    | .slice _ es, τ => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]
      simp only [SymVal.renamePlainSym, osib_map_attach_renamePlainSym, List.length_map]
      cases ovsStripPatterns τ with
      | slice elemTy' => exact typedValShrFracSumList_renamePlainSym krate L R F ℓ_phys σ_new σ_old 0 es _
      | array elemTy' _ => exact typedValShrFracSumList_renamePlainSym krate L R F ℓ_phys σ_new σ_old 0 es _
      | _ => rfl
    | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _
    | .bot _, _ | .loanMut _ _, _ | .borrowMut _ _, _ | .loanShr _ _, _
    | .borrowShr _ _, _ | .borrowRes _ _, _ | .borrowFake _, _ | .sym _ _, _ | .symB _ _, _
    | .ignored _, _ => by
      rw [SymVal.renamePlainSym.eq_def]; try (dsimp only; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def])
  termination_by v _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem typedValShrFracSumList_renamePlainSym (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (R : List RegionVar) (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) (σ_new σ_old : SymId) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy),
        typedValShrFracSumList krate L R F ℓ_phys k (fs.map (SymVal.renamePlainSym σ_new σ_old)) τs =
          typedValShrFracSumList krate L R F ℓ_phys k fs τs
    | _, [], [] | _, [], _ :: _ | _, _ :: _, [] => by
      simp only [List.map_nil, List.map_cons]
      try rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]
    | k, f :: fs, t :: ts => by
      simp only [List.map_cons]
      rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; dsimp only
      rw [typedValShrFracSum_renamePlainSym krate L R (F.atIdx k) ℓ_phys σ_new σ_old f t,
          typedValShrFracSumList_renamePlainSym krate L R F ℓ_phys σ_new σ_old (k + 1) fs ts]
  termination_by _ fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  theorem symBInnerFracSumCore_renamePlainSym (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (R : List RegionVar) (ℓ_phys : LLBC.Loan) (σ_new σ_old : SymId) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        symBInnerFracSumCore krate L R ℓ_phys (snap.renamePlainSym σ_new σ_old)
            (v_sym.renamePlainSym σ_new σ_old) τ =
          symBInnerFracSumCore krate L R ℓ_phys snap v_sym τ
    | .none, _, _ => by simp [SymBInnerSnap.renamePlainSym_none, symBInnerFracSumCore.eq_def]
    | .shr v_in F_in sub _ _ _, _, τ => by
      rw [SymBInnerSnap.renamePlainSym.eq_def, symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | ref _ innerTy k =>
        cases k with
        | Mut => rfl
        | Shared =>
          dsimp only
          rw [typedValShrFracSum_renamePlainSym krate L R F_in ℓ_phys σ_new σ_old v_in innerTy,
              symBInnerFracSumCore_renamePlainSym krate L R ℓ_phys σ_new σ_old sub v_in innerTy]
      | _ => rfl
    | .fields ss, v_sym, τ => by
      rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only
      have hmap := SymBInnerSnap.map_attach_renamePlainSym σ_new σ_old ss
      rw [hmap, symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
      cases v_sym with
      | tuple fs =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases ovsStripPatterns τ with
        | tuple τs =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerFracSumListCore_renamePlainSym krate L R ℓ_phys σ_new σ_old ss _ _
          · rfl
        | adt id rs ts cs trs =>
          dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
          | none => rfl
          | some fTys =>
            dsimp only; simp only [List.length_map]; split
            · exact symBInnerFracSumListCore_renamePlainSym krate L R ℓ_phys σ_new σ_old ss _ _
            · rfl
        | _ => rfl
      | variant tyId vid disc fs =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases ovsStripPatterns τ with
        | adt tyId' rs ts cs trs =>
          dsimp only; split
          · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none => rfl
            | some vTys =>
              dsimp only; simp only [List.length_map]; split
              · exact symBInnerFracSumListCore_renamePlainSym krate L R ℓ_phys σ_new σ_old ss _ _
              · rfl
          · rfl
        | _ => rfl
      | array _ es =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases ovsStripPatterns τ with
        | array elemTy' _ =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerFracSumListCore_renamePlainSym krate L R ℓ_phys σ_new σ_old ss _ _
          · rfl
        | _ => rfl
      | slice _ es =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases ovsStripPatterns τ with
        | slice elemTy' =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerFracSumListCore_renamePlainSym krate L R ℓ_phys σ_new σ_old ss _ _
          · rfl
        | array elemTy' _ =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerFracSumListCore_renamePlainSym krate L R ℓ_phys σ_new σ_old ss _ _
          · rfl
        | _ => rfl
      | box inner =>
        rw [SymVal.renamePlainSym.eq_def]; dsimp only
        cases ovsStripPatterns τ with
        | box innerTy =>
          dsimp only
          cases h1 : ss with
          | nil => rfl
          | cons s ss' =>
            cases h2 : ss' with
            | nil =>
              have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
              dsimp only [List.map]
              exact symBInnerFracSumCore_renamePlainSym krate L R ℓ_phys σ_new σ_old s inner innerTy
            | cons _ _ => rfl
        | _ => rfl
      | borrowMut _ inner =>
        rw [SymVal.renamePlainSym.eq_def]; dsimp only
        cases ovsStripPatterns τ with
        | ref _ innerTy k =>
          cases k with
          | Shared => rfl
          | Mut =>
            dsimp only
            cases h1 : ss with
            | nil => rfl
            | cons s ss' =>
              cases h2 : ss' with
              | nil =>
                have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
                dsimp only [List.map]
                exact symBInnerFracSumCore_renamePlainSym krate L R ℓ_phys σ_new σ_old s inner innerTy
              | cons _ _ => rfl
        | _ => rfl
      | _ => rw [SymVal.renamePlainSym.eq_def]; try (dsimp only; cases ovsStripPatterns τ <;> (try dsimp only) <;> try rfl)
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem symBInnerFracSumListCore_renamePlainSym (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (R : List RegionVar) (ℓ_phys : LLBC.Loan) (σ_new σ_old : SymId) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        symBInnerFracSumListCore krate L R ℓ_phys (ss.map (SymBInnerSnap.renamePlainSym σ_new σ_old))
            (fs.map (SymVal.renamePlainSym σ_new σ_old)) τs =
          symBInnerFracSumListCore krate L R ℓ_phys ss fs τs
    | [], [], [] | [], _ :: _, _ | [], [], _ :: _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by
      simp only [List.map_nil, List.map_cons]
      try rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]
    | s :: ss, f :: fs, t :: ts => by
      simp only [List.map_cons]
      rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]; dsimp only
      rw [symBInnerFracSumCore_renamePlainSym krate L R ℓ_phys σ_new σ_old s f t,
          symBInnerFracSumListCore_renamePlainSym krate L R ℓ_phys σ_new σ_old ss fs ts]
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem symBInnerFracSum_renamePlainSym (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (ℓ_phys : LLBC.Loan) (e : SymBValEntry) (σ_new σ_old : SymId) :
    symBInnerFracSum krate L R ℓ_phys (e.renamePlainSym σ_new σ_old) = symBInnerFracSum krate L R ℓ_phys e :=
  symBInnerFracSumCore_renamePlainSym krate L R ℓ_phys σ_new σ_old e.inner e.valSym e.origTy

mutual
  theorem SymBInnerSnap.shrFracSum_renamePlainSym (ownsSnap : LLBC.Loan → Bool)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (σ_new σ_old : SymId) :
      ∀ s : SymBInnerSnap,
        (s.renamePlainSym σ_new σ_old).shrFracSum ownsSnap L ℓ_phys = s.shrFracSum ownsSnap L ℓ_phys
    | .none => by simp [SymBInnerSnap.renamePlainSym_none]
    | .shr v_in F_in sub _ _ _ => by
      rw [SymBInnerSnap.renamePlainSym.eq_def, SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
      rw [valShrFracSum_renamePlainSym, SymBInnerSnap.shrFracSum_renamePlainSym ownsSnap L ℓ_phys σ_new σ_old sub]
    | .fields ss => by
      rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only
      have hmap := SymBInnerSnap.map_attach_renamePlainSym σ_new σ_old ss
      rw [hmap, SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
      exact SymBInnerSnap.shrFracSumList_renamePlainSym ownsSnap L ℓ_phys σ_new σ_old ss
  termination_by s => (sizeOf s, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem SymBInnerSnap.shrFracSumList_renamePlainSym (ownsSnap : LLBC.Loan → Bool)
      (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (σ_new σ_old : SymId) :
      ∀ ss : List SymBInnerSnap,
        SymBInnerSnap.shrFracSumList ownsSnap L ℓ_phys (ss.map (SymBInnerSnap.renamePlainSym σ_new σ_old)) =
          SymBInnerSnap.shrFracSumList ownsSnap L ℓ_phys ss
    | [] => by simp only [List.map_nil]; try rw [SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]
    | s :: ss => by
      simp only [List.map_cons]
      rw [SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
      rw [SymBInnerSnap.shrFracSum_renamePlainSym ownsSnap L ℓ_phys σ_new σ_old s,
          SymBInnerSnap.shrFracSumList_renamePlainSym ownsSnap L ℓ_phys σ_new σ_old ss]
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem valSymBShrFracSum_evacuatePlainSym (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (σ_new σ_old : SymId) :
    ∀ v : SymVal,
      valSymBShrFracSum ownsSnap (Γ_symB.renamePlainSym σ_new σ_old) L ℓ_phys v =
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v := by
  intro v; induction v using SymVal.ind with
  | symB σ _ =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    rw [SymBValEnv.get?_renamePlainSym]
    cases Γ_symB.get? σ with
    | none => rfl
    | some e =>
      dsimp only [Option.map_some, SymBValEntry.renamePlainSym]
      rw [valShrFracSum_renamePlainSym ownsSnap L ℓ_phys σ_new σ_old e.fracMap e.valSym,
          SymBInnerSnap.shrFracSum_renamePlainSym ownsSnap L ℓ_phys σ_new σ_old e.inner]
  | loanShr _ _ ih =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    split
    · rfl
    · exact ih
  | box _ ih | borrowMut _ _ ih =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    induction fs with
    | nil => try rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]
    | cons f fs ih_l =>
      rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only
      rw [ih f (.head _), ih_l (fun g hg => ih g (.tail _ hg))]
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]

theorem absEntriesSymBShrFracSum_evacuatePlainSym (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (es : List AbsProjEntry) (fs : List AbsEntryFrac)
    (ℓ_phys : LLBC.Loan) (σ_new σ_old : SymId) :
    absEntriesSymBShrFracSum ownsSnap (Γ_symB.renamePlainSym σ_new σ_old) L es fs ℓ_phys =
      absEntriesSymBShrFracSum ownsSnap Γ_symB L es fs ℓ_phys := by
  unfold absEntriesSymBShrFracSum; congr 1; apply List.map_congr_left
  rintro ⟨e, f⟩ _
  cases e with
  | borrowMut _ v =>
    cases v <;> cases f <;> (dsimp only [absEntrySymBShrFracVal]; try rfl)
    all_goals exact valSymBShrFracSum_evacuatePlainSym ..
  | loanShr _ snap =>
    cases f with
    | sub _ =>
      dsimp only [absEntrySymBShrFracVal]; split
      · rfl
      · exact valSymBShrFracSum_evacuatePlainSym ..
    | _ => rfl
  | _ => rfl

theorem absProjBorrowsShrFracSum_evacuatePlainSym (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (es : List AbsProjEntry)
    (σ_new σ_old : SymId) :
    absProjBorrowsShrFracSum krate (Γ_symB.renamePlainSym σ_new σ_old) L ℓ_phys es =
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es := by
  unfold absProjBorrowsShrFracSum; congr 1; apply List.map_congr_left; intro e _
  cases e with
  | projBorrows σ _ R =>
    dsimp only; rw [SymBValEnv.get?_renamePlainSym]
    cases Γ_symB.get? σ with
    | none => rfl
    | some e₀ =>
      dsimp only [Option.map_some]
      rw [symBInnerFracSum_renamePlainSym, SymBValEntry.renamePlainSym, typedValShrFracSum_renamePlainSym]
  | _ => rfl

theorem complSymsShrFracSum_evacuatePlainSym (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (complSyms : List SymId)
    (σ_new σ_old : SymId) :
    complSymsShrFracSum krate (Γ_symB.renamePlainSym σ_new σ_old) L ℓ_phys complSyms =
      complSymsShrFracSum krate Γ_symB L ℓ_phys complSyms := by
  unfold complSymsShrFracSum; congr 1; apply List.map_congr_left; intro σ _
  rw [SymBValEnv.get?_renamePlainSym]
  cases Γ_symB.get? σ with
  | none => rfl
  | some e₀ =>
    dsimp only [Option.map_some]
    rw [symBInnerFracSum_renamePlainSym, SymBValEntry.renamePlainSym, typedValShrFracSum_renamePlainSym]

theorem stateShrFracSumPhys_evacuatePlainSym (ownsSnap : LLBC.Loan → Bool) (krate : Crate)
    (Ω : SymState) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (ℓ_phys : LLBC.Loan) (complSyms : List SymId)
    (σ_new σ_old : SymId) :
    stateShrFracSumPhys ownsSnap krate Ω (Γ_symB.renamePlainSym σ_new σ_old) L F_loc F_anon F_abs ℓ_phys complSyms =
      stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms := by
  unfold stateShrFracSumPhys
  rw [complSymsShrFracSum_evacuatePlainSym]
  congr 1; congr 1; congr 1
  · congr 1; apply List.map_congr_left; rintro ⟨x, s⟩ _
    cases s with | dead _ => rfl | live v => dsimp only; rw [valSymBShrFracSum_evacuatePlainSym]
  · congr 1; apply List.map_congr_left; rintro ⟨u, v⟩ _
    dsimp only; rw [valSymBShrFracSum_evacuatePlainSym]
  · congr 1; apply List.map_congr_left; intro A _
    rw [absProjBorrowsShrFracSum_evacuatePlainSym, absEntriesSymBShrFracSum_evacuatePlainSym]

theorem RootShrShadowed_evacuatePlainSym (krate : Crate) (ownsSnap : LLBC.Loan → Bool)
    (Ω : SymState) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (ℓ_root ℓ_phys : LLBC.Loan) (complSyms : List SymId)
    (σ_new σ_old : SymId) :
    RootShrShadowed krate ownsSnap Ω (Γ_symB.renamePlainSym σ_new σ_old) L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms ↔
      RootShrShadowed krate ownsSnap Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms := by
  refine ⟨fun ⟨hs, ha⟩ => ⟨⟨fun x v hx => ?_, fun u v hu => ?_, fun A hA => ?_, ?_⟩, ⟨fun ℓ_v hne hL => ?_, ha.2⟩⟩,
          fun ⟨hs, ha⟩ => ⟨⟨fun x v hx => ?_, fun u v hu => ?_, fun A hA => ?_, ?_⟩, ⟨fun ℓ_v hne hL => ?_, ha.2⟩⟩⟩
  · simpa only [valSymBShrFracSum_evacuatePlainSym] using hs.1 x v hx
  · simpa only [valSymBShrFracSum_evacuatePlainSym] using hs.2.1 u v hu
  · simpa only [absProjBorrowsShrFracSum_evacuatePlainSym, absEntriesSymBShrFracSum_evacuatePlainSym] using hs.2.2.1 A hA
  · simpa only [complSymsShrFracSum_evacuatePlainSym] using hs.2.2.2
  · have h := ha.1 ℓ_v hne hL; unfold stateShrFracSumSym at h ⊢
    rwa [stateShrFracSumPhys_evacuatePlainSym] at h
  · simpa only [valSymBShrFracSum_evacuatePlainSym] using hs.1 x v hx
  · simpa only [valSymBShrFracSum_evacuatePlainSym] using hs.2.1 u v hu
  · simpa only [absProjBorrowsShrFracSum_evacuatePlainSym, absEntriesSymBShrFracSum_evacuatePlainSym] using hs.2.2.1 A hA
  · simpa only [complSymsShrFracSum_evacuatePlainSym] using hs.2.2.2
  · have h := ha.1 ℓ_v hne hL; unfold stateShrFracSumSym at h ⊢
    rwa [stateShrFracSumPhys_evacuatePlainSym]


theorem osib_containsSym_list_false {σ : SymId} {fs : List SymVal}
    (hfr : (fs.attach.any fun ⟨f, _⟩ => f.containsSym σ) = false) :
    ∀ f ∈ fs, f.containsSym σ = false := by
  rw [List.any_eq_false] at hfr
  intro f hf; exact Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

private theorem osib_containsSymB_list_false {σ : SymId} {fs : List SymVal}
    (hfr : (fs.attach.any fun ⟨f, _⟩ => f.containsSymB σ) = false) :
    ∀ f ∈ fs, f.containsSymB σ = false := by
  rw [List.any_eq_false] at hfr
  intro f hf; exact Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

private theorem osib_hasNoSymB_list_true {fs : List SymVal}
    (h : (fs.attach.any fun ⟨f, _⟩ => !f.hasNoSymB) = false) :
    ∀ f ∈ fs, f.hasNoSymB = true := by
  rw [List.any_eq_false] at h
  intro f hf; cases hb : f.hasNoSymB with | true => rfl | false => have := h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩); simp [hb] at this

@[elab_as_elim, local induction_eliminator]
private theorem osib_symTy_pat_elim {motive : SymTy → Prop}
    (scalar : ∀ s, motive (.scalar s)) (tuple : ∀ ts, motive (.tuple ts))
    (array : ∀ t n, motive (.array t n)) (slice : ∀ t, motive (.slice t))
    (adt : ∀ id rs ts cs trs, motive (.adt id rs ts cs trs)) (box : ∀ t, motive (.box t))
    (ref : ∀ ρ t k, motive (.ref ρ t k)) (rawPtr : ∀ t k, motive (.rawPtr t k))
    (fnDef : ∀ fp rs, motive (.fnDef fp rs)) (fnPtr : ∀ ins out, motive (.fnPtr ins out))
    (typeVar : ∀ v, motive (.typeVar v)) (traitType : ∀ tr name, motive (.traitType tr name))
    (never : motive .never) (pattern : ∀ b pat, motive b → motive (.pattern b pat)) :
    ∀ τ, motive τ
  | .scalar s => scalar s | .tuple ts => tuple ts | .array t n => array t n
  | .slice t => slice t | .adt id rs ts cs trs => adt id rs ts cs trs | .box t => box t
  | .ref ρ t k => ref ρ t k | .rawPtr t k => rawPtr t k | .fnDef fp rs => fnDef fp rs
  | .fnPtr ins out => fnPtr ins out | .typeVar v => typeVar v | .traitType tr name => traitType tr name
  | .never => never | .pattern b pat => pattern b pat (osib_symTy_pat_elim scalar tuple array slice adt box ref rawPtr fnDef fnPtr typeVar traitType never pattern b)

mutual
  private theorem osib_ownVal_renamePlainSym_noSymB (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (σ_new σ_old : SymId) (allowSymB : Bool) :
      ∀ (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        v_sym.containsSym σ_new = false →
        v_sym.hasNoSymB = true →
        ownValLoanFracCore env L (Γ.copyKey σ_new σ_old) Γ_symB' S γt allowSymB F
            (v_sym.renamePlainSym σ_new σ_old) τ v_llbc ⊣⊢@{IProp GF}
          ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F v_sym τ v_llbc
    | _, .bool _, _, _, _, _ | _, .int _ _, _, _, _, _ | _, .char _, _, _, _, _
    | _, .fnDef _, _, _, _, _ | _, .boxDerefPtr _ _, _, _, _, _ | _, .borrowShr _ _, _, _, _, _
    | _, .borrowRes _ _, _, _, _, _ | _, .borrowFake _, _, _, _, _ => by
      rw [SymVal.renamePlainSym.eq_def]; dsimp only
      exact ownValLoanFracCore_congr_ctx env γt allowSymB (fun _ _ => rfl) (fun _ h => by simp [SymVal.containsSym] at h)
        (fun _ h => by simp [SymVal.containsSymB] at h) (fun _ _ h => by simp [SymVal.containsSymB] at h)
        (fun _ _ => rfl) (fun _ _ => rfl)
    | _, .bot _, _, _, _, _ | _, .loanMut _ _, _, _, _, _ | _, .ignored _, _, _, _, _ => by
      rw [SymVal.renamePlainSym.eq_def]; dsimp only
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _, .symB _ _, _, _, _, hno => by simp [SymVal.hasNoSymB] at hno
    | _, .sym σ ty_b, τ, v_llbc, hfr, _ => by
      simp only [SymVal.containsSym, beq_eq_false_iff_ne] at hfr
      have hne : σ ≠ σ_new := hfr.symm
      rw [SymVal.renamePlainSym.eq_def]; dsimp only
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases env.resolve? τ with
      | none => exact .rfl
      | some H_τ =>
        refine BI.exists_congr fun a => BI.sep_congr (BI.pure_congr ?_) .rfl
        by_cases h : σ = σ_old
        · subst h; simp [SymValTypedEnv.binds_copyKey_self]
        · simp [beq_false_of_ne h, SymValTypedEnv.binds_copyKey_ne Γ σ_new σ_old hne]
    | F, .box inner, τ, v_llbc, hfr, hno => by
      rw [SymVal.renamePlainSym.eq_def]; dsimp only
      induction τ generalizing v_llbc with
      | pattern base _ ih =>
        (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); exact ih v_llbc
      | box innerTy =>
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
        cases v_llbc with
        | box p_heap inner_v =>
          dsimp only
          exact osib_ownVal_renamePlainSym_noSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old allowSymB F.atInner inner innerTy inner_v
            (by simpa [SymVal.containsSym] using hfr) (by simpa [SymVal.hasNoSymB] using hno)
        | _ => exact .rfl
      | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .borrowMut ℓ inner, τ, v_llbc, hfr, hno => by
      rw [SymVal.renamePlainSym.eq_def]; dsimp only
      induction τ generalizing v_llbc with
      | pattern base _ ih =>
        (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); exact ih v_llbc
      | ref ρ innerTy k =>
        cases k with
        | Shared => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
        | Mut =>
          have ih := fun b v_in => osib_ownVal_renamePlainSym_noSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old b
            F.atInner inner innerTy v_in (by simpa [SymVal.containsSym] using hfr) (by simpa [SymVal.hasNoSymB] using hno)
          rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
          cases huns : isUnsizedTarget env innerTy with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases v_llbc with
            | borrowMut ℓ' v_in =>
              dsimp only; exact BI.sep_congr .rfl (ih allowSymB v_in)
            | borrowRes ℓ_r =>
              dsimp only
              cases allowSymB
              · simp only [Bool.not_false, ↓reduceDIte]
                cases env.resolveSem? innerTy with
                | none => exact .rfl
                | some I =>
                  exact BI.exists_congr fun p' => BI.exists_congr fun v_in =>
                    BI.sep_congr .rfl (BI.sep_congr .rfl (BI.sep_congr .rfl (ih false v_in)))
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceDIte]; exact .rfl
            | _ => exact .rfl
          | true =>
            simp only [↓reduceIte]
            cases hsem : env.resolveSem? innerTy with
            | none => exact .rfl
            | some I =>
              dsimp only
              isplit <;> iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hrec⟩ <;>
                iexists ℓ_w, p', v_in <;> (isplitr; · { ipureintro; exact hv }) <;> (isplitr; · iexact Ha)
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %⟨hmeta, hw, hal, hlen, harrTy⟩⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off; isplitr; · { iexact Ht }
                    isplitr; · { iexact Hpm }
                    ipureintro; exact ⟨hmeta, hw, hal, (osib_renamePlainSym_slice_match_iff σ_new σ_old inner N).mp hlen, harrTy⟩
                isplitl [Hpl]; · iexact Hpl
                iapply (ih allowSymB v_in).mp; iexact Hrec
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %⟨hmeta, hw, hal, hlen, harrTy⟩⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off; isplitr; · { iexact Ht }
                    isplitr; · { iexact Hpm }
                    ipureintro; exact ⟨hmeta, hw, hal, (osib_renamePlainSym_slice_match_iff σ_new σ_old inner N).mpr hlen, harrTy⟩
                isplitl [Hpl]; · iexact Hpl
                iapply (ih allowSymB v_in).mpr; iexact Hrec
      | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .loanShr ℓ snap, τ, v_llbc, hfr, hno => by
      have hfr' : snap.containsSym σ_new = false := by simpa [SymVal.containsSym] using hfr
      have hno' : snap.hasNoSymB = true := by simpa [SymVal.hasNoSymB] using hno
      rw [SymVal.renamePlainSym.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      have ih := fun u_s => osib_ownVal_renamePlainSym_noSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old allowSymB F.atInner snap τ u_s hfr' hno'
      cases S.get? (L ℓ) with
      | none => exact BI.exists_congr fun u_s => BI.sep_congr .rfl (ih u_s)
      | some e =>
        dsimp only
        cases e.ownsSnap
        · exact BI.sep_congr .rfl (ih e.valLlbc)
        · exact .rfl
    | F, .tuple fs, τ, v_llbc, hfr, hno => by
      rw [SymVal.containsSym] at hfr; have hm := osib_containsSym_list_false hfr
      have hm_no := osib_hasNoSymB_list_true (by simpa [SymVal.hasNoSymB] using hno)
      rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
      induction τ generalizing v_llbc with
      | pattern base _ ih =>
        (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); exact ih v_llbc
      | tuple τs =>
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [List.length_map]
        cases v_llbc with
        | tuple vs =>
          dsimp only
          cases (fs.length == τs.length && vs.length == fs.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
          · simp only [↓reduceIte]; exact osib_ownValList_renamePlainSym_noSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old allowSymB F 0 fs τs vs hm hm_no
        | _ => exact .rfl
      | adt id rs ts cs trs =>
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [List.length_map]
        cases v_llbc with
        | tuple vs =>
          dsimp only
          cases structFieldSymTys? env.krate id rs ts cs trs with
          | none => exact .rfl
          | some fTys =>
            dsimp only
            cases (fs.length == fTys.length && vs.length == fs.length)
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
            · simp only [↓reduceIte]; exact osib_ownValList_renamePlainSym_noSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old allowSymB F 0 fs fTys vs hm hm_no
        | _ => exact .rfl
      | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .variant tyId vid disc fs, τ, v_llbc, hfr, hno => by
      rw [SymVal.containsSym] at hfr; have hm := osib_containsSym_list_false hfr
      have hm_no := osib_hasNoSymB_list_true (by simpa [SymVal.hasNoSymB] using hno)
      rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
      induction τ generalizing v_llbc with
      | pattern base _ ih =>
        (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); exact ih v_llbc
      | adt tyId' rs ts cs trs =>
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [List.length_map]
        cases v_llbc with
        | variant d' vs =>
          dsimp only
          cases hcond : (tyId == tyId' && disc == d')
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
          · simp only [↓reduceIte]
            have htid : tyId = tyId' := by simpa [Bool.and_eq_true, beq_iff_eq] using And.left (Bool.and_eq_true _ _ |>.mp hcond)
            subst htid
            cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
            | none => exact .rfl
            | some vTys =>
              dsimp only
              cases (fs.length == vTys.length && vs.length == fs.length)
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
              · simp only [↓reduceIte]; exact osib_ownValList_renamePlainSym_noSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old allowSymB F 0 fs vTys vs hm hm_no
        | _ => exact .rfl
      | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .array elemTy es, τ, v_llbc, hfr, hno => by
      rw [SymVal.containsSym] at hfr; have hm := osib_containsSym_list_false hfr
      have hm_no := osib_hasNoSymB_list_true (by simpa [SymVal.hasNoSymB] using hno)
      rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
      induction τ generalizing v_llbc with
      | pattern base _ ih =>
        (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); exact ih v_llbc
      | array elemTy' len =>
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [List.length_map]
        cases v_llbc with
        | array vs =>
          dsimp only
          cases (es.length == len && vs.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
          · simp only [↓reduceIte]; exact osib_ownValList_renamePlainSym_noSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old allowSymB F 0 es (List.replicate es.length elemTy') vs hm hm_no
        | _ => exact .rfl
      | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .slice elemTy es, τ, v_llbc, hfr, hno => by
      rw [SymVal.containsSym] at hfr; have hm := osib_containsSym_list_false hfr
      have hm_no := osib_hasNoSymB_list_true (by simpa [SymVal.hasNoSymB] using hno)
      rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
      induction τ generalizing v_llbc with
      | pattern base _ ih =>
        (conv => lhs; rw [ownValLoanFracCore.eq_def]); (conv => rhs; rw [ownValLoanFracCore.eq_def]); exact ih v_llbc
      | slice elemTy' =>
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [List.length_map]
        cases v_llbc with
        | slice vs =>
          dsimp only
          cases (vs.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
          · simp only [↓reduceIte]; exact osib_ownValList_renamePlainSym_noSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old allowSymB F 0 es (List.replicate es.length elemTy') vs hm hm_no
        | _ => exact .rfl
      | array elemTy' len =>
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [List.length_map]
        cases v_llbc with
        | array vs =>
          dsimp only
          cases (es.length == len && vs.length == es.length)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl
          · simp only [↓reduceIte]; exact osib_ownValList_renamePlainSym_noSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old allowSymB F 0 es (List.replicate es.length elemTy') vs hm hm_no
        | _ => exact .rfl
      | _ => rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  termination_by _ v_sym _ _ => (sizeOf v_sym, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)

  private theorem osib_ownValList_renamePlainSym_noSymB (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (σ_new σ_old : SymId) (allowSymB : Bool) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.containsSym σ_new = false) →
        (∀ f ∈ fs, f.hasNoSymB = true) →
        ownValLoanFracListCore env L (Γ.copyKey σ_new σ_old) Γ_symB' S γt allowSymB F k
            (fs.map (SymVal.renamePlainSym σ_new σ_old)) τs vs ⊣⊢@{IProp GF}
          ownValLoanFracListCore env L Γ Γ_symB S γt allowSymB F k fs τs vs
    | _, _, [], [], [], _, _ => by
      simp only [List.map_nil]
      (conv => lhs; rw [ownValLoanFracListCore.eq_def]); (conv => rhs; rw [ownValLoanFracListCore.eq_def]); try exact .rfl
    | _, _, [], [], _ :: _, _, _ | _, _, [], _ :: _, _, _, _ | _, _, _ :: _, [], _, _, _ | _, _, _ :: _, _ :: _, [], _, _ => by
      simp only [List.map_nil, List.map_cons]
      (conv => lhs; rw [ownValLoanFracListCore.eq_def]); (conv => rhs; rw [ownValLoanFracListCore.eq_def]); try exact .rfl
    | F, k, f :: fs', t :: ts, v :: vs', hfr, hno => by
      simp only [List.map_cons]
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
      exact BI.sep_congr
        (osib_ownVal_renamePlainSym_noSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old allowSymB
          (F.atIdx k) f t v (hfr f (.head _)) (hno f (.head _)))
        (osib_ownValList_renamePlainSym_noSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old allowSymB
          F (k + 1) fs' ts vs' (fun g hg => hfr g (.tail _ hg)) (fun g hg => hno g (.tail _ hg)))
  termination_by _ _ fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

mutual
  theorem OwnSymBInner_evacuatePlainSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB' : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (σ_new σ_old : SymId) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        snap.containsPlainSym σ_new = false →
        OwnSymBInner env L (Γ.copyKey σ_new σ_old) Γ_symB' S γt
            (snap.renamePlainSym σ_new σ_old) (v_sym.renamePlainSym σ_new σ_old) τ ⊣⊢@{IProp GF}
          OwnSymBInner env L Γ Γ_symB S γt snap v_sym τ
    | .none, v_sym, τ, _ => by
      rw [SymBInnerSnap.renamePlainSym_none]
      exact (OwnSymBInner_none_iff ..).trans (OwnSymBInner_none_iff ..).symm
    | .shr v_in F_in sub hns hnl hcm, v_sym, τ, hfr => by
      cases hs : ovsStripPatternsCore τ with
      | ref ρ innerTy k =>
        cases k with
        | Mut =>
          unfold OwnSymBInner; rw [ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]
          simp [SymBInnerSnap.renamePlainSym, hs]
        | Shared =>
          rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_false_iff] at hfr
          rw [SymBInnerSnap.renamePlainSym.eq_def]
          refine (OwnSymBInner_shr_of_strip_iff env L (Γ.copyKey σ_new σ_old) Γ_symB' S γt
            (v_in.renamePlainSym σ_new σ_old) F_in (sub.renamePlainSym σ_new σ_old) _ _ _
            (v_sym.renamePlainSym σ_new σ_old) hs).trans ?_
          refine .trans ?_ (OwnSymBInner_shr_of_strip_iff env L Γ Γ_symB S γt v_in F_in sub hns hnl hcm v_sym hs).symm
          have hv := fun u_in => osib_ownVal_renamePlainSym_noSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old false
            F_in v_in innerTy u_in hfr.1 hns
          have hsub := OwnSymBInner_evacuatePlainSym env L Γ Γ_symB Γ_symB' S γt σ_new σ_old sub v_in innerTy hfr.2
          isplit <;> iintro ⟨%u_in, H1, H2⟩ <;> iexists u_in <;> isplitl [H1]
          · iapply (hv u_in).mp; iexact H1
          · iapply hsub.mp; iexact H2
          · iapply (hv u_in).mpr; iexact H1
          · iapply hsub.mpr; iexact H2
      | _ =>
        unfold OwnSymBInner; rw [ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]
        simp [SymBInnerSnap.renamePlainSym, hs]
    | .fields ss, v_sym, τ, hfr => by
      have hfr_ss := SymBInnerSnap.containsPlainSym_fields_false hfr
      unfold OwnSymBInner; rw [ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]
      rw [SymBInnerSnap.renamePlainSym.eq_def]; dsimp only
      have hmap := SymBInnerSnap.map_attach_renamePlainSym σ_new σ_old ss
      rw [hmap]
      cases v_sym with
      | tuple fs =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases ovsStripPatternsCore τ with
        | tuple τs =>
          dsimp only; simp only [List.length_map]; split
          · have h := OwnSymBInnerList_evacuatePlainSym env L Γ Γ_symB Γ_symB' S γt σ_new σ_old ss fs τs hfr_ss
            unfold OwnSymBInnerList at h; exact h
          · exact .rfl
        | adt id rs ts cs trs =>
          dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with
          | none => exact .rfl
          | some fTys =>
            dsimp only; simp only [List.length_map]; split
            · have h := OwnSymBInnerList_evacuatePlainSym env L Γ Γ_symB Γ_symB' S γt σ_new σ_old ss fs fTys hfr_ss
              unfold OwnSymBInnerList at h; exact h
            · exact .rfl
        | _ => exact .rfl
      | variant tyId vid disc fs =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases ovsStripPatternsCore τ with
        | adt tyId' rs ts cs trs =>
          dsimp only; split
          · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
            | none => exact .rfl
            | some vTys =>
              dsimp only; simp only [List.length_map]; split
              · have h := OwnSymBInnerList_evacuatePlainSym env L Γ Γ_symB Γ_symB' S γt σ_new σ_old ss fs vTys hfr_ss
                unfold OwnSymBInnerList at h; exact h
              · exact .rfl
          · exact .rfl
        | _ => exact .rfl
      | array _ es =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases ovsStripPatternsCore τ with
        | array elemTy' _ =>
          dsimp only; simp only [List.length_map]; split
          · have h := OwnSymBInnerList_evacuatePlainSym env L Γ Γ_symB Γ_symB' S γt σ_new σ_old ss es (List.replicate es.length elemTy') hfr_ss
            unfold OwnSymBInnerList at h; exact h
          · exact .rfl
        | _ => exact .rfl
      | slice _ es =>
        rw [SymVal.renamePlainSym.eq_def]; simp only [osib_map_attach_renamePlainSym]
        cases ovsStripPatternsCore τ with
        | slice elemTy' =>
          dsimp only; simp only [List.length_map]; split
          · have h := OwnSymBInnerList_evacuatePlainSym env L Γ Γ_symB Γ_symB' S γt σ_new σ_old ss es (List.replicate es.length elemTy') hfr_ss
            unfold OwnSymBInnerList at h; exact h
          · exact .rfl
        | array elemTy' _ =>
          dsimp only; simp only [List.length_map]; split
          · have h := OwnSymBInnerList_evacuatePlainSym env L Γ Γ_symB Γ_symB' S γt σ_new σ_old ss es (List.replicate es.length elemTy') hfr_ss
            unfold OwnSymBInnerList at h; exact h
          · exact .rfl
        | _ => exact .rfl
      | box inner =>
        rw [SymVal.renamePlainSym.eq_def]; dsimp only
        cases ovsStripPatternsCore τ with
        | box innerTy =>
          dsimp only
          cases h1 : ss with
          | nil => exact .rfl
          | cons s ss' =>
            cases h2 : ss' with
            | nil =>
              have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
              dsimp only [List.map]
              have h := OwnSymBInner_evacuatePlainSym env L Γ Γ_symB Γ_symB' S γt σ_new σ_old s inner innerTy
                (hfr_ss s (by subst h2 h1; exact .head _))
              unfold OwnSymBInner at h; exact h
            | cons _ _ => exact .rfl
        | _ => exact .rfl
      | borrowMut _ inner =>
        rw [SymVal.renamePlainSym.eq_def]; dsimp only
        cases ovsStripPatternsCore τ with
        | ref _ innerTy k =>
          cases k with
          | Shared => exact .rfl
          | Mut =>
            dsimp only
            cases h1 : ss with
            | nil => exact .rfl
            | cons s ss' =>
              cases h2 : ss' with
              | nil =>
                have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
                dsimp only [List.map]
                have h := OwnSymBInner_evacuatePlainSym env L Γ Γ_symB Γ_symB' S γt σ_new σ_old s inner innerTy
                  (hfr_ss s (by subst h2 h1; exact .head _))
                unfold OwnSymBInner at h; exact h
              | cons _ _ => exact .rfl
        | _ => exact .rfl
      | _ => rw [SymVal.renamePlainSym.eq_def]; try (dsimp only; cases ovsStripPatternsCore τ <;> (try dsimp only) <;> try exact .rfl)
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem OwnSymBInnerList_evacuatePlainSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB' : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (σ_new σ_old : SymId) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ s ∈ ss, s.containsPlainSym σ_new = false) →
        OwnSymBInnerList env L (Γ.copyKey σ_new σ_old) Γ_symB' S γt
            (ss.map (SymBInnerSnap.renamePlainSym σ_new σ_old))
            (fs.map (SymVal.renamePlainSym σ_new σ_old)) τs ⊣⊢@{IProp GF}
          OwnSymBInnerList env L Γ Γ_symB S γt ss fs τs
    | [], [], [], _ => by
      simp only [List.map_nil]
      exact (OwnSymBInnerList_nil_iff ..).trans (OwnSymBInnerList_nil_iff ..).symm
    | [], _ :: _, _, _ | [], [], _ :: _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by
      simp only [List.map_nil, List.map_cons]
      unfold OwnSymBInnerList; rw [ownSymBInnerListCore.eq_def, ownSymBInnerListCore.eq_def]; exact .rfl
    | s :: ss, f :: fs, t :: ts, hfr => by
      simp only [List.map_cons]
      refine (OwnSymBInnerList_cons_iff ..).trans (.trans ?_ (OwnSymBInnerList_cons_iff ..).symm)
      exact BI.sep_congr
        (OwnSymBInner_evacuatePlainSym env L Γ Γ_symB Γ_symB' S γt σ_new σ_old s f t (hfr s (.head _)))
        (OwnSymBInnerList_evacuatePlainSym env L Γ Γ_symB Γ_symB' S γt σ_new σ_old ss fs ts
          (fun g hg => hfr g (.tail _ hg)))
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- Ghost alpha-evacuation of plain `.sym σ_old ↦ σ_new` in `Γ` & `Γ_symB` preserves `OwnValLoanFrac`
    for any `v_sym` not containing `σ_new`, provided referenced `Γ_symB` payloads (`valSym` and `inner`)
    do not contain `σ_new`. -/
theorem OwnValLoanFrac_evacuatePlainSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (σ_new σ_old : SymId)
    (hfresh : v_sym.containsSym σ_new = false)
    (hfresh_symB : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB.get? σ = some e →
      e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false) :
    OwnValLoanFrac env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F v_sym τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc := by
  induction v_sym using SymVal.ind generalizing F τ v_llbc with
  | bool b | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    exact OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ h => by simp [SymVal.containsSym] at h)
      (fun _ h => by simp [SymVal.containsSymB] at h) (fun _ _ h => by simp [SymVal.containsSymB] at h)
      (fun _ _ => rfl) (fun _ _ => rfl)
  | sym σ ty_b =>
    simp only [SymVal.containsSym, beq_eq_false_iff_ne] at hfresh
    exact OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl)
      (fun σ' hs => by simp only [SymVal.containsSym, beq_iff_eq] at hs; subst hs; exact SymValTypedEnv.get?_copyKey_ne Γ σ_new σ_old hfresh.symm)
      (fun _ h => by simp [SymVal.containsSymB] at h) (fun _ _ h => by simp [SymVal.containsSymB] at h)
      (fun _ _ => rfl) (fun _ _ => rfl)
  | symB σ τ_b =>
    refine (OwnValLoanFrac_symB_iff env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F σ τ_b τ v_llbc).trans ?_
    refine .trans ?_ (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ τ_b τ v_llbc).symm
    simp only [SymBValEnv.get?_renamePlainSym]
    isplit
    · iintro ⟨%e', %he', H, Hin⟩
      rcases Option.map_eq_some_iff.mp he' with ⟨e, hget, rfl⟩
      have hfr := hfresh_symB σ e (by simp [SymVal.containsSymB]) hget
      iexists e; isplitr; · ipureintro; exact hget
      have hstep := osib_ownVal_renamePlainSym_noSymB env L Γ Γ_symB (Γ_symB.renamePlainSym σ_new σ_old)
        S γt σ_new σ_old false e.fracMap e.valSym τ v_llbc hfr.1 e.noSymB
      have hin_step := OwnSymBInner_evacuatePlainSym env L Γ Γ_symB (Γ_symB.renamePlainSym σ_new σ_old)
        S γt σ_new σ_old e.inner e.valSym e.origTy hfr.2
      dsimp only [SymBValEntry.renamePlainSym]
      isplitl [H]
      · iapply hstep.mp; iexact H
      · iapply hin_step.mp; iexact Hin
    · iintro ⟨%e, %hget, H, Hin⟩
      have hfr := hfresh_symB σ e (by simp [SymVal.containsSymB]) hget
      iexists e.renamePlainSym σ_new σ_old; isplitr; · ipureintro; simp [hget]
      have hstep := osib_ownVal_renamePlainSym_noSymB env L Γ Γ_symB (Γ_symB.renamePlainSym σ_new σ_old)
        S γt σ_new σ_old false e.fracMap e.valSym τ v_llbc hfr.1 e.noSymB
      have hin_step := OwnSymBInner_evacuatePlainSym env L Γ Γ_symB (Γ_symB.renamePlainSym σ_new σ_old)
        S γt σ_new σ_old e.inner e.valSym e.origTy hfr.2
      dsimp only [SymBValEntry.renamePlainSym]
      isplitl [H]
      · iapply hstep.mpr; iexact H
      · iapply hin_step.mpr; iexact Hin
  | box inner ih =>
    refine (ovs_OwnValLoanFrac_stripPatterns env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F _ v_llbc (osib_not_atom _ trivial) τ).trans ?_
    refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box inner) v_llbc (osib_not_atom _ trivial) τ).symm
    cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | box innerTy =>
      cases v_llbc with
      | box p_heap inner_v =>
        refine (OwnValLoanFrac_box_iff env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F inner innerTy p_heap inner_v).trans ?_
        refine .trans ?_ (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).symm
        exact ih F.atInner innerTy inner_v (by simpa [SymVal.containsSym] using hfresh)
          (fun σ e hs => hfresh_symB σ e (by simpa [SymVal.containsSymB] using hs))
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | borrowMut ℓ inner ih =>
    refine (ovs_OwnValLoanFrac_stripPatterns env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F _ v_llbc (osib_not_atom _ trivial) τ).trans ?_
    refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowMut ℓ inner) v_llbc (osib_not_atom _ trivial) τ).symm
    cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | ref ρ innerTy k =>
      cases k with
      | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | Mut =>
        have hih := fun v_in => ih F.atInner innerTy v_in (by simpa [SymVal.containsSym] using hfresh)
          (fun σ e hs => hfresh_symB σ e (by simpa [SymVal.containsSymB] using hs))
        cases huns : isUnsizedTarget env innerTy with
        | false =>
          refine (OwnValLoanFrac_borrowMut_sized_iff env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F ℓ inner ρ innerTy v_llbc huns).trans ?_
          refine .trans ?_ (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc huns).symm
          isplit <;> iintro ⟨%v_in, %hv, H⟩ <;> iexists v_in <;> (isplitr; · { ipureintro; exact hv })
          · iapply (hih v_in).mp; iexact H
          · iapply (hih v_in).mpr; iexact H
        | true =>
          cases hsem : env.resolveSem? innerTy with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [huns, ↓reduceIte, hsem]; exact .rfl
          | some I =>
            have hunsized : I.resolvedTy.pointee.layout.isSized = false := by simpa [isUnsizedTarget, hsem] using huns
            refine (OwnValLoanFrac_borrowMut_unsized_iff env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F ℓ inner ρ innerTy v_llbc hsem hunsized).trans ?_
            refine .trans ?_ (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc hsem hunsized).symm
            isplit <;> iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hrec⟩ <;>
              iexists ℓ_w, p', v_in <;> (isplitr; · { ipureintro; exact hv }) <;> (isplitr; · iexact Ha) <;>
              (isplitl [Hdisj]; · iexact Hdisj) <;> (isplitl [Hpl]; · iexact Hpl)
            · iapply (hih v_in).mp; iexact Hrec
            · iapply (hih v_in).mpr; iexact Hrec
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | loanShr ℓ snap ih =>
    have hfr' : snap.containsSym σ_new = false := by simpa [SymVal.containsSym] using hfresh
    have hsb' : ∀ σ e, snap.containsSymB σ = true → Γ_symB.get? σ = some e →
        e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false :=
      fun σ e hs => hfresh_symB σ e (by simpa [SymVal.containsSymB] using hs)
    cases hp : S.get? (L ℓ) with
    | none =>
      refine (OwnValLoanFrac_loanShr_unfolded_iff env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F ℓ snap τ v_llbc hp).trans ?_
      refine .trans ?_ (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp).symm
      isplit <;> iintro ⟨%u_s, %hv, H⟩ <;> iexists u_s <;> (isplitr; · { ipureintro; exact hv })
      · iapply (ih F.atInner τ u_s hfr' hsb').mp; iexact H
      · iapply (ih F.atInner τ u_s hfr' hsb').mpr; iexact H
    | some e =>
      cases hos : e.ownsSnap with
      | true =>
        exact (OwnValLoanFrac_loanShr_pinned_iff env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F ℓ snap τ v_llbc hp hos).trans
          (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm
      | false =>
        refine (OwnValLoanFrac_loanShr_compound_iff env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F ℓ snap τ v_llbc hp hos).trans ?_
        refine .trans ?_ (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm
        exact BI.sep_congr .rfl (ih F.atInner τ e.valLlbc hfr' hsb')
  | tuple fs ih =>
    rw [SymVal.containsSym] at hfresh; have hm := osib_containsSym_list_false hfresh
    have hsb : ∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e →
        e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false :=
      fun f hf σ e hs => hfresh_symB σ e (by rw [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach fs ⟨f, hf⟩, hs⟩)
    refine (ovs_OwnValLoanFrac_stripPatterns env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F (.tuple fs) v_llbc (osib_not_atom _ trivial) τ).trans ?_
    refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.tuple fs) v_llbc (osib_not_atom _ trivial) τ).symm
    cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | tuple τs =>
      cases v_llbc with
      | tuple vs =>
        exact (OwnValLoanFrac_tuple_iff env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F fs τs vs).trans
          (.trans (BI.sep_congr .rfl (osib_ownValList_evacuatePlainSym env L Γ Γ_symB S γt σ_new σ_old F 0 fs τs vs hm hsb fun f hf => ih f hf))
            (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).symm)
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | adt id rs ts cs trs =>
      cases v_llbc with
      | tuple vs =>
        cases hst : structFieldSymTys? env.krate id rs ts cs trs with
        | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [hst]; exact .rfl
        | some fTys =>
          exact (OwnValLoanFrac_struct_iff env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F fs id rs ts cs trs vs hst).trans
            (.trans (BI.sep_congr .rfl (osib_ownValList_evacuatePlainSym env L Γ Γ_symB S γt σ_new σ_old F 0 fs fTys vs hm hsb fun f hf => ih f hf))
              (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).symm)
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | variant tyId vid disc fs ih =>
    rw [SymVal.containsSym] at hfresh; have hm := osib_containsSym_list_false hfresh
    have hsb : ∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e →
        e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false :=
      fun f hf σ e hs => hfresh_symB σ e (by rw [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach fs ⟨f, hf⟩, hs⟩)
    refine (ovs_OwnValLoanFrac_stripPatterns env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F (.variant tyId vid disc fs) v_llbc (osib_not_atom _ trivial) τ).trans ?_
    refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.variant tyId vid disc fs) v_llbc (osib_not_atom _ trivial) τ).symm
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
              exact (OwnValLoanFrac_variant_iff env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F tyId vid disc fs rs ts cs trs vs hen).trans
                (.trans (BI.sep_congr .rfl (osib_ownValList_evacuatePlainSym env L Γ Γ_symB S γt σ_new σ_old F 0 fs vTys vs hm hsb fun f hf => ih f hf))
                  (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs hen).symm)
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h2]
        · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h1]
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | array elemTy es ih =>
    rw [SymVal.containsSym] at hfresh; have hm := osib_containsSym_list_false hfresh
    have hsb : ∀ f ∈ es, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e →
        e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false :=
      fun f hf σ e hs => hfresh_symB σ e (by rw [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach es ⟨f, hf⟩, hs⟩)
    refine (ovs_OwnValLoanFrac_stripPatterns env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F (.array elemTy es) v_llbc (osib_not_atom _ trivial) τ).trans ?_
    refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.array elemTy es) v_llbc (osib_not_atom _ trivial) τ).symm
    cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | array elemTy' len =>
      cases v_llbc with
      | array vs =>
        exact (OwnValLoanFrac_array_iff env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F elemTy elemTy' es len vs).trans
          (.trans (BI.sep_congr .rfl (osib_ownValList_evacuatePlainSym env L Γ Γ_symB S γt σ_new σ_old F 0 es (List.replicate es.length elemTy') vs hm hsb fun f hf => ih f hf))
            (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm)
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | slice elemTy es ih =>
    rw [SymVal.containsSym] at hfresh; have hm := osib_containsSym_list_false hfresh
    have hsb : ∀ f ∈ es, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e →
        e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false :=
      fun f hf σ e hs => hfresh_symB σ e (by rw [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach es ⟨f, hf⟩, hs⟩)
    refine (ovs_OwnValLoanFrac_stripPatterns env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F (.slice elemTy es) v_llbc (osib_not_atom _ trivial) τ).trans ?_
    refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.slice elemTy es) v_llbc (osib_not_atom _ trivial) τ).symm
    cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | slice elemTy' =>
      cases v_llbc with
      | slice vs =>
        exact (OwnValLoanFrac_slice_iff env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F elemTy elemTy' es vs).trans
          (.trans (BI.sep_congr .rfl (osib_ownValList_evacuatePlainSym env L Γ Γ_symB S γt σ_new σ_old F 0 es (List.replicate es.length elemTy') vs hm hsb fun f hf => ih f hf))
            (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).symm)
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | array elemTy' len =>
      cases v_llbc with
      | array vs =>
        exact (OwnValLoanFrac_slice_at_array_iff env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F elemTy elemTy' es len vs).trans
          (.trans (BI.sep_congr .rfl (osib_ownValList_evacuatePlainSym env L Γ Γ_symB S γt σ_new σ_old F 0 es (List.replicate es.length elemTy') vs hm hsb fun f hf => ih f hf))
            (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm)
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
where
  osib_ownValList_evacuatePlainSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (σ_new σ_old : SymId) (F : BorShrFracMap) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.containsSym σ_new = false) →
        (∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e →
          e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false) →
        (∀ f ∈ fs, ∀ F' τ' v', f.containsSym σ_new = false →
          (∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e →
            e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false) →
          OwnValLoanFrac env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F' f τ' v' ⊣⊢@{IProp GF}
            OwnValLoanFrac env L Γ Γ_symB S γt F' f τ' v') →
        OwnValLoanFracList env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt F k fs τs vs ⊣⊢@{IProp GF}
          OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs
    | _, [], [], [], _, _, _ => by unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
    | _, [], [], _ :: _, _, _, _ | _, [], _ :: _, _, _, _, _ | _, _ :: _, [], _, _, _, _ | _, _ :: _, _ :: _, [], _, _, _ => by
      unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
    | k, f :: gs, t :: ts, v :: vs, hm, hsb, hrec => by
      refine (OwnValLoanFracList_cons_iff ..).trans (.trans ?_ (OwnValLoanFracList_cons_iff ..).symm)
      exact BI.sep_congr (hrec f (.head _) (F.atIdx k) t v (hm f (.head _)) (hsb f (.head _)))
        (osib_ownValList_evacuatePlainSym env L Γ Γ_symB S γt σ_new σ_old F (k + 1) gs ts vs
          (fun z hz => hm z (.tail _ hz)) (fun z hz => hsb z (.tail _ hz)) (fun z hz => hrec z (.tail _ hz)))

theorem DropGlueRootSlot_evacuatePlainSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T)) (F_1 : BorShrFracMap)
    (cfg : DropGlueRootSlotCfg env) (slot : LocalSlot) (σ_new σ_old : SymId)
    (hfresh : slot.containsSym σ_new = false)
    (hfresh_symB : ∀ σ e v, slot = .live v → v.containsSymB σ = true → Γ_symB.get? σ = some e →
      e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false) :
    DropGlueRootSlot env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt γf fr F_1 cfg slot ⊣⊢@{IProp GF}
      DropGlueRootSlot env L Γ Γ_symB S γt γf fr F_1 cfg slot := by
  unfold DropGlueRootSlot
  refine BI.sep_congr .rfl (BI.sep_congr .rfl ?_)
  cases slot with
  | dead _ => exact .rfl
  | live v =>
    cases v with
    | borrowMut ℓ v_in =>
      refine BI.sep_congr .rfl (BI.exists_congr fun v_llbc => BI.sep_congr .rfl ?_)
      exact OwnValLoanFrac_evacuatePlainSym env L Γ Γ_symB S γt F_1.atInner v_in cfg.innerSymTy v_llbc σ_new σ_old
        (by simpa [LocalSlot.containsSym, SymVal.containsSym] using hfresh)
        (fun σ e hs => hfresh_symB σ e (.borrowMut ℓ v_in) rfl (by simpa [SymVal.containsSymB] using hs))
    | _ => exact .rfl

theorem OwnLocalSlot_evacuatePlainSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal)
    (x : LocalId) (slot : LocalSlot) (σ_new σ_old : SymId)
    (hfresh : slot.containsSym σ_new = false)
    (hfresh_symB : ∀ σ e v, slot = .live v → v.containsSymB σ = true → Γ_symB.get? σ = some e →
      e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false) :
    OwnLocalSlot env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt γf fr
        localTy? localPty? argCount F_loc dropRoot? llbcLoc x slot ⊣⊢@{IProp GF}
      OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc x slot := by
  unfold OwnLocalSlot
  by_cases hdg : x = 1 ∧ dropRoot?.isSome
  · simp only [ite_eq_left hdg]
    cases dropRoot? with
    | none => exact .rfl
    | some cfg => exact BI.sep_congr .rfl (DropGlueRootSlot_evacuatePlainSym env L Γ Γ_symB S γt γf fr
        (F_loc 1) cfg slot σ_new σ_old hfresh hfresh_symB)
  · simp only [ite_eq_right hdg]
    cases localTy? x <;> try exact .rfl
    cases localPty? x <;> try exact .rfl
    cases slot with
    | dead _ => exact .rfl
    | live v =>
      refine BI.exists_congr fun _ => BI.exists_congr fun _ => BI.exists_congr fun _ =>
        BI.exists_congr fun _ => BI.exists_congr fun _ =>
        BI.sep_congr .rfl (BI.sep_congr .rfl (BI.sep_congr .rfl ?_))
      exact OwnValLoanFrac_evacuatePlainSym env L Γ Γ_symB S γt (F_loc x) v _ (llbcLoc x) σ_new σ_old
        (by simpa [LocalSlot.containsSym] using hfresh) (fun σ e hs => hfresh_symB σ e v rfl hs)

theorem OwnLocalSlots_evacuatePlainSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) (F_loc : LocalId → BorShrFracMap)
    (dropRoot? : Option (DropGlueRootSlotCfg env)) (llbcLoc : LocalId → LLBCVal)
    (Ω : SymState) (σ_new σ_old : SymId)
    (hfresh : ∀ x s, Ω.getLocal? x = some s → s.containsSym σ_new = false)
    (hfresh_symB : ∀ x v, Ω.getLocal? x = some (.live v) →
      ∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e →
        e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false) :
    OwnLocalSlots env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt γf fr
        localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊣⊢@{IProp GF}
      OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω := by
  unfold OwnLocalSlots
  constructor <;> apply BigSepL.bigSepL_mono <;> intro _ ⟨x, s⟩ hmem <;>
    have hx := (Ω.getLocal?_eq_some_iff_mem_toList x s).mpr (List.mem_of_getElem? hmem)
  · exact (OwnLocalSlot_evacuatePlainSym env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
      F_loc dropRoot? llbcLoc x s σ_new σ_old (hfresh x s hx) (fun σ e v hv => hfresh_symB x v (hv ▸ hx) σ e)).1
  · exact (OwnLocalSlot_evacuatePlainSym env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
      F_loc dropRoot? llbcLoc x s σ_new σ_old (hfresh x s hx) (fun σ e v hv => hfresh_symB x v (hv ▸ hx) σ e)).2

theorem OwnAnonSlot_evacuatePlainSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (u : LLBC.Unnamed) (v_sym : SymVal) (σ_new σ_old : SymId)
    (hfresh : v_sym.containsSym σ_new = false)
    (hfresh_symB : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB.get? σ = some e →
      e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false) :
    OwnAnonSlot env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt
        anonTy? F_anon llbcAnon u v_sym ⊣⊢@{IProp GF}
      OwnAnonSlot env L Γ Γ_symB S γt anonTy? F_anon llbcAnon u v_sym := by
  unfold OwnAnonSlot
  cases anonTy? u with
  | none => exact .rfl
  | some τ_a =>
    exact OwnValLoanFrac_evacuatePlainSym env L Γ Γ_symB S γt (F_anon u) v_sym τ_a
      (llbcAnon u) σ_new σ_old hfresh hfresh_symB

theorem OwnAnonSlots_evacuatePlainSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) (σ_new σ_old : SymId)
    (hfresh : ∀ u v, Ω.getAnon? u = some v → v.containsSym σ_new = false)
    (hfresh_symB : ∀ u v, Ω.getAnon? u = some v →
      ∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e →
        e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false) :
    OwnAnonSlots env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt
        anonTy? F_anon llbcAnon Ω ⊣⊢@{IProp GF}
      OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω := by
  unfold OwnAnonSlots
  constructor <;> apply BigSepL.bigSepL_mono <;> intro _ ⟨u, v⟩ hmem <;>
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
  · exact (OwnAnonSlot_evacuatePlainSym env L Γ Γ_symB S γt anonTy? F_anon llbcAnon u v
      σ_new σ_old (hfresh u v hu) (hfresh_symB u v hu)).1
  · exact (OwnAnonSlot_evacuatePlainSym env L Γ Γ_symB S γt anonTy? F_anon llbcAnon u v
      σ_new σ_old (hfresh u v hu) (hfresh_symB u v hu)).2

theorem InterpAbsEntryF_evacuatePlainSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (e : AbsProjEntry) (f : AbsEntryFrac) (σ_new σ_old : SymId)
    (hfresh : e.containsSym σ_new = false)
    (hfresh_symB : ∀ σ entry,
      (match e with
       | .borrowMut _ v | .loanShr _ v => v.containsSymB σ = true
       | _ => False) →
      Γ_symB.get? σ = some entry →
      entry.valSym.containsSym σ_new = false ∧ entry.inner.containsPlainSym σ_new = false) :
    InterpAbsEntryF env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt e f ⊣⊢@{IProp GF}
      InterpAbsEntryF env L Γ Γ_symB S γt e f := by
  unfold InterpAbsEntryF
  cases e with
  | borrowShr _ _ => exact .rfl
  | loanMut _ _ | projLoans _ _ _ | symProj _ _ _ _ => exact .rfl
  | projBorrows σ _ R =>
    unfold InterpAbsEntry; dsimp only
    rw [SymBValEnv.get?_renamePlainSym]
    cases Γ_symB.get? σ with
    | none => exact .rfl
    | some entry =>
      dsimp only [Option.map_some]
      rw [symBInnerTokBag_renamePlainSym, SymBValEntry.renamePlainSym, typedValShrTokBag_renamePlainSym]
      exact .rfl
  | borrowMut ℓ v =>
    cases v with
    | ignored _ => exact .rfl
    | _ =>
      cases f with
      | none | parked | shr _ => exact .rfl
      | sub F_in =>
        refine BI.exists_congr fun τ_v => BI.exists_congr fun v_llbc => ?_
        exact OwnValLoanFrac_evacuatePlainSym env L Γ Γ_symB S γt F_in _ τ_v v_llbc σ_new σ_old
          (by simpa [AbsProjEntry.containsSym] using hfresh) hfresh_symB
  | loanShr ℓ snap =>
    dsimp only
    cases S.get? (L ℓ) with
    | none =>
      dsimp only
      cases f with
      | none | parked | shr _ => exact .rfl
      | sub F_in =>
        refine BI.exists_congr fun τ_s => BI.exists_congr fun u_snap => ?_
        exact OwnValLoanFrac_evacuatePlainSym env L Γ Γ_symB S γt F_in snap τ_s u_snap σ_new σ_old
          (by simpa [AbsProjEntry.containsSym] using hfresh) hfresh_symB
    | some pin =>
      dsimp only
      cases pin.ownsSnap with
      | true => simp only [ite_true]; exact .rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases f with
        | none | parked | shr _ => exact .rfl
        | sub F_in =>
          refine BI.exists_congr fun τ_s => ?_
          exact OwnValLoanFrac_evacuatePlainSym env L Γ Γ_symB S γt F_in snap τ_s pin.valLlbc σ_new σ_old
            (by simpa [AbsProjEntry.containsSym] using hfresh) hfresh_symB

theorem InterpAbsEntriesF_evacuatePlainSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (es : List AbsProjEntry) (fs : List AbsEntryFrac) (σ_new σ_old : SymId)
    (hfresh : ∀ e ∈ es, e.containsSym σ_new = false)
    (hfresh_symB : ∀ e ∈ es, ∀ σ entry,
      (match e with
       | .borrowMut _ v | .loanShr _ v => v.containsSymB σ = true
       | _ => False) →
      Γ_symB.get? σ = some entry →
      entry.valSym.containsSym σ_new = false ∧ entry.inner.containsPlainSym σ_new = false) :
    InterpAbsEntriesF env L (Γ.copyKey σ_new σ_old) (Γ_symB.renamePlainSym σ_new σ_old) S γt es fs ⊣⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt es fs := by
  unfold InterpAbsEntriesF
  refine BI.sep_congr .rfl ?_
  constructor <;> apply BigSepL.bigSepL_mono <;> intro _ ⟨e, f⟩ hmem <;>
    have he := (List.of_mem_zip (List.mem_of_getElem? hmem)).1
  · exact (InterpAbsEntryF_evacuatePlainSym env L Γ Γ_symB S γt e f σ_new σ_old (hfresh e he) (hfresh_symB e he)).1
  · exact (InterpAbsEntryF_evacuatePlainSym env L Γ Γ_symB S γt e f σ_new σ_old (hfresh e he) (hfresh_symB e he)).2

private theorem osib_map_attach_eq {α β : Type _} :
    ∀ (xs : List α) (g : ∀ x ∈ xs, β) (f : α → β),
      (∀ x hx, g x hx = f x) → (xs.attach.map fun p => g p.1 p.2) = xs.map f
  | [], _, _, _ => rfl
  | x :: xs, g, f, h => by
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, h x (.head _)]
    exact congrArg (f x :: ·) (osib_map_attach_eq xs (fun y hy => g y (.tail _ hy)) f (fun y hy => h y (.tail _ hy)))

private theorem osib_bigSepL_attach_map {PROP : Type _} [BI PROP] {α β : Type _} :
    ∀ (xs : List α) (g : ∀ x ∈ xs, β) (P : α → PROP) (Q : β → PROP),
      (∀ x hx, P x ⊢ Q (g x hx)) →
      ([∗list] x ∈ xs, P x) ⊢ [∗list] y ∈ xs.attach.map (fun p => g p.1 p.2), Q y
  | [], _, _, _, _ => .rfl
  | x :: xs, g, P, Q, h => by
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    refine (BigSepL.bigSepL_cons (PROP := PROP)).1.trans (.trans ?_ (BigSepL.bigSepL_cons (PROP := PROP)).2)
    exact BI.sep_mono (h x (.head _))
      (osib_bigSepL_attach_map xs (fun y hy => g y (.tail _ hy)) P Q (fun y hy => h y (.tail _ hy)))

/-- Transport `LocalShrLoanLedger` across single-step ghost alpha-evacuation `(Γ', Γ_symB')`. -/
def LocalShrLoanLedger_evacuatePlainSym
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (σ_new σ_old : SymId)
    (hfresh : ∀ e ∈ ledger.entries, e.snap.containsSym σ_new = false)
    (hfresh_symB : ∀ σ entry, Γ_symB.get? σ = some entry →
      entry.valSym.containsSym σ_new = false ∧ entry.inner.containsPlainSym σ_new = false) :
    { ledger' : LocalShrLoanLedger T GF Eff pc env L (Γ.copyKey σ_new σ_old)
        (Γ_symB.renamePlainSym σ_new σ_old) S γt Ω F_loc F_anon F_abs complSyms //
      (ledger.inv ⊢@{IProp GF} ledger'.inv) ∧
      ledger'.entries.map (·.snap) = ledger.entries.map (·.snap) } :=
  let tr : ∀ e ∈ ledger.entries,
      LocalShrLoanLedgerEntry T GF Eff pc env L (Γ.copyKey σ_new σ_old)
        (Γ_symB.renamePlainSym σ_new σ_old) S γt Ω F_loc F_anon F_abs complSyms :=
    fun e he =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
        F_snap := e.F_snap, ownSnapRel := e.ownSnapRel, hosted := e.hosted
        hL := e.hL, hS := e.hS
        hsum := by rw [stateShrFracSumPhys_evacuatePlainSym]; exact e.hsum
        hshadow := (RootShrShadowed_evacuatePlainSym env.krate S.ownsSnapFn Ω Γ_symB L
          F_loc F_anon F_abs e.ℓ_root e.ℓ_phys complSyms σ_new σ_old).mpr e.hshadow
        hsnap_noLoans := e.hsnap_noLoans, hsnap_noBdp := e.hsnap_noBdp, howns_noBor := e.howns_noBor
        unshareWand := e.unshareWand
        ownSnapToFrac := fun v' =>
          (e.ownSnapToFrac v').trans
            (OwnValLoanFrac_evacuatePlainSym env L Γ Γ_symB S γt e.F_snap e.snap e.τ_snap v'
              σ_new σ_old (hfresh e he) (fun σ entry _ hget => hfresh_symB σ entry hget)).2 }
  let entries' := ledger.entries.attach.map fun p => tr p.1 p.2
  have hmap_root : entries'.map (·.ℓ_root) = ledger.entries.map (·.ℓ_root) := by
    dsimp only [entries']; rw [List.map_map]
    exact osib_map_attach_eq ledger.entries (fun e he => (tr e he).ℓ_root) (·.ℓ_root) (fun _ _ => rfl)
  have hmap_snap : entries'.map (·.snap) = ledger.entries.map (·.snap) := by
    dsimp only [entries']; rw [List.map_map]
    exact osib_map_attach_eq ledger.entries (fun e he => (tr e he).snap) (·.snap) (fun _ _ => rfl)
  let ledger' : LocalShrLoanLedger T GF Eff pc env L (Γ.copyKey σ_new σ_old)
      (Γ_symB.renamePlainSym σ_new σ_old) S γt Ω F_loc F_anon F_abs complSyms :=
    { entries := entries'
      nodupRoot := hmap_root ▸ ledger.nodupRoot
      covers := fun ℓ_r hr => by
        obtain ⟨e, he, rfl⟩ := ledger.covers ℓ_r hr
        exact ⟨tr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, rfl⟩ }
  ⟨ledger', by
    unfold LocalShrLoanLedger.inv
    exact osib_bigSepL_attach_map ledger.entries tr (·.retTok) (·.retTok) (fun _ _ => .rfl), hmap_snap⟩

end PlainSymGhostEvacuation

/-! ## Section 3: Silent Kernel Sanity Canaries -/

section SanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} (krate : Crate)
    (L L' : LLBC.Loan → LLBC.Loan) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (complSyms : List SymId) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (h1 : ∀ σ ∈ complSyms, ∀ e, Γ_symB.get? σ = some e →
      e.valSym.containsBorrowShrRes ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false) :
    ComplSymsTokBag krate L' (Γ_symB.substLoan ℓ_new ℓ_old) S γt complSyms ⊢@{IProp GF}
      ComplSymsTokBag krate L Γ_symB S γt complSyms :=
  (ComplSymsTokBag_substLoan krate Γ_symB S γt complSyms ℓ_new ℓ_old hL_new hL_ne h1).1

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} (krate : Crate)
    (L : LLBC.Loan → LLBC.Loan) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (complSyms : List SymId) (σ_new σ_old : SymId) :
    ComplSymsTokBag krate L (Γ_symB.renamePlainSym σ_new σ_old) S γt complSyms =
      ComplSymsTokBag krate L Γ_symB S γt complSyms :=
  ComplSymsTokBag_evacuatePlainSym krate L Γ_symB S γt complSyms σ_new σ_old

end SanityCanaries

end Aeneas.IrisWP
