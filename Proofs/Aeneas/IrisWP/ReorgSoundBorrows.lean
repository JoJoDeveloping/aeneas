/-
  Wave-3B Soundness of Borrow-Lifecycle `ReorgOneWithEnv` Constructors
  (`Aeneas.IrisWP.ReorgSoundBorrows`, Module `M48`).

  Pre-staged for Barrier `B3a` (`OwnState.olean`) promotion into
  `Proofs/Aeneas/IrisWP/ReorgSoundBorrows.lean`:
  - **Section 1 (`PureBorrowsHelpers` & `BorrowsB3aHooks`)**:
      Pure `SymHole` / `SymValCtx` / `SymLoanTarget` read/write algebra, 3-way shared-loan
      partition (`containsLoanShr_three_way_of_absFlat`), `absHole` top-level `C = .hole`
      coercion from `AbsBorrowMutPlain`, `activateResBor_pure_props` (uniqueness of
      `.borrowRes ℓ` and absence of `.borrowShr ℓ` via `cntWrite?_hole_count_bal`),
      `endMutLoanLocalEnv` pure dispatch, `StateWF.reorgOne` & `RootLoanMapInj` preservation
      across borrow-lifecycle rules, `rb_step_fupdN_wand_frame`, and modular
      `BorrowsB3aHooks` isolating in-flight `B3a` companion symbols (`LUpd1Steps`,
      `OwnAnonPolyVals`, `OwnLocalHole_focus_acc`, `OwnValNoAddr_hole_acc`,
      `LocalShrSidecar`, `AbsShrSidecar`, `CallShrWandsBag`, `LocalShrLoanLedgerEntry.deposit`,
      `AbsShrLoanLedger.deposit_at`, `OwnValLoanFrac_endMutLoan_unsize_{sym,symB}_to_array`,
      `OwnValLoanFrac_evalSymVal_to_hiOwnRel`).
  - **Section 2 (`ReorgOneWithEnv_endShrLoan_sound`)**:
      Uniform `LUpd1Steps` ghost-step soundness of `ReorgOneWithEnv.endShrLoan` across
      `symHole` (`localHole` / `dropRoot` / `anonHole` via `LocalShrSidecar`) and
      `absHole` (`C = .hole` via `AbsShrSidecar` + `CallShrWandsBag`).
  - **Section 3 (`ReorgOneWithEnv_endShrBorHole_sound`)**:
      Step-0 `LUpd1` soundness of `ReorgOneWithEnv.endShrBorHole` across `.borrowShr`
      (3-way `LocalShrLoanLedger` / `AbsShrLoanLedger` / `StaticShrLoanReserve` deposit),
      `.borrowRes` (3-way deposit), and `.borrowFake` (drop).
  - **Section 4 (`ReorgOneWithEnv_activateResBor_sound`)**:
      Uniform `LUpd1Steps` ghost-step soundness of `ReorgOneWithEnv.activateResBor`
      (two-phase `.borrowRes` activation -> `.borrowMut ℓ v` + `.loanMut ℓ ty`).
  - **Section 5 (`ReorgOneWithEnv_endMutLoanLocal_sound`)**:
      Step-0 `LUpd1` soundness of `ReorgOneWithEnv.endMutLoanLocal` (sized & `unsizeArrayMut`
      `.sym` / `.symB` slice-to-array coercion + `dropRoot?`).
  - **Section 6 (`ReorgOneWithEnv_endMutLoanAbs_sound`)**:
      Step-0 `LUpd1` soundness of `ReorgOneWithEnv.endMutLoanAbs` (`C = .hole`, feeding
      `ReorgOneWithEnv_endMutLoanAbs_sound` (`M48`).
  - **Section 7 (`ReorgOneWithEnv_borrows_sound`)**:
      Combined `0`-step `LUpd1` dispatcher over all 5 borrow-lifecycle constructors.
  - **Section 8**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.OwnState
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.Sym.SemanticsITreeStmts
import Proofs.Aeneas.Sym.StateWF.ReorgWF
import Proofs.LLBC.ValShareSteps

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

/-! ## Section 1: Pure Preservation Helpers & `BorrowsB3aHooks` -/

section PureBorrowsHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-! ### 1.1 `SymHole` / `SymValCtx` Read-Write Algebra & `containsLoanShr` Three-Way Partition -/

private theorem rb_symHole_write?_dest {Ω Ω₁ : SymState} {h : SymHole} {v_old w : SymVal}
    (hr : h.read? Ω = some v_old) (hw : h.write? Ω w = some Ω₁) :
    (∃ x v_root, h = .localHole x h.ctx ∧ Ω.getLocal? x = some (.live v_root) ∧
      v_root = h.ctx.plug v_old ∧ Ω₁ = Ω.setLocal x (.live (h.ctx.plug w))) ∨
    (∃ u v_root, h = .anonHole u h.ctx ∧ Ω.getAnon? u = some v_root ∧
      v_root = h.ctx.plug v_old ∧ Ω₁ = Ω.setAnon u (h.ctx.plug w)) := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr; simp only [SymHole.write?] at hw
    cases hg : Ω.getLocal? x <;> simp only [hg] at hr hw <;> try contradiction
    rename_i slot; cases slot <;> simp only at hr hw <;> try contradiction
    rename_i v_root; rw [SymValCtx.extract?_eq_some_iff] at hr
    split at hw <;> try contradiction
    injection hw with hEq; exact Or.inl ⟨x, v_root, rfl, hg, hr, hEq.symm⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hr; simp only [SymHole.write?] at hw
    cases hg : Ω.getAnon? u <;> simp only [hg] at hr hw <;> try contradiction
    rename_i v_root; rw [SymValCtx.extract?_eq_some_iff] at hr
    split at hw <;> try contradiction
    injection hw with hEq; exact Or.inr ⟨u, v_root, rfl, hg, hr, hEq.symm⟩

private theorem rb_exists_ctx_extract?_loanShr_of_containsLoanShr {ℓ : LLBC.Loan} :
    ∀ v : SymVal, v.containsLoanShr ℓ = true →
      ∃ (C : SymValCtx) (snap : SymVal), C.extract? v = some (.loanShr ℓ snap) := by
  intro v hc
  induction v using SymVal.ind with
  | loanShr ℓ' snap ih =>
    simp only [SymVal.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hc'
    · exact ⟨.hole, snap, rfl⟩
    · obtain ⟨C, sn, hext⟩ := ih hc'
      exact ⟨.loanShr ℓ' C, sn, by simpa [SymValCtx.extract?] using hext⟩
  | borrowMut ℓ' _ ih =>
    obtain ⟨C, sn, hext⟩ := ih (by simpa [SymVal.containsLoanShr] using hc)
    exact ⟨.borrowMut ℓ' C, sn, by simpa [SymValCtx.extract?] using hext⟩
  | box _ ih =>
    obtain ⟨C, sn, hext⟩ := ih (by simpa [SymVal.containsLoanShr] using hc)
    exact ⟨.box C, sn, by simpa [SymValCtx.extract?] using hext⟩
  | tuple fs ih =>
    rw [SymVal.containsLoanShr, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    obtain ⟨C, sn, hext⟩ := ih f hf hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.tuple pre C post, sn, by simp [SymValCtx.extract?, hext]⟩
  | variant tid vid d fs ih =>
    rw [SymVal.containsLoanShr, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    obtain ⟨C, sn, hext⟩ := ih f hf hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.variant tid vid d pre C post, sn, by simp [SymValCtx.extract?, hext]⟩
  | array et fs ih =>
    rw [SymVal.containsLoanShr, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    obtain ⟨C, sn, hext⟩ := ih f hf hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.array et pre C post, sn, by simp [SymValCtx.extract?, hext]⟩
  | slice et fs ih =>
    rw [SymVal.containsLoanShr, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    obtain ⟨C, sn, hext⟩ := ih f hf hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.slice et pre C post, sn, by simp [SymValCtx.extract?, hext]⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
  | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp [SymVal.containsLoanShr] at hc

theorem rb_exists_ctx_extract?_loanMut_of_containsLoanMut {ℓ : LLBC.Loan} :
    ∀ v : SymVal, v.containsLoanMut ℓ = true →
      ∃ (C : SymValCtx) (ty : SymTy), C.extract? v = some (.loanMut ℓ ty) := by
  intro v hc
  induction v using SymVal.ind with
  | loanMut ℓ' ty =>
    simp only [SymVal.containsLoanMut, beq_iff_eq] at hc; subst hc; exact ⟨.hole, ty, rfl⟩
  | loanShr ℓ' _ ih =>
    obtain ⟨C, ty, hext⟩ := ih (by simpa [SymVal.containsLoanMut] using hc)
    exact ⟨.loanShr ℓ' C, ty, by simpa [SymValCtx.extract?] using hext⟩
  | borrowMut ℓ' _ ih =>
    obtain ⟨C, ty, hext⟩ := ih (by simpa [SymVal.containsLoanMut] using hc)
    exact ⟨.borrowMut ℓ' C, ty, by simpa [SymValCtx.extract?] using hext⟩
  | box _ ih =>
    obtain ⟨C, ty, hext⟩ := ih (by simpa [SymVal.containsLoanMut] using hc)
    exact ⟨.box C, ty, by simpa [SymValCtx.extract?] using hext⟩
  | tuple fs ih =>
    rw [SymVal.containsLoanMut, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    obtain ⟨C, ty, hext⟩ := ih f hf hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.tuple pre C post, ty, by simp [SymValCtx.extract?, hext]⟩
  | variant tid vid d fs ih =>
    rw [SymVal.containsLoanMut, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    obtain ⟨C, ty, hext⟩ := ih f hf hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.variant tid vid d pre C post, ty, by simp [SymValCtx.extract?, hext]⟩
  | array et fs ih =>
    rw [SymVal.containsLoanMut, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    obtain ⟨C, ty, hext⟩ := ih f hf hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.array et pre C post, ty, by simp [SymValCtx.extract?, hext]⟩
  | slice et fs ih =>
    rw [SymVal.containsLoanMut, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    obtain ⟨C, ty, hext⟩ := ih f hf hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.slice et pre C post, ty, by simp [SymValCtx.extract?, hext]⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
  | bot _ | borrowShr _ _ | borrowRes _ _
  | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp [SymVal.containsLoanMut] at hc

private theorem rb_symHole_write?_hosted_loanShr_sub {Ω Ω₁ : SymState} {h₀ : SymHole}
    {v_old w : SymVal} (hr : h₀.read? Ω = some v_old) (hw : h₀.write? Ω w = some Ω₁)
    (hw_nol : ∀ ℓ, w.containsLoanShr ℓ = false) :
    ∀ ℓ, SymHoleHostedLoanShr Ω₁ ℓ → SymHoleHostedLoanShr Ω ℓ := by
  intro ℓ ⟨h₁, snap, hr₁⟩
  rcases rb_symHole_write?_dest hr hw with
    ⟨x, v_root, _, hx, rfl, rfl⟩ | ⟨u, v_root, _, hu, rfl, rfl⟩
  · cases h₁ with
    | localHole y C₁ =>
      by_cases hyx : y = x
      · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr₁
        rw [SymValCtx.extract?_eq_some_iff] at hr₁
        have hm := (mem_shrLoansInVal_plug h₀.ctx w ℓ).mp (by
          rw [hr₁]; exact (mem_shrLoansInVal_plug C₁ (.loanShr ℓ snap) ℓ).mpr
            (Or.inr (by simp [shrLoansInVal, collectInVal])))
        have hctx : ℓ ∈ shrLoansInCtx h₀.ctx := hm.elim id fun hm' => by
          rw [mem_shrLoansInVal_iff, hw_nol ℓ] at hm'; cases hm'
        have hc_old : (h₀.ctx.plug v_old).containsLoanShr ℓ = true :=
          (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug h₀.ctx v_old ℓ).mpr (Or.inl hctx))
        obtain ⟨C_old, sn_old, hext⟩ :=
          rb_exists_ctx_extract?_loanShr_of_containsLoanShr (h₀.ctx.plug v_old) hc_old
        exact ⟨.localHole y C_old, sn_old, by simp [SymHole.read?, hx, hext]⟩
      · exact ⟨.localHole y C₁, snap, by
          rwa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr₁⟩
    | anonHole u₁ C₁ => exact ⟨.anonHole u₁ C₁, snap, hr₁⟩
  · cases h₁ with
    | localHole y C₁ => exact ⟨.localHole y C₁, snap, hr₁⟩
    | anonHole u₁ C₁ =>
      by_cases huu : u₁ = u
      · subst huu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr₁
        rw [SymValCtx.extract?_eq_some_iff] at hr₁
        have hm := (mem_shrLoansInVal_plug h₀.ctx w ℓ).mp (by
          rw [hr₁]; exact (mem_shrLoansInVal_plug C₁ (.loanShr ℓ snap) ℓ).mpr
            (Or.inr (by simp [shrLoansInVal, collectInVal])))
        have hctx : ℓ ∈ shrLoansInCtx h₀.ctx := hm.elim id fun hm' => by
          rw [mem_shrLoansInVal_iff, hw_nol ℓ] at hm'; cases hm'
        have hc_old : (h₀.ctx.plug v_old).containsLoanShr ℓ = true :=
          (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug h₀.ctx v_old ℓ).mpr (Or.inl hctx))
        obtain ⟨C_old, sn_old, hext⟩ :=
          rb_exists_ctx_extract?_loanShr_of_containsLoanShr (h₀.ctx.plug v_old) hc_old
        exact ⟨.anonHole u₁ C_old, sn_old, by simp [SymHole.read?, hu, hext]⟩
      · exact ⟨.anonHole u₁ C₁, snap, by
          rwa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hr₁⟩

private theorem rb_symHole_write?_hosted_loanMut_sub {Ω Ω₁ : SymState} {h₀ : SymHole}
    {v_old w : SymVal} (hr : h₀.read? Ω = some v_old) (hw : h₀.write? Ω w = some Ω₁)
    (hw_nom : ∀ ℓ, w.containsLoanMut ℓ = false) :
    ∀ ℓ, SymHoleHostedLoanMut Ω₁ ℓ → SymHoleHostedLoanMut Ω ℓ := by
  intro ℓ ⟨h₁, ty, hr₁⟩
  rcases rb_symHole_write?_dest hr hw with
    ⟨x, v_root, _, hx, rfl, rfl⟩ | ⟨u, v_root, _, hu, rfl, rfl⟩
  · cases h₁ with
    | localHole y C₁ =>
      by_cases hyx : y = x
      · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr₁
        rw [SymValCtx.extract?_eq_some_iff] at hr₁
        have hm := (mem_mutLoansInVal_plug h₀.ctx w ℓ).mp (by
          rw [hr₁]; exact (mem_mutLoansInVal_plug C₁ (.loanMut ℓ ty) ℓ).mpr
            (Or.inr (by simp [mutLoansInVal, collectInVal])))
        have hctx : ℓ ∈ mutLoansInCtx h₀.ctx := hm.elim id fun hm' => by
          rw [mem_mutLoansInVal_iff, hw_nom ℓ] at hm'; cases hm'
        have hc_old : (h₀.ctx.plug v_old).containsLoanMut ℓ = true :=
          (mem_mutLoansInVal_iff ℓ _).mp ((mem_mutLoansInVal_plug h₀.ctx v_old ℓ).mpr (Or.inl hctx))
        obtain ⟨C_old, ty_old, hext⟩ :=
          rb_exists_ctx_extract?_loanMut_of_containsLoanMut (h₀.ctx.plug v_old) hc_old
        exact ⟨.localHole y C_old, ty_old, by simp [SymHole.read?, hx, hext]⟩
      · exact ⟨.localHole y C₁, ty, by
          rwa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr₁⟩
    | anonHole u₁ C₁ => exact ⟨.anonHole u₁ C₁, ty, hr₁⟩
  · cases h₁ with
    | localHole y C₁ => exact ⟨.localHole y C₁, ty, hr₁⟩
    | anonHole u₁ C₁ =>
      by_cases huu : u₁ = u
      · subst huu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr₁
        rw [SymValCtx.extract?_eq_some_iff] at hr₁
        have hm := (mem_mutLoansInVal_plug h₀.ctx w ℓ).mp (by
          rw [hr₁]; exact (mem_mutLoansInVal_plug C₁ (.loanMut ℓ ty) ℓ).mpr
            (Or.inr (by simp [mutLoansInVal, collectInVal])))
        have hctx : ℓ ∈ mutLoansInCtx h₀.ctx := hm.elim id fun hm' => by
          rw [mem_mutLoansInVal_iff, hw_nom ℓ] at hm'; cases hm'
        have hc_old : (h₀.ctx.plug v_old).containsLoanMut ℓ = true :=
          (mem_mutLoansInVal_iff ℓ _).mp ((mem_mutLoansInVal_plug h₀.ctx v_old ℓ).mpr (Or.inl hctx))
        obtain ⟨C_old, ty_old, hext⟩ :=
          rb_exists_ctx_extract?_loanMut_of_containsLoanMut (h₀.ctx.plug v_old) hc_old
        exact ⟨.anonHole u₁ C_old, ty_old, by simp [SymHole.read?, hu, hext]⟩
      · exact ⟨.anonHole u₁ C₁, ty, by
          rwa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hr₁⟩

/-! ### 1.2 Pure `activateResBor` & `endMutLoanLocalEnv` Helpers -/

private theorem rb_symStateContainsBorrowShr_iff_count_pos (Ω : SymState) (ℓ : LLBC.Loan) :
    SymStateContainsBorrowShr Ω ℓ ↔
      0 < (Ω.locals.toList.flatMap fun p => p.2.shrBorrows).count ℓ +
          (Ω.anons.toList.flatMap fun p => shrBorrowsInVal p.2).count ℓ +
          (Ω.abs.flatMap shrBorrowsInAbs).count ℓ := by
  constructor
  · rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hm⟩)
    · have hmem_v : ℓ ∈ shrBorrowsInVal v := by
        clear hx
        induction hv with
        | borrowShr => simp [shrBorrowsInVal, collectInVal]
        | box _ ih => simp [shrBorrowsInVal, collectInVal]; exact ih
        | borrowMut _ ih => simp [shrBorrowsInVal, collectInVal]; exact ih
        | loanShr _ ih => simp [shrBorrowsInVal, collectInVal]; exact ih
        | tuple hmem _ ih | variant hmem _ ih | array hmem _ ih | slice hmem _ ih =>
          simp only [shrBorrowsInVal, collectInVal_tuple, collectInVal_variant,
            collectInVal_array, collectInVal_slice, List.mem_flatMap]
          exact ⟨_, hmem, ih⟩
      have hm_loc := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx
      have hpos : 0 < (Ω.locals.toList.flatMap fun p => p.2.shrBorrows).count ℓ :=
        List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨(x, .live v), hm_loc, hmem_v⟩)
      omega
    · have hmem_v : ℓ ∈ shrBorrowsInVal v := by
        clear hu
        induction hv with
        | borrowShr => simp [shrBorrowsInVal, collectInVal]
        | box _ ih => simp [shrBorrowsInVal, collectInVal]; exact ih
        | borrowMut _ ih => simp [shrBorrowsInVal, collectInVal]; exact ih
        | loanShr _ ih => simp [shrBorrowsInVal, collectInVal]; exact ih
        | tuple hmem _ ih | variant hmem _ ih | array hmem _ ih | slice hmem _ ih =>
          simp only [shrBorrowsInVal, collectInVal_tuple, collectInVal_variant,
            collectInVal_array, collectInVal_slice, List.mem_flatMap]
          exact ⟨_, hmem, ih⟩
      have hm_an := (Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu
      have hpos : 0 < (Ω.anons.toList.flatMap fun p => shrBorrowsInVal p.2).count ℓ :=
        List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨(u, v), hm_an, hmem_v⟩)
      omega
    · have hmem_e : ℓ ∈ shrBorrowsInAbsEntry e := by
        have hleaf : ∀ {w : SymVal}, symValContainsBorrowShrLeaf ℓ w → ℓ ∈ shrBorrowsInVal w := by
          intro w hw; induction hw with
          | borrowShr => simp [shrBorrowsInVal, collectInVal]
          | box _ ih => simpa [shrBorrowsInVal, collectInVal_box] using ih
          | borrowMut _ ih => simpa [shrBorrowsInVal, collectInVal_borrowMut] using ih
          | loanShr _ ih => simpa [shrBorrowsInVal, collectInVal_loanShr] using ih
          | tuple hmem _ ih | variant hmem _ ih | array hmem _ ih | slice hmem _ ih =>
            simp only [shrBorrowsInVal, collectInVal_tuple, collectInVal_variant,
              collectInVal_array, collectInVal_slice, List.mem_flatMap]
            exact ⟨_, hmem, ih⟩
        cases e with
        | borrowShr ℓ' _ =>
          dsimp only at hm; subst hm; simp [shrBorrowsInAbsEntry]
        | borrowMut _ v | loanShr _ v =>
          exact hleaf hm
        | _ => exact False.elim hm
      have hpos : 0 < (Ω.abs.flatMap shrBorrowsInAbs).count ℓ :=
        List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨A, hA, List.mem_flatMap.mpr ⟨e, he, hmem_e⟩⟩)
      omega
  · intro hpos
    have hmem_of_val : ∀ {w : SymVal}, ℓ ∈ shrBorrowsInVal w → symValContainsBorrowShrLeaf ℓ w := by
      intro w hw; induction w using SymVal.ind with
      | borrowShr ℓ' _ =>
        simp only [shrBorrowsInVal, collectInVal, List.mem_singleton] at hw; subst hw; exact .borrowShr
      | box inner ih => exact .box (ih (by simpa [shrBorrowsInVal, collectInVal_box] using hw))
      | borrowMut _ inner ih => exact .borrowMut (ih (by simpa [shrBorrowsInVal, collectInVal_borrowMut] using hw))
      | loanShr _ snap ih => exact .loanShr (ih (by simpa [shrBorrowsInVal, collectInVal_loanShr] using hw))
      | tuple fs ih =>
        simp only [shrBorrowsInVal, collectInVal_tuple, List.mem_flatMap] at hw
        rcases hw with ⟨f, hf, hmf⟩; exact .tuple hf (ih f hf hmf)
      | variant _ _ _ fs ih =>
        simp only [shrBorrowsInVal, collectInVal_variant, List.mem_flatMap] at hw
        rcases hw with ⟨f, hf, hmf⟩; exact .variant hf (ih f hf hmf)
      | array _ fs ih =>
        simp only [shrBorrowsInVal, collectInVal_array, List.mem_flatMap] at hw
        rcases hw with ⟨f, hf, hmf⟩; exact .array hf (ih f hf hmf)
      | slice _ fs ih =>
        simp only [shrBorrowsInVal, collectInVal_slice, List.mem_flatMap] at hw
        rcases hw with ⟨f, hf, hmf⟩; exact .slice hf (ih f hf hmf)
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
      | loanMut _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
        simp [shrBorrowsInVal, collectInVal] at hw
    by_cases h1 : 0 < (Ω.locals.toList.flatMap fun p => p.2.shrBorrows).count ℓ
    · obtain ⟨⟨x, s⟩, hm, hs⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h1)
      cases s with
      | dead _ => simp [LocalSlot.shrBorrows] at hs
      | live v => exact Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm, hmem_of_val hs⟩
    · by_cases h2 : 0 < (Ω.anons.toList.flatMap fun p => shrBorrowsInVal p.2).count ℓ
      · obtain ⟨⟨u, v⟩, hm, hv⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h2)
        exact Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm, hmem_of_val hv⟩)
      · have h3 : 0 < (Ω.abs.flatMap shrBorrowsInAbs).count ℓ := by omega
        obtain ⟨A, hA, ha⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h3)
        obtain ⟨e, he, hme⟩ := List.mem_flatMap.mp ha
        refine Or.inr (Or.inr ⟨A, hA, e, he, ?_⟩)
        cases e with
        | borrowShr ℓ' _ =>
          simp only [shrBorrowsInAbsEntry, List.mem_singleton] at hme
          exact hme
        | borrowMut _ v | loanShr _ v => exact hmem_of_val hme
        | _ => simp [shrBorrowsInAbsEntry] at hme

private theorem rb_locals_shr_res_split (xs : List (LocalId × LocalSlot)) (ℓ : LLBC.Loan) :
    (xs.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ =
    (xs.flatMap (fun p => p.2.shrBorrows)).count ℓ +
    (xs.flatMap (fun p => p.2.resBorrows)).count ℓ := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.count_append] at *; omega

private theorem rb_anons_shr_res_split (xs : List (LLBC.Unnamed × SymVal)) (ℓ : LLBC.Loan) :
    (xs.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ =
    (xs.flatMap (fun p => shrBorrowsInVal p.2)).count ℓ +
    (xs.flatMap (fun p => resBorrowsInVal p.2)).count ℓ := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.count_append] at *; omega

private theorem rb_abs_shr_res_split (As : List RegionAbs) (ℓ : LLBC.Loan) :
    (As.flatMap (fun A => shrBorrowsInAbs A ++ resBorrowsInAbs A)).count ℓ =
    (As.flatMap shrBorrowsInAbs).count ℓ + (As.flatMap resBorrowsInAbs).count ℓ := by
  induction As with
  | nil => simp
  | cons A As ih => simp only [List.flatMap_cons, List.count_append] at *; omega

/-- Pure facts deduced from `ReorgOneWithEnv.activateResBor` + `PartialStateWF`,
    generalized to `(ty_bor ty_loan : SymTy) (v v_bor : SymVal)` supporting array-to-slice
    two-phase activation (`[P1-Bor-2]`):
    - `¬ SymStateContainsBorrowShr Ω ℓ`,
    - `¬ Ω₁.containsBorrowShrRes ℓ` (meaning `h_bor` is the unique `.borrowRes ℓ` in `Ω`),
    - `¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsBorrowShrRes ℓ`,
    - `SymHoleHostedLoanMut Ω' ℓ`. -/
theorem activateResBor_pure_props {krate : Crate} {Ω Ω₁ Ω₂ Ω₃ Ω' : SymState}
    {h_loan h_bor : SymHole} {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
    (_hwf : PartialStateWF krate Ω)
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
    (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
    (_hnotInShrLoan : h_loan.insideLoanShr = false)
    (_hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hvalid : v.canEndMutBor = true)
    (hactCompat : (ty_loan = ty_bor ∧ v_bor = v) ∨
      (∃ elemTy elemTy' elemTy₀ es, ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
        v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧ elemTy'.eqUpToRegions elemTy = true))
    (hclear₁ : h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁)
    (hclear₂ : h_loan.write? Ω₁ v = some Ω₂)
    (hfresh : Ω₂.LoanFresh ℓ)
    (hupd₁ : h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃)
    (hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω') :
    (¬ SymStateContainsBorrowShr Ω ℓ) ∧
    (¬ Ω₁.containsBorrowShrRes ℓ) ∧
    (¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsBorrowShrRes ℓ) ∧
    SymHoleHostedLoanMut Ω' ℓ := by
  have hnoRes : v.hasResBorrow = false := SymVal.canEndMutBor_imp_hasResBorrow_false v hvalid
  have hr_v := SymVal.hasResBorrow_false_imp v hnoRes
  have hsb_vbor_eq : shrBorrowsInVal v_bor = shrBorrowsInVal v := by
    rcases hactCompat with ⟨_, rfl⟩ | ⟨_, _, _, es, _, _, rfl, rfl, _⟩
    · rfl
    · simp [shrBorrowsInVal, collectInVal_slice, collectInVal_array]
  have hrb_vbor_eq : resBorrowsInVal v_bor = resBorrowsInVal v := by
    rcases hactCompat with ⟨_, rfl⟩ | ⟨_, _, _, es, _, _, rfl, rfl, _⟩
    · rfl
    · simp [resBorrowsInVal, collectInVal_slice, collectInVal_array]
  have hsl_vbor_eq : shrLoansInVal v_bor = shrLoansInVal v := by
    rcases hactCompat with ⟨_, rfl⟩ | ⟨_, _, _, es, _, _, rfl, rfl, _⟩
    · rfl
    · simp [shrLoansInVal, collectInVal_slice, collectInVal_array]
  have hnoRes_bor : v_bor.hasResBorrow = false := by
    rcases hactCompat with ⟨_, rfl⟩ | ⟨_, _, _, es, _, _, rfl, rfl, _⟩
    · exact hnoRes
    · simpa [SymVal.hasResBorrow] using hnoRes
  have hr_vbor : resBorrowsInVal v_bor = [] := hrb_vbor_eq.trans hr_v
  have hloan₁ := SymHole.read?_loanShr_write?_borrowRes hloan hbor hnoRes hclear₁ hclear₂
  have hnot_srb2 : ¬ Ω₂.containsBorrowShrRes ℓ := fun hc =>
    hfresh (SymState.containsLoan_of_containsBorrowShrRes hc)
  have hz_srb2 : Ω₂.allShrResBorrows.count ℓ = 0 :=
    List.count_eq_zero.mpr (mt (mem_allShrResBorrows_iff_containsBorrowShrRes Ω₂ ℓ).mp hnot_srb2)
  have hcount_srb2 := count_allShrResBorrows_eq Ω₂ ℓ
  have hbal_sb1 := cntWrite?_hole_count_bal hbor hclear₁ LocalSlot.shrBorrows shrBorrowsInVal ℓ
    (fun _ => rfl) (fun C w => by
      have h1 := count_shrBorrowsInVal_plug C w ℓ
      have h2 := count_shrBorrowsInVal_plug C (.borrowRes ℓ ty_bor) ℓ; omega)
  have hbal_sb2 := cntWrite?_hole_count_bal hloan₁ hclear₂ LocalSlot.shrBorrows shrBorrowsInVal ℓ
    (fun _ => rfl) (fun C w => by
      have h1 := count_shrBorrowsInVal_plug C w ℓ
      have h2 := count_shrBorrowsInVal_plug C (.loanShr ℓ v) ℓ; omega)
  have habs₁ : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hclear₁
  have habs₂ : Ω₂.abs = Ω₁.abs := SymHole.write?_abs_eq hclear₂
  have hsb_bot : shrBorrowsInVal (.bot (.ref .erased ty_bor .Mut)) = [] := by simp [shrBorrowsInVal, collectInVal]
  have hsb_br : shrBorrowsInVal (.borrowRes ℓ ty_bor) = [] := by simp [shrBorrowsInVal, collectInVal]
  have hsb_ls : shrBorrowsInVal (.loanShr ℓ v) = shrBorrowsInVal v := by simp [shrBorrowsInVal, collectInVal_loanShr]
  have hnoShr : ¬ SymStateContainsBorrowShr Ω ℓ := by
    rw [rb_symStateContainsBorrowShr_iff_count_pos]
    rw [hsb_bot, hsb_br] at hbal_sb1
    rw [hsb_ls] at hbal_sb2
    rw [hz_srb2, rb_locals_shr_res_split, rb_anons_shr_res_split, rb_abs_shr_res_split, habs₂, habs₁] at hcount_srb2
    omega
  have hbal_rb1 := cntWrite?_hole_count_bal hbor hclear₁ LocalSlot.resBorrows resBorrowsInVal ℓ
    (fun _ => rfl) (fun C w => by
      have h1 := count_resBorrowsInVal_plug C w ℓ
      have h2 := count_resBorrowsInVal_plug C (.borrowRes ℓ ty_bor) ℓ; omega)
  have hbal_rb2 := cntWrite?_hole_count_bal hloan₁ hclear₂ LocalSlot.resBorrows resBorrowsInVal ℓ
    (fun _ => rfl) (fun C w => by
      have h1 := count_resBorrowsInVal_plug C w ℓ
      have h2 := count_resBorrowsInVal_plug C (.loanShr ℓ v) ℓ; omega)
  have hrb_bot : resBorrowsInVal (.bot (.ref .erased ty_bor .Mut)) = [] := by simp [resBorrowsInVal, collectInVal]
  have hrb_br : (resBorrowsInVal (.borrowRes ℓ ty_bor)).count ℓ = 1 := by simp [resBorrowsInVal, collectInVal]
  have hrb_ls : resBorrowsInVal (.loanShr ℓ v) = [] := by simp [resBorrowsInVal, collectInVal_loanShr, hr_v]
  have hnoRes₁ : ¬ Ω₁.containsBorrowShrRes ℓ := by
    intro hc
    have hpos := List.count_pos_iff.mpr ((mem_allShrResBorrows_iff_containsBorrowShrRes Ω₁ ℓ).mpr hc)
    have h1 := count_allShrResBorrows_eq Ω₁ ℓ
    rw [rb_locals_shr_res_split, rb_anons_shr_res_split, rb_abs_shr_res_split, habs₁] at h1
    rw [hz_srb2, rb_locals_shr_res_split, rb_anons_shr_res_split, rb_abs_shr_res_split, habs₂, habs₁] at hcount_srb2
    rw [hrb_ls, hr_v] at hbal_rb2
    rw [hsb_ls] at hbal_sb2
    omega
  have hsb_v_zero : (shrBorrowsInVal v).count ℓ = 0 := by
    rw [rb_symStateContainsBorrowShr_iff_count_pos] at hnoShr
    have hsb_zero_all : (Ω.locals.toList.flatMap fun p => p.2.shrBorrows).count ℓ +
        (Ω.anons.toList.flatMap fun p => shrBorrowsInVal p.2).count ℓ = 0 := by omega
    cases h_loan with
    | localHole x C =>
      simp only [SymHole.read?] at hloan
      cases hx : Ω.getLocal? x <;> simp [hx] at hloan
      rename_i sl; cases sl <;> simp at hloan; rename_i v_r
      rw [SymValCtx.extract?_eq_some_iff] at hloan
      have hsub := count_shrBorrowsInVal_plug C (.loanShr ℓ v) ℓ
      have hmem := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v_r)).mp hx
      have hle : (LocalSlot.live v_r).shrBorrows.count ℓ ≤ (Ω.locals.toList.flatMap fun p => p.2.shrBorrows).count ℓ :=
        List.Sublist.count_le ℓ (by
          obtain ⟨a, b, hab⟩ := List.append_of_mem hmem
          rw [hab, List.flatMap_append, List.flatMap_cons]
          exact List.sublist_append_of_sublist_right (List.sublist_append_left _ _))
      dsimp only [LocalSlot.shrBorrows] at hle hsb_zero_all
      rw [← hloan, hsb_ls] at hsub; omega
    | anonHole u C =>
      simp only [SymHole.read?] at hloan
      cases hu : Ω.getAnon? u <;> simp [hu] at hloan; rename_i v_r
      rw [SymValCtx.extract?_eq_some_iff] at hloan
      have hsub := count_shrBorrowsInVal_plug C (.loanShr ℓ v) ℓ
      have hmem := (Ω.getAnon?_eq_some_iff_mem_toList u v_r).mp hu
      have hle : (shrBorrowsInVal v_r).count ℓ ≤ (Ω.anons.toList.flatMap fun p => shrBorrowsInVal p.2).count ℓ :=
        List.Sublist.count_le ℓ (by
          obtain ⟨a, b, hab⟩ := List.append_of_mem hmem
          rw [hab, List.flatMap_append, List.flatMap_cons]
          exact List.sublist_append_of_sublist_right (List.sublist_append_left _ _))
      rw [← hloan, hsb_ls] at hsub; omega
  have hcount_srbΩ_one : Ω.allShrResBorrows.count ℓ = 1 := by
    have h0 := count_allShrResBorrows_eq Ω ℓ
    have h1 := count_allShrResBorrows_eq Ω₁ ℓ
    have hz1 : Ω₁.allShrResBorrows.count ℓ = 0 :=
      List.count_eq_zero.mpr (mt (mem_allShrResBorrows_iff_containsBorrowShrRes Ω₁ ℓ).mp hnoRes₁)
    rw [rb_locals_shr_res_split, rb_anons_shr_res_split, rb_abs_shr_res_split] at h0 h1
    rw [hsb_bot, hsb_br] at hbal_sb1
    rw [hrb_bot, hrb_br] at hbal_rb1
    simp only [List.count_nil] at hbal_sb1 hbal_rb1
    rw [hz1, habs₁] at h1
    omega
  have hhost' : SymHoleHostedLoanMut Ω' ℓ := ⟨h_loan, ty_loan, SymHole.read?_write?_same hupd₂⟩
  have hloan₃ := SymHole.read?_loanShr_write?_borrowRes hloan hbor hnoRes hupd₁ hupd₂
  have hnot_sl2 : ¬ Ω₂.containsLoanShr ℓ := fun hc =>
    hfresh (SymState.containsLoan_of_containsLoanShr hc)
  have hz_sl2 : Ω₂.allShrLoans.count ℓ = 0 :=
    List.count_eq_zero.mpr (mt (mem_allShrLoans_iff_containsLoanShr Ω₂ ℓ).mp hnot_sl2)
  have hbal_sl_c1 := cntWrite?_hole_count_bal hbor hclear₁ LocalSlot.shrLoans shrLoansInVal ℓ
    (fun _ => rfl) (fun C w => by
      have h1 := count_shrLoansInVal_plug C w ℓ
      have h2 := count_shrLoansInVal_plug C (.borrowRes ℓ ty_bor) ℓ; omega)
  have hbal_sl_c2 := cntWrite?_hole_count_bal hloan₁ hclear₂ LocalSlot.shrLoans shrLoansInVal ℓ
    (fun _ => rfl) (fun C w => by
      have h1 := count_shrLoansInVal_plug C w ℓ
      have h2 := count_shrLoansInVal_plug C (.loanShr ℓ v) ℓ; omega)
  have hbal_sl_u1 := cntWrite?_hole_count_bal hbor hupd₁ LocalSlot.shrLoans shrLoansInVal ℓ
    (fun _ => rfl) (fun C w => by
      have h1 := count_shrLoansInVal_plug C w ℓ
      have h2 := count_shrLoansInVal_plug C (.borrowRes ℓ ty_bor) ℓ; omega)
  have hbal_sl_u2 := cntWrite?_hole_count_bal hloan₃ hupd₂ LocalSlot.shrLoans shrLoansInVal ℓ
    (fun _ => rfl) (fun C w => by
      have h1 := count_shrLoansInVal_plug C w ℓ
      have h2 := count_shrLoansInVal_plug C (.loanShr ℓ v) ℓ; omega)
  have hsl_bot : shrLoansInVal (.bot (.ref .erased ty_bor .Mut)) = [] := by simp [shrLoansInVal, collectInVal]
  have hsl_br : shrLoansInVal (.borrowRes ℓ ty_bor) = [] := by simp [shrLoansInVal, collectInVal]
  have hsl_bm : shrLoansInVal (.borrowMut ℓ v_bor) = shrLoansInVal v := by
    simp [shrLoansInVal, collectInVal_borrowMut, hsl_vbor_eq]
  have hsl_lm : shrLoansInVal (.loanMut ℓ ty_loan) = [] := by simp [shrLoansInVal, collectInVal]
  have hsl_ls : (shrLoansInVal (.loanShr ℓ v)).count ℓ = 1 + (shrLoansInVal v).count ℓ := by
    simp [shrLoansInVal, collectInVal]; omega
  have hnoLS' : ¬ Ω'.containsLoanShr ℓ := by
    intro hc
    have hpos := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω' ℓ).mpr hc)
    have hc0 := count_allShrLoans_eq Ω ℓ
    have hc1 := count_allShrLoans_eq Ω₁ ℓ
    have hc2 := count_allShrLoans_eq Ω₂ ℓ
    have hc3 := count_allShrLoans_eq Ω₃ ℓ
    have hc' := count_allShrLoans_eq Ω' ℓ
    have hst1 : Ω₁.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hclear₁
    have hst2 : Ω₂.staticLoans = Ω₁.staticLoans := SymHole.write?_staticLoans_eq hclear₂
    have hst3 : Ω₃.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hupd₁
    have hst' : Ω'.staticLoans = Ω₃.staticLoans := SymHole.write?_staticLoans_eq hupd₂
    have habs3 : Ω₃.abs = Ω.abs := SymHole.write?_abs_eq hupd₁
    have habs' : Ω'.abs = Ω₃.abs := SymHole.write?_abs_eq hupd₂
    rw [hsl_bot, hsl_br] at hbal_sl_c1
    rw [hsl_ls] at hbal_sl_c2 hbal_sl_u2
    rw [hsl_bm, hsl_br] at hbal_sl_u1
    rw [hsl_lm] at hbal_sl_u2
    rw [hz_sl2, hst2, hst1, habs₂, habs₁] at hc2
    rw [hst1, habs₁] at hc1
    rw [hst3, habs3] at hc3
    rw [hst', hst3, habs', habs3] at hc'
    omega
  have hbal_upd1 := cntWrite?_hole_count_bal hbor hupd₁
    (fun s => s.shrBorrows ++ s.resBorrows) (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ
    (fun _ => rfl) (fun C w => by
      have h1 := count_shrBorrowsInVal_plug C w ℓ; have h2 := count_resBorrowsInVal_plug C w ℓ
      have h3 := count_shrBorrowsInVal_plug C (.borrowRes ℓ ty_bor) ℓ
      have h4 := count_resBorrowsInVal_plug C (.borrowRes ℓ ty_bor) ℓ
      simp only [List.count_append] at *; omega)
  have hz_bm : (shrBorrowsInVal (.borrowMut ℓ v_bor) ++ resBorrowsInVal (.borrowMut ℓ v_bor)).count ℓ = 0 := by
    simp [shrBorrowsInVal, resBorrowsInVal, collectInVal_borrowMut, hr_vbor, hsb_vbor_eq, hsb_v_zero]
  have hone_br : (shrBorrowsInVal (.borrowRes ℓ ty_bor) ++ resBorrowsInVal (.borrowRes ℓ ty_bor)).count ℓ = 1 := by
    simp [shrBorrowsInVal, resBorrowsInVal, collectInVal]
  have hz_srb3 : Ω₃.allShrResBorrows.count ℓ = 0 := by
    have h0 := count_allShrResBorrows_eq Ω ℓ
    have h3 := count_allShrResBorrows_eq Ω₃ ℓ
    have habs3 : Ω₃.abs = Ω.abs := SymHole.write?_abs_eq hupd₁
    rw [hcount_srbΩ_one] at h0
    rw [hz_bm, hone_br] at hbal_upd1
    rw [habs3] at h3
    omega
  obtain ⟨v₀, hr₀⟩ := SymHole.read?_isSome_of_write? hupd₂
  have hbal_upd2 := cntWrite?_hole_count_bal hr₀ hupd₂
    (fun s => s.shrBorrows ++ s.resBorrows) (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ
    (fun _ => rfl) (fun C w => by
      have h1 := count_shrBorrowsInVal_plug C w ℓ; have h2 := count_resBorrowsInVal_plug C w ℓ
      have h3 := count_shrBorrowsInVal_plug C v₀ ℓ; have h4 := count_resBorrowsInVal_plug C v₀ ℓ
      simp only [List.count_append] at *; omega)
  have hz_lm : (shrBorrowsInVal (.loanMut ℓ ty_loan) ++ resBorrowsInVal (.loanMut ℓ ty_loan)).count ℓ = 0 := by
    simp [shrBorrowsInVal, resBorrowsInVal, collectInVal]
  have hnoSRB' : ¬ Ω'.containsBorrowShrRes ℓ := by
    intro hc
    have hpos := List.count_pos_iff.mpr ((mem_allShrResBorrows_iff_containsBorrowShrRes Ω' ℓ).mpr hc)
    have h3 := count_allShrResBorrows_eq Ω₃ ℓ
    have hp := count_allShrResBorrows_eq Ω' ℓ
    have habs' : Ω'.abs = Ω₃.abs := SymHole.write?_abs_eq hupd₂
    rw [hz_srb3] at h3
    rw [hz_lm] at hbal_upd2
    rw [habs'] at hp
    omega
  exact ⟨hnoShr, hnoRes₁, ⟨hnoLS', hnoSRB'⟩, hhost'⟩

/-- Pure evaluation of `endMutLoanLocalEnv` when `(ty, v_in)` is not an unsized `.slice → .array`
    coercion pair. -/
theorem endMutLoanLocalEnv_pure_of_ne {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (ty : SymTy) (v_in : SymVal) (env : SymExecEnv ctx)
    (hne : ∀ elemTy len σ elemTy', ty = .array elemTy len →
      v_in ≠ .sym σ (.slice elemTy') ∧ v_in ≠ .symB σ (.slice elemTy')) :
    endMutLoanLocalEnv ctx ty v_in env = pure env := by
  cases ty with
  | array elemTy len =>
    cases v_in with
    | sym σ t =>
      cases t with
      | slice elemTy' => exact absurd rfl (hne elemTy len σ elemTy' rfl).1
      | _ => rfl
    | symB σ t =>
      cases t with
      | slice elemTy' => exact absurd rfl (hne elemTy len σ elemTy' rfl).2
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- Pure evaluation of `endMutLoanLocalEnv` on `.array elemTy len` paired with `.sym σ (.slice elemTy')`
    or `.symB σ (.slice elemTy')` once `env.vals σ (.slice elemTy')`, erasure equality, and length match. -/
theorem endMutLoanLocalEnv_slice_eq {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (elemTy elemTy' : SymTy) (len : Nat) (σ : SymId)
    (env : SymExecEnv ctx) (a_sl : ctx.carrier (.slice elemTy'))
    (hget : env.vals σ (.slice elemTy') = some a_sl)
    (he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy)
    (hlen : (cast (ctx.carrier_slice elemTy') a_sl).length = len) :
    let xs : List (ctx.carrier elemTy') := cast (ctx.carrier_slice elemTy') a_sl
    let xs' : List (ctx.carrier elemTy) := cast (congrArg List (ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
    let a_arr' : ctx.carrier (.array elemTy' len) := cast (ctx.carrier_array elemTy' len).symm xs
    let a_arr : ctx.carrier (.array elemTy len) := cast (ctx.carrier_array elemTy len).symm xs'
    endMutLoanLocalEnv ctx (.array elemTy len) (.sym σ (.slice elemTy')) env =
      pure ((env.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr) ∧
    endMutLoanLocalEnv ctx (.array elemTy len) (.symB σ (.slice elemTy')) env =
      pure ((env.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr) := by
  dsimp only [endMutLoanLocalEnv]
  rw [hget]; dsimp only
  simp only [dite_cond_eq_true, ite_cond_eq_true, eq_true he, eq_true (beq_iff_eq.mpr hlen),
    eq_self_iff_true, and_self]

/-! ### 1.3 `ExtRootLoanMapInj` Preservation Helpers & Multi-Step Iris Frame Helper -/

theorem extRootLoanMapInj_endShrBorHole {ext : ExtSigEnv} {Ω Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {h_bor : SymHole} {v v_bot : SymVal}
    (hinj : ExtRootLoanMapInj ext Ω sglob L)
    (hlook : h_bor.read? Ω = some v)
    (hv : (∃ ℓ ty, v = .borrowShr ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Shared)) ∨
          (∃ ℓ ty, v = .borrowRes ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Mut)) ∨
          (∃ ty, v = .borrowFake ty ∧ v_bot = .bot (.ref .erased ty .Shared)))
    (hupd : h_bor.write? Ω v_bot = some Ω') :
    ExtRootLoanMapInj ext Ω' sglob L := by
  have hnol : ∀ ℓ, v_bot.containsLoanShr ℓ = false := by
    rcases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [SymVal.containsLoanShr]
  have hnom : ∀ ℓ, v_bot.containsLoanMut ℓ = false := by
    rcases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [SymVal.containsLoanMut]
  have hsh : ∀ ℓ, SymHoleHostedLoanShr Ω' ℓ → SymHoleHostedLoanShr Ω ℓ :=
    rb_symHole_write?_hosted_loanShr_sub hlook hupd hnol
  have hmu : ∀ ℓ, SymHoleHostedLoanMut Ω' ℓ → SymHoleHostedLoanMut Ω ℓ :=
    rb_symHole_write?_hosted_loanMut_sub hlook hupd hnom
  have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd
  have hstat : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hupd
  have hext_sub : ∀ ℓ, ExtMutInState ext Ω' ℓ → ExtMutInState ext Ω ℓ := fun ℓ ⟨hm, hb⟩ => by
    refine ⟨hm, ?_⟩
    rcases rb_symHole_write?_dest hlook hupd with
      ⟨x, v_root, _, hx, rfl, rfl⟩ | ⟨u, v_root, _, hu, rfl, rfl⟩
    · rcases hb with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩ | ⟨A, hA, ha⟩
      · by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          have hbot_n : v_bot.containsBorrowMut ℓ = false := by
            rcases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [SymVal.containsBorrowMut]
          have hctx : (h_bor.ctx.plug v).containsBorrowMut ℓ = true := by
            rw [← mem_mutBorrowsInVal_iff, mem_mutBorrowsInVal_plug]
            rcases (mem_mutBorrowsInVal_plug h_bor.ctx v_bot ℓ).mp ((mem_mutBorrowsInVal_iff ℓ _).mpr hvy) with h1 | h2
            · exact Or.inl h1
            · rw [mem_mutBorrowsInVal_iff, hbot_n] at h2; cases h2
          exact Or.inl ⟨y, _, hx, hctx⟩
        · exact Or.inl ⟨y, vy, by rwa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy, hvy⟩
      · exact Or.inr (Or.inl ⟨u', vu, hu', hvu⟩)
      · exact Or.inr (Or.inr ⟨A, habs ▸ hA, ha⟩)
    · rcases hb with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩ | ⟨A, hA, ha⟩
      · exact Or.inl ⟨y, vy, hy, hvy⟩
      · by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          have hbot_n : v_bot.containsBorrowMut ℓ = false := by
            rcases hv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [SymVal.containsBorrowMut]
          have hctx : (h_bor.ctx.plug v).containsBorrowMut ℓ = true := by
            rw [← mem_mutBorrowsInVal_iff, mem_mutBorrowsInVal_plug]
            rcases (mem_mutBorrowsInVal_plug h_bor.ctx v_bot ℓ).mp ((mem_mutBorrowsInVal_iff ℓ _).mpr hvu) with h1 | h2
            · exact Or.inl h1
            · rw [mem_mutBorrowsInVal_iff, hbot_n] at h2; cases h2
          exact Or.inr (Or.inl ⟨u', _, hu, hctx⟩)
        · exact Or.inr (Or.inl ⟨u', vu, by rwa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu', hvu⟩)
      · exact Or.inr (Or.inr ⟨A, habs ▸ hA, ha⟩)
  exact ExtRootLoanMapInj.mono hinj
    (fun _ _ _ h => by simpa [SymState.getStaticLoan?, hstat] using h)
    (fun ℓ hr => by
      rcases hr with h1 | ⟨e, he, hid, hs⟩ | h3 | h4
      · exact Or.inl (hsh ℓ h1)
      · exact Or.inr (Or.inl ⟨e, he, hid, by simpa [SymState.getStaticLoan?, hstat] using hs⟩)
      · exact Or.inr (Or.inr (Or.inl (hmu ℓ h3)))
      · exact Or.inr (Or.inr (Or.inr (hext_sub ℓ h4))))
    (fun ℓ hns => by
      rcases hns with h1 | h2 | h3
      · exact Or.inl (hsh ℓ h1)
      · exact Or.inr (Or.inl (hmu ℓ h2))
      · exact Or.inr (Or.inr (hext_sub ℓ h3)))
    hsh (fun ℓ ⟨A, hA, sn, hs⟩ => ⟨A, habs ▸ hA, sn, hs⟩)

theorem extRootLoanMapInj_activateResBor {ext : ExtSigEnv} {Ω Ω₃ Ω' : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {h_loan h_bor : SymHole} {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
    (hinj : ExtRootLoanMapInj ext Ω sglob L)
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
    (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
    (hvalid : v.canEndMutBor = true)
    (hactCompat : (ty_loan = ty_bor ∧ v_bor = v) ∨
      (∃ elemTy elemTy' elemTy₀ es, ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
        v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧ elemTy'.eqUpToRegions elemTy = true))
    (hupd₁ : h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃)
    (hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω') :
    ExtRootLoanMapInj ext Ω' sglob L := by
  have hl_v := (SymVal.hasLoans_false_iff v).mp (SymVal.canEndMutBor_imp_hasLoans_false v hvalid)
  have hl_vbor : mutLoansInVal v_bor = [] ∧ shrLoansInVal v_bor = [] := by
    rcases hactCompat with ⟨_, rfl⟩ | ⟨_, _, _, es, _, _, rfl, rfl, _⟩
    · exact hl_v
    · refine ⟨by simpa [mutLoansInVal, collectInVal_slice, collectInVal_array] using hl_v.1,
              by simpa [shrLoansInVal, collectInVal_slice, collectInVal_array] using hl_v.2⟩
  have hmb_vbor : ∀ ℓ', v_bor.containsBorrowMut ℓ' = true → v.containsBorrowMut ℓ' = true := fun ℓ' hc => by
    rcases hactCompat with ⟨_, rfl⟩ | ⟨_, _, _, es, _, _, rfl, rfl, _⟩
    · exact hc
    · rw [← mem_mutBorrowsInVal_iff] at hc ⊢
      simpa [mutBorrowsInVal, collectInVal_slice, collectInVal_array] using hc
  have hnol_bm : ∀ ℓ', (SymVal.borrowMut ℓ v_bor).containsLoanShr ℓ' = false := fun ℓ' =>
    Bool.eq_false_iff.mpr fun hc => by
      have hm := (mem_shrLoansInVal_iff ℓ' (.borrowMut ℓ v_bor)).mpr hc
      simp [shrLoansInVal, collectInVal_borrowMut, hl_vbor.2] at hm
  have hnom_bm : ∀ ℓ', (SymVal.borrowMut ℓ v_bor).containsLoanMut ℓ' = false := fun ℓ' =>
    Bool.eq_false_iff.mpr fun hc => by
      have hm := (mem_mutLoansInVal_iff ℓ' (.borrowMut ℓ v_bor)).mpr hc
      simp [mutLoansInVal, collectInVal_borrowMut, hl_vbor.1] at hm
  have hnol_lm : ∀ ℓ', (SymVal.loanMut ℓ ty_loan).containsLoanShr ℓ' = false := fun _ => by
    simp [SymVal.containsLoanShr]
  obtain ⟨v₀, hr₀⟩ := SymHole.read?_isSome_of_write? hupd₂
  have hsh : ∀ ℓ', SymHoleHostedLoanShr Ω' ℓ' → SymHoleHostedLoanShr Ω ℓ' := fun ℓ' h' =>
    rb_symHole_write?_hosted_loanShr_sub hbor hupd₁ hnol_bm ℓ'
      (rb_symHole_write?_hosted_loanShr_sub hr₀ hupd₂ hnol_lm ℓ' h')
  have hmu : ∀ ℓ', SymHoleHostedLoanMut Ω' ℓ' →
      SymHoleHostedLoanMut Ω ℓ' ∨ SymHoleHostedLoanShr Ω ℓ' := by
    intro ℓ' ⟨h₁, ty₁, hr₁⟩
    by_cases heq : ℓ' = ℓ
    · subst heq; exact Or.inr ⟨h_loan, v, hloan⟩
    · have hnom_lm : ∀ ℓ'', ℓ'' ≠ ℓ → (SymVal.loanMut ℓ ty_loan).containsLoanMut ℓ'' = false := fun ℓ'' hne => by
        simp [SymVal.containsLoanMut, hne]
      rcases rb_symHole_write?_dest hr₀ hupd₂ with
        ⟨x, _, _, hx, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
      · have hmu3 : SymHoleHostedLoanMut Ω₃ ℓ' := by
          cases h₁ with
          | localHole y C₁ =>
            by_cases hyx : y = x
            · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr₁
              rw [SymValCtx.extract?_eq_some_iff] at hr₁
              have hm := (mem_mutLoansInVal_plug h_loan.ctx (.loanMut ℓ ty_loan) ℓ').mp (by
                rw [hr₁]; exact (mem_mutLoansInVal_plug C₁ (.loanMut ℓ' ty₁) ℓ').mpr
                  (Or.inr (by simp [mutLoansInVal, collectInVal])))
              have hctx : ℓ' ∈ mutLoansInCtx h_loan.ctx := hm.elim id fun hm' => by
                rw [mem_mutLoansInVal_iff, hnom_lm ℓ' heq] at hm'; cases hm'
              have hc_old : (h_loan.ctx.plug v₀).containsLoanMut ℓ' = true :=
                (mem_mutLoansInVal_iff ℓ' _).mp ((mem_mutLoansInVal_plug h_loan.ctx v₀ ℓ').mpr (Or.inl hctx))
              obtain ⟨C_old, ty_old, hext⟩ :=
                rb_exists_ctx_extract?_loanMut_of_containsLoanMut (h_loan.ctx.plug v₀) hc_old
              exact ⟨.localHole y C_old, ty_old, by simp [SymHole.read?, hx, hext]⟩
            · exact ⟨.localHole y C₁, ty₁, by
                rwa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω₃ _ (Ne.symm hyx)] at hr₁⟩
          | anonHole u₁ C₁ => exact ⟨.anonHole u₁ C₁, ty₁, hr₁⟩
        exact Or.inl (rb_symHole_write?_hosted_loanMut_sub hbor hupd₁ hnom_bm ℓ' hmu3)
      · have hmu3 : SymHoleHostedLoanMut Ω₃ ℓ' := by
          cases h₁ with
          | localHole y C₁ => exact ⟨.localHole y C₁, ty₁, hr₁⟩
          | anonHole u₁ C₁ =>
            by_cases huu : u₁ = u
            · subst huu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr₁
              rw [SymValCtx.extract?_eq_some_iff] at hr₁
              have hm := (mem_mutLoansInVal_plug h_loan.ctx (.loanMut ℓ ty_loan) ℓ').mp (by
                rw [hr₁]; exact (mem_mutLoansInVal_plug C₁ (.loanMut ℓ' ty₁) ℓ').mpr
                  (Or.inr (by simp [mutLoansInVal, collectInVal])))
              have hctx : ℓ' ∈ mutLoansInCtx h_loan.ctx := hm.elim id fun hm' => by
                rw [mem_mutLoansInVal_iff, hnom_lm ℓ' heq] at hm'; cases hm'
              have hc_old : (h_loan.ctx.plug v₀).containsLoanMut ℓ' = true :=
                (mem_mutLoansInVal_iff ℓ' _).mp ((mem_mutLoansInVal_plug h_loan.ctx v₀ ℓ').mpr (Or.inl hctx))
              obtain ⟨C_old, ty_old, hext⟩ :=
                rb_exists_ctx_extract?_loanMut_of_containsLoanMut (h_loan.ctx.plug v₀) hc_old
              exact ⟨.anonHole u₁ C_old, ty_old, by simp [SymHole.read?, hu, hext]⟩
            · exact ⟨.anonHole u₁ C₁, ty₁, by
                rwa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω₃ _ (Ne.symm huu)] at hr₁⟩
        exact Or.inl (rb_symHole_write?_hosted_loanMut_sub hbor hupd₁ hnom_bm ℓ' hmu3)
  have habs : Ω'.abs = Ω.abs := (SymHole.write?_abs_eq hupd₂).trans (SymHole.write?_abs_eq hupd₁)
  have hstat : Ω'.staticLoans = Ω.staticLoans :=
    (SymHole.write?_staticLoans_eq hupd₂).trans (SymHole.write?_staticLoans_eq hupd₁)
  have hext_sub : ∀ ℓ', ExtMutInState ext Ω' ℓ' →
      ExtMutInState ext Ω ℓ' ∨ (ℓ' = ℓ ∧ SymHoleHostedLoanShr Ω ℓ) := fun ℓ' ⟨hm, hb⟩ => by
    by_cases heq : ℓ' = ℓ
    · subst heq; exact Or.inr ⟨rfl, ⟨h_loan, v, hloan⟩⟩
    · refine Or.inl ⟨hm, ?_⟩
      have hv_in_Ω : v.containsBorrowMut ℓ' = true → Ω.containsBorrowMut ℓ' := fun hcv => by
        have hcm : (SymVal.loanShr ℓ v).containsBorrowMut ℓ' = true := by
          simpa [SymVal.containsBorrowMut] using hcv
        have hm_mb : ℓ' ∈ mutBorrowsInVal (.loanShr ℓ v) := (mem_mutBorrowsInVal_iff ℓ' _).mpr hcm
        cases h_loan with
        | localHole x₀ C₀ =>
          simp only [SymHole.read?] at hloan
          cases hx₀ : Ω.getLocal? x₀ <;> simp [hx₀] at hloan
          rename_i sl; cases sl <;> simp at hloan; rename_i v_r
          rw [SymValCtx.extract?_eq_some_iff] at hloan
          exact Or.inl ⟨x₀, v_r, hx₀, (mem_mutBorrowsInVal_iff ℓ' v_r).mp (by
            rw [hloan, mem_mutBorrowsInVal_plug]; exact Or.inr hm_mb)⟩
        | anonHole u₀ C₀ =>
          simp only [SymHole.read?] at hloan
          cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hloan; rename_i v_r
          rw [SymValCtx.extract?_eq_some_iff] at hloan
          exact Or.inr (Or.inl ⟨u₀, v_r, hu₀, (mem_mutBorrowsInVal_iff ℓ' v_r).mp (by
            rw [hloan, mem_mutBorrowsInVal_plug]; exact Or.inr hm_mb)⟩)
      have hsub_step : ∀ {Ωa Ωb : SymState} {h₀ : SymHole} {v_o w : SymVal},
          h₀.read? Ωa = some v_o → h₀.write? Ωa w = some Ωb →
          (w.containsBorrowMut ℓ' = true → Ωa.containsBorrowMut ℓ') →
          Ωb.containsBorrowMut ℓ' → Ωa.containsBorrowMut ℓ' := fun {Ωa Ωb h₀ v_o w} hr hw hw_imp hb0 => by
        rcases rb_symHole_write?_dest hr hw with
          ⟨x, _, _, hx, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
        · rcases hb0 with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩ | ⟨A, hA, ha⟩
          · by_cases hyx : y = x
            · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
              rcases (mem_mutBorrowsInVal_plug h₀.ctx w ℓ').mp ((mem_mutBorrowsInVal_iff ℓ' _).mpr hvy) with h1 | h2
              · exact Or.inl ⟨y, _, hx, (mem_mutBorrowsInVal_iff ℓ' _).mp ((mem_mutBorrowsInVal_plug h₀.ctx v_o ℓ').mpr (Or.inl h1))⟩
              · exact hw_imp ((mem_mutBorrowsInVal_iff ℓ' w).mp h2)
            · exact Or.inl ⟨y, vy, by rwa [SymState.getLocal?_setLocal_ne Ωa _ (Ne.symm hyx)] at hy, hvy⟩
          · exact Or.inr (Or.inl ⟨u', vu, hu', hvu⟩)
          · exact Or.inr (Or.inr ⟨A, (SymHole.write?_abs_eq hw) ▸ hA, ha⟩)
        · rcases hb0 with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩ | ⟨A, hA, ha⟩
          · exact Or.inl ⟨y, vy, hy, hvy⟩
          · by_cases huu : u' = u
            · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
              rcases (mem_mutBorrowsInVal_plug h₀.ctx w ℓ').mp ((mem_mutBorrowsInVal_iff ℓ' _).mpr hvu) with h1 | h2
              · exact Or.inr (Or.inl ⟨u', _, hu, (mem_mutBorrowsInVal_iff ℓ' _).mp ((mem_mutBorrowsInVal_plug h₀.ctx v_o ℓ').mpr (Or.inl h1))⟩)
              · exact hw_imp ((mem_mutBorrowsInVal_iff ℓ' w).mp h2)
            · exact Or.inr (Or.inl ⟨u', vu, by rwa [SymState.getAnon?_setAnon_ne Ωa _ (Ne.symm huu)] at hu', hvu⟩)
          · exact Or.inr (Or.inr ⟨A, (SymHole.write?_abs_eq hw) ▸ hA, ha⟩)
      have hb3 : Ω₃.containsBorrowMut ℓ' := hsub_step hr₀ hupd₂ (fun hc => by simp [SymVal.containsBorrowMut] at hc) hb
      exact hsub_step hbor hupd₁ (fun hc => by
        simp only [SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with rfl | hcv
        · exact absurd rfl heq
        · exact hv_in_Ω (hmb_vbor ℓ' hcv)) hb3
  exact ExtRootLoanMapInj.mono hinj
    (fun _ _ _ h => by simpa [SymState.getStaticLoan?, hstat] using h)
    (fun ℓ' hr => by
      rcases hr with h1 | ⟨e, he, hid, hs⟩ | h3 | h4
      · exact Or.inl (hsh ℓ' h1)
      · exact Or.inr (Or.inl ⟨e, he, hid, by simpa [SymState.getStaticLoan?, hstat] using hs⟩)
      · rcases hmu ℓ' h3 with hm0 | hs0
        · exact Or.inr (Or.inr (Or.inl hm0))
        · exact Or.inl hs0
      · rcases hext_sub ℓ' h4 with he0 | ⟨rfl, hs0⟩
        · exact Or.inr (Or.inr (Or.inr he0))
        · exact Or.inl hs0)
    (fun ℓ' hns => by
      rcases hns with h1 | h2 | h3
      · exact Or.inl (hsh ℓ' h1)
      · rcases hmu ℓ' h2 with hm0 | hs0
        · exact Or.inr (Or.inl hm0)
        · exact Or.inl hs0
      · rcases hext_sub ℓ' h3 with he0 | ⟨rfl, hs0⟩
        · exact Or.inr (Or.inr he0)
        · exact Or.inl hs0)
    hsh (fun ℓ' ⟨A, hA, sn, hs⟩ => ⟨A, habs ▸ hA, sn, hs⟩)

/-- Every Layer-2 `HiInstCtx` lowers to a zero-step `InstCtx.ShareStepsZero` unconditionally
    (`HiTyRel.zeroShareSteps` + `HiTraitClauseSpec.assocSem_some`), so `unshareStepsApp = 0`
    and both `endShrLoan` and `activateResBor` execute as 0-step `LUpd1` updates (`[P1-RS-3]`). -/
theorem hiInstCtx_toInstCtx_shareStepsZero (hκ : HiInstCtx T GF Eff pc) :
    hκ.toInstCtx.ShareStepsZero := by
  refine ⟨fun i I hi v => ?_, fun c a I hi v => ?_⟩
  · simp only [HiInstCtx.toInstCtx, List.getElem?_map, Option.map_eq_some_iff] at hi
    rcases hi with ⟨H, _, rfl⟩
    exact H.zeroShareSteps v
  · simp only [HiInstCtx.toInstCtx, List.getElem?_map, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at hi
    rcases hi with ⟨s, ⟨tr, _, rfl⟩, hassoc⟩
    obtain ⟨H, _, rfl⟩ := tr.assocSem_some hassoc
    exact H.zeroShareSteps v

theorem unshareStepsApp_hiInstCtx_eq_zero (hκ : HiInstCtx T GF Eff pc)
    (t : TyApp) (v : LLBCVal) (aliasFuel : Nat := 64) :
    unshareStepsApp hκ.toInstCtx t v aliasFuel = 0 :=
  unshareStepsApp_eq_zero_of_shareStepsZero hκ.toInstCtx (hiInstCtx_toInstCtx_shareStepsZero hκ) t v aliasFuel

/-! ### 1.4 Modular Phase-2 `B3a` Integration Interface (`BorrowsB3aHooks`) -/

/-- Phase-2 modular `B3a` integration interface isolating companion hooks (`[P1-RSB-1..3]`,
    `[P1-12]`, `[P1.6]`, `[P1-RS-3]`):
    - Drops obsolete `absLoanShrFlat` (`AbsBorrowMutPlain` is false after `splitPendingMutBorrow`).
    - Generalizes `endShrLoanAbsHoleTransport` and `endMutLoanAbsTransport` to arbitrary
      `C : SymValCtx` with `C.insideLoanShr = false`.
    - Adds `endShrLoanNestedTransport` for `h_loan.insideLoanShr = true` (including enclosing
      `LocalShrLoanLedger` / `AbsShrLoanLedger` `e_b.snap` update).
    - Uses `hiInstCtx_toInstCtx_shareStepsZero` (`[P1-RS-3]`) so `endShrLoanSymHoleTransport`,
      `endShrLoanNestedTransport`, and `activateResBorTransport` are 0-step `LUpd1`.
    - Moves `CharonStateInterpBody ... wit extPin₁ -∗` outside `∃ a_*` and puts `∃ a_*, ⌜...⌝ ∗ ...`
      **inside** `LUpd1` (`[P1-12]`).
    - Threads 9-field `(extPin₁ extPin₂ : CharonExtPinHook T GF sc)`. -/
structure BorrowsB3aHooks {T : Type} [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) where
  /-- Full `OwnLocalHole_focus_acc` / `OwnValNoAddr_hole_acc` + `OwnAnonPolyVals` +
      `LocalShrSidecar.unshareApp` + `LocalShrLoanLedger` drop transport for `endShrLoan` on `.symHole h` (`LUpd1`, `[P1-RS-3]`). -/
  endShrLoanSymHoleTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h : SymHole) (ℓ : LLBC.Loan) (snap : SymVal)
      (hlook : h.read? Ω = some (.loanShr ℓ snap))
      (hnotInShr : h.insideLoanShr = false)
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hnoSelf : snap.containsLoan ℓ = false)
      (hupd : h.write? Ω snap = some Ω')
      (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L →
        (∀ ℓ_p, ℓ_p ≠ wit.L ℓ → S'.get? ℓ_p = wit.S.get? ℓ_p) →
        (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
          S'.get? (wit.L ℓ_b) = wit.S.get? (wit.L ℓ_b)) →
        (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
          S'.get? (wit.L ℓ_now) = wit.S.get? (wit.L ℓ_now)) →
        (∀ r ∈ extRet', S'.get? r.2.1 = wit.S.get? r.2.1) →
        slotRes' = wit.slotRes → U' = wit.U → edges' = wit.edges → ectx' = wit.ectx →
        F_abs' = wit.F_abs → shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  /-- Full `AbsShrSidecar` + `OwnAbsShrEntryEager` + `InterpAbsDag` transport for `endShrLoan`
      on `.absHole aid idx C` (arbitrary `C : SymValCtx` with `C.insideLoanShr = false`). -/
  endShrLoanAbsHoleTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (aid : AbsId) (idx : Nat) (C : SymValCtx) (ℓ : LLBC.Loan) (snap : SymVal)
      (hloan : (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanShr ℓ snap))
      (hnotInShr : C.insideLoanShr = false)
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hnoSelf : snap.containsLoan ℓ = false)
      (huniqLoan : Ω.UniqueAbsAt aid)
      (hupd : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω snap = some Ω')
      (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L →
        (∀ ℓ_p, ℓ_p ≠ wit.L ℓ → S'.get? ℓ_p = wit.S.get? ℓ_p) →
        (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
          S'.get? (wit.L ℓ_b) = wit.S.get? (wit.L ℓ_b)) →
        (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
          S'.get? (wit.L ℓ_now) = wit.S.get? (wit.L ℓ_now)) →
        (∀ r ∈ extRet', S'.get? r.2.1 = wit.S.get? r.2.1 ∧
          (r ∉ wit.extShrRetired → S'.get? r.2.1 = some r.2.2.2)) →
        slotRes' = wit.slotRes → U' = wit.U → edges' = wit.edges → ectx' = wit.ectx →
        (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
          ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (wit.F_abs B₀.id) →
            (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
        (∀ id p, p ∈ shrReqs' id → p ∈ wit.shrReqs id) →
        (∀ r ∈ wit.extShrRetired, r ∈ extRet') →
        ((∃ A₀ ∈ Ω.abs, A₀.id = aid ∧ A₀.canEnd = false ∧ C = .hole) →
          ∃ (q_tot : Qp) (pin : ShrLoanPinEntry T GF Eff pc),
            wit.S.get? (wit.L ℓ) = some pin ∧
            (pin.isScaledHi = true → q_tot = 1) ∧
            ((ℓ, wit.L ℓ, q_tot, pin) ∈ extRet' ∨ pin.isCallRetHi = true)) →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      NaPool γt (↑unsyncN) -∗
      |={⊤}=> (NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  /-- `[P1-RSB-3]` Nested `endShrLoan` transport when `h_loan.insideLoanShr = true`
      (handles enclosing `LocalShrLoanLedger` / `AbsShrLoanLedger` `e_b.snap` update). -/
  endShrLoanNestedTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_loan : SymLoanTarget) (ℓ : LLBC.Loan) (snap : SymVal)
      (hlook : h_loan.read? Ω = some (.loanShr ℓ snap))
      (hInShr : h_loan.insideLoanShr = true)
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hnoSelf : snap.containsLoan ℓ = false)
      (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
      (hupd : h_loan.replaceWithVal? Ω snap = some Ω')
      (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L →
        (∀ ℓ_p, ℓ_p ≠ wit.L ℓ → S'.get? ℓ_p = wit.S.get? ℓ_p) →
        (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
          S'.get? (wit.L ℓ_b) = wit.S.get? (wit.L ℓ_b)) →
        (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
          S'.get? (wit.L ℓ_now) = wit.S.get? (wit.L ℓ_now)) →
        (∀ r ∈ extRet', S'.get? r.2.1 = wit.S.get? r.2.1) →
        slotRes' = wit.slotRes → U' = wit.U → edges' = wit.edges → ectx' = wit.ectx →
        (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
          ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (wit.F_abs B₀.id) →
            (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  /-- Unified `endShrBorHole` transport for `.borrowShr ℓ ty` (`LocalShrLoanLedger` /
      `AbsShrLoanLedger` / `StaticShrLoanReserve` / `DynStaticShrLoanReserve` / nested),
      eliminating `absLoanShrFlat` (`[P1-RSB-2]`). -/
  endShrBorHoleBorrowShrTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy)
      (hlook : h_bor.read? Ω = some (.borrowShr ℓ ty))
      (hcont : Ω.containsLoanShr ℓ)
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hupd : h_bor.write? Ω (.bot (.ref .erased ty .Shared)) = some Ω')
      (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  /-- Unified `endShrBorHole` transport for `.borrowRes ℓ ty` (`[P1-RSB-2]`). -/
  endShrBorHoleBorrowResTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy)
      (hlook : h_bor.read? Ω = some (.borrowRes ℓ ty))
      (hcont : Ω.containsLoanShr ℓ)
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hupd : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω')
      (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  /-- `endShrBorHole` transport for `.borrowFake ty`. -/
  endShrBorHoleBorrowFake :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_bor : SymHole) (ty : SymTy)
      (hlook : h_bor.read? Ω = some (.borrowFake ty))
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hupd : h_bor.write? Ω (.bot (.ref .erased ty .Shared)) = some Ω')
      (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  /-- Two-phase `.borrowRes` activation generalized to `(ty_bor ty_loan : SymTy) (v v_bor : SymVal)`
      (`arr.swap(0, arr.len() - 1)` slice-to-array support, `[P1-Bor-2]`). -/
  activateResBorTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω₂ Ω₃ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_loan h_bor : SymHole) (ℓ : LLBC.Loan) (ty_bor ty_loan : SymTy) (v v_bor : SymVal)
      (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
      (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
      (hnotInShrLoan : h_loan.insideLoanShr = false)
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hvalid : v.canEndMutBor = true)
      (hactCompat : (ty_loan = ty_bor ∧ v_bor = v) ∨
        (∃ elemTy elemTy' elemTy₀ es, ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
          v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧ elemTy'.eqUpToRegions elemTy = true))
      (hclear₁ : h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁)
      (hclear₂ : h_loan.write? Ω₁ v = some Ω₂) (hfresh : Ω₂.LoanFresh ℓ)
      (hupd₁ : h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃)
      (hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω')
      (hnoShr : ¬ SymStateContainsBorrowShr Ω ℓ)
      (hnoRes₁ : ¬ Ω₁.containsBorrowShrRes ℓ)
      (hnoFin : ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsBorrowShrRes ℓ)
      (hhostFin : SymHoleHostedLoanMut Ω' ℓ)
      (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L →
        (∀ ℓ_p, ℓ_p ≠ wit.L ℓ → S'.get? ℓ_p = wit.S.get? ℓ_p) →
        (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
          S'.get? (wit.L ℓ_b) = wit.S.get? (wit.L ℓ_b)) →
        (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
          S'.get? (wit.L ℓ_now) = wit.S.get? (wit.L ℓ_now)) →
        (∀ r ∈ extRet', S'.get? r.2.1 = wit.S.get? r.2.1) →
        slotRes' = wit.slotRes → U' = wit.U → edges' = wit.edges → ectx' = wit.ectx →
        F_abs' = wit.F_abs → shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  /-- Disjoint two-hole `endMutLoanLocal` transport when `(ty, v_in)` is not a `.slice → .array`
      `unsizeArrayMut` coercion (`endMutLoanLocalEnv` returns `pure env_exec`). -/
  endMutLoanLocalPlainTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy) (v_in v_out : SymVal)
      (hloc : h_loan.absId? = none)
      (hloan : h_loan.read? Ω = some (.loanMut ℓ ty))
      (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
      (hnotInShrLoan : h_loan.insideLoanShr = false)
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hvalid : v_in.canEndMutBor = true)
      (hcoerce : coerceEndedMutVal ty v_in = some v_out)
      (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
      (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
      (hupd₂ : h_loan.replaceWithVal? Ω₁ v_out = some Ω')
      (hne : ∀ elemTy len σ elemTy', ty = .array elemTy len →
        v_in ≠ .sym σ (.slice elemTy') ∧ v_in ≠ .symB σ (.slice elemTy'))
      (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂)
  /-- `[P1-RSB-1]` + `[P1-12]` `unsizeArrayMut` `endMutLoanLocal` transport for `.sym σ (.slice elemTy')`:
      `CharonStateInterpBody` outside and `∃ a_sl ...` **inside** `LUpd1`. -/
  endMutLoanLocalUnsizeSymTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan)
      (elemTy elemTy' : SymTy) (len : Nat) (σ : SymId) (v_out : SymVal)
      (hloc : h_loan.absId? = none)
      (hloan : h_loan.read? Ω = some (.loanMut ℓ (.array elemTy len)))
      (hbor : h_bor.read? Ω = some (.borrowMut ℓ (.sym σ (.slice elemTy'))))
      (hnotInShrLoan : h_loan.insideLoanShr = false)
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hcoerce : coerceEndedMutVal (.array elemTy len) (.sym σ (.slice elemTy')) = some v_out)
      (hupd₁ : h_bor.write? Ω (.bot (.ref .erased (.array elemTy len) .Mut)) = some Ω₁)
      (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
      (hupd₂ : h_loan.replaceWithVal? Ω₁ v_out = some Ω')
      (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes →
        (∀ ℓ_p, wit.U ℓ_p = none → U' ℓ_p = none) →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (iprop(∃ (a_sl : sc.ctx.carrier (.slice elemTy'))
          (he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy)
          (hlen : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len),
          ⌜env_exec.vals σ (.slice elemTy') = some a_sl⌝ ∗
          (let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
           let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
           let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
           let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
           let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
           CharonStateInterp sc γt γf fr Ω' env' extPin₂)))
  /-- `[P1-RSB-1]` + `[P1-12]` `unsizeArrayMut` `endMutLoanLocal` transport for `.symB σ (.slice elemTy')`:
      uses `wit.vals_symB` / `SymEnvCoherence` internally; `∃ a_sl ...` **inside** `LUpd1`. -/
  endMutLoanLocalUnsizeSymBTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan)
      (elemTy elemTy' : SymTy) (len : Nat) (σ : SymId) (v_out : SymVal)
      (hloc : h_loan.absId? = none)
      (hloan : h_loan.read? Ω = some (.loanMut ℓ (.array elemTy len)))
      (hbor : h_bor.read? Ω = some (.borrowMut ℓ (.symB σ (.slice elemTy'))))
      (hnotInShrLoan : h_loan.insideLoanShr = false)
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hcoerce : coerceEndedMutVal (.array elemTy len) (.symB σ (.slice elemTy')) = some v_out)
      (hupd₁ : h_bor.write? Ω (.bot (.ref .erased (.array elemTy len) .Mut)) = some Ω₁)
      (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
      (hupd₂ : h_loan.replaceWithVal? Ω₁ v_out = some Ω')
      (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes →
        (∀ ℓ_p, wit.U ℓ_p = none → U' ℓ_p = none) →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (iprop(∃ (a_sl : sc.ctx.carrier (.slice elemTy'))
          (he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy)
          (hlen : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len),
          ⌜env_exec.vals σ (.slice elemTy') = some a_sl⌝ ∗
          (let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
           let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
           let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
           let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
           let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
           CharonStateInterp sc γt γf fr Ω' env' extPin₂)))
  /-- `[P1-RSB-1, 2]` + `[P1-12]` Generalized `endMutLoanAbs` transport for arbitrary `C : SymValCtx`
      (`C.insideLoanShr = false`), with `∃ a_l1 ...` **inside** `LUpd1`. -/
  endMutLoanAbsTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (aid : AbsId) (idx : Nat) (C : SymValCtx) (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy) (v_in v_out : SymVal)
      (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
      (hloan : (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanMut ℓ ty))
      (hnotInShrLoan : C.insideLoanShr = false)
      (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
      (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
      (hvalid : v_in.canEndMutBor = true)
      (huniqLoan : Ω.UniqueAbsAt aid)
      (hplainAbs : v_in.isPlain = true)
      (hcoerce : coerceEndedMutVal ty v_in = some v_out)
      (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
      (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
      (hupd₂ : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω₁ v_out = some Ω')
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_in ty a)
      (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx →
        (∀ bid, bid ≠ aid → F_abs' bid = wit.F_abs bid) →
        (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
          ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (wit.F_abs B₀.id) →
            (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (iprop(∃ a_l1 : sc.ctx.carrier ty,
          ⌜valOf env_exec = some a_l1⌝ ∗
          CharonStateInterp sc γt γf fr Ω' (env_exec.partialApplyKey aid (.loan ℓ) ty a_l1) extPin₂))

end PureBorrowsHelpers

/-! ## Section 2: `ReorgOneWithEnv.endShrLoan` Ghost-Step Soundness (`false` and `true`) -/

section EndShrLoanSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem rb_abs_eq_of_findAbs? {Ω : SymState} {aid : AbsId} {A A₀ : RegionAbs}
    (hfa : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hA₀ : A₀ ∈ Ω.abs) (hid : A₀.id = aid) : A₀ = A := by
  have hfa' : Ω.abs.find? (fun X => X.id == aid) = some A := hfa
  have hA_mem := List.mem_of_find?_eq_some hfa'
  have hAid : A.id = aid := beq_iff_eq.mp (@List.find?_some _ (fun X => X.id == aid) A Ω.abs hfa')
  obtain ⟨as₁, as₂, hsp⟩ := List.append_of_mem hA_mem
  have hcu : Ω.UniqueAbsAt aid := huniq; dsimp only [SymState.UniqueAbsAt] at hcu
  by_cases hEq : A₀ = A
  · exact hEq
  · exfalso; rw [hsp] at hA₀ hcu
    rcases List.mem_append.mp hA₀ with h1 | h2
    · have hc1 : 0 < as₁.countP (fun X => X.id == aid) :=
        List.countP_pos_iff.mpr ⟨A₀, h1, beq_iff_eq.mpr hid⟩
      simp [List.countP_append, hAid] at hcu; omega
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact hEq rfl
      · have hc3 : 0 < as₂.countP (fun X => X.id == aid) :=
          List.countP_pos_iff.mpr ⟨A₀, h3, beq_iff_eq.mpr hid⟩
        simp [List.countP_append, hAid] at hcu; omega

private theorem rb_abs_loanShr_pres_of_replace_nonHole {Ω Ω' : SymState}
    {aid : AbsId} {idx : Nat} {C : SymValCtx} {w : SymVal}
    (huniq : Ω.UniqueAbsAt aid)
    (hC_ne : C ≠ .hole)
    (hupd : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω w = some Ω') :
    ∀ ℓ_p A₀, A₀ ∈ Ω.abs → A₀.canEnd = false → (∃ sn, .loanShr ℓ_p sn ∈ A₀.entries) →
      ∃ A' ∈ Ω'.abs, A'.canEnd = false ∧ ∃ sn', .loanShr ℓ_p sn' ∈ A'.entries := by
  dsimp only [SymLoanTarget.replaceWithVal?] at hupd
  cases hfa : Ω.findAbs? aid with
  | none => simp [hfa] at hupd
  | some A =>
    simp only [hfa] at hupd
    cases he : A.entries[idx]? with
    | none => simp [he] at hupd
    | some e =>
      simp only [he] at hupd
      cases hv : e.loanVal? with
      | none => simp [hv] at hupd
      | some v_root =>
        simp only [hv] at hupd
        cases hex_is : C.extract? v_root with
        | none => simp [hex_is] at hupd
        | some v_h =>
          simp only [hex_is] at hupd
          have hupd_e : ∃ e',
              (match e, C.plug w with
              | .loanMut _ _, .loanMut ℓ' ty' => some (.loanMut ℓ' ty')
              | .borrowMut _ _, .borrowMut ℓ' val' => some (.borrowMut ℓ' val')
              | .loanShr _ _, .loanShr ℓ' snap' => some (.loanShr ℓ' snap')
              | .borrowShr _ _, .borrowShr ℓ' ty' => some (.borrowShr ℓ' ty')
              | _, _ => none) = some e' ∧
              Ω.updateAbsEntries aid (A.entries.set idx e') = Ω' := by
            cases hC_eq : C with
            | hole => exact absurd hC_eq hC_ne
            | _ =>
              simp only [hC_eq, Option.isSome_some, ↓reduceIte, Option.map_eq_some_iff] at hupd
              rcases hupd with ⟨e', he', rfl⟩
              exact ⟨e', hC_eq ▸ he', rfl⟩
          rcases hupd_e with ⟨e', he', rfl⟩
          intro ℓ_p A₀ hA₀ hc₀ ⟨sn, hsn⟩
          by_cases hid : A₀.id = aid
          · have hBeq : A₀ = A := rb_abs_eq_of_findAbs? hfa huniq hA₀ hid
            subst hBeq
            refine ⟨{ A₀ with entries := A₀.entries.set idx e' },
              List.mem_map.mpr ⟨A₀, hA₀, by simp [hid]⟩, hc₀, ?_⟩
            by_cases hidx_eq : A₀.entries[idx]? = some (.loanShr ℓ_p sn)
            · rw [he] at hidx_eq; injection hidx_eq with he_s; subst he_s
              simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv; subst hv
              rw [SymValCtx.extract?_eq_some_iff] at hex_is
              cases hC2 : C with
              | hole => exact absurd hC2 hC_ne
              | loanShr ℓ_o C_i =>
                rw [hC2] at hex_is; injection hex_is with h1 _; subst h1
                rw [hC2] at he'; simp only [SymValCtx.plug] at he'
                injection he' with h_eq; subst h_eq
                exact ⟨C_i.plug w, List.mem_set (by exact (List.getElem?_eq_some_iff.mp he).1) _⟩
              | _ =>
                rw [hC2] at hex_is; cases hex_is
            · have hne_e : AbsProjEntry.loanShr ℓ_p sn ≠ e := fun hEq => by
                subst hEq; exact hidx_eq he
              obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hsn
              have hj_ne : j ≠ idx := fun hji => by
                subst hji; have hget := List.getElem?_eq_getElem hj_lt; rw [hj_eq] at hget
                exact hne_e (Option.some.inj (hget.symm.trans he))
              refine ⟨sn, ?_⟩
              have hlt_s : j < (A₀.entries.set idx e').length := by simpa using hj_lt
              have hget_s : (A₀.entries.set idx e')[j] = A₀.entries[j] :=
                List.getElem_set_ne (Ne.symm hj_ne) hlt_s
              rw [← hj_eq, ← hget_s]
              exact List.getElem_mem hlt_s
          · exact ⟨A₀, List.mem_map.mpr ⟨A₀, hA₀, by simp [beq_false_of_ne hid]⟩, hc₀, sn, hsn⟩

private theorem rb_abs_loanShr_pres_of_replace_hole_loanMut {Ω Ω' : SymState}
    {aid : AbsId} {idx : Nat} {ℓ : LLBC.Loan} {ty : SymTy} {w : SymVal}
    (huniq : Ω.UniqueAbsAt aid)
    (hloan : (SymLoanTarget.absHole aid idx .hole).read? Ω = some (.loanMut ℓ ty))
    (hupd : (SymLoanTarget.absHole aid idx .hole).replaceWithVal? Ω w = some Ω') :
    ∀ ℓ_p A₀, A₀ ∈ Ω.abs → A₀.canEnd = false → (∃ sn, .loanShr ℓ_p sn ∈ A₀.entries) →
      ∃ A' ∈ Ω'.abs, A'.canEnd = false ∧ ∃ sn', .loanShr ℓ_p sn' ∈ A'.entries := by
  dsimp only [SymLoanTarget.read?] at hloan; dsimp only [SymLoanTarget.replaceWithVal?] at hupd
  cases hfa : Ω.findAbs? aid with
  | none => simp [hfa] at hloan
  | some A =>
    simp only [hfa] at hloan hupd
    cases he : A.entries[idx]? with
    | none => simp [he] at hloan
    | some e =>
      simp only [he] at hloan hupd
      cases e with
      | loanMut ℓ' ty' =>
        simp only [AbsProjEntry.loanVal?, Option.bind_some, SymValCtx.extract?_hole,
          Option.some.injEq, SymVal.loanMut.injEq] at hloan
        rcases hloan with ⟨rfl, rfl⟩
        simp only [AbsProjEntry.loanVal?, SymValCtx.extract?_hole, Option.isSome_some,
          ↓reduceIte, Option.map_eq_some_iff] at hupd
        rcases hupd with ⟨es, _, rfl⟩
        intro ℓ_p A₀ hA₀ hc₀ ⟨sn, hsn⟩
        by_cases hid : A₀.id = aid
        · have hBeq : A₀ = A := rb_abs_eq_of_findAbs? hfa huniq hA₀ hid
          subst hBeq
          refine ⟨{ A₀ with entries := A₀.entries.take idx ++ es ++ A₀.entries.drop (idx + 1) },
            List.mem_map.mpr ⟨A₀, hA₀, by simp [hid]⟩, hc₀, sn, ?_⟩
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hsn
          have hj_ne : j ≠ idx := fun hji => by
            subst hji; have hget := List.getElem?_eq_getElem hj_lt; rw [hj_eq] at hget
            rw [he] at hget; cases hget
          have hmem : A₀.entries[j] ∈ A₀.entries.take idx ++ A₀.entries.drop (idx + 1) := by
            by_cases hlt : j < idx
            · apply List.mem_append_left
              have hj_t : j < (A₀.entries.take idx).length := by rw [List.length_take]; omega
              rw [← List.getElem_take (h := hj_t)]; exact List.getElem_mem _
            · have hgt : idx + 1 ≤ j := by omega
              apply List.mem_append_right
              have hj' : j - (idx + 1) < (A₀.entries.drop (idx + 1)).length := by
                rw [List.length_drop]; omega
              have hget_d : (A₀.entries.drop (idx + 1))[j - (idx + 1)] = A₀.entries[j] := by
                rw [List.getElem_drop]; congr 1; omega
              rw [← hget_d]; exact List.getElem_mem _
          rw [hj_eq] at hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_left _ h1)
          · exact List.mem_append_right _ h2
        · exact ⟨A₀, List.mem_map.mpr ⟨A₀, hA₀, by simp [beq_false_of_ne hid]⟩, hc₀, sn, hsn⟩
      | _ => simp [AbsProjEntry.loanVal?] at hloan

private theorem rb_abs_loanShr_pres_of_replace
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {Ω Ω' : SymState}
    {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    {S : ShrLoanPin T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {extRet' : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    (hloan : h_loan.read? Ω = some (.loanShr ℓ snap))
    (huniq : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hupd : h_loan.replaceWithVal? Ω snap = some Ω')
    (hret_abs : ∀ aid idx, h_loan = .absHole aid idx .hole →
      (∃ A₀ ∈ Ω.abs, A₀.id = aid ∧ A₀.canEnd = false) →
      (∃ r ∈ extRet', r.2.1 = L ℓ ∧ (r.2.2.2.isScaledHi = true → r.2.2.1 = 1)) ∨
      ∃ pin, S.get? (L ℓ) = some pin ∧ pin.isCallRetHi = true) :
    ∀ ℓ_p A₀, A₀ ∈ Ω.abs → A₀.canEnd = false → (∃ sn, .loanShr ℓ_p sn ∈ A₀.entries) →
      (∃ A' ∈ Ω'.abs, A'.canEnd = false ∧ ∃ sn', .loanShr ℓ_p sn' ∈ A'.entries) ∨
      (∃ r ∈ extRet', r.2.1 = L ℓ_p ∧ (r.2.2.2.isScaledHi = true → r.2.2.1 = 1)) ∨
      ∃ pin, S.get? (L ℓ_p) = some pin ∧ pin.isCallRetHi = true := by
  intro ℓ_p A₀ hA₀ hc₀ ⟨sn, hsn⟩
  cases h_lt : h_loan with
  | symHole h =>
    have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq (h_lt ▸ hupd)
    exact Or.inl ⟨A₀, habs ▸ hA₀, hc₀, sn, hsn⟩
  | absHole aid idx C =>
    by_cases hC : C = .hole
    · subst hC
      rw [h_lt] at hloan hupd
      dsimp only [SymLoanTarget.read?] at hloan; dsimp only [SymLoanTarget.replaceWithVal?] at hupd
      cases hfa : Ω.findAbs? aid with
      | none => simp [hfa] at hloan
      | some A =>
        simp only [hfa] at hloan hupd
        cases he : A.entries[idx]? with
        | none => simp [he] at hloan
        | some e =>
          simp only [he] at hloan hupd
          cases e with
          | loanShr ℓ' snap' =>
            simp only [AbsProjEntry.loanVal?, Option.bind_some, SymValCtx.extract?_hole,
              Option.some.injEq, SymVal.loanShr.injEq] at hloan
            rcases hloan with ⟨rfl, rfl⟩
            simp only [AbsProjEntry.loanVal?, SymValCtx.extract?_hole, Option.isSome_some,
              ↓reduceIte, Option.map_eq_some_iff] at hupd
            rcases hupd with ⟨es, _, rfl⟩
            by_cases hid : A₀.id = aid
            · have hBeq : A₀ = A := rb_abs_eq_of_findAbs? hfa (huniq aid (h_lt ▸ rfl)) hA₀ hid
              subst hBeq
              by_cases hℓ : ℓ_p = ℓ'
              · subst hℓ; exact Or.inr (hret_abs aid idx h_lt ⟨A₀, hA₀, hid, hc₀⟩)
              · left
                refine ⟨{ A₀ with entries := A₀.entries.take idx ++ es ++ A₀.entries.drop (idx + 1) },
                  List.mem_map.mpr ⟨A₀, hA₀, by simp [hid]⟩, hc₀, sn, ?_⟩
                obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hsn
                have hj_ne : j ≠ idx := fun hji => by
                  subst hji; have hget := List.getElem?_eq_getElem hj_lt; rw [hj_eq] at hget
                  rw [he] at hget; cases hget; exact hℓ rfl
                have hmem : A₀.entries[j] ∈ A₀.entries.take idx ++ A₀.entries.drop (idx + 1) := by
                  by_cases hlt : j < idx
                  · apply List.mem_append_left
                    have hj_t : j < (A₀.entries.take idx).length := by rw [List.length_take]; omega
                    rw [← List.getElem_take (h := hj_t)]; exact List.getElem_mem _
                  · have hgt : idx + 1 ≤ j := by omega
                    apply List.mem_append_right
                    have hj' : j - (idx + 1) < (A₀.entries.drop (idx + 1)).length := by
                      rw [List.length_drop]; omega
                    have hget_d : (A₀.entries.drop (idx + 1))[j - (idx + 1)] = A₀.entries[j] := by
                      rw [List.getElem_drop]; congr 1; omega
                    rw [← hget_d]; exact List.getElem_mem _
                rw [hj_eq] at hmem
                rcases List.mem_append.mp hmem with h1 | h2
                · exact List.mem_append_left _ (List.mem_append_left _ h1)
                · exact List.mem_append_right _ h2
            · exact Or.inl ⟨A₀, List.mem_map.mpr ⟨A₀, hA₀, by simp [beq_false_of_ne hid]⟩, hc₀, sn, hsn⟩
          | _ => simp [AbsProjEntry.loanVal?] at hloan
    · exact Or.inl (rb_abs_loanShr_pres_of_replace_nonHole (huniq aid (h_lt ▸ rfl)) hC (h_lt ▸ hupd) ℓ_p A₀ hA₀ hc₀ ⟨sn, hsn⟩)

/-- 0-step `LUpd1` ghost-step soundness for `ReorgOneWithEnv.endShrLoan` (BOTH
    `h_loan.insideLoanShr = false` and `true`!), generalizing `.absHole aid idx C` to arbitrary
    `C : SymValCtx` without `absLoanShrFlat` (`[P1-RSB-2, 3]`, `[P1.6]`, `[P1-Bor-1]`, `[P1-RS-3]`). -/
theorem ReorgOneWithEnv_endShrLoan_sound_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : BorrowsB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (hloan : h_loan.read? Ω = some (.loanShr ℓ snap))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hnoSelf : snap.containsLoan ℓ = false)
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hupd : h_loan.replaceWithVal? Ω snap = some Ω')
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = L →
      (∀ ℓ_p, ℓ_p ≠ L ℓ → S'.get? ℓ_p = S.get? ℓ_p) →
      (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
        S'.get? (L ℓ_b) = S.get? (L ℓ_b)) →
      (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
        S'.get? (L ℓ_now) = S.get? (L ℓ_now)) →
      (∀ r ∈ extRet', S'.get? r.2.1 = S.get? r.2.1 ∧
        (r ∉ extRet → S'.get? r.2.1 = some r.2.2.2)) →
      slotRes' = slotRes → U' = U → edges' = edges → ectx' = ectx →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
        ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
      (∀ id p, p ∈ shrReqs' id → p ∈ shrReqs id) →
      (∀ r ∈ extRet, r ∈ extRet') →
      (∀ aid idx, h_loan = .absHole aid idx .hole →
        (∃ A₀ ∈ Ω.abs, A₀.id = aid ∧ A₀.canEnd = false) →
        (∃ r ∈ extRet', r.2.1 = L ℓ ∧ (r.2.2.2.isScaledHi = true → r.2.2.1 = 1)) ∨
        ∃ pin, S.get? (L ℓ) = some pin ∧ pin.isCallRetHi = true) →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (Pure.pure env_exec : _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂)) := by
  unfold LUpd1 LUpd
  iintro Hstate Hwp Hframe Hpool
  irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
  icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hstate with ⟨%wit, Hbody⟩
  have hwf_peek : CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω ∧
        CallShrWandsBag.WandListWf Ω wit.callShrBag.wands wit.callShrBag.relays⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ := by
    unfold CharonStateInterpBody
    iintro ⟨%hwf, %hcoh, %hinj, %hex, H⟩
    isplitr
    · ipureintro; exact ⟨hwf, hex.2.2.2.2.2.2.2.2.1.2.2.2⟩
    isplitr
    · ipureintro; exact hwf
    isplitr
    · ipureintro; exact hcoh
    isplitr
    · ipureintro; exact hinj
    isplitr
    · ipureintro; exact hex
    · iexact H
  icases hwf_peek $$ Hbody with ⟨%⟨hwf, _hwl_bag⟩, Hbody⟩
  have huniq_abs : ∀ B B₀, B ∈ Ω.abs → B₀ ∈ Ω.abs → B.id = B₀.id → B = B₀ := fun B B₀ hB hB₀ hid => by
    have hnd := hwf.partialWF.allUniqueAbs
    dsimp only [SymState.AllUniqueAbs] at hnd
    obtain ⟨as₁, as₂, hsp⟩ := List.append_of_mem hB
    by_cases hEq : B = B₀; exact hEq
    exfalso; rw [hsp, List.map_append, List.map_cons] at hnd
    have hperm : (as₁.map RegionAbs.id ++ B.id :: as₂.map RegionAbs.id).Perm
        (B.id :: (as₁.map RegionAbs.id ++ as₂.map RegionAbs.id)) := List.perm_middle
    have hnd' := List.nodup_cons.mp (hperm.nodup_iff.mp hnd)
    rw [hsp] at hB₀; rcases List.mem_append.mp hB₀ with h1 | h2
    · exact hnd'.1 (List.mem_append_left _ (hid.symm ▸ List.mem_map_of_mem h1))
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact absurd rfl hEq
      · exact hnd'.1 (List.mem_append_right _ (hid.symm ▸ List.mem_map_of_mem h3))
  imod Hwp with Hψ
  by_cases hns : h_loan.insideLoanShr = false
  · cases h_loan with
    | symHole h =>
      have hnotInShr_h : h.insideLoanShr = false := hns
      have hlook_h : h.read? Ω = some (.loanShr ℓ snap) := hloan
      have hupd_h : h.write? Ω snap = some Ω' := hupd
      have habs_eq : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd_h
      ihave H_l := hooks.endShrLoanSymHoleTransport extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit h ℓ snap
        hlook_h hnotInShr_h hnoBor hnoSelf hupd_h
        (fun L' S' sr' U' ed' ec' Fa' sh' er' hL hS_ne hS_b hS_n hS_ret hsr hU hed hec hFa hsh her =>
          hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
            L' S' sr' U' ed' ec' Fa' sh' er'
            hL hS_ne hS_b hS_n (fun r hr => ⟨hS_ret r hr, fun hno => absurd (her ▸ hr) hno⟩)
            hsr hU hed hec (fun B hB B₀ hB₀ hid _ ℓ₀ τ₀ q₀ hz => by
              have hBeq := huniq_abs B B₀ (habs_eq ▸ hB) hB₀ hid
              subst hBeq; subst hFa; exact hz)
            (fun id p hp => hsh ▸ hp) (fun r hr => her ▸ hr) (fun _ _ heq => by cases heq)) $$ Hbody
      irevert H_l; unfold LUpd1 LUpd; iintro H_l
      ispecialize H_l $$ Hframe Hpool
      imod H_l with ⟨Hframe', Hpool', Hstate'⟩
      imodintro; iframe Hframe' Hpool'; iexists env_exec; iframe Hψ Hstate'
    | absHole aid idx C =>
      have hnotInShr_C : C.insideLoanShr = false := hns
      have huniq_aid : Ω.UniqueAbsAt aid := huniqLoan aid rfl
      ihave H_l := hooks.endShrLoanAbsHoleTransport extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit aid idx C ℓ snap
        hloan hnotInShr_C hnoBor hnoSelf huniq_aid hupd
        (fun L' S' sr' U' ed' ec' Fa' sh' er' hL hS_ne hS_b hS_n hS_ret hsr hU hed hec hFa hsh her hret_new =>
          hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
            L' S' sr' U' ed' ec' Fa' sh' er'
            hL hS_ne hS_b hS_n hS_ret hsr hU hed hec hFa hsh her
            (fun aid' idx' heq ⟨A₀, hA₀, hid₀, hc₀⟩ => by
              injection heq with haid hidx hC
              subst haid hidx; cases hC
              obtain ⟨q_tot, pin, hS_pin, hsc, hdisj⟩ := hret_new ⟨A₀, hA₀, hid₀, hc₀, rfl⟩
              rcases hdisj with hr_in | hcr
              · exact Or.inl ⟨(ℓ, wit.L ℓ, q_tot, pin), hr_in, rfl, hsc⟩
              · exact Or.inr ⟨pin, hS_pin, hcr⟩)) $$ Hbody
      ispecialize H_l $$ Hpool
      imod H_l with ⟨Hpool', Hstate'⟩
      imodintro; iframe Hframe Hpool'; iexists env_exec; iframe Hψ Hstate'
  · have hInShr : h_loan.insideLoanShr = true := (Bool.not_eq_false _).mp hns
    ihave H_l := hooks.endShrLoanNestedTransport extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit h_loan ℓ snap
      hloan hInShr hnoBor hnoSelf huniqLoan hupd
      (fun L' S' sr' U' ed' ec' Fa' sh' er' hL hS_ne hS_b hS_n hS_ret hsr hU hed hec hFa hsh her =>
        hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
          L' S' sr' U' ed' ec' Fa' sh' er'
          hL hS_ne hS_b hS_n (fun r hr => ⟨hS_ret r hr, fun hno => absurd (her ▸ hr) hno⟩)
          hsr hU hed hec hFa (fun id p hp => hsh ▸ hp) (fun r hr => her ▸ hr)
          (fun _ _ heq => by subst heq; simp [SymLoanTarget.insideLoanShr, SymValCtx.insideLoanShr] at hInShr)) $$ Hbody
    irevert H_l; unfold LUpd1 LUpd; iintro H_l
    ispecialize H_l $$ Hframe Hpool
    imod H_l with ⟨Hframe', Hpool', Hstate'⟩
    imodintro; iframe Hframe' Hpool'; iexists env_exec; iframe Hψ Hstate'

/-- Default-hook specialization of `ReorgOneWithEnv_endShrLoan_sound_ext`. -/
theorem ReorgOneWithEnv_endShrLoan_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : BorrowsB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (hloan : h_loan.read? Ω = some (.loanShr ℓ snap))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hnoSelf : snap.containsLoan ℓ = false)
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hupd : h_loan.replaceWithVal? Ω snap = some Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (Pure.pure env_exec : _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env')) :=
  ReorgOneWithEnv_endShrLoan_sound_ext sc hooks _ _ γt γf fr env_exec TermPost Ψ
    hloan hnoBor hnoSelf huniqLoan hupd (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

end EndShrLoanSound

/-! ## Section 3: `ReorgOneWithEnv.endShrBorHole` Ghost-Step Soundness -/

section EndShrBorHoleSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Step-0 `LUpd1` soundness for `ReorgOneWithEnv.endShrBorHole`, without `absLoanShrFlat`
    (`extPin₁ → extPin₂ : CharonExtPinHook T GF sc`, `[P1-Bor-1]`). -/
theorem ReorgOneWithEnv_endShrBorHole_sound_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : BorrowsB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {h_bor : SymHole} {v v_bot : SymVal}
    (hlook : h_bor.read? Ω = some v)
    (hv : (∃ ℓ ty, v = .borrowShr ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Shared)) ∨
          (∃ ℓ ty, v = .borrowRes ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Mut)) ∨
          (∃ ty, v = .borrowFake ty ∧ v_bot = .bot (.ref .erased ty .Shared)))
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω v_bot = some Ω')
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = L → S' = S → slotRes' = slotRes → U' = U → edges' = edges → ectx' = ectx →
      F_abs' = F_abs → shrReqs' = shrReqs → extRet' = extRet →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (Pure.pure env_exec : _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂)) := by
  unfold LUpd1 LUpd
  iintro Hstate Hwp Hframe Hpool
  irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
  icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hstate with ⟨%wit, Hbody⟩
  imod Hwp with Hψ
  rcases hv with ⟨ℓ, ty, rfl, hcont, rfl⟩ | ⟨ℓ, ty, rfl, hcont, rfl⟩ | ⟨ty, rfl, rfl⟩
  · ihave H_l := hooks.endShrBorHoleBorrowShrTransport extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit h_bor ℓ ty
        hlook hcont hnotInBor hupd
        (fun L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr hU hed hec hFa hsh her =>
          hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
            L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr hU hed hec hFa hsh her) $$ Hbody
    irevert H_l; unfold LUpd1 LUpd; iintro H_l
    ispecialize H_l $$ Hframe Hpool
    imod H_l with ⟨Hframe', Hpool', Hstate'⟩
    imodintro; iframe Hframe' Hpool'; iexists env_exec; iframe Hψ Hstate'
  · ihave H_l := hooks.endShrBorHoleBorrowResTransport extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit h_bor ℓ ty
        hlook hcont hnotInBor hupd
        (fun L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr hU hed hec hFa hsh her =>
          hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
            L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr hU hed hec hFa hsh her) $$ Hbody
    irevert H_l; unfold LUpd1 LUpd; iintro H_l
    ispecialize H_l $$ Hframe Hpool
    imod H_l with ⟨Hframe', Hpool', Hstate'⟩
    imodintro; iframe Hframe' Hpool'; iexists env_exec; iframe Hψ Hstate'
  · ihave H_l := hooks.endShrBorHoleBorrowFake extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit h_bor ty
        hlook hnotInBor hupd
        (fun L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr hU hed hec hFa hsh her =>
          hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
            L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr hU hed hec hFa hsh her) $$ Hbody
    irevert H_l; unfold LUpd1 LUpd; iintro H_l
    ispecialize H_l $$ Hframe Hpool
    imod H_l with ⟨Hframe', Hpool', Hstate'⟩
    imodintro; iframe Hframe' Hpool'; iexists env_exec; iframe Hψ Hstate'

/-- Default-hook specialization of `ReorgOneWithEnv_endShrBorHole_sound_ext`. -/
theorem ReorgOneWithEnv_endShrBorHole_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : BorrowsB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {h_bor : SymHole} {v v_bot : SymVal}
    (hlook : h_bor.read? Ω = some v)
    (hv : (∃ ℓ ty, v = .borrowShr ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Shared)) ∨
          (∃ ℓ ty, v = .borrowRes ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Mut)) ∨
          (∃ ty, v = .borrowFake ty ∧ v_bot = .bot (.ref .erased ty .Shared)))
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω v_bot = some Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (Pure.pure env_exec : _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env')) :=
  ReorgOneWithEnv_endShrBorHole_sound_ext sc hooks _ _ γt γf fr env_exec TermPost Ψ
    hlook hv hnotInBor hupd (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

end EndShrBorHoleSound

/-! ## Section 4: `ReorgOneWithEnv.activateResBor` Ghost-Step Soundness -/

section ActivateResBorSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- 0-step `LUpd1` ghost-step soundness for `ReorgOneWithEnv.activateResBor`
    generalized to `(ty_bor ty_loan : SymTy) (v v_bor : SymVal)` with explicit
    `extPin₁ → extPin₂ : CharonExtPinHook T GF sc` (`[P1-Bor-1, 2]`, `[P1-RS-3]`). -/
theorem ReorgOneWithEnv_activateResBor_sound_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : BorrowsB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ Ω₂ Ω₃ Ω' : SymState} {h_loan h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
    (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
    (hnotInShrLoan : h_loan.insideLoanShr = false)
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hvalid : v.canEndMutBor = true)
    (hactCompat : (ty_loan = ty_bor ∧ v_bor = v) ∨
      (∃ elemTy elemTy' elemTy₀ es, ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
        v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧ elemTy'.eqUpToRegions elemTy = true))
    (hclear₁ : h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁)
    (hclear₂ : h_loan.write? Ω₁ v = some Ω₂) (hfresh : Ω₂.LoanFresh ℓ)
    (hupd₁ : h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃)
    (hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω')
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = L →
      (∀ ℓ_p, ℓ_p ≠ L ℓ → S'.get? ℓ_p = S.get? ℓ_p) →
      (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
        S'.get? (L ℓ_b) = S.get? (L ℓ_b)) →
      (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
        S'.get? (L ℓ_now) = S.get? (L ℓ_now)) →
      (∀ r ∈ extRet', S'.get? r.2.1 = S.get? r.2.1) →
      slotRes' = slotRes → U' = U → edges' = edges → ectx' = ectx →
      F_abs' = F_abs → shrReqs' = shrReqs → extRet' = extRet →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (Pure.pure env_exec : _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂)) := by
  unfold LUpd1 LUpd
  iintro Hstate Hwp Hframe Hpool
  irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
  icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hstate with ⟨%wit, Hbody⟩
  have hwf_peek : CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω ∧
        CallShrWandsBag.WandListWf Ω wit.callShrBag.wands wit.callShrBag.relays⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ := by
    unfold CharonStateInterpBody
    iintro ⟨%hwf, %hcoh, %hinj, %hex, H⟩
    isplitr
    · ipureintro; exact ⟨hwf, hex.2.2.2.2.2.2.2.2.1.2.2.2⟩
    isplitr
    · ipureintro; exact hwf
    isplitr
    · ipureintro; exact hcoh
    isplitr
    · ipureintro; exact hinj
    isplitr
    · ipureintro; exact hex
    · iexact H
  icases hwf_peek $$ Hbody with ⟨%⟨hwf, _hwl_bag⟩, Hbody⟩
  obtain ⟨hnoShr, hnoRes₁, hnoFin, hhostFin⟩ :=
    activateResBor_pure_props hwf.partialWF hloan hbor hnotInShrLoan hnotInBor hvalid hactCompat
      hclear₁ hclear₂ hfresh hupd₁ hupd₂
  imod Hwp with Hψ
  ihave H_l := hooks.activateResBorTransport extPin₁ extPin₂ γt γf fr Ω Ω₁ Ω₂ Ω₃ Ω' env_exec wit h_loan h_bor
    ℓ ty_bor ty_loan v v_bor hloan hbor hnotInShrLoan hnotInBor hvalid hactCompat hclear₁ hclear₂ hfresh hupd₁ hupd₂
    hnoShr hnoRes₁ hnoFin hhostFin
    (fun L' S' sr' U' ed' ec' Fa' sh' er' hL hS_ne hS_b hS_n hS_ret hsr hU hed hec hFa hsh her =>
      hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
        L' S' sr' U' ed' ec' Fa' sh' er' hL hS_ne hS_b hS_n hS_ret hsr hU hed hec hFa hsh her) $$ Hbody
  irevert H_l; unfold LUpd1 LUpd; iintro H_l
  ispecialize H_l $$ Hframe Hpool
  imod H_l with
    ⟨Hframe', Hpool', Hstate'⟩
  imodintro; iframe Hframe' Hpool'; iexists env_exec; iframe Hψ Hstate'

/-- Default-hook specialization of `ReorgOneWithEnv_activateResBor_sound_ext`. -/
theorem ReorgOneWithEnv_activateResBor_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : BorrowsB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ Ω₂ Ω₃ Ω' : SymState} {h_loan h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
    (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
    (hnotInShrLoan : h_loan.insideLoanShr = false)
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hvalid : v.canEndMutBor = true)
    (hactCompat : (ty_loan = ty_bor ∧ v_bor = v) ∨
      (∃ elemTy elemTy' elemTy₀ es, ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
        v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧ elemTy'.eqUpToRegions elemTy = true))
    (hclear₁ : h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁)
    (hclear₂ : h_loan.write? Ω₁ v = some Ω₂) (hfresh : Ω₂.LoanFresh ℓ)
    (hupd₁ : h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃)
    (hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (Pure.pure env_exec : _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env')) :=
  ReorgOneWithEnv_activateResBor_sound_ext sc hooks _ _ γt γf fr env_exec TermPost Ψ
    hloan hbor hnotInShrLoan hnotInBor hvalid hactCompat hclear₁ hclear₂ hfresh hupd₁ hupd₂
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

end ActivateResBorSound

/-! ## Section 5: `ReorgOneWithEnv.endMutLoanLocal` Ghost-Step Soundness -/

section EndMutLoanLocalSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Step-0 `LUpd1` soundness for `ReorgOneWithEnv.endMutLoanLocal` (`[P1-RSB-1]`, `[P1-12]`, `[P1.6]`, `[P1-Bor-1]`). -/
theorem ReorgOneWithEnv_endMutLoanLocal_sound_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : BorrowsB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ Ω' : SymState} {h_loan : SymLoanTarget} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    (hloc : h_loan.absId? = none)
    (hloan : h_loan.read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hnotInShrLoan : h_loan.insideLoanShr = false)
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hvalid : v_in.canEndMutBor = true)
    (hcoerce : coerceEndedMutVal ty v_in = some v_out)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
    (hupd₂ : h_loan.replaceWithVal? Ω₁ v_out = some Ω')
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = L → S' = S → slotRes' = slotRes →
      (∀ ℓ_p, U ℓ_p = none → U' ℓ_p = none) →
      edges' = edges → ectx' = ectx → F_abs' = F_abs → shrReqs' = shrReqs → extRet' = extRet →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (endMutLoanLocalEnv sc.ctx ty v_in env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂)) := by
  unfold LUpd1 LUpd
  iintro Hstate Hwp Hframe Hpool
  icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hstate with ⟨%wit, Hbody⟩
  by_cases huns : ∃ elemTy len σ elemTy',
      ty = .array elemTy len ∧ (v_in = .sym σ (.slice elemTy') ∨ v_in = .symB σ (.slice elemTy'))
  · rcases huns with ⟨elemTy, len, σ, elemTy', rfl, rfl | rfl⟩
    · ihave H_l := hooks.endMutLoanLocalUnsizeSymTransport extPin₁ extPin₂ γt γf fr Ω Ω₁ Ω' env_exec wit h_loan h_bor ℓ
          elemTy elemTy' len σ v_out hloc hloan hbor hnotInShrLoan hnotInBor hcoerce hupd₁ huniqBor hupd₂
          (fun L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr hU hed hec hFa hsh her =>
            hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
              L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr hU hed hec hFa hsh her) $$ Hbody
      irevert H_l; unfold LUpd1 LUpd; iintro H_l
      ispecialize H_l $$ Hframe Hpool
      imod H_l with
        ⟨Hframe', Hpool', %a_sl, %he, %hlen, %hget, Hstate'⟩
      let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
      let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
      let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
      let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
      let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
      have hxf_eq := (endMutLoanLocalEnv_slice_eq sc.ctx elemTy elemTy' len σ env_exec a_sl hget he hlen).1
      irevert Hwp; rw [hxf_eq, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
      imod Hwp with Hψ
      imodintro; iframe Hframe' Hpool'; iexists env'; iframe Hψ Hstate'
    · ihave H_l := hooks.endMutLoanLocalUnsizeSymBTransport extPin₁ extPin₂ γt γf fr Ω Ω₁ Ω' env_exec wit h_loan h_bor ℓ
          elemTy elemTy' len σ v_out hloc hloan hbor hnotInShrLoan hnotInBor hcoerce hupd₁ huniqBor hupd₂
          (fun L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr hU hed hec hFa hsh her =>
            hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
              L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr hU hed hec hFa hsh her) $$ Hbody
      irevert H_l; unfold LUpd1 LUpd; iintro H_l
      ispecialize H_l $$ Hframe Hpool
      imod H_l with
        ⟨Hframe', Hpool', %a_sl, %he, %hlen, %hget, Hstate'⟩
      let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
      let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
      let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
      let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
      let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
      have hxf_eq := (endMutLoanLocalEnv_slice_eq sc.ctx elemTy elemTy' len σ env_exec a_sl hget he hlen).2
      irevert Hwp; rw [hxf_eq, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
      imod Hwp with Hψ
      imodintro; iframe Hframe' Hpool'; iexists env'; iframe Hψ Hstate'
  · have hne : ∀ elemTy len σ elemTy', ty = .array elemTy len →
        v_in ≠ .sym σ (.slice elemTy') ∧ v_in ≠ .symB σ (.slice elemTy') :=
      fun elemTy len σ elemTy' hty =>
        ⟨fun h => huns ⟨elemTy, len, σ, elemTy', hty, Or.inl h⟩,
         fun h => huns ⟨elemTy, len, σ, elemTy', hty, Or.inr h⟩⟩
    have hxf_eq := endMutLoanLocalEnv_pure_of_ne sc.ctx ty v_in env_exec hne
    irevert Hwp; rw [hxf_eq, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
    imod Hwp with Hψ
    ihave H_l := hooks.endMutLoanLocalPlainTransport extPin₁ extPin₂ γt γf fr Ω Ω₁ Ω' env_exec wit h_loan h_bor ℓ ty
      v_in v_out hloc hloan hbor hnotInShrLoan hnotInBor hvalid hcoerce hupd₁ huniqBor hupd₂ hne
      (fun L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr hU hed hec hFa hsh her =>
        hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
          L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr (fun _ h => hU ▸ h) hed hec hFa hsh her) $$ Hbody
    irevert H_l; unfold LUpd1 LUpd; iintro H_l
    ispecialize H_l $$ Hframe Hpool
    imod H_l with ⟨Hframe', Hpool', Hstate'⟩
    imodintro; iframe Hframe' Hpool'; iexists env_exec; iframe Hψ Hstate'

/-- Default-hook specialization of `ReorgOneWithEnv_endMutLoanLocal_sound_ext`. -/
theorem ReorgOneWithEnv_endMutLoanLocal_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : BorrowsB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ Ω' : SymState} {h_loan : SymLoanTarget} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    (hloc : h_loan.absId? = none)
    (hloan : h_loan.read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hnotInShrLoan : h_loan.insideLoanShr = false)
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hvalid : v_in.canEndMutBor = true)
    (hcoerce : coerceEndedMutVal ty v_in = some v_out)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
    (hupd₂ : h_loan.replaceWithVal? Ω₁ v_out = some Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (endMutLoanLocalEnv sc.ctx ty v_in env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env')) :=
  ReorgOneWithEnv_endMutLoanLocal_sound_ext sc hooks _ _ γt γf fr env_exec TermPost Ψ
    hloc hloan hbor hnotInShrLoan hnotInBor hvalid hcoerce hupd₁ huniqBor hupd₂
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

end EndMutLoanLocalSound

/-! ## Section 6: `ReorgOneWithEnv.endMutLoanAbs` Ghost-Step Soundness -/

section EndMutLoanAbsSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Step-0 `LUpd1` soundness for `ReorgOneWithEnv.endMutLoanAbs` (`[P1-RSB-1, 2]`, `[P1-12]`, `[P1.6]`, `[P1-Bor-1]`):
    generalized to arbitrary `C : SymValCtx` (`C.insideLoanShr = false`) without `absLoanShrFlat`,
    unpacking `a_l1` inside `LUpd1`. -/
theorem ReorgOneWithEnv_endMutLoanAbs_sound_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : BorrowsB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ Ω' : SymState} {aid : AbsId} {idx : Nat} {C : SymValCtx}
    {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hloan : (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hnotInShrLoan : (SymLoanTarget.absHole aid idx C).insideLoanShr = false)
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hvalid : v_in.canEndMutBor = true)
    (huniqLoan : Ω.UniqueAbsAt aid)
    (hplainAbs : v_in.isPlain = true)
    (hcoerce : coerceEndedMutVal ty v_in = some v_out)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
    (hupd₂ : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω₁ v_out = some Ω')
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_in ty a)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = L → S' = S → slotRes' = slotRes → U' = U → edges' = edges → ectx' = ectx →
      (∀ bid, bid ≠ aid → F_abs' bid = F_abs bid) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
        ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
      shrReqs' = shrReqs → extRet' = extRet →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    let xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx) := fun env =>
      match valOf env with
      | some a => pure (env.partialApplyKey aid (.loan ℓ) ty a)
      | none => Aeneas.ITree.ub "missing endMutLoan value"
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂)) := by
  intro xf
  unfold LUpd1 LUpd
  iintro Hstate Hwp Hframe Hpool
  icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hstate with ⟨%wit, Hbody⟩
  have hns_C : C.insideLoanShr = false := hnotInShrLoan
  ihave H_l := hooks.endMutLoanAbsTransport extPin₁ extPin₂ γt γf fr Ω Ω₁ Ω' env_exec wit aid idx C h_bor ℓ ty v_in v_out
      valOf hloan hns_C hbor hnotInBor hvalid huniqLoan hplainAbs hcoerce hupd₁ huniqBor hupd₂ hval
      (fun L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr hU hed hec hFa_ne hFa_b hsh her =>
        hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
          L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr hU hed hec hFa_ne hFa_b hsh her) $$ Hbody
  irevert H_l; unfold LUpd1 LUpd; iintro H_l
  ispecialize H_l $$ Hframe Hpool
  imod H_l with ⟨Hframe', Hpool', %a_l1, %hval_some, Hstate'⟩
  have hxf_eq : xf env_exec = pure (env_exec.partialApplyKey aid (.loan ℓ) ty a_l1) := by
    dsimp only [xf]; rw [hval_some]
  irevert Hwp; rw [hxf_eq, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
  imod Hwp with Hψ
  imodintro; iframe Hframe' Hpool'
  iexists (env_exec.partialApplyKey aid (.loan ℓ) ty a_l1)
  iframe Hψ Hstate'

/-- Default-hook specialization of `ReorgOneWithEnv_endMutLoanAbs_sound_ext`. -/
theorem ReorgOneWithEnv_endMutLoanAbs_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : BorrowsB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ Ω' : SymState} {aid : AbsId} {idx : Nat} {C : SymValCtx}
    {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (hloan : (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hnotInShrLoan : (SymLoanTarget.absHole aid idx C).insideLoanShr = false)
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hvalid : v_in.canEndMutBor = true)
    (huniqLoan : Ω.UniqueAbsAt aid)
    (hplainAbs : v_in.isPlain = true)
    (hcoerce : coerceEndedMutVal ty v_in = some v_out)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
    (hupd₂ : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω₁ v_out = some Ω')
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_in ty a) :
    let xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx) := fun env =>
      match valOf env with
      | some a => pure (env.partialApplyKey aid (.loan ℓ) ty a)
      | none => Aeneas.ITree.ub "missing endMutLoan value"
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env')) :=
  ReorgOneWithEnv_endMutLoanAbs_sound_ext sc hooks _ _ γt γf fr env_exec TermPost Ψ valOf
    hloan hbor hnotInShrLoan hnotInBor hvalid huniqLoan hplainAbs hcoerce hupd₁ huniqBor hupd₂ hval
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

end EndMutLoanAbsSound

/-! ## Section 7: Combined `M48` Borrow-Lifecycle Dispatcher -/

section BorrowsDispatcher

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Combined `M48` 0-step `LUpd1` dispatcher with explicit `extPin₁ → extPin₂ : CharonExtPinHook T GF sc`
    covering all 5 borrow-lifecycle `ReorgOneWithEnv` constructors (`[P1-Bor-1, 2]`, `[P1-RS-3]`). -/
theorem ReorgOneWithEnv_borrows_sound_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : BorrowsB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisBorrow :
      (∃ h_loan ℓ snap h1 h2 h3 h4 h5,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨Ω', _, ReorgOneWithEnv.endShrLoan (h_loan := h_loan) (ℓ := ℓ) (snap := snap) h1 h2 h3 h4 h5⟩) ∨
      (∃ h_bor v v_bot h1 h2 h3 h4,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨Ω', _, ReorgOneWithEnv.endShrBorHole (h_bor := h_bor) (v := v) (v_bot := v_bot) h1 h2 h3 h4⟩) ∨
      (∃ Ω₁ Ω₂ Ω₃ h_loan h_bor ℓ ty_bor ty_loan v v_bor h1 h2 hc h3 h4 h5 h6 h7 h8 h9 h10,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨Ω', _, ReorgOneWithEnv.activateResBor (Ω₁ := Ω₁) (Ω₂ := Ω₂) (Ω₃ := Ω₃)
            (h_loan := h_loan) (h_bor := h_bor) (ℓ := ℓ) (ty_bor := ty_bor) (ty_loan := ty_loan)
            (v := v) (v_bor := v_bor) h1 h2 hc h3 h4 h5 h6 h7 h8 h9 h10⟩) ∨
      (∃ Ω₁ h_loan h_bor ℓ ty v_in v_out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨Ω', _, ReorgOneWithEnv.endMutLoanLocal (Ω₁ := Ω₁) (h_loan := h_loan) (h_bor := h_bor)
            (ℓ := ℓ) (ty := ty) (v_in := v_in) (v_out := v_out) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩) ∨
      (∃ Ω₁ aid idx C h_bor ℓ ty v_in v_out,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨Ω', _, ReorgOneWithEnv.endMutLoanAbs (Ω₁ := Ω₁) (aid := aid) (idx := idx) (C := C)
            (h_bor := h_bor) (ℓ := ℓ) (ty := ty) (v_in := v_in) (v_out := v_out)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12⟩))
    (hExtPin : StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = L →
      (∀ ℓ_p, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_p ty ∈ B.entries) →
        S'.get? (L ℓ_p) = S.get? (L ℓ_p)) →
      (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
        S'.get? (L ℓ_now) = S.get? (L ℓ_now)) →
      (∀ r ∈ extRet, r ∈ extRet') →
      (∀ r ∈ extRet', S'.get? r.2.1 = S.get? r.2.1 ∧
        (r ∉ extRet → S'.get? r.2.1 = some r.2.2.2)) →
      (∀ ℓ_p, (∃ A₀ ∈ Ω.abs, A₀.canEnd = false ∧ ∃ sn, .loanShr ℓ_p sn ∈ A₀.entries) →
        (∃ A' ∈ Ω'.abs, A'.canEnd = false ∧ ∃ sn', .loanShr ℓ_p sn' ∈ A'.entries) ∨
        (∃ r ∈ extRet', r.2.1 = L ℓ_p ∧ (r.2.2.2.isScaledHi = true → r.2.2.1 = 1)) ∨
        ∃ pin, S.get? (L ℓ_p) = some pin ∧ pin.isCallRetHi = true) →
      slotRes' = slotRes →
      (∀ ℓ_p, U ℓ_p = none → U' ℓ_p = none) →
      edges' = edges → ectx' = ectx →
      ((Ω'.abs = Ω.abs ∧ F_abs' = F_abs) ∨
        (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
          ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
            (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id))) →
      (∀ id p, p ∈ shrReqs' id → p ∈ shrReqs id) →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂)) := by
  iintro Hstate Hwp
  icases CharonStateInterp_stateWF sc γt γf fr Ω env_exec extPin₁ $$ Hstate with ⟨%hwf, Hstate⟩
  have hExtPin' := hExtPin hwf
  irevert Hstate Hwp
  rcases hisBorrow with
    ⟨h_loan, ℓ, snap, h1, h2, h3, h4, h5, heq⟩ |
    ⟨h_bor, v, v_bot, h1, h2, h3, h4, heq⟩ |
    ⟨Ω₁, Ω₂, Ω₃, h_loan, h_bor, ℓ, ty_bor, ty_loan, v, v_bor, h1, h2, hc, h3, h4, h5, h6, h7, h8, h9, h10, heq⟩ |
    ⟨Ω₁, h_loan, h_bor, ℓ, ty, v_in, v_out, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, heq⟩ |
    ⟨Ω₁, aid, idx, C, h_bor, ℓ, ty, v_in, v_out, valOf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, heq⟩
  · cases heq
    refine ReorgOneWithEnv_endShrLoan_sound_ext sc hooks extPin₁ extPin₂ γt γf fr env_exec TermPost Ψ
      h1 h2 h3 h4 h5 ?_
    intro L S sr U ed ec Fa sh er L' S' sr' U' ed' ec' Fa' sh' er'
      hL _ hS_b hS_n hS_ret hsr hU hed hec hFa hsh her hret_abs
    exact hExtPin' L S sr U ed ec Fa sh er L' S' sr' U' ed' ec' Fa' sh' er'
      hL hS_b hS_n her hS_ret
      (fun ℓ_p ⟨A₀, hA₀, hc₀, sn, hsn⟩ =>
        rb_abs_loanShr_pres_of_replace h1 h4 h5 hret_abs ℓ_p A₀ hA₀ hc₀ ⟨sn, hsn⟩)
      hsr (fun _ hu => hU ▸ hu) hed hec (Or.inr hFa) hsh
  · cases heq
    have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq h4
    refine ReorgOneWithEnv_endShrBorHole_sound_ext sc hooks extPin₁ extPin₂ γt γf fr env_exec TermPost Ψ
      h1 h2 h3 h4 ?_
    intro L S sr U ed ec Fa sh er L' S' sr' U' ed' ec' Fa' sh' er'
      hL hS hsr hU hed hec hFa hsh her
    exact hExtPin' L S sr U ed ec Fa sh er L' S' sr' U' ed' ec' Fa' sh' er'
      hL (fun _ _ => congrFun (congrArg ShrLoanPin.get? hS) _) (fun _ _ => congrFun (congrArg ShrLoanPin.get? hS) _)
      (fun _ hr => her ▸ hr) (fun _ hr => ⟨congrFun (congrArg ShrLoanPin.get? hS) _, fun h => absurd (her ▸ hr) h⟩)
      (fun _ ⟨A₀, hA₀, hc₀, sn, hsn⟩ => Or.inl ⟨A₀, habs ▸ hA₀, hc₀, sn, hsn⟩)
      hsr (fun _ hu => hU ▸ hu) hed hec (Or.inl ⟨habs, hFa⟩) (fun _ _ hp => hsh ▸ hp)
  · cases heq
    refine ReorgOneWithEnv_activateResBor_sound_ext sc hooks extPin₁ extPin₂ γt γf fr env_exec TermPost Ψ
      h1 h2 h3 h4 h5 hc h6 h7 h8 h9 h10 ?_
    intro L S sr U ed ec Fa sh er L' S' sr' U' ed' ec' Fa' sh' er'
      hL _ hS_b hS_n hS_ret hsr hU hed hec hFa hsh her
    have habs : Ω'.abs = Ω.abs := (SymHole.write?_abs_eq h10).trans (SymHole.write?_abs_eq h9)
    exact hExtPin' L S sr U ed ec Fa sh er L' S' sr' U' ed' ec' Fa' sh' er'
      hL hS_b hS_n (fun _ hr => her ▸ hr) (fun r hr => ⟨hS_ret r hr, fun h => absurd (her ▸ hr) h⟩)
      (fun _ ⟨A₀, hA₀, hc₀, sn, hsn⟩ => Or.inl ⟨A₀, habs ▸ hA₀, hc₀, sn, hsn⟩)
      hsr (fun _ hu => hU ▸ hu) hed hec (Or.inl ⟨habs, hFa⟩) (fun _ _ hp => hsh ▸ hp)
  · cases heq
    refine ReorgOneWithEnv_endMutLoanLocal_sound_ext sc hooks extPin₁ extPin₂ γt γf fr env_exec TermPost Ψ
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ?_
    intro L S sr U ed ec Fa sh er L' S' sr' U' ed' ec' Fa' sh' er'
      hL hS hsr hU hed hec hFa hsh her
    have habs : Ω'.abs = Ω.abs := by
      have ha1 := SymHole.write?_abs_eq h8
      cases h_lt : h_loan with
      | symHole sh => rw [← ha1]; exact SymHole.write?_abs_eq (h_lt ▸ h10)
      | absHole aid _ _ => simp [h_lt, SymLoanTarget.absId?] at h1
    exact hExtPin' L S sr U ed ec Fa sh er L' S' sr' U' ed' ec' Fa' sh' er'
      hL (fun _ _ => congrFun (congrArg ShrLoanPin.get? hS) _) (fun _ _ => congrFun (congrArg ShrLoanPin.get? hS) _)
      (fun _ hr => her ▸ hr) (fun _ hr => ⟨congrFun (congrArg ShrLoanPin.get? hS) _, fun h => absurd (her ▸ hr) h⟩)
      (fun _ ⟨A₀, hA₀, hc₀, sn, hsn⟩ => Or.inl ⟨A₀, habs ▸ hA₀, hc₀, sn, hsn⟩)
      hsr hU hed hec (Or.inl ⟨habs, hFa⟩) (fun _ _ hp => hsh ▸ hp)
  · cases heq
    have hres := ReorgOneWithEnv_endMutLoanAbs_sound_ext sc hooks extPin₁ extPin₂ γt γf fr env_exec TermPost Ψ
      valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (by
      intro L S sr U ed ec Fa sh er L' S' sr' U' ed' ec' Fa' sh' er'
        hL hS hsr hU hed hec _ hFa_b hsh her
      have h1' : (SymLoanTarget.absHole aid idx C).read? Ω₁ = some (.loanMut ℓ ty) := by
        simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq h9] using h1
      have huniq₁ : Ω₁.UniqueAbsAt aid := by simpa [SymState.UniqueAbsAt, SymHole.write?_abs_eq h9] using h6
      have habs₁ : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq h9
      refine hExtPin' L S sr U ed ec Fa sh er L' S' sr' U' ed' ec' Fa' sh' er'
        hL (fun _ _ => congrFun (congrArg ShrLoanPin.get? hS) _) (fun _ _ => congrFun (congrArg ShrLoanPin.get? hS) _)
        (fun _ hr => her ▸ hr) (fun _ hr => ⟨congrFun (congrArg ShrLoanPin.get? hS) _, fun h => absurd (her ▸ hr) h⟩)
        (fun ℓ_p ⟨A₀, hA₀, hc₀, sn, hsn⟩ => Or.inl (by
          by_cases hC : C = .hole
          · subst hC
            exact rb_abs_loanShr_pres_of_replace_hole_loanMut huniq₁ h1' h11 ℓ_p A₀ (habs₁ ▸ hA₀) hc₀ ⟨sn, hsn⟩
          · exact rb_abs_loanShr_pres_of_replace_nonHole huniq₁ hC h11 ℓ_p A₀ (habs₁ ▸ hA₀) hc₀ ⟨sn, hsn⟩))
        hsr (fun _ hu => hU ▸ hu) hed hec (Or.inr hFa_b) (fun _ _ hp => hsh ▸ hp))
    iintro Hst Hwp; ihave Hres := hres $$ Hst; iapply Hres; dsimp only; cases valOf env_exec <;> iexact Hwp

/-- Combined `M48` uniform 0-step `LUpd1` dispatcher covering all 5 borrow-lifecycle
    `ReorgOneWithEnv` constructors (including nested `endShrLoan` with `insideLoanShr = true`!). -/
theorem ReorgOneWithEnv_borrows_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : BorrowsB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisBorrow :
      (∃ h_loan ℓ snap h1 h2 h3 h4 h5,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨Ω', _, ReorgOneWithEnv.endShrLoan (h_loan := h_loan) (ℓ := ℓ) (snap := snap) h1 h2 h3 h4 h5⟩) ∨
      (∃ h_bor v v_bot h1 h2 h3 h4,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨Ω', _, ReorgOneWithEnv.endShrBorHole (h_bor := h_bor) (v := v) (v_bot := v_bot) h1 h2 h3 h4⟩) ∨
      (∃ Ω₁ Ω₂ Ω₃ h_loan h_bor ℓ ty_bor ty_loan v v_bor h1 h2 hc h3 h4 h5 h6 h7 h8 h9 h10,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨Ω', _, ReorgOneWithEnv.activateResBor (Ω₁ := Ω₁) (Ω₂ := Ω₂) (Ω₃ := Ω₃)
            (h_loan := h_loan) (h_bor := h_bor) (ℓ := ℓ) (ty_bor := ty_bor) (ty_loan := ty_loan)
            (v := v) (v_bor := v_bor) h1 h2 hc h3 h4 h5 h6 h7 h8 h9 h10⟩) ∨
      (∃ Ω₁ h_loan h_bor ℓ ty v_in v_out h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨Ω', _, ReorgOneWithEnv.endMutLoanLocal (Ω₁ := Ω₁) (h_loan := h_loan) (h_bor := h_bor)
            (ℓ := ℓ) (ty := ty) (v_in := v_in) (v_out := v_out) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩) ∨
      (∃ Ω₁ aid idx C h_bor ℓ ty v_in v_out,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨Ω', _, ReorgOneWithEnv.endMutLoanAbs (Ω₁ := Ω₁) (aid := aid) (idx := idx) (C := C)
            (h_bor := h_bor) (ℓ := ℓ) (ty := ty) (v_in := v_in) (v_out := v_out)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12⟩)) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env')) :=
  ReorgOneWithEnv_borrows_sound_ext sc hooks _ _ γt γf fr env_exec TermPost Ψ hstep hisBorrow
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

end BorrowsDispatcher

/-! ## Section 8: Silent Kernel Sanity Canaries (`private example`) -/

section BorrowCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example (sc : CharonStateCtx T GF Eff pc krate fd) (hooks : BorrowsB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (h1 : h_loan.read? Ω = some (.loanShr ℓ snap))
    (h2 : ¬ Ω.containsBorrowShrRes ℓ) (h3 : snap.containsLoan ℓ = false)
    (h4 : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (h5 : h_loan.replaceWithVal? Ω snap = some Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (Pure.pure env_exec : _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env')) :=
  ReorgOneWithEnv_endShrLoan_sound sc hooks γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5

private example (sc : CharonStateCtx T GF Eff pc krate fd) (hooks : BorrowsB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ Ω' : SymState} {aid : AbsId} {idx : Nat} {C : SymValCtx}
    {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty))
    (h1 : (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanMut ℓ ty))
    (h2 : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (h3 : (SymLoanTarget.absHole aid idx C).insideLoanShr = false)
    (h4 : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (h5 : v_in.canEndMutBor = true) (h6 : Ω.UniqueAbsAt aid) (h7 : v_in.isPlain = true)
    (h8 : coerceEndedMutVal ty v_in = some v_out)
    (h9 : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁) (h10 : ¬ Ω₁.containsBorrowMut ℓ)
    (h11 : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω₁ v_out = some Ω')
    (h12 : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_in ty a) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match valOf env_exec with
       | some a => (Pure.pure (env_exec.partialApplyKey aid (.loan ℓ) ty a) : _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
       | none => Aeneas.ITree.ub "missing endMutLoan value") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env')) :=
  ReorgOneWithEnv_endMutLoanAbs_sound sc hooks γt γf fr env_exec TermPost Ψ valOf
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

end BorrowCanaries

end Aeneas.IrisWP
