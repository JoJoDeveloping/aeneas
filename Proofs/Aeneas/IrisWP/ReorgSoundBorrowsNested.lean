/-
  Phase-2 Soundness of Nested `ReorgOneWithEnv.endShrLoan` (`h_loan.insideLoanShr = true`)
  (`Aeneas.IrisWP.ReorgSoundBorrowsNested`, companion to `ReorgSoundBorrows` / `M48`, `[P1.3]` & `[P1-RSB-3]`).

  Closes `ReorgRemainingLeafHandlers.endShrLoanNested_sound` (`ReorgSound.lean`) with zero
  flatness/plainness assumptions (`absLoanShrFlat` not required):
  - **Section 1 (`NestedEndShrPure`)**:
      `SymValCtx.insideLoanShr_exists_outer` decomposes any `C.insideLoanShr = true` as
      `C_out.comp (.loanShr ℓ_out C_in)` with `C_out.insideLoanShr = false`, yielding exact
      `SymHole` / `SymLoanTarget` read/write equations (`snap_out = C_in.plug (.loanShr ℓ snap)`
      ↦ `snap_out' = C_in.plug snap`), `allLoans` / `hasLoanMutAt` / `containsBorrowShrRes`
      anti-monotonicity, and `ExtRootLoanMapInj` preservation.
  - **Section 2 (`NestedEndShrLedgerAndHooks`)**:
      Concrete `LocalShrLoanLedgerEntry` / `LocalShrLoanLedger` / `AbsShrLoanLedger` enclosing
      `e_b.snap` updates when an inner `.loanShr ℓ_a snap_a` is ended inside an outer
      `.loanShr ℓ_b snap_b` (handling `LocalShrLoanLedger` removal of `e_a`, updating all
      enclosing `e_b.snap` entries via `C_in.plug snap_a`, and updating `e_b.ownSnapRel` /
      `e_b.unshareWand` inside `NestedEndShrB3aHooks`), plus 9-field `CharonExtPinHook`.
  - **Section 3 (`ReorgOneWithEnv_endShrLoanNested_sound`)**:
      `ReorgOneWithEnv_endShrLoanNested_sound_ext` (with `extPin₁ → extPin₂`) and default-hook
      `ReorgOneWithEnv_endShrLoanNested_sound` matching `ReorgRemainingLeafHandlers.endShrLoanNested_sound`,
      plus silent kernel sanity canaries.
-/
import Proofs.Aeneas.IrisWP.ReorgSoundBorrows
import Proofs.Aeneas.Sym.SemanticsITreeStmts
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

/-! ## Section 1: Pure `insideLoanShr = true` Decomposition & `ExtRootLoanMapInj` -/

section NestedEndShrPure

theorem SymValCtx.insideLoanShr_exists_outer :
    ∀ (C : SymValCtx), C.insideLoanShr = true →
      ∃ (C_out C_in : SymValCtx) (ℓ_out : LLBC.Loan),
        C_out.insideLoanShr = false ∧ C = C_out.comp (.loanShr ℓ_out C_in)
  | .hole, h => by simp [SymValCtx.insideLoanShr] at h
  | .loanShr ℓ_out C_in, _ => ⟨.hole, C_in, ℓ_out, rfl, rfl⟩
  | .tuple pre C post, h => by
    obtain ⟨C_out, C_in, ℓ_out, hns, rfl⟩ :=
      SymValCtx.insideLoanShr_exists_outer C (by simpa [SymValCtx.insideLoanShr] using h)
    exact ⟨.tuple pre C_out post, C_in, ℓ_out, hns, rfl⟩
  | .variant tid vid d pre C post, h => by
    obtain ⟨C_out, C_in, ℓ_out, hns, rfl⟩ :=
      SymValCtx.insideLoanShr_exists_outer C (by simpa [SymValCtx.insideLoanShr] using h)
    exact ⟨.variant tid vid d pre C_out post, C_in, ℓ_out, hns, rfl⟩
  | .array et pre C post, h => by
    obtain ⟨C_out, C_in, ℓ_out, hns, rfl⟩ :=
      SymValCtx.insideLoanShr_exists_outer C (by simpa [SymValCtx.insideLoanShr] using h)
    exact ⟨.array et pre C_out post, C_in, ℓ_out, hns, rfl⟩
  | .slice et pre C post, h => by
    obtain ⟨C_out, C_in, ℓ_out, hns, rfl⟩ :=
      SymValCtx.insideLoanShr_exists_outer C (by simpa [SymValCtx.insideLoanShr] using h)
    exact ⟨.slice et pre C_out post, C_in, ℓ_out, hns, rfl⟩
  | .box C, h => by
    obtain ⟨C_out, C_in, ℓ_out, hns, rfl⟩ :=
      SymValCtx.insideLoanShr_exists_outer C (by simpa [SymValCtx.insideLoanShr] using h)
    exact ⟨.box C_out, C_in, ℓ_out, hns, rfl⟩
  | .borrowMut ℓ' C, h => by
    obtain ⟨C_out, C_in, ℓ_out, hns, rfl⟩ :=
      SymValCtx.insideLoanShr_exists_outer C (by simpa [SymValCtx.insideLoanShr] using h)
    exact ⟨.borrowMut ℓ' C_out, C_in, ℓ_out, hns, rfl⟩

/-- Replace only the context of a `SymHole` (`localHole` or `anonHole`). -/
def _root_.Aeneas.Sym.SymHole.withCtx (h : SymHole) (C : SymValCtx) : SymHole :=
  match h with
  | .localHole x _ => .localHole x C
  | .anonHole u _ => .anonHole u C

@[simp] theorem _root_.Aeneas.Sym.SymHole.withCtx_ctx (h : SymHole) (C : SymValCtx) : (h.withCtx C).ctx = C := by
  cases h <;> rfl

@[simp] theorem _root_.Aeneas.Sym.SymHole.withCtx_insideLoanShr (h : SymHole) (C : SymValCtx) :
    (h.withCtx C).insideLoanShr = C.insideLoanShr := by
  cases h <;> rfl

theorem SymHole.read?_withCtx_comp {Ω : SymState} {h : SymHole} {C_out C_in : SymValCtx} {v_hole : SymVal}
    (hctx : h.ctx = C_out.comp C_in) (hr : h.read? Ω = some v_hole) :
    (h.withCtx C_out).read? Ω = some (C_in.plug v_hole) := by
  cases h with
  | localHole x C =>
    dsimp only [SymHole.ctx] at hctx; subst hctx
    simp only [SymHole.read?, SymHole.withCtx] at hr ⊢
    cases hx : Ω.getLocal? x <;> simp only [hx] at hr ⊢ <;> try contradiction
    rename_i s; cases s <;> simp only at hr ⊢ <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hr
    rw [hr, SymValCtx.plug_comp, SymValCtx.extract?_plug]
  | anonHole u C =>
    dsimp only [SymHole.ctx] at hctx; subst hctx
    simp only [SymHole.read?, SymHole.withCtx] at hr ⊢
    cases hu : Ω.getAnon? u <;> simp only [hu] at hr ⊢ <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hr
    rw [hr, SymValCtx.plug_comp, SymValCtx.extract?_plug]

theorem SymHole.write?_withCtx_comp {Ω Ω' : SymState} {h : SymHole} {C_out C_in : SymValCtx} {w : SymVal}
    (hctx : h.ctx = C_out.comp C_in) (hw : h.write? Ω w = some Ω') :
    (h.withCtx C_out).write? Ω (C_in.plug w) = some Ω' := by
  cases h with
  | localHole x C =>
    dsimp only [SymHole.ctx] at hctx; subst hctx
    simp only [SymHole.write?, SymHole.withCtx] at hw ⊢
    cases hx : Ω.getLocal? x <;> simp only [hx] at hw ⊢ <;> try contradiction
    rename_i s; cases s <;> simp only at hw ⊢ <;> try contradiction
    rename_i v_root
    cases hex : (C_out.comp C_in).extract? v_root with
    | none => simp [hex] at hw
    | some v_old =>
      rw [SymValCtx.extract?_eq_some_iff] at hex
      have hex₁ : (C_out.comp C_in).extract? v_root = some v_old := by
        rw [hex, SymValCtx.extract?_plug]
      have hex₂ : C_out.extract? v_root = some (C_in.plug v_old) := by
        rw [hex, SymValCtx.plug_comp, SymValCtx.extract?_plug]
      simp only [hex₁, Option.isSome_some, ↓reduceIte] at hw
      simp only [hex₂, Option.isSome_some, ↓reduceIte]
      rw [SymValCtx.plug_comp] at hw
      exact hw
  | anonHole u C =>
    dsimp only [SymHole.ctx] at hctx; subst hctx
    simp only [SymHole.write?, SymHole.withCtx] at hw ⊢
    cases hu : Ω.getAnon? u <;> simp only [hu] at hw ⊢ <;> try contradiction
    rename_i v_root
    cases hex : (C_out.comp C_in).extract? v_root with
    | none => simp [hex] at hw
    | some v_old =>
      rw [SymValCtx.extract?_eq_some_iff] at hex
      have hex₁ : (C_out.comp C_in).extract? v_root = some v_old := by
        rw [hex, SymValCtx.extract?_plug]
      have hex₂ : C_out.extract? v_root = some (C_in.plug v_old) := by
        rw [hex, SymValCtx.plug_comp, SymValCtx.extract?_plug]
      simp only [hex₁, Option.isSome_some, ↓reduceIte] at hw
      simp only [hex₂, Option.isSome_some, ↓reduceIte]
      rw [SymValCtx.plug_comp] at hw
      exact hw

/-- Decompose any nested `h : SymHole` (`h.insideLoanShr = true`) reading `.loanShr ℓ snap` into
    its outermost non-nested host `h_out` (`h_out.insideLoanShr = false`) reading `.loanShr ℓ_out (C_in.plug (.loanShr ℓ snap))`. -/
theorem SymHole.read?_insideLoanShr_exists_outer {Ω Ω' : SymState} {h : SymHole} {ℓ : LLBC.Loan} {snap : SymVal}
    (hr : h.read? Ω = some (.loanShr ℓ snap)) (hins : h.insideLoanShr = true)
    (hw : h.write? Ω snap = some Ω') :
    ∃ (h_out : SymHole) (C_in : SymValCtx) (ℓ_out : LLBC.Loan),
      h_out.insideLoanShr = false ∧
      h.ctx = h_out.ctx.comp (.loanShr ℓ_out C_in) ∧
      h_out.read? Ω = some (.loanShr ℓ_out (C_in.plug (.loanShr ℓ snap))) ∧
      h_out.write? Ω (.loanShr ℓ_out (C_in.plug snap)) = some Ω' := by
  have hc_ins : h.ctx.insideLoanShr = true := by cases h <;> exact hins
  obtain ⟨C_out, C_in, ℓ_out, hns_out, hcomp⟩ := SymValCtx.insideLoanShr_exists_outer h.ctx hc_ins
  refine ⟨h.withCtx C_out, C_in, ℓ_out, ?_, ?_, ?_, ?_⟩
  · simp [hns_out]
  · simp [hcomp]
  · exact SymHole.read?_withCtx_comp hcomp hr
  · simpa [SymValCtx.plug] using SymHole.write?_withCtx_comp hcomp hw

theorem nested_containsLoan_sub_plug (C : SymValCtx) (w v : SymVal) :
    (∀ ℓ₀, w.containsLoan ℓ₀ = true → v.containsLoan ℓ₀ = true) →
    ∀ ℓ₀, (C.plug w).containsLoan ℓ₀ = true → (C.plug v).containsLoan ℓ₀ = true := by
  intro hsub ℓ₀ hc
  have hm := (mem_loansInVal_iff ℓ₀ (C.plug w)).mpr hc
  have hm' := (mem_loansInVal_plug C w ℓ₀).mp hm
  refine (mem_loansInVal_iff ℓ₀ (C.plug v)).mp ((mem_loansInVal_plug C v ℓ₀).mpr ?_)
  rcases hm' with hctx | hw_m
  · exact Or.inl hctx
  · exact Or.inr ((mem_loansInVal_iff ℓ₀ v).mpr (hsub ℓ₀ ((mem_loansInVal_iff ℓ₀ w).mp hw_m)))

theorem nested_containsBorrowShrRes_sub_plug (C : SymValCtx) (ℓ ℓ_r : LLBC.Loan) (snap : SymVal) :
    (C.plug snap).containsBorrowShrRes ℓ_r = true →
    (C.plug (.loanShr ℓ snap)).containsBorrowShrRes ℓ_r = true := by
  intro hc
  induction C with
  | hole => simpa [SymValCtx.plug, SymVal.containsBorrowShrRes] using hc
  | box C ih | borrowMut _ C ih | loanShr _ C ih =>
    simp only [SymValCtx.plug, SymVal.containsBorrowShrRes] at hc ⊢; exact ih hc
  | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
    simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach,
      true_and, Subtype.exists, List.mem_append, List.mem_cons] at hc ⊢
    rcases hc with ⟨x, hx | rfl | hx, hcx⟩
    · exact ⟨x, Or.inl hx, hcx⟩
    · exact ⟨C.plug (.loanShr ℓ snap), Or.inr (Or.inl rfl), ih hcx⟩
    · exact ⟨x, Or.inr (Or.inr hx), hcx⟩

/-- `SymLoanTarget` read/replace decomposition when `h_loan.insideLoanShr = true`. -/
theorem SymLoanTarget.read?_insideLoanShr_cases {Ω Ω' : SymState}
    {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (hr : h_loan.read? Ω = some (.loanShr ℓ snap)) (hins : h_loan.insideLoanShr = true)
    (hw : h_loan.replaceWithVal? Ω snap = some Ω') :
    (∃ (h : SymHole) (h_out : SymHole) (C_in : SymValCtx) (ℓ_out : LLBC.Loan),
      h_loan = .symHole h ∧ h_out.insideLoanShr = false ∧
      h.ctx = h_out.ctx.comp (.loanShr ℓ_out C_in) ∧
      h_out.read? Ω = some (.loanShr ℓ_out (C_in.plug (.loanShr ℓ snap))) ∧
      h_out.write? Ω (.loanShr ℓ_out (C_in.plug snap)) = some Ω') ∨
    (∃ (aid : AbsId) (idx : Nat) (C C_out C_in : SymValCtx) (ℓ_out : LLBC.Loan)
      (A : RegionAbs) (e : AbsProjEntry) (v_root : SymVal),
      h_loan = .absHole aid idx C ∧ Ω.findAbs? aid = some A ∧ A.entries[idx]? = some e ∧
      e.loanVal? = some v_root ∧ C_out.insideLoanShr = false ∧
      C = C_out.comp (.loanShr ℓ_out C_in) ∧
      v_root = C_out.plug (.loanShr ℓ_out (C_in.plug (.loanShr ℓ snap))) ∧
      (∀ e' : AbsProjEntry,
        (match e, C.plug snap with
         | .loanMut _ _, .loanMut ℓ' ty' => some (.loanMut ℓ' ty')
         | .borrowMut _ _, .borrowMut ℓ' val' => some (.borrowMut ℓ' val')
         | .loanShr _ _, .loanShr ℓ' snap' => some (.loanShr ℓ' snap')
         | .borrowShr _ _, .borrowShr ℓ' ty' => some (.borrowShr ℓ' ty')
         | _, _ => none) = some e' →
        Ω' = Ω.updateAbsEntries aid (A.entries.set idx e'))) := by
  cases h_loan with
  | symHole h =>
    obtain ⟨h_out, C_in, ℓ_out, hns_out, hcomp, hro, hwo⟩ :=
      SymHole.read?_insideLoanShr_exists_outer hr hins hw
    exact Or.inl ⟨h, h_out, C_in, ℓ_out, rfl, hns_out, hcomp, hro, hwo⟩
  | absHole aid idx C =>
    simp only [SymLoanTarget.read?] at hr
    cases hfa : Ω.findAbs? aid with | none => simp [hfa] at hr | some A =>
    simp only [hfa] at hr; cases he : A.entries[idx]? with | none => simp [he] at hr | some e =>
    simp only [he] at hr; cases hlv : e.loanVal? with | none => simp [hlv] at hr | some v_root =>
    simp only [hlv, Option.bind_some] at hr
    obtain ⟨C_out, C_in, ℓ_out, hns_out, hcomp⟩ := SymValCtx.insideLoanShr_exists_outer C hins
    have hvr : v_root = C_out.plug (.loanShr ℓ_out (C_in.plug (.loanShr ℓ snap))) := by
      rw [SymValCtx.extract?_eq_some_iff] at hr; rw [hr, hcomp, SymValCtx.plug_comp]; rfl
    refine Or.inr ⟨aid, idx, C, C_out, C_in, ℓ_out, A, e, v_root, rfl, hfa, he, hlv, hns_out, hcomp, hvr, ?_⟩
    intro e' he'
    simp only [SymLoanTarget.replaceWithVal?, hfa, he, hlv] at hw
    have hex_is : (C.extract? v_root).isSome = true := by rw [hr]; rfl
    rw [hex_is] at hw
    cases C with
    | hole => simp [SymLoanTarget.insideLoanShr, SymValCtx.insideLoanShr] at hins
    | _ =>
      dsimp only at hw
      rcases Option.map_eq_some_iff.mp hw with ⟨e₀, he₀, rfl⟩
      congr 2
      split at he₀ <;> cases he₀ <;> (try exact (by simp_all))
      all_goals (split at he' <;> cases he' <;> simp_all)

private theorem rbn_symHole_write?_dest {Ω Ω₁ : SymState} {h : SymHole} {v_old w : SymVal}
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

private theorem rbn_containsLoanMut_sub (C : SymValCtx) (v_old w : SymVal) (ℓ₀ : LLBC.Loan)
    (hsub : ∀ ℓ₁, w.containsLoanMut ℓ₁ = true → v_old.containsLoanMut ℓ₁ = true)
    (hc : (C.plug w).containsLoanMut ℓ₀ = true) :
    (C.plug v_old).containsLoanMut ℓ₀ = true := by
  induction C with
  | hole => exact hsub ℓ₀ hc
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [SymValCtx.plug, SymVal.containsLoanMut] at hc ⊢; exact ih hc
  | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
    simp only [SymValCtx.plug, SymVal.containsLoanMut, List.any_eq_true, List.mem_attach, true_and,
      Subtype.exists, List.mem_append, List.mem_cons] at hc ⊢
    rcases hc with ⟨x, hx | rfl | hx, hcx⟩
    · exact ⟨x, Or.inl hx, hcx⟩
    · exact ⟨_, Or.inr (Or.inl rfl), ih hcx⟩
    · exact ⟨x, Or.inr (Or.inr hx), hcx⟩

private theorem rbn_containsBorrowMut_sub (C : SymValCtx) (v_old w : SymVal) (ℓ₀ : LLBC.Loan)
    (hsub : ∀ ℓ₁, w.containsBorrowMut ℓ₁ = true → v_old.containsBorrowMut ℓ₁ = true)
    (hc : (C.plug w).containsBorrowMut ℓ₀ = true) :
    (C.plug v_old).containsBorrowMut ℓ₀ = true := by
  induction C with
  | hole => exact hsub ℓ₀ hc
  | box _ ih =>
    simp only [SymValCtx.plug, SymVal.containsBorrowMut] at hc ⊢; exact ih hc
  | loanShr _ _ ih =>
    simp only [SymValCtx.plug, SymVal.containsBorrowMut] at hc ⊢; exact ih hc
  | borrowMut _ _ ih =>
    simp only [SymValCtx.plug, SymVal.containsBorrowMut, Bool.or_eq_true] at hc ⊢
    rcases hc with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (ih h2)
  | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
    simp only [SymValCtx.plug, SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and,
      Subtype.exists, List.mem_append, List.mem_cons] at hc ⊢
    rcases hc with ⟨x, hx | rfl | hx, hcx⟩
    · exact ⟨x, Or.inl hx, hcx⟩
    · exact ⟨_, Or.inr (Or.inl rfl), ih hcx⟩
    · exact ⟨x, Or.inr (Or.inr hx), hcx⟩

private theorem rbn_write?_locals_eq_of_anon {Ω Ω' : SymState}
    {u : LLBC.Unnamed} {C : SymValCtx} {w : SymVal}
    (hw : (SymHole.anonHole u C).write? Ω w = some Ω') : Ω'.locals = Ω.locals := by
  simp only [SymHole.write?] at hw
  cases hu : Ω.getAnon? u <;> simp [hu] at hw
  rcases hw with ⟨_, rfl⟩; rfl

private theorem rbn_write?_anons_eq_of_local {Ω Ω' : SymState}
    {x : LocalId} {C : SymValCtx} {w : SymVal}
    (hw : (SymHole.localHole x C).write? Ω w = some Ω') : Ω'.anons = Ω.anons := by
  simp only [SymHole.write?] at hw
  cases hx : Ω.getLocal? x <;> simp [hx] at hw
  rename_i s; cases s <;> simp at hw
  rcases hw with ⟨_, rfl⟩; rfl

/-- Phase-2 `ExtRootLoanMapInj` preservation across nested `endShrLoan` (`insideLoanShr = true`). -/
theorem ExtRootLoanMapInj_endShrLoanNested
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {sglob : StaticGlobalEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (hinj : ExtRootLoanMapInj ext Ω sglob L)
    (hloan : h_loan.read? Ω = some (.loanShr ℓ snap))
    (hins : h_loan.insideLoanShr = true)
    (huniq : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hupd : h_loan.replaceWithVal? Ω snap = some Ω') :
    ExtRootLoanMapInj ext Ω' sglob L := by
  have hstat_eq : Ω'.staticLoans = Ω.staticLoans := SymLoanTarget.replaceWithVal?_staticLoans_eq hupd
  have h_ctx_loanShr : ∀ (C : SymValCtx) (v_old w : SymVal) (ℓ₀ : LLBC.Loan),
      (∀ ℓ₁, w.containsLoanShr ℓ₁ = true → v_old.containsLoanShr ℓ₁ = true) →
      ∀ (C' : SymValCtx) (sn' : SymVal),
        C'.extract? (C.plug w) = some (.loanShr ℓ₀ sn') →
        ∃ (C_old : SymValCtx) (sn_old : SymVal), C_old.extract? (C.plug v_old) = some (.loanShr ℓ₀ sn_old) := by
    intro C v_old w ℓ₀ hsub C' sn' hex
    rw [SymValCtx.extract?_eq_some_iff] at hex
    have h1 : (C.plug w).containsLoanShr ℓ₀ = true := by
      suffices ∀ C' : SymValCtx, (C'.plug (.loanShr ℓ₀ sn')).containsLoanShr ℓ₀ = true from by
        rw [hex]; exact this C'
      intro C'; induction C' with
      | hole => simp [SymValCtx.plug, SymVal.containsLoanShr]
      | box _ ih | borrowMut _ _ ih => simpa [SymValCtx.plug, SymVal.containsLoanShr] using ih
      | loanShr _ _ ih => simp [SymValCtx.plug, SymVal.containsLoanShr, ih]
      | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
        simp only [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, by simp, ih⟩
    have h2 : (C.plug v_old).containsLoanShr ℓ₀ = true := by
      suffices ∀ C : SymValCtx, (C.plug w).containsLoanShr ℓ₀ = true → (C.plug v_old).containsLoanShr ℓ₀ = true from
        this C h1
      intro C h1; induction C with
      | hole => exact hsub ℓ₀ h1
      | box _ ih | borrowMut _ _ ih =>
        simp only [SymValCtx.plug, SymVal.containsLoanShr] at h1 ⊢; exact ih h1
      | loanShr _ _ ih => simp only [SymValCtx.plug, SymVal.containsLoanShr, Bool.or_eq_true] at h1 ⊢; exact h1.imp id ih
      | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
        simp only [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists,
          List.mem_append, List.mem_cons] at h1 ⊢
        rcases h1 with ⟨x, hx | rfl | hx, hc⟩
        · exact ⟨x, Or.inl hx, hc⟩
        · exact ⟨_, Or.inr (Or.inl rfl), ih hc⟩
        · exact ⟨x, Or.inr (Or.inr hx), hc⟩
    suffices ∀ v_p : SymVal, v_p.containsLoanShr ℓ₀ = true →
        ∃ (C_old : SymValCtx) (sn_old : SymVal), C_old.extract? v_p = some (.loanShr ℓ₀ sn_old) from
      this (C.plug v_old) h2
    intro v_p h2; induction v_p using SymVal.ind with
    | loanShr ℓ' sn' ih =>
      simp only [SymVal.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at h2
      rcases h2 with rfl | h2'; exact ⟨.hole, sn', rfl⟩
      obtain ⟨C₁, sn₁, he₁⟩ := ih h2'; exact ⟨.loanShr ℓ' C₁, sn₁, by simpa [SymValCtx.extract?] using he₁⟩
    | borrowMut ℓ' _ ih => obtain ⟨C₁, sn₁, he₁⟩ := ih (by simpa [SymVal.containsLoanShr] using h2); exact ⟨.borrowMut ℓ' C₁, sn₁, by simpa [SymValCtx.extract?] using he₁⟩
    | box _ ih => obtain ⟨C₁, sn₁, he₁⟩ := ih (by simpa [SymVal.containsLoanShr] using h2); exact ⟨.box C₁, sn₁, by simpa [SymValCtx.extract?] using he₁⟩
    | tuple fs ih =>
      rw [SymVal.containsLoanShr, List.any_eq_true] at h2; rcases h2 with ⟨⟨f, hf⟩, _, hcf⟩
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C₁, sn₁, he₁⟩ := ih f hf hcf
      exact ⟨.tuple pre C₁ post, sn₁, by simp [SymValCtx.extract?, he₁]⟩
    | variant tid vid d fs ih =>
      rw [SymVal.containsLoanShr, List.any_eq_true] at h2; rcases h2 with ⟨⟨f, hf⟩, _, hcf⟩
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C₁, sn₁, he₁⟩ := ih f hf hcf
      exact ⟨.variant tid vid d pre C₁ post, sn₁, by simp [SymValCtx.extract?, he₁]⟩
    | array et fs ih =>
      rw [SymVal.containsLoanShr, List.any_eq_true] at h2; rcases h2 with ⟨⟨f, hf⟩, _, hcf⟩
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C₁, sn₁, he₁⟩ := ih f hf hcf
      exact ⟨.array et pre C₁ post, sn₁, by simp [SymValCtx.extract?, he₁]⟩
    | slice et fs ih =>
      rw [SymVal.containsLoanShr, List.any_eq_true] at h2; rcases h2 with ⟨⟨f, hf⟩, _, hcf⟩
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C₁, sn₁, he₁⟩ := ih f hf hcf
      exact ⟨.slice et pre C₁ post, sn₁, by simp [SymValCtx.extract?, he₁]⟩
    | _ => simp [SymVal.containsLoanShr] at h2
  have h_ctx_loanMut : ∀ (C : SymValCtx) (v_old w : SymVal) (ℓ₀ : LLBC.Loan),
      (∀ ℓ₁, w.containsLoanMut ℓ₁ = true → v_old.containsLoanMut ℓ₁ = true) →
      ∀ (C' : SymValCtx) (ty' : SymTy),
        C'.extract? (C.plug w) = some (.loanMut ℓ₀ ty') →
        ∃ (C_old : SymValCtx) (ty_old : SymTy), C_old.extract? (C.plug v_old) = some (.loanMut ℓ₀ ty_old) := by
    intro C v_old w ℓ₀ hsub C' ty' hex
    rw [SymValCtx.extract?_eq_some_iff] at hex
    have h1 : (C.plug w).containsLoanMut ℓ₀ = true := by
      suffices ∀ C' : SymValCtx, (C'.plug (.loanMut ℓ₀ ty')).containsLoanMut ℓ₀ = true from by
        rw [hex]; exact this C'
      intro C'; induction C' with
      | hole => simp [SymValCtx.plug, SymVal.containsLoanMut]
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, SymVal.containsLoanMut] using ih
      | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
        simp only [SymValCtx.plug, SymVal.containsLoanMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, by simp, ih⟩
    have h2 : (C.plug v_old).containsLoanMut ℓ₀ = true := rbn_containsLoanMut_sub C v_old w ℓ₀ hsub h1
    suffices ∀ v_p : SymVal, v_p.containsLoanMut ℓ₀ = true →
        ∃ (C_old : SymValCtx) (ty_old : SymTy), C_old.extract? v_p = some (.loanMut ℓ₀ ty_old) from
      this (C.plug v_old) h2
    intro v_p h2; induction v_p using SymVal.ind with
    | loanMut ℓ' ty' => simp only [SymVal.containsLoanMut, beq_iff_eq] at h2; subst h2; exact ⟨.hole, ty', rfl⟩
    | loanShr ℓ' _ ih => obtain ⟨C₁, ty₁, he₁⟩ := ih (by simpa [SymVal.containsLoanMut] using h2); exact ⟨.loanShr ℓ' C₁, ty₁, by simpa [SymValCtx.extract?] using he₁⟩
    | borrowMut ℓ' _ ih => obtain ⟨C₁, ty₁, he₁⟩ := ih (by simpa [SymVal.containsLoanMut] using h2); exact ⟨.borrowMut ℓ' C₁, ty₁, by simpa [SymValCtx.extract?] using he₁⟩
    | box _ ih => obtain ⟨C₁, ty₁, he₁⟩ := ih (by simpa [SymVal.containsLoanMut] using h2); exact ⟨.box C₁, ty₁, by simpa [SymValCtx.extract?] using he₁⟩
    | tuple fs ih =>
      rw [SymVal.containsLoanMut, List.any_eq_true] at h2; rcases h2 with ⟨⟨f, hf⟩, _, hcf⟩
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C₁, ty₁, he₁⟩ := ih f hf hcf
      exact ⟨.tuple pre C₁ post, ty₁, by simp [SymValCtx.extract?, he₁]⟩
    | variant tid vid d fs ih =>
      rw [SymVal.containsLoanMut, List.any_eq_true] at h2; rcases h2 with ⟨⟨f, hf⟩, _, hcf⟩
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C₁, ty₁, he₁⟩ := ih f hf hcf
      exact ⟨.variant tid vid d pre C₁ post, ty₁, by simp [SymValCtx.extract?, he₁]⟩
    | array et fs ih =>
      rw [SymVal.containsLoanMut, List.any_eq_true] at h2; rcases h2 with ⟨⟨f, hf⟩, _, hcf⟩
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C₁, ty₁, he₁⟩ := ih f hf hcf
      exact ⟨.array et pre C₁ post, ty₁, by simp [SymValCtx.extract?, he₁]⟩
    | slice et fs ih =>
      rw [SymVal.containsLoanMut, List.any_eq_true] at h2; rcases h2 with ⟨⟨f, hf⟩, _, hcf⟩
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf; obtain ⟨C₁, ty₁, he₁⟩ := ih f hf hcf
      exact ⟨.slice et pre C₁ post, ty₁, by simp [SymValCtx.extract?, he₁]⟩
    | _ => simp [SymVal.containsLoanMut] at h2
  have hsub_ext_shr : ∀ ℓ₁, snap.containsLoanShr ℓ₁ = true → (SymVal.loanShr ℓ snap).containsLoanShr ℓ₁ = true :=
    fun ℓ₁ h1 => by simp [SymVal.containsLoanShr, h1]
  have hsub_ext_mut : ∀ ℓ₁, snap.containsLoanMut ℓ₁ = true → (SymVal.loanShr ℓ snap).containsLoanMut ℓ₁ = true :=
    fun ℓ₁ h1 => by simp [SymVal.containsLoanMut, h1]
  have hsub_ext_bm : ∀ ℓ₁, snap.containsBorrowMut ℓ₁ = true → (SymVal.loanShr ℓ snap).containsBorrowMut ℓ₁ = true :=
    fun ℓ₁ h1 => by simp [SymVal.containsBorrowMut, h1]
  cases h_loan with
  | symHole h =>
    have h_sym_shr : ∀ ℓ₀, SymHoleHostedLoanShr Ω' ℓ₀ → SymHoleHostedLoanShr Ω ℓ₀ := fun ℓ₀ ⟨h', sn', hr'⟩ => by
      cases h with
      | localHole x C =>
        simp only [SymHole.read?, SymLoanTarget.read?] at hloan hr'
        cases hx : Ω.getLocal? x <;> simp only [hx] at hloan <;> try contradiction
        rename_i s; cases s <;> simp only at hloan <;> try contradiction
        rename_i v_root; rw [SymValCtx.extract?_eq_some_iff] at hloan
        simp only [SymLoanTarget.replaceWithVal?, SymHole.write?, hx, hloan, SymValCtx.extract?_plug,
          Option.isSome_some, ↓reduceIte] at hupd
        injection hupd with hΩ'; subst hΩ'
        cases h' with
        | anonHole u C' => exact ⟨.anonHole u C', sn', hr'⟩
        | localHole y C' =>
          by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self] at hr'
            obtain ⟨C_old, sn_old, he_old⟩ := h_ctx_loanShr C (.loanShr ℓ snap) snap ℓ₀ hsub_ext_shr C' sn' hr'
            exact ⟨.localHole y C_old, sn_old, by simp [SymHole.read?, hx, hloan, he_old]⟩
          · exact ⟨.localHole y C', sn', by
              dsimp only [SymHole.read?] at hr' ⊢
              rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr'; exact hr'⟩
      | anonHole u C =>
        simp only [SymHole.read?, SymLoanTarget.read?] at hloan hr'
        cases hu : Ω.getAnon? u <;> simp only [hu] at hloan <;> try contradiction
        rename_i v_root; rw [SymValCtx.extract?_eq_some_iff] at hloan
        simp only [SymLoanTarget.replaceWithVal?, SymHole.write?, hu, hloan, SymValCtx.extract?_plug,
          Option.isSome_some, ↓reduceIte] at hupd
        injection hupd with hΩ'; subst hΩ'
        cases h' with
        | localHole y C' => exact ⟨.localHole y C', sn', hr'⟩
        | anonHole u₁ C' =>
          by_cases huu : u₁ = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self] at hr'
            obtain ⟨C_old, sn_old, he_old⟩ := h_ctx_loanShr C (.loanShr ℓ snap) snap ℓ₀ hsub_ext_shr C' sn' hr'
            exact ⟨.anonHole u₁ C_old, sn_old, by simp [SymHole.read?, hu, hloan, he_old]⟩
          · exact ⟨.anonHole u₁ C', sn', by
              dsimp only [SymHole.read?] at hr' ⊢
              rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hr'; exact hr'⟩
    have h_sym_mut : ∀ ℓ₀, SymHoleHostedLoanMut Ω' ℓ₀ → SymHoleHostedLoanMut Ω ℓ₀ := fun ℓ₀ ⟨h', ty', hr'⟩ => by
      cases h with
      | localHole x C =>
        simp only [SymHole.read?, SymLoanTarget.read?] at hloan hr'
        cases hx : Ω.getLocal? x <;> simp only [hx] at hloan <;> try contradiction
        rename_i s; cases s <;> simp only at hloan <;> try contradiction
        rename_i v_root; rw [SymValCtx.extract?_eq_some_iff] at hloan
        simp only [SymLoanTarget.replaceWithVal?, SymHole.write?, hx, hloan, SymValCtx.extract?_plug,
          Option.isSome_some, ↓reduceIte] at hupd
        injection hupd with hΩ'; subst hΩ'
        cases h' with
        | anonHole u C' => exact ⟨.anonHole u C', ty', hr'⟩
        | localHole y C' =>
          by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self] at hr'
            obtain ⟨C_old, ty_old, he_old⟩ := h_ctx_loanMut C (.loanShr ℓ snap) snap ℓ₀ hsub_ext_mut C' ty' hr'
            exact ⟨.localHole y C_old, ty_old, by simp [SymHole.read?, hx, hloan, he_old]⟩
          · exact ⟨.localHole y C', ty', by
              dsimp only [SymHole.read?] at hr' ⊢
              rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr'; exact hr'⟩
      | anonHole u C =>
        simp only [SymHole.read?, SymLoanTarget.read?] at hloan hr'
        cases hu : Ω.getAnon? u <;> simp only [hu] at hloan <;> try contradiction
        rename_i v_root; rw [SymValCtx.extract?_eq_some_iff] at hloan
        simp only [SymLoanTarget.replaceWithVal?, SymHole.write?, hu, hloan, SymValCtx.extract?_plug,
          Option.isSome_some, ↓reduceIte] at hupd
        injection hupd with hΩ'; subst hΩ'
        cases h' with
        | localHole y C' => exact ⟨.localHole y C', ty', hr'⟩
        | anonHole u₁ C' =>
          by_cases huu : u₁ = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self] at hr'
            obtain ⟨C_old, ty_old, he_old⟩ := h_ctx_loanMut C (.loanShr ℓ snap) snap ℓ₀ hsub_ext_mut C' ty' hr'
            exact ⟨.anonHole u₁ C_old, ty_old, by simp [SymHole.read?, hu, hloan, he_old]⟩
          · exact ⟨.anonHole u₁ C', ty', by
              dsimp only [SymHole.read?] at hr' ⊢
              rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hr'; exact hr'⟩
    have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd
    have hext_m : ∀ ℓ₀, ExtMutInState ext Ω' ℓ₀ → ExtMutInState ext Ω ℓ₀ := fun ℓ₀ ⟨hm, hbm⟩ => by
      refine ⟨hm, ?_⟩
      rcases hbm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ha⟩
      · cases h with
        | localHole y C =>
          have hΩ' : Ω' = Ω.setLocal y (.live (C.plug snap)) := by
            rcases rbn_symHole_write?_dest (by simpa [SymLoanTarget.read?] using hloan)
                (by simpa [SymLoanTarget.replaceWithVal?] using hupd) with
              ⟨y', _, heq, _, _, hwo⟩ | ⟨_, _, heq, _⟩
            · injection heq with hy _; subst hy; exact hwo
            · cases heq
          subst hΩ'; by_cases hxy : x = y
          · subst hxy
            dsimp only [SymLoanTarget.read?] at hloan
            simp only [SymHole.read?] at hloan; cases hy : Ω.getLocal? x <;> simp [hy] at hloan
            rename_i s; cases s <;> simp at hloan; rename_i v_r
            rw [SymValCtx.extract?_eq_some_iff] at hloan
            simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hx; subst hx
            exact Or.inl ⟨x, v_r, hy, hloan ▸ rbn_containsBorrowMut_sub C (.loanShr ℓ snap) snap ℓ₀ hsub_ext_bm hv⟩
          · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxy)] at hx; exact Or.inl ⟨x, v, hx, hv⟩
        | anonHole _ _ =>
          exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, rbn_write?_locals_eq_of_anon hupd] using hx, hv⟩
      · cases h with
        | localHole _ _ =>
          exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, rbn_write?_anons_eq_of_local hupd] using hu, hv⟩)
        | anonHole u₀ C =>
          have hΩ' : Ω' = Ω.setAnon u₀ (C.plug snap) := by
            rcases rbn_symHole_write?_dest (by simpa [SymLoanTarget.read?] using hloan)
                (by simpa [SymLoanTarget.replaceWithVal?] using hupd) with
              ⟨_, _, heq, _⟩ | ⟨u', _, heq, _, _, hwo⟩
            · cases heq
            · injection heq with hu' _; subst hu'; exact hwo
          subst hΩ'; by_cases huu : u = u₀
          · subst huu
            dsimp only [SymLoanTarget.read?] at hloan
            simp only [SymHole.read?] at hloan; cases hu₁ : Ω.getAnon? u <;> simp [hu₁] at hloan
            rename_i v_r; rw [SymValCtx.extract?_eq_some_iff] at hloan
            simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
            exact Or.inr (Or.inl ⟨u, v_r, hu₁, hloan ▸ rbn_containsBorrowMut_sub C (.loanShr ℓ snap) snap ℓ₀ hsub_ext_bm hv⟩)
          · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu; exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
      · exact Or.inr (Or.inr ⟨A, habs ▸ hA, ha⟩)
    exact ExtRootLoanMapInj.mono hinj
      (fun _ _ _ h => by simpa [SymState.getStaticLoan?, hstat_eq] using h)
      (fun ℓ₀ hr => by
        rcases hr with h1 | ⟨e, he, hid, hs⟩ | h3 | h4
        · exact Or.inl (h_sym_shr ℓ₀ h1)
        · exact Or.inr (Or.inl ⟨e, he, hid, by simpa [SymState.getStaticLoan?, hstat_eq] using hs⟩)
        · exact Or.inr (Or.inr (Or.inl (h_sym_mut ℓ₀ h3)))
        · exact Or.inr (Or.inr (Or.inr (hext_m ℓ₀ h4))))
      (fun ℓ₀ hns => by
        rcases hns with h1 | h2 | h3
        · exact Or.inl (h_sym_shr ℓ₀ h1)
        · exact Or.inr (Or.inl (h_sym_mut ℓ₀ h2))
        · exact Or.inr (Or.inr (hext_m ℓ₀ h3)))
      h_sym_shr (fun ℓ₀ ⟨A, hA, sn, hs⟩ => ⟨A, habs ▸ hA, sn, hs⟩)
  | absHole aid idx C =>
    rcases SymLoanTarget.read?_insideLoanShr_cases hloan hins hupd with
      ⟨_, _, _, _, heq, _⟩ | ⟨_, _, _, C_out, C_in, ℓ_out, A, e, v_root, heq, hfa, he_idx, hlv, _, hcomp, hvr, hupd_f⟩
    · cases heq
    · injection heq with haid hidx hC; subst haid hidx hC
      have ⟨e', he'_eq, hΩ'⟩ : ∃ e',
          (match e, C.plug snap with
           | .loanMut _ _, .loanMut ℓ' ty' => some (.loanMut ℓ' ty')
           | .borrowMut _ _, .borrowMut ℓ' val' => some (.borrowMut ℓ' val')
           | .loanShr _ _, .loanShr ℓ' snap' => some (.loanShr ℓ' snap')
           | .borrowShr _ _, .borrowShr ℓ' ty' => some (.borrowShr ℓ' ty')
           | _, _ => none) = some e' ∧ Ω' = Ω.updateAbsEntries aid (A.entries.set idx e') := by
        simp only [SymLoanTarget.replaceWithVal?, hfa, he_idx, hlv] at hupd
        have hex_is : (C.extract? v_root).isSome = true := by
          have hloan' := hloan
          dsimp only [SymLoanTarget.read?] at hloan'
          simp only [hfa, he_idx, hlv, Option.bind_some] at hloan'
          rw [SymValCtx.extract?_eq_some_iff] at hloan'
          rw [hloan', SymValCtx.extract?_plug]; rfl
        simp only [hex_is, ↓reduceIte] at hupd
        cases C with
        | hole => simp [SymLoanTarget.insideLoanShr, SymValCtx.insideLoanShr] at hins
        | _ =>
          dsimp only at hupd
          rcases Option.map_eq_some_iff.mp hupd with ⟨e', he'_m, hΩ'_eq⟩
          exact ⟨e', he'_m, hΩ'_eq.symm⟩
      subst hΩ'
      have hloc_eq : (Ω.updateAbsEntries aid (A.entries.set idx e')).locals = Ω.locals := rfl
      have han_eq : (Ω.updateAbsEntries aid (A.entries.set idx e')).anons = Ω.anons := rfl
      have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hfa
      have he_mem : e ∈ A.entries := List.mem_of_getElem? he_idx
      have huniqA : Ω.UniqueAbsAt aid := huniq aid rfl
      have hBeqA : ∀ B₀ ∈ Ω.abs, B₀.id = aid → B₀ = A := fun B₀ hB₀ hbid => by
        obtain ⟨as₁, as₂, hsp⟩ := List.append_of_mem hA_mem
        have hAid : A.id = aid := by
          suffices ∀ xs : List RegionAbs, xs.find? (fun B => B.id == aid) = some A → A.id = aid from
            this Ω.abs (by simpa [SymState.findAbs?] using hfa)
          intro xs; induction xs with
          | nil => simp
          | cons x xs ih =>
            simp only [List.find?_cons]; intro h0
            cases hx : x.id == aid <;> simp [hx] at h0
            · exact ih h0
            · subst h0; exact beq_iff_eq.mp hx
        have hcu : Ω.UniqueAbsAt aid := huniqA; dsimp only [SymState.UniqueAbsAt] at hcu
        by_cases heqB : B₀ = A; exact heqB
        exfalso; rw [hsp] at hB₀ hcu; rcases List.mem_append.mp hB₀ with h1 | h2
        · have hp : 0 < as₁.countP (fun B : RegionAbs => B.id == aid) :=
            List.countP_pos_iff.mpr ⟨B₀, h1, by simp [hbid]⟩
          rw [List.countP_append, List.countP_cons, if_pos (beq_iff_eq.mpr hAid)] at hcu; omega
        · rcases List.mem_cons.mp h2 with rfl | h3; exact heqB rfl
          have hp : 0 < as₂.countP (fun B : RegionAbs => B.id == aid) :=
            List.countP_pos_iff.mpr ⟨B₀, h3, by simp [hbid]⟩
          rw [List.countP_append, List.countP_cons, if_pos (beq_iff_eq.mpr hAid)] at hcu; omega
      have hsub_abs_ent : ∀ B ∈ (Ω.updateAbsEntries aid (A.entries.set idx e')).abs,
          (∃ B₀ ∈ Ω.abs, B = B₀) ∨ (B.entries = A.entries.set idx e' ∧ A ∈ Ω.abs) := fun B hB => by
        simp only [SymState.updateAbsEntries, List.mem_map] at hB; rcases hB with ⟨B₀, hB₀, rfl⟩
        by_cases hbid : B₀.id = aid
        · have hEq := hBeqA B₀ hB₀ hbid; subst hEq
          simp only [hbid, beq_self_eq_true, ↓reduceIte]; exact Or.inr ⟨trivial, hA_mem⟩
        · exact Or.inl ⟨B₀, hB₀, by simp [beq_false_of_ne hbid]⟩
      have hvr0 : v_root = C.plug (.loanShr ℓ snap) := by
        have hloan' := hloan
        dsimp only [SymLoanTarget.read?] at hloan'
        simp only [hfa, he_idx, hlv, Option.bind_some] at hloan'
        exact SymValCtx.extract?_eq_some_iff.mp hloan'
      have he'_bm : ∀ ℓ₀, e'.containsBorrowMut ℓ₀ = true → e.containsBorrowMut ℓ₀ = true := fun ℓ₀ hc => by
        cases e <;> cases hCp : C.plug snap <;> simp only [hCp] at he'_eq <;> try contradiction
        · injection he'_eq with h1; subst h1; exact hc
        · injection he'_eq with h1; subst h1
          simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hlv; rw [← hlv] at hvr0
          cases C with
          | hole => simp [SymLoanTarget.insideLoanShr, SymValCtx.insideLoanShr] at hins
          | borrowMut _ C' =>
            simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hCp hvr0
            rcases hCp with ⟨rfl, rfl⟩; rcases hvr0 with ⟨rfl, rfl⟩
            simp only [AbsProjEntry.containsBorrowMut, Bool.or_eq_true] at hc ⊢
            exact hc.imp id (rbn_containsBorrowMut_sub C' (.loanShr ℓ snap) snap ℓ₀ hsub_ext_bm)
          | _ => cases hCp
        · injection he'_eq with h1; subst h1
          simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hlv; rw [← hlv] at hvr0
          cases C with
          | hole => simp [SymLoanTarget.insideLoanShr, SymValCtx.insideLoanShr] at hins
          | loanShr _ C' =>
            simp only [SymValCtx.plug, SymVal.loanShr.injEq] at hCp hvr0
            rcases hCp with ⟨rfl, rfl⟩; rcases hvr0 with ⟨rfl, rfl⟩
            simpa [AbsProjEntry.containsBorrowMut] using rbn_containsBorrowMut_sub C' (.loanShr ℓ snap) snap ℓ₀ hsub_ext_bm hc
          | _ => cases hCp
        · injection he'_eq with h1; subst h1; exact hc
      have he'_shr : ∀ ℓ₀, (∃ sn, e' = .loanShr ℓ₀ sn) → ∃ sn, e = .loanShr ℓ₀ sn := fun ℓ₀ ⟨sn, h1⟩ => by
        subst h1; cases e <;> cases hCp : C.plug snap <;> simp only [hCp] at he'_eq <;> try contradiction
        · injection he'_eq with h1'; cases h1'
        · injection he'_eq with h1'; cases h1'
        · injection he'_eq with h1'; cases h1'
          simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hlv
          rw [← hlv] at hvr0
          cases C with
          | hole => simp [SymLoanTarget.insideLoanShr, SymValCtx.insideLoanShr] at hins
          | loanShr _ _ =>
            simp only [SymValCtx.plug, SymVal.loanShr.injEq] at hCp hvr0
            rcases hCp with ⟨rfl, _⟩; rcases hvr0 with ⟨rfl, _⟩
            exact ⟨_, rfl⟩
          | _ => cases hCp
        · injection he'_eq with h1'; cases h1'
      exact ExtRootLoanMapInj.mono hinj
        (fun _ _ _ h => by simpa [SymState.getStaticLoan?, hstat_eq] using h)
        (fun ℓ₀ hr => by
          rcases hr with ⟨h', sn', hr'⟩ | ⟨e₀, he₀, hid, hs⟩ | ⟨h', ty', hr'⟩ | ⟨hm_s, hbm⟩
          · exact Or.inl ⟨h', sn', by cases h' <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_eq, han_eq] using hr'⟩
          · exact Or.inr (Or.inl ⟨e₀, he₀, hid, by simpa [SymState.getStaticLoan?, hstat_eq] using hs⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h', ty', by cases h' <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_eq, han_eq] using hr'⟩))
          · refine Or.inr (Or.inr (Or.inr ⟨hm_s, ?_⟩))
            rcases hbm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, ha⟩
            · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc_eq] using hx, hv⟩
            · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, han_eq] using hu, hv⟩)
            · rcases hsub_abs_ent B hB with ⟨B₀, hB₀, rfl⟩ | ⟨hentB, hA0⟩
              · exact Or.inr (Or.inr ⟨B, hB₀, ha⟩)
              · rw [RegionAbs.containsBorrowMut, hentB, List.any_eq_true] at ha
                rcases ha with ⟨e₁, he₁, hc₁⟩; rcases List.mem_or_eq_of_mem_set he₁ with h_old | rfl
                · exact Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e₁, h_old, hc₁⟩⟩)
                · exact Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e, he_mem, he'_bm ℓ₀ hc₁⟩⟩))
        (fun ℓ₀ hns => by
          rcases hns with ⟨h', sn', hr'⟩ | ⟨h', ty', hr'⟩ | ⟨hm_s, hbm⟩
          · exact Or.inl ⟨h', sn', by cases h' <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_eq, han_eq] using hr'⟩
          · exact Or.inr (Or.inl ⟨h', ty', by cases h' <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_eq, han_eq] using hr'⟩)
          · refine Or.inr (Or.inr ⟨hm_s, ?_⟩)
            rcases hbm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, ha⟩
            · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc_eq] using hx, hv⟩
            · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, han_eq] using hu, hv⟩)
            · rcases hsub_abs_ent B hB with ⟨B₀, hB₀, rfl⟩ | ⟨hentB, hA0⟩
              · exact Or.inr (Or.inr ⟨B, hB₀, ha⟩)
              · rw [RegionAbs.containsBorrowMut, hentB, List.any_eq_true] at ha
                rcases ha with ⟨e₁, he₁, hc₁⟩; rcases List.mem_or_eq_of_mem_set he₁ with h_old | rfl
                · exact Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e₁, h_old, hc₁⟩⟩)
                · exact Or.inr (Or.inr ⟨A, hA0, List.any_eq_true.mpr ⟨e, he_mem, he'_bm ℓ₀ hc₁⟩⟩))
        (fun ℓ₀ ⟨h', sn', hr'⟩ => ⟨h', sn', by cases h' <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_eq, han_eq] using hr'⟩)
        (fun ℓ₀ ⟨B, hB, sn, hs⟩ => by
          rcases hsub_abs_ent B hB with ⟨B₀, hB₀, rfl⟩ | ⟨hentB, hA0⟩
          · exact ⟨B, hB₀, sn, hs⟩
          · rw [hentB] at hs
            rcases List.mem_or_eq_of_mem_set hs with h_old | heq_e
            · exact ⟨A, hA0, sn, h_old⟩
            · obtain ⟨sn₀, hsn₀⟩ := he'_shr ℓ₀ ⟨sn, heq_e.symm⟩
              exact ⟨A, hA0, sn₀, hsn₀ ▸ he_mem⟩)

end NestedEndShrPure

/-! ## Section 2: Enclosing Ledger `snap` Update & `NestedEndShrB3aHooks` -/

section NestedEndShrLedgerAndHooks

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Concrete `LocalShrLoanLedger` drop + enclosing-entry `snap` update helper for nested
    `.symHole h` `endShrLoan` (`h.insideLoanShr = true`): removes `e_inner` (`ℓ_inner`) from
    `ledger.entries` (`extract_of_not_containsBorrowShrRes`), leaving `e_inner.retTok` (`tokOf γt 1`)
    for firing `e_inner.unshareWand` while updating all remaining enclosing `e_b.snap` entries and
    exposing exact entry correspondence for `LocalShrSidecar.Covers.eraseRoot`! -/
theorem LocalShrLoanLedger.end_nested_symHole
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {complSyms complSyms' : List SymId}
    (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    {h : SymHole} {ℓ : LLBC.Loan} {snap : SymVal}
    (hread : h.read? Ω = some (.loanShr ℓ snap))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hsub : ∀ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r → ℓ_r ≠ ℓ ∧ SymHoleHostedLoanShr Ω ℓ_r)
    (hupd_rem : ∀ e ∈ ledger.entries, e.ℓ_root ≠ ℓ →
      { e' : LocalShrLoanLedgerEntry T GF Eff pc env L Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms' //
        e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.place = e.place ∧
        e'.τ_snap = e.τ_snap ∧ e'.pin = e.pin ∧
        (e.q_ret.isSome = true → e'.q_ret.isSome = true) ∧
        (e.retTok ⊢@{IProp GF} e'.retTok) }) :
    ledger.inv ⊢@{IProp GF}
      ∃ (e_inner : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
        (ledger' : LocalShrLoanLedger T GF Eff pc env L Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms'),
        ⌜e_inner.ℓ_root = ℓ ∧ e_inner.q_ret = some 1 ∧
          (∀ e' ∈ ledger'.entries, e'.ℓ_root ≠ ℓ ∧ ∃ e ∈ ledger.entries,
            e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
            e.τ_snap = e'.τ_snap ∧ e.pin = e'.pin ∧
            (e.q_ret.isSome = true → e'.q_ret.isSome = true))⌝ ∗
        e_inner.pin.tokOf γt 1 e_inner.ℓ_phys ∗
        ledger'.inv := by
  have hhost : SymHoleHostedLoanShr Ω ℓ := ⟨h, snap, hread⟩
  obtain ⟨e_in, he_mem, he_root⟩ := ledger.covers ℓ hhost
  have hq1 : e_in.q_ret = some 1 := e_in.q_ret_eq_one_of_not_containsBorrowShrRes (he_root ▸ hnoBor)
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem he_mem
  have hnd_all := ledger.nodupRoot; rw [hsplit, List.map_append, List.map_cons] at hnd_all
  have hperm_mid : (pre.map (·.ℓ_root) ++ e_in.ℓ_root :: post.map (·.ℓ_root)).Perm
      (e_in.ℓ_root :: (pre.map (·.ℓ_root) ++ post.map (·.ℓ_root))) := List.perm_middle
  have hnd_rem := List.nodup_cons.mp (hperm_mid.nodup_iff.mp hnd_all)
  have hne_rem : ∀ e ∈ pre ++ post, e.ℓ_root ≠ ℓ := fun e he heq => by
    rw [← he_root] at heq; exact hnd_rem.1 (by rw [← heq, ← List.map_append]; exact List.mem_map_of_mem he)
  have he_in_ledger : ∀ {e}, e ∈ pre ++ post → e ∈ ledger.entries := fun {e} he => by
    rw [hsplit]; exact (List.mem_append.mp he).elim (fun a => List.mem_append_left _ a) (fun b => List.mem_append_right _ (.tail _ b))
  let tr : ∀ e ∈ pre ++ post,
      LocalShrLoanLedgerEntry T GF Eff pc env L Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms' := fun e he =>
    (hupd_rem e (he_in_ledger he) (hne_rem e he)).1
  have htr_prop : ∀ (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
      (he : e ∈ pre ++ post),
      (tr e he).ℓ_root = e.ℓ_root ∧ (tr e he).ℓ_phys = e.ℓ_phys ∧ (tr e he).place = e.place ∧
      (tr e he).τ_snap = e.τ_snap ∧ (tr e he).pin = e.pin ∧
      (e.q_ret.isSome = true → (tr e he).q_ret.isSome = true) ∧
      (e.retTok ⊢@{IProp GF} (tr e he).retTok) := fun e he =>
    (hupd_rem e (he_in_ledger he) (hne_rem e he)).2
  let entries' := (pre ++ post).attach.map fun p => tr p.1 p.2
  have hmap_eq : entries'.map (·.ℓ_root) = (pre ++ post).map (·.ℓ_root) := by
    refine List.ext_getElem (by simp [entries']) fun i hi _ => ?_
    simp only [entries', List.getElem_map, List.getElem_attach]
    have hi' : i < (pre ++ post).length := by simpa [entries'] using hi
    exact (htr_prop ((pre ++ post)[i]'hi') (List.getElem_mem _)).1
  have hcov_rem : ∀ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r → ∃ e' ∈ entries', e'.ℓ_root = ℓ_r := fun ℓ_r hhr => by
    obtain ⟨hne, hho⟩ := hsub ℓ_r hhr
    obtain ⟨e, he_m, rfl⟩ := ledger.covers ℓ_r hho
    rw [hsplit, List.mem_append, List.mem_cons] at he_m
    rcases he_m with h1 | (rfl | h2)
    · have hm : e ∈ pre ++ post := List.mem_append_left _ h1
      exact ⟨tr e hm, List.mem_map.mpr ⟨⟨e, hm⟩, List.mem_attach _ _, rfl⟩, (htr_prop e hm).1⟩
    · exact absurd he_root.symm hne.symm
    · have hm : e ∈ pre ++ post := List.mem_append_right _ h2
      exact ⟨tr e hm, List.mem_map.mpr ⟨⟨e, hm⟩, List.mem_attach _ _, rfl⟩, (htr_prop e hm).1⟩
  let ledger' : LocalShrLoanLedger T GF Eff pc env L Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms' :=
    { entries := entries'
      nodupRoot := by rw [hmap_eq]; simpa [List.map_append] using hnd_rem.2
      covers := hcov_rem }
  have hlist_tr : ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms))
      (hxs : ∀ e ∈ xs, e ∈ pre ++ post),
      ([∗list] e ∈ xs, e.retTok) ⊢@{IProp GF}
      ([∗list] p ∈ xs.attach.map (fun q => tr q.1 (hxs q.1 q.2)), p.retTok) := by
    intro xs hxs; induction xs with
    | nil => exact .rfl
    | cons x xs ih =>
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
      iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hx, Hxs⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hx]; · iapply (htr_prop x (hxs x (.head _))).2.2.2.2.2.2; iexact Hx
      · iapply ih (fun y hy => hxs y (.tail _ hy)); iexact Hxs
  iintro Hinv; irevert Hinv; unfold LocalShrLoanLedger.inv; rw [hsplit]; iintro Hinv
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hinv with ⟨Hpre, Hcons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨Hein, Hpost⟩
  iexists e_in, ledger'
  isplitr
  · ipureintro; refine ⟨he_root, hq1, fun e' he' => ?_⟩
    simp only [ledger', entries', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at he'
    rcases he' with ⟨e, he, rfl⟩
    have hp := htr_prop e he
    exact ⟨hp.1 ▸ hne_rem e he, e, hsplit ▸ he_in_ledger he, hp.1.symm, hp.2.1.symm, hp.2.2.1.symm,
      hp.2.2.2.1.symm, hp.2.2.2.2.1.symm, hp.2.2.2.2.2.1⟩
  isplitl [Hein]
  · dsimp only [LocalShrLoanLedgerEntry.retTok]; rw [hq1]; iexact Hein
  · dsimp only [ledger', entries']
    iapply (hlist_tr (pre ++ post) (fun _ h => h))
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    iframe Hpre Hpost

/-- Modular `B3a` integration interface isolating nested `endShrLoan` (`h_loan.insideLoanShr = true`)
    across `LocalShrSidecar`, `AbsShrSidecar`, `OwnLocalHole_focus_acc` / `OwnValNoAddr_hole_acc`,
    and `CharonStateInterpBody` reassembly (`[P1.3]` & `[P1-RSB-3]`), preserving `(extPin₁ extPin₂ : CharonExtPinHook T GF sc)`. -/
structure NestedEndShrB3aHooks {T : Type} [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) where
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

end NestedEndShrLedgerAndHooks

/-! ## Section 3: `ReorgOneWithEnv_endShrLoanNested_sound` & Sanity Canary -/

section NestedEndShrSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Phase-2 0-step `LUpd1` soundness of `ReorgOneWithEnv.endShrLoan` for
    `h_loan.insideLoanShr = true` with explicit `extPin₁ → extPin₂ : CharonExtPinHook T GF sc`
    (`[P1-BorNest-1]`, `[P1-RS-3]`). -/
theorem ReorgOneWithEnv_endShrLoanNested_sound_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : NestedEndShrB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (hloan : h_loan.read? Ω = some (.loanShr ℓ snap))
    (hInShr : h_loan.insideLoanShr = true)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hnoSelf : snap.containsLoan ℓ = false)
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hupd : h_loan.replaceWithVal? Ω snap = some Ω')
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet
        L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = L →
      (∀ ℓ_p, ℓ_p ≠ L ℓ → S'.get? ℓ_p = S.get? ℓ_p) →
      (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
        S'.get? (L ℓ_b) = S.get? (L ℓ_b)) →
      (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
        S'.get? (L ℓ_now) = S.get? (L ℓ_now)) →
      (∀ r ∈ extRet', S'.get? r.2.1 = S.get? r.2.1) →
      slotRes' = slotRes → U' = U → edges' = edges → ectx' = ectx →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
        ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
      shrReqs' = shrReqs → extRet' = extRet →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂) := by
  unfold LUpd1 LUpd
  iintro Hstate Hwp Hframe Hpool
  irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
  icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hstate with ⟨%wit, Hbody⟩
  imod Hwp with Hψ
  ihave Htrans := hooks.endShrLoanNestedTransport extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit h_loan ℓ snap
      hloan hInShr hnoBor hnoSelf huniqLoan hupd
      (fun L' S' sr' U' ed' ec' Fa' sh' er' hL hS_ne hS_b hS_n hS_ret hsr hU hed hec hFa hsh her =>
        hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
          L' S' sr' U' ed' ec' Fa' sh' er'
          hL hS_ne hS_b hS_n hS_ret hsr hU hed hec hFa hsh her) $$ Hbody
  irevert Htrans; unfold LUpd1 LUpd; iintro Htrans
  ispecialize Htrans $$ Hframe Hpool
  imod Htrans with ⟨Hframe', Hpool', Hstate'⟩
  imodintro
  iframe Hframe' Hpool'
  iexists env_exec
  iframe Hψ Hstate'

/-- Default-hook soundness theorem (`LUpd1`, 0 laters) for nested `endShrLoan`. -/
theorem ReorgOneWithEnv_endShrLoanNested_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : NestedEndShrB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (hloan : h_loan.read? Ω = some (.loanShr ℓ snap))
    (hInShr : h_loan.insideLoanShr = true)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hnoSelf : snap.containsLoan ℓ = false)
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hupd : h_loan.replaceWithVal? Ω snap = some Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  ReorgOneWithEnv_endShrLoanNested_sound_ext sc hooks
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ => True)
    γt γf fr env_exec TermPost Ψ
    hloan hInShr hnoBor hnoSelf huniqLoan hupd
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

private example (sc : CharonStateCtx T GF Eff pc krate fd) (hooks : NestedEndShrB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (h1 : h_loan.read? Ω = some (.loanShr ℓ snap)) (h2 : h_loan.insideLoanShr = true)
    (h3 : ¬ Ω.containsBorrowShrRes ℓ) (h4 : snap.containsLoan ℓ = false)
    (h5 : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid) (h6 : h_loan.replaceWithVal? Ω snap = some Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  ReorgOneWithEnv_endShrLoanNested_sound sc hooks γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6

end NestedEndShrSound

end Aeneas.IrisWP