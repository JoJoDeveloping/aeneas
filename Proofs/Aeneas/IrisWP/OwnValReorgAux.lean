/-
  Wave-3B Reorganization Helper Companion (`Aeneas.IrisWP.OwnValReorgAux`, `M47c` Pre-Pass).

  Imports ONLY `OwnStateCore` and `LLBC.ValOwnHoles` (zero dependency on `OwnState.olean`),
  supplying the `OwnVal*` / `HiCarrierBridge` / `SymValCtx` lemmas needed by `M48..M56`:
  - **Section 1 (`SymValCtx` -> `ValHole`, `OwnValCtxShape_of_OwnValLoanFrac`, `OwnTyAppPlace`,
      `OwnPolyVal_focus_ctx`, `OwnValPlace_focus_ctx`)**: 1-hole focus/reassembly for both placed
      (`localHole`) and unplaced (`anonHole`) symbolic values, bridging `OwnValCtxShape` and
      `LLBC.ownPolyPlace_hole_acc`.
  - **Section 2 (`AdtCodecBridgeCoh` & Plain `expandSym` Lemmas)**: `AdtCodec` struct/variant
      bridge coherence and `OwnValLoanFrac_expandSym{Tuple,Struct,Variant,Box}`.
  - **Section 3 (Unsized `endMutLoan`, Unsized `expandSymRefMut`, & `EvalSymVal` -> `HiTyRel`)**:
      `OwnValLoanFrac_endMutLoan_unsize_{sym,symB}_to_array`, `OwnValLoanFrac_expandSymRefMut_unsized`,
      and `OwnValLoanFrac_evalSymVal_to_hiOwnRel`.
  - **Section 4**: Silent surface sanity canaries (`0` banned tokens, `0` `sorry`).
-/
import Proofs.Aeneas.IrisWP.OwnStateCore
import Proofs.LLBC.ValOwnHoles

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `SymValCtx` -> `ValHole`, `OwnValCtxShape` Extraction, & Context Focusing -/

section CtxShapeAndPolyFocus

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Translate a symbolic 1-hole context `C : SymValCtx` to its Layer-3 `LLBC.ValHole` path. -/
def _root_.Aeneas.Sym.SymValCtx.toValHole : SymValCtx → LLBC.ValHole
  | .hole => []
  | .tuple pre C _ => .field pre.length :: C.toValHole
  | .variant _ _ disc pre C _ => .downcast disc :: .field pre.length :: C.toValHole
  | .array _ pre C _ => .index pre.length :: C.toValHole
  | .slice _ pre C _ => .index pre.length :: C.toValHole
  | .box C => .box :: C.toValHole
  | .borrowMut _ C => .borrowMut :: C.toValHole
  | .loanShr _ C => .loanShr :: C.toValHole

@[simp] theorem _root_.Aeneas.Sym.SymValCtx.toValHole_hole : SymValCtx.hole.toValHole = [] := rfl

theorem _root_.Aeneas.Sym.SymValCtx.toValHole_comp (C₁ C₂ : SymValCtx) :
    (C₁.comp C₂).toValHole = C₁.toValHole ++ C₂.toValHole := by
  induction C₁ with
  | hole => rfl
  | tuple _ C _ ih | array _ _ C _ ih | slice _ _ C _ ih
  | box C ih | borrowMut _ C ih | loanShr _ C ih =>
    simp [SymValCtx.comp, SymValCtx.toValHole, ih]
  | variant _ _ _ _ C _ ih =>
    simp [SymValCtx.comp, SymValCtx.toValHole, ih, List.cons_append]

private theorem ovr_listGet?_append_cons {α : Type} (l₁ l₂ : List α) (x : α) :
    LLBC.listGet? (l₁ ++ x :: l₂) l₁.length = some x := by
  simp [LLBC.listGet?]

private theorem ovr_listSet?_append_cons {α : Type} (l₁ l₂ : List α) (x u : α) :
    LLBC.listSet? (l₁ ++ x :: l₂) l₁.length u = some (l₁ ++ u :: l₂) := by
  simp [LLBC.listSet?]

/-- Every `OwnValCtxShape` derivation extracts `v_sub` along `C.toValHole` via `LLBC.getHole`. -/
theorem OwnValCtxShape.getHole_toValHole {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal}
    {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (h : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl) :
    LLBC.getHole v_llbc C.toValHole = some v_sub := by
  induction h with
  | hole _ _ => rfl
  | pattern _ _ _ ih => exact ih
  | @tuple pre _ _ _ _ _ vs_pre v_mid vs_post _ _ _ _ _ hvs_pre _ _ ih =>
    dsimp only [SymValCtx.toValHole, LLBC.getHole]
    rw [← hvs_pre, ovr_listGet?_append_cons]; exact ih
  | @struct _ _ _ _ _ pre _ _ _ _ _ vs_pre v_mid vs_post _ _ _ _ _ _ hvs_pre _ _ ih =>
    dsimp only [SymValCtx.toValHole, LLBC.getHole]
    rw [← hvs_pre, ovr_listGet?_append_cons]; exact ih
  | @variant _ _ _ _ _ _ _ pre _ _ _ _ _ vs_pre v_mid vs_post _ _ _ _ _ _ hvs_pre _ _ ih =>
    dsimp only [SymValCtx.toValHole, LLBC.getHole]
    simp only [beq_self_eq_true, ↓reduceIte]
    change LLBC.getHole (.tuple (vs_pre ++ v_mid :: vs_post)) (.field pre.length :: _) = some _
    dsimp only [LLBC.getHole]
    rw [← hvs_pre, ovr_listGet?_append_cons]; exact ih
  | @array _ _ pre _ _ vs_pre v_mid vs_post _ _ _ hvs_pre _ _ ih =>
    dsimp only [SymValCtx.toValHole, LLBC.getHole]
    rw [← hvs_pre, ovr_listGet?_append_cons]; exact ih
  | @slice _ _ pre _ _ vs_pre v_mid vs_post _ _ _ hvs_pre _ _ ih =>
    dsimp only [SymValCtx.toValHole, LLBC.getHole]
    rw [← hvs_pre, ovr_listGet?_append_cons]; exact ih
  | box _ ih => dsimp only [SymValCtx.toValHole, LLBC.getHole]; exact ih
  | borrowMut _ _ ih => dsimp only [SymValCtx.toValHole, LLBC.getHole]; exact ih
  | loanShrUnpinned _ _ ih => dsimp only [SymValCtx.toValHole, LLBC.getHole]; exact ih

/-- Every `OwnValCtxShape` derivation plugs `repl u` along `C.toValHole` via `LLBC.setHole`. -/
theorem OwnValCtxShape.setHole_toValHole_eq_repl {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal}
    {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (h : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl) :
    ∀ u : LLBCVal, LLBC.setHole v_llbc C.toValHole u = some (repl u) := by
  induction h with
  | hole _ _ => intro _; rfl
  | pattern _ _ _ ih => exact ih
  | @tuple pre _ _ _ _ _ vs_pre v_mid vs_post _ _ _ _ _ hvs_pre _ _ ih =>
    intro u; dsimp only [SymValCtx.toValHole, LLBC.setHole]
    rw [← hvs_pre, ovr_listGet?_append_cons]; dsimp only
    rw [ih u]; dsimp only; rw [ovr_listSet?_append_cons]; rfl
  | @struct _ _ _ _ _ pre _ _ _ _ _ vs_pre v_mid vs_post _ _ _ _ _ _ hvs_pre _ _ ih =>
    intro u; dsimp only [SymValCtx.toValHole, LLBC.setHole]
    rw [← hvs_pre, ovr_listGet?_append_cons]; dsimp only
    rw [ih u]; dsimp only; rw [ovr_listSet?_append_cons]; rfl
  | @variant _ _ disc _ _ _ _ pre _ C_i _ _ _ vs_pre v_mid vs_post _ _ repl_i _ _ _ hvs_pre _ _ ih =>
    intro u; dsimp only [SymValCtx.toValHole]
    have hsub : LLBC.setHole (.tuple (vs_pre ++ v_mid :: vs_post))
        (.field pre.length :: C_i.toValHole) u = some (.tuple (vs_pre ++ repl_i u :: vs_post)) := by
      dsimp only [LLBC.setHole]
      rw [← hvs_pre, ovr_listGet?_append_cons]; dsimp only
      rw [ih u]; dsimp only; rw [ovr_listSet?_append_cons]; rfl
    change (if disc == disc then
      match LLBC.setHole (.tuple (vs_pre ++ v_mid :: vs_post))
          (.field pre.length :: C_i.toValHole) u with
      | some (.tuple fs') => some (LLBCVal.variant disc fs')
      | _ => none
      else none) = some (LLBCVal.variant disc (vs_pre ++ repl_i u :: vs_post))
    simp only [beq_self_eq_true, ↓reduceIte, hsub]
  | @array _ _ pre _ _ vs_pre v_mid vs_post _ _ _ hvs_pre _ _ ih =>
    intro u; dsimp only [SymValCtx.toValHole, LLBC.setHole]
    rw [← hvs_pre, ovr_listGet?_append_cons]; dsimp only
    rw [ih u]; dsimp only; rw [ovr_listSet?_append_cons]; rfl
  | @slice _ _ pre _ _ vs_pre v_mid vs_post _ _ _ hvs_pre _ _ ih =>
    intro u; dsimp only [SymValCtx.toValHole, LLBC.setHole]
    rw [← hvs_pre, ovr_listGet?_append_cons]; dsimp only
    rw [ih u]; dsimp only; rw [ovr_listSet?_append_cons]; rfl
  | box _ ih => intro u; dsimp only [SymValCtx.toValHole, LLBC.setHole]; rw [ih u]; rfl
  | borrowMut _ _ ih => intro u; dsimp only [SymValCtx.toValHole, LLBC.setHole]; rw [ih u]; rfl
  | loanShrUnpinned _ _ ih => intro u; dsimp only [SymValCtx.toValHole, LLBC.setHole]; rw [ih u]; rfl

/-- Structural check ensuring every `.slice` hop in `C` corresponds to `LLBCVal.slice` in `v_llbc`
    (never an unsized `.slice` at an `.array` type). Automatically satisfied whenever
    `C.insideBorrowMut = false`, `C.insideLoanShr = false`, and `C.noSlice = true`. -/
def OvsCtxNoSliceAtArray : SymValCtx → LLBCVal → Prop
  | .hole, _ => True
  | .tuple pre C _, .tuple vs =>
    ∃ v_mid, vs[pre.length]? = some v_mid ∧ OvsCtxNoSliceAtArray C v_mid
  | .variant _ _ disc pre C _, .variant d' vs =>
    disc = d' ∧ ∃ v_mid, vs[pre.length]? = some v_mid ∧ OvsCtxNoSliceAtArray C v_mid
  | .array _ pre C _, .array vs =>
    ∃ v_mid, vs[pre.length]? = some v_mid ∧ OvsCtxNoSliceAtArray C v_mid
  | .slice _ pre C _, .slice vs =>
    ∃ v_mid, vs[pre.length]? = some v_mid ∧ OvsCtxNoSliceAtArray C v_mid
  | .box C, .box _ inner => OvsCtxNoSliceAtArray C inner
  | .borrowMut _ C, .borrowMut _ inner => OvsCtxNoSliceAtArray C inner
  | .loanShr _ C, .loanShr _ snap => OvsCtxNoSliceAtArray C snap
  | _, _ => False

/-- Pure syntactic check that `C` contains no `.slice` hop. -/
def _root_.Aeneas.Sym.SymValCtx.noSlice : SymValCtx → Bool
  | .hole => true
  | .slice _ _ _ _ => false
  | .tuple _ C _ | .variant _ _ _ _ C _ | .array _ _ C _
  | .box C | .borrowMut _ C | .loanShr _ C => C.noSlice

omit [LLBCBaseGS GF] in
private theorem ovr_false_keep {A B : IProp GF} :
    iprop(⌜False⌝ : IProp GF) ⊢@{IProp GF} A ∗ B := by
  iintro %hf; exact False.elim hf

private theorem ovr_list_split_lengths {pre post : List SymVal} {τs : List SymTy}
    {vs : List LLBCVal} {v_mid_sym : SymVal}
    (hlen : (pre ++ v_mid_sym :: post).length = τs.length ∧
      vs.length = (pre ++ v_mid_sym :: post).length) :
    ∃ (τ_pre : List SymTy) (τ_mid : SymTy) (τ_post : List SymTy)
      (vs_pre : List LLBCVal) (v_mid : LLBCVal) (vs_post : List LLBCVal),
      τs = τ_pre ++ τ_mid :: τ_post ∧ vs = vs_pre ++ v_mid :: vs_post ∧
      τ_pre.length = pre.length ∧ τ_post.length = post.length ∧
      vs_pre.length = pre.length ∧ vs_post.length = post.length := by
  have h1 : τs.length = pre.length + 1 + post.length := by
    rw [← hlen.1]; simp only [List.length_append, List.length_cons]; omega
  have h2 : vs.length = pre.length + 1 + post.length := by
    rw [hlen.2]; simp only [List.length_append, List.length_cons]; omega
  obtain ⟨τ_pre, τ_mid, τ_post, rfl, htp1, htp2⟩ := ovs_list_split_append h1
  obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp1, hvp2⟩ := ovs_list_split_append h2
  exact ⟨τ_pre, τ_mid, τ_post, vs_pre, v_mid, vs_post, rfl, rfl, htp1, htp2, hvp1, hvp2⟩

private theorem ovr_getElem?_append_cons {α : Type} (l₁ l₂ : List α) (x : α) :
    (l₁ ++ x :: l₂)[l₁.length]? = some x := by simp

/-- Derive `OvsCtxNoSliceAtArray C v_llbc` non-destructively when `C.noSlice = true`,
    `C.insideBorrowMut = false`, `C.insideLoanShr = false`, and `OwnValLoanFrac` holds. -/
theorem ovsCtxNoSliceAtArray_of_noSlice (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (C : SymValCtx) (τ : SymTy) (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal),
      C.insideBorrowMut = false → C.insideLoanShr = false → C.noSlice = true →
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
        OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ∗
          ⌜OvsCtxNoSliceAtArray C v_llbc⌝
  | .hole, _, _, _, _, _, _, _ => by iintro H; isplitl [H]; · { iexact H }; ipureintro; trivial
  | .borrowMut _ _, _, _, _, _, hnb, _, _ => by simp [SymValCtx.insideBorrowMut] at hnb
  | .loanShr _ _, _, _, _, _, _, hns, _ => by simp [SymValCtx.insideLoanShr] at hns
  | .slice _ _ _ _, _, _, _, _, _, _, hnsl => by simp [SymValCtx.noSlice] at hnsl
  | .tuple pre C_i post, τ, F, v_hole, v_llbc, hnb, hns, hnsl => by
    simp only [SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr, SymValCtx.noSlice] at hnb hns hnsl
    cases τ with
    | pattern base pat =>
      have hne_hole : SymValCtx.tuple pre C_i post ≠ .hole := by intro h; cases h
      have hne_ls : ∀ ℓ C', SymValCtx.tuple pre C_i post ≠ .loanShr ℓ C' := by intro _ _ h; cases h
      have hnot := ovs_pattern_hnot_of_plug (v_hole := v_hole) hne_hole hne_ls
      iintro Hfrac
      have hpiff := OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F ((SymValCtx.tuple pre C_i post).plug v_hole) base pat v_llbc hnot
      ihave Hbase0 := hpiff.1 $$ Hfrac
      icases (ovsCtxNoSliceAtArray_of_noSlice env L Γ Γ_symB S γt (.tuple pre C_i post) base F v_hole v_llbc hnb hns hnsl) $$
          Hbase0 with ⟨Hbase, %hrec⟩
      isplitl [Hbase]; · { iapply hpiff.2; iexact Hbase }; ipureintro; exact hrec
    | tuple τs =>
      cases v_llbc with
      | tuple vs =>
        iintro Hfrac
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) τs vs).1 $$ Hfrac with
          ⟨%hlen, Hlist⟩
        obtain ⟨τ_pre, τ_mid, τ_post, vs_pre, v_mid, vs_post, rfl, rfl, htp1, _, hvp1, _⟩ :=
          ovr_list_split_lengths hlen
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          τ_pre τ_mid τ_post vs_pre v_mid vs_post htp1 hvp1).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        icases (ovsCtxNoSliceAtArray_of_noSlice env L Γ Γ_symB S γt C_i τ_mid _ v_hole v_mid hnb hns hnsl) $$ Hmid with
          ⟨Hmid', %hrec⟩
        isplitl [Hmid' Hpre Hpost]
        · iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post)
            (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post)).2
          isplitr; · ipureintro; exact hlen
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            τ_pre τ_mid τ_post vs_pre v_mid vs_post htp1 hvp1).mpr
          isplitl [Hmid']; · iexact Hmid'
          iframe Hpre Hpost
        · ipureintro; refine ⟨v_mid, ?_, hrec⟩; rw [← hvp1]; exact ovr_getElem?_append_cons vs_pre vs_post v_mid
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
    | adt id rs ts cs trs =>
      cases v_llbc with
      | tuple vs =>
        cases hst : structFieldSymTys? env.krate id rs ts cs trs with
        | none =>
          dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
          dsimp only; rw [hst]; exact ovr_false_keep
        | some fTys =>
          iintro Hfrac
          irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
          icases (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post)
            id rs ts cs trs vs hst).1 $$ Hfrac with ⟨%hlen, Hlist⟩
          obtain ⟨τ_pre, τ_mid, τ_post, vs_pre, v_mid, vs_post, rfl, rfl, htp1, _, hvp1, _⟩ :=
            ovr_list_split_lengths hlen
          icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            τ_pre τ_mid τ_post vs_pre v_mid vs_post htp1 hvp1).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
          icases (ovsCtxNoSliceAtArray_of_noSlice env L Γ Γ_symB S γt C_i τ_mid _ v_hole v_mid hnb hns hnsl) $$ Hmid with
            ⟨Hmid', %hrec⟩
          isplitl [Hmid' Hpre Hpost]
          · iapply (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post)
              id rs ts cs trs (vs_pre ++ v_mid :: vs_post) hst).2
            isplitr; · ipureintro; exact hlen
            iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
              τ_pre τ_mid τ_post vs_pre v_mid vs_post htp1 hvp1).mpr
            isplitl [Hmid']; · iexact Hmid'
            iframe Hpre Hpost
          · ipureintro; refine ⟨v_mid, ?_, hrec⟩; rw [← hvp1]; exact ovr_getElem?_append_cons vs_pre vs_post v_mid
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
  | .variant tyId vid disc pre C_i post, τ, F, v_hole, v_llbc, hnb, hns, hnsl => by
    simp only [SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr, SymValCtx.noSlice] at hnb hns hnsl
    cases τ with
    | pattern base pat =>
      have hne_hole : SymValCtx.variant tyId vid disc pre C_i post ≠ .hole := by intro h; cases h
      have hne_ls : ∀ ℓ C', SymValCtx.variant tyId vid disc pre C_i post ≠ .loanShr ℓ C' := by intro _ _ h; cases h
      have hnot := ovs_pattern_hnot_of_plug (v_hole := v_hole) hne_hole hne_ls
      iintro Hfrac
      have hpiff := OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F ((SymValCtx.variant tyId vid disc pre C_i post).plug v_hole) base pat v_llbc hnot
      ihave Hbase0 := hpiff.1 $$ Hfrac
      icases (ovsCtxNoSliceAtArray_of_noSlice env L Γ Γ_symB S γt (.variant tyId vid disc pre C_i post) base F v_hole v_llbc hnb hns hnsl) $$
          Hbase0 with ⟨Hbase, %hrec⟩
      isplitl [Hbase]; · { iapply hpiff.2; iexact Hbase }; ipureintro; exact hrec
    | adt tyId' rs ts cs trs =>
      cases v_llbc with
      | variant d' vs =>
        by_cases hcond : tyId = tyId' ∧ disc = d'
        · rcases hcond with ⟨rfl, rfl⟩
          cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
          | none =>
            dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hen]; exact ovr_false_keep
          | some vTys =>
            iintro Hfrac
            irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
            icases (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc
              (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs hen).1 $$ Hfrac with ⟨%hlen, Hlist⟩
            obtain ⟨τ_pre, τ_mid, τ_post, vs_pre, v_mid, vs_post, rfl, rfl, htp1, _, hvp1, _⟩ :=
              ovr_list_split_lengths hlen
            icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
              τ_pre τ_mid τ_post vs_pre v_mid vs_post htp1 hvp1).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
            icases (ovsCtxNoSliceAtArray_of_noSlice env L Γ Γ_symB S γt C_i τ_mid _ v_hole v_mid hnb hns hnsl) $$ Hmid with
              ⟨Hmid', %hrec⟩
            isplitl [Hmid' Hpre Hpost]
            · iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc
                (pre ++ C_i.plug v_hole :: post) rs ts cs trs (vs_pre ++ v_mid :: vs_post) hen).2
              isplitr; · ipureintro; exact hlen
              iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
                τ_pre τ_mid τ_post vs_pre v_mid vs_post htp1 hvp1).mpr
              isplitl [Hmid']; · iexact Hmid'
              iframe Hpre Hpost
            · ipureintro; refine ⟨rfl, v_mid, ?_, hrec⟩; rw [← hvp1]; exact ovr_getElem?_append_cons vs_pre vs_post v_mid
        · dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
          have hf : (tyId == tyId' && disc == d') = false := by
            apply Bool.eq_false_iff.mpr; intro hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hcond hc
          simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact ovr_false_keep
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
  | .array elemTy pre C_i post, τ, F, v_hole, v_llbc, hnb, hns, hnsl => by
    simp only [SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr, SymValCtx.noSlice] at hnb hns hnsl
    cases τ with
    | pattern base pat =>
      have hne_hole : SymValCtx.array elemTy pre C_i post ≠ .hole := by intro h; cases h
      have hne_ls : ∀ ℓ C', SymValCtx.array elemTy pre C_i post ≠ .loanShr ℓ C' := by intro _ _ h; cases h
      have hnot := ovs_pattern_hnot_of_plug (v_hole := v_hole) hne_hole hne_ls
      iintro Hfrac
      have hpiff := OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F ((SymValCtx.array elemTy pre C_i post).plug v_hole) base pat v_llbc hnot
      ihave Hbase0 := hpiff.1 $$ Hfrac
      icases (ovsCtxNoSliceAtArray_of_noSlice env L Γ Γ_symB S γt (.array elemTy pre C_i post) base F v_hole v_llbc hnb hns hnsl) $$
          Hbase0 with ⟨Hbase, %hrec⟩
      isplitl [Hbase]; · { iapply hpiff.2; iexact Hbase }; ipureintro; exact hrec
    | array elemTy' len =>
      cases v_llbc with
      | array vs =>
        iintro Hfrac
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' (pre ++ C_i.plug v_hole :: post) len vs).1 $$ Hfrac with
          ⟨%hlen, Hlist⟩
        have hlen_rep : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        have hlen_eq : len = pre.length + 1 + post.length := hlen.1.symm.trans hlen_rep
        subst hlen_eq
        irevert Hlist
        rw [hlen_rep, ovs_replicate_split elemTy' pre.length post.length]
        iintro Hlist
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp1, _⟩ := ovs_list_split_append (by rw [hlen.2, hlen_rep])
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
          vs_pre v_mid vs_post (by simp) hvp1).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        icases (ovsCtxNoSliceAtArray_of_noSlice env L Γ Γ_symB S γt C_i elemTy' _ v_hole v_mid hnb hns hnsl) $$ Hmid with
          ⟨Hmid', %hrec⟩
        isplitl [Hmid' Hpre Hpost]
        · iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' (pre ++ C_i.plug v_hole :: post)
            (pre.length + 1 + post.length) (vs_pre ++ v_mid :: vs_post)).2
          isplitr; · ipureintro; exact hlen
          rw [hlen_rep, ovs_replicate_split elemTy' pre.length post.length]
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
            vs_pre v_mid vs_post (by simp) hvp1).mpr
          isplitl [Hmid']; · iexact Hmid'
          iframe Hpre Hpost
        · ipureintro; refine ⟨v_mid, ?_, hrec⟩; rw [← hvp1]; exact ovr_getElem?_append_cons vs_pre vs_post v_mid
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
  | .box C_i, τ, F, v_hole, v_llbc, hnb, hns, hnsl => by
    simp only [SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr, SymValCtx.noSlice] at hnb hns hnsl
    cases τ with
    | pattern base pat =>
      have hne_hole : SymValCtx.box C_i ≠ .hole := by intro h; cases h
      have hne_ls : ∀ ℓ C', SymValCtx.box C_i ≠ .loanShr ℓ C' := by intro _ _ h; cases h
      have hnot := ovs_pattern_hnot_of_plug (v_hole := v_hole) hne_hole hne_ls
      iintro Hfrac
      have hpiff := OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F ((SymValCtx.box C_i).plug v_hole) base pat v_llbc hnot
      ihave Hbase0 := hpiff.1 $$ Hfrac
      icases (ovsCtxNoSliceAtArray_of_noSlice env L Γ Γ_symB S γt (.box C_i) base F v_hole v_llbc hnb hns hnsl) $$
          Hbase0 with ⟨Hbase, %hrec⟩
      isplitl [Hbase]; · { iapply hpiff.2; iexact Hbase }; ipureintro; exact hrec
    | box innerTy =>
      cases v_llbc with
      | box p_heap inner_v =>
        iintro Hfrac
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        have hbiff := OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v
        ihave Hin0 := hbiff.1 $$ Hfrac
        icases (ovsCtxNoSliceAtArray_of_noSlice env L Γ Γ_symB S γt C_i innerTy F.atInner v_hole inner_v hnb hns hnsl) $$
            Hin0 with ⟨Hin, %hrec⟩
        isplitl [Hin]; · { iapply hbiff.2; iexact Hin }; ipureintro; exact hrec
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
termination_by C τ => (C.depth, sizeOf τ)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; simp [SymValCtx.depth])

/-- Non-destructive primary `OwnValCtxShape` extraction from `OwnValLoanFrac` for any 1-hole context `C`
    satisfying `C.insideBorrowMut = false`, `C.insideLoanShr = false`, and `OvsCtxNoSliceAtArray C v_llbc`. -/
theorem OwnValCtxShape_of_OwnValLoanFrac (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (C : SymValCtx) (τ : SymTy) (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal),
      C.insideBorrowMut = false → C.insideLoanShr = false →
      OvsCtxNoSliceAtArray C v_llbc →
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
        OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ∗
          ∃ (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
            ⌜OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl⌝
  | .hole, τ, _, _, v_llbc, _, _, _ => by
    iintro H; isplitl [H]; · { iexact H }; iexists τ, v_llbc, id; ipureintro; exact .hole τ v_llbc
  | .borrowMut _ _, _, _, _, _, hnb, _, _ => by
    simp [SymValCtx.insideBorrowMut] at hnb
  | .loanShr _ _, _, _, _, _, _, hns, _ => by
    simp [SymValCtx.insideLoanShr] at hns
  | .tuple pre C_i post, τ, F, v_hole, v_llbc, hnb, hns, hnsaa => by
    simp only [SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr] at hnb hns
    cases τ with
    | pattern base pat =>
      have hne_hole : SymValCtx.tuple pre C_i post ≠ .hole := by intro h; cases h
      have hne_ls : ∀ ℓ C', SymValCtx.tuple pre C_i post ≠ .loanShr ℓ C' := by intro _ _ h; cases h
      have hnot := ovs_pattern_hnot_of_plug (v_hole := v_hole) hne_hole hne_ls
      iintro Hfrac
      have hpiff := OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F ((SymValCtx.tuple pre C_i post).plug v_hole) base pat v_llbc hnot
      ihave Hbase0 := hpiff.1 $$ Hfrac
      icases (OwnValCtxShape_of_OwnValLoanFrac env L Γ Γ_symB S γt (.tuple pre C_i post)
          base F v_hole v_llbc hnb hns hnsaa) $$ Hbase0 with
        ⟨Hbase, %τ_sub, %v_sub, %repl, %hshape⟩
      isplitl [Hbase]; · { iapply hpiff.2; iexact Hbase }
      iexists τ_sub, v_sub, repl; ipureintro; exact .pattern hne_hole hne_ls hshape
    | tuple τs =>
      cases v_llbc with
      | tuple vs =>
        iintro Hfrac
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) τs vs).1 $$ Hfrac with
          ⟨%hlen, Hlist⟩
        obtain ⟨τ_pre, τ_mid, τ_post, vs_pre, v_mid, vs_post, rfl, rfl, htp1, htp2, hvp1, hvp2⟩ :=
          ovr_list_split_lengths hlen
        have hnsaa_i : OvsCtxNoSliceAtArray C_i v_mid := by
          obtain ⟨w, hw1, hw2⟩ := hnsaa
          rw [← hvp1, ovr_getElem?_append_cons] at hw1; cases hw1; exact hw2
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          τ_pre τ_mid τ_post vs_pre v_mid vs_post htp1 hvp1).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        icases (OwnValCtxShape_of_OwnValLoanFrac env L Γ Γ_symB S γt C_i τ_mid _ v_hole v_mid hnb hns hnsaa_i) $$ Hmid with
          ⟨Hmid', %τ_sub, %v_sub, %repl_i, %hshape_i⟩
        isplitl [Hmid' Hpre Hpost]
        · iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post)
            (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post)).2
          isplitr; · ipureintro; exact hlen
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            τ_pre τ_mid τ_post vs_pre v_mid vs_post htp1 hvp1).mpr
          isplitl [Hmid']; · iexact Hmid'
          iframe Hpre Hpost
        · iexists τ_sub, v_sub, (fun u => .tuple (vs_pre ++ repl_i u :: vs_post))
          ipureintro; exact .tuple htp1 htp2 hvp1 hvp2 hshape_i
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
    | adt id rs ts cs trs =>
      cases v_llbc with
      | tuple vs =>
        cases hst : structFieldSymTys? env.krate id rs ts cs trs with
        | none =>
          dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
          dsimp only; rw [hst]; exact ovr_false_keep
        | some fTys =>
          iintro Hfrac
          irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
          icases (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post)
            id rs ts cs trs vs hst).1 $$ Hfrac with ⟨%hlen, Hlist⟩
          obtain ⟨τ_pre, τ_mid, τ_post, vs_pre, v_mid, vs_post, rfl, rfl, htp1, htp2, hvp1, hvp2⟩ :=
            ovr_list_split_lengths hlen
          have hnsaa_i : OvsCtxNoSliceAtArray C_i v_mid := by
            obtain ⟨w, hw1, hw2⟩ := hnsaa
            rw [← hvp1, ovr_getElem?_append_cons] at hw1; cases hw1; exact hw2
          icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            τ_pre τ_mid τ_post vs_pre v_mid vs_post htp1 hvp1).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
          icases (OwnValCtxShape_of_OwnValLoanFrac env L Γ Γ_symB S γt C_i τ_mid _ v_hole v_mid hnb hns hnsaa_i) $$ Hmid with
            ⟨Hmid', %τ_sub, %v_sub, %repl_i, %hshape_i⟩
          isplitl [Hmid' Hpre Hpost]
          · iapply (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post)
              id rs ts cs trs (vs_pre ++ v_mid :: vs_post) hst).2
            isplitr; · ipureintro; exact hlen
            iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
              τ_pre τ_mid τ_post vs_pre v_mid vs_post htp1 hvp1).mpr
            isplitl [Hmid']; · iexact Hmid'
            iframe Hpre Hpost
          · iexists τ_sub, v_sub, (fun u => .tuple (vs_pre ++ repl_i u :: vs_post))
            ipureintro; exact .struct hst htp1 htp2 hvp1 hvp2 hshape_i
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
  | .variant tyId vid disc pre C_i post, τ, F, v_hole, v_llbc, hnb, hns, hnsaa => by
    simp only [SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr] at hnb hns
    cases τ with
    | pattern base pat =>
      have hne_hole : SymValCtx.variant tyId vid disc pre C_i post ≠ .hole := by intro h; cases h
      have hne_ls : ∀ ℓ C', SymValCtx.variant tyId vid disc pre C_i post ≠ .loanShr ℓ C' := by intro _ _ h; cases h
      have hnot := ovs_pattern_hnot_of_plug (v_hole := v_hole) hne_hole hne_ls
      iintro Hfrac
      have hpiff := OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F ((SymValCtx.variant tyId vid disc pre C_i post).plug v_hole) base pat v_llbc hnot
      ihave Hbase0 := hpiff.1 $$ Hfrac
      icases (OwnValCtxShape_of_OwnValLoanFrac env L Γ Γ_symB S γt (.variant tyId vid disc pre C_i post)
          base F v_hole v_llbc hnb hns hnsaa) $$ Hbase0 with
        ⟨Hbase, %τ_sub, %v_sub, %repl, %hshape⟩
      isplitl [Hbase]; · { iapply hpiff.2; iexact Hbase }
      iexists τ_sub, v_sub, repl; ipureintro; exact .pattern hne_hole hne_ls hshape
    | adt tyId' rs ts cs trs =>
      cases v_llbc with
      | variant d' vs =>
        by_cases hcond : tyId = tyId' ∧ disc = d'
        · rcases hcond with ⟨rfl, rfl⟩
          cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
          | none =>
            dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hen]; exact ovr_false_keep
          | some vTys =>
            iintro Hfrac
            irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
            icases (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc
              (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs hen).1 $$ Hfrac with ⟨%hlen, Hlist⟩
            obtain ⟨τ_pre, τ_mid, τ_post, vs_pre, v_mid, vs_post, rfl, rfl, htp1, htp2, hvp1, hvp2⟩ :=
              ovr_list_split_lengths hlen
            have hnsaa_i : OvsCtxNoSliceAtArray C_i v_mid := by
              obtain ⟨_, w, hw1, hw2⟩ := hnsaa
              rw [← hvp1, ovr_getElem?_append_cons] at hw1; cases hw1; exact hw2
            icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
              τ_pre τ_mid τ_post vs_pre v_mid vs_post htp1 hvp1).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
            icases (OwnValCtxShape_of_OwnValLoanFrac env L Γ Γ_symB S γt C_i τ_mid _ v_hole v_mid hnb hns hnsaa_i) $$ Hmid with
              ⟨Hmid', %τ_sub, %v_sub, %repl_i, %hshape_i⟩
            isplitl [Hmid' Hpre Hpost]
            · iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc
                (pre ++ C_i.plug v_hole :: post) rs ts cs trs (vs_pre ++ v_mid :: vs_post) hen).2
              isplitr; · ipureintro; exact hlen
              iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
                τ_pre τ_mid τ_post vs_pre v_mid vs_post htp1 hvp1).mpr
              isplitl [Hmid']; · iexact Hmid'
              iframe Hpre Hpost
            · iexists τ_sub, v_sub, (fun u => .variant disc (vs_pre ++ repl_i u :: vs_post))
              ipureintro; exact .variant hen htp1 htp2 hvp1 hvp2 hshape_i
        · dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
          have hf : (tyId == tyId' && disc == d') = false := by
            apply Bool.eq_false_iff.mpr; intro hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hcond hc
          simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact ovr_false_keep
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
  | .array elemTy pre C_i post, τ, F, v_hole, v_llbc, hnb, hns, hnsaa => by
    simp only [SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr] at hnb hns
    cases τ with
    | pattern base pat =>
      have hne_hole : SymValCtx.array elemTy pre C_i post ≠ .hole := by intro h; cases h
      have hne_ls : ∀ ℓ C', SymValCtx.array elemTy pre C_i post ≠ .loanShr ℓ C' := by intro _ _ h; cases h
      have hnot := ovs_pattern_hnot_of_plug (v_hole := v_hole) hne_hole hne_ls
      iintro Hfrac
      have hpiff := OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F ((SymValCtx.array elemTy pre C_i post).plug v_hole) base pat v_llbc hnot
      ihave Hbase0 := hpiff.1 $$ Hfrac
      icases (OwnValCtxShape_of_OwnValLoanFrac env L Γ Γ_symB S γt (.array elemTy pre C_i post)
          base F v_hole v_llbc hnb hns hnsaa) $$ Hbase0 with
        ⟨Hbase, %τ_sub, %v_sub, %repl, %hshape⟩
      isplitl [Hbase]; · { iapply hpiff.2; iexact Hbase }
      iexists τ_sub, v_sub, repl; ipureintro; exact .pattern hne_hole hne_ls hshape
    | array elemTy' len =>
      cases v_llbc with
      | array vs =>
        iintro Hfrac
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' (pre ++ C_i.plug v_hole :: post) len vs).1 $$ Hfrac with
          ⟨%hlen, Hlist⟩
        have hlen_rep : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        have hlen_eq : len = pre.length + 1 + post.length := hlen.1.symm.trans hlen_rep
        subst hlen_eq
        irevert Hlist
        rw [hlen_rep, ovs_replicate_split elemTy' pre.length post.length]
        iintro Hlist
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp1, hvp2⟩ := ovs_list_split_append (by rw [hlen.2, hlen_rep])
        have hnsaa_i : OvsCtxNoSliceAtArray C_i v_mid := by
          obtain ⟨w, hw1, hw2⟩ := hnsaa
          rw [← hvp1, ovr_getElem?_append_cons] at hw1; cases hw1; exact hw2
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
          vs_pre v_mid vs_post (by simp) hvp1).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        icases (OwnValCtxShape_of_OwnValLoanFrac env L Γ Γ_symB S γt C_i elemTy' _ v_hole v_mid hnb hns hnsaa_i) $$ Hmid with
          ⟨Hmid', %τ_sub, %v_sub, %repl_i, %hshape_i⟩
        isplitl [Hmid' Hpre Hpost]
        · iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' (pre ++ C_i.plug v_hole :: post)
            (pre.length + 1 + post.length) (vs_pre ++ v_mid :: vs_post)).2
          isplitr; · ipureintro; exact hlen
          rw [hlen_rep, ovs_replicate_split elemTy' pre.length post.length]
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
            vs_pre v_mid vs_post (by simp) hvp1).mpr
          isplitl [Hmid']; · iexact Hmid'
          iframe Hpre Hpost
        · iexists τ_sub, v_sub, (fun u => .array (vs_pre ++ repl_i u :: vs_post))
          ipureintro; exact .array hvp1 hvp2 hshape_i
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
  | .slice elemTy pre C_i post, τ, F, v_hole, v_llbc, hnb, hns, hnsaa => by
    simp only [SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr] at hnb hns
    cases τ with
    | pattern base pat =>
      have hne_hole : SymValCtx.slice elemTy pre C_i post ≠ .hole := by intro h; cases h
      have hne_ls : ∀ ℓ C', SymValCtx.slice elemTy pre C_i post ≠ .loanShr ℓ C' := by intro _ _ h; cases h
      have hnot := ovs_pattern_hnot_of_plug (v_hole := v_hole) hne_hole hne_ls
      iintro Hfrac
      have hpiff := OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F ((SymValCtx.slice elemTy pre C_i post).plug v_hole) base pat v_llbc hnot
      ihave Hbase0 := hpiff.1 $$ Hfrac
      icases (OwnValCtxShape_of_OwnValLoanFrac env L Γ Γ_symB S γt (.slice elemTy pre C_i post)
          base F v_hole v_llbc hnb hns hnsaa) $$ Hbase0 with
        ⟨Hbase, %τ_sub, %v_sub, %repl, %hshape⟩
      isplitl [Hbase]; · { iapply hpiff.2; iexact Hbase }
      iexists τ_sub, v_sub, repl; ipureintro; exact .pattern hne_hole hne_ls hshape
    | slice elemTy' =>
      cases v_llbc with
      | slice vs =>
        iintro Hfrac
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        icases (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' (pre ++ C_i.plug v_hole :: post) vs).1 $$ Hfrac with
          ⟨%hlen, Hlist⟩
        have hlen_rep : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        irevert Hlist
        rw [hlen_rep, ovs_replicate_split elemTy' pre.length post.length]
        iintro Hlist
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp1, hvp2⟩ := ovs_list_split_append (by rw [hlen, hlen_rep])
        have hnsaa_i : OvsCtxNoSliceAtArray C_i v_mid := by
          obtain ⟨w, hw1, hw2⟩ := hnsaa
          rw [← hvp1, ovr_getElem?_append_cons] at hw1; cases hw1; exact hw2
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
          vs_pre v_mid vs_post (by simp) hvp1).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        icases (OwnValCtxShape_of_OwnValLoanFrac env L Γ Γ_symB S γt C_i elemTy' _ v_hole v_mid hnb hns hnsaa_i) $$ Hmid with
          ⟨Hmid', %τ_sub, %v_sub, %repl_i, %hshape_i⟩
        isplitl [Hmid' Hpre Hpost]
        · iapply (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' (pre ++ C_i.plug v_hole :: post)
            (vs_pre ++ v_mid :: vs_post)).2
          isplitr; · ipureintro; exact hlen
          rw [hlen_rep, ovs_replicate_split elemTy' pre.length post.length]
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
            vs_pre v_mid vs_post (by simp) hvp1).mpr
          isplitl [Hmid']; · iexact Hmid'
          iframe Hpre Hpost
        · iexists τ_sub, v_sub, (fun u => .slice (vs_pre ++ repl_i u :: vs_post))
          ipureintro; exact .slice hvp1 hvp2 hshape_i
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
    | array _ _ =>
      cases v_llbc with
      | slice _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
      | _ => cases hnsaa
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
  | .box C_i, τ, F, v_hole, v_llbc, hnb, hns, hnsaa => by
    simp only [SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr] at hnb hns
    cases τ with
    | pattern base pat =>
      have hne_hole : SymValCtx.box C_i ≠ .hole := by intro h; cases h
      have hne_ls : ∀ ℓ C', SymValCtx.box C_i ≠ .loanShr ℓ C' := by intro _ _ h; cases h
      have hnot := ovs_pattern_hnot_of_plug (v_hole := v_hole) hne_hole hne_ls
      iintro Hfrac
      have hpiff := OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F ((SymValCtx.box C_i).plug v_hole) base pat v_llbc hnot
      ihave Hbase0 := hpiff.1 $$ Hfrac
      icases (OwnValCtxShape_of_OwnValLoanFrac env L Γ Γ_symB S γt (.box C_i)
          base F v_hole v_llbc hnb hns hnsaa) $$ Hbase0 with
        ⟨Hbase, %τ_sub, %v_sub, %repl, %hshape⟩
      isplitl [Hbase]; · { iapply hpiff.2; iexact Hbase }
      iexists τ_sub, v_sub, repl; ipureintro; exact .pattern hne_hole hne_ls hshape
    | box innerTy =>
      cases v_llbc with
      | box p_heap inner_v =>
        iintro Hfrac
        irevert Hfrac; dsimp only [SymValCtx.plug]; iintro Hfrac
        have hbiff := OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v
        ihave Hin0 := hbiff.1 $$ Hfrac
        icases (OwnValCtxShape_of_OwnValLoanFrac env L Γ Γ_symB S γt C_i innerTy F.atInner v_hole inner_v hnb hns hnsaa) $$
            Hin0 with ⟨Hin, %τ_sub, %v_sub, %repl_i, %hshape_i⟩
        isplitl [Hin]; · { iapply hbiff.2; iexact Hin }
        iexists τ_sub, v_sub, (fun u => .box p_heap (repl_i u))
        ipureintro; exact .box hshape_i
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; exact ovr_false_keep
termination_by C τ => (C.depth, sizeOf τ)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; simp [SymValCtx.depth])

/-- Non-destructive `OwnValCtxShape` extraction from `OwnValLoanFrac` for any `C.noSlice = true`
    context with `C.insideBorrowMut = false` and `C.insideLoanShr = false`. -/
theorem OwnValCtxShape_of_OwnValLoanFrac_noSlice (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (C : SymValCtx) (τ : SymTy) (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal)
    (hnb : C.insideBorrowMut = false) (hns : C.insideLoanShr = false) (hnsl : C.noSlice = true) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ∗
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
          ⌜OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl⌝ := by
  iintro Hfrac
  icases (ovsCtxNoSliceAtArray_of_noSlice env L Γ Γ_symB S γt C τ F v_hole v_llbc hnb hns hnsl) $$ Hfrac with
    ⟨Hfrac', %hnsaa⟩
  iapply (OwnValCtxShape_of_OwnValLoanFrac env L Γ Γ_symB S γt C τ F v_hole v_llbc hnb hns hnsaa)
  iexact Hfrac'

/-- Combined `OwnValLoanFrac` + `(evalTyAppPreds κ t).ownPlace` at arbitrary `t : TyApp`,
    generalizing `OwnValPlace` (`t = TyApp.ofPoly κ polyTy`) to inner `ValHole` target `TyApp`s. -/
noncomputable def OwnTyAppPlace (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (v_sym : SymVal) (τ : SymTy) (t : TyApp) (v_llbc : LLBCVal) : IProp GF :=
  iprop(OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ∗
    (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v_llbc)

theorem OwnValPlace_eq_OwnTyAppPlace (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (v_sym : SymVal) (τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal) :
    OwnValPlace env L Γ Γ_symB S γt F p v_sym τ polyTy v_llbc =
      OwnTyAppPlace env L Γ Γ_symB S γt F p v_sym τ (TyApp.ofPoly env.hκ.toInstCtx polyTy) v_llbc :=
  rfl

/-- Context-flexible 1-hole focus & plug for `OwnTyAppPlace`, pairing `OwnValLoanFrac_focus_ctx`
    with `LLBC.ownValPlace_hole_acc` and `OwnValCtxShape.setHole_toValHole_eq_repl` (`C ≠ .hole`). -/
theorem OwnPolyVal_focus_ctx (env : HiTypeEnv T GF Eff pc)
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal}
    {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hshape : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal)
    (t : TyApp) (p : MrPlace) (t' : TyApp) (p' : MrPlace) :
    LLBC.HasHolePlace env.hκ.toInstCtx t p v_llbc C.toValHole t' p' v_sub -∗
    OwnTyAppPlace env L Γ Γ_symB S γt F p (C.plug v_hole) τ t v_llbc -∗
      OwnTyAppPlace env L Γ Γ_symB S γt (F.atCtx C) p' v_hole τ_sub t' v_sub ∗
      (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
         (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
         (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
        ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
        OwnTyAppPlace env L' Γ' Γ_symB' S' γt F_hole' p' v_hole' τ_sub t' v_sub' -∗
        OwnTyAppPlace env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') p (C.plug v_hole') τ t (repl v_sub')) := by
  unfold OwnTyAppPlace
  iintro Hhole ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_focus_ctx hshape Γ Γ_symB γt F v_hole) $$ Hfrac with ⟨Hfrac_sub, Hwand_frac⟩
  icases (LLBC.ownValPlace_hole_acc env.hκ.toInstCtx) $$ Hhole Hpl with ⟨Hpl_sub, Hwand_pl⟩
  isplitl [Hfrac_sub Hpl_sub]
  · iframe Hfrac_sub Hpl_sub
  · iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx ⟨Hfrac', Hpl'⟩
    isplitl [Hfrac' Hwand_frac]
    · iapply Hwand_frac $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub'
      · ipureintro; exact hctx
      · iexact Hfrac'
    · iapply Hwand_pl $$ %v_sub' %(repl v_sub')
      · ipureintro; exact hshape.setHole_toValHole_eq_repl v_sub'
      · iexact Hpl'

/-- Placed 1-hole focus & plug on `OwnValPlace` (`polyTy : PolyTyId`) via `LLBC.ownPolyPlace_hole_acc`. -/
theorem OwnValPlace_focus_ctx (env : HiTypeEnv T GF Eff pc)
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal}
    {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hshape : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal)
    (polyTy : PolyTyId) (p : MrPlace) (t' : TyApp) (p' : MrPlace) :
    LLBC.HasHolePlace env.hκ.toInstCtx (TyApp.ofPoly env.hκ.toInstCtx polyTy) p v_llbc C.toValHole t' p' v_sub -∗
    OwnValPlace env L Γ Γ_symB S γt F p (C.plug v_hole) τ polyTy v_llbc -∗
      OwnTyAppPlace env L Γ Γ_symB S γt (F.atCtx C) p' v_hole τ_sub t' v_sub ∗
      (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
         (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
         (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
        ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
        OwnTyAppPlace env L' Γ' Γ_symB' S' γt F_hole' p' v_hole' τ_sub t' v_sub' -∗
        OwnValPlace env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') p (C.plug v_hole') τ polyTy (repl v_sub')) :=
  OwnPolyVal_focus_ctx env hshape Γ Γ_symB γt F v_hole (TyApp.ofPoly env.hκ.toInstCtx polyTy) p t' p'

/-- Same-context `OwnValPlace` 1-hole focus & plug preserving `(L, Γ, Γ_symB, S, F)` in-place. -/
theorem OwnValPlace_focus_ctx_same (env : HiTypeEnv T GF Eff pc)
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal}
    {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hshape : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal)
    (polyTy : PolyTyId) (p : MrPlace) (t' : TyApp) (p' : MrPlace) :
    LLBC.HasHolePlace env.hκ.toInstCtx (TyApp.ofPoly env.hκ.toInstCtx polyTy) p v_llbc C.toValHole t' p' v_sub -∗
    OwnValPlace env L Γ Γ_symB S γt F p (C.plug v_hole) τ polyTy v_llbc -∗
      OwnTyAppPlace env L Γ Γ_symB S γt (F.atCtx C) p' v_hole τ_sub t' v_sub ∗
      (∀ (v_hole' : SymVal) (v_sub' : LLBCVal),
        OwnTyAppPlace env L Γ Γ_symB S γt (F.atCtx C) p' v_hole' τ_sub t' v_sub' -∗
        OwnValPlace env L Γ Γ_symB S γt F p (C.plug v_hole') τ polyTy (repl v_sub')) := by
  iintro Hhole Hpl
  icases (OwnValPlace_focus_ctx env hshape Γ Γ_symB γt F v_hole polyTy p t' p') $$ Hhole Hpl with ⟨Hsub, Hwand⟩
  isplitl [Hsub]; · iexact Hsub
  iintro %v_hole' %v_sub' Hsub'
  have hpres : OvsCtxPreserves C L L Γ Γ Γ_symB Γ_symB S S :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
     fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hfr_eq : (F.plugCtx C (F.atCtx C)) = F := by
    cases F with | mk g =>
      apply congrArg BorShrFracMap.mk
      funext p0 ℓ0; exact BorShrFracMap.plugCtx_atCtx_self C ⟨g⟩ p0 ℓ0
  conv => rhs; rw [← hfr_eq]
  iapply Hwand $$ %L %Γ %Γ_symB %S %(F.atCtx C) %v_hole' %v_sub'
  · ipureintro; exact hpres
  · iexact Hsub'

end CtxShapeAndPolyFocus

/-! ## Section 2: `AdtCodecBridgeCoh` & Plain Symbolic Expansion (`expandSym*`) -/

section PlainExpandAndAdtCodec

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Predicate stating that `Γ` binds every `(σᵢ, τᵢ)` to `(Hᵢ, aᵢ)` matching `fs` and `a_hi : fs.HiTy`. -/
def BindSymFieldHiList (env : HiTypeEnv T GF Eff pc) (Γ : SymValTypedEnv T GF Eff pc) :
    List SymId → (τs : List SymTy) → (fs : FieldHiList T GF Eff pc) → fs.HiTy → Prop
  | [], [], .nil, () => True
  | σ :: σs, _ :: τs, .cons H rest, (a, a_rest) =>
    Γ.Binds σ H a ∧ BindSymFieldHiList env Γ σs τs rest a_rest
  | _, _, _, _ => False

/-- Coherence bundle connecting `ctx.adtCodec` (`unpackStruct?`/`packStruct?`/`unpackVariant?`/`packVariant?`),
    `HiCarrierBridge.rel`, `tupleHiTyRelWithSem`, `enumHiTyRelWithSem`, and `.pattern` (`M48`, `M49`). -/
structure AdtCodecBridgeCoh {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId)
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) : Type 2 where
  tuple_pack_rel :
    ∀ (elems : List SymTy) (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
      (br : TupleSemBridge pc fs tupSem) (hres_fs : FieldHiListResolved env elems fs)
      (hres_tup : env.resolve? (.tuple elems) = some (tupleHiTyRelWithSem fs tupSem br))
      (a : ctx.carrier (.tuple elems)) (b : fs.HiTy),
      FieldHiListCarrierRel env ctx bridge.rel elems fs hres_fs (cast (ctx.carrier_tuple elems) a) b →
      bridge.rel (.tuple elems) (tupleHiTyRelWithSem fs tupSem br) hres_tup a b
  struct_unpack_rel :
    ∀ (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int)
      (trs : List SymTraitRef) (fieldTys : List SymTy)
      (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
      (br : TupleSemBridge pc fs tupSem)
      (_hstruct : structFieldSymTys? env.krate id rs ts cs trs = some fieldTys)
      (hres_fs : FieldHiListResolved env fieldTys fs)
      (hres_adt : env.resolve? (.adt id rs ts cs trs) = some (tupleHiTyRelWithSem fs tupSem br))
      (a_adt : ctx.carrier (.adt id rs ts cs trs)) (a_hi : fs.HiTy),
      bridge.rel (.adt id rs ts cs trs) (tupleHiTyRelWithSem fs tupSem br) hres_adt a_adt a_hi →
      ∃ tup : rightProdType (fieldTys.map ctx.carrier),
        ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt = some tup ∧
        FieldHiListCarrierRel env ctx bridge.rel fieldTys fs hres_fs tup a_hi
  struct_pack_rel :
    ∀ (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int)
      (trs : List SymTraitRef) (fieldTys : List SymTy)
      (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
      (br : TupleSemBridge pc fs tupSem)
      (_hfields : structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (none, fieldTys))
      (_hstruct : structFieldSymTys? env.krate id rs ts cs trs = some fieldTys)
      (hres_fs : FieldHiListResolved env fieldTys fs)
      (hres_adt : env.resolve? (.adt id rs ts cs trs) = some (tupleHiTyRelWithSem fs tupSem br))
      (tup : rightProdType (fieldTys.map ctx.carrier)) (a_adt : ctx.carrier (.adt id rs ts cs trs))
      (_hpack : ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup = some a_adt)
      (b_hi : fs.HiTy),
      FieldHiListCarrierRel env ctx bridge.rel fieldTys fs hres_fs tup b_hi →
      bridge.rel (.adt id rs ts cs trs) (tupleHiTyRelWithSem fs tupSem br) hres_adt a_adt b_hi
  variant_unpack_rel :
    ∀ (id : TypeDeclId) (vid : VariantId) (disc : Int)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (fieldTys : List SymTy)
      (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
      (enumSem : SemTyInterp T GF pc)
      (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length)
      (_hdisc : (vars[vidFin]).disc = disc)
      (_henum : enumVariantFieldSymTys? env.krate id vid disc rs ts cs trs = some fieldTys)
      (hres_fs : FieldHiListResolved env fieldTys (vars[vidFin]).fields)
      (hres_adt : env.resolve? (.adt id rs ts cs trs) = some (enumHiTyRelWithSem vars hne enumSem br))
      (a_adt : ctx.carrier (.adt id rs ts cs trs)) (a_hi : EnumHiCarrier vars),
      bridge.rel (.adt id rs ts cs trs) (enumHiTyRelWithSem vars hne enumSem br) hres_adt a_adt a_hi →
      ∃ (hvid : a_hi.1 = vidFin) (tup : rightProdType (fieldTys.map ctx.carrier)),
        ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt = some (vid, disc, ⟨fieldTys, tup⟩) ∧
        FieldHiListCarrierRel env ctx bridge.rel fieldTys (vars[vidFin]).fields hres_fs tup
          (cast (congrArg (fun k : Fin vars.length => (vars[k]).fields.HiTy) hvid) a_hi.2)
  variant_pack_rel :
    ∀ (id : TypeDeclId) (vid : VariantId) (disc : Int)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (fieldTys : List SymTy)
      (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
      (enumSem : SemTyInterp T GF pc)
      (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length)
      (_hdisc : (vars[vidFin]).disc = disc)
      (_henum : enumVariantFieldSymTys? env.krate id vid disc rs ts cs trs = some fieldTys)
      (hres_fs : FieldHiListResolved env fieldTys (vars[vidFin]).fields)
      (hres_adt : env.resolve? (.adt id rs ts cs trs) = some (enumHiTyRelWithSem vars hne enumSem br))
      (tup : rightProdType (fieldTys.map ctx.carrier)) (a_adt : ctx.carrier (.adt id rs ts cs trs))
      (_hpack : ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup = some a_adt)
      (b_hi : (vars[vidFin]).fields.HiTy),
      FieldHiListCarrierRel env ctx bridge.rel fieldTys (vars[vidFin]).fields hres_fs tup b_hi →
      bridge.rel (.adt id rs ts cs trs) (enumHiTyRelWithSem vars hne enumSem br) hres_adt a_adt ⟨vidFin, b_hi⟩
  pattern_pack_rel :
    ∀ (γt : LLBCThreadId) (base : SymTy) (pat : TypePattern)
      (H_base H_pat : HiTyRel T GF Eff pc)
      (hres_b : env.resolve? base = some H_base)
      (hres_p : env.resolve? (.pattern base pat) = some H_pat)
      (a_base : ctx.carrier base) (b_base : H_base.HiTy) (v_llbc : LLBCVal),
      bridge.rel base H_base hres_b a_base b_base →
      H_base.ownRel γt b_base v_llbc ⊢@{IProp GF}
        ∃ b_pat : H_pat.HiTy,
          ⌜bridge.rel (.pattern base pat) H_pat hres_p (cast (ctx.carrier_pattern base pat).symm a_base) b_pat⌝ ∗
          H_pat.ownRel γt b_pat v_llbc

private theorem ovr_bindSymFieldHiList_insert_ne {env : HiTypeEnv T GF Eff pc}
    {Γ : SymValTypedEnv T GF Eff pc} {σ : SymId} {H : HiTyRel T GF Eff pc} {a : H.HiTy} :
    ∀ {σs : List SymId} {τs : List SymTy} {fs : FieldHiList T GF Eff pc} {a_hi : fs.HiTy},
      σ ∉ σs → σs.length = τs.length → BindSymFieldHiList env Γ σs τs fs a_hi →
      BindSymFieldHiList env (Γ.insert σ H a) σs τs fs a_hi
  | [], [], .nil, (), _, _, _ => trivial
  | [], _ :: _, _, _, _, hlen, _ | _ :: _, [], _, _, _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, .nil, _, _, _, hb => False.elim hb
  | [], [], .cons _ _, _, _, _, hb => False.elim hb
  | s :: ss, _ :: ts, .cons H₀ rest, (a₀, ar₀), hnot, hlen, ⟨hb₀, hbr₀⟩ =>
    ⟨(SymValTypedEnv.binds_insert_ne Γ (fun (heq : s = σ) => hnot (heq ▸ .head _)) H a).mpr hb₀,
     ovr_bindSymFieldHiList_insert_ne (fun hm => hnot (.tail _ hm)) (by simp at hlen; exact hlen) hbr₀⟩

/-- Helper inserting `(σᵢ, Hᵢ, aᵢ)` along a `FieldHiList` to build `OwnValLoanFracList` of `.sym`s. -/
theorem ovs_insertSymFieldHiList (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) :
    ∀ (k : Nat) (σs : List SymId) (τs : List SymTy) (fs : FieldHiList T GF Eff pc)
      (a_hi : fs.HiTy) (vs : List LLBCVal),
      σs.Nodup →
      σs.length = τs.length →
      FieldHiListResolved env τs fs →
      fs.ownRelList γt a_hi vs ⊢@{IProp GF}
        ∃ Γ' : SymValTypedEnv T GF Eff pc,
          ⌜(∀ s, s ∉ σs → Γ'.get? s = Γ.get? s) ∧
            BindSymFieldHiList env Γ' σs τs fs a_hi ∧
            vs.length = σs.length⌝ ∗
          OwnValLoanFracList env L Γ' Γ_symB S γt F k
            ((σs.zip τs).map fun (σ', ty) => .sym σ' ty) τs vs
  | k, [], [], .nil, (), [], _, _, _ => by
    iintro _
    iexists Γ
    isplitr; · ipureintro; exact ⟨fun _ _ => rfl, trivial, rfl⟩
    simp only [List.zip_nil_left, List.map_nil]
    iapply (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F k).mpr; itrivial
  | _, [], [], .nil, (), _ :: _, _, _, _ => by
    dsimp only [FieldHiList.ownRelList]
    iintro %hf; exact False.elim hf
  | _, _ :: _, [], _, _, _, _, hlen, _ | _, [], _ :: _, _, _, _, _, hlen, _ => by
    simp at hlen
  | _, _ :: _, _ :: _, .nil, _, _, _, _, hres => by cases hres
  | _, [], [], .cons _ _, _, _, _, _, hres => by cases hres
  | k, σ :: σs, τ :: τs, .cons H rest, (a, a_rest), [], _, _, _ => by
    dsimp only [FieldHiList.ownRelList]
    iintro %hf; exact False.elim hf
  | k, σ :: σs, τ :: τs, .cons H rest, (a, a_rest), v :: vs, hnd, hlen, hres => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.nodup_cons] at hnd
    rcases hres with ⟨hres_hd, hres_tl⟩
    dsimp only [FieldHiList.ownRelList]
    iintro ⟨Hhd, Htl⟩
    icases (ovs_insertSymFieldHiList env L Γ Γ_symB S γt F (k + 1) σs τs rest a_rest vs
      hnd.2 hlen hres_tl) $$ Htl with ⟨%Γ₁, %⟨hpres₁, hbind₁, hvlen₁⟩, Hlist₁⟩
    let Γ' := Γ₁.insert σ H a
    iexists Γ'
    isplitr
    · ipureintro
      refine ⟨fun s hs => ?_, ⟨SymValTypedEnv.binds_insert_self Γ₁ σ H a, ?_⟩, by simp [hvlen₁]⟩
      · have hne : s ≠ σ := fun heq => hs (heq ▸ .head _)
        have hnot' : s ∉ σs := fun hm => hs (.tail _ hm)
        exact (SymValTypedEnv.get?_insert_ne Γ₁ hne H a).trans (hpres₁ s hnot')
      · exact ovr_bindSymFieldHiList_insert_ne hnd.1 hlen hbind₁
    · simp only [List.zip_cons_cons, List.map_cons]
      iapply (OwnValLoanFracList_cons_iff env L Γ' Γ_symB S γt F k (.sym σ τ)
        ((σs.zip τs).map fun (σ', ty) => .sym σ' ty) τ τs v vs).mpr
      isplitl [Hhd]
      · iapply (OwnValLoanFrac_sym_iff env L Γ' Γ_symB S γt (F.atIdx k) σ τ τ v a hres_hd
          (SymValTypedEnv.binds_insert_self Γ₁ σ H a)).mpr
        iexact Hhd
      · iapply (OwnValLoanFracList_congr_ctx env γt (L₁ := L) (L₂ := L) (Γ₁ := Γ₁) (Γ₂ := Γ')
          (Γ_symB₁ := Γ_symB) (Γ_symB₂ := Γ_symB) (S₁ := S) (S₂ := S) (F₁ := F) (F₂ := F)
          (k + 1) ((σs.zip τs).map fun (σ', ty) => .sym σ' ty) τs vs
          (fun _ _ _ _ => rfl)
          (fun g hg s hs => by
            simp only [List.mem_map, Prod.exists] at hg
            rcases hg with ⟨s₀, t₀, hmem, rfl⟩
            simp only [SymVal.containsSym, beq_iff_eq] at hs; subst hs
            have hne : s ≠ σ := fun heq => hnd.1 (heq ▸ (List.of_mem_zip hmem).1)
            exact (SymValTypedEnv.get?_insert_ne Γ₁ hne H a).symm)
          (fun g hg s hs => by
            rcases List.mem_map.mp hg with ⟨⟨_, _⟩, _, rfl⟩
            simp [SymVal.containsSymB] at hs)
          (fun g hg s e hs => by
            rcases List.mem_map.mp hg with ⟨⟨_, _⟩, _, rfl⟩
            simp [SymVal.containsSymB] at hs)
          (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).mp
        iexact Hlist₁

/-- Pure carrier helper connecting `FieldHiListCarrierRel`, `BindSymFieldHiList`, and `bindSymsRightProd?`:
    for every index `i` (`σs[i]? = some σᵢ`, `τs[i]? = some τᵢ`), `vals' σᵢ τᵢ = some a_l1` satisfies
    `bridge.rel τᵢ Hᵢ hres_i a_l1 aᵢ` whenever `Γ.Binds σᵢ Hᵢ aᵢ`. -/
theorem bindSymsRightProd?_field_match {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {Γ : SymValTypedEnv T GF Eff pc} :
    ∀ (σs : List SymId) (τs : List SymTy) (fs : FieldHiList T GF Eff pc)
      (hres : FieldHiListResolved env τs fs)
      (tup : rightProdType (τs.map ctx.carrier)) (a_hi : fs.HiTy)
      (vals vals' : SymValEnv ctx),
      σs.Nodup → σs.length = τs.length →
      FieldHiListCarrierRel env ctx bridge.rel τs fs hres tup a_hi →
      BindSymFieldHiList env Γ σs τs fs a_hi →
      bindSymsRightProd? ctx σs τs tup vals = some vals' →
      (∀ s τ, s ∉ σs → vals' s τ = vals s τ) ∧
      (∀ (i : Nat) (σᵢ : SymId) (τᵢ : SymTy),
        σs[i]? = some σᵢ → τs[i]? = some τᵢ →
        ∃ (Hᵢ : HiTyRel T GF Eff pc) (hres_i : env.resolve? τᵢ = some Hᵢ)
          (aᵢ : Hᵢ.HiTy) (a_l1 : ctx.carrier τᵢ),
          Γ.Binds σᵢ Hᵢ aᵢ ∧ vals' σᵢ τᵢ = some a_l1 ∧ bridge.rel τᵢ Hᵢ hres_i a_l1 aᵢ) := by
  intro σs
  induction σs with
  | nil =>
    intro τs fs hres tup a_hi vals vals' _ hlen _ _ hbind
    cases τs with
    | nil =>
      simp only [bindSymsRightProd?, Option.some.injEq] at hbind; subst hbind
      exact ⟨fun _ _ _ => rfl, fun _ _ _ hs => by simp at hs⟩
    | cons _ _ => simp at hlen
  | cons σ₁ σs ih =>
    intro τs fs hres tup a_hi vals vals' hnd hlen hrel hbind_sym hbind
    rw [List.nodup_cons] at hnd
    cases τs with
    | nil => simp at hlen
    | cons τ₁ τs =>
      cases fs with
      | nil => cases hres
      | cons H₁ rest =>
        rcases a_hi with ⟨a₁, a_rest⟩
        rcases hres with ⟨hres₁, hres_rest⟩
        rcases hbind_sym with ⟨hb₁, hb_rest⟩
        cases σs with
        | nil =>
          cases τs with
          | cons _ _ => simp at hlen
          | nil =>
            cases rest with
            | cons _ _ => cases hb_rest
            | nil =>
              simp only [bindSymsRightProd?, Option.some.injEq] at hbind; subst hbind
              refine ⟨fun s τ hs => SymValEnv.insert_ne vals τ₁ τ tup (Or.inl fun heq => hs (heq ▸ .head _)),
                fun i σᵢ τᵢ hs ht => ?_⟩
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hs ht; subst hs ht
                exact ⟨H₁, hres₁, a₁, tup, hb₁, SymValEnv.insert_self vals σ₁ τ₁ tup, hrel⟩
              | succ j => simp at hs
        | cons σ₂ σs =>
          cases τs with
          | nil => simp at hlen
          | cons τ₂ τs =>
            cases rest with
            | nil => cases hres_rest
            | cons H₂ rest₂ =>
              rcases tup with ⟨a₁_l1, tup_tl⟩
              dsimp only [bindSymsRightProd?] at hbind
              obtain ⟨hpres_tl, hmatch_tl⟩ := ih (τ₂ :: τs) (.cons H₂ rest₂) hres_rest tup_tl a_rest
                (vals.insert σ₁ τ₁ a₁_l1) vals' hnd.2 (by simp at hlen; simp [hlen]) hrel.2 hb_rest hbind
              refine ⟨fun s τ hs => ?_, fun i σᵢ τᵢ hs ht => ?_⟩
              · have h1 : s ≠ σ₁ := fun heq => hs (heq ▸ .head _)
                have htl : s ∉ σ₂ :: σs := fun hm => hs (.tail _ hm)
                exact (hpres_tl s τ htl).trans (SymValEnv.insert_ne vals τ₁ τ a₁_l1 (Or.inl h1))
              · cases i with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hs ht; subst hs ht
                  have hne1 : σ₁ ∉ σ₂ :: σs := hnd.1
                  rw [hpres_tl σ₁ τ₁ hne1, SymValEnv.insert_self]
                  exact ⟨H₁, hres₁, a₁, a₁_l1, hb₁, rfl, hrel.1⟩
                | succ j =>
                  simp only [List.getElem?_cons_succ] at hs ht
                  exact hmatch_tl j σᵢ τᵢ hs ht

private theorem ovr_symList_frac_irrel (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F₁ F₂ : BorShrFracMap) :
    ∀ (σs : List SymId) (k : Nat) (tys : List SymTy) (vs : List LLBCVal),
      OwnValLoanFracList env L Γ Γ_symB S γt F₁ k
        ((σs.zip tys).map fun (σ', ty) => .sym σ' ty) tys vs ⊣⊢@{IProp GF}
      OwnValLoanFracList env L Γ Γ_symB S γt F₂ k
        ((σs.zip tys).map fun (σ', ty) => .sym σ' ty) tys vs
  | [] => fun k tys vs => by
    simp only [List.zip_nil_left, List.map_nil]
    cases tys <;> cases vs <;> unfold OwnValLoanFracList <;>
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def] <;> exact .rfl
  | σ :: σs => fun k tys vs => by
    cases tys with
    | nil =>
      simp only [List.zip_nil_right, List.map_nil]
      cases vs <;> unfold OwnValLoanFracList <;>
        rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def] <;> exact .rfl
    | cons ty tys =>
      cases vs with
      | nil =>
        unfold OwnValLoanFracList
        rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
      | cons v vs =>
        simp only [List.zip_cons_cons, List.map_cons]
        have hih := ovr_symList_frac_irrel env L Γ Γ_symB S γt F₁ F₂ σs (k + 1) tys vs
        have hhd : OwnValLoanFrac env L Γ Γ_symB S γt (F₁.atIdx k) (.sym σ ty) ty v ⊣⊢@{IProp GF}
            OwnValLoanFrac env L Γ Γ_symB S γt (F₂.atIdx k) (.sym σ ty) ty v := by
          unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
          exact .rfl
        refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F₁ k
          (.sym σ ty) ((σs.zip tys).map fun (σ', ty) => .sym σ' ty) ty tys v vs).trans ?_
        refine BI.BiEntails.trans ⟨BI.sep_mono hhd.1 hih.1, BI.sep_mono hhd.2 hih.2⟩ ?_
        exact (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F₂ k
          (.sym σ ty) ((σs.zip tys).map fun (σ', ty) => .sym σ' ty) ty tys v vs).symm

/-- Plain `expandSymTuple` helper for the empty `0`-tuple case (`unitHiTyRel pc`). -/
theorem OwnValLoanFrac_expandSymTuple_unit (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (σ : SymId) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ (.tuple [])) (.tuple []) v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F' (.tuple []) (.tuple []) v_llbc := by
  have hres : env.resolve? (.tuple []) = some (unitHiTyRel pc) := resolveSymHiTyRel?_unit env
  refine (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F σ (.tuple []) (.tuple []) v_llbc hres).1.trans ?_
  iintro ⟨%a, _, Hown⟩
  cases a
  irevert Hown; rw [unitHiTyRel_ownRel]; iintro %heq
  subst heq
  rw [show (LLBCVal.unit : LLBCVal) = .tuple [] from rfl]
  iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F' [] [] []).mpr
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F' 0).mpr; itrivial

/-- Expand plain `.sym σ (.tuple elemTys)` (`expandSymTuple`) into `.tuple (σᵢ ↦ .sym σᵢ tyᵢ)`
    over extended `Γ'`, preserving all symbols outside `σs` and binding `BindSymFieldHiList`. -/
theorem OwnValLoanFrac_expandSymTuple (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (σ : SymId)
    (elemTys : List SymTy) (σs : List SymId) (v_llbc : LLBCVal)
    {fs : FieldHiList T GF Eff pc} {tupSem : SemTyInterp T GF pc}
    (br : TupleSemBridge pc fs tupSem)
    (hres : env.resolve? (.tuple elemTys) = some (tupleHiTyRelWithSem fs tupSem br))
    (hres_fs : FieldHiListResolved env elemTys fs)
    (hnd : σs.Nodup) (hlen : σs.length = elemTys.length) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ (.tuple elemTys)) (.tuple elemTys) v_llbc ⊢@{IProp GF}
      ∃ (Γ' : SymValTypedEnv T GF Eff pc) (a_hi : fs.HiTy),
        ⌜Γ.Binds σ (tupleHiTyRelWithSem fs tupSem br) a_hi ∧
          (∀ s, s ∉ σs → Γ'.get? s = Γ.get? s) ∧
          BindSymFieldHiList env Γ' σs elemTys fs a_hi⌝ ∗
        OwnValLoanFrac env L Γ' Γ_symB S γt F'
          (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) (.tuple elemTys) v_llbc := by
  refine (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F σ (.tuple elemTys) (.tuple elemTys)
    v_llbc hres).1.trans ?_
  iintro ⟨%a_hi, %hb_σ, Hown⟩
  cases v_llbc with
  | tuple vs =>
    irevert Hown; dsimp only [tupleHiTyRelWithSem]; iintro Hown
    icases (ovs_insertSymFieldHiList env L Γ Γ_symB S γt F' 0 σs elemTys fs a_hi vs hnd hlen hres_fs) $$
        Hown with ⟨%Γ', %⟨hpres, hbind, hvlen⟩, Hlist'⟩
    iexists Γ', a_hi
    isplitr; · ipureintro; exact ⟨hb_σ, hpres, hbind⟩
    iapply (OwnValLoanFrac_tuple_iff env L Γ' Γ_symB S γt F'
      ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty) elemTys vs).mpr
    isplitr; · ipureintro; simp [hlen, hvlen]
    iexact Hlist'
  | _ => irevert Hown; dsimp only [tupleHiTyRelWithSem]; iintro %hf; cases hf

/-- Expand plain `.sym σ (.adt id rs ts cs trs)` (`expandSymStruct`, `var? = none`) into
    `.tuple (σᵢ ↦ .sym σᵢ fieldTyᵢ)` over extended `Γ'`. -/
theorem OwnValLoanFrac_expandSymStruct (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (σ : SymId)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int)
    (trs : List SymTraitRef) (fieldTys : List SymTy) (σs : List SymId) (v_llbc : LLBCVal)
    {fs : FieldHiList T GF Eff pc} {tupSem : SemTyInterp T GF pc}
    (br : TupleSemBridge pc fs tupSem)
    (hstruct : structFieldSymTys? env.krate id rs ts cs trs = some fieldTys)
    (hres : env.resolve? (.adt id rs ts cs trs) = some (tupleHiTyRelWithSem fs tupSem br))
    (hres_fs : FieldHiListResolved env fieldTys fs)
    (hnd : σs.Nodup) (hlen : σs.length = fieldTys.length) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ (.adt id rs ts cs trs)) (.adt id rs ts cs trs) v_llbc ⊢@{IProp GF}
      ∃ (Γ' : SymValTypedEnv T GF Eff pc) (a_hi : fs.HiTy),
        ⌜Γ.Binds σ (tupleHiTyRelWithSem fs tupSem br) a_hi ∧
          (∀ s, s ∉ σs → Γ'.get? s = Γ.get? s) ∧
          BindSymFieldHiList env Γ' σs fieldTys fs a_hi⌝ ∗
        OwnValLoanFrac env L Γ' Γ_symB S γt F'
          (.tuple ((σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty)) (.adt id rs ts cs trs) v_llbc := by
  refine (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F σ
    (.adt id rs ts cs trs) (.adt id rs ts cs trs) v_llbc hres).1.trans ?_
  iintro ⟨%a_hi, %hb_σ, Hown⟩
  cases v_llbc with
  | tuple vs =>
    irevert Hown; dsimp only [tupleHiTyRelWithSem]; iintro Hown
    icases (ovs_insertSymFieldHiList env L Γ Γ_symB S γt F' 0 σs fieldTys fs a_hi vs hnd hlen hres_fs) $$
        Hown with ⟨%Γ', %⟨hpres, hbind, hvlen⟩, Hlist'⟩
    iexists Γ', a_hi
    isplitr; · ipureintro; exact ⟨hb_σ, hpres, hbind⟩
    iapply (OwnValLoanFrac_struct_iff env L Γ' Γ_symB S γt F'
      ((σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty) id rs ts cs trs vs hstruct).mpr
    isplitr; · ipureintro; simp [hlen, hvlen]
    iexact Hlist'
  | _ => irevert Hown; dsimp only [tupleHiTyRelWithSem]; iintro %hf; cases hf

/-- Expand plain `.sym σ (.adt id rs ts cs trs)` (`expandSymStruct`, single-variant enum
    `var? = some (vid, disc)`) into `.variant id vid disc (σᵢ ↦ .sym σᵢ fieldTyᵢ)` over extended `Γ'`. -/
theorem OwnValLoanFrac_expandSymVariant (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (σ : SymId)
    (id : TypeDeclId) (vid : VariantId) (disc : Int) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef) (fieldTys : List SymTy) (σs : List SymId) (v_llbc : LLBCVal)
    {vars : List (EnumVariantHiSpec T GF Eff pc)} {hne : 0 < vars.length} {enumSem : SemTyInterp T GF pc}
    (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length)
    (hdisc : (vars[vidFin]).disc = disc)
    (henum : enumVariantFieldSymTys? env.krate id vid disc rs ts cs trs = some fieldTys)
    (hres : env.resolve? (.adt id rs ts cs trs) = some (enumHiTyRelWithSem vars hne enumSem br))
    (hres_fs : FieldHiListResolved env fieldTys (vars[vidFin]).fields)
    (hnd : σs.Nodup) (hlen : σs.length = fieldTys.length)
    (hvid : ∀ (a_hi : EnumHiCarrier vars), Γ.Binds σ (enumHiTyRelWithSem vars hne enumSem br) a_hi → a_hi.1 = vidFin) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ (.adt id rs ts cs trs)) (.adt id rs ts cs trs) v_llbc ⊢@{IProp GF}
      ∃ (Γ' : SymValTypedEnv T GF Eff pc) (a_hi : EnumHiCarrier vars) (hveq : a_hi.1 = vidFin),
        ⌜Γ.Binds σ (enumHiTyRelWithSem vars hne enumSem br) a_hi ∧
          (∀ s, s ∉ σs → Γ'.get? s = Γ.get? s) ∧
          BindSymFieldHiList env Γ' σs fieldTys (vars[vidFin]).fields
            (cast (congrArg (fun k : Fin vars.length => (vars[k]).fields.HiTy) hveq) a_hi.2)⌝ ∗
        OwnValLoanFrac env L Γ' Γ_symB S γt F'
          (.variant id vid disc ((σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty))
          (.adt id rs ts cs trs) v_llbc := by
  refine (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F σ
    (.adt id rs ts cs trs) (.adt id rs ts cs trs) v_llbc hres).1.trans ?_
  iintro ⟨%a_hi, %hb_σ, Hown⟩
  have hveq : a_hi.1 = vidFin := hvid a_hi hb_σ
  cases v_llbc with
  | variant d' vs =>
    irevert Hown; dsimp only [enumHiTyRelWithSem, enumOwnRel]; iintro Hown
    by_cases hdeq : ((vars[a_hi.1]).disc == d') = true
    · irevert Hown; simp only [hdeq, ↓reduceIte]; iintro Hown
      have hd_eq : disc = d' := by
        have h1 : (vars[a_hi.1]).disc = d' := beq_iff_eq.mp hdeq
        rw [← hdisc, ← h1]; cases hveq; rfl
      subst hd_eq
      let a_vid : (vars[vidFin]).fields.HiTy :=
        cast (congrArg (fun k : Fin vars.length => (vars[k]).fields.HiTy) hveq) a_hi.2
      have Hown' : (vars[a_hi.1]).fields.ownRelList γt a_hi.2 vs =
          (vars[vidFin]).fields.ownRelList γt a_vid vs := by
        cases a_hi with | mk k v => dsimp only at hveq; subst hveq; rfl
      irevert Hown; rw [Hown']; iintro Hown
      icases (ovs_insertSymFieldHiList env L Γ Γ_symB S γt F' 0 σs fieldTys (vars[vidFin]).fields
          a_vid vs hnd hlen hres_fs) $$ Hown with ⟨%Γ', %⟨hpres, hbind, hvlen⟩, Hlist'⟩
      iexists Γ', a_hi, hveq
      isplitr; · ipureintro; exact ⟨hb_σ, hpres, hbind⟩
      iapply (OwnValLoanFrac_variant_iff env L Γ' Γ_symB S γt F' id vid disc
        ((σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty) rs ts cs trs vs henum).mpr
      isplitr; · ipureintro; simp [hlen, hvlen]
      iexact Hlist'
    · irevert Hown; simp only [hdeq, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
  | _ => irevert Hown; dsimp only [enumHiTyRelWithSem, enumOwnRel]; iintro %hf; cases hf

/-- Expand plain `.sym σ (.box innerTy)` (`expandSymBox`) into `.box (.sym σ' innerTy)` over
    `Γ.insert σ' H_in a_box`. -/
theorem OwnValLoanFrac_expandSymBox (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (σ σ' : SymId) (innerTy : SymTy) (v_llbc : LLBCVal)
    {H_in : HiTyRel T GF Eff pc} {boxSem : SemTyInterp T GF pc}
    (br : BoxSemBridge pc H_in.semInterp boxSem)
    (hres_in : env.resolve? innerTy = some H_in)
    (hres_box : env.resolve? (.box innerTy) = some (boxHiTyRelWithSem H_in boxSem br)) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ (.box innerTy)) (.box innerTy) v_llbc ⊢@{IProp GF}
      ∃ a_box : H_in.HiTy,
        ⌜Γ.Binds σ (boxHiTyRelWithSem H_in boxSem br) a_box⌝ ∗
        OwnValLoanFrac env L (Γ.insert σ' H_in a_box) Γ_symB S γt F'
          (.box (.sym σ' innerTy)) (.box innerTy) v_llbc := by
  refine (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F σ
    (.box innerTy) (.box innerTy) v_llbc hres_box).1.trans ?_
  iintro ⟨%a_box, %hb_σ, Hown⟩
  cases v_llbc with
  | box p_heap inner_v =>
    irevert Hown; dsimp only [boxHiTyRelWithSem, boxOwnRel]; iintro Hown
    iexists a_box
    isplitr; · ipureintro; exact hb_σ
    iapply (OwnValLoanFrac_box_iff env L (Γ.insert σ' H_in a_box) Γ_symB S γt F'
      (.sym σ' innerTy) innerTy p_heap inner_v).mpr
    iapply (OwnValLoanFrac_sym_iff env L (Γ.insert σ' H_in a_box) Γ_symB S γt F'.atInner
      σ' innerTy innerTy inner_v (H_τ := H_in) a_box hres_in
      (SymValTypedEnv.binds_insert_self Γ σ' H_in a_box)).mpr
    iexact Hown
  | _ => irevert Hown; dsimp only [boxHiTyRelWithSem, boxOwnRel]; iintro %hf; cases hf

end PlainExpandAndAdtCodec

/-! ## Section 3: Unsized `endMutLoan`, Unsized `expandSymRefMut`, & `EvalSymVal` -> `HiTyRel` -/

section UnsizedEndAndEvalSymVal

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem ovr_bigSepL2_to_arrayOwnRelList {H_elem : HiTyRel T GF Eff pc} {γt : LLBCThreadId} :
    ∀ (xs : List H_elem.HiTy) (vs : List LLBCVal),
      ([∗list] a_i; v_i ∈ xs; vs, H_elem.ownRel γt a_i v_i) ⊢@{IProp GF}
        arrayOwnRelList H_elem γt xs vs
  | [], [] => by dsimp only [arrayOwnRelList]; exact (BigSepL2.bigSepL2_nil (PROP := IProp GF)).1
  | [], _ :: _ | _ :: _, [] => by
    iintro H; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
  | a :: xs, v :: vs => by
    rw [BigSepL2.bigSepL2_cons.to_eq]; dsimp only [arrayOwnRelList]
    iintro ⟨Hh, Ht⟩
    isplitl [Hh]; · iexact Hh
    · iapply (ovr_bigSepL2_to_arrayOwnRelList xs vs); iexact Ht

private theorem ovr_arrayOwnRelList_to_bigSepL2 {H_elem : HiTyRel T GF Eff pc} {γt : LLBCThreadId} :
    ∀ (xs : List H_elem.HiTy) (vs : List LLBCVal),
      arrayOwnRelList H_elem γt xs vs ⊢@{IProp GF}
        ([∗list] a_i; v_i ∈ xs; vs, H_elem.ownRel γt a_i v_i)
  | [], [] => by dsimp only [arrayOwnRelList]; exact (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2
  | [], _ :: _ | _ :: _, [] => by
    dsimp only [arrayOwnRelList]; iintro %hf; exact False.elim hf
  | a :: xs, v :: vs => by
    rw [BigSepL2.bigSepL2_cons.to_eq]; dsimp only [arrayOwnRelList]
    iintro ⟨Hh, Ht⟩
    isplitl [Hh]; · iexact Hh
    · iapply (ovr_arrayOwnRelList_to_bigSepL2 xs vs); iexact Ht

/-- Reverse `endMutLoan` bridge for `&mut [T; N] -> &mut [T]` when the slice pointee was
    abstracted as `.sym σ (.slice elemTy_v)`: recovers `ownValPlace` on thin `[T; N]` at
    `p_thin` paired with `OwnValLoanFrac` on `.sym σ (.array elemTy N)` at `.array elemTy N`
    under `Γ' := Γ.insert σ (arrayHiTyRel ...) ⟨xs_hi, hlen⟩`. -/
theorem OwnValLoanFrac_endMutLoan_unsize_sym_to_array (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F F' : BorShrFracMap)
    (ℓ : LLBC.Loan) (σ : SymId) (elemTy_v elemTy : SymTy) (N : Nat)
    (ρ' : RegionVar) (p_thin : MrPlace) (v_llbc : LLBCVal)
    {arrPty elemPty : PolyTyId} {arrRty : ResolvedTy} {count : PolyConst}
    {H_elem : HiTyRel T GF Eff pc} {I_slice : SemTyInterp T GF pc}
    (br : SliceSemBridge pc H_elem.semInterp I_slice)
    (hsem : env.resolveSem? (.slice elemTy) = some I_slice)
    (hres_sl : env.resolve? (.slice elemTy) = some (sliceHiTyRelWithSem H_elem I_slice br))
    (hunsized : I_slice.resolvedTy.pointee.layout.isSized = false)
    (hres_arr : env.hκ.toInstCtx.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elemPty count))
    (hres_elem : env.hκ.toInstCtx.resolvePoly? elemPty false 64 = .ok H_elem.semInterp.resolvedTy)
    (harr : arrRty.ty = .Array H_elem.semInterp.resolvedTy.ty (Int.ofNat N))
    (hsliceTy : I_slice.resolvedTy.ty = .Slice H_elem.semInterp.resolvedTy.ty)
    {elemSz : Size} {elemAl : Align}
    (helay : H_elem.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf_arr : (Ty.Array H_elem.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (hres_sym_arr : env.resolve? (.array elemTy N) = some (arrayHiTyRel H_elem N elemSz elemAl helay hwf_arr))
    (hOwnToVal : ∀ γt' p' v', H_elem.semInterp.ownPlace γt' p' v' ⊢@{IProp GF}
      ownValPlace env.hκ.toInstCtx γt' p' elemPty v')
    (hmeta : p_thin.ptr.metadata = none)
    (hlen_xs : ∀ xs_hi : List H_elem.HiTy,
      Γ.Binds σ (sliceHiTyRelWithSem H_elem I_slice br) xs_hi → xs_hi.length = N) :
    (L ℓ ↦addr p_thin) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ (.sym σ (.slice elemTy_v)))
        (.ref ρ' (.slice elemTy) .Mut) v_llbc ⊢@{IProp GF}
      ∃ (xs_hi : List H_elem.HiTy) (hx : xs_hi.length = N) (vs : List LLBCVal),
        ⌜Γ.Binds σ (sliceHiTyRelWithSem H_elem I_slice br) xs_hi⌝ ∗
        ownValPlace env.hκ.toInstCtx γt p_thin arrPty (.array vs) ∗
        OwnValLoanFrac env L
          (Γ.insert σ (arrayHiTyRel H_elem N elemSz elemAl helay hwf_arr) ⟨xs_hi, hx⟩)
          Γ_symB S γt F' (.sym σ (.array elemTy N)) (.array elemTy N) (.array vs) := by
  iintro ⟨#Haddr_thin, Hfrac⟩
  icases (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ (.sym σ (.slice elemTy_v)) ρ'
      (.slice elemTy) v_llbc hsem hunsized).mp $$ Hfrac with
    ⟨%ℓ_w, %p', %v_in, _, #Haddr_w, Hdisj, Hpl, Hin⟩
  icases (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F.atInner σ (.slice elemTy_v)
      (.slice elemTy) v_in hres_sl).mp $$ Hin with ⟨%xs_hi, %hb, Hsl_own_rel⟩
  have hxsN : xs_hi.length = N := hlen_xs xs_hi hb
  cases v_in with
  | slice vs =>
    irevert Hsl_own_rel; dsimp only [sliceHiTyRelWithSem, sliceOwnRel]; iintro Hsl_own_rel
    icases ((BI.and_intro (BigSepL2.bigSepL2_length (PROP := IProp GF) (l1 := xs_hi) (l2 := vs)
        (Φ := fun _ a_i v_i => H_elem.ownRel γt a_i v_i)) .rfl).trans
      BI.persistent_and_sep_mp) $$ Hsl_own_rel with ⟨%hlen_vs, Hsl_own_rel⟩
    have hvsN : vs.length = N := hlen_vs.symm.trans hxsN
    have hvs_int : Int.ofNat vs.length = Int.ofNat N := congrArg Int.ofNat hvsN
    ihave Hsl_own := (br.ownPlace_slice_iff γt p' vs).mp $$ Hpl
    iunfold sliceOwnPlace at Hsl_own
    icases Hsl_own with ⟨%⟨hpm', hal', hal_addr', hnz', husize'⟩, Helems⟩
    icases Hdisj with ⟨%heq_w | ⟨%p_thin', %N', %arrMiniTy, %id, %off, #Ha_thin', #Hpm, %⟨_, hw', hal_eq', _, harrTy⟩⟩⟩
    · subst heq_w
      ihave %hp_eq := loanAddrTok_agree_wand $$ Haddr_w Haddr_thin
      subst hp_eq; rw [hmeta] at hpm'; cases hpm'
    · ihave %hp_thin_eq := loanAddrTok_agree_wand $$ Ha_thin' Haddr_thin
      have heq_N : N' = N := by
        have hm1 : p'.ptr.metadata = some (.ElementCount (Int.ofNat N')) := by
          rw [hw']; simp [ThinPointer.widen]
        rw [hm1, hvs_int] at hpm'
        exact Int.ofNat.inj (_root_.MiniRust.PointerMeta.ElementCount.inj (Option.some.inj hpm'))
      have harr_eq : arrMiniTy = arrRty.ty :=
        (harrTy H_elem.semInterp.resolvedTy.ty hsliceTy).trans (by rw [heq_N, harr])
      rw [hp_thin_eq] at hw' hal_eq'
      rw [heq_N] at hw'
      have hnz_thin : p_thin.ptr.thin_pointer.addr ≠ 0 := by
        have htp : p'.ptr.thin_pointer = p_thin.ptr.thin_pointer := by rw [hw']; simp [ThinPointer.widen]
        rw [← htp]; exact hnz'
      have husize_N : (IntType.usizeTy T).canRepresent (Int.ofNat N) = true := by
        rw [← hvs_int]; exact husize'
      have hp_wide_eq :
          { p_thin with ptr := p_thin.ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat N))) } = p' := by
        cases p_thin; cases p'; dsimp only at hw' hal_eq'; subst hw' hal_eq'; rfl
      have helay_eq : br.elem_sz = elemSz ∧ br.elem_al = elemAl := by
        have h := Option.some.inj (br.elem_layout.symm.trans helay); cases h; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := helay_eq
      iexists xs_hi, hxsN, vs
      isplitr; · ipureintro; exact hb
      isplitl [Helems]
      · iapply (LLBC.ownValPlace_array_iff_ownSlicePlace env.hκ.toInstCtx hres_arr hgp hres_elem harr
            br.elem_layout γt p_thin vs hnz_thin husize_N).mpr
        isplitr; · ipureintro; exact ⟨hvsN, hvs_int⟩
        isplitr
        · iexists id, off; rw [hp_thin_eq, harr_eq]; iexact Hpm
        · rw [hp_wide_eq]
          unfold LLBC.ownSlicePlace
          iexists H_elem.semInterp.resolvedTy, br.elem_sz, br.elem_al
          isplitr; · ipureintro; exact ⟨hres_elem, br.elem_layout, hpm', hal', hal_addr', hnz', husize'⟩
          · iapply BigSepL.bigSepL_mono; · { intro i v _; exact hOwnToVal γt _ v }
            iexact Helems
      · let arrH := arrayHiTyRel H_elem N br.elem_sz br.elem_al helay hwf_arr
        let arrVal : arrH.HiTy := ⟨xs_hi, hxsN⟩
        iapply (OwnValLoanFrac_sym_iff env L (Γ.insert σ arrH arrVal)
            Γ_symB S γt F' σ (.array elemTy N) (.array elemTy N) (.array vs) arrVal
            hres_sym_arr (SymValTypedEnv.binds_insert_self Γ σ arrH arrVal)).mpr
        dsimp only [arrH, arrVal, arrayHiTyRel, arrayHiTyRelWithSem]
        iapply (ovr_bigSepL2_to_arrayOwnRelList xs_hi vs); iexact Hsl_own_rel
  | _ => irevert Hsl_own_rel; dsimp only [sliceHiTyRelWithSem, sliceOwnRel]; iintro %hf; cases hf

/-- Reverse `endMutLoan` bridge for `&mut [T; N] -> &mut [T]` when the slice pointee was
    abstracted as `.symB σ (.slice elemTy_v)` whose entry `e` holds `.slice` or `.sym`:
    recovers `ownValPlace` on thin `[T; N]` at `p_thin` paired with `OwnValLoanFrac` on
    `.symB σ (.array elemTy N)` at `.array elemTy N` (`Γ_symB'`, optional `Γ'`). -/
theorem OwnValLoanFrac_endMutLoan_unsize_symB_to_array (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F F' : BorShrFracMap)
    (ℓ : LLBC.Loan) (σ : SymId) (elemTy_v elemTy : SymTy) (N : Nat)
    (ρ' : RegionVar) (p_thin : MrPlace) (v_llbc : LLBCVal)
    {arrPty elemPty : PolyTyId} {arrRty : ResolvedTy} {count : PolyConst}
    {H_elem : HiTyRel T GF Eff pc} {I_slice : SemTyInterp T GF pc}
    (_br : SliceSemBridge pc H_elem.semInterp I_slice)
    (hsem : env.resolveSem? (.slice elemTy) = some I_slice)
    (hunsized : I_slice.resolvedTy.pointee.layout.isSized = false)
    (_hres_arr : env.hκ.toInstCtx.resolvePoly? arrPty false 64 = .ok arrRty)
    (_hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elemPty count))
    (_hres_elem : env.hκ.toInstCtx.resolvePoly? elemPty false 64 = .ok H_elem.semInterp.resolvedTy)
    (_harr : arrRty.ty = .Array H_elem.semInterp.resolvedTy.ty (Int.ofNat N))
    (_hsliceTy : I_slice.resolvedTy.ty = .Slice H_elem.semInterp.resolvedTy.ty)
    (_hOwnToVal : ∀ γt' p' v', H_elem.semInterp.ownPlace γt' p' v' ⊢@{IProp GF}
      ownValPlace env.hκ.toInstCtx γt' p' elemPty v')
    (_hmeta : p_thin.ptr.metadata = none)
    {e : SymBValEntry} (hget : Γ_symB.get? σ = some e)
    (hinner_unsize : ∀ v_in,
      (L ℓ ↦addr p_thin) ∗
        (∃ ℓ_w p', ⌜v_llbc = .borrowRes ℓ_w⌝ ∗ (ℓ_w ↦addr p') ∗
          (⌜ℓ_w = L ℓ⌝ ∨ ∃ p_thin' N' arrMiniTy id off,
            (L ℓ ↦addr p_thin') ∗ place_meta T p_thin' arrMiniTy id off ∗
            ⌜p_thin'.ptr.metadata = none ∧
              p'.ptr = ThinPointer.widen p_thin'.ptr.thin_pointer (some (.ElementCount (Int.ofNat N'))) ∧
              p'.aligned = p_thin'.aligned ∧
              (match SymVal.symB σ (.slice elemTy_v) with | .slice _ es => es.length = N' | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False) ∧
              (∀ elemMiniTy, I_slice.resolvedTy.ty = .Slice elemMiniTy → arrMiniTy = .Array elemMiniTy (Int.ofNat N'))⌝) ∗
          I_slice.ownPlace γt p' v_in ∗
          OwnValLoanFrac env L Γ Γ_symB S γt e.fracMap e.valSym (.slice elemTy) v_in) ⊢@{IProp GF}
        ∃ (Γ' : SymValTypedEnv T GF Eff pc) (e_new_val : SymVal) (vs : List LLBCVal)
          (hnoB : e_new_val.hasNoSymB = true) (hnoL : e_new_val.hasLoans = false) (hcm : e_new_val.canMove = true),
          ⌜vs.length = N ∧ (∀ s', s' ≠ σ → (Γ_symB.insert σ ⟨e_new_val, .array elemTy N, e.fracMap, hnoB, hnoL, hcm, none⟩).get? s' = Γ_symB.get? s')⌝ ∗
          ownValPlace env.hκ.toInstCtx γt p_thin arrPty (.array vs) ∗
          OwnValLoanFrac env L Γ'
            (Γ_symB.insert σ ⟨e_new_val, .array elemTy N, e.fracMap, hnoB, hnoL, hcm, none⟩)
            S γt e.fracMap e_new_val (.array elemTy N) (.array vs)) :
    (L ℓ ↦addr p_thin) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ (.symB σ (.slice elemTy_v)))
        (.ref ρ' (.slice elemTy) .Mut) v_llbc ⊢@{IProp GF}
      ∃ (Γ' : SymValTypedEnv T GF Eff pc) (e' : SymBValEntry) (vs : List LLBCVal),
        ⌜vs.length = N ∧ e'.fracMap = e.fracMap ∧ e'.origTy = .array elemTy N⌝ ∗
        ownValPlace env.hκ.toInstCtx γt p_thin arrPty (.array vs) ∗
        OwnValLoanFrac env L Γ' (Γ_symB.insert σ e') S γt F'
          (.symB σ (.array elemTy N)) (.array elemTy N) (.array vs) := by
  iintro ⟨#Haddr_thin, Hfrac⟩
  icases (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ (.symB σ (.slice elemTy_v)) ρ'
      (.slice elemTy) v_llbc hsem hunsized).mp $$ Hfrac with
    ⟨%ℓ_w, %p', %v_in, %hv, #Haddr_w, Hdisj, Hpl, Hin⟩
  icases (OwnValLoanFrac_symB_of_get?_iff env L Γ Γ_symB S γt F.atInner σ (.slice elemTy_v)
      (.slice elemTy) v_in hget).mp $$ Hin with Hinner
  icases hinner_unsize v_in $$ [Haddr_thin Hdisj Hpl Hinner] with
    ⟨%Γ', %e_new_val, %vs, %hnoB, %hnoL, %hcm, %⟨hvlen, _⟩, Harr_pl, Hnew_frac⟩
  · isplitr; · iexact Haddr_thin
    iexists ℓ_w, p'; isplitr; · { ipureintro; exact hv }
    isplitr; · iexact Haddr_w
    isplitl [Hdisj]
    · icases Hdisj with ⟨%heq | ⟨%p_thin', %N', %arrMiniTy, %id, %off, #Ha_thin, #Hpm, %⟨hm, hw, hal, _, haTy⟩⟩⟩
      · ileft; ipureintro; exact heq
      · iright; iexists p_thin', N', arrMiniTy, id, off
        isplitr; · iexact Ha_thin
        isplitr; · iexact Hpm
        ipureintro; exact ⟨hm, hw, hal, trivial, haTy⟩
    · iframe Hpl Hinner
  let e' : SymBValEntry := ⟨e_new_val, .array elemTy N, e.fracMap, hnoB, hnoL, hcm, none⟩
  iexists Γ', e', vs
  isplitr; · ipureintro; exact ⟨hvlen, rfl, rfl⟩
  isplitl [Harr_pl]; · iexact Harr_pl
  iapply (OwnValLoanFrac_symB_of_get?_iff env L Γ' (Γ_symB.insert σ e') S γt F' σ
    (.array elemTy N) (.array elemTy N) (.array vs) (SymBValEnv.get?_insert_self Γ_symB σ e')).mpr
  iexact Hnew_frac

/-- Expand `.symB σ (.ref ρ innerTy .Mut)` into `.borrowMut ℓ (.sym σ_in innerTy)` when
    `isUnsizedTarget env innerTy = true` (companion to `OwnValLoanFrac_expandSymRefMut`). -/
theorem OwnValLoanFrac_expandSymRefMut_unsized (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F F' : BorShrFracMap)
    (σ σ_in : SymId) (ρ : RegionVar) (innerTy : SymTy) (ℓ ℓ_old : LLBC.Loan) (v_llbc : LLBCVal)
    {e : SymBValEntry} {inner : SymVal} {H_in : HiTyRel T GF Eff pc}
    (hget : Γ_symB.get? σ = some e) (he : e.valSym = .borrowMut ℓ_old inner)
    (hsem : env.resolveSem? innerTy = some H_in.semInterp)
    (hunsized : H_in.semInterp.resolvedTy.pointee.layout.isSized = false)
    (hres : env.resolve? innerTy = some H_in)
    (hex : ∀ F_f v, OwnValLoanFrac env L Γ Γ_symB S γt F_f inner innerTy v ⊢@{IProp GF}
      ∃ a : H_in.HiTy, H_in.ownRel γt a v) :
    let L' := fun ℓ' => if ℓ' == ℓ then L ℓ_old else L ℓ'
    OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ (.ref ρ innerTy .Mut)) (.ref ρ innerTy .Mut) v_llbc ⊢@{IProp GF}
      ∃ a_in : H_in.HiTy,
        OwnValLoanFrac env L' (Γ.insert σ_in H_in a_in) Γ_symB S γt F'
          (.borrowMut ℓ (.sym σ_in innerTy)) (.ref ρ innerTy .Mut) v_llbc := by
  intro L'
  have hL'_self : L' ℓ = L ℓ_old := by simp [L']
  refine (OwnValLoanFrac_symB_of_get?_iff env L Γ Γ_symB S γt F σ (.ref ρ innerTy .Mut)
    (.ref ρ innerTy .Mut) v_llbc hget).1.trans ?_
  rw [he]
  refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt e.fracMap ℓ_old inner ρ innerTy
    v_llbc hsem hunsized).1.trans ?_
  iintro ⟨%ℓ_w, %p', %v_in, %hv, #Haddr_w, Hdisj, Hpl, Hin⟩
  icases hex e.fracMap.atInner v_in $$ Hin with ⟨%a_in, Hown⟩
  iexists a_in
  iapply (OwnValLoanFrac_borrowMut_unsized_iff env L' (Γ.insert σ_in H_in a_in) Γ_symB S γt F'
    ℓ (.sym σ_in innerTy) ρ innerTy v_llbc hsem hunsized).mpr
  iexists ℓ_w, p', v_in
  isplitr; · ipureintro; exact hv
  isplitr; · iexact Haddr_w
  isplitl [Hdisj]
  · icases Hdisj with ⟨%heqw | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ha_thin, #Hpm, %⟨hm, hw, hal, _, haTy⟩⟩⟩
    · ileft; ipureintro; rw [hL'_self]; exact heqw
    · iright; iexists p_thin, N, arrMiniTy, id, off
      isplitr; · rw [hL'_self]; iexact Ha_thin
      isplitr; · iexact Hpm
      ipureintro; exact ⟨hm, hw, hal, trivial, haTy⟩
  isplitl [Hpl]; · iexact Hpl
  iapply (OwnValLoanFrac_sym_iff env L' (Γ.insert σ_in H_in a_in) Γ_symB S γt F'.atInner
    σ_in innerTy innerTy v_in a_in hres (SymValTypedEnv.binds_insert_self Γ σ_in H_in a_in)).mpr
  iexact Hown

private theorem ovr_cast_uScalar_val {b₁ b₂ : Nat} {uty : MiniRust.LLBC.UIntTy}
    (h : b₁ = b₂) (u : _root_.Aeneas.Std.UScalar b₁ uty) :
    (cast (congrArg (fun b => _root_.Aeneas.Std.UScalar b uty) h) u).val = u.val := by
  subst h; rfl

private theorem ovr_cast_iScalar_val {b₁ b₂ : Nat} {ity : MiniRust.LLBC.IntTy}
    (h : b₁ = b₂) (i : _root_.Aeneas.Std.IScalar b₁ ity) :
    (cast (congrArg (fun b => _root_.Aeneas.Std.IScalar b ity) h) i).val = i.val := by
  subst h; rfl

private theorem ovr_resolve_array_ty {env : HiTypeEnv T GF Eff pc} {el : SymTy} {n : Nat}
    {H : HiTyRel T GF Eff pc} (hr : env.resolve? (.array el n) = some H) :
    ∃ el_r, H.semInterp.resolvedTy.ty = .Array el_r (Int.ofNat n) := by
  dsimp only [HiTypeEnv.resolve?] at hr
  rw [resolveSymHiTyRel?_array] at hr
  split at hr
  · cases hr
  · split at hr
    · split at hr
      · simp only [Option.some.injEq] at hr; subst hr; exact ⟨_, rfl⟩
      · cases hr
    · cases hr

private theorem ovr_resolve_slice_ty {env : HiTypeEnv T GF Eff pc} {el : SymTy}
    {H : HiTyRel T GF Eff pc} (hr : env.resolve? (.slice el) = some H) :
    ∃ el_r, H.semInterp.resolvedTy.ty = .Slice el_r := by
  dsimp only [HiTypeEnv.resolve?] at hr
  rw [resolveSymHiTyRel?_slice] at hr
  cases h0 : resolveSymHiTyRel? env el with
  | none => simp [h0] at hr
  | some H_el =>
    simp only [h0] at hr
    split at hr
    · simp only [Option.some.injEq] at hr; subst hr; exact ⟨H_el.semInterp.resolvedTy.ty, rfl⟩
    · cases hr

private theorem ovr_evalSymVal_sym_aux {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId)
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (adtCoh : AdtCodecBridgeCoh opaqueAdts env ctx bridge)
    (sglob : StaticGlobalEnv T GF Eff pc) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (env_exec : SymExecEnv ctx) (γt : LLBCThreadId)
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec)
    (hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂)
    (hEraseCoh : ∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true)
      (hcar : ctx.carrier τ₁ = ctx.carrier τ₂) (H : HiTyRel T GF Eff pc)
      (h₁ : env.resolve? τ₁ = some H) (h₂ : env.resolve? τ₂ = some H)
      (a₁ : ctx.carrier τ₁) (b : H.HiTy),
      bridge.rel τ₁ H h₁ a₁ b → bridge.rel τ₂ H h₂ (cast hcar a₁) b)
    (hPatternTy : ∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
      env.resolve? base = some H_b → env.resolve? (.pattern base pat) = some H_p →
      H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty)
    {v : SymVal} {τ : SymTy} {a_l1 : ctx.carrier τ}
    (heval : EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v τ a_l1) :
    ∀ (σ : SymId) (τ_b : SymTy), v = .sym σ τ_b →
      ∀ (b : SymValBinding T GF Eff pc) (v_llbc : LLBCVal)
        (H_τ : HiTyRel T GF Eff pc) (hres_τ : env.resolve? τ = some H_τ),
        Γ.get? σ = some b →
        SymStateContainsEnvSymTy Ω σ τ_b →
        b.H.semInterp.resolvedTy.ty = H_τ.semInterp.resolvedTy.ty →
        b.H.ownRel γt b.val v_llbc ⊢@{IProp GF}
          ∃ a_hi : H_τ.HiTy, ⌜bridge.rel τ H_τ hres_τ a_l1 a_hi⌝ ∗ H_τ.ownRel γt a_hi v_llbc := by
  refine
    @EvalSymVal.rec Eff krate opaqueAdts fd ctx sglobSig Ω env_exec.vals
      (fun v τ a_l1 _ =>
        ∀ (σ : SymId) (τ_b : SymTy), v = .sym σ τ_b →
          ∀ (b : SymValBinding T GF Eff pc) (v_llbc : LLBCVal)
            (H_τ : HiTyRel T GF Eff pc) (hres_τ : env.resolve? τ = some H_τ),
            Γ.get? σ = some b →
            SymStateContainsEnvSymTy Ω σ τ_b →
            b.H.semInterp.resolvedTy.ty = H_τ.semInterp.resolvedTy.ty →
            b.H.ownRel γt b.val v_llbc ⊢@{IProp GF}
              ∃ a_hi : H_τ.HiTy, ⌜bridge.rel τ H_τ hres_τ a_l1 a_hi⌝ ∗ H_τ.ownRel γt a_hi v_llbc)
      (fun _ _ _ _ => True)
      (fun _ _ _ _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      v τ a_l1 heval
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · -- `sym`
    intro σ₀ τ' τ₀ a' hget heqTy heq_car σ τ_b hv
    obtain ⟨rfl, rfl⟩ := SymVal.sym.inj hv
    intro b v_llbc H_τ hres_τ hgb hc hty_eq
    rcases coh.symCoherent σ₀ τ' hc with
      ⟨H', hres', a_hi', a_l1', hb', hget', hrel'⟩ |
      ⟨elemTy', len, H_arr, hres_arr, _, _, _, hτ', hb_arr, _, _, _, _, _⟩
    · obtain ⟨b', hgb', rfl, rfl⟩ := hb'
      rw [hgb] at hgb'; cases hgb'
      rw [hget] at hget'; cases hget'
      have hHeq : b.H = H_τ := by
        have h1 := hEraseRes heqTy
        dsimp only [HiTypeEnv.resolve?] at hres' hres_τ
        change resolveSymHiTyRel? env τ' = resolveSymHiTyRel? env τ₀ at h1
        rw [hres', hres_τ] at h1; exact Option.some.inj h1
      subst hHeq
      iintro Hown
      iexists b.val
      isplitr
      · ipureintro; exact hEraseCoh heqTy heq_car b.H hres' hres_τ a' b.val hrel'
      · iexact Hown
    · subst hτ'
      obtain ⟨b', hgb', hH', rfl⟩ := hb_arr
      rw [hgb] at hgb'; cases hgb'
      obtain ⟨_, ha⟩ := ovr_resolve_array_ty hres_arr
      rw [← hH'] at ha
      have hty_sl : ∃ el_r, H_τ.semInterp.resolvedTy.ty = .Slice el_r := by
        have hslice_eq : (SymTy.slice elemTy').eraseAllRegions = τ₀.eraseAllRegions :=
          (eqUpToErasedRegions_iff _ _).mp heqTy
        cases hτ_eq : τ₀ <;> rw [hτ_eq] at hslice_eq <;>
          simp only [SymTy.eraseAllRegions, SymTy.substRegion] at hslice_eq <;> try cases hslice_eq
        rw [hτ_eq] at hres_τ
        exact ovr_resolve_slice_ty hres_τ
      obtain ⟨_, hs⟩ := hty_sl
      rw [hty_eq, hs] at ha; cases ha
  · intros; contradiction
  · -- `symSliceAsArray`
    intro σ₀ elemTy' elemTy len a' hget heqTy heq_car σ τ_b hv
    obtain ⟨rfl, rfl⟩ := SymVal.sym.inj hv
    intro b v_llbc H_τ hres_τ hgb hc hty_eq
    rcases coh.symCoherent σ₀ (.slice elemTy') hc with
      ⟨H_sl, hres_sl, _, _, hb_sl, _, _⟩ |
      ⟨elemTy₁, len₁, H₁, hres₁, _, _, a_arr, hτ_eq, hb₁, _, hget_arr, _, _, hrel₁⟩
    · obtain ⟨b', hgb', hH', rfl⟩ := hb_sl
      rw [hgb] at hgb'; cases hgb'
      obtain ⟨_, hs⟩ := ovr_resolve_slice_ty hres_sl
      rw [← hH'] at hs
      obtain ⟨_, ha⟩ := ovr_resolve_array_ty hres_τ
      rw [hty_eq, ha] at hs; cases hs
    · cases hτ_eq
      obtain ⟨b', hgb', hH', rfl⟩ := hb₁
      rw [hgb] at hgb'; cases hgb'
      have hlen_eq : len₁ = len := by
        obtain ⟨_, h1⟩ := ovr_resolve_array_ty hres₁
        rw [← hH'] at h1
        obtain ⟨_, h2⟩ := ovr_resolve_array_ty hres_τ
        rw [hty_eq, h2] at h1
        exact Int.ofNat.inj (MiniRust.Ty.Array.inj h1).2.symm
      subst hlen_eq
      have ha_eq : a' = a_arr := by rw [hget] at hget_arr; exact Option.some.inj hget_arr
      subst a_arr
      obtain rfl := hH'.symm
      have heqArr : (SymTy.array elemTy' len₁).eqUpToErasedRegions (.array elemTy len₁) = true := by
        simp only [SymTy.eqUpToErasedRegions, SymTy.eraseAllRegions, SymTy.substRegion, beq_iff_eq]
        congr 1; exact (eqUpToErasedRegions_iff _ _).mp heqTy
      have hHeq : b.H = H_τ := by
        have h1 := hEraseRes heqArr
        dsimp only [HiTypeEnv.resolve?] at hres₁ hres_τ
        change resolveSymHiTyRel? env (.array elemTy' len₁) = resolveSymHiTyRel? env (.array elemTy len₁) at h1
        rw [hres₁, hres_τ] at h1; exact Option.some.inj h1
      subst hHeq
      iintro Hown
      iexists b.val
      isplitr
      · ipureintro; exact hEraseCoh heqArr heq_car b.H hres₁ hres_τ a' b.val hrel₁
      · iexact Hown
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · -- `pattern`
    intro v₀ base pat a₀ hbase heq_pat ih σ τ_b hv b v_llbc H_τ hres_τ hgb hc hty_eq
    have hres0 := hres_τ
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_pattern] at hres0
    cases hb : resolveSymHiTyRel? env base with
    | none => rw [hb] at hres0; cases hres0
    | some H_base =>
      have hpty := hPatternTy base pat H_base H_τ hb hres_τ
      refine (ih σ τ_b hv b v_llbc H_base hb hgb hc (hty_eq.trans hpty)).trans ?_
      iintro ⟨%b_base, %hrel_base, Hown_base⟩
      have hcast_eq : cast heq_pat a₀ = cast (ctx.carrier_pattern base pat).symm a₀ := rfl
      rw [hcast_eq]
      iapply (adtCoh.pattern_pack_rel γt base pat H_base H_τ hb hres_τ a₀ b_base v_llbc hrel_base)
      iexact Hown_base
  · intros; contradiction
  · intros; contradiction
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial

private theorem ovr_ownValLoanFrac_evalSymVal_rec {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId)
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (adtCoh : AdtCodecBridgeCoh opaqueAdts env ctx bridge)
    (sglob : StaticGlobalEnv T GF Eff pc) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (env_exec : SymExecEnv ctx) (γt : LLBCThreadId)
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec)
    (hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂)
    (hEraseCoh : ∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true)
      (hcar : ctx.carrier τ₁ = ctx.carrier τ₂) (H : HiTyRel T GF Eff pc)
      (h₁ : env.resolve? τ₁ = some H) (h₂ : env.resolve? τ₂ = some H)
      (a₁ : ctx.carrier τ₁) (b : H.HiTy),
      bridge.rel τ₁ H h₁ a₁ b → bridge.rel τ₂ H h₂ (cast hcar a₁) b)
    (hPatternTy : ∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
      env.resolve? base = some H_b → env.resolve? (.pattern base pat) = some H_p →
      H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty)
    (hTupResolves : ∀ elems H, elems ≠ [] → env.resolve? (.tuple elems) = some H →
      ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
        (br : TupleSemBridge pc fs tupSem),
        H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved env elems fs)
    (hStructResolves : ∀ id rs ts cs trs fieldTys H,
      structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (none, fieldTys) →
      env.resolve? (.adt id rs ts cs trs) = some H →
      ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
        (br : TupleSemBridge pc fs tupSem),
        structFieldSymTys? env.krate id rs ts cs trs = some fieldTys ∧
        H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved env fieldTys fs)
    (hEnumResolves : ∀ id vid disc rs ts cs trs vd fieldTys H,
      enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel = some (vd, fieldTys) →
      env.resolve? (.adt id rs ts cs trs) = some H →
      ∃ (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
        (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length),
        (vars[vidFin]).disc = disc ∧
        enumVariantFieldSymTys? env.krate id vid disc rs ts cs trs = some fieldTys ∧
        H = enumHiTyRelWithSem vars hne enumSem br ∧ FieldHiListResolved env fieldTys (vars[vidFin]).fields) :
    ∀ {v : SymVal} {τ : SymTy} {a_l1 : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v τ a_l1 →
      v.isPlain = true → boxDerefPtrPlacesInVal v = [] →
    (∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω σ₀ τ₀) →
    ∀ (F : BorShrFracMap) (v_llbc : LLBCVal) (H : HiTyRel T GF Eff pc)
      (hres : env.resolve? τ = some H),
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
        ∃ a_hi : H.HiTy, ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.ownRel γt a_hi v_llbc := by
  intro v τ a_l1 heval
  refine
    @EvalSymVal.rec Eff krate opaqueAdts fd ctx sglobSig Ω env_exec.vals
      (fun v τ a_l1 _ =>
        v.isPlain = true → boxDerefPtrPlacesInVal v = [] →
        (∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω σ₀ τ₀) →
        ∀ (F : BorShrFracMap) (v_llbc : LLBCVal) (H : HiTyRel T GF Eff pc)
          (hres : env.resolve? τ = some H),
          OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
            ∃ a_hi : H.HiTy, ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.ownRel γt a_hi v_llbc)
      (fun es elemTy elems' _ =>
        (∀ e ∈ es, e.isPlain = true ∧ boxDerefPtrPlacesInVal e = []) →
        (∀ e ∈ es, ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ e → SymStateContainsEnvSymTy Ω σ₀ τ₀) →
        ∀ (F : BorShrFracMap) (k : Nat) (vs : List LLBCVal) (H_el : HiTyRel T GF Eff pc)
          (hres_el : env.resolve? elemTy = some H_el),
          OwnValLoanFracList env L Γ Γ_symB S γt F k es (List.replicate es.length elemTy) vs ⊢@{IProp GF}
            ∃ xs_hi : List H_el.HiTy,
              ⌜elems'.length = es.length ∧ List.Forall₂ (bridge.rel elemTy H_el hres_el) elems' xs_hi⌝ ∗
              ([∗list] a_i; v_i ∈ xs_hi; vs, H_el.ownRel γt a_i v_i))
      (fun vs τs tup _ =>
        (∀ v ∈ vs, v.isPlain = true ∧ boxDerefPtrPlacesInVal v = []) →
        (∀ v ∈ vs, ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω σ₀ τ₀) →
        ∀ (F : BorShrFracMap) (k : Nat) (v_llbc_s : List LLBCVal)
          (fs : FieldHiList T GF Eff pc) (hres_fs : FieldHiListResolved env τs fs),
          OwnValLoanFracList env L Γ Γ_symB S γt F k vs τs v_llbc_s ⊢@{IProp GF}
            ∃ b_hi : fs.HiTy,
              ⌜FieldHiListCarrierRel env ctx bridge.rel τs fs hres_fs tup b_hi⌝ ∗
              fs.ownRelList γt b_hi v_llbc_s)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      v τ a_l1 heval
  · -- `bool`
    intro b _ _ _ F v_llbc H hres
    have hHeq : H = boolHiTyRel pc := by
      dsimp only [HiTypeEnv.resolve?] at hres; rw [resolveSymHiTyRel?_bool] at hres; cases hres; rfl
    subst hHeq
    refine (OwnValLoanFrac_bool_iff env L Γ Γ_symB S γt F b v_llbc).1.trans ?_
    iintro %hv; subst hv; iexists b
    isplitr
    · ipureintro; exact (bridge.rel_bool hres (cast ctx.carrier_bool.symm b) b).mpr (by simp)
    · rw [boolHiTyRel_ownRel]; ipureintro; rfl
  · -- `uint`
    intro uty n u hu _ _ _ F v_llbc H hres
    have hres0 := hres
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_uint] at hres0
    unfold resolveUScalarHiTyRel? at hres0; dsimp only at hres0
    split at hres0 <;> try cases hres0
    rename_i hsz
    split at hres0 <;> try cases hres0
    rename_i al hal
    let u_hi : _root_.Aeneas.Std.UScalar ((Target.ptrSize T).bytesNat * 8) uty :=
      cast (congrArg (fun b => _root_.Aeneas.Std.UScalar b uty) bridge.hptr64.symm) u
    have hval_eq : u_hi.val = n :=
      (ovr_cast_uScalar_val bridge.hptr64.symm u).trans (_root_.Aeneas.Std.UScalar.ofInt?_val hu)
    refine (OwnValLoanFrac_int_iff env L Γ Γ_symB S γt F (.Unsigned uty) (.Unsigned uty) n v_llbc).1.trans ?_
    iintro ⟨_, %hv⟩; subst hv
    iexists u_hi
    isplitr
    · ipureintro
      exact (bridge.rel_uint uty al hsz hal hres (cast (ctx.carrier_uint uty).symm u) u_hi).mpr
        (by simp; exact (_root_.Aeneas.Std.UScalar.ofInt?_val hu).trans hval_eq.symm)
    · rw [uScalarHiTyRel_ownRel]; ipureintro; exact congrArg LLBCVal.int hval_eq.symm
  · -- `sint`
    intro ity n i hi _ _ _ F v_llbc H hres
    have hres0 := hres
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_int] at hres0
    unfold resolveIScalarHiTyRel? at hres0; dsimp only at hres0
    split at hres0 <;> try cases hres0
    rename_i hsz
    split at hres0 <;> try cases hres0
    rename_i al hal
    let i_hi : _root_.Aeneas.Std.IScalar ((Target.ptrSize T).bytesNat * 8) ity :=
      cast (congrArg (fun b => _root_.Aeneas.Std.IScalar b ity) bridge.hptr64.symm) i
    have hval_eq : i_hi.val = n :=
      (ovr_cast_iScalar_val bridge.hptr64.symm i).trans (_root_.Aeneas.Std.IScalar.ofInt?_val hi)
    refine (OwnValLoanFrac_int_iff env L Γ Γ_symB S γt F (.Signed ity) (.Signed ity) n v_llbc).1.trans ?_
    iintro ⟨_, %hv⟩; subst hv
    iexists i_hi
    isplitr
    · ipureintro
      exact (bridge.rel_sint ity al hsz hal hres (cast (ctx.carrier_int ity).symm i) i_hi).mpr
        (by simp; exact (_root_.Aeneas.Std.IScalar.ofInt?_val hi).trans hval_eq.symm)
    · rw [iScalarHiTyRel_ownRel]; ipureintro; exact congrArg LLBCVal.int hval_eq.symm
  · -- `char`
    intro c _ _ _ F v_llbc H hres
    have hHeq : H = charHiTyRel pc := by
      dsimp only [HiTypeEnv.resolve?] at hres; rw [resolveSymHiTyRel?_char] at hres; cases hres; rfl
    subst hHeq
    refine (OwnValLoanFrac_char_iff env L Γ Γ_symB S γt F c v_llbc).1.trans ?_
    iintro %hv; subst hv; iexists c
    isplitr
    · ipureintro; exact (bridge.rel_char hres (cast ctx.carrier_char.symm c) c).mpr (by simp)
    · rw [charHiTyRel_ownRel]; ipureintro; rfl
  · -- `fnDef`
    intro fp fp' rs hfp heq _ _ _ F v_llbc H hres
    have hHeq : H = fnDefHiTyRel pc := by
      dsimp only [HiTypeEnv.resolve?] at hres; rw [resolveSymHiTyRel?_fnDef] at hres; cases hres; rfl
    subst hHeq
    refine (OwnValLoanFrac_fnDef_iff env L Γ Γ_symB S γt F fp fp' rs v_llbc).1.trans ?_
    iintro %hv; subst hv; iexists ()
    isplitr
    · ipureintro; exact (bridge.rel_fnDef fp' rs hres (cast heq.symm ()) ()).mpr trivial
    · rw [fnDefHiTyRel_ownRel]; ipureintro; rfl
  · -- `boxDerefPtr` (excluded by `boxDerefPtrPlacesInVal = []`)
    intro bp _ _ _ _ _ _ hnbd; simp [boxDerefPtrPlacesInVal] at hnbd
  · -- `sym`
    intro σ τ' τ a' hget heqTy heq_car _ _ hSyms F v_llbc H hres
    refine (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F σ τ' τ v_llbc hres).1.trans ?_
    iintro ⟨%a_hi, %hb, Hown⟩
    obtain ⟨b, hgb, rfl, rfl⟩ := hb
    iapply (ovr_evalSymVal_sym_aux opaqueAdts env ctx bridge adtCoh sglob sglobSig Ω Γ Γ_symB S L
      env_exec γt coh hEraseRes hEraseCoh hPatternTy (.sym hget heqTy heq_car) σ τ' rfl b v_llbc
      b.H hres hgb (hSyms σ τ' .sym) rfl)
    iexact Hown
  · -- `symB`
    intro _ _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `symSliceAsArray`
    intro σ elemTy' elemTy len a' hget heqTy heq_car _ _ hSyms F v_llbc H hres
    refine (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F σ (.slice elemTy')
      (.array elemTy len) v_llbc hres).1.trans ?_
    iintro ⟨%a_hi, %hb, Hown⟩
    obtain ⟨b, hgb, rfl, rfl⟩ := hb
    iapply (ovr_evalSymVal_sym_aux opaqueAdts env ctx bridge adtCoh sglob sglobSig Ω Γ Γ_symB S L
      env_exec γt coh hEraseRes hEraseCoh hPatternTy (.symSliceAsArray hget heqTy heq_car) σ
      (.slice elemTy') rfl b v_llbc b.H hres hgb (hSyms σ (.slice elemTy') .sym) rfl)
    iexact Hown
  · -- `symBSliceAsArray`
    intro _ _ _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `box`
    intro inner innerTy a hinner ih hpl hnbd hSyms F v_llbc H hres
    simp only [SymVal.isPlain] at hpl
    simp only [boxDerefPtrPlacesInVal] at hnbd
    have hres0 := hres
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_box] at hres0
    cases h_in : resolveSymHiTyRel? env innerTy with
    | none => rw [h_in] at hres0; cases hres0
    | some H_in =>
      rw [h_in] at hres0; dsimp only at hres0
      split at hres0 <;> cases hres0
      rename_i hsz
      cases v_llbc with
      | box p_heap inner_v =>
        refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).1.trans ?_
        refine (ih hpl hnbd (fun σ₀ τ₀ h => hSyms σ₀ τ₀ (.box h)) F.atInner inner_v H_in h_in).trans ?_
        iintro ⟨%a_hi, %hrel_in, Hown_in⟩
        iexists a_hi
        isplitr
        · ipureintro
          have hca : cast (ctx.carrier_box innerTy) (cast (ctx.carrier_box innerTy).symm a) = a := by simp
          exact (bridge.rel_box innerTy H_in hsz h_in hres (cast (ctx.carrier_box innerTy).symm a) a_hi).mpr
            (by rw [hca]; exact hrel_in)
        · dsimp only [boxHiTyRel, boxHiTyRelWithSem, boxOwnRel]; iexact Hown_in
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · -- `borrowMut`
    intro _ _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `borrowShrLocal`
    intro _ _ _ _ _ _ _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `borrowRes`
    intro _ _ _ _ _ _ _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `borrowShrStatic`
    intro _ _ _ _ _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `borrowShrDynStatic`
    intro _ _ _ _ _ _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `loanShr`
    intro _ _ _ _ _ _ hpl; simp [SymVal.isPlain] at hpl
  · -- `array`
    intro elemTy elemTy' es len elems' heqTy hlen helems ih hpl hnbd hSyms F v_llbc H hres
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ e ∈ es, boxDerefPtrPlacesInVal e = [] := fun e he => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.array elemTy es) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0
      exact h0 ⟨e, he⟩ (List.mem_attach _ _)
    have hres0 := hres
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_array] at hres0
    cases h_el : resolveSymHiTyRel? env elemTy' with
    | none => rw [h_el] at hres0; cases hres0
    | some H_el =>
      rw [h_el] at hres0; dsimp only at hres0
      split at hres0 <;> try cases hres0
      rename_i elemSz elemAl helay
      split at hres0 <;> cases hres0
      rename_i hwf_arr
      cases v_llbc with
      | array vs =>
        refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).1.trans ?_
        iintro ⟨%hlens, Hlist⟩
        have hes_len : es.length = len := hlens.1
        icases (ih (fun e he => ⟨hpl ⟨e, he⟩, hnbd_mem e he⟩)
            (fun e he σ₀ τ₀ hs => hSyms σ₀ τ₀ (.array he hs)) F 0 vs H_el h_el) $$ Hlist with
          ⟨%xs_hi, %⟨hl1, hfa⟩, Hbig⟩
        have hlen_xs : xs_hi.length = len := by
          have hl2 := hfa.length_eq
          omega
        iexists ⟨xs_hi, hlen_xs⟩
        isplitr
        · ipureintro
          exact (bridge.rel_array elemTy' len H_el elemSz elemAl helay hwf_arr h_el hres
            (cast (ctx.carrier_array elemTy' len).symm elems') ⟨xs_hi, hlen_xs⟩).mpr (by simpa using hfa)
        · unfold arrayHiTyRel arrayHiTyRelWithSem; dsimp only
          iapply (ovr_bigSepL2_to_arrayOwnRelList xs_hi vs); iexact Hbig
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · -- `slice`
    intro elemTy elemTy' es elems' heqTy helems ih hpl hnbd hSyms F v_llbc H hres
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ e ∈ es, boxDerefPtrPlacesInVal e = [] := fun e he => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.slice elemTy es) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0
      exact h0 ⟨e, he⟩ (List.mem_attach _ _)
    have hres0 := hres
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_slice] at hres0
    cases h_el : resolveSymHiTyRel? env elemTy' with
    | none => rw [h_el] at hres0; cases hres0
    | some H_el =>
      rw [h_el] at hres0; dsimp only at hres0
      split at hres0 <;> cases hres0
      rename_i hsz
      cases v_llbc with
      | slice vs =>
        refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).1.trans ?_
        iintro ⟨_, Hlist⟩
        icases (ih (fun e he => ⟨hpl ⟨e, he⟩, hnbd_mem e he⟩)
            (fun e he σ₀ τ₀ hs => hSyms σ₀ τ₀ (.slice he hs)) F 0 vs H_el h_el) $$ Hlist with
          ⟨%xs_hi, %⟨_, hfa⟩, Hbig⟩
        iexists xs_hi
        isplitr
        · ipureintro
          exact (bridge.rel_slice elemTy' H_el hsz h_el hres
            (cast (ctx.carrier_slice elemTy').symm elems') xs_hi).mpr (by simpa using hfa)
        · dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceOwnRel]; iexact Hbig
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · -- `arrayAsSlice` (impossible in `OwnValLoanFrac`: `.array` never matches `.slice`)
    intro _ _ _ _ _ _ _ _ _ _ F v_llbc _ _
    cases v_llbc <;> (unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf)
  · -- `sliceAsArray`
    intro elemTy elemTy' es len elems' heqTy hlen helems ih hpl hnbd hSyms F v_llbc H hres
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ e ∈ es, boxDerefPtrPlacesInVal e = [] := fun e he => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.slice elemTy es) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0
      exact h0 ⟨e, he⟩ (List.mem_attach _ _)
    have hres0 := hres
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_array] at hres0
    cases h_el : resolveSymHiTyRel? env elemTy' with
    | none => rw [h_el] at hres0; cases hres0
    | some H_el =>
      rw [h_el] at hres0; dsimp only at hres0
      split at hres0 <;> try cases hres0
      rename_i elemSz elemAl helay
      split at hres0 <;> cases hres0
      rename_i hwf_arr
      cases v_llbc with
      | array vs =>
        refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).1.trans ?_
        iintro ⟨%hlens, Hlist⟩
        icases (ih (fun e he => ⟨hpl ⟨e, he⟩, hnbd_mem e he⟩)
            (fun e he σ₀ τ₀ hs => hSyms σ₀ τ₀ (.slice he hs)) F 0 vs H_el h_el) $$ Hlist with
          ⟨%xs_hi, %⟨hl1, hfa⟩, Hbig⟩
        have hlen_xs : xs_hi.length = len := by
          have hl2 := hfa.length_eq
          omega
        iexists ⟨xs_hi, hlen_xs⟩
        isplitr
        · ipureintro
          exact (bridge.rel_array elemTy' len H_el elemSz elemAl helay hwf_arr h_el hres
            (cast (ctx.carrier_array elemTy' len).symm elems') ⟨xs_hi, hlen_xs⟩).mpr (by simpa using hfa)
        · unfold arrayHiTyRel arrayHiTyRelWithSem; dsimp only
          iapply (ovr_bigSepL2_to_arrayOwnRelList xs_hi vs); iexact Hbig
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · -- `tuple`
    intro vs τs tup a_tup htup heq ha ih hpl hnbd hSyms F v_llbc H hres
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ v ∈ vs, boxDerefPtrPlacesInVal v = [] := fun v hv => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.tuple vs) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0
      exact h0 ⟨v, hv⟩ (List.mem_attach _ _)
    cases τs with
    | nil =>
      have hHeq : H = unitHiTyRel pc := by
        dsimp only [HiTypeEnv.resolve?] at hres; rw [resolveSymHiTyRel?_unit] at hres; cases hres; rfl
      subst hHeq
      cases vs with
      | cons _ _ => cases htup
      | nil =>
        refine (OwnValLoanFrac_unit_ownRel env L Γ Γ_symB S γt F v_llbc).trans ?_
        iintro Hown
        iexists ()
        isplitr
        · ipureintro; exact (bridge.rel_unit hres a_tup ()).mpr trivial
        · iexact Hown
    | cons t₀ ts₀ =>
      obtain ⟨fs, tupSem, br, rfl, hres_fs⟩ := hTupResolves (t₀ :: ts₀) H (by simp) hres
      cases v_llbc with
      | tuple v_llbc_s =>
        refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F vs (t₀ :: ts₀) v_llbc_s).1.trans ?_
        iintro ⟨_, Hlist⟩
        icases (ih (fun v hv => ⟨hpl ⟨v, hv⟩, hnbd_mem v hv⟩)
            (fun v hv σ₀ τ₀ hs => hSyms σ₀ τ₀ (.tuple hv hs)) F 0 v_llbc_s fs hres_fs) $$ Hlist with
          ⟨%b_hi, %hrel_fs, Hown_fs⟩
        iexists b_hi
        isplitr
        · ipureintro
          apply adtCoh.tuple_pack_rel (t₀ :: ts₀) fs tupSem br hres_fs hres a_tup b_hi
          rw [ha]; simpa using hrel_fs
        · dsimp only [tupleHiTyRelWithSem]; iexact Hown_fs
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · -- `pattern`
    intro v base pat a hbase heq_pat ih hpl hnbd hSyms F v_llbc H hres
    have hres0 := hres
    dsimp only [HiTypeEnv.resolve?] at hres0; rw [resolveSymHiTyRel?_pattern] at hres0
    cases hb : resolveSymHiTyRel? env base with
    | none => rw [hb] at hres0; cases hres0
    | some H_base =>
      by_cases hsym : ∃ σ τ_b, v = .sym σ τ_b
      · rcases hsym with ⟨σ, τ_b, rfl⟩
        refine (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F σ τ_b
          (.pattern base pat) v_llbc hres).1.trans ?_
        iintro ⟨%a_hi, %hbinds, Hown⟩
        obtain ⟨b, hgb, rfl, rfl⟩ := hbinds
        iapply (ovr_evalSymVal_sym_aux opaqueAdts env ctx bridge adtCoh sglob sglobSig Ω Γ Γ_symB S L
          env_exec γt coh hEraseRes hEraseCoh hPatternTy (.pattern hbase heq_pat) σ τ_b rfl b v_llbc
          b.H hres hgb (hSyms σ τ_b .sym) rfl)
        iexact Hown
      · have hnot : ∀ t ℓ σ snap, v ≠ .bot t ∧ v ≠ .loanMut ℓ t ∧ v ≠ .ignored t ∧
            v ≠ .sym σ t ∧ v ≠ .symB σ t ∧ v ≠ .loanShr ℓ snap := by
          intro t ℓ σ snap
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hv <;> subst hv
          · simp [SymVal.isPlain] at hpl
          · simp [SymVal.isPlain] at hpl
          · simp [SymVal.isPlain] at hpl
          · exact hsym ⟨σ, t, rfl⟩
          · simp [SymVal.isPlain] at hpl
          · simp [SymVal.isPlain] at hpl
        refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F v base pat v_llbc hnot).1.trans ?_
        refine (ih hpl hnbd hSyms F v_llbc H_base hb).trans ?_
        iintro ⟨%b_base, %hrel_base, Hown_base⟩
        have hcast_eq : cast heq_pat a = cast (ctx.carrier_pattern base pat).symm a := rfl
        rw [hcast_eq]
        iapply (adtCoh.pattern_pack_rel γt base pat H_base H hb hres a b_base v_llbc hrel_base)
        iexact Hown_base
  · -- `structAdt`
    intro id rs ts cs trs vs fieldTys tup a_adt hfields htup hpack ih hpl hnbd hSyms F v_llbc H hres
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ v ∈ vs, boxDerefPtrPlacesInVal v = [] := fun v hv => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.tuple vs) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0
      exact h0 ⟨v, hv⟩ (List.mem_attach _ _)
    obtain ⟨fs, tupSem, br, hstruct, rfl, hres_fs⟩ := hStructResolves id rs ts cs trs fieldTys H hfields hres
    cases v_llbc with
    | tuple v_llbc_s =>
      refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F vs id rs ts cs trs v_llbc_s hstruct).1.trans ?_
      iintro ⟨_, Hlist⟩
      icases (ih (fun v hv => ⟨hpl ⟨v, hv⟩, hnbd_mem v hv⟩)
          (fun v hv σ₀ τ₀ hs => hSyms σ₀ τ₀ (.tuple hv hs)) F 0 v_llbc_s fs hres_fs) $$ Hlist with
        ⟨%b_hi, %hrel_fs, Hown_fs⟩
      iexists b_hi
      isplitr
      · ipureintro
        exact adtCoh.struct_pack_rel id rs ts cs trs fieldTys fs tupSem br hfields hstruct
          hres_fs hres tup a_adt hpack b_hi hrel_fs
      · dsimp only [tupleHiTyRelWithSem]; iexact Hown_fs
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · -- `enumAdt`
    intro id rs ts cs trs vid disc vs vd fieldTys tup a_adt hfields htup hpack ih hpl hnbd hSyms F v_llbc H hres
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hpl
    have hnbd_mem : ∀ v ∈ vs, boxDerefPtrPlacesInVal v = [] := fun v hv => by
      have h0 : boxDerefPtrPlacesInVal (SymVal.variant id vid disc vs) = [] := hnbd
      rw [boxDerefPtrPlacesInVal, List.flatMap_eq_nil_iff] at h0
      exact h0 ⟨v, hv⟩ (List.mem_attach _ _)
    obtain ⟨vars, hne_vars, enumSem, br, vidFin, hdisc, henum, rfl, hres_fs⟩ :=
      hEnumResolves id vid disc rs ts cs trs vd fieldTys H hfields hres
    cases v_llbc with
    | variant d' v_llbc_s =>
      by_cases hd : disc = d'
      · subst hd
        refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F id vid disc vs rs ts cs trs v_llbc_s henum).1.trans ?_
        iintro ⟨_, Hlist⟩
        icases (ih (fun v hv => ⟨hpl ⟨v, hv⟩, hnbd_mem v hv⟩)
            (fun v hv σ₀ τ₀ hs => hSyms σ₀ τ₀ (.variant hv hs)) F 0 v_llbc_s (vars[vidFin]).fields hres_fs) $$ Hlist with
          ⟨%b_hi, %hrel_fs, Hown_fs⟩
        iexists ⟨vidFin, b_hi⟩
        isplitr
        · ipureintro
          exact adtCoh.variant_pack_rel id vid disc rs ts cs trs fieldTys vars hne_vars enumSem br vidFin hdisc
            henum hres_fs hres tup a_adt hpack b_hi hrel_fs
        · dsimp only [enumHiTyRelWithSem, enumOwnRel]
          rw [show (vars[vidFin].disc == disc) = true from beq_iff_eq.mpr hdisc]
          simp only [↓reduceIte]; iexact Hown_fs
      · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne hd]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  · -- `EvalSymValList.nil`
    intro elemTy _ _ F k vs H_el hres_el
    cases vs with
    | nil =>
      refine (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F k).1.trans ?_
      iintro _; iexists []; isplitr; · ipureintro; exact ⟨rfl, .nil⟩
      iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; itrivial
    | cons _ _ =>
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] [] (_ :: _) (by simp)).1.trans ?_
      iintro %hf; cases hf
  · -- `EvalSymValList.cons`
    intro v vs elemTy a_hd as_tl hhd htl ih_hd ih_tl hpl hSyms F k v_llbc_s H_el hres_el
    cases v_llbc_s with
    | nil =>
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (v :: vs) _ [] (by simp)).1.trans ?_
      iintro %hf; cases hf
    | cons v₀ vs₀ =>
      refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k v vs elemTy
        (List.replicate vs.length elemTy) v₀ vs₀).1.trans ?_
      iintro ⟨Hhd, Htl⟩
      icases (ih_hd (hpl v (.head _)).1 (hpl v (.head _)).2
        (fun σ₀ τ₀ h => hSyms v (.head _) σ₀ τ₀ h) (F.atIdx k) v₀ H_el hres_el) $$ Hhd with
        ⟨%a_hi_hd, %hrel_hd, Hown_hd⟩
      icases (ih_tl (fun g hg => hpl g (.tail _ hg))
        (fun g hg => hSyms g (.tail _ hg)) F (k + 1) vs₀ H_el hres_el) $$ Htl with
        ⟨%xs_tl, %⟨hlen_tl, hfa_tl⟩, Hbig_tl⟩
      iexists (a_hi_hd :: xs_tl)
      isplitr; · ipureintro; exact ⟨by simp [hlen_tl], .cons hrel_hd hfa_tl⟩
      rw [BigSepL2.bigSepL2_cons.to_eq]; iframe Hown_hd Hbig_tl
  · -- `EvalSymValTuple.nil`
    intro _ _ F k v_llbc_s fs hres_fs
    cases fs with
    | cons _ _ => cases hres_fs
    | nil =>
      cases v_llbc_s with
      | nil =>
        refine (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F k).1.trans ?_
        iintro _; iexists (); isplitr; · ipureintro; trivial
        dsimp only [FieldHiList.ownRelList]; itrivial
      | cons _ _ =>
        refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] [] (_ :: _) (by simp)).1.trans ?_
        iintro %hf; cases hf
  · -- `EvalSymValTuple.single`
    intro v τ a hsingle ih hpl hSyms F k v_llbc_s fs hres_fs
    cases fs with
    | nil => cases hres_fs
    | cons H rest =>
      cases rest with
      | cons _ _ => cases hres_fs.2
      | nil =>
        cases v_llbc_s with
        | nil =>
          refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [v] [τ] [] (by simp)).1.trans ?_
          iintro %hf; cases hf
        | cons v₀ vs₀ =>
          cases vs₀ with
          | cons _ _ =>
            refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [v] [τ] (v₀ :: _ :: _) (by simp)).1.trans ?_
            iintro %hf; cases hf
          | nil =>
            refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k v [] τ [] v₀ []).1.trans ?_
            iintro ⟨Hhd, _⟩
            icases (ih (hpl v (.head _)).1 (hpl v (.head _)).2
              (fun σ₀ τ₀ h => hSyms v (.head _) σ₀ τ₀ h) (F.atIdx k) v₀ H hres_fs.1) $$ Hhd with
              ⟨%a_hi, %hrel_hd, Hown_hd⟩
            iexists (a_hi, ())
            isplitr; · ipureintro; exact hrel_hd
            dsimp only [FieldHiList.ownRelList]; isplitl [Hown_hd]; · iexact Hown_hd
            itrivial
  · -- `EvalSymValTuple.cons`
    intro v₁ v₂ vs τ₁ τ₂ τs a₁ tl hhd htl ih_hd ih_tl hpl hSyms F k v_llbc_s fs hres_fs
    cases fs with
    | nil => cases hres_fs
    | cons H₁ rest =>
      cases rest with
      | nil => cases hres_fs.2
      | cons H₂ rest₂ =>
        cases v_llbc_s with
        | nil =>
          refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (v₁ :: v₂ :: vs) (τ₁ :: τ₂ :: τs) [] (by simp)).1.trans ?_
          iintro %hf; cases hf
        | cons v₀ vs₀ =>
          refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k v₁ (v₂ :: vs) τ₁ (τ₂ :: τs) v₀ vs₀).1.trans ?_
          iintro ⟨Hhd, Htl⟩
          icases (ih_hd (hpl v₁ (.head _)).1 (hpl v₁ (.head _)).2
            (fun σ₀ τ₀ h => hSyms v₁ (.head _) σ₀ τ₀ h) (F.atIdx k) v₀ H₁ hres_fs.1) $$ Hhd with
            ⟨%a₁_hi, %hrel_hd, Hown_hd⟩
          icases (ih_tl (fun g hg => hpl g (.tail _ hg))
            (fun g hg => hSyms g (.tail _ hg)) F (k + 1) vs₀ (.cons H₂ rest₂) hres_fs.2) $$ Htl with
            ⟨%a_rest_hi, %hrel_tl, Hown_tl⟩
          iexists (a₁_hi, a_rest_hi)
          isplitr; · ipureintro; exact ⟨hrel_hd, hrel_tl⟩
          dsimp only [FieldHiList.ownRelList]; iframe Hown_hd Hown_tl

/-- Bridge a plain `EvalSymVal` derivation (`v.isPlain = true`, no `.boxDerefPtr`) and
    `OwnValLoanFrac ... F v τ v_llbc` under `SymEnvCoherence` to `(a_hi : H.HiTy)` satisfying
    `bridge.rel τ H hres a_l1 a_hi` and `H.ownRel γt a_hi v_llbc` (`endMutLoanAbs` in `M48`). -/
theorem OwnValLoanFrac_evalSymVal_to_hiOwnRel {krate : Crate} {fd : FunDecl}
    (opaqueAdts : List TypeDeclId)
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (adtCoh : AdtCodecBridgeCoh opaqueAdts env ctx bridge)
    (sglob : StaticGlobalEnv T GF Eff pc) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (env_exec : SymExecEnv ctx) (γt : LLBCThreadId)
    (coh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec)
    (hEraseRes : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂)
    (hEraseCoh : ∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true)
      (hcar : ctx.carrier τ₁ = ctx.carrier τ₂) (H : HiTyRel T GF Eff pc)
      (h₁ : env.resolve? τ₁ = some H) (h₂ : env.resolve? τ₂ = some H)
      (a₁ : ctx.carrier τ₁) (b : H.HiTy),
      bridge.rel τ₁ H h₁ a₁ b → bridge.rel τ₂ H h₂ (cast hcar a₁) b)
    (hPatternTy : ∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
      env.resolve? base = some H_b → env.resolve? (.pattern base pat) = some H_p →
      H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty)
    (hTupResolves : ∀ elems H, elems ≠ [] → env.resolve? (.tuple elems) = some H →
      ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
        (br : TupleSemBridge pc fs tupSem),
        H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved env elems fs)
    (hStructResolves : ∀ id rs ts cs trs fieldTys H,
      structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (none, fieldTys) →
      env.resolve? (.adt id rs ts cs trs) = some H →
      ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
        (br : TupleSemBridge pc fs tupSem),
        structFieldSymTys? env.krate id rs ts cs trs = some fieldTys ∧
        H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved env fieldTys fs)
    (hEnumResolves : ∀ id vid disc rs ts cs trs vd fieldTys H,
      enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel = some (vd, fieldTys) →
      env.resolve? (.adt id rs ts cs trs) = some H →
      ∃ (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
        (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length),
        (vars[vidFin]).disc = disc ∧
        enumVariantFieldSymTys? env.krate id vid disc rs ts cs trs = some fieldTys ∧
        H = enumHiTyRelWithSem vars hne enumSem br ∧ FieldHiListResolved env fieldTys (vars[vidFin]).fields)
    {v : SymVal} {τ : SymTy} {a_l1 : ctx.carrier τ}
    (heval : EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v τ a_l1)
    (hpl : v.isPlain = true) (hnbd : boxDerefPtrPlacesInVal v = [])
    (hSyms : ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω σ₀ τ₀)
    (F : BorShrFracMap) (v_llbc : LLBCVal) {H : HiTyRel T GF Eff pc}
    (hres : env.resolve? τ = some H) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
      ∃ a_hi : H.HiTy, ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.ownRel γt a_hi v_llbc :=
  (ovr_ownValLoanFrac_evalSymVal_rec opaqueAdts env ctx bridge adtCoh sglob sglobSig Ω Γ Γ_symB S L
    env_exec γt coh hEraseRes hEraseCoh hPatternTy hTupResolves hStructResolves hEnumResolves
    heval hpl hnbd hSyms F v_llbc H hres)

end UnsizedEndAndEvalSymVal

/-! ## Section 4: Silent Surface Sanity Canaries -/

section SurfaceCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} :
    ∀ (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (C : SymValCtx) (τ : SymTy) (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal)
      (polyTy : PolyTyId) (p p' : MrPlace) (t' : TyApp),
      C.insideBorrowMut = false → C.insideLoanShr = false → C.noSlice = true →
      OwnValPlace env L Γ Γ_symB S γt F p (C.plug v_hole) τ polyTy v_llbc ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal) (_repl : LLBCVal → LLBCVal),
          (LLBC.HasHolePlace env.hκ.toInstCtx (TyApp.ofPoly env.hκ.toInstCtx polyTy) p v_llbc C.toValHole t' p' v_sub -∗
            OwnTyAppPlace env L Γ Γ_symB S γt (F.atCtx C) p' v_hole τ_sub t' v_sub) := by
  intro env L Γ Γ_symB S γt C τ F v_hole v_llbc polyTy p p' t' hnb hns hnsl
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValCtxShape_of_OwnValLoanFrac_noSlice env L Γ Γ_symB S γt C τ F v_hole v_llbc hnb hns hnsl) $$ Hfrac with
    ⟨Hfrac', %τ_sub, %v_sub, %repl, %hshape⟩
  iexists τ_sub, v_sub, repl
  iintro Hhole
  ihave Hfoc := (OwnValPlace_focus_ctx env hshape Γ Γ_symB γt F v_hole polyTy p t' p') $$ Hhole
  icases Hfoc $$ [Hfrac' Hpl] with ⟨Hsub, _⟩
  · unfold OwnValPlace; iframe Hfrac' Hpl
  · iexact Hsub

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} :
    ∀ (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F F' : BorShrFracMap)
      (σ : SymId) (elemTys : List SymTy) (σs : List SymId) (v_llbc : LLBCVal)
      {fs : FieldHiList T GF Eff pc} {tupSem : SemTyInterp T GF pc}
      (br : TupleSemBridge pc fs tupSem),
      env.resolve? (.tuple elemTys) = some (tupleHiTyRelWithSem fs tupSem br) →
      FieldHiListResolved env elemTys fs →
      σs.Nodup → σs.length = elemTys.length →
      OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ (.tuple elemTys)) (.tuple elemTys) v_llbc ⊢@{IProp GF}
        ∃ (Γ' : SymValTypedEnv T GF Eff pc) (a_hi : fs.HiTy),
          ⌜Γ.Binds σ (tupleHiTyRelWithSem fs tupSem br) a_hi ∧
            (∀ s, s ∉ σs → Γ'.get? s = Γ.get? s) ∧
            BindSymFieldHiList env Γ' σs elemTys fs a_hi⌝ ∗
          OwnValLoanFrac env L Γ' Γ_symB S γt F'
            (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) (.tuple elemTys) v_llbc :=
  fun env L Γ Γ_symB S γt F F' σ elemTys σs v_llbc _ _ br hres hres_fs hnd hlen =>
    OwnValLoanFrac_expandSymTuple env L Γ Γ_symB S γt F F' σ elemTys σs v_llbc br hres hres_fs hnd hlen

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} :
    ∀ (krate : Crate) (fd : FunDecl) (opaqueAdts : List TypeDeclId)
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
      (bridge : HiCarrierBridge env ctx) (_adtCoh : AdtCodecBridgeCoh opaqueAdts env ctx bridge)
      (sglob : StaticGlobalEnv T GF Eff pc) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (env_exec : SymExecEnv ctx) (γt : LLBCThreadId),
      SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec →
      (∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolve? τ₁ = env.resolve? τ₂) →
      (∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToErasedRegions τ₂ = true)
        (hcar : ctx.carrier τ₁ = ctx.carrier τ₂) (H : HiTyRel T GF Eff pc)
        (h₁ : env.resolve? τ₁ = some H) (h₂ : env.resolve? τ₂ = some H)
        (a₁ : ctx.carrier τ₁) (b : H.HiTy),
        bridge.rel τ₁ H h₁ a₁ b → bridge.rel τ₂ H h₂ (cast hcar a₁) b) →
      (∀ (base : SymTy) (pat : TypePattern) (H_b H_p : HiTyRel T GF Eff pc),
        env.resolve? base = some H_b → env.resolve? (.pattern base pat) = some H_p →
        H_p.semInterp.resolvedTy.ty = H_b.semInterp.resolvedTy.ty) →
      (∀ elems H, elems ≠ [] → env.resolve? (.tuple elems) = some H →
        ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
          (br : TupleSemBridge pc fs tupSem),
          H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved env elems fs) →
      (∀ id rs ts cs trs fieldTys H,
        structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (none, fieldTys) →
        env.resolve? (.adt id rs ts cs trs) = some H →
        ∃ (fs : FieldHiList T GF Eff pc) (tupSem : SemTyInterp T GF pc)
          (br : TupleSemBridge pc fs tupSem),
          structFieldSymTys? env.krate id rs ts cs trs = some fieldTys ∧
          H = tupleHiTyRelWithSem fs tupSem br ∧ FieldHiListResolved env fieldTys fs) →
      (∀ id vid disc rs ts cs trs vd fieldTys H,
        enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel = some (vd, fieldTys) →
        env.resolve? (.adt id rs ts cs trs) = some H →
        ∃ (vars : List (EnumVariantHiSpec T GF Eff pc)) (hne : 0 < vars.length)
          (enumSem : SemTyInterp T GF pc) (br : EnumSemBridge pc vars enumSem) (vidFin : Fin vars.length),
          (vars[vidFin]).disc = disc ∧
          enumVariantFieldSymTys? env.krate id vid disc rs ts cs trs = some fieldTys ∧
          H = enumHiTyRelWithSem vars hne enumSem br ∧ FieldHiListResolved env fieldTys (vars[vidFin]).fields) →
      ∀ {v : SymVal} {τ : SymTy} {a_l1 : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v τ a_l1 →
        v.isPlain = true → boxDerefPtrPlacesInVal v = [] →
        (∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω σ₀ τ₀) →
        ∀ (F : BorShrFracMap) (v_llbc : LLBCVal) {H : HiTyRel T GF Eff pc}
          (hres : env.resolve? τ = some H),
          OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
            ∃ a_hi : H.HiTy, ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.ownRel γt a_hi v_llbc :=
  fun _ _ _ env ctx bridge adtCoh sglob sglobSig Ω Γ Γ_symB S L env_exec γt
      coh hEraseRes hEraseCoh hPatternTy hTup hStruct hEnum _ _ _ heval hpl hnbd hSyms F v_llbc _ hres =>
    OwnValLoanFrac_evalSymVal_to_hiOwnRel _ env ctx bridge adtCoh sglob sglobSig Ω Γ Γ_symB S L
      env_exec γt coh hEraseRes hEraseCoh hPatternTy hTup hStruct hEnum heval hpl hnbd hSyms F v_llbc hres

end SurfaceCanaries

end Aeneas.IrisWP
