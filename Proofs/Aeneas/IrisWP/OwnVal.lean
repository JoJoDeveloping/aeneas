/-
  Wave-3A Sealed Value-Level Logical Relation & Detached Loan Tokens (`Aeneas.IrisWP.OwnVal`).

  Implements `M44` (`AENEAS_LLBC_PORT_PLAN.md` §4.3 items 5–7, §5.2.1–5.2.2, §7.2, §7.3 row 1)
  over untouched Layer-3 `ValOwn` (`SemCtx.empty` + `ValOwnDst`):
  - **Section 1**: Extensible symbolic-type to `HiTyRel` environment (`HiTypeEnv`,
      `resolveSymHiTyRel?`), ADT struct/enum field-type extraction, lookup equations, and
      `[HiCopy]` / `isSized` transport helpers.
  - **Section 2**: Combined Layer 2+3 detached loan tokens (`hiLoanMutTok`, `hiLoanShrTok`),
      `Fractional` / `AsFractional` instances, 0-step sharing & unsharing (`hiLoanMutTok_share`,
      `hiLoanShrTok_unshare`), `'static` `StaticGlobalEnv` bridges (`M46`), and contexts
      (`SymValTypedEnv`, `ShrLoanPin`, `BorShrFracMap`).
  - **Section 3**: Sealed value-level logical relation (`OwnValLoanFrac`, `OwnValLoanFracList`)
      handling all 20 `SymVal` constructors (including moved-out `SymVal.box (.bot innerTy)` for
      shallow `Box::drop`, `SymVal.boxDerefPtr`, DST `&mut [T]` as `.borrowRes ℓ`, `TwoPhaseMut`
      `.borrowRes` with wide-loan unsizing `[P2-1]`, and `Shallow`/`Fake` `.borrowFake`), sealed
      via `@[irreducible]` with per-constructor `OwnValLoanFrac_*_iff` rewrite lemmas to prevent
      `whnf` timeouts.
  - **Section 4**: Core value-relation transport laws (`OwnValLoanFrac_bot`, `_sym_iff`,
      `_copy_dup`, `OwnValPlace` bridge to `H_τ.ownHiPlace`, `hi_load_val`, `hi_store_val`,
      `OwnValPlace_box_bot_iff`, and `OwnValLoanFrac_unsize_array_to_slice_{shr,res,mut}`).
  - **Section 5**: Silent typeclass & surface sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.OwnValCore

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


/-! ## Section 4: Core Value-Relation Transport Laws & `OwnValPlace` -/

section CoreValueTransportLaws

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ### 4.1 `.bot` & Context Congruence / Fresh-Insertion Weakening / `substLoan` -/

theorem OwnValLoanFrac_bot_eq (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (τ_b τ : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.bot τ_b) τ v_llbc ⊢@{IProp GF} ⌜v_llbc = .bot⌝ :=
  (OwnValLoanFrac_bot_iff env L Γ Γ_symB S γt F τ_b τ v_llbc).1

theorem OwnValLoanFrac_bot_zero_res (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (τ_b τ : SymTy) :
    emp ⊢@{IProp GF} OwnValLoanFrac env L Γ Γ_symB S γt F (.bot τ_b) τ .bot := by
  iintro _
  iapply (OwnValLoanFrac_bot_iff env L Γ Γ_symB S γt F τ_b τ .bot).mpr
  ipureintro; rfl

theorem OwnValLoanFrac_bot_dup (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (τ_b τ : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.bot τ_b) τ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F.half (.bot τ_b) τ v_llbc ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.half (.bot τ_b) τ v_llbc := by
  iintro Hbot
  icases (OwnValLoanFrac_bot_iff env L Γ Γ_symB S γt F τ_b τ v_llbc).mp $$ Hbot with %heq
  subst heq
  isplitr
  · iapply (OwnValLoanFrac_bot_iff env L Γ Γ_symB S γt F.half τ_b τ .bot).mpr; ipureintro; rfl
  · iapply (OwnValLoanFrac_bot_iff env L Γ Γ_symB S γt F.half τ_b τ .bot).mpr; ipureintro; rfl

private theorem eq_entails {GF : BundledGFunctors} {A B : IProp GF} (h : A = B) : A ⊢@{IProp GF} B := by
  rw [h]

private theorem binds_congr_get {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc} {σ : SymId}
    (hget : Γ₁.get? σ = Γ₂.get? σ) {H : HiTyRel T GF Eff pc} {a : H.HiTy} :
    Γ₁.Binds σ H a ↔ Γ₂.Binds σ H a := by
  simp [SymValTypedEnv.Binds, hget]

private theorem containsLoan_any_true {ℓ : LLBC.Loan} {fs : List SymVal} {f : SymVal}
    (hf : f ∈ fs) (hc : f.containsLoan ℓ = true) :
    (fs.attach.any fun ⟨g, _⟩ => g.containsLoan ℓ) = true :=
  List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach fs ⟨f, hf⟩, hc⟩

private theorem containsSym_any_true {σ : SymId} {fs : List SymVal} {f : SymVal}
    (hf : f ∈ fs) (hc : f.containsSym σ = true) :
    (fs.attach.any fun ⟨g, _⟩ => g.containsSym σ) = true :=
  List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach fs ⟨f, hf⟩, hc⟩

private theorem containsSymB_any_true {σ : SymId} {fs : List SymVal} {f : SymVal}
    (hf : f ∈ fs) (hc : f.containsSymB σ = true) :
    (fs.attach.any fun ⟨g, _⟩ => g.containsSymB σ) = true :=
  List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach fs ⟨f, hf⟩, hc⟩

private theorem containsLoanShr_any_true {ℓ : LLBC.Loan} {fs : List SymVal} {f : SymVal}
    (hf : f ∈ fs) (hc : f.containsLoanShr ℓ = true) :
    (fs.attach.any fun ⟨g, _⟩ => g.containsLoanShr ℓ) = true :=
  List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach fs ⟨f, hf⟩, hc⟩

private theorem containsBorrowShrRes_any_true {ℓ : LLBC.Loan} {fs : List SymVal} {f : SymVal}
    (hf : f ∈ fs) (hc : f.containsBorrowShrRes ℓ = true) :
    (fs.attach.any fun ⟨g, _⟩ => g.containsBorrowShrRes ℓ) = true :=
  List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach fs ⟨f, hf⟩, hc⟩

private theorem containsLoan_list_false {ℓ : LLBC.Loan} {fs : List SymVal}
    (h : (fs.attach.any fun ⟨f, _⟩ => f.containsLoan ℓ) = false) :
    ∀ f ∈ fs, f.containsLoan ℓ = false := by
  simp only [List.any_eq_false, List.mem_attach, true_implies] at h
  intro f hf; exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩)

private theorem substLoan_loan_eq {L L' : LLBC.Loan → LLBC.Loan} {ℓ_new ℓ_old ℓ : LLBC.Loan}
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ', ℓ' ≠ ℓ_new → L' ℓ' = L ℓ')
    (hne : ℓ ≠ ℓ_new) : L' (if ℓ == ℓ_old then ℓ_new else ℓ) = L ℓ := by
  by_cases h : ℓ = ℓ_old
  · subst h; simp [hL_new]
  · simp [beq_false_of_ne h, hL_ne ℓ hne]

private theorem substLoan_tuple (ℓ_new ℓ_old : LLBC.Loan) (fs : List SymVal) :
    (SymVal.tuple fs).substLoan ℓ_new ℓ_old = .tuple (fs.map (SymVal.substLoan ℓ_new ℓ_old)) := by
  rw [SymVal.substLoan.eq_def]; simp

private theorem substLoan_variant (ℓ_new ℓ_old : LLBC.Loan) (tid : TypeDeclId) (vid : VariantId)
    (disc : Int) (fs : List SymVal) :
    (SymVal.variant tid vid disc fs).substLoan ℓ_new ℓ_old =
      .variant tid vid disc (fs.map (SymVal.substLoan ℓ_new ℓ_old)) := by
  rw [SymVal.substLoan.eq_def]; simp

private theorem substLoan_array (ℓ_new ℓ_old : LLBC.Loan) (ty : SymTy) (es : List SymVal) :
    (SymVal.array ty es).substLoan ℓ_new ℓ_old =
      .array ty (es.map (SymVal.substLoan ℓ_new ℓ_old)) := by
  rw [SymVal.substLoan.eq_def]; simp

private theorem substLoan_slice (ℓ_new ℓ_old : LLBC.Loan) (ty : SymTy) (es : List SymVal) :
    (SymVal.slice ty es).substLoan ℓ_new ℓ_old =
      .slice ty (es.map (SymVal.substLoan ℓ_new ℓ_old)) := by
  rw [SymVal.substLoan.eq_def]; simp

private theorem containsSymB_false_of_hasNoSymB :
    ∀ (v : SymVal) (_ : v.hasNoSymB = true) (σ : SymId), v.containsSymB σ = false
  | .symB _ _, h, _ => by simp [SymVal.hasNoSymB] at h
  | .borrowMut _ inner, h, σ => by
    simpa [SymVal.containsSymB] using
      containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .loanShr _ inner, h, σ => by
    simpa [SymVal.containsSymB] using
      containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .box inner, h, σ => by
    simpa [SymVal.containsSymB] using
      containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .tuple fs, h, σ | .variant _ _ _ fs, h, σ | .array _ fs, h, σ | .slice _ fs, h, σ => by
    have hmem := hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h)
    simp only [SymVal.containsSymB, List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨f, hf⟩
    rw [containsSymB_false_of_hasNoSymB f (hmem f hf) σ]; decide
  | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _
  | .boxDerefPtr _ _, _, _ | .bot _, _, _ | .loanMut _ _, _, _
  | .borrowShr _ _, _, _ | .borrowRes _ _, _, _ | .borrowFake _, _, _
  | .sym _ _, _, _ | .ignored _, _, _ => by simp [SymVal.containsSymB]
termination_by v => sizeOf v

private theorem containsLoanShr_imp_hasLoans {v : SymVal} {ℓ : LLBC.Loan}
    (h : v.containsLoanShr ℓ = true) : v.hasLoans = true := by
  induction v using SymVal.ind with
  | loanShr _ _ _ => simp [SymVal.hasLoans]
  | borrowMut _ _ ih | box _ ih =>
    simp only [SymVal.containsLoanShr] at h; simpa [SymVal.hasLoans] using ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    obtain ⟨f, hf, hfc⟩ := h
    simp only [SymVal.hasLoans, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨f, hf, ih f hf hfc⟩
  | _ => simp [SymVal.containsLoanShr] at h

private theorem inner_containsLoanShr_false (ℓ : LLBC.Loan) :
    ∀ s : SymBInnerSnap, s.containsLoanShr ℓ = false := by
  intro s
  induction s using SymBInnerSnap.ind with
  | none => simp
  | shr v_in _ sub _ hnl _ ih =>
    rw [SymBInnerSnap.containsLoanShr.eq_def]
    simp only [Bool.or_eq_false_iff, ih, _root_.and_true]
    exact Bool.eq_false_iff.mpr fun ht => by
      have h1 := containsLoanShr_imp_hasLoans ht
      rw [hnl] at h1; cases h1
  | fields fs ih =>
    rw [SymBInnerSnap.containsLoanShr.eq_def]
    simp only [List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; simp [ih f hf]

@[simp] theorem symBInnerSnap_containsLoanShr_false (ℓ : LLBC.Loan) (s : SymBInnerSnap) :
    s.containsLoanShr ℓ = false :=
  inner_containsLoanShr_false ℓ s

private theorem inner_containsLoan_any_true {ℓ : LLBC.Loan} {ss : List SymBInnerSnap} {s : SymBInnerSnap}
    (hs : s ∈ ss) (hc : s.containsLoan ℓ = true) :
    (SymBInnerSnap.fields ss).containsLoan ℓ = true := by
  rw [SymBInnerSnap.containsLoan.eq_def]
  exact List.any_eq_true.mpr ⟨⟨s, hs⟩, List.mem_attach ss ⟨s, hs⟩, hc⟩

private theorem inner_containsPlainSym_any_true {σ : SymId} {ss : List SymBInnerSnap} {s : SymBInnerSnap}
    (hs : s ∈ ss) (hc : s.containsPlainSym σ = true) :
    (SymBInnerSnap.fields ss).containsPlainSym σ = true := by
  rw [SymBInnerSnap.containsPlainSym.eq_def]
  exact List.any_eq_true.mpr ⟨⟨s, hs⟩, List.mem_attach ss ⟨s, hs⟩, hc⟩

private theorem inner_containsBorrowShrRes_any_true {ℓ : LLBC.Loan} {ss : List SymBInnerSnap} {s : SymBInnerSnap}
    (hs : s ∈ ss) (hc : s.containsBorrowShrRes ℓ = true) :
    (SymBInnerSnap.fields ss).containsBorrowShrRes ℓ = true := by
  rw [SymBInnerSnap.containsBorrowShrRes.eq_def]
  exact List.any_eq_true.mpr ⟨⟨s, hs⟩, List.mem_attach ss ⟨s, hs⟩, hc⟩

private theorem inner_containsLoan_list_false {ℓ : LLBC.Loan} {ss : List SymBInnerSnap}
    (h : (SymBInnerSnap.fields ss).containsLoan ℓ = false) :
    ∀ s ∈ ss, s.containsLoan ℓ = false := by
  rw [SymBInnerSnap.containsLoan.eq_def] at h
  simp only [List.any_eq_false, List.mem_attach, true_implies] at h
  intro s hs; exact Bool.eq_false_iff.mpr (h ⟨s, hs⟩)

mutual
  private theorem ownValLoanFracCore_congr_aux (env : HiTypeEnv T GF Eff pc)
      (L₁ L₂ : LLBC.Loan → LLBC.Loan) (Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc)
      (Γ_symB₁ Γ_symB₂ : SymBValEnv) (S₁ S₂ : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (allowSymB : Bool) (F₁ F₂ : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        (∀ ℓ, v_sym.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        (∀ σ, v_sym.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ) →
        (∀ σ, v_sym.containsSymB σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ) →
        (∀ σ e, v_sym.containsSymB σ = true → Γ_symB₁.get? σ = some e →
          (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
          (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
            Γ₁.get? σ' = Γ₂.get? σ') ∧
          (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
              e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
            S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ))) →
        (∀ ℓ, (v_sym.containsLoanShr ℓ = true ∨ v_sym.containsBorrowShrRes ℓ = true) →
          S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) →
        (∀ p ℓ, F₁.get? p ℓ = F₂.get? p ℓ) →
        ownValLoanFracCore env L₁ Γ₁ Γ_symB₁ S₁ γt allowSymB F₁ v_sym τ v_llbc ⊣⊢@{IProp GF}
          ownValLoanFracCore env L₂ Γ₂ Γ_symB₂ S₂ γt allowSymB F₂ v_sym τ v_llbc
    | _, _, _, .bot _, _, _, _, _, _, _, _, _ => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _, _, _, .loanMut ℓ _, _, _, hL, _, _, _, _, _ => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      rw [hL ℓ (by simp [SymVal.containsLoan])]; exact .rfl
    | _, _, _, .ignored _, _, _, _, _, _, _, _, _ => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _, _, _, .sym σ _, τ, _, _, hΓ, _, _, _, _ => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases env.resolve? τ with
      | none => exact .rfl
      | some H_τ => simp only [binds_congr_get (hΓ σ (by simp [SymVal.containsSym]))]; exact .rfl
    | allowSymB, _, _, .symB σ _, τ, v_llbc, _, _, hΓB, hExt, _, _ => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases allowSymB with
      | false => exact .rfl
      | true =>
        simp only [↓reduceDIte]
        have hget : Γ_symB₁.get? σ = Γ_symB₂.get? σ := hΓB σ (by simp [SymVal.containsSymB])
        cases h1 : Γ_symB₁.get? σ with
        | none => rw [← hget, h1]; exact .rfl
        | some e =>
          rw [← hget, h1]; dsimp only
          obtain ⟨hL', hΓ', hS'⟩ := hExt σ e (by simp [SymVal.containsSymB]) h1
          have hval := ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt false
            e.fracMap e.fracMap e.valSym τ v_llbc
            (fun ℓ hl => hL' ℓ (Or.inl hl)) (fun σ' hs' => hΓ' σ' (Or.inl hs'))
            (fun σ' hs' => by rw [containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs')
            (fun σ' _ hs' => by rw [containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs')
            (fun ℓ ho => hS' ℓ (ho.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))))
            (fun _ _ => rfl)
          have hin := ownSymBInnerCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
            e.inner e.valSym e.origTy
            (fun ℓ hl => hL' ℓ (Or.inr hl)) (fun σ' hs' => hΓ' σ' (Or.inr hs'))
            (fun ℓ ho => hS' ℓ (ho.elim (fun h => Or.inr (Or.inr (Or.inl h)))
              (fun h => Or.inr (Or.inr (Or.inr h)))))
          exact BI.sep_congr hval hin
    | allowSymB, F₁, F₂, .loanShr ℓ snap, τ, v_llbc, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      rw [hS ℓ (Or.inl (by simp [SymVal.containsLoanShr])), hL ℓ (by simp [SymVal.containsLoan])]
      have hL' : ∀ ℓ', snap.containsLoan ℓ' = true → L₁ ℓ' = L₂ ℓ' :=
        fun ℓ' h => hL ℓ' (by simp [SymVal.containsLoan, h])
      have hΓ' : ∀ σ, snap.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ :=
        fun σ hs => hΓ σ (by simp [SymVal.containsSym, hs])
      have hΓB' : ∀ σ, snap.containsSymB σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ :=
        fun σ hs => hΓB σ (by simp [SymVal.containsSymB, hs])
      have hExt' : ∀ σ e, snap.containsSymB σ = true → Γ_symB₁.get? σ = some e → _ :=
        fun σ e hs hg => hExt σ e (by simp [SymVal.containsSymB, hs]) hg
      have hS' : ∀ ℓ', (snap.containsLoanShr ℓ' = true ∨ snap.containsBorrowShrRes ℓ' = true) →
          S₁.get? (L₁ ℓ') = S₂.get? (L₂ ℓ') := fun ℓ' ho =>
        hS ℓ' (ho.elim (fun h => Or.inl (by simp [SymVal.containsLoanShr, h]))
          (fun h => Or.inr (by simp [SymVal.containsBorrowShrRes, h])))
      have hF' : ∀ p ℓ', F₁.atInner.get? p ℓ' = F₂.atInner.get? p ℓ' := fun p ℓ' => hF (0 :: p) ℓ'
      cases S₂.get? (L₂ ℓ) <;> dsimp only
      · have ih := fun u => ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
          allowSymB F₁.atInner F₂.atInner snap τ u hL' hΓ' hΓB' hExt' hS' hF'
        isplit <;> iintro ⟨%u, %hu, Hs⟩ <;> iexists u <;> (isplitr; · { ipureintro; exact hu })
        · iapply (ih u).mp; iexact Hs
        · iapply (ih u).mpr; iexact Hs
      · rename_i e
        cases e.ownsSnap
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have ih := ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
            allowSymB F₁.atInner F₂.atInner snap τ e.valLlbc hL' hΓ' hΓB' hExt' hS' hF'
          isplit <;> iintro ⟨%hv, Hs⟩ <;> (isplitr; · { ipureintro; exact hv })
          · iapply ih.mp; iexact Hs
          · iapply ih.mpr; iexact Hs
        · exact .rfl
    | allowSymB, F₁, F₂, .bool b, τ, v_llbc, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
          allowSymB F₁ F₂ (.bool b) base v_llbc hL hΓ hΓB hExt hS hF
      | scalar s => cases s <;> exact .rfl
      | _ => exact .rfl
    | allowSymB, F₁, F₂, .int it n, τ, v_llbc, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
          allowSymB F₁ F₂ (.int it n) base v_llbc hL hΓ hΓB hExt hS hF
      | scalar s => cases s <;> exact .rfl
      | _ => exact .rfl
    | allowSymB, F₁, F₂, .char c, τ, v_llbc, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
          allowSymB F₁ F₂ (.char c) base v_llbc hL hΓ hΓB hExt hS hF
      | scalar s => cases s <;> exact .rfl
      | _ => exact .rfl
    | allowSymB, F₁, F₂, .fnDef fp, τ, v_llbc, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
          allowSymB F₁ F₂ (.fnDef fp) base v_llbc hL hΓ hΓB hExt hS hF
      | _ => exact .rfl
    | allowSymB, F₁, F₂, .boxDerefPtr bp it, τ, v_llbc, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
          allowSymB F₁ F₂ (.boxDerefPtr bp it) base v_llbc hL hΓ hΓB hExt hS hF
      | _ => exact .rfl
    | allowSymB, F₁, F₂, .tuple fs, τ, v_llbc, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
          allowSymB F₁ F₂ (.tuple fs) base v_llbc hL hΓ hΓB hExt hS hF
      | tuple τs =>
        cases v_llbc with
        | tuple vs =>
          dsimp only; split
          · exact ownValLoanFracListCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
              allowSymB F₁ F₂ 0 fs τs vs
              (fun f hf ℓ hl => hL ℓ (by simp only [SymVal.containsLoan]; exact containsLoan_any_true hf hl))
              (fun f hf σ hs => hΓ σ (by simp only [SymVal.containsSym]; exact containsSym_any_true hf hs))
              (fun f hf σ hs => hΓB σ (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
              (fun f hf σ e hs => hExt σ e (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
              (fun f hf ℓ ho => hS ℓ (ho.elim
                (fun h => Or.inl (by simp only [SymVal.containsLoanShr]; exact containsLoanShr_any_true hf h))
                (fun h => Or.inr (by simp only [SymVal.containsBorrowShrRes]; exact containsBorrowShrRes_any_true hf h))))
              hF
          · exact .rfl
        | _ => exact .rfl
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          dsimp only
          cases structFieldSymTys? env.krate id rs ts cs trs with
          | none => exact .rfl
          | some fTys =>
            dsimp only; split
            · exact ownValLoanFracListCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
                allowSymB F₁ F₂ 0 fs fTys vs
                (fun f hf ℓ hl => hL ℓ (by simp only [SymVal.containsLoan]; exact containsLoan_any_true hf hl))
                (fun f hf σ hs => hΓ σ (by simp only [SymVal.containsSym]; exact containsSym_any_true hf hs))
                (fun f hf σ hs => hΓB σ (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
                (fun f hf σ e hs => hExt σ e (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
                (fun f hf ℓ ho => hS ℓ (ho.elim
                  (fun h => Or.inl (by simp only [SymVal.containsLoanShr]; exact containsLoanShr_any_true hf h))
                  (fun h => Or.inr (by simp only [SymVal.containsBorrowShrRes]; exact containsBorrowShrRes_any_true hf h))))
                hF
            · exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | allowSymB, F₁, F₂, .variant tyId vid disc fs, τ, v_llbc, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
          allowSymB F₁ F₂ (.variant tyId vid disc fs) base v_llbc hL hΓ hΓB hExt hS hF
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          dsimp only; split
          · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
            | none => exact .rfl
            | some vTys =>
              dsimp only; split
              · exact ownValLoanFracListCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
                  allowSymB F₁ F₂ 0 fs vTys vs
                  (fun f hf ℓ hl => hL ℓ (by simp only [SymVal.containsLoan]; exact containsLoan_any_true hf hl))
                  (fun f hf σ hs => hΓ σ (by simp only [SymVal.containsSym]; exact containsSym_any_true hf hs))
                  (fun f hf σ hs => hΓB σ (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
                  (fun f hf σ e hs => hExt σ e (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
                  (fun f hf ℓ ho => hS ℓ (ho.elim
                    (fun h => Or.inl (by simp only [SymVal.containsLoanShr]; exact containsLoanShr_any_true hf h))
                    (fun h => Or.inr (by simp only [SymVal.containsBorrowShrRes]; exact containsBorrowShrRes_any_true hf h))))
                  hF
              · exact .rfl
          · exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | allowSymB, F₁, F₂, .array elemTy es, τ, v_llbc, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
          allowSymB F₁ F₂ (.array elemTy es) base v_llbc hL hΓ hΓB hExt hS hF
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          dsimp only; split
          · exact ownValLoanFracListCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
              allowSymB F₁ F₂ 0 es (List.replicate es.length elemTy') vs
              (fun f hf ℓ hl => hL ℓ (by simp only [SymVal.containsLoan]; exact containsLoan_any_true hf hl))
              (fun f hf σ hs => hΓ σ (by simp only [SymVal.containsSym]; exact containsSym_any_true hf hs))
              (fun f hf σ hs => hΓB σ (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
              (fun f hf σ e hs => hExt σ e (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
              (fun f hf ℓ ho => hS ℓ (ho.elim
                (fun h => Or.inl (by simp only [SymVal.containsLoanShr]; exact containsLoanShr_any_true hf h))
                (fun h => Or.inr (by simp only [SymVal.containsBorrowShrRes]; exact containsBorrowShrRes_any_true hf h))))
              hF
          · exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | allowSymB, F₁, F₂, .slice elemTy es, τ, v_llbc, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
          allowSymB F₁ F₂ (.slice elemTy es) base v_llbc hL hΓ hΓB hExt hS hF
      | slice elemTy' =>
        cases v_llbc with
        | slice vs =>
          dsimp only; split
          · exact ownValLoanFracListCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
              allowSymB F₁ F₂ 0 es (List.replicate es.length elemTy') vs
              (fun f hf ℓ hl => hL ℓ (by simp only [SymVal.containsLoan]; exact containsLoan_any_true hf hl))
              (fun f hf σ hs => hΓ σ (by simp only [SymVal.containsSym]; exact containsSym_any_true hf hs))
              (fun f hf σ hs => hΓB σ (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
              (fun f hf σ e hs => hExt σ e (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
              (fun f hf ℓ ho => hS ℓ (ho.elim
                (fun h => Or.inl (by simp only [SymVal.containsLoanShr]; exact containsLoanShr_any_true hf h))
                (fun h => Or.inr (by simp only [SymVal.containsBorrowShrRes]; exact containsBorrowShrRes_any_true hf h))))
              hF
          · exact .rfl
        | _ => exact .rfl
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          dsimp only; split
          · exact ownValLoanFracListCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
              allowSymB F₁ F₂ 0 es (List.replicate es.length elemTy') vs
              (fun f hf ℓ hl => hL ℓ (by simp only [SymVal.containsLoan]; exact containsLoan_any_true hf hl))
              (fun f hf σ hs => hΓ σ (by simp only [SymVal.containsSym]; exact containsSym_any_true hf hs))
              (fun f hf σ hs => hΓB σ (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
              (fun f hf σ e hs => hExt σ e (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
              (fun f hf ℓ ho => hS ℓ (ho.elim
                (fun h => Or.inl (by simp only [SymVal.containsLoanShr]; exact containsLoanShr_any_true hf h))
                (fun h => Or.inr (by simp only [SymVal.containsBorrowShrRes]; exact containsBorrowShrRes_any_true hf h))))
              hF
          · exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | allowSymB, F₁, F₂, .box inner, τ, v_llbc, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
          allowSymB F₁ F₂ (.box inner) base v_llbc hL hΓ hΓB hExt hS hF
      | box innerTy =>
        cases v_llbc with
        | box _ inner_v =>
          exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
            allowSymB F₁.atInner F₂.atInner inner innerTy inner_v
            (fun ℓ h => hL ℓ (by simp [SymVal.containsLoan, h]))
            (fun σ hs => hΓ σ (by simp [SymVal.containsSym, hs]))
            (fun σ hs => hΓB σ (by simp [SymVal.containsSymB, hs]))
            (fun σ e hs hg => hExt σ e (by simp [SymVal.containsSymB, hs]) hg)
            (fun ℓ ho => hS ℓ (ho.elim (fun h => Or.inl (by simp [SymVal.containsLoanShr, h]))
              (fun h => Or.inr (by simp [SymVal.containsBorrowShrRes, h]))))
            (fun p ℓ => hF (0 :: p) ℓ)
        | _ => exact .rfl
      | _ => exact .rfl
    | allowSymB, F₁, F₂, .borrowMut ℓ inner, τ, v_llbc, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
          allowSymB F₁ F₂ (.borrowMut ℓ inner) base v_llbc hL hΓ hΓB hExt hS hF
      | ref _ innerTy k =>
        cases k with
        | Shared => exact .rfl
        | Mut =>
          have hLℓ := hL ℓ (by simp [SymVal.containsLoan])
          have hL' : ∀ ℓ', inner.containsLoan ℓ' = true → L₁ ℓ' = L₂ ℓ' :=
            fun ℓ' hl => hL ℓ' (by simp [SymVal.containsLoan, hl])
          have hΓ' : ∀ σ, inner.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ :=
            fun σ hs => hΓ σ (by simp [SymVal.containsSym, hs])
          have hΓB' : ∀ σ, inner.containsSymB σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ :=
            fun σ hs => hΓB σ (by simp [SymVal.containsSymB, hs])
          have hExt' : ∀ σ e, inner.containsSymB σ = true → Γ_symB₁.get? σ = some e → _ :=
            fun σ e hs hg => hExt σ e (by simp [SymVal.containsSymB, hs]) hg
          have hS' : ∀ ℓ', (inner.containsLoanShr ℓ' = true ∨ inner.containsBorrowShrRes ℓ' = true) →
              S₁.get? (L₁ ℓ') = S₂.get? (L₂ ℓ') := fun ℓ' ho =>
            hS ℓ' (ho.elim (fun h => Or.inl (by simp [SymVal.containsLoanShr, h]))
              (fun h => Or.inr (by simp [SymVal.containsBorrowShrRes, h])))
          have hF' : ∀ p ℓ', F₁.atInner.get? p ℓ' = F₂.atInner.get? p ℓ' := fun p ℓ' => hF (0 :: p) ℓ'
          rw [hLℓ]; dsimp only; split
          · cases env.resolveSem? innerTy with
            | none => exact .rfl
            | some I =>
              have ih := fun v_in => ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
                allowSymB F₁.atInner F₂.atInner inner innerTy v_in hL' hΓ' hΓB' hExt' hS' hF'
              isplit <;> iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hrec⟩ <;>
                iexists ℓ_w, p', v_in <;>
                (isplitr; · { ipureintro; exact hv }) <;> (isplitr; · iexact Ha) <;>
                (isplitl [Hdisj]; · iexact Hdisj) <;> (isplitl [Hpl]; · iexact Hpl)
              · iapply (ih v_in).mp; iexact Hrec
              · iapply (ih v_in).mpr; iexact Hrec
          · cases v_llbc with
            | borrowMut ℓ' v_in =>
              have ih := ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
                allowSymB F₁.atInner F₂.atInner inner innerTy v_in hL' hΓ' hΓB' hExt' hS' hF'
              isplit <;> iintro ⟨%heq, Hrec⟩ <;> (isplitr; · { ipureintro; exact heq })
              · iapply ih.mp; iexact Hrec
              · iapply ih.mpr; iexact Hrec
            | borrowRes ℓ_r =>
              cases allowSymB with
              | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceDIte]; exact .rfl
              | false =>
                simp only [Bool.not_false, ↓reduceDIte]
                cases env.resolveSem? innerTy with
                | none => exact .rfl
                | some I =>
                  have ih := fun v_in => ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
                    false F₁.atInner F₂.atInner inner innerTy v_in hL' hΓ' hΓB' hExt' hS' hF'
                  isplit <;> iintro ⟨%p', %v_in, %heq, #Ha, Hpl, Hrec⟩ <;>
                    iexists p', v_in <;>
                    (isplitr; · { ipureintro; exact heq }) <;> (isplitr; · iexact Ha) <;>
                    (isplitl [Hpl]; · iexact Hpl)
                  · iapply (ih v_in).mp; iexact Hrec
                  · iapply (ih v_in).mpr; iexact Hrec
            | _ => exact .rfl
      | _ => exact .rfl
    | allowSymB, F₁, F₂, .borrowShr ℓ tb, τ, v_llbc, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
          allowSymB F₁ F₂ (.borrowShr ℓ tb) base v_llbc hL hΓ hΓB hExt hS hF
      | ref _ _ k =>
        cases k with
        | Mut => exact .rfl
        | Shared =>
          rw [hS ℓ (Or.inr (by simp [SymVal.containsBorrowShrRes])),
              hL ℓ (by simp [SymVal.containsLoan]), hF [] ℓ]
          exact .rfl
      | _ => exact .rfl
    | allowSymB, F₁, F₂, .borrowRes ℓ tb, τ, v_llbc, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
          allowSymB F₁ F₂ (.borrowRes ℓ tb) base v_llbc hL hΓ hΓB hExt hS hF
      | ref _ _ k =>
        cases k with
        | Shared => exact .rfl
        | Mut =>
          rw [hS ℓ (Or.inr (by simp [SymVal.containsBorrowShrRes])),
              hL ℓ (by simp [SymVal.containsLoan]), hF [] ℓ]
          exact .rfl
      | _ => exact .rfl
    | allowSymB, F₁, F₂, .borrowFake tb, τ, v_llbc, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
          allowSymB F₁ F₂ (.borrowFake tb) base v_llbc hL hΓ hΓB hExt hS hF
      | _ => exact .rfl
  termination_by allowSymB _ _ v_sym τ _ => (if allowSymB then 2 else 0, sizeOf v_sym, sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem ownValLoanFracListCore_congr_aux (env : HiTypeEnv T GF Eff pc)
      (L₁ L₂ : LLBC.Loan → LLBC.Loan) (Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc)
      (Γ_symB₁ Γ_symB₂ : SymBValEnv) (S₁ S₂ : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (allowSymB : Bool) (F₁ F₂ : BorShrFracMap) (k : Nat)
        (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, ∀ ℓ, f.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        (∀ f ∈ fs, ∀ σ, f.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ) →
        (∀ f ∈ fs, ∀ σ, f.containsSymB σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ) →
        (∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB₁.get? σ = some e →
          (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
          (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
            Γ₁.get? σ' = Γ₂.get? σ') ∧
          (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
              e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
            S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ))) →
        (∀ f ∈ fs, ∀ ℓ, (f.containsLoanShr ℓ = true ∨ f.containsBorrowShrRes ℓ = true) →
          S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) →
        (∀ p ℓ, F₁.get? p ℓ = F₂.get? p ℓ) →
        ownValLoanFracListCore env L₁ Γ₁ Γ_symB₁ S₁ γt allowSymB F₁ k fs τs vs ⊣⊢@{IProp GF}
          ownValLoanFracListCore env L₂ Γ₂ Γ_symB₂ S₂ γt allowSymB F₂ k fs τs vs
    | _, _, _, _, [], [], [], _, _, _, _, _, _ => by
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
    | allowSymB, F₁, F₂, k, f :: fs, t :: ts, v :: vs, hL, hΓ, hΓB, hExt, hS, hF => by
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
      have ih_hd := ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
        allowSymB (F₁.atIdx k) (F₂.atIdx k) f t v
        (hL f (.head _)) (hΓ f (.head _)) (hΓB f (.head _)) (hExt f (.head _)) (hS f (.head _))
        (fun p ℓ => hF (k :: p) ℓ)
      have ih_tl := ownValLoanFracListCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
        allowSymB F₁ F₂ (k + 1) fs ts vs
        (fun g hg => hL g (.tail _ hg)) (fun g hg => hΓ g (.tail _ hg))
        (fun g hg => hΓB g (.tail _ hg)) (fun g hg => hExt g (.tail _ hg))
        (fun g hg => hS g (.tail _ hg)) hF
      isplit <;> iintro ⟨H1, H2⟩ <;> isplitl [H1]
      · iapply ih_hd.mp; iexact H1
      · iapply ih_tl.mp; iexact H2
      · iapply ih_hd.mpr; iexact H1
      · iapply ih_tl.mpr; iexact H2
    | _, _, _, _, [], _ :: _, _, _, _, _, _, _, _ | _, _, _, _, [], [], _ :: _, _, _, _, _, _, _
    | _, _, _, _, _ :: _, [], _, _, _, _, _, _, _ | _, _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, _ => by
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
  termination_by allowSymB _ _ _ fs τs _ => (if allowSymB then 2 else 0, sizeOf fs, sizeOf τs, 1)
  decreasing_by
    all_goals simp_wf
    all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem ownSymBInnerCore_congr_aux (env : HiTypeEnv T GF Eff pc)
      (L₁ L₂ : LLBC.Loan → LLBC.Loan) (Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc)
      (Γ_symB₁ Γ_symB₂ : SymBValEnv) (S₁ S₂ : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        (∀ ℓ, snap.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        (∀ σ, snap.containsPlainSym σ = true → Γ₁.get? σ = Γ₂.get? σ) →
        (∀ ℓ, (snap.containsLoanShr ℓ = true ∨ snap.containsBorrowShrRes ℓ = true) →
          S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) →
        ownSymBInnerCore env L₁ Γ₁ Γ_symB₁ S₁ γt snap v_sym τ ⊣⊢@{IProp GF}
          ownSymBInnerCore env L₂ Γ₂ Γ_symB₂ S₂ γt snap v_sym τ
    | .none, _, _, _, _, _ => by
      rw [ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]; exact .rfl
    | .shr v_in F_in sub hns hnl hcm, _, τ, hL, hΓ, hS => by
      rw [ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | ref _ innerTy k =>
        cases k with
        | Mut => exact .rfl
        | Shared =>
          have ih_val := fun u => ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
            false F_in F_in v_in innerTy u
            (fun ℓ hl => hL ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; simp [hl]))
            (fun σ hs => hΓ σ (by rw [SymBInnerSnap.containsPlainSym.eq_def]; simp [hs]))
            (fun σ hs => by rw [containsSymB_false_of_hasNoSymB v_in hns σ] at hs; cases hs)
            (fun σ _ hs => by rw [containsSymB_false_of_hasNoSymB v_in hns σ] at hs; cases hs)
            (fun ℓ ho => hS ℓ (ho.elim
              (fun h => by have h1 := containsLoanShr_imp_hasLoans h; rw [hnl] at h1; cases h1)
              (fun h => Or.inr (by rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; simp [h]))))
            (fun _ _ => rfl)
          have ih_sub := ownSymBInnerCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
            sub v_in innerTy
            (fun ℓ hl => hL ℓ (by rw [SymBInnerSnap.containsLoan.eq_def]; simp [hl]))
            (fun σ hs => hΓ σ (by rw [SymBInnerSnap.containsPlainSym.eq_def]; simp [hs]))
            (fun ℓ ho => hS ℓ (ho.elim
              (fun h => by rw [inner_containsLoanShr_false] at h; cases h)
              (fun h => Or.inr (by rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; simp [h]))))
          isplit <;> iintro ⟨%u, Hv, Hsub⟩ <;> iexists u
          · isplitl [Hv]
            · iapply (ih_val u).mp; iexact Hv
            · iapply ih_sub.mp; iexact Hsub
          · isplitl [Hv]
            · iapply (ih_val u).mpr; iexact Hv
            · iapply ih_sub.mpr; iexact Hsub
      | _ => exact .rfl
    | .fields ss, v_sym, τ, hL, hΓ, hS => by
      rw [ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]; dsimp only
      cases v_sym with
      | tuple fs =>
        cases ovsStripPatternsCore τ <;> (try dsimp only) <;> try exact .rfl
        · rename_i τs
          split
          · exact ownSymBInnerListCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
              ss fs τs
              (fun s hs ℓ hl => hL ℓ (inner_containsLoan_any_true hs hl))
              (fun s hs σ hσ => hΓ σ (inner_containsPlainSym_any_true hs hσ))
              (fun s hs ℓ ho => hS ℓ (ho.elim
                (fun h => by rw [inner_containsLoanShr_false] at h; cases h)
                (fun h => Or.inr (inner_containsBorrowShrRes_any_true hs h))))
          · exact .rfl
        · rename_i id rs ts cs trs
          cases structFieldSymTys? env.krate id rs ts cs trs with
          | none => exact .rfl
          | some fTys =>
            dsimp only; split
            · exact ownSymBInnerListCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
                ss fs fTys
                (fun s hs ℓ hl => hL ℓ (inner_containsLoan_any_true hs hl))
                (fun s hs σ hσ => hΓ σ (inner_containsPlainSym_any_true hs hσ))
                (fun s hs ℓ ho => hS ℓ (ho.elim
                  (fun h => by rw [inner_containsLoanShr_false] at h; cases h)
                  (fun h => Or.inr (inner_containsBorrowShrRes_any_true hs h))))
            · exact .rfl
      | variant tyId vid disc fs =>
        cases ovsStripPatternsCore τ <;> (try dsimp only) <;> try exact .rfl
        rename_i tyId' rs ts cs trs
        split
        · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
          | none => exact .rfl
          | some vTys =>
            dsimp only; split
            · exact ownSymBInnerListCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
                ss fs vTys
                (fun s hs ℓ hl => hL ℓ (inner_containsLoan_any_true hs hl))
                (fun s hs σ hσ => hΓ σ (inner_containsPlainSym_any_true hs hσ))
                (fun s hs ℓ ho => hS ℓ (ho.elim
                  (fun h => by rw [inner_containsLoanShr_false] at h; cases h)
                  (fun h => Or.inr (inner_containsBorrowShrRes_any_true hs h))))
            · exact .rfl
        · exact .rfl
      | array _ es =>
        cases ovsStripPatternsCore τ <;> (try dsimp only) <;> try exact .rfl
        rename_i elemTy' _
        split
        · exact ownSymBInnerListCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
            ss es (List.replicate es.length elemTy')
            (fun s hs ℓ hl => hL ℓ (inner_containsLoan_any_true hs hl))
            (fun s hs σ hσ => hΓ σ (inner_containsPlainSym_any_true hs hσ))
            (fun s hs ℓ ho => hS ℓ (ho.elim
              (fun h => by rw [inner_containsLoanShr_false] at h; cases h)
              (fun h => Or.inr (inner_containsBorrowShrRes_any_true hs h))))
        · exact .rfl
      | slice _ es =>
        cases ovsStripPatternsCore τ <;> (try dsimp only) <;> try exact .rfl
        · rename_i elemTy' _
          split
          · exact ownSymBInnerListCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
              ss es (List.replicate es.length elemTy')
              (fun s hs ℓ hl => hL ℓ (inner_containsLoan_any_true hs hl))
              (fun s hs σ hσ => hΓ σ (inner_containsPlainSym_any_true hs hσ))
              (fun s hs ℓ ho => hS ℓ (ho.elim
                (fun h => by rw [inner_containsLoanShr_false] at h; cases h)
                (fun h => Or.inr (inner_containsBorrowShrRes_any_true hs h))))
          · exact .rfl
        · rename_i elemTy'
          split
          · exact ownSymBInnerListCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
              ss es (List.replicate es.length elemTy')
              (fun s hs ℓ hl => hL ℓ (inner_containsLoan_any_true hs hl))
              (fun s hs σ hσ => hΓ σ (inner_containsPlainSym_any_true hs hσ))
              (fun s hs ℓ ho => hS ℓ (ho.elim
                (fun h => by rw [inner_containsLoanShr_false] at h; cases h)
                (fun h => Or.inr (inner_containsBorrowShrRes_any_true hs h))))
          · exact .rfl
      | box inner =>
        cases ovsStripPatternsCore τ <;> (try dsimp only) <;> try exact .rfl
        rename_i innerTy
        cases hss : ss with
        | nil => exact .rfl
        | cons s ss' =>
          cases hss' : ss' with
          | nil =>
            have _hsz : sizeOf s < sizeOf ss := by subst hss' hss; simp_wf; omega
            have hs_mem : s ∈ ss := by subst hss' hss; exact .head _
            exact ownSymBInnerCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
              s inner innerTy
              (fun ℓ hl => hL ℓ (inner_containsLoan_any_true hs_mem hl))
              (fun σ hs => hΓ σ (inner_containsPlainSym_any_true hs_mem hs))
              (fun ℓ ho => hS ℓ (ho.elim
                (fun h => by rw [inner_containsLoanShr_false] at h; cases h)
                (fun h => Or.inr (inner_containsBorrowShrRes_any_true hs_mem h))))
          | cons _ _ => exact .rfl
      | borrowMut _ inner =>
        cases ovsStripPatternsCore τ <;> (try dsimp only) <;> try exact .rfl
        rename_i _ innerTy k
        cases k <;> (try dsimp only) <;> try exact .rfl
        cases hss : ss with
        | nil => exact .rfl
        | cons s ss' =>
          cases hss' : ss' with
          | nil =>
            have _hsz : sizeOf s < sizeOf ss := by subst hss' hss; simp_wf; omega
            have hs_mem : s ∈ ss := by subst hss' hss; exact .head _
            exact ownSymBInnerCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
              s inner innerTy
              (fun ℓ hl => hL ℓ (inner_containsLoan_any_true hs_mem hl))
              (fun σ hs => hΓ σ (inner_containsPlainSym_any_true hs_mem hs))
              (fun ℓ ho => hS ℓ (ho.elim
                (fun h => by rw [inner_containsLoanShr_false] at h; cases h)
                (fun h => Or.inr (inner_containsBorrowShrRes_any_true hs_mem h))))
          | cons _ _ => exact .rfl
      | _ => exact .rfl
  termination_by snap _ τ => (1, sizeOf snap, sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem ownSymBInnerListCore_congr_aux (env : HiTypeEnv T GF Eff pc)
      (L₁ L₂ : LLBC.Loan → LLBC.Loan) (Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc)
      (Γ_symB₁ Γ_symB₂ : SymBValEnv) (S₁ S₂ : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ s ∈ ss, ∀ ℓ, s.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        (∀ s ∈ ss, ∀ σ, s.containsPlainSym σ = true → Γ₁.get? σ = Γ₂.get? σ) →
        (∀ s ∈ ss, ∀ ℓ, (s.containsLoanShr ℓ = true ∨ s.containsBorrowShrRes ℓ = true) →
          S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) →
        ownSymBInnerListCore env L₁ Γ₁ Γ_symB₁ S₁ γt ss fs τs ⊣⊢@{IProp GF}
          ownSymBInnerListCore env L₂ Γ₂ Γ_symB₂ S₂ γt ss fs τs
    | [], [], [], _, _, _ => by rw [ownSymBInnerListCore.eq_def, ownSymBInnerListCore.eq_def]; exact .rfl
    | s :: ss, f :: fs, t :: ts, hL, hΓ, hS => by
      rw [ownSymBInnerListCore.eq_def, ownSymBInnerListCore.eq_def]
      have ih_hd := ownSymBInnerCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
        s f t (hL s (.head _)) (hΓ s (.head _)) (hS s (.head _))
      have ih_tl := ownSymBInnerListCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt
        ss fs ts (fun g hg => hL g (.tail _ hg)) (fun g hg => hΓ g (.tail _ hg)) (fun g hg => hS g (.tail _ hg))
      isplit <;> iintro ⟨H1, H2⟩ <;> isplitl [H1]
      · iapply ih_hd.mp; iexact H1
      · iapply ih_tl.mp; iexact H2
      · iapply ih_hd.mpr; iexact H1
      · iapply ih_tl.mpr; iexact H2
    | [], _ :: _, _, _, _, _ | [], [], _ :: _, _, _, _
    | _ :: _, [], _, _, _, _ | _ :: _, _ :: _, [], _, _, _ => by
      rw [ownSymBInnerListCore.eq_def, ownSymBInnerListCore.eq_def]; exact .rfl
  termination_by ss => (1, sizeOf ss, 0, 1)
  decreasing_by
    all_goals simp_wf
    all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)
end

/-- General context congruence for `ownValLoanFracCore` across `(L, Γ, Γ_symB, S, F)`. -/
theorem ownValLoanFracCore_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) (allowSymB : Bool) {F₁ F₂ : BorShrFracMap}
    {v_sym : SymVal} {τ : SymTy} {v_llbc : LLBCVal}
    (hL : ∀ ℓ, v_sym.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ σ, v_sym.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ σ, v_sym.containsSymB σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB₁.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
      (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
        Γ₁.get? σ' = Γ₂.get? σ') ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
          e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ ℓ, (v_sym.containsLoanShr ℓ = true ∨ v_sym.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ))
    (hF : ∀ p ℓ, F₁.get? p ℓ = F₂.get? p ℓ) :
    ownValLoanFracCore env L₁ Γ₁ Γ_symB₁ S₁ γt allowSymB F₁ v_sym τ v_llbc ⊣⊢@{IProp GF}
      ownValLoanFracCore env L₂ Γ₂ Γ_symB₂ S₂ γt allowSymB F₂ v_sym τ v_llbc :=
  ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt allowSymB
    F₁ F₂ v_sym τ v_llbc hL hΓ hΓ_symB hSymB_ext hS hF

/-- General context congruence for `OwnValLoanFrac` across `(L, Γ, Γ_symB, S, F)`. -/
theorem OwnValLoanFrac_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) {F₁ F₂ : BorShrFracMap}
    {v_sym : SymVal} {τ : SymTy} {v_llbc : LLBCVal}
    (hL : ∀ ℓ, v_sym.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ σ, v_sym.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ σ, v_sym.containsSymB σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB₁.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
      (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
        Γ₁.get? σ' = Γ₂.get? σ') ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
          e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ ℓ, (v_sym.containsLoanShr ℓ = true ∨ v_sym.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ))
    (hF : ∀ p ℓ, F₁.get? p ℓ = F₂.get? p ℓ) :
    OwnValLoanFrac env L₁ Γ₁ Γ_symB₁ S₁ γt F₁ v_sym τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L₂ Γ₂ Γ_symB₂ S₂ γt F₂ v_sym τ v_llbc := by
  unfold OwnValLoanFrac
  exact ownValLoanFracCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt true
    F₁ F₂ v_sym τ v_llbc hL hΓ hΓ_symB hSymB_ext hS hF

/-- Context congruence for `OwnSymBInner` across `(L, Γ, Γ_symB, S)`. -/
theorem OwnSymBInner_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy)
    (hL : ∀ ℓ, snap.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ σ, snap.containsPlainSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hS : ∀ ℓ, (snap.containsLoanShr ℓ = true ∨ snap.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) :
    OwnSymBInner env L₁ Γ₁ Γ_symB₁ S₁ γt snap v_sym τ ⊣⊢@{IProp GF}
      OwnSymBInner env L₂ Γ₂ Γ_symB₂ S₂ γt snap v_sym τ := by
  unfold OwnSymBInner
  exact ownSymBInnerCore_congr_aux env L₁ L₂ Γ₁ Γ₂ Γ_symB₁ Γ_symB₂ S₁ S₂ γt snap v_sym τ hL hΓ hS

theorem OwnValLoanFrac_symEnv_insert_fresh (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    {σ_new : SymId} (H_new : HiTyRel T GF Eff pc) (a_new : H_new.HiTy)
    (hfresh : v_sym.containsSym σ_new = false)
    (hfresh_symB : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB.get? σ = some e →
      e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false) :
    OwnValLoanFrac env L (Γ.insert σ_new H_new a_new) Γ_symB S γt F v_sym τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc := by
  refine OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun σ hσ => ?_) (fun _ _ => rfl)
    (fun σ e hs hg => ⟨fun _ _ => rfl, fun σ' hσ' => ?_, fun _ _ => rfl⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
  · have hne : σ ≠ σ_new := by intro heq; subst heq; rw [hfresh] at hσ; cases hσ
    exact SymValTypedEnv.get?_insert_ne Γ hne H_new a_new
  · have hne : σ' ≠ σ_new := by
      intro heq; subst heq
      have hfr := hfresh_symB σ e hs hg
      rcases hσ' with h1 | h2
      · rw [hfr.1] at h1; cases h1
      · rw [hfr.2] at h2; cases h2
    exact SymValTypedEnv.get?_insert_ne Γ hne H_new a_new

theorem OwnValLoanFrac_symBEnv_insert_fresh (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    {σ_new : SymId} (e_new : SymBValEntry)
    (hfresh : v_sym.containsSymB σ_new = false) :
    OwnValLoanFrac env L Γ (Γ_symB.insert σ_new e_new) S γt F v_sym τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc := by
  refine OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl) (fun σ hσ => ?_)
    (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hne : σ ≠ σ_new := by intro heq; subst heq; rw [hfresh] at hσ; cases hσ
  exact SymBValEnv.get?_insert_ne Γ_symB hne e_new

theorem OwnValLoanFrac_valToSymB (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (v : SymVal) (σ : SymId) (τ_b τ : SymTy)
    (v_llbc : LLBCVal) (hnoSymB : v.hasNoSymB = true) (hnoLoans : v.hasLoans = false)
    (hcanMove : v.canMove = true) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ (Γ_symB.insert σ ⟨v, τ, F, hnoSymB, hnoLoans, hcanMove, .none⟩) S γt F'
        (.symB σ τ_b) τ v_llbc := by
  iintro H
  let e : SymBValEntry := ⟨v, τ, F, hnoSymB, hnoLoans, hcanMove, .none⟩
  iapply (OwnValLoanFrac_symB_of_get?_none_iff env L Γ
    (Γ_symB.insert σ e) S γt F' σ τ_b τ v_llbc (SymBValEnv.get?_insert_self Γ_symB σ e) rfl).mpr
  iapply (OwnValLoanFrac_to_core_false env L Γ (Γ_symB.insert σ e) S γt F v τ v_llbc hnoSymB)
  iapply (OwnValLoanFrac_symBEnv_insert_fresh env L Γ Γ_symB S γt F v τ v_llbc
    e (containsSymB_false_of_hasNoSymB v hnoSymB σ)).mpr
  iexact H

theorem OwnValLoanFrac_shrLoanPin_insert_fresh (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    {ℓ_phys : LLBC.Loan} (H_new : HiTyRel T GF Eff pc) (a_new : H_new.HiTy)
    (w_new : H_new.ShrWit) (u_new : LLBCVal)
    (hfresh1 : ∀ ℓ, L ℓ = ℓ_phys → v_sym.containsLoanShr ℓ = false)
    (hfresh2 : ∀ ℓ, L ℓ = ℓ_phys → v_sym.containsBorrowShrRes ℓ = false)
    (hfresh_symB : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB.get? σ = some e →
      ∀ ℓ, L ℓ = ℓ_phys →
        e.valSym.containsBorrowShrRes ℓ = false ∧ e.inner.containsBorrowShrRes ℓ = false) :
    OwnValLoanFrac env L Γ Γ_symB (S.insert ℓ_phys H_new a_new w_new u_new) γt F v_sym τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc := by
  refine OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun σ e hs hg => ⟨fun _ _ => rfl, fun _ _ => rfl, fun ℓ hℓ => by
      have hne : L ℓ ≠ ℓ_phys := by
        intro heq
        rcases hℓ with h1 | h2 | h3 | h4
        · have h1' := containsLoanShr_imp_hasLoans h1
          rw [e.noLoans] at h1'; cases h1'
        · rw [(hfresh_symB σ e hs hg ℓ heq).1] at h2; cases h2
        · rw [inner_containsLoanShr_false ℓ e.inner] at h3; cases h3
        · rw [(hfresh_symB σ e hs hg ℓ heq).2] at h4; cases h4
      exact ShrLoanPin.get?_insert_ne S hne H_new a_new w_new u_new⟩)
    (fun ℓ hℓ => by
      have hne : L ℓ ≠ ℓ_phys := by
        intro heq
        rcases hℓ with h1 | h2
        · rw [hfresh1 ℓ heq] at h1; cases h1
        · rw [hfresh2 ℓ heq] at h2; cases h2
      exact ShrLoanPin.get?_insert_ne S hne H_new a_new w_new u_new)
    (fun _ _ => rfl)

theorem OwnValLoanFrac_shrLoanPin_insertEntry_fresh (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    {ℓ_phys : LLBC.Loan} (e_new : ShrLoanPinEntry T GF Eff pc)
    (hfresh1 : ∀ ℓ, L ℓ = ℓ_phys → v_sym.containsLoanShr ℓ = false)
    (hfresh2 : ∀ ℓ, L ℓ = ℓ_phys → v_sym.containsBorrowShrRes ℓ = false)
    (hfresh_symB : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB.get? σ = some e →
      ∀ ℓ, L ℓ = ℓ_phys →
        e.valSym.containsBorrowShrRes ℓ = false ∧ e.inner.containsBorrowShrRes ℓ = false) :
    OwnValLoanFrac env L Γ Γ_symB (S.insertEntry ℓ_phys e_new) γt F v_sym τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc := by
  refine OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun σ e hs hg => ⟨fun _ _ => rfl, fun _ _ => rfl, fun ℓ hℓ => by
      have hne : L ℓ ≠ ℓ_phys := by
        intro heq
        rcases hℓ with h1 | h2 | h3 | h4
        · have h1' := containsLoanShr_imp_hasLoans h1
          rw [e.noLoans] at h1'; cases h1'
        · rw [(hfresh_symB σ e hs hg ℓ heq).1] at h2; cases h2
        · rw [inner_containsLoanShr_false ℓ e.inner] at h3; cases h3
        · rw [(hfresh_symB σ e hs hg ℓ heq).2] at h4; cases h4
      exact ShrLoanPin.get?_insertEntry_ne S hne e_new⟩)
    (fun ℓ hℓ => by
      have hne : L ℓ ≠ ℓ_phys := by
        intro heq
        rcases hℓ with h1 | h2
        · rw [hfresh1 ℓ heq] at h1; cases h1
        · rw [hfresh2 ℓ heq] at h2; cases h2
      exact ShrLoanPin.get?_insertEntry_ne S hne e_new)
    (fun _ _ => rfl)

theorem OwnValLoanFrac_fracMap_ext (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) {F₁ F₂ : BorShrFracMap}
    (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hF : ∀ p ℓ, F₁.get? p ℓ = F₂.get? p ℓ) :
    OwnValLoanFrac env L Γ Γ_symB S γt F₁ v_sym τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F₂ v_sym τ v_llbc :=
  OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) (fun _ _ => rfl) hF

private theorem substLoan_slice_match_iff (ℓ_new ℓ_old : LLBC.Loan) (inner : SymVal) (N : Nat) :
    (match inner.substLoan ℓ_new ℓ_old with | .slice _ es => es.length = N | _ => True) ↔
    (match inner with | .slice _ es => es.length = N | _ => True) := by
  cases inner <;> simp [SymVal.substLoan]

mutual
  private theorem ownValLoanFracCore_substLoan_aux (env : HiTypeEnv T GF Eff pc)
      (L L' : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (ℓ_new ℓ_old : LLBC.Loan)
      (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ (allowSymB : Bool) (F F' : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        v_sym.containsLoan ℓ_new = false →
        (∀ σ e, v_sym.containsSymB σ = true → Γ_symB.get? σ = some e →
          e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) →
        (∀ p ℓ, ℓ ≠ ℓ_new → F'.get? p (if ℓ == ℓ_old then ℓ_new else ℓ) = F.get? p ℓ) →
        ownValLoanFracCore env L' Γ Γ_symB S γt allowSymB F' (v_sym.substLoan ℓ_new ℓ_old) τ v_llbc ⊣⊢@{IProp GF}
          ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F v_sym τ v_llbc
    | _, _, _, .bot _, _, _, _, _, _ => by
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _, _, _, .loanMut ℓ _, _, _, hfr, _, _ => by
      have hne : ℓ ≠ ℓ_new := by intro heq; subst heq; simp [SymVal.containsLoan] at hfr
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      rw [substLoan_loan_eq hL_new hL_ne hne]; exact .rfl
    | _, _, _, .ignored _, _, _, _, _, _ => by
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _, _, _, .sym σ _, τ, _, _, _, _ => by
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | allowSymB, _, _, .symB σ _, τ, v_llbc, _, hfrB, _ => by
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases allowSymB with
      | false => exact .rfl
      | true =>
        simp only [↓reduceDIte]
        cases hg : Γ_symB.get? σ with
        | none => exact .rfl
        | some e =>
          have hfrE := hfrB σ e (by simp [SymVal.containsSymB]) hg
          have hval := ownValLoanFracCore_congr_aux env L' L Γ Γ Γ_symB Γ_symB S S γt false
            e.fracMap e.fracMap e.valSym τ v_llbc
            (fun ℓ hl => hL_ne ℓ (fun heq => by subst heq; rw [hfrE.1] at hl; cases hl))
            (fun _ _ => rfl) (fun _ _ => rfl)
            (fun σ' _ hs' => by rw [containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs')
            (fun ℓ hl => by
              have hne : ℓ ≠ ℓ_new := fun heq => by
                subst heq
                rcases hl with h1 | h2
                · have := SymVal.containsLoan_of_containsLoanShr h1; rw [hfrE.1] at this; cases this
                · have := SymVal.containsLoan_of_containsBorrowShrRes h2; rw [hfrE.1] at this; cases this
              rw [hL_ne ℓ hne])
            (fun _ _ => rfl)
          have hin := ownSymBInnerCore_congr_aux env L' L Γ Γ Γ_symB Γ_symB S S γt
            e.inner e.valSym e.origTy
            (fun ℓ hl => hL_ne ℓ (fun heq => by subst heq; rw [hfrE.2] at hl; cases hl))
            (fun _ _ => rfl)
            (fun ℓ hl => by
              have hne : ℓ ≠ ℓ_new := fun heq => by
                subst heq
                rcases hl with h1 | h2
                · rw [inner_containsLoanShr_false _ e.inner] at h1; cases h1
                · have := SymBInnerSnap.containsLoan_of_containsBorrowShrRes h2
                  rw [hfrE.2] at this; cases this
              rw [hL_ne ℓ hne])
          exact BI.sep_congr hval hin
    | allowSymB, F, F', .loanShr ℓ snap, τ, v_llbc, hfr, hfrB, hF => by
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
      have hne : ℓ ≠ ℓ_new := hfr.1.symm
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      rw [substLoan_loan_eq hL_new hL_ne hne]
      have hfrB' : ∀ σ e, snap.containsSymB σ = true → Γ_symB.get? σ = some e →
          e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false :=
        fun σ e hs => hfrB σ e (by simp [SymVal.containsSymB, hs])
      have hF' : ∀ p ℓ', ℓ' ≠ ℓ_new →
          F'.atInner.get? p (if ℓ' == ℓ_old then ℓ_new else ℓ') = F.atInner.get? p ℓ' :=
        fun p ℓ' hne' => hF (0 :: p) ℓ' hne'
      cases S.get? (L ℓ) <;> dsimp only
      · have ih := fun u => ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
          hL_new hL_ne allowSymB F.atInner F'.atInner snap τ u hfr.2 hfrB' hF'
        isplit <;> iintro ⟨%u, %hu, Hs⟩ <;> iexists u <;> (isplitr; · { ipureintro; exact hu })
        · iapply (ih u).mp; iexact Hs
        · iapply (ih u).mpr; iexact Hs
      · rename_i e
        cases e.ownsSnap
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
            hL_new hL_ne allowSymB F.atInner F'.atInner snap τ e.valLlbc hfr.2 hfrB' hF'
          isplit <;> iintro ⟨%hv, Hs⟩ <;> (isplitr; · { ipureintro; exact hv })
          · iapply ih.mp; iexact Hs
          · iapply ih.mpr; iexact Hs
        · exact .rfl
    | allowSymB, F, F', .bool b, τ, v_llbc, hfr, hfrB, hF => by
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
          hL_new hL_ne allowSymB F F' (.bool b) base v_llbc hfr hfrB hF
        rw [SymVal.substLoan.eq_def] at ih; exact ih
      | scalar s => cases s <;> exact .rfl
      | _ => exact .rfl
    | allowSymB, F, F', .int it n, τ, v_llbc, hfr, hfrB, hF => by
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
          hL_new hL_ne allowSymB F F' (.int it n) base v_llbc hfr hfrB hF
        rw [SymVal.substLoan.eq_def] at ih; exact ih
      | scalar s => cases s <;> exact .rfl
      | _ => exact .rfl
    | allowSymB, F, F', .char c, τ, v_llbc, hfr, hfrB, hF => by
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
          hL_new hL_ne allowSymB F F' (.char c) base v_llbc hfr hfrB hF
        rw [SymVal.substLoan.eq_def] at ih; exact ih
      | scalar s => cases s <;> exact .rfl
      | _ => exact .rfl
    | allowSymB, F, F', .fnDef fp, τ, v_llbc, hfr, hfrB, hF => by
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
          hL_new hL_ne allowSymB F F' (.fnDef fp) base v_llbc hfr hfrB hF
        rw [SymVal.substLoan.eq_def] at ih; exact ih
      | _ => exact .rfl
    | allowSymB, F, F', .boxDerefPtr bp it, τ, v_llbc, hfr, hfrB, hF => by
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
          hL_new hL_ne allowSymB F F' (.boxDerefPtr bp it) base v_llbc hfr hfrB hF
        rw [SymVal.substLoan.eq_def] at ih; exact ih
      | _ => exact .rfl
    | allowSymB, F, F', .tuple fs, τ, v_llbc, hfr, hfrB, hF => by
      rw [substLoan_tuple, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
          hL_new hL_ne allowSymB F F' (.tuple fs) base v_llbc hfr hfrB hF
        rw [substLoan_tuple] at ih; exact ih
      | tuple τs =>
        cases v_llbc with
        | tuple vs =>
          dsimp only; simp only [List.length_map]; split
          · exact ownValLoanFracListCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
              hL_new hL_ne allowSymB F F' 0 fs τs vs
              (containsLoan_list_false (by simpa [SymVal.containsLoan] using hfr))
              (fun f hf σ e hs => hfrB σ e (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
              hF
          · exact .rfl
        | _ => exact .rfl
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          dsimp only
          cases structFieldSymTys? env.krate id rs ts cs trs with
          | none => exact .rfl
          | some fTys =>
            dsimp only; simp only [List.length_map]; split
            · exact ownValLoanFracListCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
                hL_new hL_ne allowSymB F F' 0 fs fTys vs
                (containsLoan_list_false (by simpa [SymVal.containsLoan] using hfr))
                (fun f hf σ e hs => hfrB σ e (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
                hF
            · exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | allowSymB, F, F', .variant tyId vid disc fs, τ, v_llbc, hfr, hfrB, hF => by
      rw [substLoan_variant, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
          hL_new hL_ne allowSymB F F' (.variant tyId vid disc fs) base v_llbc hfr hfrB hF
        rw [substLoan_variant] at ih; exact ih
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          dsimp only; split
          · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
            | none => exact .rfl
            | some vTys =>
              dsimp only; simp only [List.length_map]; split
              · exact ownValLoanFracListCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
                  hL_new hL_ne allowSymB F F' 0 fs vTys vs
                  (containsLoan_list_false (by simpa [SymVal.containsLoan] using hfr))
                  (fun f hf σ e hs => hfrB σ e (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
                  hF
              · exact .rfl
          · exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | allowSymB, F, F', .array elemTy es, τ, v_llbc, hfr, hfrB, hF => by
      rw [substLoan_array, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
          hL_new hL_ne allowSymB F F' (.array elemTy es) base v_llbc hfr hfrB hF
        rw [substLoan_array] at ih; exact ih
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          dsimp only; simp only [List.length_map]; split
          · exact ownValLoanFracListCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
              hL_new hL_ne allowSymB F F' 0 es (List.replicate es.length elemTy') vs
              (containsLoan_list_false (by simpa [SymVal.containsLoan] using hfr))
              (fun f hf σ e hs => hfrB σ e (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
              hF
          · exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | allowSymB, F, F', .slice elemTy es, τ, v_llbc, hfr, hfrB, hF => by
      rw [substLoan_slice, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
          hL_new hL_ne allowSymB F F' (.slice elemTy es) base v_llbc hfr hfrB hF
        rw [substLoan_slice] at ih; exact ih
      | slice elemTy' =>
        cases v_llbc with
        | slice vs =>
          dsimp only; simp only [List.length_map]; split
          · exact ownValLoanFracListCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
              hL_new hL_ne allowSymB F F' 0 es (List.replicate es.length elemTy') vs
              (containsLoan_list_false (by simpa [SymVal.containsLoan] using hfr))
              (fun f hf σ e hs => hfrB σ e (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
              hF
          · exact .rfl
        | _ => exact .rfl
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          dsimp only; simp only [List.length_map]; split
          · exact ownValLoanFracListCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
              hL_new hL_ne allowSymB F F' 0 es (List.replicate es.length elemTy') vs
              (containsLoan_list_false (by simpa [SymVal.containsLoan] using hfr))
              (fun f hf σ e hs => hfrB σ e (by simp only [SymVal.containsSymB]; exact containsSymB_any_true hf hs))
              hF
          · exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | allowSymB, F, F', .box inner, τ, v_llbc, hfr, hfrB, hF => by
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
          hL_new hL_ne allowSymB F F' (.box inner) base v_llbc hfr hfrB hF
        rw [SymVal.substLoan.eq_def] at ih; exact ih
      | box innerTy =>
        cases v_llbc with
        | box _ inner_v =>
          exact ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
            hL_new hL_ne allowSymB F.atInner F'.atInner inner innerTy inner_v
            (by simpa [SymVal.containsLoan] using hfr)
            (fun σ e hs => hfrB σ e (by simp [SymVal.containsSymB, hs]))
            (fun p ℓ' hne => hF (0 :: p) ℓ' hne)
        | _ => exact .rfl
      | _ => exact .rfl
    | allowSymB, F, F', .borrowMut ℓ inner, τ, v_llbc, hfr, hfrB, hF => by
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
      have hne : ℓ ≠ ℓ_new := hfr.1.symm
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
          hL_new hL_ne allowSymB F F' (.borrowMut ℓ inner) base v_llbc
          (by simp [SymVal.containsLoan, Ne.symm hne, hfr.2]) hfrB hF
        rw [SymVal.substLoan.eq_def] at ih; exact ih
      | ref _ innerTy k =>
        cases k with
        | Shared => exact .rfl
        | Mut =>
          rw [substLoan_loan_eq hL_new hL_ne hne]; dsimp only
          have hfrB' : ∀ σ e, inner.containsSymB σ = true → Γ_symB.get? σ = some e →
              e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false :=
            fun σ e hs => hfrB σ e (by simp [SymVal.containsSymB, hs])
          have hF' : ∀ p ℓ', ℓ' ≠ ℓ_new →
              F'.atInner.get? p (if ℓ' == ℓ_old then ℓ_new else ℓ') = F.atInner.get? p ℓ' :=
            fun p ℓ' hne' => hF (0 :: p) ℓ' hne'
          split
          · cases env.resolveSem? innerTy with
            | none => exact .rfl
            | some I =>
              have ih := fun v_in => ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
                hL_new hL_ne allowSymB F.atInner F'.atInner inner innerTy v_in hfr.2 hfrB' hF'
              isplit <;> iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hrec⟩ <;>
                iexists ℓ_w, p', v_in <;>
                (isplitr; · { ipureintro; exact hv }) <;> (isplitr; · iexact Ha)
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %hmeta, %hw, %hal, %hlen, %harrTy⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off
                    isplitr; · iexact Ht
                    isplitr; · iexact Hpm
                    ipureintro; exact ⟨hmeta, hw, hal, (substLoan_slice_match_iff ℓ_new ℓ_old inner N).mp hlen, harrTy⟩
                isplitl [Hpl]; · iexact Hpl
                iapply (ih v_in).mp; iexact Hrec
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %hmeta, %hw, %hal, %hlen, %harrTy⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off
                    isplitr; · iexact Ht
                    isplitr; · iexact Hpm
                    ipureintro; exact ⟨hmeta, hw, hal, (substLoan_slice_match_iff ℓ_new ℓ_old inner N).mpr hlen, harrTy⟩
                isplitl [Hpl]; · iexact Hpl
                iapply (ih v_in).mpr; iexact Hrec
          · cases v_llbc with
            | borrowMut ℓ' v_in =>
              have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
                hL_new hL_ne allowSymB F.atInner F'.atInner inner innerTy v_in hfr.2 hfrB' hF'
              isplit <;> iintro ⟨%heq, Hrec⟩ <;> (isplitr; · { ipureintro; exact heq })
              · iapply ih.mp; iexact Hrec
              · iapply ih.mpr; iexact Hrec
            | borrowRes ℓ_r =>
              cases allowSymB with
              | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceDIte]; exact .rfl
              | false =>
                simp only [Bool.not_false, ↓reduceDIte]
                cases env.resolveSem? innerTy with
                | none => exact .rfl
                | some I =>
                  have ih := fun v_in => ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
                    hL_new hL_ne false F.atInner F'.atInner inner innerTy v_in hfr.2 hfrB' hF'
                  isplit <;> iintro ⟨%p', %v_in, %heq, #Ha, Hpl, Hrec⟩ <;>
                    iexists p', v_in <;>
                    (isplitr; · { ipureintro; exact heq }) <;> (isplitr; · iexact Ha) <;>
                    (isplitl [Hpl]; · iexact Hpl)
                  · iapply (ih v_in).mp; iexact Hrec
                  · iapply (ih v_in).mpr; iexact Hrec
            | _ => exact .rfl
      | _ => exact .rfl
    | allowSymB, F, F', .borrowShr ℓ tb, τ, v_llbc, hfr, hfrB, hF => by
      have hne : ℓ ≠ ℓ_new := by intro heq; subst heq; simp [SymVal.containsLoan] at hfr
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
          hL_new hL_ne allowSymB F F' (.borrowShr ℓ tb) base v_llbc hfr hfrB hF
        rw [SymVal.substLoan.eq_def] at ih; exact ih
      | ref _ _ k =>
        cases k with
        | Mut => exact .rfl
        | Shared => rw [substLoan_loan_eq hL_new hL_ne hne, hF [] ℓ hne]; exact .rfl
      | _ => exact .rfl
    | allowSymB, F, F', .borrowRes ℓ tb, τ, v_llbc, hfr, hfrB, hF => by
      have hne : ℓ ≠ ℓ_new := by intro heq; subst heq; simp [SymVal.containsLoan] at hfr
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
          hL_new hL_ne allowSymB F F' (.borrowRes ℓ tb) base v_llbc hfr hfrB hF
        rw [SymVal.substLoan.eq_def] at ih; exact ih
      | ref _ _ k =>
        cases k with
        | Shared => exact .rfl
        | Mut => rw [substLoan_loan_eq hL_new hL_ne hne, hF [] ℓ hne]; exact .rfl
      | _ => exact .rfl
    | allowSymB, F, F', .borrowFake tb, τ, v_llbc, hfr, hfrB, hF => by
      rw [SymVal.substLoan.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
          hL_new hL_ne allowSymB F F' (.borrowFake tb) base v_llbc hfr hfrB hF
        rw [SymVal.substLoan.eq_def] at ih; exact ih
      | _ => exact .rfl
  termination_by allowSymB _ _ v_sym τ _ => (if allowSymB then 2 else 0, sizeOf v_sym, sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem ownValLoanFracListCore_substLoan_aux (env : HiTypeEnv T GF Eff pc)
      (L L' : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (ℓ_new ℓ_old : LLBC.Loan)
      (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ (allowSymB : Bool) (F F' : BorShrFracMap) (k : Nat)
        (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.containsLoan ℓ_new = false) →
        (∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e →
          e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) →
        (∀ p ℓ, ℓ ≠ ℓ_new → F'.get? p (if ℓ == ℓ_old then ℓ_new else ℓ) = F.get? p ℓ) →
        ownValLoanFracListCore env L' Γ Γ_symB S γt allowSymB F' k
            (fs.map (SymVal.substLoan ℓ_new ℓ_old)) τs vs ⊣⊢@{IProp GF}
          ownValLoanFracListCore env L Γ Γ_symB S γt allowSymB F k fs τs vs
    | _, _, _, _, [], [], [], _, _, _ => by
      rw [List.map_nil, ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
    | allowSymB, F, F', k, f :: fs, t :: ts, v :: vs, hfr, hfrB, hF => by
      rw [List.map_cons, ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
      have ih_hd := ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
        hL_new hL_ne allowSymB (F.atIdx k) (F'.atIdx k) f t v (hfr f (.head _)) (hfrB f (.head _))
        (fun p ℓ hne => hF (k :: p) ℓ hne)
      have ih_tl := ownValLoanFracListCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old
        hL_new hL_ne allowSymB F F' (k + 1) fs ts vs
        (fun g hg => hfr g (.tail _ hg)) (fun g hg => hfrB g (.tail _ hg)) hF
      isplit <;> iintro ⟨H1, H2⟩ <;> isplitl [H1]
      · iapply ih_hd.mp; iexact H1
      · iapply ih_tl.mp; iexact H2
      · iapply ih_hd.mpr; iexact H1
      · iapply ih_tl.mpr; iexact H2
    | _, _, _, _, [], _ :: _, _, _, _, _ | _, _, _, _, [], [], _ :: _, _, _, _
    | _, _, _, _, _ :: _, [], _, _, _, _ | _, _, _, _, _ :: _, _ :: _, [], _, _, _ => by
      simp only [List.map_nil, List.map_cons]
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
  termination_by allowSymB _ _ _ fs τs _ => (if allowSymB then 2 else 0, sizeOf fs, sizeOf τs, 1)
  decreasing_by
    all_goals simp_wf
    all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)
end

/-- 0-step symbolic loan renaming (`SymVal.substLoan ℓ_new ℓ_old`) preserves `ownValLoanFracCore`
    when `L' ℓ_new = L ℓ_old`, `L'` agrees with `L` off `ℓ_new`, and `F'` renames `ℓ_old ↦ ℓ_new`. -/
theorem ownValLoanFracCore_substLoan (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (allowSymB : Bool) {F F' : BorShrFracMap} (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old)
    (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : v_sym.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false)
    (hF : ∀ p ℓ, ℓ ≠ ℓ_new → F'.get? p (if ℓ == ℓ_old then ℓ_new else ℓ) = F.get? p ℓ) :
    ownValLoanFracCore env L' Γ Γ_symB S γt allowSymB F' (v_sym.substLoan ℓ_new ℓ_old) τ v_llbc ⊣⊢@{IProp GF}
      ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F v_sym τ v_llbc :=
  ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
    allowSymB F F' v_sym τ v_llbc hfresh hfresh_symB hF

/-- 0-step symbolic loan renaming (`SymVal.substLoan ℓ_new ℓ_old`) preserves `OwnValLoanFrac`
    when `L' ℓ_new = L ℓ_old`, `L'` agrees with `L` off `ℓ_new`, and `F'` renames `ℓ_old ↦ ℓ_new`. -/
theorem OwnValLoanFrac_substLoan (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {F F' : BorShrFracMap} (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old)
    (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : v_sym.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false)
    (hF : ∀ p ℓ, ℓ ≠ ℓ_new → F'.get? p (if ℓ == ℓ_old then ℓ_new else ℓ) = F.get? p ℓ) :
    OwnValLoanFrac env L' Γ Γ_symB S γt F' (v_sym.substLoan ℓ_new ℓ_old) τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc := by
  unfold OwnValLoanFrac
  exact ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
    true F F' v_sym τ v_llbc hfresh hfresh_symB hF

theorem OwnValLoanFrac_substLoan_rename (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old)
    (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : v_sym.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) :
    OwnValLoanFrac env L' Γ Γ_symB S γt (F.renameLoan ℓ_new ℓ_old)
        (v_sym.substLoan ℓ_new ℓ_old) τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc :=
  OwnValLoanFrac_substLoan env Γ Γ_symB S γt (F := F) (F' := F.renameLoan ℓ_new ℓ_old)
    v_sym τ v_llbc ℓ_new ℓ_old hL_new hL_ne hfresh hfresh_symB fun p ℓ hne => by
      by_cases h : ℓ = ℓ_old
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne hne]

mutual
  /-- 0-step loan renaming (`substLoan ℓ_new ℓ_old`) preserves `OwnSymBInner`. -/
  theorem OwnSymBInner_substLoan (env : HiTypeEnv T GF Eff pc)
      {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (ℓ_new ℓ_old : LLBC.Loan)
      (hL_new : L' ℓ_new = L ℓ_old)
      (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        snap.containsLoan ℓ_new = false →
        OwnSymBInner env L' Γ Γ_symB S γt
            (snap.substLoan ℓ_new ℓ_old) (v_sym.substLoan ℓ_new ℓ_old) τ ⊣⊢@{IProp GF}
          OwnSymBInner env L Γ Γ_symB S γt snap v_sym τ
    | .none, _, τ, _ => by
      simp only [SymBInnerSnap.substLoan_none]
      exact (OwnSymBInner_none_iff env L' Γ Γ_symB S γt _ τ).trans
        (OwnSymBInner_none_iff env L Γ Γ_symB S γt _ τ).symm
    | .shr v_in F_in sub hns hnl hcm, v_sym, τ, hfr => by
      rw [SymBInnerSnap.containsLoan.eq_def] at hfr
      simp only [Bool.or_eq_false_iff] at hfr
      rw [SymBInnerSnap.substLoan.eq_def]
      unfold OwnSymBInner
      rw [ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]; dsimp only
      cases ovsStripPatternsCore τ with
      | ref _ innerTy k =>
        cases k with
        | Mut => exact .rfl
        | Shared =>
          have ih_val := fun u => ownValLoanFracCore_substLoan_aux env L L' Γ Γ_symB S γt
            ℓ_new ℓ_old hL_new hL_ne false F_in (F_in.renameLoan ℓ_new ℓ_old) v_in innerTy u
            hfr.1
            (fun σ _ hs => by rw [containsSymB_false_of_hasNoSymB v_in hns σ] at hs; cases hs)
            (fun p ℓ hne => by
              by_cases h : ℓ = ℓ_old
              · subst h; simp
              · simp [beq_false_of_ne h, beq_false_of_ne hne])
          have ih_sub := OwnSymBInner_substLoan env Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
            sub v_in innerTy hfr.2
          unfold OwnSymBInner at ih_sub
          isplit <;> iintro ⟨%u, Hv, Hsub⟩ <;> iexists u
          · isplitl [Hv]
            · iapply (ih_val u).mp; iexact Hv
            · iapply ih_sub.mp; iexact Hsub
          · isplitl [Hv]
            · iapply (ih_val u).mpr; iexact Hv
            · iapply ih_sub.mpr; iexact Hsub
      | _ => exact .rfl
    | .fields ss, v_sym, τ, hfr => by
      rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
      have hmap_eq : (ss.attach.map fun ⟨f, hf⟩ =>
          have : sizeOf f < sizeOf ss := list_mem_sizeOf_lt hf
          f.substLoan ℓ_new ℓ_old) = ss.map (SymBInnerSnap.substLoan ℓ_new ℓ_old) :=
        SymBInnerSnap.map_attach_substLoan ℓ_new ℓ_old ss
      rw [hmap_eq]; clear hmap_eq
      unfold OwnSymBInner
      cases v_sym with
      | tuple fs =>
        rw [substLoan_tuple, ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]; dsimp only
        cases ovsStripPatternsCore τ <;> (try dsimp only) <;> try exact .rfl
        · rename_i τs
          simp only [List.length_map]; split
          · have ih := OwnSymBInnerList_substLoan env Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
              ss fs τs (inner_containsLoan_list_false hfr)
            unfold OwnSymBInnerList at ih; exact ih
          · exact .rfl
        · rename_i id rs ts cs trs
          cases structFieldSymTys? env.krate id rs ts cs trs with
          | none => exact .rfl
          | some fTys =>
            simp only [List.length_map]; split
            · have ih := OwnSymBInnerList_substLoan env Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
                ss fs fTys (inner_containsLoan_list_false hfr)
              unfold OwnSymBInnerList at ih; exact ih
            · exact .rfl
      | variant tyId vid disc fs =>
        rw [substLoan_variant, ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]; dsimp only
        cases ovsStripPatternsCore τ <;> (try dsimp only) <;> try exact .rfl
        rename_i tyId' rs ts cs trs
        split
        · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
          | none => exact .rfl
          | some vTys =>
            simp only [List.length_map]; split
            · have ih := OwnSymBInnerList_substLoan env Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
                ss fs vTys (inner_containsLoan_list_false hfr)
              unfold OwnSymBInnerList at ih; exact ih
            · exact .rfl
        · exact .rfl
      | array _ es =>
        rw [substLoan_array, ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]; dsimp only
        cases ovsStripPatternsCore τ <;> (try dsimp only) <;> try exact .rfl
        rename_i elemTy' _
        simp only [List.length_map]; split
        · have ih := OwnSymBInnerList_substLoan env Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
            ss es (List.replicate es.length elemTy') (inner_containsLoan_list_false hfr)
          unfold OwnSymBInnerList at ih; exact ih
        · exact .rfl
      | slice _ es =>
        rw [substLoan_slice, ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]; dsimp only
        cases ovsStripPatternsCore τ <;> (try dsimp only) <;> try exact .rfl
        · rename_i elemTy' _
          simp only [List.length_map]; split
          · have ih := OwnSymBInnerList_substLoan env Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
              ss es (List.replicate es.length elemTy') (inner_containsLoan_list_false hfr)
            unfold OwnSymBInnerList at ih; exact ih
          · exact .rfl
        · rename_i elemTy'
          simp only [List.length_map]; split
          · have ih := OwnSymBInnerList_substLoan env Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
              ss es (List.replicate es.length elemTy') (inner_containsLoan_list_false hfr)
            unfold OwnSymBInnerList at ih; exact ih
          · exact .rfl
      | box inner =>
        rw [SymVal.substLoan.eq_def, ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]; dsimp only
        cases ovsStripPatternsCore τ <;> (try dsimp only) <;> try exact .rfl
        rename_i innerTy
        cases hss : ss with
        | nil => simp only [List.map_nil]; exact .rfl
        | cons s ss' =>
          cases hss' : ss' with
          | nil =>
            have _hsz : sizeOf s < sizeOf ss := by subst hss' hss; simp_wf; omega
            have hs_mem : s ∈ ss := by subst hss' hss; exact .head _
            simp only [List.map_cons, List.map_nil]
            have ih := OwnSymBInner_substLoan env Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
              s inner innerTy (inner_containsLoan_list_false hfr s hs_mem)
            unfold OwnSymBInner at ih; exact ih
          | cons _ _ => simp only [List.map_cons]; exact .rfl
      | borrowMut _ inner =>
        rw [SymVal.substLoan.eq_def, ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]; dsimp only
        cases ovsStripPatternsCore τ <;> (try dsimp only) <;> try exact .rfl
        rename_i _ innerTy k
        cases k <;> (try dsimp only) <;> try exact .rfl
        cases hss : ss with
        | nil => simp only [List.map_nil]; exact .rfl
        | cons s ss' =>
          cases hss' : ss' with
          | nil =>
            have _hsz : sizeOf s < sizeOf ss := by subst hss' hss; simp_wf; omega
            have hs_mem : s ∈ ss := by subst hss' hss; exact .head _
            simp only [List.map_cons, List.map_nil]
            have ih := OwnSymBInner_substLoan env Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
              s inner innerTy (inner_containsLoan_list_false hfr s hs_mem)
            unfold OwnSymBInner at ih; exact ih
          | cons _ _ => simp only [List.map_cons]; exact .rfl
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
      | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
        rw [SymVal.substLoan.eq_def]; dsimp only
        try split
        all_goals
          rw [ownSymBInnerCore.eq_def, ownSymBInnerCore.eq_def]; dsimp only
          exact .rfl
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; omega)

  theorem OwnSymBInnerList_substLoan (env : HiTypeEnv T GF Eff pc)
      {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (ℓ_new ℓ_old : LLBC.Loan)
      (hL_new : L' ℓ_new = L ℓ_old)
      (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ s ∈ ss, s.containsLoan ℓ_new = false) →
        OwnSymBInnerList env L' Γ Γ_symB S γt
            (ss.map (SymBInnerSnap.substLoan ℓ_new ℓ_old))
            (fs.map (SymVal.substLoan ℓ_new ℓ_old)) τs ⊣⊢@{IProp GF}
          OwnSymBInnerList env L Γ Γ_symB S γt ss fs τs
    | [], [], [], _ => by
      simp only [List.map_nil]
      exact (OwnSymBInnerList_nil_iff env L' Γ Γ_symB S γt).trans
        (OwnSymBInnerList_nil_iff env L Γ Γ_symB S γt).symm
    | s :: ss, f :: fs, t :: ts, hfr => by
      simp only [List.map_cons]
      have ih_hd := OwnSymBInner_substLoan env Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
        s f t (hfr s (.head _))
      have ih_tl := OwnSymBInnerList_substLoan env Γ Γ_symB S γt ℓ_new ℓ_old hL_new hL_ne
        ss fs ts (fun g hg => hfr g (.tail _ hg))
      refine (OwnSymBInnerList_cons_iff env L' Γ Γ_symB S γt _ _ _ _ _ _).trans ?_
      refine BI.BiEntails.trans (BI.sep_congr ih_hd ih_tl) ?_
      exact (OwnSymBInnerList_cons_iff env L Γ Γ_symB S γt s ss f fs t ts).symm
    | [], _ :: _, _, _ | [], [], _ :: _, _
    | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by
      simp only [List.map_nil, List.map_cons]
      unfold OwnSymBInnerList
      rw [ownSymBInnerListCore.eq_def, ownSymBInnerListCore.eq_def]; exact .rfl
  termination_by ss => (sizeOf ss, 1)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; omega)
end

/-! ### 4.2 Duplication Laws (`OwnValLoanFrac_copy_dup`, `_sym_dup`, `_borrowShr_dup`) -/

theorem OwnValLoanFrac_sym_dup (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (σ : SymId) (τ_b τ : SymTy) (v_llbc : LLBCVal)
    {H_τ : HiTyRel T GF Eff pc} [hc : HiCopy H_τ] (hres : env.resolve? τ = some H_τ) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.sym σ τ_b) τ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F.half (.sym σ τ_b) τ v_llbc ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.half (.sym σ τ_b) τ v_llbc := by
  haveI : ∀ a v, Persistent (PROP := IProp GF) (iprop(⌜Γ.Binds σ H_τ a⌝ ∗ H_τ.ownRel γt a v)) := by
    intro a v; haveI := hc.ownRel_persistent γt a v; infer_instance
  iintro H
  icases (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F σ τ_b τ v_llbc hres).mp $$ H with
    ⟨%a, #hb, #Hown⟩
  isplitl [] <;> iapply (OwnValLoanFrac_sym_of_resolve_iff env L Γ Γ_symB S γt F.half σ τ_b τ v_llbc hres).mpr
  · iexists a; isplitr; · iexact hb
    iexact Hown
  · iexists a; isplitr; · iexact hb
    iexact Hown

theorem OwnValLoanFrac_borrowShr_dup (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F.half (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.half (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc := by
  cases hs : S.get? (L ℓ) with
  | none =>
    unfold OwnValLoanFrac
    conv => lhs; rw [ownValLoanFracCore.eq_def]
    simp only [hs]
    iintro %hf; cases hf
  | some e =>
    iintro H
    icases (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hs).mp $$ H with
      ⟨%ℓ_w, %q, %⟨hv, hq⟩, Hdisj, Htok⟩
    icases (e.tokOf_half γt q (L ℓ)).mp $$ Htok with ⟨H1, H2⟩
    have hq_half : F.half.get? [] ℓ = some q.half := by simp [BorShrFracMap.half, hq]
    icases Hdisj with ⟨%heq | ⟨%hu, %p_thin, %p_wide, %N, #Ha1, #Ha2, %hpw⟩⟩
    · isplitl [H1] <;>
        iapply (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F.half ℓ ty_b ρ innerTy v_llbc hs).mpr
      · iexists ℓ_w, q.half; isplitr; · { ipureintro; exact ⟨hv, hq_half⟩ }
        isplitr; · { ileft; ipureintro; exact heq }
        iexact H1
      · iexists ℓ_w, q.half; isplitr; · { ipureintro; exact ⟨hv, hq_half⟩ }
        isplitr; · { ileft; ipureintro; exact heq }
        iexact H2
    · isplitl [H1] <;>
        iapply (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F.half ℓ ty_b ρ innerTy v_llbc hs).mpr
      · iexists ℓ_w, q.half; isplitr; · { ipureintro; exact ⟨hv, hq_half⟩ }
        isplitr
        · iright; isplitr
          · ipureintro; exact hu
          · iexists p_thin, p_wide, N
            isplitr; · iexact Ha1
            isplitr; · iexact Ha2
            ipureintro; exact hpw
        iexact H1
      · iexists ℓ_w, q.half; isplitr; · { ipureintro; exact ⟨hv, hq_half⟩ }
        isplitr
        · iright; isplitr
          · ipureintro; exact hu
          · iexists p_thin, p_wide, N
            isplitr; · iexact Ha1
            isplitr; · iexact Ha2
            ipureintro; exact hpw
        iexact H2

mutual
  /-- Inductive copyability witness for symbolic values under `env`, covering primitives,
      `boxDerefPtr`, `[HiCopy]` symbolic variables, shared borrows `&T` (halving `F`),
      fake borrows, and copyable tuples/structs/enums/arrays. -/
  inductive SymValCopyable (env : HiTypeEnv T GF Eff pc) : SymTy → SymVal → Prop where
    | bot (τ_b τ : SymTy) : SymValCopyable env τ (.bot τ_b)
    | ignored (τ_b τ : SymTy) : SymValCopyable env τ (.ignored τ_b)
    | bool (b : Bool) : SymValCopyable env (.scalar .Bool) (.bool b)
    | int (it it' : IntegerTy) (n : Int) : SymValCopyable env (.scalar (.Integer it')) (.int it n)
    | char (c : Char) : SymValCopyable env (.scalar .Char) (.char c)
    | fnDef (fp fp' : FnPtr) (rs : List RegionVar) :
      SymValCopyable env (.fnDef fp' rs) (.fnDef fp)
    | boxDerefPtr (p_box : SymPlace) (innerTy innerTy' : SymTy) (k : RefKind) :
      SymValCopyable env (.rawPtr innerTy' k) (.boxDerefPtr p_box innerTy)
    | sym (σ : SymId) (τ_b τ : SymTy) (H_τ : HiTyRel T GF Eff pc) (hc : HiCopy H_τ := by infer_instance) :
      env.resolve? τ = some H_τ → SymValCopyable env τ (.sym σ τ_b)
    | borrowShr (ℓ : LLBC.Loan) (ty_b : SymTy) (ρ : RegionVar) (innerTy : SymTy) :
      SymValCopyable env (.ref ρ innerTy .Shared) (.borrowShr ℓ ty_b)
    | borrowFake (ty_b : SymTy) (ρ : RegionVar) (innerTy : SymTy) (k : RefKind) :
      SymValCopyable env (.ref ρ innerTy k) (.borrowFake ty_b)
    | pattern (v_sym : SymVal) (base : SymTy) (pat : TypePattern) :
      (∀ t ℓ σ snap, v_sym ≠ .bot t ∧ v_sym ≠ .loanMut ℓ t ∧ v_sym ≠ .ignored t ∧
        v_sym ≠ .sym σ t ∧ v_sym ≠ .symB σ t ∧ v_sym ≠ .loanShr ℓ snap) →
      SymValCopyable env base v_sym →
      SymValCopyable env (.pattern base pat) v_sym
    | tuple (fs : List SymVal) (τs : List SymTy) :
      SymValCopyableList env τs fs →
      SymValCopyable env (.tuple τs) (.tuple fs)
    | struct (fs : List SymVal) (id : TypeDeclId) (rs : List RegionVar)
      (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) (fTys : List SymTy) :
      structFieldSymTys? env.krate id rs ts cs trs = some fTys →
      SymValCopyableList env fTys fs →
      SymValCopyable env (.adt id rs ts cs trs) (.tuple fs)
    | variant (tyId : TypeDeclId) (vid : VariantId) (disc : Int) (fs : List SymVal)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (vTys : List SymTy) :
      enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs = some vTys →
      SymValCopyableList env vTys fs →
      SymValCopyable env (.adt tyId rs ts cs trs) (.variant tyId vid disc fs)
    | array (elemTy elemTy' : SymTy) (es : List SymVal) (len : Nat) :
      SymValCopyableList env (List.replicate es.length elemTy') es →
      SymValCopyable env (.array elemTy' len) (.array elemTy es)

  inductive SymValCopyableList (env : HiTypeEnv T GF Eff pc) : List SymTy → List SymVal → Prop where
    | nil : SymValCopyableList env [] []
    | cons (t : SymTy) (ts : List SymTy) (f : SymVal) (fs : List SymVal) :
      SymValCopyable env t f →
      SymValCopyableList env ts fs →
      SymValCopyableList env (t :: ts) (f :: fs)
end

private theorem false_dup {GF : BundledGFunctors} {P : IProp GF} :
    (iprop(⌜False⌝) : IProp GF) ⊢@{IProp GF} P ∗ P := by
  iintro %hf; cases hf

private theorem pure_dup_gen {GF : BundledGFunctors} {φ : Prop} :
    (iprop(⌜φ⌝) : IProp GF) ⊢@{IProp GF} ⌜φ⌝ ∗ ⌜φ⌝ := by
  iintro %h; isplitr <;> ipureintro <;> exact h

private theorem emp_dup_gen {GF : BundledGFunctors} :
    (iprop(emp) : IProp GF) ⊢@{IProp GF} emp ∗ emp := by
  iintro _; isplitl [] <;> itrivial

private theorem ownValLoanFrac_false_to_half {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {F : BorShrFracMap} {v_sym : SymVal} {τ : SymTy} {v_llbc : LLBCVal}
    (hf : ownValLoanFracCore env L Γ Γ_symB S γt true F v_sym τ v_llbc = iprop(⌜False⌝)) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F.half v_sym τ v_llbc ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.half v_sym τ v_llbc := by
  unfold OwnValLoanFrac; rw [hf]; exact false_dup

mutual
  /-- Duplicate `OwnValLoanFrac` for any `SymValCopyable` value, halving shared borrow
      fractions `F ↦ F.half + F.half`. -/
  theorem OwnValLoanFrac_copy_dup {env : HiTypeEnv T GF Eff pc} :
      ∀ {τ : SymTy} {v_sym : SymVal},
        SymValCopyable env τ v_sym →
        ∀ (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
          (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
          (γt : LLBCThreadId) (F : BorShrFracMap) (v_llbc : LLBCVal),
        OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
          OwnValLoanFrac env L Γ Γ_symB S γt F.half v_sym τ v_llbc ∗
            OwnValLoanFrac env L Γ Γ_symB S γt F.half v_sym τ v_llbc
    | _, _, .bot τ_b τ, L, Γ, Γ_symB, S, γt, F, v_llbc =>
      OwnValLoanFrac_bot_dup env L Γ Γ_symB S γt F τ_b τ v_llbc
    | _, _, .ignored τ_b τ, L, Γ, Γ_symB, S, γt, F, v_llbc =>
      (OwnValLoanFrac_ignored_iff env L Γ Γ_symB S γt F τ_b τ v_llbc).1.trans <|
        emp_dup_gen.trans <| BI.sep_mono
          (OwnValLoanFrac_ignored_iff env L Γ Γ_symB S γt F.half τ_b τ v_llbc).2
          (OwnValLoanFrac_ignored_iff env L Γ Γ_symB S γt F.half τ_b τ v_llbc).2
    | _, _, .bool b, L, Γ, Γ_symB, S, γt, F, v_llbc =>
      (OwnValLoanFrac_bool_iff env L Γ Γ_symB S γt F b v_llbc).1.trans <|
        pure_dup_gen.trans <| BI.sep_mono
          (OwnValLoanFrac_bool_iff env L Γ Γ_symB S γt F.half b v_llbc).2
          (OwnValLoanFrac_bool_iff env L Γ Γ_symB S γt F.half b v_llbc).2
    | _, _, .int it it' n, L, Γ, Γ_symB, S, γt, F, v_llbc =>
      (OwnValLoanFrac_int_iff env L Γ Γ_symB S γt F it it' n v_llbc).1.trans <|
        pure_dup_gen.trans <| BI.sep_mono
          (OwnValLoanFrac_int_iff env L Γ Γ_symB S γt F.half it it' n v_llbc).2
          (OwnValLoanFrac_int_iff env L Γ Γ_symB S γt F.half it it' n v_llbc).2
    | _, _, .char c, L, Γ, Γ_symB, S, γt, F, v_llbc =>
      (OwnValLoanFrac_char_iff env L Γ Γ_symB S γt F c v_llbc).1.trans <|
        pure_dup_gen.trans <| BI.sep_mono
          (OwnValLoanFrac_char_iff env L Γ Γ_symB S γt F.half c v_llbc).2
          (OwnValLoanFrac_char_iff env L Γ Γ_symB S γt F.half c v_llbc).2
    | _, _, .fnDef fp fp' rs, L, Γ, Γ_symB, S, γt, F, v_llbc =>
      (OwnValLoanFrac_fnDef_iff env L Γ Γ_symB S γt F fp fp' rs v_llbc).1.trans <|
        pure_dup_gen.trans <| BI.sep_mono
          (OwnValLoanFrac_fnDef_iff env L Γ Γ_symB S γt F.half fp fp' rs v_llbc).2
          (OwnValLoanFrac_fnDef_iff env L Γ Γ_symB S γt F.half fp fp' rs v_llbc).2
    | _, _, .boxDerefPtr p_box innerTy innerTy' k, L, Γ, Γ_symB, S, γt, F, v_llbc => by
      refine (OwnValLoanFrac_boxDerefPtr_iff env L Γ Γ_symB S γt F p_box innerTy innerTy' k v_llbc).1.trans ?_
      iintro ⟨%p_heap, %hp⟩
      isplitl [] <;>
        iapply (OwnValLoanFrac_boxDerefPtr_iff env L Γ Γ_symB S γt F.half p_box innerTy innerTy' k v_llbc).mpr <;>
        (iexists p_heap; ipureintro; exact hp)
    | _, _, .sym σ τ_b τ H_τ hc hres, L, Γ, Γ_symB, S, γt, F, v_llbc =>
      haveI := hc
      OwnValLoanFrac_sym_dup env L Γ Γ_symB S γt F σ τ_b τ v_llbc hres
    | _, _, .borrowShr ℓ ty_b ρ innerTy, L, Γ, Γ_symB, S, γt, F, v_llbc =>
      OwnValLoanFrac_borrowShr_dup env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc
    | _, _, .borrowFake ty_b ρ innerTy k, L, Γ, Γ_symB, S, γt, F, v_llbc => by
      refine (OwnValLoanFrac_borrowFake_iff env L Γ Γ_symB S γt F ty_b ρ innerTy k v_llbc).1.trans ?_
      iintro ⟨%ℓ_f, %p_f, %hv, #Haddr⟩
      isplitl [] <;>
        iapply (OwnValLoanFrac_borrowFake_iff env L Γ Γ_symB S γt F.half ty_b ρ innerTy k v_llbc).mpr <;>
        (iexists ℓ_f, p_f; isplitr; · { ipureintro; exact hv }; iexact Haddr)
    | _, _, .pattern v_sym' base pat hnot hbase, L, Γ, Γ_symB, S, γt, F, v_llbc =>
      (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F v_sym' base pat v_llbc hnot).1.trans <|
        (OwnValLoanFrac_copy_dup hbase L Γ Γ_symB S γt F v_llbc).trans <| BI.sep_mono
          (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F.half v_sym' base pat v_llbc hnot).2
          (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F.half v_sym' base pat v_llbc hnot).2
    | _, _, .tuple fs τs hlist, L, Γ, Γ_symB, S, γt, F, v_llbc => by
      cases v_llbc with
      | tuple vs =>
        refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).1.trans ?_
        iintro ⟨%hlens, Hlist⟩
        icases (OwnValLoanFracList_copy_dup hlist L Γ Γ_symB S γt F 0 vs) $$ Hlist with ⟨H1, H2⟩
        isplitl [H1] <;> iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F.half fs τs vs).mpr
        · isplitr; · { ipureintro; exact hlens }; iexact H1
        · isplitr; · { ipureintro; exact hlens }; iexact H2
      | _ => apply ownValLoanFrac_false_to_half; rw [ownValLoanFracCore.eq_def]
    | _, _, .struct fs id rs ts cs trs fTys hst hlist, L, Γ, Γ_symB, S, γt, F, v_llbc => by
      cases v_llbc with
      | tuple vs =>
        refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).1.trans ?_
        iintro ⟨%hlens, Hlist⟩
        icases (OwnValLoanFracList_copy_dup hlist L Γ Γ_symB S γt F 0 vs) $$ Hlist with ⟨H1, H2⟩
        isplitl [H1] <;>
          iapply (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F.half fs id rs ts cs trs vs hst).mpr
        · isplitr; · { ipureintro; exact hlens }; iexact H1
        · isplitr; · { ipureintro; exact hlens }; iexact H2
      | _ => apply ownValLoanFrac_false_to_half; rw [ownValLoanFracCore.eq_def]
    | _, _, .variant tyId vid disc fs rs ts cs trs vTys hen hlist, L, Γ, Γ_symB, S, γt, F, v_llbc => by
      cases v_llbc with
      | variant d' vs =>
        by_cases heqd : disc = d'
        · subst heqd
          refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs hen).1.trans ?_
          iintro ⟨%hlens, Hlist⟩
          icases (OwnValLoanFracList_copy_dup hlist L Γ Γ_symB S γt F 0 vs) $$ Hlist with ⟨H1, H2⟩
          isplitl [H1] <;>
            iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F.half tyId vid disc fs rs ts cs trs vs hen).mpr
          · isplitr; · { ipureintro; exact hlens }; iexact H1
          · isplitr; · { ipureintro; exact hlens }; iexact H2
        · apply ownValLoanFrac_false_to_half; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne heqd]
      | _ => apply ownValLoanFrac_false_to_half; rw [ownValLoanFracCore.eq_def]
    | _, _, .array elemTy elemTy' es len hlist, L, Γ, Γ_symB, S, γt, F, v_llbc => by
      cases v_llbc with
      | array vs =>
        refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).1.trans ?_
        iintro ⟨%hlens, Hlist⟩
        icases (OwnValLoanFracList_copy_dup hlist L Γ Γ_symB S γt F 0 vs) $$ Hlist with ⟨H1, H2⟩
        isplitl [H1] <;>
          iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F.half elemTy elemTy' es len vs).mpr
        · isplitr; · { ipureintro; exact hlens }; iexact H1
        · isplitr; · { ipureintro; exact hlens }; iexact H2
      | _ => apply ownValLoanFrac_false_to_half; rw [ownValLoanFracCore.eq_def]

  theorem OwnValLoanFracList_copy_dup {env : HiTypeEnv T GF Eff pc} :
      ∀ {τs : List SymTy} {fs : List SymVal},
        SymValCopyableList env τs fs →
        ∀ (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
          (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
          (γt : LLBCThreadId) (F : BorShrFracMap) (k : Nat) (vs : List LLBCVal),
        OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊢@{IProp GF}
          OwnValLoanFracList env L Γ Γ_symB S γt F.half k fs τs vs ∗
            OwnValLoanFracList env L Γ Γ_symB S γt F.half k fs τs vs
    | _, _, .nil, L, Γ, Γ_symB, S, γt, F, k, [] =>
      (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F k).1.trans <|
        emp_dup_gen.trans <| BI.sep_mono
          (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F.half k).2
          (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F.half k).2
    | _, _, .nil, L, Γ, Γ_symB, S, γt, F, k, v :: vs =>
      (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] [] (v :: vs) (by simp)).1.trans false_dup
    | _, _, .cons _ _ _ _ _ _, L, Γ, Γ_symB, S, γt, F, k, [] =>
      (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (_ :: _) (_ :: _) [] (by simp)).1.trans false_dup
    | _, _, .cons t ts f fs hhd htl, L, Γ, Γ_symB, S, γt, F, k, v :: vs => by
      refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs t ts v vs).1.trans ?_
      iintro ⟨Hhd, Htl⟩
      icases (OwnValLoanFrac_copy_dup hhd L Γ Γ_symB S γt (F.atIdx k) v) $$ Hhd with ⟨Hh1, Hh2⟩
      icases (OwnValLoanFracList_copy_dup htl L Γ Γ_symB S γt F (k + 1) vs) $$ Htl with ⟨Ht1, Ht2⟩
      isplitl [Hh1 Ht1] <;>
        iapply (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F.half k f fs t ts v vs).mpr
      · rw [← BorShrFracMap.half_atIdx]; iframe Hh1 Ht1
      · rw [← BorShrFracMap.half_atIdx]; iframe Hh2 Ht2
end

/-! ### 4.3 Structural Extraction (`OwnValLoanFrac` → `H.ownRel`) -/

theorem OwnValLoanFrac_bool_ownRel (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (b : Bool) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.bool b) (.scalar .Bool) v_llbc ⊢@{IProp GF}
      (boolHiTyRel (GF := GF) (Eff := Eff) pc).ownRel γt b v_llbc := by
  rw [boolHiTyRel_ownRel]
  exact (OwnValLoanFrac_bool_iff env L Γ Γ_symB S γt F b v_llbc).1

theorem OwnValLoanFrac_char_ownRel (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (c : Char) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.char c) (.scalar .Char) v_llbc ⊢@{IProp GF}
      (charHiTyRel (GF := GF) (Eff := Eff) pc).ownRel γt c v_llbc := by
  rw [charHiTyRel_ownRel]
  exact (OwnValLoanFrac_char_iff env L Γ Γ_symB S γt F c v_llbc).1

theorem OwnValLoanFrac_fnDef_ownRel (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (fp fp' : FnPtr) (rs : List RegionVar)
    (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.fnDef fp) (.fnDef fp' rs) v_llbc ⊢@{IProp GF}
      (fnDefHiTyRel (GF := GF) (Eff := Eff) pc).ownRel γt () v_llbc := by
  rw [fnDefHiTyRel_ownRel]
  exact (OwnValLoanFrac_fnDef_iff env L Γ Γ_symB S γt F fp fp' rs v_llbc).1

theorem OwnValLoanFrac_unit_ownRel (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.tuple []) .unit v_llbc ⊢@{IProp GF}
      (unitHiTyRel (GF := GF) (Eff := Eff) pc).ownRel γt () v_llbc := by
  cases v_llbc with
  | tuple vs =>
    refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F [] [] vs).1.trans ?_
    iintro ⟨%hl, _⟩
    have hnil : vs = [] := List.length_eq_zero_iff.mp hl.2
    subst hnil
    rw [unitHiTyRel_ownRel]; ipureintro; rfl
  | _ =>
    unfold OwnValLoanFrac
    rw [ownValLoanFracCore.eq_def]
    iintro %hf; cases hf

private theorem ownValLoanFracList_to_bigSepL2 {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {F : BorShrFracMap} {H_elem : HiTyRel T GF Eff pc} {elemTy : SymTy} :
    ∀ (k : Nat) (es : List SymVal) (xs_hi : List H_elem.HiTy) (vs : List LLBCVal)
      (hlen : es.length = xs_hi.length),
      (∀ i (hi : i < es.length) v,
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx (k + i)) es[i] elemTy v ⊢@{IProp GF}
          H_elem.ownRel γt (xs_hi[i]'(by rw [← hlen]; exact hi)) v) →
      OwnValLoanFracList env L Γ Γ_symB S γt F k es (List.replicate es.length elemTy) vs ⊢@{IProp GF}
        ([∗list] a_i; v_i ∈ xs_hi; vs, H_elem.ownRel γt a_i v_i)
  | _, [], [], [], _, _ =>
    (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F _).1.trans (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2
  | _, [], _ :: _, _, hlen, _ | _, _ :: _, [], _, hlen, _ => by simp at hlen
  | k, _ :: _, _, [], _, _ => by
    iintro H; iexfalso
    iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (_ :: _) _ [] (by simp)).1; iexact H
  | k, [], [], _ :: _, _, _ => by
    iintro H; iexfalso
    iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] _ (_ :: _) (by simp)).1; iexact H
  | k, e :: es, a :: xs_hi, v :: vs, hlen, he => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k e es elemTy _ v vs).1.trans ?_
    rw [BigSepL2.bigSepL2_cons.to_eq]
    iintro ⟨Hh, Ht⟩
    isplitl [Hh]
    · have h0 := he 0 (by simp) v
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      iapply h0; iexact Hh
    · iapply ownValLoanFracList_to_bigSepL2 (k + 1) es xs_hi vs hlen (fun i hi v' => by
        have hi' : i + 1 < (e :: es).length := by simp; omega
        have hstep := he (i + 1) hi' v'
        have hidx : k + (i + 1) = k + 1 + i := by omega
        rw [hidx] at hstep; exact hstep)
      iexact Ht

private theorem ownValLoanFracList_to_arrayOwnRelList {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {F : BorShrFracMap} {H_elem : HiTyRel T GF Eff pc} {elemTy : SymTy} :
    ∀ (k : Nat) (es : List SymVal) (xs_hi : List H_elem.HiTy) (vs : List LLBCVal)
      (hlen : es.length = xs_hi.length),
      (∀ i (hi : i < es.length) v,
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx (k + i)) es[i] elemTy v ⊢@{IProp GF}
          H_elem.ownRel γt (xs_hi[i]'(by rw [← hlen]; exact hi)) v) →
      OwnValLoanFracList env L Γ Γ_symB S γt F k es (List.replicate es.length elemTy) vs ⊢@{IProp GF}
        arrayOwnRelList H_elem γt xs_hi vs
  | _, [], [], [], _, _ => by
    dsimp only [arrayOwnRelList]; exact (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F _).1
  | _, [], _ :: _, _, hlen, _ | _, _ :: _, [], _, hlen, _ => by simp at hlen
  | k, _ :: _, _, [], _, _ => by
    iintro H; iexfalso
    iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (_ :: _) _ [] (by simp)).1; iexact H
  | k, [], [], _ :: _, _, _ => by
    iintro H; iexfalso
    iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] _ (_ :: _) (by simp)).1; iexact H
  | k, e :: es, a :: xs_hi, v :: vs, hlen, he => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k e es elemTy _ v vs).1.trans ?_
    dsimp only [arrayOwnRelList]
    iintro ⟨Hh, Ht⟩
    isplitl [Hh]
    · have h0 := he 0 (by simp) v
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      iapply h0; iexact Hh
    · iapply ownValLoanFracList_to_arrayOwnRelList (k + 1) es xs_hi vs hlen (fun i hi v' => by
        have hi' : i + 1 < (e :: es).length := by simp; omega
        have hstep := he (i + 1) hi' v'
        have hidx : k + (i + 1) = k + 1 + i := by omega
        rw [hidx] at hstep; exact hstep)
      iexact Ht

theorem OwnValLoanFrac_array_ownRel (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap)
    {H_elem : HiTyRel T GF Eff pc} (N : Nat) (elemSz : Size) (elemAl : Align)
    (helay : H_elem.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hwf : (Ty.Array H_elem.semInterp.resolvedTy.ty (Int.ofNat N)).Wf T pc.env.prog)
    (elemTy elemTy' : SymTy) (es : List SymVal)
    (xs_hi : { xs : List H_elem.HiTy // xs.length = N }) (v_llbc : LLBCVal)
    (hlen : es.length = N)
    (he : ∀ i (hi : i < es.length) v,
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx i) es[i] elemTy' v ⊢@{IProp GF}
        H_elem.ownRel γt (xs_hi.1[i]'(by rw [xs_hi.2, ← hlen]; exact hi)) v) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.array elemTy es) (.array elemTy' N) v_llbc ⊢@{IProp GF}
      (arrayHiTyRel H_elem N elemSz elemAl helay hwf).ownRel γt xs_hi v_llbc := by
  cases v_llbc with
  | array vs =>
    refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es N vs).1.trans ?_
    iintro ⟨%_, Hlist⟩
    unfold arrayHiTyRel arrayHiTyRelWithSem; dsimp only
    iapply ownValLoanFracList_to_arrayOwnRelList 0 es xs_hi.1 vs (hlen.trans xs_hi.2.symm)
      (fun i hi v => by simpa using he i hi v)
    iexact Hlist
  | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

theorem OwnValLoanFrac_slice_ownRel (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap)
    {H_elem : HiTyRel T GF Eff pc} (sliceSem : SemTyInterp T GF pc)
    (br : SliceSemBridge pc H_elem.semInterp sliceSem)
    (elemTy elemTy' : SymTy) (es : List SymVal) (xs_hi : List H_elem.HiTy) (v_llbc : LLBCVal)
    (hlen : es.length = xs_hi.length)
    (he : ∀ i (hi : i < es.length) v,
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx i) es[i] elemTy' v ⊢@{IProp GF}
        H_elem.ownRel γt (xs_hi[i]'(by rw [← hlen]; exact hi)) v) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.slice elemTy es) (.slice elemTy') v_llbc ⊢@{IProp GF}
      (sliceHiTyRelWithSem H_elem sliceSem br).ownRel γt xs_hi v_llbc := by
  cases v_llbc with
  | slice vs =>
    refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).1.trans ?_
    iintro ⟨%_, Hlist⟩
    dsimp only [sliceHiTyRelWithSem, sliceOwnRel]
    iapply ownValLoanFracList_to_bigSepL2 0 es xs_hi vs hlen (fun i hi v => by simpa using he i hi v)
    iexact Hlist
  | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

theorem OwnValLoanFrac_box_ownRel (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap)
    {H_inner : HiTyRel T GF Eff pc} (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_inner.semInterp boxSem)
    (inner : SymVal) (innerTy : SymTy) (a : H_inner.HiTy) (v_llbc : LLBCVal)
    (hin : ∀ v_in, OwnValLoanFrac env L Γ Γ_symB S γt F.atInner inner innerTy v_in ⊢@{IProp GF}
      H_inner.ownRel γt a v_in) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.box inner) (.box innerTy) v_llbc ⊢@{IProp GF}
      (boxHiTyRelWithSem H_inner boxSem br).ownRel γt a v_llbc := by
  cases v_llbc with
  | box p_heap inner_v =>
    refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).1.trans ?_
    exact hin inner_v
  | _ =>
    unfold OwnValLoanFrac
    rw [ownValLoanFracCore.eq_def]
    iintro %hf; cases hf

/-! ### 4.4 Placed Value Relation (`OwnValPlace`) & Load/Store/`Box(.bot)`/`&mut [T]` Bridges -/

/-- Coherence witnessing that Layer-3 `polyTy : PolyTyId` has the exact same `ownPlace` predicate
    as `I.ownPlace` (allowing seamless bridging between `ownValPlace` and `H.ownHiPlace`). -/
def PolyTyMatchesSem (κ : InstCtx T GF pc SemCtx.empty) (polyTy : PolyTyId)
    (I : SemTyInterp T GF pc) : Prop :=
  ∀ γt p v, ownValPlace κ γt p polyTy v ⊣⊢@{IProp GF} I.ownPlace γt p v

/-- Combined Wave-3A placed value relation pairing `OwnValLoanFrac` with Layer-3 `ownValPlace`. -/
noncomputable def OwnValPlace (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap)
    (p : MrPlace) (v_sym : SymVal) (τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal) :
    IProp GF :=
  iprop(OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ∗
    ownValPlace env.hκ.toInstCtx γt p polyTy v_llbc)

/-- Exact equivalence `OwnValPlace (.sym σ τ_b) ⊣⊢ H_τ.ownHiPlace γt p a v_llbc`. -/
theorem OwnValPlace_sym_iff_ownHiPlace (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (σ : SymId) (τ_b τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal)
    {H_τ : HiTyRel T GF Eff pc} (a : H_τ.HiTy)
    (hres : env.resolve? τ = some H_τ) (hb : Γ.Binds σ H_τ a)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy H_τ.semInterp) :
    OwnValPlace env L Γ Γ_symB S γt F p (.sym σ τ_b) τ polyTy v_llbc ⊣⊢@{IProp GF}
      H_τ.ownHiPlace γt p a v_llbc := by
  unfold OwnValPlace HiTyRel.ownHiPlace
  isplit <;> iintro ⟨H1, H2⟩ <;> isplitl [H1]
  · iapply (OwnValLoanFrac_sym_iff env L Γ Γ_symB S γt F σ τ_b τ v_llbc a hres hb).mp; iexact H1
  · iapply (hcoh γt p v_llbc).mp; iexact H2
  · iapply (OwnValLoanFrac_sym_iff env L Γ Γ_symB S γt F σ τ_b τ v_llbc a hres hb).mpr; iexact H1
  · iapply (hcoh γt p v_llbc).mpr; iexact H2

/-- Lift any `OwnValLoanFrac ⊢ H_τ.ownRel` extraction lemma to `OwnValPlace ⊢ H_τ.ownHiPlace`. -/
theorem OwnValPlace_to_ownHiPlace_of_ownRel (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (v_sym : SymVal) (τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal)
    {H_τ : HiTyRel T GF Eff pc} (a : H_τ.HiTy)
    (hrel : OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF} H_τ.ownRel γt a v_llbc)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy H_τ.semInterp) :
    OwnValPlace env L Γ Γ_symB S γt F p v_sym τ polyTy v_llbc ⊢@{IProp GF}
      H_τ.ownHiPlace γt p a v_llbc := by
  unfold OwnValPlace HiTyRel.ownHiPlace
  exact BI.sep_mono hrel (hcoh γt p v_llbc).1

/-- Extract `∃ a : UScalar ... uty, ⌜a.val = n⌝ ∗ H.ownHiPlace γt p a (.int n)` from
    `OwnValPlace` on a concrete unsigned integer literal `.int (.Unsigned uty) n`. -/
theorem OwnValPlace_uint_to_ownHiPlace (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (it : IntegerTy) (uty : MiniRust.LLBC.UIntTy) (n : Int)
    (polyTy : PolyTyId) (v_llbc : LLBCVal)
    {al : Align} (hsz : Target.validSize T (UIntTy.toMiniIntType T uty).size = true)
    (hal : (UIntTy.toMiniIntType T uty).align? T = some al)
    {rty : ResolvedTy} (hpr : env.hκ.toInstCtx.resolvePoly? polyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle polyTy = .ok (.Int (UIntTy.toMiniIntType T uty)))
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy
      (uScalarHiTyRel (GF := GF) (Eff := Eff) pc uty al hsz hal).semInterp) :
    OwnValPlace env L Γ Γ_symB S γt F p (.int it n) (.scalar (.Integer (.Unsigned uty))) polyTy v_llbc ⊢@{IProp GF}
      ∃ a : _root_.Aeneas.Std.UScalar ((Target.ptrSize T).bytesNat * 8) uty,
        ⌜a.val = n ∧ v_llbc = .int n⌝ ∗
        (uScalarHiTyRel (GF := GF) (Eff := Eff) pc uty al hsz hal).ownHiPlace γt p a (.int n) := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_int_iff env L Γ Γ_symB S γt F it (.Unsigned uty) n v_llbc).mp $$ Hfrac with %⟨_, hv⟩
  subst hv
  icases eq_entails (ownValPlace_int env.hκ.toInstCtx hpr hgp γt p (by simp) (by simp)) $$ Hpl with
    ⟨%n', %⟨hn, hrep⟩, Hpts⟩
  obtain rfl := LLBCVal.int.inj hn
  obtain ⟨a, ha⟩ := UScalar.exists_of_toMiniIntType_canRepresent hal hrep
  iexists a
  isplitr; · ipureintro; exact ⟨ha, rfl⟩
  unfold HiTyRel.ownHiPlace
  isplitr; · rw [uScalarHiTyRel_ownRel]; ipureintro; exact congrArg LLBCVal.int ha.symm
  iapply (hcoh γt p (.int n)).1
  iapply (eq_entails (ownValPlace_int env.hκ.toInstCtx hpr hgp γt p (by simp) (by simp)).symm)
  iexists n; isplitr; · ipureintro; exact ⟨rfl, hrep⟩
  iexact Hpts

/-- Extract `∃ a : IScalar ... ity, ⌜a.val = n⌝ ∗ H.ownHiPlace γt p a (.int n)` from
    `OwnValPlace` on a concrete signed integer literal `.int (.Signed ity) n`. -/
theorem OwnValPlace_sint_to_ownHiPlace (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (it : IntegerTy) (ity : MiniRust.LLBC.IntTy) (n : Int)
    (polyTy : PolyTyId) (v_llbc : LLBCVal)
    {al : Align} (hsz : Target.validSize T (IntTy.toMiniIntType T ity).size = true)
    (hal : (IntTy.toMiniIntType T ity).align? T = some al)
    {rty : ResolvedTy} (hpr : env.hκ.toInstCtx.resolvePoly? polyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle polyTy = .ok (.Int (IntTy.toMiniIntType T ity)))
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy
      (iScalarHiTyRel (GF := GF) (Eff := Eff) pc ity al hsz hal).semInterp) :
    OwnValPlace env L Γ Γ_symB S γt F p (.int it n) (.scalar (.Integer (.Signed ity))) polyTy v_llbc ⊢@{IProp GF}
      ∃ a : _root_.Aeneas.Std.IScalar ((Target.ptrSize T).bytesNat * 8) ity,
        ⌜a.val = n ∧ v_llbc = .int n⌝ ∗
        (iScalarHiTyRel (GF := GF) (Eff := Eff) pc ity al hsz hal).ownHiPlace γt p a (.int n) := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_int_iff env L Γ Γ_symB S γt F it (.Signed ity) n v_llbc).mp $$ Hfrac with %⟨_, hv⟩
  subst hv
  icases eq_entails (ownValPlace_int env.hκ.toInstCtx hpr hgp γt p (by simp) (by simp)) $$ Hpl with
    ⟨%n', %⟨hn, hrep⟩, Hpts⟩
  obtain rfl := LLBCVal.int.inj hn
  obtain ⟨a, ha⟩ := IScalar.exists_of_toMiniIntType_canRepresent hal hrep
  iexists a
  isplitr; · ipureintro; exact ⟨ha, rfl⟩
  unfold HiTyRel.ownHiPlace
  isplitr; · rw [iScalarHiTyRel_ownRel]; ipureintro; exact congrArg LLBCVal.int ha.symm
  iapply (hcoh γt p (.int n)).1
  iapply (eq_entails (ownValPlace_int env.hκ.toInstCtx hpr hgp γt p (by simp) (by simp)).symm)
  iexists n; isplitr; · ipureintro; exact ⟨rfl, hrep⟩
  iexact Hpts

/-- Moved-out `Box` (`SymVal.box (.bot innerTy)`) unpacks into `live_place_pts` for the outer
    pointer, the heap `stackSlotTok`, and uninitialized `live_place_pts_uninit` for the inner
    heap slot — supporting `shallowBoxDropFnSpec` (`§4.3` item 6) across both `PolyTyDef.Box`
    and Charon `adt.isBox`. -/
theorem OwnValPlace_box_bot_iff (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (innerTy innerTy' : SymTy) (boxPolyTy : PolyTyId) (v_llbc : LLBCVal)
    {I_T boxSem : SemTyInterp T GF pc} (br : BoxSemBridge pc I_T boxSem)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx boxPolyTy boxSem) :
    OwnValPlace env L Γ Γ_symB S γt F p (.box (.bot innerTy)) (.box innerTy') boxPolyTy v_llbc ⊣⊢@{IProp GF}
      ∃ (p_heap : MrPlace) (bid : AllocId) (sz : Size) (al : Align),
        ⌜v_llbc = .box p_heap .bot ∧
          p_heap.ptr.thin_pointer.provenance = some (bid, ()) ∧
          p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
          0 < p_heap.ptr.thin_pointer.addr ∧
          al.isAligned p_heap.ptr.thin_pointer.addr = true ∧
          I_T.resolvedTy.ty.layout? T = some (.Sized sz al)⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p_heap.ptr) boxSem.resolvedTy.ty ∗
        stackSlotTok T bid .Heap p_heap.ptr.thin_pointer.addr sz al ∗
        live_place_pts_uninit T pc.env p_heap (.own 1) I_T.resolvedTy.ty := by
  unfold OwnValPlace
  isplit
  · iintro ⟨Hfrac, Hpl⟩
    icases (OwnValLoanFrac_box_bot_iff env L Γ Γ_symB S γt F innerTy innerTy' v_llbc).mp $$ Hfrac with
      ⟨%p_heap, %hv⟩
    subst hv
    ihave Hbx := (hcoh γt p (.box p_heap .bot)).1.trans (br.ownPlace_iff γt p (.box p_heap .bot)).1 $$ Hpl
    iunfold boxOwnPlace at Hbx; iunfold boxInnerSlot at Hbx
    icases Hbx with ⟨Hpts, %bid, %sz, %al, %hp, Htok, Hin⟩
    ihave Huninit := (I_T.ownPlace_bot γt p_heap br.innerSized).1 $$ Hin
    iexists p_heap, bid, sz, al
    isplitr; · ipureintro; exact ⟨rfl, hp⟩
    iframe Hpts Htok Huninit
  · iintro ⟨%p_heap, %bid, %sz, %al, %⟨hv, hp⟩, Hpts, Htok, Huninit⟩
    subst hv
    isplitl []
    · iapply (OwnValLoanFrac_box_bot_iff env L Γ Γ_symB S γt F innerTy innerTy' (.box p_heap .bot)).mpr
      iexists p_heap; ipureintro; rfl
    · iapply (hcoh γt p (.box p_heap .bot)).2
      iapply (br.ownPlace_iff γt p (.box p_heap .bot)).2
      dsimp only [boxOwnPlace, boxInnerSlot]
      isplitl [Hpts]; · iexact Hpts
      iexists bid, sz, al
      isplitr; · ipureintro; exact hp
      isplitl [Htok]; · iexact Htok
      iapply (I_T.ownPlace_bot γt p_heap br.innerSized).2
      iexact Huninit

/-- Extract `live_place_pts` + `hiLoanMutTok` for a sized `&mut T` place when the pointee
    symbolic value extracts `H_inner.ownRel`. -/
theorem OwnValPlace_borrowMut_sized_hiLoanMutTok (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (ℓ : LLBC.Loan) (inner : SymVal) (ρ : RegionVar) (innerTy : SymTy)
    (refPolyTy innerPolyTy : PolyTyId) (v_llbc : LLBCVal)
    {H_inner : HiTyRel T GF Eff pc} (a : H_inner.HiTy)
    {rty : ResolvedTy}
    (hsized : isUnsizedTarget env innerTy = false)
    (hpr : env.hκ.toInstCtx.resolvePoly? refPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle refPolyTy = .ok (.Ref .Mutable innerPolyTy))
    (hrel : ∀ v_in, OwnValLoanFrac env L Γ Γ_symB S γt F.atInner inner innerTy v_in ⊢@{IProp GF}
      H_inner.ownRel γt a v_in)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx innerPolyTy H_inner.semInterp) :
    OwnValPlace env L Γ Γ_symB S γt F p (.borrowMut ℓ inner) (.ref ρ innerTy .Mut) refPolyTy v_llbc ⊢@{IProp GF}
      ∃ p' : MrPlace,
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
        hiLoanMutTok H_inner γt (L ℓ) a := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc hsized).mp $$ Hfrac with
    ⟨%v_in, %hv, Hin⟩
  subst hv
  icases eq_entails (ownValPlace_refMut env.hκ.toInstCtx hpr hgp γt p (L ℓ) v_in) $$ Hpl with
    ⟨%p', Hpts, #Haddr, Hpin⟩
  iexists p'
  isplitl [Hpts]; · iexact Hpts
  iapply hiLoanMutTok_of_ownHiPlace H_inner γt (L ℓ) p' a v_in $$ Haddr [Hin Hpin]
  unfold HiTyRel.ownHiPlace
  isplitl [Hin]
  · iapply (hrel v_in); iexact Hin
  · iapply (hcoh γt p' v_in).1; iexact Hpin

/-- Extract `live_place_pts` + `hiLoanMutTok (sliceHiTyRelWithSem H_elem ...)` for an unsized
    `&mut [T]` borrow (`§4.3` item 7), stored at Layer 3 as `.borrowRes (L ℓ)`. -/
theorem OwnValPlace_borrowMut_slice_hiLoanMutTok (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (ℓ : LLBC.Loan) (elemTy_v elemTy : SymTy) (es : List SymVal)
    (ρ : RegionVar) (refPolyTy innerPolyTy : PolyTyId) (v_llbc : LLBCVal)
    {H_elem : HiTyRel T GF Eff pc} {I_slice : SemTyInterp T GF pc}
    (br : SliceSemBridge pc H_elem.semInterp I_slice)
    (hsem : env.resolveSem? (.slice elemTy) = some I_slice)
    (hunsized : I_slice.resolvedTy.pointee.layout.isSized = false)
    {rty : ResolvedTy}
    (hpr : env.hκ.toInstCtx.resolvePoly? refPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle refPolyTy = .ok (.Ref .Mutable innerPolyTy))
    (xs_hi : List H_elem.HiTy) (hlen : es.length = xs_hi.length)
    (he : ∀ i (hi : i < es.length) v,
      OwnValLoanFrac env L Γ Γ_symB S γt ((F.atInner).atIdx i) es[i] elemTy v ⊢@{IProp GF}
        H_elem.ownRel γt (xs_hi[i]'(by omega)) v) :
    OwnValPlace env L Γ Γ_symB S γt F p (.borrowMut ℓ (.slice elemTy_v es))
        (.ref ρ (.slice elemTy) .Mut) refPolyTy v_llbc ⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (p' : MrPlace),
        ⌜v_llbc = .borrowRes ℓ_w⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
        (⌜ℓ_w = L ℓ⌝ ∨
          ∃ (p_thin : MrPlace) (N : Nat),
            (L ℓ ↦addr p_thin) ∗
            ⌜p_thin.ptr.metadata = none ∧
              p'.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
              p'.aligned = p_thin.aligned ∧ es.length = N⌝) ∗
        hiLoanMutTok (sliceHiTyRelWithSem H_elem I_slice br) γt ℓ_w xs_hi := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ (.slice elemTy_v es) ρ
      (.slice elemTy) v_llbc hsem hunsized).mp $$ Hfrac with
    ⟨%ℓ_w, %p', %v_in, %hv, #Haddr, Hdisj, Hsl_pl, Hsl_val⟩
  subst hv
  icases eq_entails (ownValPlace_refMut_borrowRes env.hκ.toInstCtx hpr hgp γt p ℓ_w) $$ Hpl with
    ⟨%p₀', Hpts, #Haddr0⟩
  ihave %heq := loanAddrTok_agree_wand $$ Haddr0 Haddr
  subst heq
  iexists ℓ_w, p₀'
  isplitr; · ipureintro; rfl
  isplitl [Hpts]; · iexact Hpts
  isplitl [Hdisj]
  · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ha_thin, _, %hmeta, %hw, %hal, %hlen', _⟩⟩
    · ileft; ipureintro; exact heq
    · iright; iexists p_thin, N; isplitr; · iexact Ha_thin
      ipureintro; exact ⟨hmeta, hw, hal, hlen'⟩
  iapply hiLoanMutTok_of_ownHiPlace (sliceHiTyRelWithSem H_elem I_slice br) γt ℓ_w p₀' xs_hi v_in $$
    Haddr0 [Hsl_val Hsl_pl]
  unfold HiTyRel.ownHiPlace
  isplitl [Hsl_val]
  · iapply (OwnValLoanFrac_slice_ownRel env L Γ Γ_symB S γt F.atInner I_slice br elemTy_v elemTy es xs_hi v_in hlen he)
    iexact Hsl_val
  · dsimp only [sliceHiTyRelWithSem]; iexact Hsl_pl

/-- 1-step unsizing bridge for `&[T; N] → &[T]` (`EvalRval.unsizeArrayShr`):
    wraps a derived wide physical loan `ℓ_w ↦addr p_wide` while keeping symbolic loan `ℓ`
    (`L ℓ ↦addr p_thin`) unchanged. -/
theorem OwnValLoanFrac_unsize_array_to_slice_shr (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ ℓ_w : LLBC.Loan) (ty_b ty_b' : SymTy) (ρ ρ' : RegionVar) (elemTy : SymTy) (N : Nat)
    (p_thin p_wide : MrPlace)
    (hunsized : isUnsizedTarget env (.slice elemTy) = true)
    (hmeta : p_thin.ptr.metadata = none)
    (hwiden : p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))))
    (hal : p_wide.aligned = p_thin.aligned)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat N) = true)
    (harr_pin : ∀ e, S.get? (L ℓ) = some e → ∃ vs, e.valLlbc = .array vs ∧ vs.length = N) :
    (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ (.array elemTy N) .Shared)
        (.borrowShr (L ℓ)) ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b') (.ref ρ' (.slice elemTy) .Shared)
        (.borrowShr ℓ_w) := by
  cases hp : S.get? (L ℓ) with
  | none =>
    unfold OwnValLoanFrac
    conv => lhs; rw [ownValLoanFracCore.eq_def]
    simp only [hp]
    iintro ⟨_, _, %hf⟩; cases hf
  | some e =>
    iintro ⟨#Haddr_thin, #Haddr_wide, H⟩
    icases (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ (.array elemTy N)
      (.borrowShr (L ℓ)) hp).mp $$ H with ⟨%ℓ₀, %q, %⟨_, hq⟩, _, Htok⟩
    iapply (OwnValLoanFrac_borrowShr_of_wide env L Γ Γ_symB S γt F ℓ ℓ_w ty_b' ρ' (.slice elemTy)
      p_thin p_wide N hunsized hq hp hmeta hwiden hal husize (harr_pin e hp))
    iframe Haddr_thin Haddr_wide Htok

/-- 1-step unsizing bridge for two-phase `&two-phase mut [T; N] → &two-phase mut [T]`
    (`EvalRval.unsizeArrayRes`, `[P2-1]`): wraps a derived wide physical loan `ℓ_w ↦addr p_wide`
    while keeping symbolic loan `ℓ` (`L ℓ ↦addr p_thin`) unchanged. -/
theorem OwnValLoanFrac_unsize_array_to_slice_res (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ ℓ_w : LLBC.Loan) (ty_b ty_b' : SymTy) (ρ ρ' : RegionVar) (elemTy : SymTy) (N : Nat)
    (p_thin p_wide : MrPlace)
    (hunsized : isUnsizedTarget env (.slice elemTy) = true)
    (hmeta : p_thin.ptr.metadata = none)
    (hwiden : p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))))
    (hal : p_wide.aligned = p_thin.aligned)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat N) = true)
    (harr_pin : ∀ e, S.get? (L ℓ) = some e → ∃ vs, e.valLlbc = .array vs ∧ vs.length = N) :
    (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ (.array elemTy N) .Mut)
        (.borrowRes (L ℓ)) ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b') (.ref ρ' (.slice elemTy) .Mut)
        (.borrowRes ℓ_w) := by
  cases hp : S.get? (L ℓ) with
  | none =>
    unfold OwnValLoanFrac
    conv => lhs; rw [ownValLoanFracCore.eq_def]
    simp only [hp]
    iintro ⟨_, _, %hf⟩; cases hf
  | some e =>
    iintro ⟨#Haddr_thin, #Haddr_wide, H⟩
    icases (OwnValLoanFrac_borrowRes_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ (.array elemTy N)
      (.borrowRes (L ℓ)) hp).mp $$ H with ⟨%ℓ₀, %q, %⟨_, hq⟩, _, Htok⟩
    iapply (OwnValLoanFrac_borrowRes_of_wide env L Γ Γ_symB S γt F ℓ ℓ_w ty_b' ρ' (.slice elemTy)
      p_thin p_wide N hunsized hq hp hmeta hwiden hal husize (harr_pin e hp))
    iframe Haddr_thin Haddr_wide Htok

/-- 1-step unsizing bridge for `&mut [T; N] → &mut [T]` (`EvalRval.unsizeArrayMut`):
    coerces Layer-3 `ownValPlace` on thin `[T; N]` at `p_thin` to `I_slice.ownPlace` on wide `[T]` at
    `p_wide`, producing `OwnValLoanFrac` at derived wide physical loan `ℓ_w` while keeping symbolic
    loan `ℓ` (`L ℓ ↦addr p_thin`) unchanged. -/
theorem OwnValLoanFrac_unsize_array_to_slice_mut (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ ℓ_w : LLBC.Loan) (elemTy_v elemTy : SymTy) (es : List SymVal) (N : Nat)
    (ρ ρ' : RegionVar) (p_thin p_wide : MrPlace) (v_in : LLBCVal)
    {arrPty elemPty : PolyTyId} {arrRty : ResolvedTy} {count : PolyConst}
    {I_elem I_slice : SemTyInterp T GF pc}
    (br : SliceSemBridge pc I_elem I_slice)
    (hsized_arr : isUnsizedTarget env (.array elemTy N) = false)
    (hsem : env.resolveSem? (.slice elemTy) = some I_slice)
    (hunsized : I_slice.resolvedTy.pointee.layout.isSized = false)
    (hres_arr : env.hκ.toInstCtx.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elemPty count))
    (hres_elem : env.hκ.toInstCtx.resolvePoly? elemPty false 64 = .ok I_elem.resolvedTy)
    (harr : arrRty.ty = .Array I_elem.resolvedTy.ty (Int.ofNat N))
    (hsliceTy : I_slice.resolvedTy.ty = .Slice I_elem.resolvedTy.ty)
    (hOwnEquiv : ∀ γt' p' v', ownValPlace env.hκ.toInstCtx γt' p' elemPty v' ⊢@{IProp GF}
      I_elem.ownPlace γt' p' v')
    (hnz : p_thin.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat N) = true)
    (hmeta : p_thin.ptr.metadata = none)
    (hwiden : p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))))
    (hal : p_wide.aligned = p_thin.aligned) :
    (ℓ_w ↦addr p_wide) ∗ (L ℓ ↦addr p_thin) ∗
      ownValPlace env.hκ.toInstCtx γt p_thin arrPty v_in ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ (.array elemTy_v es))
        (.ref ρ (.array elemTy N) .Mut) (.borrowMut (L ℓ) v_in) ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ (.slice elemTy_v es))
        (.ref ρ' (.slice elemTy) .Mut) (.borrowRes ℓ_w) := by
  iintro ⟨#Haddr_w, #Haddr_thin, Harr_pl, Hfrac⟩
  icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ (.array elemTy_v es)
    ρ (.array elemTy N) (.borrowMut (L ℓ) v_in) hsized_arr).mp $$ Hfrac with ⟨%v_in', %hv, Hin⟩
  obtain rfl : v_in = v_in' := (LLBCVal.borrowMut.inj hv).2
  cases v_in with
  | array vs =>
    icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F.atInner elemTy_v elemTy es N vs).mp $$
      Hin with ⟨%⟨hlenN, hlenvs⟩, Hlist⟩
    icases (LLBC.ownValPlace_array_iff_ownSlicePlace env.hκ.toInstCtx hres_arr hgp hres_elem harr
        br.elem_layout γt p_thin vs hnz husize).mp $$ Harr_pl with ⟨%_, ⟨%id, %off, #Hpm⟩, Hsl⟩
    have hp_wide_eq :
        { p_thin with ptr := p_thin.ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat N))) } =
          p_wide := by
      cases p_thin; cases p_wide; dsimp only at hwiden hal; subst hwiden hal; rfl
    have harrTy : ∀ elemMiniTy, I_slice.resolvedTy.ty = .Slice elemMiniTy →
        arrRty.ty = .Array elemMiniTy (Int.ofNat N) := by
      intro elemMiniTy hst
      rw [hsliceTy] at hst
      have heq : I_elem.resolvedTy.ty = elemMiniTy := (_root_.MiniRust.Ty.Slice.inj hst)
      rw [harr, heq]
    iapply (OwnValLoanFrac_borrowMut_unsized_of_wide env L Γ Γ_symB S γt F ℓ ℓ_w
      (.slice elemTy_v es) ρ' (.slice elemTy) p_thin p_wide N arrRty.ty id off (.slice vs)
      hsem hunsized hmeta hwiden hal hlenN harrTy)
    isplitr; · iexact Haddr_w
    isplitr; · iexact Haddr_thin
    isplitr; · iexact Hpm
    isplitl [Hsl]
    · rw [← hp_wide_eq]
      iapply (br.ownPlace_slice_iff γt _ vs).mpr
      iunfold LLBC.ownSlicePlace at Hsl; dsimp only [sliceOwnPlace]
      icases Hsl with ⟨%rty', %sz', %al', %hp, Helems⟩
      have hr : rty' = I_elem.resolvedTy := Except.ok.inj (hp.1.symm.trans hres_elem); subst hr
      have hszal : sz' = br.elem_sz ∧ al' = br.elem_al := by
        have h := Option.some.inj (hp.2.1.symm.trans br.elem_layout); cases h; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hszal
      isplitr; · ipureintro; exact hp.2.2
      iapply BigSepL.bigSepL_mono; · { intro i v _; exact hOwnEquiv γt _ v }
      iexact Helems
    · iapply (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F.atInner elemTy_v elemTy es vs).mpr
      isplitr; · ipureintro; exact hlenvs
      iexact Hlist
  | _ =>
    irevert Hin
    unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
    iintro %hf; cases hf

/-- Reverse `endMutLoan` bridge for `&mut [T; N] → &mut [T]` (`[P1-3]`):
    from `(L ℓ ↦addr p_thin)` (`p_thin.ptr.metadata = none`) and `OwnValLoanFrac` on the
    unsized `.borrowMut ℓ (.slice elemTy_v es)` (`es.length = N`), recovers `ownValPlace`
    on thin `[T; N]` at `p_thin` (via `ownValPlace_array_iff_ownSlicePlace.mpr` using the
    retained `place_meta`) paired with `OwnValLoanFrac` on `.array elemTy_v es` at `.array elemTy N`. -/
theorem OwnValLoanFrac_endMutLoan_unsize_slice_to_array (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (elemTy_v elemTy : SymTy) (es : List SymVal) (N : Nat)
    (ρ' : RegionVar) (p_thin : MrPlace) (v_llbc : LLBCVal)
    {arrPty elemPty : PolyTyId} {arrRty : ResolvedTy} {count : PolyConst}
    {I_elem I_slice : SemTyInterp T GF pc}
    (br : SliceSemBridge pc I_elem I_slice)
    (hsem : env.resolveSem? (.slice elemTy) = some I_slice)
    (hunsized : I_slice.resolvedTy.pointee.layout.isSized = false)
    (hres_arr : env.hκ.toInstCtx.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elemPty count))
    (hres_elem : env.hκ.toInstCtx.resolvePoly? elemPty false 64 = .ok I_elem.resolvedTy)
    (harr : arrRty.ty = .Array I_elem.resolvedTy.ty (Int.ofNat N))
    (hsliceTy : I_slice.resolvedTy.ty = .Slice I_elem.resolvedTy.ty)
    (hOwnToVal : ∀ γt' p' v', I_elem.ownPlace γt' p' v' ⊢@{IProp GF}
      ownValPlace env.hκ.toInstCtx γt' p' elemPty v')
    (hmeta : p_thin.ptr.metadata = none)
    (hlenN : es.length = N) :
    (L ℓ ↦addr p_thin) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ (.slice elemTy_v es))
        (.ref ρ' (.slice elemTy) .Mut) v_llbc ⊢@{IProp GF}
      ∃ vs : List LLBCVal,
        ⌜vs.length = N⌝ ∗
        ownValPlace env.hκ.toInstCtx γt p_thin arrPty (.array vs) ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.atInner (.array elemTy_v es) (.array elemTy N)
          (.array vs) := by
  iintro ⟨#Haddr_thin, Hfrac⟩
  icases (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ (.slice elemTy_v es) ρ'
      (.slice elemTy) v_llbc hsem hunsized).mp $$ Hfrac with
    ⟨%ℓ_w, %p', %v_in, _, #Haddr_w, Hdisj, Hpl, Hin⟩
  cases v_in with
  | slice vs =>
    icases (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F.atInner elemTy_v elemTy es vs).mp $$
      Hin with ⟨%hlenvs, Hlist⟩
    have hvsN : vs.length = N := hlenvs.trans hlenN
    have hvs_int : Int.ofNat vs.length = Int.ofNat N := congrArg Int.ofNat hvsN
    ihave Hsl_own := (br.ownPlace_slice_iff γt p' vs).mp $$ Hpl
    iunfold sliceOwnPlace at Hsl_own
    icases Hsl_own with ⟨%⟨hpm', hal', hal_addr', hnz', husize'⟩, Helems⟩
    icases Hdisj with ⟨%heq_w | ⟨%p_thin', %N', %arrMiniTy, %id, %off, #Ha_thin', #Hpm, %⟨_, hw', hal_eq', _, harrTy⟩⟩⟩
    · subst heq_w
      ihave %hp_eq := loanAddrTok_agree_wand $$ Haddr_w Haddr_thin
      subst hp_eq
      rw [hmeta] at hpm'; cases hpm'
    · ihave %hp_thin_eq := loanAddrTok_agree_wand $$ Ha_thin' Haddr_thin
      have heq_N : N' = N := by
        have hm1 : p'.ptr.metadata = some (.ElementCount (Int.ofNat N')) := by
          rw [hw']; simp [ThinPointer.widen]
        rw [hm1, hvs_int] at hpm'
        exact Int.ofNat.inj (_root_.MiniRust.PointerMeta.ElementCount.inj (Option.some.inj hpm'))
      have harr_eq : arrMiniTy = arrRty.ty :=
        (harrTy I_elem.resolvedTy.ty hsliceTy).trans (by rw [heq_N, harr])
      rw [hp_thin_eq] at hw' hal_eq'
      rw [heq_N] at hw'
      have hnz_thin : p_thin.ptr.thin_pointer.addr ≠ 0 := by
        have htp : p'.ptr.thin_pointer = p_thin.ptr.thin_pointer := by
          rw [hw']; simp [ThinPointer.widen]
        rw [← htp]; exact hnz'
      have husize_N : (IntType.usizeTy T).canRepresent (Int.ofNat N) = true := by
        rw [← hvs_int]; exact husize'
      have hp_wide_eq :
          { p_thin with ptr := p_thin.ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat N))) } =
            p' := by
        cases p_thin; cases p'; dsimp only at hw' hal_eq'; subst hw' hal_eq'; rfl
      iexists vs
      isplitr; · ipureintro; exact hvsN
      isplitl [Helems]
      · iapply (LLBC.ownValPlace_array_iff_ownSlicePlace env.hκ.toInstCtx hres_arr hgp hres_elem harr
            br.elem_layout γt p_thin vs hnz_thin husize_N).mpr
        isplitr; · ipureintro; exact ⟨hvsN, hvs_int⟩
        isplitr
        · iexists id, off; rw [hp_thin_eq, harr_eq]; iexact Hpm
        · rw [hp_wide_eq]
          unfold LLBC.ownSlicePlace
          iexists I_elem.resolvedTy, br.elem_sz, br.elem_al
          isplitr; · ipureintro; exact ⟨hres_elem, br.elem_layout, hpm', hal', hal_addr', hnz', husize'⟩
          · iapply BigSepL.bigSepL_mono; · { intro i v _; exact hOwnToVal γt _ v }
            iexact Helems
      · iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F.atInner elemTy_v elemTy es N vs).mpr
        isplitr; · ipureintro; exact ⟨hlenN, hlenvs⟩
        iexact Hlist
  | _ =>
    irevert Hin
    unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
    iintro %hf; cases hf

/-- Typed value load from `OwnValPlace` for sized types (`OwnValPlace ⊢ ∃ mv, live_place_pts ∗ val_valid ∗ H.hiOwnVal`). -/
theorem OwnValPlace_hi_load_val (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (v_sym : SymVal) (τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal)
    {H_τ : HiTyRel T GF Eff pc} (a : H_τ.HiTy)
    (hsized : H_τ.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hrel : OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF} H_τ.ownRel γt a v_llbc)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy H_τ.semInterp) :
    OwnValPlace env L Γ Γ_symB S γt F p v_sym τ polyTy v_llbc ⊢@{IProp GF}
      ∃ mv : MrValue,
        live_place_pts T pc.env p (.own 1) mv H_τ.semInterp.resolvedTy.ty ∗
        val_valid T pc.env mv H_τ.semInterp.resolvedTy.ty ∗
        H_τ.hiOwnVal γt a mv := by
  refine (OwnValPlace_to_ownHiPlace_of_ownRel env L Γ Γ_symB S γt F p v_sym τ polyTy v_llbc a hrel hcoh).trans ?_
  exact H_τ.hi_load_val_hiPlace γt p a v_llbc hsized

/-- Typed value store materializing a symbolic variable `.sym σ τ_b` into `OwnValPlace`. -/
theorem OwnValPlace_hi_store_val (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (σ : SymId) (τ_b τ : SymTy) (polyTy : PolyTyId)
    {H_τ : HiTyRel T GF Eff pc} (a : H_τ.HiTy) (mv : MrValue) (E : CoPset)
    (hsized : H_τ.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hsub : ↑syncN ⊆ E)
    (hres : env.resolve? τ = some H_τ)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy H_τ.semInterp) :
    live_place_pts T pc.env p (.own 1) mv H_τ.semInterp.resolvedTy.ty ∗
      H_τ.hiOwnVal γt a mv ⊢@{IProp GF}
      |={E}=> ∃ v' : LLBCVal,
        OwnValPlace env L (Γ.insert σ H_τ a) Γ_symB S γt F p (.sym σ τ_b) τ polyTy v' := by
  refine (H_τ.hi_store_val_hiPlace γt p a mv E hsized hsub).trans (BIFUpdate.mono ?_)
  iintro ⟨%v', Hhi⟩
  iexists v'
  iapply (OwnValPlace_sym_iff_ownHiPlace env L (Γ.insert σ H_τ a) Γ_symB S γt F p σ τ_b τ polyTy v' a
    hres (SymValTypedEnv.binds_insert_self Γ σ H_τ a) hcoh).mpr
  iexact Hhi

end CoreValueTransportLaws

/-! ## Section 5: Silent Surface & Typeclass Canaries -/

section SurfaceCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H : HiTyRel T GF Eff pc) (γt : LLBCThreadId) (ℓ : LLBC.Loan)
    (a : H.HiTy) (w : H.ShrWit) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => hiLoanShrTok H γt q ℓ a w u) :=
  inferInstance

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hc : SymValCopyable env τ v_sym) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F.half v_sym τ v_llbc ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.half v_sym τ v_llbc :=
  OwnValLoanFrac_copy_dup hc L Γ Γ_symB S γt F v_llbc

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (p : MrPlace) (σ : SymId) (τ_b τ : SymTy) (polyTy : PolyTyId)
    {H_τ : HiTyRel T GF Eff pc} (a : H_τ.HiTy) (mv : MrValue)
    (hsized : H_τ.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hres : env.resolve? τ = some H_τ)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy H_τ.semInterp) :
    live_place_pts T pc.env p (.own 1) mv H_τ.semInterp.resolvedTy.ty ∗
      H_τ.hiOwnVal γt a mv ⊢@{IProp GF}
      |={⊤}=> ∃ v' : LLBCVal,
        OwnValPlace env L (Γ.insert σ H_τ a) Γ_symB S γt F p (.sym σ τ_b) τ polyTy v' :=
  OwnValPlace_hi_store_val env L Γ Γ_symB S γt F p σ τ_b τ polyTy a mv ⊤ hsized
    CoPset.subseteq_top hres hcoh

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F F' : BorShrFracMap)
    (σ : SymId) (ℓ : LLBC.Loan) (v_llbc : LLBCVal) :
    let τ_u32 : SymTy := .scalar (.Integer (.Unsigned .U32))
    let τ_pair : SymTy := .tuple [.ref (.free 0) τ_u32 .Mut, τ_u32]
    let v_pair : SymVal := .tuple [.borrowMut ℓ (.int (.Unsigned .U32) 42), .int (.Unsigned .U32) 7]
    OwnValLoanFrac env L Γ Γ_symB S γt F v_pair τ_pair v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ
        (Γ_symB.insert σ ⟨v_pair, τ_pair, F, by simp [v_pair, SymVal.hasNoSymB],
          by simp [v_pair, SymVal.hasLoans], by simp [v_pair, SymVal.canMove], .none⟩)
        S γt F' (.symB σ τ_pair) τ_pair v_llbc :=
  OwnValLoanFrac_valToSymB env L Γ Γ_symB S γt F F' _ σ _ _ v_llbc
    (by simp [SymVal.hasNoSymB]) (by simp [SymVal.hasLoans]) (by simp [SymVal.canMove])

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L L' : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : v_sym.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ σ e, v_sym.containsSymB σ = true → Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) :
    OwnValLoanFrac env L' Γ Γ_symB S γt (F.renameLoan ℓ_new ℓ_old)
        (v_sym.substLoan ℓ_new ℓ_old) τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc :=
  OwnValLoanFrac_substLoan_rename env Γ Γ_symB S γt F v_sym τ v_llbc ℓ_new ℓ_old
    hL_new hL_ne hfresh hfresh_symB

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ ℓ_w : LLBC.Loan) (ty_b ty_b' : SymTy) (ρ ρ' : RegionVar) (elemTy : SymTy) (N : Nat)
    (p_thin p_wide : MrPlace)
    (hunsized : isUnsizedTarget env (.slice elemTy) = true)
    (hmeta : p_thin.ptr.metadata = none)
    (hwiden : p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))))
    (hal : p_wide.aligned = p_thin.aligned)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat N) = true)
    (harr_pin : ∀ e, S.get? (L ℓ) = some e → ∃ vs, e.valLlbc = .array vs ∧ vs.length = N) :
    (L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ (.array elemTy N) .Mut)
        (.borrowRes (L ℓ)) ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b') (.ref ρ' (.slice elemTy) .Mut)
        (.borrowRes ℓ_w) :=
  OwnValLoanFrac_unsize_array_to_slice_res env L Γ Γ_symB S γt F ℓ ℓ_w ty_b ty_b' ρ ρ' elemTy N
    p_thin p_wide hunsized hmeta hwiden hal husize harr_pin

end SurfaceCanaries

end Aeneas.IrisWP
