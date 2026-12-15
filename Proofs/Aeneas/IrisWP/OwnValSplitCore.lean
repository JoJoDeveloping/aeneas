/-
  Wave-3A Context Focusing, Shared Reborrowing, Symbolic Coarsening, & Projector Splitting
  (`Aeneas.IrisWP.OwnValSplit`).

  Implements `M45` (`AENEAS_LLBC_PORT_PLAN.md` §4.3 items 5–7, §5.2.2, §7.2, §7.3 row 1)
  over sealed `OwnValLoanFrac` / `OwnValLoanFracList` / `OwnValPlace` (`Aeneas.IrisWP.OwnVal`):
  - **Section 1**: `SymValCtx` occurrence-path routing on `BorShrFracMap`, single-step &
      multi-step 1-hole focus/plug (`OvsCtxPreserves`, `OwnValCtxShape`,
      `OwnValLoanFrac_focus_ctx`), and `OwnValPlace` placed sub-accessors for
      struct/tuple/enum fields, array/slice indices, and pointer dereferences
      (`&mut T`, `&T`, `Box<T>`, `&mut [T]`) using physical `L ℓ`.
-/
import Proofs.Aeneas.IrisWP.OwnVal
import Proofs.Aeneas.Sym.Reorg
import Proofs.Aeneas.Sym.StateRelAndJoin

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

/-! ## Section 1: 1-Hole Context Focus & Plug (`SymValCtx` Decomposition) -/

section CtxRoutingAndListFocus

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_eq_entails {A B : IProp GF} (h : A = B) : A ⊢@{IProp GF} B := by
  rw [h]

/-! ### 1.1 `BorShrFracMap` Path Routing Over `SymValCtx` -/

/-- Canonical `BorShrFracMap` occurrence path from the root of `C : SymValCtx` to its `.hole`. -/
def symValCtxPath : SymValCtx → List Nat
  | .hole => []
  | .tuple pre C _ => pre.length :: symValCtxPath C
  | .variant _ _ _ pre C _ => pre.length :: symValCtxPath C
  | .array _ pre C _ => pre.length :: symValCtxPath C
  | .slice _ pre C _ => pre.length :: symValCtxPath C
  | .box C => 0 :: symValCtxPath C
  | .borrowMut _ C => 0 :: symValCtxPath C
  | .loanShr _ C => 0 :: symValCtxPath C

@[simp] theorem symValCtxPath_hole : symValCtxPath .hole = [] := rfl
@[simp] theorem symValCtxPath_tuple (pre : List SymVal) (C : SymValCtx) (post : List SymVal) :
    symValCtxPath (.tuple pre C post) = pre.length :: symValCtxPath C := rfl
@[simp] theorem symValCtxPath_variant (tid : TypeDeclId) (vid : VariantId) (disc : Int)
    (pre : List SymVal) (C : SymValCtx) (post : List SymVal) :
    symValCtxPath (.variant tid vid disc pre C post) = pre.length :: symValCtxPath C := rfl
@[simp] theorem symValCtxPath_array (elemTy : SymTy) (pre : List SymVal) (C : SymValCtx)
    (post : List SymVal) :
    symValCtxPath (.array elemTy pre C post) = pre.length :: symValCtxPath C := rfl
@[simp] theorem symValCtxPath_slice (elemTy : SymTy) (pre : List SymVal) (C : SymValCtx)
    (post : List SymVal) :
    symValCtxPath (.slice elemTy pre C post) = pre.length :: symValCtxPath C := rfl
@[simp] theorem symValCtxPath_box (C : SymValCtx) :
    symValCtxPath (.box C) = 0 :: symValCtxPath C := rfl
@[simp] theorem symValCtxPath_borrowMut (ℓ : LLBC.Loan) (C : SymValCtx) :
    symValCtxPath (.borrowMut ℓ C) = 0 :: symValCtxPath C := rfl
@[simp] theorem symValCtxPath_loanShr (ℓ : LLBC.Loan) (C : SymValCtx) :
    symValCtxPath (.loanShr ℓ C) = 0 :: symValCtxPath C := rfl

theorem symValCtxPath_comp (C₁ C₂ : SymValCtx) :
    symValCtxPath (C₁.comp C₂) = symValCtxPath C₁ ++ symValCtxPath C₂ := by
  induction C₁ with
  | hole => rfl
  | tuple _ C _ ih | variant _ _ _ _ C _ ih | array _ _ C _ ih | slice _ _ C _ ih
  | box C ih | borrowMut _ C ih | loanShr _ C ih =>
    simp [SymValCtx.comp, symValCtxPath, ih]

/-- Focus `BorShrFracMap` at the `.hole` of `C : SymValCtx`. -/
def BorShrFracMap.atCtx (C : SymValCtx) (F : BorShrFracMap) : BorShrFracMap :=
  F.atPath (symValCtxPath C)

/-- Replace the sub-map at the `.hole` of `C : SymValCtx` with `F_hole`. -/
def BorShrFracMap.plugCtx (C : SymValCtx) (F F_hole : BorShrFracMap) : BorShrFracMap :=
  F.plugPath (symValCtxPath C) F_hole

@[simp] theorem BorShrFracMap.atCtx_hole (F : BorShrFracMap) :
    F.atCtx .hole = F := by
  simp [BorShrFracMap.atCtx]

@[simp] theorem BorShrFracMap.atCtx_comp (C₁ C₂ : SymValCtx) (F : BorShrFracMap) :
    (F.atCtx C₁).atCtx C₂ = F.atCtx (C₁.comp C₂) := by
  simp [BorShrFracMap.atCtx, symValCtxPath_comp]

@[simp] theorem BorShrFracMap.atCtx_tuple (pre : List SymVal) (C : SymValCtx) (post : List SymVal)
    (F : BorShrFracMap) :
    F.atCtx (.tuple pre C post) = (F.atIdx pre.length).atCtx C := by
  cases F; rfl

@[simp] theorem BorShrFracMap.atCtx_variant (tid : TypeDeclId) (vid : VariantId) (disc : Int)
    (pre : List SymVal) (C : SymValCtx) (post : List SymVal) (F : BorShrFracMap) :
    F.atCtx (.variant tid vid disc pre C post) = (F.atIdx pre.length).atCtx C := by
  cases F; rfl

@[simp] theorem BorShrFracMap.atCtx_array (elemTy : SymTy) (pre : List SymVal)
    (C : SymValCtx) (post : List SymVal) (F : BorShrFracMap) :
    F.atCtx (.array elemTy pre C post) = (F.atIdx pre.length).atCtx C := by
  cases F; rfl

@[simp] theorem BorShrFracMap.atCtx_slice (elemTy : SymTy) (pre : List SymVal)
    (C : SymValCtx) (post : List SymVal) (F : BorShrFracMap) :
    F.atCtx (.slice elemTy pre C post) = (F.atIdx pre.length).atCtx C := by
  cases F; rfl

@[simp] theorem BorShrFracMap.atCtx_box (C : SymValCtx) (F : BorShrFracMap) :
    F.atCtx (.box C) = F.atInner.atCtx C := by
  cases F; rfl

@[simp] theorem BorShrFracMap.atCtx_borrowMut (ℓ : LLBC.Loan) (C : SymValCtx) (F : BorShrFracMap) :
    F.atCtx (.borrowMut ℓ C) = F.atInner.atCtx C := by
  cases F; rfl

@[simp] theorem BorShrFracMap.atCtx_loanShr (ℓ : LLBC.Loan) (C : SymValCtx) (F : BorShrFracMap) :
    F.atCtx (.loanShr ℓ C) = F.atInner.atCtx C := by
  cases F; rfl

@[simp] theorem BorShrFracMap.plugCtx_hole (F F_hole : BorShrFracMap) :
    F.plugCtx .hole F_hole = F_hole := by
  cases F_hole; rfl

@[simp] theorem BorShrFracMap.plugCtx_atCtx (C : SymValCtx) (F F_hole : BorShrFracMap) :
    (F.plugCtx C F_hole).atCtx C = F_hole :=
  BorShrFracMap.plugPath_atPath (symValCtxPath C) F F_hole

theorem BorShrFracMap.plugPath_atPath_self (path : List Nat) (F : BorShrFracMap) (p : List Nat)
    (ℓ : LLBC.Loan) :
    (F.plugPath path (F.atPath path)).get? p ℓ = F.get? p ℓ := by
  dsimp only [BorShrFracMap.plugPath, BorShrFracMap.atPath]
  split
  · rename_i h
    have htake : p.take path.length = path := beq_iff_eq.mp h
    calc
      F.get? (path ++ p.drop path.length) ℓ
        = F.get? (p.take path.length ++ p.drop path.length) ℓ := by rw [htake]
      _ = F.get? p ℓ := by rw [List.take_append_drop]
  · rfl

theorem BorShrFracMap.plugCtx_atCtx_self (C : SymValCtx) (F : BorShrFracMap) (p : List Nat)
    (ℓ : LLBC.Loan) :
    (F.plugCtx C (F.atCtx C)).get? p ℓ = F.get? p ℓ :=
  BorShrFracMap.plugPath_atPath_self (symValCtxPath C) F p ℓ

theorem BorShrFracMap.plugPath_cons_atIdx_ne {k j : Nat} (hne : j ≠ k) (path : List Nat)
    (F F_hole : BorShrFracMap) (p : List Nat) (ℓ : LLBC.Loan) :
    ((F.plugPath (k :: path) F_hole).atIdx j).get? p ℓ = (F.atIdx j).get? p ℓ := by
  dsimp only [BorShrFracMap.atIdx, BorShrFracMap.plugPath]
  have hf : ((j :: p).take (k :: path).length == (k :: path)) = false := by
    apply beq_false_of_ne
    intro heq
    have h1 := congrArg List.head? heq
    simp at h1
    exact hne h1
  simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem BorShrFracMap.plugPath_cons_atIdx_eq (k : Nat) (path : List Nat)
    (F F_hole : BorShrFracMap) :
    (F.plugPath (k :: path) F_hole).atIdx k = (F.atIdx k).plugPath path F_hole := by
  apply congrArg BorShrFracMap.mk
  funext p ℓ
  dsimp only [BorShrFracMap.atIdx, BorShrFracMap.plugPath]
  simp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons]
  by_cases h : (p.take path.length == path) = true
  · have heq : p.take path.length = path := beq_iff_eq.mp h
    have hb2 : (k :: p.take path.length == k :: path) = true := by simp [heq]
    simp only [h, hb2, ↓reduceIte]
  · have hf : (p.take path.length == path) = false := Bool.eq_false_iff.mpr h
    have hne : p.take path.length ≠ path := fun heq => h (beq_iff_eq.mpr heq)
    have hb2 : (k :: p.take path.length == k :: path) = false := by
      apply beq_false_of_ne; intro heq; exact hne (List.cons.inj heq).2
    simp only [hf, hb2, Bool.false_eq_true, ↓reduceIte]

theorem BorShrFracMap.plugPath_atIdx_eq_plugCtx (k : Nat) (C : SymValCtx)
    (F F_hole : BorShrFracMap) :
    (F.plugPath (k :: symValCtxPath C) F_hole).atIdx k = (F.atIdx k).plugCtx C F_hole :=
  BorShrFracMap.plugPath_cons_atIdx_eq k (symValCtxPath C) F F_hole

/-! ### 1.2 `OwnValLoanFracList` Length, Split, Congruence, & Single-Step Focus -/

theorem OwnValLoanFracList_length (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (k : Nat)
    (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal) :
    OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊢@{IProp GF}
      ⌜fs.length = τs.length ∧ vs.length = fs.length⌝ := by
  by_cases h : fs.length = τs.length ∧ vs.length = fs.length
  · iintro _; ipureintro; exact h
  · iintro H
    iexfalso
    iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k fs τs vs h).mp
    iexact H

theorem OwnValLoanFracList_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) :
    ∀ {F₁ F₂ : BorShrFracMap} (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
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
      (∀ i, i < fs.length → ∀ p ℓ, F₁.get? ((k + i) :: p) ℓ = F₂.get? ((k + i) :: p) ℓ) →
      OwnValLoanFracList env L₁ Γ₁ Γ_symB₁ S₁ γt F₁ k fs τs vs ⊣⊢@{IProp GF}
        OwnValLoanFracList env L₂ Γ₂ Γ_symB₂ S₂ γt F₂ k fs τs vs
  | F₁, F₂, k, [], [], [], _, _, _, _, _, _ =>
    (OwnValLoanFracList_nil_iff env L₁ Γ₁ Γ_symB₁ S₁ γt F₁ k).trans
      (OwnValLoanFracList_nil_iff env L₂ Γ₂ Γ_symB₂ S₂ γt F₂ k).symm
  | F₁, F₂, k, f :: fs, t :: ts, v :: vs, hL, hΓ, hΓB, hExt, hS, hF => by
    have hhd := OwnValLoanFrac_congr_ctx env γt
      (L₁ := L₁) (L₂ := L₂) (Γ₁ := Γ₁) (Γ₂ := Γ₂)
      (Γ_symB₁ := Γ_symB₁) (Γ_symB₂ := Γ_symB₂) (S₁ := S₁) (S₂ := S₂)
      (F₁ := F₁.atIdx k) (F₂ := F₂.atIdx k) (v_sym := f) (τ := t) (v_llbc := v)
      (hL f (.head _)) (hΓ f (.head _)) (hΓB f (.head _)) (hExt f (.head _)) (hS f (.head _))
      (fun p ℓ => by simpa [BorShrFracMap.atIdx] using hF 0 (by simp) p ℓ)
    have htl := OwnValLoanFracList_congr_ctx env γt (F₁ := F₁) (F₂ := F₂) (k + 1) fs ts vs
      (fun g hg => hL g (.tail _ hg)) (fun g hg => hΓ g (.tail _ hg))
      (fun g hg => hΓB g (.tail _ hg)) (fun g hg => hExt g (.tail _ hg))
      (fun g hg => hS g (.tail _ hg))
      (fun i hi p ℓ => by
        have hstep := hF (i + 1) (by simp; omega) p ℓ
        rw [show k + (i + 1) = k + 1 + i by omega] at hstep
        exact hstep)
    refine (OwnValLoanFracList_cons_iff env L₁ Γ₁ Γ_symB₁ S₁ γt F₁ k f fs t ts v vs).trans ?_
    refine BI.BiEntails.trans (BI.sep_congr hhd htl) ?_
    exact (OwnValLoanFracList_cons_iff env L₂ Γ₂ Γ_symB₂ S₂ γt F₂ k f fs t ts v vs).symm
  | F₁, F₂, k, [], _ :: _, _, _, _, _, _, _, _ | F₁, F₂, k, [], [], _ :: _, _, _, _, _, _, _
  | F₁, F₂, k, _ :: _, [], _, _, _, _, _, _, _ | F₁, F₂, k, _ :: _, _ :: _, [], _, _, _, _, _, _ =>
    (OwnValLoanFracList_mismatch_len_false env L₁ Γ₁ Γ_symB₁ S₁ γt F₁ k _ _ _ (by simp)).trans
      (OwnValLoanFracList_mismatch_len_false env L₂ Γ₂ Γ_symB₂ S₂ γt F₂ k _ _ _ (by simp)).symm

theorem OwnValLoanFracList_append_iff (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) :
    ∀ (k : Nat) (fs₁ fs₂ : List SymVal) (τs₁ τs₂ : List SymTy) (vs₁ vs₂ : List LLBCVal),
      fs₁.length = τs₁.length → vs₁.length = fs₁.length →
      OwnValLoanFracList env L Γ Γ_symB S γt F k (fs₁ ++ fs₂) (τs₁ ++ τs₂) (vs₁ ++ vs₂) ⊣⊢@{IProp GF}
        OwnValLoanFracList env L Γ Γ_symB S γt F k fs₁ τs₁ vs₁ ∗
          OwnValLoanFracList env L Γ Γ_symB S γt F (k + fs₁.length) fs₂ τs₂ vs₂
  | k, [], fs₂, [], τs₂, [], vs₂, _, _ => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    exact ((BI.sep_congr (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F k) .rfl).trans BI.emp_sep).symm
  | _, [], _, _ :: _, _, _, _, hτ, _ => by simp at hτ
  | _, [], _, _, _, _ :: _, _, _, hv => by simp at hv
  | _, _ :: _, _, [], _, _, _, hτ, _ => by simp at hτ
  | _, _ :: _, _, _, _, [], _, _, hv => by simp at hv
  | k, f :: fs₁, fs₂, t :: τs₁, τs₂, v :: vs₁, vs₂, hτ, hv => by
    simp only [List.length_cons, Nat.succ.injEq] at hτ hv
    have ih := OwnValLoanFracList_append_iff env L Γ Γ_symB S γt F (k + 1) fs₁ fs₂ τs₁ τs₂ vs₁ vs₂ hτ hv
    simp only [List.cons_append, List.length_cons]
    refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f (fs₁ ++ fs₂) t (τs₁ ++ τs₂) v (vs₁ ++ vs₂)).trans ?_
    refine (BI.sep_congr .rfl ih).trans ?_
    rw [show k + 1 + fs₁.length = k + (fs₁.length + 1) by omega]
    refine BI.sep_assoc.symm.trans ?_
    exact BI.sep_congr (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs₁ t τs₁ v vs₁).symm .rfl

theorem ovs_splitListAt?_isSome_of_lt {α : Type} :
    ∀ (xs : List α) (n : Nat), n < xs.length → (splitListAt? xs n).isSome = true
  | [], _, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: xs, n + 1, h => by
    have ih := ovs_splitListAt?_isSome_of_lt xs n (by simp at h; omega)
    simp [splitListAt?, ih]

theorem ovs_list_split_append {α : Type} {xs : List α} {n₁ n₂ : Nat}
    (hlen : xs.length = n₁ + 1 + n₂) :
    ∃ pre x post, xs = pre ++ x :: post ∧ pre.length = n₁ ∧ post.length = n₂ := by
  have h1 : n₁ < xs.length := by omega
  obtain ⟨⟨pre, x, post⟩, hy⟩ := Option.isSome_iff_exists.mp (ovs_splitListAt?_isSome_of_lt xs n₁ h1)
  obtain ⟨hxs, hpre⟩ := splitListAt?_eq_some_iff.mp hy
  subst hxs
  simp only [List.length_append, List.length_cons] at hlen
  exact ⟨pre, x, post, rfl, hpre, by omega⟩

/-- Context preservation predicate over a list of sibling `SymVal`s `gs` across `(L, Γ, Γ_symB, S)`. -/
def OvsListCtxPreserves {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (gs : List SymVal)
    (L L' : LLBC.Loan → LLBC.Loan) (Γ Γ' : SymValTypedEnv T GF Eff pc)
    (Γ_symB Γ_symB' : SymBValEnv) (S S' : ShrLoanPin T GF Eff pc) : Prop :=
  (∀ g ∈ gs, ∀ ℓ, g.containsLoan ℓ = true → L' ℓ = L ℓ) ∧
  (∀ g ∈ gs, ∀ σ, g.containsSym σ = true → Γ'.get? σ = Γ.get? σ) ∧
  (∀ g ∈ gs, ∀ σ, g.containsSymB σ = true → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
  (∀ g ∈ gs, ∀ σ e, g.containsSymB σ = true → Γ_symB.get? σ = some e →
    (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L' ℓ = L ℓ) ∧
    (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
      Γ'.get? σ' = Γ.get? σ') ∧
    (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
        e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
      S'.get? (L' ℓ) = S.get? (L ℓ))) ∧
  (∀ g ∈ gs, ∀ ℓ, (g.containsLoanShr ℓ = true ∨ g.containsBorrowShrRes ℓ = true) →
    S'.get? (L' ℓ) = S.get? (L ℓ))

theorem ovsOwnValLoanFracList_focus_at (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (k : Nat)
    (pre : List SymVal) (f : SymVal) (post : List SymVal)
    (τ_pre : List SymTy) (τ_f : SymTy) (τ_post : List SymTy)
    (vs_pre : List LLBCVal) (v_f : LLBCVal) (vs_post : List LLBCVal)
    (hτ : τ_pre.length = pre.length) (hv : vs_pre.length = pre.length) :
    OwnValLoanFracList env L Γ Γ_symB S γt F k (pre ++ f :: post) (τ_pre ++ τ_f :: τ_post)
        (vs_pre ++ v_f :: vs_post) ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx (k + pre.length)) f τ_f v_f ∗
        (OwnValLoanFracList env L Γ Γ_symB S γt F k pre τ_pre vs_pre ∗
         OwnValLoanFracList env L Γ Γ_symB S γt F (k + pre.length + 1) post τ_post vs_post) := by
  refine (OwnValLoanFracList_append_iff env L Γ Γ_symB S γt F k pre (f :: post) τ_pre (τ_f :: τ_post)
    vs_pre (v_f :: vs_post) hτ.symm hv).trans ?_
  refine (BI.sep_congr .rfl (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F (k + pre.length) f post
    τ_f τ_post v_f vs_post)).trans ?_
  isplit
  · iintro ⟨Hpre, Hmid, Hpost⟩
    iframe Hmid Hpre Hpost
  · iintro ⟨Hmid, Hpre, Hpost⟩
    iframe Hpre Hmid Hpost

theorem ovsOwnValLoanFracList_plug_at (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} {Γ Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) {F : BorShrFracMap} (k : Nat)
    (pre : List SymVal) (f' : SymVal) (post : List SymVal)
    (τ_pre : List SymTy) (τ_f : SymTy) (τ_post : List SymTy)
    (vs_pre : List LLBCVal) (v_f' : LLBCVal) (vs_post : List LLBCVal)
    (C : SymValCtx) (F_hole' : BorShrFracMap)
    (hτ : τ_pre.length = pre.length) (hv : vs_pre.length = pre.length)
    (hctx : OvsListCtxPreserves (pre ++ post) L L' Γ Γ' Γ_symB Γ_symB' S S') :
    let F' := F.plugPath ((k + pre.length) :: symValCtxPath C) F_hole'
    OwnValLoanFrac env L' Γ' Γ_symB' S' γt ((F.atIdx (k + pre.length)).plugCtx C F_hole') f' τ_f v_f' -∗
    OwnValLoanFracList env L Γ Γ_symB S γt F k pre τ_pre vs_pre -∗
    OwnValLoanFracList env L Γ Γ_symB S γt F (k + pre.length + 1) post τ_post vs_post -∗
    OwnValLoanFracList env L' Γ' Γ_symB' S' γt F' k (pre ++ f' :: post) (τ_pre ++ τ_f :: τ_post)
      (vs_pre ++ v_f' :: vs_post) := by
  intro F'
  rcases hctx with ⟨hL, hΓ, hΓB, hExt, hS⟩
  iintro Hf Hpre Hpost
  iapply (ovsOwnValLoanFracList_focus_at env L' Γ' Γ_symB' S' γt F' k pre f' post
    τ_pre τ_f τ_post vs_pre v_f' vs_post hτ hv).mpr
  isplitl [Hf]
  · rw [show F'.atIdx (k + pre.length) = (F.atIdx (k + pre.length)).plugCtx C F_hole' from
      BorShrFracMap.plugPath_atIdx_eq_plugCtx (k + pre.length) C F F_hole']
    iexact Hf
  · isplitl [Hpre]
    · iapply (OwnValLoanFracList_congr_ctx env γt k pre τ_pre vs_pre
        (fun g hg ℓ hl => (hL g (List.mem_append_left post hg) ℓ hl).symm)
        (fun g hg σ hs => (hΓ g (List.mem_append_left post hg) σ hs).symm)
        (fun g hg σ hs => (hΓB g (List.mem_append_left post hg) σ hs).symm)
        (fun g hg σ e hs hgB => by
          have ⟨h1, h2, h3⟩ := hExt g (List.mem_append_left post hg) σ e hs hgB
          exact ⟨fun ℓ h => (h1 ℓ h).symm, fun σ' h => (h2 σ' h).symm, fun ℓ h => (h3 ℓ h).symm⟩)
        (fun g hg ℓ ho => (hS g (List.mem_append_left post hg) ℓ ho).symm)
        (fun i _ p ℓ => by
          have hne : k + i ≠ k + pre.length := by omega
          exact (BorShrFracMap.plugPath_cons_atIdx_ne hne (symValCtxPath C) F F_hole' p ℓ).symm)).mp
      iexact Hpre
    · iapply (OwnValLoanFracList_congr_ctx env γt (k + pre.length + 1) post τ_post vs_post
        (fun g hg ℓ hl => (hL g (List.mem_append_right pre hg) ℓ hl).symm)
        (fun g hg σ hs => (hΓ g (List.mem_append_right pre hg) σ hs).symm)
        (fun g hg σ hs => (hΓB g (List.mem_append_right pre hg) σ hs).symm)
        (fun g hg σ e hs hgB => by
          have ⟨h1, h2, h3⟩ := hExt g (List.mem_append_right pre hg) σ e hs hgB
          exact ⟨fun ℓ h => (h1 ℓ h).symm, fun σ' h => (h2 σ' h).symm, fun ℓ h => (h3 ℓ h).symm⟩)
        (fun g hg ℓ ho => (hS g (List.mem_append_right pre hg) ℓ ho).symm)
        (fun i _ p ℓ => by
          have hne : k + pre.length + 1 + i ≠ k + pre.length := by omega
          exact (BorShrFracMap.plugPath_cons_atIdx_ne hne (symValCtxPath C) F F_hole' p ℓ).symm)).mp
      iexact Hpost

theorem ovsOwnValLoanFracList_focus_at0 (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (pre : List SymVal) (f : SymVal) (post : List SymVal)
    (τ_pre : List SymTy) (τ_f : SymTy) (τ_post : List SymTy)
    (vs_pre : List LLBCVal) (v_f : LLBCVal) (vs_post : List LLBCVal)
    (hτ : τ_pre.length = pre.length) (hv : vs_pre.length = pre.length) :
    OwnValLoanFracList env L Γ Γ_symB S γt F 0 (pre ++ f :: post) (τ_pre ++ τ_f :: τ_post)
        (vs_pre ++ v_f :: vs_post) ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) f τ_f v_f ∗
        (OwnValLoanFracList env L Γ Γ_symB S γt F 0 pre τ_pre vs_pre ∗
         OwnValLoanFracList env L Γ Γ_symB S γt F (pre.length + 1) post τ_post vs_post) := by
  simpa only [Nat.zero_add] using
    ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre f post τ_pre τ_f τ_post vs_pre v_f vs_post hτ hv

theorem ovsOwnValLoanFracList_plug_at0 (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} {Γ Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) {F : BorShrFracMap}
    (pre : List SymVal) (f' : SymVal) (post : List SymVal)
    (τ_pre : List SymTy) (τ_f : SymTy) (τ_post : List SymTy)
    (vs_pre : List LLBCVal) (v_f' : LLBCVal) (vs_post : List LLBCVal)
    (C : SymValCtx) (F_hole' : BorShrFracMap)
    (hτ : τ_pre.length = pre.length) (hv : vs_pre.length = pre.length)
    (hctx : OvsListCtxPreserves (pre ++ post) L L' Γ Γ' Γ_symB Γ_symB' S S') :
    let F' := F.plugPath (pre.length :: symValCtxPath C) F_hole'
    OwnValLoanFrac env L' Γ' Γ_symB' S' γt ((F.atIdx pre.length).plugCtx C F_hole') f' τ_f v_f' -∗
    OwnValLoanFracList env L Γ Γ_symB S γt F 0 pre τ_pre vs_pre -∗
    OwnValLoanFracList env L Γ Γ_symB S γt F (pre.length + 1) post τ_post vs_post -∗
    OwnValLoanFracList env L' Γ' Γ_symB' S' γt F' 0 (pre ++ f' :: post) (τ_pre ++ τ_f :: τ_post)
      (vs_pre ++ v_f' :: vs_post) := by
  simpa only [Nat.zero_add] using
    ovsOwnValLoanFracList_plug_at env γt 0 pre f' post τ_pre τ_f τ_post vs_pre v_f' vs_post C F_hole' hτ hv hctx

theorem ovs_pattern_hnot_of_plug {C : SymValCtx} {v_hole : SymVal}
    (hne_hole : C ≠ .hole) (hne_loanShr : ∀ ℓ C', C ≠ .loanShr ℓ C') :
    ∀ t ℓ σ snap, C.plug v_hole ≠ .bot t ∧ C.plug v_hole ≠ .loanMut ℓ t ∧
      C.plug v_hole ≠ .ignored t ∧ C.plug v_hole ≠ .sym σ t ∧
      C.plug v_hole ≠ .symB σ t ∧ C.plug v_hole ≠ .loanShr ℓ snap := by
  intro t ℓ σ snap
  cases C with
  | hole => exact absurd rfl hne_hole
  | loanShr ℓ' C' => exact absurd rfl (hne_loanShr ℓ' C')
  | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ | box _ | borrowMut _ _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; cases h)

theorem ovs_replicate_split {α : Type} (x : α) :
    ∀ n₁ n₂ : Nat, List.replicate (n₁ + 1 + n₂) x = List.replicate n₁ x ++ x :: List.replicate n₂ x
  | 0, n₂ => by rw [Nat.zero_add, Nat.add_comm 1 n₂, List.replicate_succ]; rfl
  | n₁ + 1, n₂ => by
    have ih := ovs_replicate_split x n₁ n₂
    rw [show n₁ + 1 + 1 + n₂ = (n₁ + 1 + n₂) + 1 by omega, List.replicate_succ, ih]
    simp [List.replicate_succ]

/-- Context preservation predicate over `C : SymValCtx` across `(L, Γ, Γ_symB, S)`. -/
def OvsCtxPreserves {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (C : SymValCtx)
    (L L' : LLBC.Loan → LLBC.Loan) (Γ Γ' : SymValTypedEnv T GF Eff pc)
    (Γ_symB Γ_symB' : SymBValEnv) (S S' : ShrLoanPin T GF Eff pc) : Prop :=
  (∀ ℓ, ℓ ∈ loansInCtx C → L' ℓ = L ℓ) ∧
  (∀ σ, σ ∈ symsInCtx C → Γ'.get? σ = Γ.get? σ) ∧
  (∀ σ, σ ∈ symBsInCtx C → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
  (∀ σ e, σ ∈ symBsInCtx C → Γ_symB.get? σ = some e →
    (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L' ℓ = L ℓ) ∧
    (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
      Γ'.get? σ' = Γ.get? σ') ∧
    (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
        e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
      S'.get? (L' ℓ) = S.get? (L ℓ))) ∧
  (∀ ℓ, (ℓ ∈ shrLoansInCtx C ∨ ℓ ∈ shrBorrowsInCtx C ∨ ℓ ∈ resBorrowsInCtx C) →
    S'.get? (L' ℓ) = S.get? (L ℓ))

theorem ovs_list_hctx_of_ctx {pre post : List SymVal} {C : SymValCtx}
    {L L' : LLBC.Loan → LLBC.Loan} {Γ Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc}
    (h : OvsCtxPreserves (.tuple pre C post) L L' Γ Γ' Γ_symB Γ_symB' S S') :
    OvsListCtxPreserves (pre ++ post) L L' Γ Γ' Γ_symB Γ_symB' S S' := by
  rcases h with ⟨hL, hΓ, hΓB, hExt, hS⟩
  have hmem_l : ∀ g ∈ pre ++ post, ∀ {f : SymVal → List Nat} {bm ls : LLBC.Loan → List Nat} {x : Nat},
      x ∈ collectInVal f bm ls g → x ∈ collectInCtx f bm ls (.tuple pre C post) := by
    intro g hg f bm ls x hx
    simp only [collectInCtx, List.append_assoc, List.mem_append, List.mem_flatMap]
    rcases List.mem_append.mp hg with hp | hq
    · exact Or.inl ⟨g, hp, hx⟩
    · exact Or.inr (Or.inr ⟨g, hq, hx⟩)
  refine ⟨fun g hg ℓ hl => hL ℓ (hmem_l g hg ((mem_loansInVal_iff ℓ g).mpr hl)),
    fun g hg σ hs => hΓ σ (hmem_l g hg ((mem_symsInVal_iff σ g).mpr hs)),
    fun g hg σ hs => hΓB σ (hmem_l g hg ((mem_symBsInVal_iff σ g).mpr hs)),
    fun g hg σ e hs hgB => hExt σ e (hmem_l g hg ((mem_symBsInVal_iff σ g).mpr hs)) hgB,
    fun g hg ℓ ho => hS ℓ ?_⟩
  rcases ho with h1 | h2
  · exact Or.inl (hmem_l g hg ((mem_shrLoansInVal_iff ℓ g).mpr h1))
  · rcases (mem_shrOrResBorrowsInVal_iff ℓ g).mpr h2 with h2a | h2b
    · exact Or.inr (Or.inl (hmem_l g hg h2a))
    · exact Or.inr (Or.inr (hmem_l g hg h2b))

theorem ovs_inner_hctx_of_list {pre post : List SymVal} {C : SymValCtx}
    {L L' : LLBC.Loan → LLBC.Loan} {Γ Γ' : SymValTypedEnv T GF Eff pc}
    {Γ_symB Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc}
    (h : OvsCtxPreserves (.tuple pre C post) L L' Γ Γ' Γ_symB Γ_symB' S S') :
    OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S' := by
  rcases h with ⟨hL, hΓ, hΓB, hExt, hS⟩
  have hsub : ∀ {f : SymVal → List Nat} {bm ls : LLBC.Loan → List Nat} {x : Nat},
      x ∈ collectInCtx f bm ls C → x ∈ collectInCtx f bm ls (.tuple pre C post) := by
    intro f bm ls x hx
    simp only [collectInCtx, List.append_assoc, List.mem_append]
    exact Or.inr (Or.inl hx)
  refine ⟨fun ℓ hl => hL ℓ (hsub hl), fun σ hs => hΓ σ (hsub hs),
    fun σ hs => hΓB σ (hsub hs), fun σ e hs => hExt σ e (hsub hs), fun ℓ ho => hS ℓ ?_⟩
  rcases ho with ha | hb | hc
  · exact Or.inl (hsub ha)
  · exact Or.inr (Or.inl (hsub hb))
  · exact Or.inr (Or.inr (hsub hc))

/-! ### 1.3 Single-Step & Multi-Step 1-Hole Focus/Plug (`OwnValCtxShape`, `OwnValLoanFrac_focus_ctx`) -/

/-- Witness relating a 1-hole context `C : SymValCtx` and outer `(τ, v_llbc)` to the focused
    `(τ_sub, v_sub)` and Layer-3 LLBC-value plugger `repl : LLBCVal → LLBCVal`. -/
inductive OwnValCtxShape {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) :
    SymValCtx → SymTy → LLBCVal → SymTy → LLBCVal → (LLBCVal → LLBCVal) → Prop where
  | hole (τ : SymTy) (v_llbc : LLBCVal) :
      OwnValCtxShape env L S .hole τ v_llbc τ v_llbc id
  | pattern {C : SymValCtx} {base : SymTy} {pat : TypePattern} {v_llbc : LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hne_hole : C ≠ .hole) (hne_loanShr : ∀ ℓ C', C ≠ .loanShr ℓ C')
      (hinner : OwnValCtxShape env L S C base v_llbc τ_sub v_sub repl) :
      OwnValCtxShape env L S C (.pattern base pat) v_llbc τ_sub v_sub repl
  | tuple {pre post : List SymVal} {C : SymValCtx}
      {τ_pre : List SymTy} {τ_mid : SymTy} {τ_post : List SymTy}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hτ_pre : τ_pre.length = pre.length) (hτ_post : τ_post.length = post.length)
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : OwnValCtxShape env L S C τ_mid v_mid τ_sub v_sub repl) :
      OwnValCtxShape env L S (.tuple pre C post) (.tuple (τ_pre ++ τ_mid :: τ_post))
        (.tuple (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .tuple (vs_pre ++ repl u :: vs_post))
  | struct {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
      {trs : List SymTraitRef} {pre post : List SymVal} {C : SymValCtx}
      {τ_pre : List SymTy} {τ_mid : SymTy} {τ_post : List SymTy}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hstruct : structFieldSymTys? env.krate id rs ts cs trs = some (τ_pre ++ τ_mid :: τ_post))
      (hτ_pre : τ_pre.length = pre.length) (hτ_post : τ_post.length = post.length)
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : OwnValCtxShape env L S C τ_mid v_mid τ_sub v_sub repl) :
      OwnValCtxShape env L S (.tuple pre C post) (.adt id rs ts cs trs)
        (.tuple (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .tuple (vs_pre ++ repl u :: vs_post))
  | variant {tyId : TypeDeclId} {vid : VariantId} {disc : Int}
      {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {pre post : List SymVal} {C : SymValCtx}
      {τ_pre : List SymTy} {τ_mid : SymTy} {τ_post : List SymTy}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (henum : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs =
        some (τ_pre ++ τ_mid :: τ_post))
      (hτ_pre : τ_pre.length = pre.length) (hτ_post : τ_post.length = post.length)
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : OwnValCtxShape env L S C τ_mid v_mid τ_sub v_sub repl) :
      OwnValCtxShape env L S (.variant tyId vid disc pre C post) (.adt tyId rs ts cs trs)
        (.variant disc (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .variant disc (vs_pre ++ repl u :: vs_post))
  | array {elemTy elemTy' : SymTy} {pre post : List SymVal} {C : SymValCtx}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : OwnValCtxShape env L S C elemTy' v_mid τ_sub v_sub repl) :
      OwnValCtxShape env L S (.array elemTy pre C post)
        (.array elemTy' (pre.length + 1 + post.length))
        (.array (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .array (vs_pre ++ repl u :: vs_post))
  | slice {elemTy elemTy' : SymTy} {pre post : List SymVal} {C : SymValCtx}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : OwnValCtxShape env L S C elemTy' v_mid τ_sub v_sub repl) :
      OwnValCtxShape env L S (.slice elemTy pre C post) (.slice elemTy')
        (.slice (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .slice (vs_pre ++ repl u :: vs_post))
  | box {C : SymValCtx} {innerTy : SymTy} {p_heap : MrPlace} {inner_v : LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hinner : OwnValCtxShape env L S C innerTy inner_v τ_sub v_sub repl) :
      OwnValCtxShape env L S (.box C) (.box innerTy) (.box p_heap inner_v) τ_sub v_sub
        (fun u => .box p_heap (repl u))
  | borrowMut {ℓ : LLBC.Loan} {C : SymValCtx} {ρ : RegionVar} {innerTy : SymTy}
      {v_in : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hsized : isUnsizedTarget env innerTy = false)
      (hinner : OwnValCtxShape env L S C innerTy v_in τ_sub v_sub repl) :
      OwnValCtxShape env L S (.borrowMut ℓ C) (.ref ρ innerTy .Mut) (.borrowMut (L ℓ) v_in)
        τ_sub v_sub (fun u => .borrowMut (L ℓ) (repl u))
  | loanShrUnpinned {ℓ : LLBC.Loan} {C : SymValCtx} {τ : SymTy} {u_snap : LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hunpinned : S.get? (L ℓ) = none)
      (hinner : OwnValCtxShape env L S C τ u_snap τ_sub v_sub repl) :
      OwnValCtxShape env L S (.loanShr ℓ C) τ (.loanShr (L ℓ) u_snap) τ_sub v_sub
        (fun u => .loanShr (L ℓ) (repl u))

/-- Primary 1-hole focus & magic-wand plug theorem for `OwnValLoanFrac` across any `OwnValCtxShape`,
    allowing monotonic extension of `(L, Γ, Γ_symB, S)` on fresh IDs and local update of `F_hole'`. -/
theorem OwnValLoanFrac_focus_ctx {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal}
    {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hshape : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl) :
    ∀ (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal),
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ (repl v_sub')) := by
  induction hshape with
  | hole τ v_llbc =>
    intro Γ Γ_symB γt F v_hole
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole, BorShrFracMap.plugCtx_hole]
    iintro H
    isplitl [H]; · iexact H
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' _ H'
    dsimp only [id]; iexact H'
  | @pattern C_p base pat v_llbc τ_sub v_sub repl hne_hole hne_loanShr hinner ih =>
    intro Γ Γ_symB γt F v_hole
    have hnot := ovs_pattern_hnot_of_plug (v_hole := v_hole) hne_hole hne_loanShr
    refine (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C_p.plug v_hole) base pat v_llbc hnot).1.trans ?_
    refine (ih Γ Γ_symB γt F v_hole).trans ?_
    iintro ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hsub'
    have hnot' := ovs_pattern_hnot_of_plug (v_hole := v_hole') hne_hole hne_loanShr
    iapply (OwnValLoanFrac_pattern_iff env L' Γ' Γ_symB' S' γt (F.plugCtx C_p F_hole') (C_p.plug v_hole') _ _ _ hnot').2
    ihave Hout := Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub'
    iapply Hout
    · ipureintro; exact hctx
    · iexact Hsub'
  | @tuple pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post τ_sub v_sub repl
      hτ_pre hτ_post hvs_pre hvs_post hinner ih =>
    intro Γ Γ_symB γt F v_hole
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_tuple]
    refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post)
      (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post)).1.trans ?_
    iintro ⟨_, Hlist⟩
    icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
      τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
    irevert Hmid Hpost; rw [Nat.zero_add]; iintro Hmid Hpost
    icases (ih Γ Γ_symB γt (F.atIdx pre.length) v_hole) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hsub'
    have hlist_ctx := ovs_list_hctx_of_ctx hctx
    have hctx_in := ovs_inner_hctx_of_list hctx
    ihave Hmid_w := Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub'
    have hlen_all : (pre ++ C_i.plug v_hole' :: post).length = (τ_pre ++ τ_mid :: τ_post).length ∧
        (vs_pre ++ repl v_sub' :: vs_post).length = (pre ++ C_i.plug v_hole' :: post).length := by
      simp [hτ_pre, hτ_post, hvs_pre, hvs_post]
    iapply (OwnValLoanFrac_tuple_iff env L' Γ' Γ_symB' S' γt (F.plugCtx (.tuple pre C_i post) F_hole')
      (pre ++ C_i.plug v_hole' :: post) (τ_pre ++ τ_mid :: τ_post)
      (vs_pre ++ repl v_sub' :: vs_post)).mpr
    isplitr; · ipureintro; exact hlen_all
    have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre (C_i.plug v_hole') post
      τ_pre τ_mid τ_post vs_pre (repl v_sub') vs_post C_i F_hole' hτ_pre hvs_pre hlist_ctx
    rw [Nat.zero_add] at hplug
    dsimp only [BorShrFracMap.plugCtx, symValCtxPath]
    iapply hplug $$ [Hmid_w Hsub'] Hpre Hpost
    irevert Hmid_w; dsimp only [BorShrFracMap.plugCtx]; iintro Hmid_w
    iapply Hmid_w
    · ipureintro; exact hctx_in
    · iexact Hsub'
  | @struct id rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post τ_sub v_sub repl
      hstruct hτ_pre hτ_post hvs_pre hvs_post hinner ih =>
    intro Γ Γ_symB γt F v_hole
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_tuple]
    refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) id rs ts cs trs
      (vs_pre ++ v_mid :: vs_post) hstruct).1.trans ?_
    iintro ⟨_, Hlist⟩
    icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
      τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
    irevert Hmid Hpost; rw [Nat.zero_add]; iintro Hmid Hpost
    icases (ih Γ Γ_symB γt (F.atIdx pre.length) v_hole) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hsub'
    have hlist_ctx := ovs_list_hctx_of_ctx hctx
    have hctx_in := ovs_inner_hctx_of_list hctx
    ihave Hmid_w := Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub'
    have hlen_all : (pre ++ C_i.plug v_hole' :: post).length = (τ_pre ++ τ_mid :: τ_post).length ∧
        (vs_pre ++ repl v_sub' :: vs_post).length = (pre ++ C_i.plug v_hole' :: post).length := by
      simp [hτ_pre, hτ_post, hvs_pre, hvs_post]
    iapply (OwnValLoanFrac_struct_iff env L' Γ' Γ_symB' S' γt (F.plugCtx (.tuple pre C_i post) F_hole')
      (pre ++ C_i.plug v_hole' :: post) id rs ts cs trs (vs_pre ++ repl v_sub' :: vs_post) hstruct).mpr
    isplitr; · ipureintro; exact hlen_all
    have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre (C_i.plug v_hole') post
      τ_pre τ_mid τ_post vs_pre (repl v_sub') vs_post C_i F_hole' hτ_pre hvs_pre hlist_ctx
    rw [Nat.zero_add] at hplug
    dsimp only [BorShrFracMap.plugCtx, symValCtxPath]
    iapply hplug $$ [Hmid_w Hsub'] Hpre Hpost
    irevert Hmid_w; dsimp only [BorShrFracMap.plugCtx]; iintro Hmid_w
    iapply Hmid_w; · { ipureintro; exact hctx_in }; · iexact Hsub'
  | @variant tyId vid disc rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post
      τ_sub v_sub repl henum hτ_pre hτ_post hvs_pre hvs_post hinner ih =>
    intro Γ Γ_symB γt F v_hole
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_variant]
    refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc (pre ++ C_i.plug v_hole :: post)
      rs ts cs trs (vs_pre ++ v_mid :: vs_post) henum).1.trans ?_
    iintro ⟨_, Hlist⟩
    icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
      τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
    irevert Hmid Hpost; rw [Nat.zero_add]; iintro Hmid Hpost
    icases (ih Γ Γ_symB γt (F.atIdx pre.length) v_hole) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hsub'
    have hlist_ctx := ovs_list_hctx_of_ctx (pre := pre) (C := C_i) (post := post)
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
    have hctx_in := ovs_inner_hctx_of_list (pre := pre) (C := C_i) (post := post)
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
    ihave Hmid_w := Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub'
    have hlen_all : (pre ++ C_i.plug v_hole' :: post).length = (τ_pre ++ τ_mid :: τ_post).length ∧
        (vs_pre ++ repl v_sub' :: vs_post).length = (pre ++ C_i.plug v_hole' :: post).length := by
      simp [hτ_pre, hτ_post, hvs_pre, hvs_post]
    iapply (OwnValLoanFrac_variant_iff env L' Γ' Γ_symB' S' γt (F.plugCtx (.variant tyId vid disc pre C_i post) F_hole')
      tyId vid disc (pre ++ C_i.plug v_hole' :: post) rs ts cs trs (vs_pre ++ repl v_sub' :: vs_post) henum).mpr
    isplitr; · ipureintro; exact hlen_all
    have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre (C_i.plug v_hole') post
      τ_pre τ_mid τ_post vs_pre (repl v_sub') vs_post C_i F_hole' hτ_pre hvs_pre hlist_ctx
    rw [Nat.zero_add] at hplug
    dsimp only [BorShrFracMap.plugCtx, symValCtxPath]
    iapply hplug $$ [Hmid_w Hsub'] Hpre Hpost
    irevert Hmid_w; dsimp only [BorShrFracMap.plugCtx]; iintro Hmid_w
    iapply Hmid_w; · { ipureintro; exact hctx_in }; · iexact Hsub'
  | @array elemTy elemTy' pre post C_i vs_pre v_mid vs_post τ_sub v_sub repl
      hvs_pre hvs_post hinner ih =>
    intro Γ Γ_symB γt F v_hole
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_array]
    refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' (pre ++ C_i.plug v_hole :: post)
      (pre.length + 1 + post.length) (vs_pre ++ v_mid :: vs_post)).1.trans ?_
    have hlen_rep : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
    rw [hlen_rep, ovs_replicate_split elemTy' pre.length post.length]
    iintro ⟨_, Hlist⟩
    icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
      (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre v_mid vs_post (by simp) hvs_pre).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
    irevert Hmid Hpost; rw [Nat.zero_add]; iintro Hmid Hpost
    icases (ih Γ Γ_symB γt (F.atIdx pre.length) v_hole) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hsub'
    have hlist_ctx := ovs_list_hctx_of_ctx (pre := pre) (C := C_i) (post := post)
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
    have hctx_in := ovs_inner_hctx_of_list (pre := pre) (C := C_i) (post := post)
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
    ihave Hmid_w := Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub'
    have hlen_all : (pre ++ C_i.plug v_hole' :: post).length = pre.length + 1 + post.length ∧
        (vs_pre ++ repl v_sub' :: vs_post).length = (pre ++ C_i.plug v_hole' :: post).length := by
      simp [hvs_pre, hvs_post]; omega
    iapply (OwnValLoanFrac_array_iff env L' Γ' Γ_symB' S' γt (F.plugCtx (.array elemTy pre C_i post) F_hole')
      elemTy elemTy' (pre ++ C_i.plug v_hole' :: post) (pre.length + 1 + post.length)
      (vs_pre ++ repl v_sub' :: vs_post)).mpr
    isplitr; · ipureintro; exact hlen_all
    rw [hlen_all.1, ovs_replicate_split elemTy' pre.length post.length]
    have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre (C_i.plug v_hole') post
      (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre (repl v_sub') vs_post C_i F_hole' (by simp) hvs_pre hlist_ctx
    rw [Nat.zero_add] at hplug
    dsimp only [BorShrFracMap.plugCtx, symValCtxPath]
    iapply hplug $$ [Hmid_w Hsub'] Hpre Hpost
    irevert Hmid_w; dsimp only [BorShrFracMap.plugCtx]; iintro Hmid_w
    iapply Hmid_w; · { ipureintro; exact hctx_in }; · iexact Hsub'
  | @slice elemTy elemTy' pre post C_i vs_pre v_mid vs_post τ_sub v_sub repl
      hvs_pre hvs_post hinner ih =>
    intro Γ Γ_symB γt F v_hole
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_slice]
    refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' (pre ++ C_i.plug v_hole :: post)
      (vs_pre ++ v_mid :: vs_post)).1.trans ?_
    have hlen_rep : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
    rw [hlen_rep, ovs_replicate_split elemTy' pre.length post.length]
    iintro ⟨_, Hlist⟩
    icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
      (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre v_mid vs_post (by simp) hvs_pre).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
    irevert Hmid Hpost; rw [Nat.zero_add]; iintro Hmid Hpost
    icases (ih Γ Γ_symB γt (F.atIdx pre.length) v_hole) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hsub'
    have hlist_ctx := ovs_list_hctx_of_ctx (pre := pre) (C := C_i) (post := post)
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
    have hctx_in := ovs_inner_hctx_of_list (pre := pre) (C := C_i) (post := post)
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
    ihave Hmid_w := Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub'
    have hlen_all : (vs_pre ++ repl v_sub' :: vs_post).length = (pre ++ C_i.plug v_hole' :: post).length := by
      simp [hvs_pre, hvs_post]
    have hlen_rep' : (pre ++ C_i.plug v_hole' :: post).length = pre.length + 1 + post.length := by simp; omega
    iapply (OwnValLoanFrac_slice_iff env L' Γ' Γ_symB' S' γt (F.plugCtx (.slice elemTy pre C_i post) F_hole')
      elemTy elemTy' (pre ++ C_i.plug v_hole' :: post) (vs_pre ++ repl v_sub' :: vs_post)).mpr
    isplitr; · ipureintro; exact hlen_all
    rw [hlen_rep', ovs_replicate_split elemTy' pre.length post.length]
    have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre (C_i.plug v_hole') post
      (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre (repl v_sub') vs_post C_i F_hole' (by simp) hvs_pre hlist_ctx
    rw [Nat.zero_add] at hplug
    dsimp only [BorShrFracMap.plugCtx, symValCtxPath]
    iapply hplug $$ [Hmid_w Hsub'] Hpre Hpost
    irevert Hmid_w; dsimp only [BorShrFracMap.plugCtx]; iintro Hmid_w
    iapply Hmid_w; · { ipureintro; exact hctx_in }; · iexact Hsub'
  | @box C_i innerTy p_heap inner_v τ_sub v_sub repl hinner ih =>
    intro Γ Γ_symB γt F v_hole
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_box]
    refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_heap inner_v).1.trans ?_
    refine (ih Γ Γ_symB γt F.atInner v_hole).trans ?_
    iintro ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hsub'
    iapply (OwnValLoanFrac_box_iff env L' Γ' Γ_symB' S' γt (F.plugCtx (.box C_i) F_hole')
      (C_i.plug v_hole') innerTy p_heap (repl v_sub')).2
    ihave Hw := Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub'
    have hfg : (F.plugCtx (.box C_i) F_hole').atInner = F.atInner.plugCtx C_i F_hole' := by
      simpa [BorShrFracMap.atInner, BorShrFracMap.plugCtx] using
        BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 C_i F F_hole'
    rw [hfg]
    iapply Hw
    · ipureintro; exact hctx
    · iexact Hsub'
  | @borrowMut ℓ C_i ρ innerTy v_in τ_sub v_sub repl hsized hinner ih =>
    intro Γ Γ_symB γt F v_hole
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_borrowMut]
    refine (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) ρ
      innerTy (.borrowMut (L ℓ) v_in) hsized).1.trans ?_
    iintro ⟨%v_in', %heq, Hmid⟩
    obtain rfl := (LLBCVal.borrowMut.inj heq).2
    icases (ih Γ Γ_symB γt F.atInner v_hole) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hsub'
    have hLℓ : L' ℓ = L ℓ := hctx.1 ℓ (by simp [loansInCtx, collectInCtx])
    have hctx_in : OvsCtxPreserves C_i L L' Γ Γ' Γ_symB Γ_symB' S S' :=
      ⟨fun ℓ' hl => hctx.1 ℓ' (by simp [loansInCtx, collectInCtx, hl]),
       hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
    iapply (OwnValLoanFrac_borrowMut_sized_iff env L' Γ' Γ_symB' S' γt (F.plugCtx (.borrowMut ℓ C_i) F_hole')
      ℓ (C_i.plug v_hole') ρ innerTy (.borrowMut (L ℓ) (repl v_sub')) hsized).2
    iexists (repl v_sub'); isplitr; · ipureintro; exact congrArg (fun x => LLBCVal.borrowMut x (repl v_sub')) hLℓ.symm
    ihave Hw := Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub'
    have hfg : (F.plugCtx (.borrowMut ℓ C_i) F_hole').atInner = F.atInner.plugCtx C_i F_hole' := by
      simpa [BorShrFracMap.atInner, BorShrFracMap.plugCtx] using
        BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 C_i F F_hole'
    rw [hfg]
    iapply Hw
    · ipureintro; exact hctx_in
    · iexact Hsub'
  | @loanShrUnpinned ℓ C_i τ u_snap τ_sub v_sub repl hunpinned hinner ih =>
    intro Γ Γ_symB γt F v_hole
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_loanShr]
    refine (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) τ
      (.loanShr (L ℓ) u_snap) hunpinned).1.trans ?_
    iintro ⟨%u', %heq, Hmid⟩
    obtain rfl := (LLBCVal.loanShr.inj heq).2
    icases (ih Γ Γ_symB γt F.atInner v_hole) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hsub'
    have hLℓ : L' ℓ = L ℓ := hctx.1 ℓ (by simp [loansInCtx, collectInCtx])
    have hSℓ : S'.get? (L' ℓ) = none := by
      have heqS := hctx.2.2.2.2 ℓ (Or.inl (by simp [shrLoansInCtx, collectInCtx]))
      exact heqS.trans hunpinned
    have hctx_in : OvsCtxPreserves C_i L L' Γ Γ' Γ_symB Γ_symB' S S' := by
      refine ⟨fun ℓ' hl => hctx.1 ℓ' (by simp [loansInCtx, collectInCtx, hl]),
        hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, fun ℓ' ho => hctx.2.2.2.2 ℓ' ?_⟩
      rcases ho with h1 | h2 | h3
      · exact Or.inl (by simp [shrLoansInCtx, collectInCtx, h1])
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    iapply (OwnValLoanFrac_loanShr_unfolded_iff env L' Γ' Γ_symB' S' γt (F.plugCtx (.loanShr ℓ C_i) F_hole')
      ℓ (C_i.plug v_hole') τ (.loanShr (L ℓ) (repl v_sub')) hSℓ).2
    iexists (repl v_sub'); isplitr; · ipureintro; exact congrArg (fun x => LLBCVal.loanShr x (repl v_sub')) hLℓ.symm
    ihave Hw := Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub'
    have hfg : (F.plugCtx (.loanShr ℓ C_i) F_hole').atInner = F.atInner.plugCtx C_i F_hole' := by
      simpa [BorShrFracMap.atInner, BorShrFracMap.plugCtx] using
        BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 C_i F F_hole'
    rw [hfg]
    iapply Hw
    · ipureintro; exact hctx_in
    · iexact Hsub'

end CtxRoutingAndListFocus

section CtxCorollaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Packaged 1-hole focus/plug specialization preserving `(L, Γ, Γ_symB, S, F)` in-place. -/
theorem OwnValLoanFrac_focus_ctx_same {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {S : ShrLoanPin T GF Eff pc} {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal}
    {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hshape : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
      (∀ (v_hole' : SymVal) (v_sub' : LLBCVal),
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole' τ_sub v_sub' -∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole') τ (repl v_sub')) := by
  iintro H
  icases (OwnValLoanFrac_focus_ctx hshape Γ Γ_symB γt F v_hole) $$ H with ⟨Hsub, Hwand⟩
  isplitl [Hsub]; · iexact Hsub
  iintro %v_hole' %v_sub' Hsub'
  iapply (OwnValLoanFrac_fracMap_ext env L Γ Γ_symB S γt (C.plug v_hole') τ (repl v_sub')
    (BorShrFracMap.plugCtx_atCtx_self C F)).mp
  ihave Hw := Hwand $$ %L %Γ %Γ_symB %S %(F.atCtx C) %v_hole' %v_sub'
  iapply Hw
  · ipureintro; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  · iexact Hsub'

/-- 1-hole focus/plug specialization allowing fresh insertion into `Γ` (`σ_new ∉ symsInCtx C`). -/
theorem OwnValLoanFrac_focus_ctx_insertSym {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal}
    {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hshape : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal)
    {σ_new : SymId} (H_new : HiTyRel T GF Eff pc) (a_new : H_new.HiTy)
    (hfresh : σ_new ∉ symsInCtx C)
    (hfresh_symB : ∀ σ e, σ ∈ symBsInCtx C → Γ_symB.get? σ = some e →
      e.valSym.containsSym σ_new = false ∧ e.inner.containsPlainSym σ_new = false) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
      (∀ (v_hole' : SymVal) (v_sub' : LLBCVal),
        OwnValLoanFrac env L (Γ.insert σ_new H_new a_new) Γ_symB S γt (F.atCtx C) v_hole' τ_sub v_sub' -∗
        OwnValLoanFrac env L (Γ.insert σ_new H_new a_new) Γ_symB S γt F (C.plug v_hole') τ (repl v_sub')) := by
  iintro H
  icases (OwnValLoanFrac_focus_ctx hshape Γ Γ_symB γt F v_hole) $$ H with ⟨Hsub, Hwand⟩
  isplitl [Hsub]; · iexact Hsub
  iintro %v_hole' %v_sub' Hsub'
  have hctx : OvsCtxPreserves C L L Γ (Γ.insert σ_new H_new a_new) Γ_symB Γ_symB S S := by
    refine ⟨fun _ _ => rfl, fun σ hs => ?_, fun _ _ => rfl,
      fun σ e hs hgB => ⟨fun _ _ => rfl, fun σ' hs' => ?_, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    · have hne : σ ≠ σ_new := fun heq => hfresh (heq ▸ hs)
      exact SymValTypedEnv.get?_insert_ne Γ hne H_new a_new
    · have hne : σ' ≠ σ_new := by
        intro heq; subst heq
        have hfr := hfresh_symB σ e hs hgB
        rcases hs' with h1 | h2
        · rw [hfr.1] at h1; cases h1
        · rw [hfr.2] at h2; cases h2
      exact SymValTypedEnv.get?_insert_ne Γ hne H_new a_new
  iapply (OwnValLoanFrac_fracMap_ext env L (Γ.insert σ_new H_new a_new) Γ_symB S γt
    (C.plug v_hole') τ (repl v_sub') (BorShrFracMap.plugCtx_atCtx_self C F)).mp
  ihave Hw := Hwand $$ %L %(Γ.insert σ_new H_new a_new) %Γ_symB %S %(F.atCtx C) %v_hole' %v_sub'
  iapply Hw
  · ipureintro; exact hctx
  · iexact Hsub'

/-- 1-hole focus/plug specialization allowing fresh insertion into `Γ_symB` (`σ_new ∉ symBsInCtx C`). -/
theorem OwnValLoanFrac_focus_ctx_insertSymB {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal}
    {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hshape : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal)
    {σ_new : SymId} (e_new : SymBValEntry)
    (hfresh : σ_new ∉ symBsInCtx C) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
      (∀ (v_hole' : SymVal) (v_sub' : LLBCVal),
        OwnValLoanFrac env L Γ (Γ_symB.insert σ_new e_new) S γt (F.atCtx C) v_hole' τ_sub v_sub' -∗
        OwnValLoanFrac env L Γ (Γ_symB.insert σ_new e_new) S γt F (C.plug v_hole') τ (repl v_sub')) := by
  iintro H
  icases (OwnValLoanFrac_focus_ctx hshape Γ Γ_symB γt F v_hole) $$ H with ⟨Hsub, Hwand⟩
  isplitl [Hsub]; · iexact Hsub
  iintro %v_hole' %v_sub' Hsub'
  have hctx : OvsCtxPreserves C L L Γ Γ Γ_symB (Γ_symB.insert σ_new e_new) S S := by
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun σ hs => ?_,
      fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have hne : σ ≠ σ_new := fun heq => hfresh (heq ▸ hs)
    exact SymBValEnv.get?_insert_ne Γ_symB hne e_new
  iapply (OwnValLoanFrac_fracMap_ext env L Γ (Γ_symB.insert σ_new e_new) S γt
    (C.plug v_hole') τ (repl v_sub') (BorShrFracMap.plugCtx_atCtx_self C F)).mp
  ihave Hw := Hwand $$ %L %Γ %(Γ_symB.insert σ_new e_new) %S %(F.atCtx C) %v_hole' %v_sub'
  iapply Hw
  · ipureintro; exact hctx
  · iexact Hsub'

theorem ovs_containsLoanShr_imp_hasLoans {v : SymVal} {ℓ : LLBC.Loan}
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

theorem ovs_mem_loansInCtx_of_shr {ℓ : LLBC.Loan} :
    ∀ (C : SymValCtx),
      (ℓ ∈ shrLoansInCtx C ∨ ℓ ∈ shrBorrowsInCtx C ∨ ℓ ∈ resBorrowsInCtx C) →
      ℓ ∈ loansInCtx C
  | .hole, h => by simp [shrLoansInCtx, shrBorrowsInCtx, resBorrowsInCtx, collectInCtx] at h
  | .tuple pre C post, h | .variant _ _ _ pre C post, h
  | .array _ pre C post, h | .slice _ pre C post, h => by
    have hval : ∀ g : SymVal,
        (ℓ ∈ shrLoansInVal g ∨ ℓ ∈ shrBorrowsInVal g ∨ ℓ ∈ resBorrowsInVal g) →
        ℓ ∈ loansInVal g := fun g hg => by
      rw [mem_loansInVal_iff]
      rcases hg with h1 | h2
      · exact SymVal.containsLoan_of_containsLoanShr ((mem_shrLoansInVal_iff ℓ g).mp h1)
      · exact SymVal.containsLoan_of_containsBorrowShrRes ((mem_shrOrResBorrowsInVal_iff ℓ g).mp h2)
    simp only [shrLoansInCtx, shrBorrowsInCtx, resBorrowsInCtx, loansInCtx, collectInCtx,
      List.append_assoc, List.mem_append, List.mem_flatMap] at h ⊢
    rcases h with h1 | h2 | h3
    · rcases h1 with ⟨g, hg, hm⟩ | hm | ⟨g, hg, hm⟩
      · exact Or.inl ⟨g, hg, hval g (Or.inl hm)⟩
      · exact Or.inr (Or.inl (ovs_mem_loansInCtx_of_shr C (Or.inl hm)))
      · exact Or.inr (Or.inr ⟨g, hg, hval g (Or.inl hm)⟩)
    · rcases h2 with ⟨g, hg, hm⟩ | hm | ⟨g, hg, hm⟩
      · exact Or.inl ⟨g, hg, hval g (Or.inr (Or.inl hm))⟩
      · exact Or.inr (Or.inl (ovs_mem_loansInCtx_of_shr C (Or.inr (Or.inl hm))))
      · exact Or.inr (Or.inr ⟨g, hg, hval g (Or.inr (Or.inl hm))⟩)
    · rcases h3 with ⟨g, hg, hm⟩ | hm | ⟨g, hg, hm⟩
      · exact Or.inl ⟨g, hg, hval g (Or.inr (Or.inr hm))⟩
      · exact Or.inr (Or.inl (ovs_mem_loansInCtx_of_shr C (Or.inr (Or.inr hm))))
      · exact Or.inr (Or.inr ⟨g, hg, hval g (Or.inr (Or.inr hm))⟩)
  | .box C, h => by
    dsimp only [shrLoansInCtx, shrBorrowsInCtx, resBorrowsInCtx, loansInCtx, collectInCtx] at h ⊢
    rcases h with h1 | h2 | h3
    · exact ovs_mem_loansInCtx_of_shr C (Or.inl h1)
    · exact ovs_mem_loansInCtx_of_shr C (Or.inr (Or.inl h2))
    · exact ovs_mem_loansInCtx_of_shr C (Or.inr (Or.inr h3))
  | .borrowMut _ C, h => by
    dsimp only [shrLoansInCtx, shrBorrowsInCtx, resBorrowsInCtx, loansInCtx, collectInCtx] at h ⊢
    rcases h with h1 | h2 | h3
    · exact List.mem_cons_of_mem _ (ovs_mem_loansInCtx_of_shr C (Or.inl h1))
    · exact List.mem_cons_of_mem _ (ovs_mem_loansInCtx_of_shr C (Or.inr (Or.inl h2)))
    · exact List.mem_cons_of_mem _ (ovs_mem_loansInCtx_of_shr C (Or.inr (Or.inr h3)))
  | .loanShr ℓ' C, h => by
    dsimp only [shrLoansInCtx, shrBorrowsInCtx, resBorrowsInCtx, loansInCtx, collectInCtx] at h ⊢
    rcases h with h1 | h2 | h3
    · rcases List.mem_cons.mp h1 with heq | h1'
      · rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ovs_mem_loansInCtx_of_shr C (Or.inl h1'))
    · exact List.mem_cons_of_mem _ (ovs_mem_loansInCtx_of_shr C (Or.inr (Or.inl h2)))
    · exact List.mem_cons_of_mem _ (ovs_mem_loansInCtx_of_shr C (Or.inr (Or.inr h3)))

/-- 1-hole focus/plug specialization allowing fresh pinning in `S` at `ℓ_phys` and fresh `L'` update. -/
theorem OwnValLoanFrac_focus_ctx_insertPin {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal}
    {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hshape : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal)
    {ℓ_phys : LLBC.Loan} (L' : LLBC.Loan → LLBC.Loan) (S' : ShrLoanPin T GF Eff pc)
    (hL_ctx : ∀ ℓ, ℓ ∈ loansInCtx C → L' ℓ = L ℓ)
    (hL_symB : ∀ σ e, σ ∈ symBsInCtx C → Γ_symB.get? σ = some e →
      ∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L' ℓ = L ℓ)
    (hS_ne : ∀ ℓ_p, ℓ_p ≠ ℓ_phys → S'.get? ℓ_p = S.get? ℓ_p)
    (hfresh : ∀ ℓ, L ℓ = ℓ_phys → ℓ ∉ shrLoansInCtx C ∧ ℓ ∉ shrBorrowsInCtx C ∧ ℓ ∉ resBorrowsInCtx C)
    (hfresh_symB : ∀ σ e, σ ∈ symBsInCtx C → Γ_symB.get? σ = some e →
      ∀ ℓ, L ℓ = ℓ_phys →
        e.valSym.containsBorrowShrRes ℓ = false ∧ e.inner.containsBorrowShrRes ℓ = false) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
      (∀ (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
        OwnValLoanFrac env L' Γ Γ_symB S' γt F_hole' v_hole' τ_sub v_sub' -∗
        OwnValLoanFrac env L' Γ Γ_symB S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ (repl v_sub')) := by
  iintro H
  icases (OwnValLoanFrac_focus_ctx hshape Γ Γ_symB γt F v_hole) $$ H with ⟨Hsub, Hwand⟩
  isplitl [Hsub]; · iexact Hsub
  iintro %F_hole' %v_hole' %v_sub' Hsub'
  have hctx : OvsCtxPreserves C L L' Γ Γ Γ_symB Γ_symB S S' := by
    refine ⟨hL_ctx, fun _ _ => rfl, fun _ _ => rfl, fun σ e hs hgB => ⟨hL_symB σ e hs hgB, fun _ _ => rfl, fun ℓ ho => ?_⟩,
      fun ℓ ho => ?_⟩
    · have hL_eq : L' ℓ = L ℓ := by
        apply hL_symB σ e hs hgB ℓ
        rcases ho with h1 | h2 | h3 | h4
        · exact Or.inl (SymVal.containsLoan_of_containsLoanShr h1)
        · exact Or.inl (SymVal.containsLoan_of_containsBorrowShrRes h2)
        · exact Or.inr (SymBInnerSnap.containsLoan_of_containsLoanShr h3)
        · exact Or.inr (SymBInnerSnap.containsLoan_of_containsBorrowShrRes h4)
      rw [hL_eq]
      apply hS_ne
      intro heq
      rcases ho with h1 | h2 | h3 | h4
      · have h1' := ovs_containsLoanShr_imp_hasLoans h1
        rw [e.noLoans] at h1'; cases h1'
      · rw [(hfresh_symB σ e hs hgB ℓ heq).1] at h2; cases h2
      · rw [symBInnerSnap_containsLoanShr_false ℓ e.inner] at h3; cases h3
      · rw [(hfresh_symB σ e hs hgB ℓ heq).2] at h4; cases h4
    · have hL_eq : L' ℓ = L ℓ := hL_ctx ℓ (ovs_mem_loansInCtx_of_shr C ho)
      rw [hL_eq]
      apply hS_ne
      intro heq
      rcases ho with h1 | h2 | h3
      · exact (hfresh ℓ heq).1 h1
      · exact (hfresh ℓ heq).2.1 h2
      · exact (hfresh ℓ heq).2.2 h3
  ihave Hw := Hwand $$ %L' %Γ %Γ_symB %S' %F_hole' %v_hole' %v_sub'
  iapply Hw
  · ipureintro; exact hctx
  · iexact Hsub'

private theorem slice_match_of_eq_len (inner inner' : SymVal) (p' : MrPlace) (N : Nat) :
    (match inner with | .slice _ es => es.length = N | _ => True) →
    p'.ptr.metadata = some (.ElementCount (Int.ofNat N)) →
    (∀ elemTy' es', inner' = .slice elemTy' es' →
      (∃ elemTy es, inner = .slice elemTy es ∧ es'.length = es.length) ∨
        p'.ptr.metadata = some (.ElementCount (Int.ofNat es'.length))) →
    (match inner' with | .slice _ es => es.length = N | _ => True) := by
  intro h1 hm h2
  cases inner' with
  | slice elemTy' es' =>
    rcases h2 elemTy' es' rfl with ⟨elemTy, es, rfl, heq⟩ | hm'
    · simpa [heq] using h1
    · rw [hm] at hm'
      exact (Int.ofNat.inj (_root_.MiniRust.PointerMeta.ElementCount.inj (Option.some.inj hm'))).symm
  | _ => trivial

/-- Single-step focus inside unsized `.borrowMut ℓ inner` (`isUnsizedTarget`),
    exposing `(ℓ_w ↦addr p') ∗ I.ownPlace γt p' v_in ∗ OwnValLoanFrac ... inner innerTy v_in`. -/
theorem OwnValLoanFrac_focus_borrowMut_unsized (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (ℓ : LLBC.Loan)
    (inner : SymVal) (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    {I : SemTyInterp T GF pc} (hsem : env.resolveSem? innerTy = some I)
    (hunsized : I.resolvedTy.pointee.layout.isSized = false) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ inner) (.ref ρ innerTy .Mut) v_llbc ⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (p' : MrPlace) (v_in : LLBCVal),
        ⌜v_llbc = .borrowRes ℓ_w⌝ ∗ (ℓ_w ↦addr p') ∗ I.ownPlace γt p' v_in ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.atInner inner innerTy v_in ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_in' : BorShrFracMap) (inner' : SymVal) (v_in' : LLBCVal),
          ⌜L' ℓ = L ℓ ∧
            (∀ elemTy' es', inner' = .slice elemTy' es' →
              (∃ elemTy es, inner = .slice elemTy es ∧ es'.length = es.length) ∨
                p'.ptr.metadata = some (.ElementCount (Int.ofNat es'.length)))⌝ -∗
          I.ownPlace γt p' v_in' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_in' inner' innerTy v_in' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugPath [0] F_in')
            (.borrowMut ℓ inner') (.ref ρ innerTy .Mut) (.borrowRes ℓ_w)) := by
  refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc hsem hunsized).1.trans ?_
  iintro ⟨%ℓ_w, %p', %v_in, %hv, #Haddr, Hdisj, Hpl, Hin⟩
  iexists ℓ_w, p', v_in
  isplitr; · ipureintro; exact hv
  isplitr; · iexact Haddr
  isplitl [Hpl]; · iexact Hpl
  isplitl [Hin]; · iexact Hin
  icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ha_thin, #Hpm, %hmeta, %hw, %hal, %hlen, %harrTy⟩⟩
  · iintro %L' %Γ' %Γ_symB' %S' %F_in' %inner' %v_in' %⟨hLℓ, _⟩ Hpl' Hin'
    have heq' : ℓ_w = L' ℓ := heq.trans hLℓ.symm
    rw [heq']
    iapply (OwnValLoanFrac_borrowMut_unsized_of_native env L' Γ' Γ_symB' S' γt
      (F.plugPath [0] F_in') ℓ inner' ρ innerTy p' v_in' hsem hunsized)
    isplitr; · rw [← heq']; iexact Haddr
    isplitl [Hpl']; · iexact Hpl'
    have heq_f : ((F.plugPath [0] F_in').atInner) = F_in' := by
      simpa [BorShrFracMap.atInner] using BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 .hole F F_in'
    rw [heq_f]
    iexact Hin'
  · iintro %L' %Γ' %Γ_symB' %S' %F_in' %inner' %v_in' %⟨hLℓ, hsliceLen⟩ Hpl' Hin'
    have hpm_wide : p'.ptr.metadata = some (.ElementCount (Int.ofNat N)) := by
      rw [hw]; simp [ThinPointer.widen]
    iapply (OwnValLoanFrac_borrowMut_unsized_of_wide env L' Γ' Γ_symB' S' γt
      (F.plugPath [0] F_in') ℓ ℓ_w inner' ρ innerTy p_thin p' N arrMiniTy id off v_in' hsem hunsized
      hmeta hw hal (slice_match_of_eq_len inner inner' p' N hlen hpm_wide hsliceLen) harrTy)
    isplitr; · iexact Haddr
    isplitr; · rw [hLℓ]; iexact Ha_thin
    isplitr; · iexact Hpm
    isplitl [Hpl']; · iexact Hpl'
    have heq_f : ((F.plugPath [0] F_in').atInner) = F_in' := by
      simpa [BorShrFracMap.atInner] using BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 .hole F F_in'
    rw [heq_f]
    iexact Hin'

end CtxCorollaries

/-! ### 1.4 Placed Sub-Accessors on `OwnValPlace` (Field, Index, & Deref) -/

section PlacedSubAccessors

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem ovs_list_set_append {α : Type} (pre : List α) (x x' : α) (post : List α) :
    (pre ++ x :: post).set pre.length x' = pre ++ x' :: post := by
  induction pre with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem ovsArrOwnPlaceElems_focus (I_T : SemTyInterp T GF pc)
    (p : MrPlace) (elemSz : Size) (γt : LLBCThreadId) :
    ∀ (k : Nat) (vs : List LLBCVal) {i : Nat} (hiv : i < vs.length),
      arrayOwnPlaceElems I_T p elemSz k γt vs ⊢@{IProp GF}
        I_T.ownPlace γt (placeOffset p ⟨(k + i) * elemSz.raw⟩) (vs[i]'hiv) ∗
        (∀ v' : LLBCVal,
          I_T.ownPlace γt (placeOffset p ⟨(k + i) * elemSz.raw⟩) v' -∗
          arrayOwnPlaceElems I_T p elemSz k γt (vs.set i v'))
  | _, [], _, hiv => by simp at hiv
  | k, v :: vs, 0, _ => by
    dsimp only [arrayOwnPlaceElems]; simp only [List.getElem_cons_zero, List.set_cons_zero, Nat.add_zero]
    iintro ⟨Hh, Ht⟩; isplitl [Hh]; · iexact Hh
    · iintro %v' Hh'; dsimp only [arrayOwnPlaceElems]; iframe Hh' Ht
  | k, v :: vs, i + 1, hiv => by
    dsimp only [arrayOwnPlaceElems]; simp only [List.getElem_cons_succ, List.set_cons_succ]
    iintro ⟨Hh, Ht⟩
    icases ovsArrOwnPlaceElems_focus I_T p elemSz γt (k + 1) vs (Nat.lt_of_succ_lt_succ hiv) $$ Ht with ⟨Hi, Hwand⟩
    have hidx : k + 1 + i = k + (i + 1) := by omega
    rw [hidx]
    isplitl [Hi]; · iexact Hi
    · iintro %v' Hi'; dsimp only [arrayOwnPlaceElems]
      isplitl [Hh]; · iexact Hh
      · iapply Hwand $$ %v' Hi'

theorem ovs_slice_ownPlace_index_acc {I_T : SemTyInterp T GF pc}
    {sliceSem : SemTyInterp T GF pc} (br : SliceSemBridge pc I_T sliceSem)
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal) {i : Nat} (hi : i < vs.length) :
    sliceSem.ownPlace γt p (.slice vs) ⊢@{IProp GF}
      I_T.ownPlace γt (sliceElemPlace p br.elem_sz i) (vs[i]'hi) ∗
      (∀ v' : LLBCVal,
        I_T.ownPlace γt (sliceElemPlace p br.elem_sz i) v' -∗
        sliceSem.ownPlace γt p (.slice (vs.set i v'))) := by
  iintro Hpl
  icases (br.ownPlace_slice_iff γt p vs).mp $$ Hpl with Hpl'
  iunfold sliceOwnPlace at Hpl'
  icases Hpl' with ⟨%hp, Helems⟩
  have hget : vs[i]? = some (vs[i]'hi) := List.getElem?_eq_getElem hi
  icases (BigSepL.bigSepL_insert_acc (PROP := IProp GF) hget) $$ Helems with ⟨Hpi, Hclose⟩
  isplitl [Hpi]; · iexact Hpi
  iintro %v' Hpi'
  iapply (br.ownPlace_slice_iff γt p (vs.set i v')).mpr
  dsimp only [sliceOwnPlace]
  isplitr; · ipureintro; simpa [SlicePlacePure, List.length_set] using hp
  iapply Hclose $$ %v' Hpi'

/-- Placed tuple field projection accessor on `OwnValPlace`. -/
theorem OwnValPlace_tuple_field_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (fs_sym : List SymVal) (τs : List SymTy) (polyTy fieldPolyTy : PolyTyId)
    (vs : List LLBCVal) {fs : FieldHiList T GF Eff pc} {tupSem : SemTyInterp T GF pc}
    (br : TupleSemBridge pc fs tupSem)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy tupSem)
    (j : Fin fs.len) (hjs : j.1 < br.sizedFields.length)
    (hfieldCoh : PolyTyMatchesSem env.hκ.toInstCtx fieldPolyTy (fs.get j).semInterp)
    (hlen_sym : fs_sym.length = fs.len) :
    OwnValPlace env L Γ Γ_symB S γt F p (.tuple fs_sym) (.tuple τs) polyTy (.tuple vs) ⊢@{IProp GF}
      ∃ (pre post : List SymVal) (f_j : SymVal)
        (τ_pre τ_post : List SymTy) (τ_j : SymTy)
        (vs_pre vs_post : List LLBCVal) (v_j : LLBCVal),
        ⌜fs_sym = pre ++ f_j :: post ∧ τs = τ_pre ++ τ_j :: τ_post ∧
          vs = vs_pre ++ v_j :: vs_post ∧ pre.length = j.1 ∧
          τ_pre.length = j.1 ∧ vs_pre.length = j.1⌝ ∗
        OwnValPlace env L Γ Γ_symB S γt (F.atIdx j.1)
          (placeOffset p (br.sizedFields[j.1]'hjs).1) f_j τ_j fieldPolyTy v_j ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_j' : BorShrFracMap) (f' : SymVal) (v' : LLBCVal),
          ⌜OvsListCtxPreserves (pre ++ post) L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          OwnValPlace env L' Γ' Γ_symB' S' γt F_j'
            (placeOffset p (br.sizedFields[j.1]'hjs).1) f' τ_j fieldPolyTy v' -∗
          OwnValPlace env L' Γ' Γ_symB' S' γt (F.plugPath (j.1 :: []) F_j') p
            (.tuple (pre ++ f' :: post)) (.tuple τs) polyTy (.tuple (vs_pre ++ v' :: vs_post))) := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs_sym τs vs).mp $$ Hfrac with ⟨%hlens, Hlist⟩
  have hn : fs_sym.length = j.1 + 1 + (fs_sym.length - j.1 - 1) := by omega
  obtain ⟨pre, f_j, post, hfs_eq, hpre_len, hpost_len⟩ := ovs_list_split_append hn
  obtain ⟨τ_pre, τ_j, τ_post, hτs_eq, hτpre_len, hτpost_len⟩ :=
    ovs_list_split_append (hlens.1.symm.trans hn)
  obtain ⟨vs_pre, v_j, vs_post, hvs_eq, hvspre_len, hvspost_len⟩ :=
    ovs_list_split_append (hlens.2.trans hn)
  subst hfs_eq hτs_eq hvs_eq
  icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre f_j post
    τ_pre τ_j τ_post vs_pre v_j vs_post (hτpre_len.trans hpre_len.symm)
    (hvspre_len.trans hpre_len.symm)).mp $$ Hlist with ⟨Hfrac_j, Hpre, Hpost⟩
  icases (hcoh γt p (.tuple (vs_pre ++ v_j :: vs_post))).mp $$ Hpl with Htup
  icases (br.ownPlace_iff γt p (.tuple (vs_pre ++ v_j :: vs_post))).mp $$ Htup with Htup'
  iunfold tupleOwnPlace at Htup'
  icases Htup' with ⟨%id, %off, #Hm, Hfl, Hgs⟩
  have hjv : j.1 < (vs_pre ++ v_j :: vs_post).length := by simp [hvspre_len]
  icases fs.ownPlaceList_focus γt p br.sizedFields (vs_pre ++ v_j :: vs_post) j hjs hjv $$
    Hfl with ⟨Hpl_j, Hwp⟩
  have hv_get : (vs_pre ++ v_j :: vs_post)[j.1]'hjv = v_j := by
    have : vs_pre.length = j.1 := hvspre_len
    simp [List.getElem_append_right, this]
  iexists pre, post, f_j, τ_pre, τ_post, τ_j, vs_pre, vs_post, v_j
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hpre_len, hτpre_len, hvspre_len⟩
  isplitl [Hfrac_j Hpl_j]
  · isplitl [Hfrac_j]
    · irevert Hfrac_j; rw [Nat.zero_add, hpre_len]; iintro Hfrac_j; iexact Hfrac_j
    · iapply (hfieldCoh γt (placeOffset p (br.sizedFields[j.1]'hjs).1) v_j).mpr
      irevert Hpl_j; rw [hv_get]; iintro Hpl_j; iexact Hpl_j
  iintro %L' %Γ' %Γ_symB' %S' %F_j' %f' %v' %hctx ⟨Hfrac_j', Hpl_j'⟩
  isplitl [Hfrac_j' Hpre Hpost]
  · have hlen_new : (pre ++ f' :: post).length = (τ_pre ++ τ_j :: τ_post).length ∧
        (vs_pre ++ v' :: vs_post).length = (pre ++ f' :: post).length := by
      simp only [List.length_append, List.length_cons]
      omega
    iapply (OwnValLoanFrac_tuple_iff env L' Γ' Γ_symB' S' γt (F.plugPath (j.1 :: []) F_j')
      (pre ++ f' :: post) (τ_pre ++ τ_j :: τ_post) (vs_pre ++ v' :: vs_post)).mpr
    isplitr; · ipureintro; exact hlen_new
    have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre f' post
      τ_pre τ_j τ_post vs_pre v' vs_post .hole F_j'
      (hτpre_len.trans hpre_len.symm) (hvspre_len.trans hpre_len.symm) hctx
    rw [Nat.zero_add, hpre_len, BorShrFracMap.plugCtx_hole, symValCtxPath_hole] at hplug
    irevert Hpost; rw [Nat.zero_add, hpre_len]; iintro Hpost
    iapply hplug $$ Hfrac_j' Hpre Hpost
  · iapply (hcoh γt p (.tuple (vs_pre ++ v' :: vs_post))).mpr
    iapply (br.ownPlace_iff γt p (.tuple (vs_pre ++ v' :: vs_post))).mpr
    dsimp only [tupleOwnPlace]
    iexists id, off
    isplitr; · iexact Hm
    isplitl [Hpl_j' Hwp]
    · have hset_eq : (vs_pre ++ v_j :: vs_post).set j.1 v' = vs_pre ++ v' :: vs_post := by
        rw [← hvspre_len]; exact ovs_list_set_append vs_pre v_j v' vs_post
      rw [← hset_eq]
      iapply Hwp
      iapply (hfieldCoh γt (placeOffset p (br.sizedFields[j.1]'hjs).1) v').mp
      iexact Hpl_j'
    · iexact Hgs

/-- Placed transparent Rust `struct` field projection accessor on `OwnValPlace`. -/
theorem OwnValPlace_struct_field_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (fs_sym : List SymVal) (tid : TypeDeclId) (rs : List RegionVar)
    (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) (fTys : List SymTy)
    (polyTy fieldPolyTy : PolyTyId) (vs : List LLBCVal)
    {fs : FieldHiList T GF Eff pc} {tupSem : SemTyInterp T GF pc}
    (br : TupleSemBridge pc fs tupSem)
    (hstruct : structFieldSymTys? env.krate tid rs ts cs trs = some fTys)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy tupSem)
    (j : Fin fs.len) (hjs : j.1 < br.sizedFields.length)
    (hfieldCoh : PolyTyMatchesSem env.hκ.toInstCtx fieldPolyTy (fs.get j).semInterp)
    (hlen_sym : fs_sym.length = fs.len) :
    OwnValPlace env L Γ Γ_symB S γt F p (.tuple fs_sym) (.adt tid rs ts cs trs) polyTy (.tuple vs) ⊢@{IProp GF}
      ∃ (pre post : List SymVal) (f_j : SymVal)
        (τ_pre τ_post : List SymTy) (τ_j : SymTy)
        (vs_pre vs_post : List LLBCVal) (v_j : LLBCVal),
        ⌜fs_sym = pre ++ f_j :: post ∧ fTys = τ_pre ++ τ_j :: τ_post ∧
          vs = vs_pre ++ v_j :: vs_post ∧ pre.length = j.1 ∧
          τ_pre.length = j.1 ∧ vs_pre.length = j.1⌝ ∗
        OwnValPlace env L Γ Γ_symB S γt (F.atIdx j.1)
          (placeOffset p (br.sizedFields[j.1]'hjs).1) f_j τ_j fieldPolyTy v_j ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_j' : BorShrFracMap) (f' : SymVal) (v' : LLBCVal),
          ⌜OvsListCtxPreserves (pre ++ post) L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          OwnValPlace env L' Γ' Γ_symB' S' γt F_j'
            (placeOffset p (br.sizedFields[j.1]'hjs).1) f' τ_j fieldPolyTy v' -∗
          OwnValPlace env L' Γ' Γ_symB' S' γt (F.plugPath (j.1 :: []) F_j') p
            (.tuple (pre ++ f' :: post)) (.adt tid rs ts cs trs) polyTy (.tuple (vs_pre ++ v' :: vs_post))) := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs_sym tid rs ts cs trs vs hstruct).mp $$ Hfrac with
    ⟨%hlens, Hlist⟩
  have hn : fs_sym.length = j.1 + 1 + (fs_sym.length - j.1 - 1) := by omega
  obtain ⟨pre, f_j, post, hfs_eq, hpre_len, hpost_len⟩ := ovs_list_split_append hn
  obtain ⟨τ_pre, τ_j, τ_post, hτs_eq, hτpre_len, hτpost_len⟩ :=
    ovs_list_split_append (hlens.1.symm.trans hn)
  obtain ⟨vs_pre, v_j, vs_post, hvs_eq, hvspre_len, hvspost_len⟩ :=
    ovs_list_split_append (hlens.2.trans hn)
  subst hfs_eq hτs_eq hvs_eq
  icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre f_j post
    τ_pre τ_j τ_post vs_pre v_j vs_post (hτpre_len.trans hpre_len.symm)
    (hvspre_len.trans hpre_len.symm)).mp $$ Hlist with ⟨Hfrac_j, Hpre, Hpost⟩
  icases (hcoh γt p (.tuple (vs_pre ++ v_j :: vs_post))).mp $$ Hpl with Htup
  icases (br.ownPlace_iff γt p (.tuple (vs_pre ++ v_j :: vs_post))).mp $$ Htup with Htup'
  iunfold tupleOwnPlace at Htup'
  icases Htup' with ⟨%id, %off, #Hm, Hfl, Hgs⟩
  have hjv : j.1 < (vs_pre ++ v_j :: vs_post).length := by simp [hvspre_len]
  icases fs.ownPlaceList_focus γt p br.sizedFields (vs_pre ++ v_j :: vs_post) j hjs hjv $$
    Hfl with ⟨Hpl_j, Hwp⟩
  have hv_get : (vs_pre ++ v_j :: vs_post)[j.1]'hjv = v_j := by
    have : vs_pre.length = j.1 := hvspre_len
    simp [List.getElem_append_right, this]
  iexists pre, post, f_j, τ_pre, τ_post, τ_j, vs_pre, vs_post, v_j
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hpre_len, hτpre_len, hvspre_len⟩
  isplitl [Hfrac_j Hpl_j]
  · isplitl [Hfrac_j]
    · irevert Hfrac_j; rw [Nat.zero_add, hpre_len]; iintro Hfrac_j; iexact Hfrac_j
    · iapply (hfieldCoh γt (placeOffset p (br.sizedFields[j.1]'hjs).1) v_j).mpr
      irevert Hpl_j; rw [hv_get]; iintro Hpl_j; iexact Hpl_j
  iintro %L' %Γ' %Γ_symB' %S' %F_j' %f' %v' %hctx ⟨Hfrac_j', Hpl_j'⟩
  isplitl [Hfrac_j' Hpre Hpost]
  · have hlen_new : (pre ++ f' :: post).length = (τ_pre ++ τ_j :: τ_post).length ∧
        (vs_pre ++ v' :: vs_post).length = (pre ++ f' :: post).length := by
      simp only [List.length_append, List.length_cons]
      omega
    iapply (OwnValLoanFrac_struct_iff env L' Γ' Γ_symB' S' γt (F.plugPath (j.1 :: []) F_j')
      (pre ++ f' :: post) tid rs ts cs trs (vs_pre ++ v' :: vs_post) hstruct).mpr
    isplitr; · ipureintro; exact hlen_new
    have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre f' post
      τ_pre τ_j τ_post vs_pre v' vs_post .hole F_j'
      (hτpre_len.trans hpre_len.symm) (hvspre_len.trans hpre_len.symm) hctx
    rw [Nat.zero_add, hpre_len, BorShrFracMap.plugCtx_hole, symValCtxPath_hole] at hplug
    irevert Hpost; rw [Nat.zero_add, hpre_len]; iintro Hpost
    iapply hplug $$ Hfrac_j' Hpre Hpost
  · iapply (hcoh γt p (.tuple (vs_pre ++ v' :: vs_post))).mpr
    iapply (br.ownPlace_iff γt p (.tuple (vs_pre ++ v' :: vs_post))).mpr
    dsimp only [tupleOwnPlace]
    iexists id, off
    isplitr; · iexact Hm
    isplitl [Hpl_j' Hwp]
    · have hset_eq : (vs_pre ++ v_j :: vs_post).set j.1 v' = vs_pre ++ v' :: vs_post := by
        rw [← hvspre_len]; exact ovs_list_set_append vs_pre v_j v' vs_post
      rw [← hset_eq]
      iapply Hwp
      iapply (hfieldCoh γt (placeOffset p (br.sizedFields[j.1]'hjs).1) v').mp
      iexact Hpl_j'
    · iexact Hgs

theorem ovs_enum_find?_eq_some_of_nodup {α : Type _} (key : α → Int) :
    ∀ (xs : List α) (i : Fin xs.length), (xs.map key).Nodup →
      xs.find? (fun x => key x == key (xs[i])) = some (xs[i])
  | [], i, _ => Fin.elim0 i
  | _ :: _, ⟨0, _⟩, _ => by simp
  | x :: xs, ⟨i + 1, hi⟩, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    have hne : (key x == key (xs[i]'hi')) = false := by
      apply beq_false_of_ne
      intro heq
      apply hnd.1
      rw [heq]
      exact List.mem_map.mpr ⟨xs[i]'hi', List.getElem_mem hi', rfl⟩
    change (x :: xs).find? (fun y => key y == key (xs[i]'hi')) = some (xs[i]'hi')
    simp only [List.find?_cons, hne]
    exact ovs_enum_find?_eq_some_of_nodup key xs ⟨i, hi'⟩ hnd.2

/-- Placed enum variant downcast + field projection accessor on `OwnValPlace`. -/
theorem OwnValPlace_enum_variant_field_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (tyId : TypeDeclId) (vid_sym : VariantId) (disc : Int) (fs_sym : List SymVal)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (vTys : List SymTy) (polyTy fieldPolyTy : PolyTyId) (vs : List LLBCVal)
    {vars : List (EnumVariantHiSpec T GF Eff pc)} {enumSem : SemTyInterp T GF pc}
    (br : EnumSemBridge pc vars enumSem) (vid : Fin vars.length)
    (hdisc : (vars[vid]).disc = disc)
    (henum : enumVariantFieldSymTys? env.krate tyId vid_sym disc rs ts cs trs = some vTys)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy enumSem)
    (j : Fin (vars[vid]).fields.len) (hjs : j.1 < (vars[vid]).sizedFields.length)
    (hfieldCoh : PolyTyMatchesSem env.hκ.toInstCtx fieldPolyTy ((vars[vid]).fields.get j).semInterp)
    (hlen_sym : fs_sym.length = (vars[vid]).fields.len) :
    OwnValPlace env L Γ Γ_symB S γt F p (.variant tyId vid_sym disc fs_sym) (.adt tyId rs ts cs trs)
        polyTy (.variant disc vs) ⊢@{IProp GF}
      ∃ (pre post : List SymVal) (f_j : SymVal)
        (τ_pre τ_post : List SymTy) (τ_j : SymTy)
        (vs_pre vs_post : List LLBCVal) (v_j : LLBCVal),
        ⌜fs_sym = pre ++ f_j :: post ∧ vTys = τ_pre ++ τ_j :: τ_post ∧
          vs = vs_pre ++ v_j :: vs_post ∧ pre.length = j.1 ∧
          τ_pre.length = j.1 ∧ vs_pre.length = j.1⌝ ∗
        OwnValPlace env L Γ Γ_symB S γt (F.atIdx j.1)
          (placeOffset p ((vars[vid]).sizedFields[j.1]'hjs).1) f_j τ_j fieldPolyTy v_j ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_j' : BorShrFracMap) (f' : SymVal) (v' : LLBCVal),
          ⌜OvsListCtxPreserves (pre ++ post) L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          OwnValPlace env L' Γ' Γ_symB' S' γt F_j'
            (placeOffset p ((vars[vid]).sizedFields[j.1]'hjs).1) f' τ_j fieldPolyTy v' -∗
          OwnValPlace env L' Γ' Γ_symB' S' γt (F.plugPath (j.1 :: []) F_j') p
            (.variant tyId vid_sym disc (pre ++ f' :: post)) (.adt tyId rs ts cs trs)
            polyTy (.variant disc (vs_pre ++ v' :: vs_post))) := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid_sym disc fs_sym rs ts cs trs vs henum).mp $$ Hfrac with
    ⟨%hlens, Hlist⟩
  have hn : fs_sym.length = j.1 + 1 + (fs_sym.length - j.1 - 1) := by omega
  obtain ⟨pre, f_j, post, hfs_eq, hpre_len, hpost_len⟩ := ovs_list_split_append hn
  obtain ⟨τ_pre, τ_j, τ_post, hτs_eq, hτpre_len, hτpost_len⟩ :=
    ovs_list_split_append (hlens.1.symm.trans hn)
  obtain ⟨vs_pre, v_j, vs_post, hvs_eq, hvspre_len, hvspost_len⟩ :=
    ovs_list_split_append (hlens.2.trans hn)
  subst hfs_eq hτs_eq hvs_eq
  icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre f_j post
    τ_pre τ_j τ_post vs_pre v_j vs_post (hτpre_len.trans hpre_len.symm)
    (hvspre_len.trans hpre_len.symm)).mp $$ Hlist with ⟨Hfrac_j, Hpre, Hpost⟩
  icases (hcoh γt p (.variant disc (vs_pre ++ v_j :: vs_post))).mp $$ Hpl with Henum
  icases (br.ownPlace_iff γt p (.variant disc (vs_pre ++ v_j :: vs_post))).mp $$ Henum with Henum'
  have hvf : vars.find? (fun s => s.disc == disc) = some (vars[vid]) := by
    rw [← hdisc]
    exact ovs_enum_find?_eq_some_of_nodup (fun (s : EnumVariantHiSpec T GF Eff pc) => s.disc) vars vid br.vars_nodup
  irevert Henum'
  dsimp only [enumOwnPlace]
  rw [hvf]
  iintro Henum'
  icases Henum' with ⟨%id, %off, #Hm, Hfl, Htg, Hgs⟩
  have hjv : j.1 < (vs_pre ++ v_j :: vs_post).length := by simp [hvspre_len]
  icases (vars[vid]).fields.ownPlaceList_focus γt p (vars[vid]).sizedFields (vs_pre ++ v_j :: vs_post) j hjs hjv $$
    Hfl with ⟨Hpl_j, Hwp⟩
  have hv_get : (vs_pre ++ v_j :: vs_post)[j.1]'hjv = v_j := by
    have : vs_pre.length = j.1 := hvspre_len
    simp [List.getElem_append_right, this]
  iexists pre, post, f_j, τ_pre, τ_post, τ_j, vs_pre, vs_post, v_j
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hpre_len, hτpre_len, hvspre_len⟩
  isplitl [Hfrac_j Hpl_j]
  · isplitl [Hfrac_j]
    · irevert Hfrac_j; rw [Nat.zero_add, hpre_len]; iintro Hfrac_j; iexact Hfrac_j
    · iapply (hfieldCoh γt (placeOffset p ((vars[vid]).sizedFields[j.1]'hjs).1) v_j).mpr
      irevert Hpl_j; rw [hv_get]; iintro Hpl_j; iexact Hpl_j
  iintro %L' %Γ' %Γ_symB' %S' %F_j' %f' %v' %hctx ⟨Hfrac_j', Hpl_j'⟩
  isplitl [Hfrac_j' Hpre Hpost]
  · have hlen_new : (pre ++ f' :: post).length = (τ_pre ++ τ_j :: τ_post).length ∧
        (vs_pre ++ v' :: vs_post).length = (pre ++ f' :: post).length := by
      simp only [List.length_append, List.length_cons]
      omega
    iapply (OwnValLoanFrac_variant_iff env L' Γ' Γ_symB' S' γt (F.plugPath (j.1 :: []) F_j') tyId vid_sym disc
      (pre ++ f' :: post) rs ts cs trs (vs_pre ++ v' :: vs_post) henum).mpr
    isplitr; · ipureintro; exact hlen_new
    have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre f' post
      τ_pre τ_j τ_post vs_pre v' vs_post .hole F_j'
      (hτpre_len.trans hpre_len.symm) (hvspre_len.trans hpre_len.symm) hctx
    rw [Nat.zero_add, hpre_len, BorShrFracMap.plugCtx_hole, symValCtxPath_hole] at hplug
    irevert Hpost; rw [Nat.zero_add, hpre_len]; iintro Hpost
    iapply hplug $$ Hfrac_j' Hpre Hpost
  · iapply (hcoh γt p (.variant disc (vs_pre ++ v' :: vs_post))).mpr
    iapply (br.ownPlace_iff γt p (.variant disc (vs_pre ++ v' :: vs_post))).mpr
    dsimp only [enumOwnPlace]; rw [hvf]
    iexists id, off
    isplitr; · iexact Hm
    isplitl [Hpl_j' Hwp]
    · have hset_eq : (vs_pre ++ v_j :: vs_post).set j.1 v' = vs_pre ++ v' :: vs_post := by
        rw [← hvspre_len]; exact ovs_list_set_append vs_pre v_j v' vs_post
      rw [← hset_eq]
      iapply Hwp
      iapply (hfieldCoh γt (placeOffset p ((vars[vid]).sizedFields[j.1]'hjs).1) v').mp
      iexact Hpl_j'
    · iframe Htg Hgs

/-- Placed fixed-size array element index accessor on `OwnValPlace` at index `i < N`. -/
theorem OwnValPlace_array_index_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (elemTy elemTy' : SymTy) (es : List SymVal) (N : Nat)
    (arrPolyTy elemPolyTy : PolyTyId) (vs : List LLBCVal)
    {I_elem arrSem : SemTyInterp T GF pc} (br : ArraySemBridge pc I_elem arrSem N)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx arrPolyTy arrSem)
    (hElemCoh : PolyTyMatchesSem env.hκ.toInstCtx elemPolyTy I_elem)
    {i : Nat} (hi : i < N) :
    OwnValPlace env L Γ Γ_symB S γt F p (.array elemTy es) (.array elemTy' N) arrPolyTy (.array vs) ⊢@{IProp GF}
      ∃ (pre post : List SymVal) (e_i : SymVal)
        (vs_pre vs_post : List LLBCVal) (v_i : LLBCVal),
        ⌜es = pre ++ e_i :: post ∧ vs = vs_pre ++ v_i :: vs_post ∧
          pre.length = i ∧ vs_pre.length = i⌝ ∗
        OwnValPlace env L Γ Γ_symB S γt (F.atIdx i)
          (placeOffset p ⟨i * br.elem_sz.raw⟩) e_i elemTy' elemPolyTy v_i ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_i' : BorShrFracMap) (e' : SymVal) (v' : LLBCVal),
          ⌜OvsListCtxPreserves (pre ++ post) L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          OwnValPlace env L' Γ' Γ_symB' S' γt F_i'
            (placeOffset p ⟨i * br.elem_sz.raw⟩) e' elemTy' elemPolyTy v' -∗
          OwnValPlace env L' Γ' Γ_symB' S' γt (F.plugPath (i :: []) F_i') p
            (.array elemTy (pre ++ e' :: post)) (.array elemTy' N) arrPolyTy
            (.array (vs_pre ++ v' :: vs_post))) := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es N vs).mp $$ Hfrac with ⟨%hlens, Hlist⟩
  have hn : es.length = i + 1 + (es.length - i - 1) := by omega
  obtain ⟨pre, e_i, post, hes_eq, hpre_len, hpost_len⟩ := ovs_list_split_append hn
  obtain ⟨vs_pre, v_i, vs_post, hvs_eq, hvspre_len, hvspost_len⟩ :=
    ovs_list_split_append (hlens.2.trans hn)
  subst hes_eq hvs_eq
  have hrep_split : List.replicate (pre ++ e_i :: post).length elemTy' =
      List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' := by
    have h1 : (pre ++ e_i :: post).length = pre.length + 1 + post.length := by simp; omega
    rw [h1, ovs_replicate_split]
  irevert Hlist; rw [hrep_split]; iintro Hlist
  icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre e_i post
    (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
    vs_pre v_i vs_post (by simp) (hvspre_len.trans hpre_len.symm)).mp $$ Hlist with ⟨Hfrac_i, Hpre, Hpost⟩
  icases (hcoh γt p (.array (vs_pre ++ v_i :: vs_post))).mp $$ Hpl with Harr
  icases (br.ownPlace_iff γt p (.array (vs_pre ++ v_i :: vs_post))).mp $$ Harr with Harr'
  have hvs_len : (vs_pre ++ v_i :: vs_post).length = N := hlens.2.trans hlens.1
  irevert Harr'
  dsimp only [arrayOwnPlace]
  simp only [hvs_len, ↓reduceIte]
  iintro Harr'
  icases Harr' with ⟨%id, %off, #Hm, Helems⟩
  have hiv : i < (vs_pre ++ v_i :: vs_post).length := by omega
  have hfoc := ovsArrOwnPlaceElems_focus I_elem p br.elem_sz γt 0 (vs_pre ++ v_i :: vs_post) hiv
  rw [Nat.zero_add] at hfoc
  icases hfoc $$ Helems with ⟨Hpl_i, Hwp⟩
  have hv_get : (vs_pre ++ v_i :: vs_post)[i]'hiv = v_i := by
    have : vs_pre.length = i := hvspre_len
    simp [List.getElem_append_right, this]
  iexists pre, post, e_i, vs_pre, vs_post, v_i
  isplitr; · ipureintro; exact ⟨rfl, rfl, hpre_len, hvspre_len⟩
  isplitl [Hfrac_i Hpl_i]
  · isplitl [Hfrac_i]
    · irevert Hfrac_i; rw [Nat.zero_add, hpre_len]; iintro Hfrac_i; iexact Hfrac_i
    · iapply (hElemCoh γt (placeOffset p ⟨i * br.elem_sz.raw⟩) v_i).mpr
      irevert Hpl_i; rw [hv_get]; iintro Hpl_i; iexact Hpl_i
  iintro %L' %Γ' %Γ_symB' %S' %F_i' %e' %v' %hctx ⟨Hfrac_i', Hpl_i'⟩
  isplitl [Hfrac_i' Hpre Hpost]
  · have hlen_new : (pre ++ e' :: post).length = N ∧
        (vs_pre ++ v' :: vs_post).length = (pre ++ e' :: post).length := by
      have h1 : (pre ++ e' :: post).length = (pre ++ e_i :: post).length := by simp
      have h2 : (vs_pre ++ v' :: vs_post).length = (vs_pre ++ v_i :: vs_post).length := by simp
      omega
    iapply (OwnValLoanFrac_array_iff env L' Γ' Γ_symB' S' γt (F.plugPath (i :: []) F_i')
      elemTy elemTy' (pre ++ e' :: post) N (vs_pre ++ v' :: vs_post)).mpr
    isplitr; · ipureintro; exact hlen_new
    have hrep' : List.replicate (pre ++ e' :: post).length elemTy' =
        List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' := by
      have h1 : (pre ++ e' :: post).length = pre.length + 1 + post.length := by simp; omega
      rw [h1, ovs_replicate_split]
    rw [hrep']
    have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre e' post
      (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre v' vs_post .hole F_i' (by simp) (hvspre_len.trans hpre_len.symm) hctx
    rw [Nat.zero_add, hpre_len, BorShrFracMap.plugCtx_hole, symValCtxPath_hole] at hplug
    irevert Hpost; rw [Nat.zero_add, hpre_len]; iintro Hpost
    iapply hplug $$ Hfrac_i' Hpre Hpost
  · iapply (hcoh γt p (.array (vs_pre ++ v' :: vs_post))).mpr
    iapply (br.ownPlace_iff γt p (.array (vs_pre ++ v' :: vs_post))).mpr
    have hlen_v' : (vs_pre ++ v' :: vs_post).length = N := by
      have : (vs_pre ++ v' :: vs_post).length = (vs_pre ++ v_i :: vs_post).length := by simp
      omega
    dsimp only [arrayOwnPlace]; simp only [hlen_v', ↓reduceIte]
    iexists id, off
    isplitr; · iexact Hm
    have hset_eq : (vs_pre ++ v_i :: vs_post).set i v' = vs_pre ++ v' :: vs_post := by
      rw [← hvspre_len]; exact ovs_list_set_append vs_pre v_i v' vs_post
    rw [← hset_eq]
    iapply Hwp
    iapply (hElemCoh γt (placeOffset p ⟨i * br.elem_sz.raw⟩) v').mp
    iexact Hpl_i'

/-- Placed unsized slice element index accessor on `OwnValPlace` at index `i < es.length`. -/
theorem OwnValPlace_slice_index_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (elemTy elemTy' : SymTy) (es : List SymVal)
    (slicePolyTy elemPolyTy : PolyTyId) (vs : List LLBCVal)
    {I_elem sliceSem : SemTyInterp T GF pc} (br : SliceSemBridge pc I_elem sliceSem)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx slicePolyTy sliceSem)
    (hElemCoh : PolyTyMatchesSem env.hκ.toInstCtx elemPolyTy I_elem)
    {i : Nat} (hi : i < es.length) :
    OwnValPlace env L Γ Γ_symB S γt F p (.slice elemTy es) (.slice elemTy') slicePolyTy (.slice vs) ⊢@{IProp GF}
      ∃ (pre post : List SymVal) (e_i : SymVal)
        (vs_pre vs_post : List LLBCVal) (v_i : LLBCVal),
        ⌜es = pre ++ e_i :: post ∧ vs = vs_pre ++ v_i :: vs_post ∧
          pre.length = i ∧ vs_pre.length = i⌝ ∗
        OwnValPlace env L Γ Γ_symB S γt (F.atIdx i)
          (sliceElemPlace p br.elem_sz i) e_i elemTy' elemPolyTy v_i ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_i' : BorShrFracMap) (e' : SymVal) (v' : LLBCVal),
          ⌜OvsListCtxPreserves (pre ++ post) L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          OwnValPlace env L' Γ' Γ_symB' S' γt F_i'
            (sliceElemPlace p br.elem_sz i) e' elemTy' elemPolyTy v' -∗
          OwnValPlace env L' Γ' Γ_symB' S' γt (F.plugPath (i :: []) F_i') p
            (.slice elemTy (pre ++ e' :: post)) (.slice elemTy') slicePolyTy
            (.slice (vs_pre ++ v' :: vs_post))) := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).mp $$ Hfrac with ⟨%hlen_vs, Hlist⟩
  have hn : es.length = i + 1 + (es.length - i - 1) := by omega
  obtain ⟨pre, e_i, post, hes_eq, hpre_len, hpost_len⟩ := ovs_list_split_append hn
  obtain ⟨vs_pre, v_i, vs_post, hvs_eq, hvspre_len, hvspost_len⟩ :=
    ovs_list_split_append (hlen_vs.trans hn)
  subst hes_eq hvs_eq
  have hrep_split : List.replicate (pre ++ e_i :: post).length elemTy' =
      List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' := by
    have h1 : (pre ++ e_i :: post).length = pre.length + 1 + post.length := by simp; omega
    rw [h1, ovs_replicate_split]
  irevert Hlist; rw [hrep_split]; iintro Hlist
  icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre e_i post
    (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
    vs_pre v_i vs_post (by simp) (hvspre_len.trans hpre_len.symm)).mp $$ Hlist with ⟨Hfrac_i, Hpre, Hpost⟩
  icases (hcoh γt p (.slice (vs_pre ++ v_i :: vs_post))).mp $$ Hpl with Hsl
  have hiv : i < (vs_pre ++ v_i :: vs_post).length := by simp [hvspre_len]
  icases ovs_slice_ownPlace_index_acc br γt p (vs_pre ++ v_i :: vs_post) hiv $$ Hsl with ⟨Hpl_i, Hwp⟩
  have hv_get : (vs_pre ++ v_i :: vs_post)[i]'hiv = v_i := by
    have : vs_pre.length = i := hvspre_len
    simp [List.getElem_append_right, this]
  iexists pre, post, e_i, vs_pre, vs_post, v_i
  isplitr; · ipureintro; exact ⟨rfl, rfl, hpre_len, hvspre_len⟩
  isplitl [Hfrac_i Hpl_i]
  · isplitl [Hfrac_i]
    · irevert Hfrac_i; rw [Nat.zero_add, hpre_len]; iintro Hfrac_i; iexact Hfrac_i
    · iapply (hElemCoh γt (sliceElemPlace p br.elem_sz i) v_i).mpr
      irevert Hpl_i; rw [hv_get]; iintro Hpl_i; iexact Hpl_i
  iintro %L' %Γ' %Γ_symB' %S' %F_i' %e' %v' %hctx ⟨Hfrac_i', Hpl_i'⟩
  isplitl [Hfrac_i' Hpre Hpost]
  · have hlen_new : (vs_pre ++ v' :: vs_post).length = (pre ++ e' :: post).length := by
      have h1 : (pre ++ e' :: post).length = (pre ++ e_i :: post).length := by simp
      have h2 : (vs_pre ++ v' :: vs_post).length = (vs_pre ++ v_i :: vs_post).length := by simp
      omega
    iapply (OwnValLoanFrac_slice_iff env L' Γ' Γ_symB' S' γt (F.plugPath (i :: []) F_i')
      elemTy elemTy' (pre ++ e' :: post) (vs_pre ++ v' :: vs_post)).mpr
    isplitr; · ipureintro; exact hlen_new
    have hrep' : List.replicate (pre ++ e' :: post).length elemTy' =
        List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' := by
      have h1 : (pre ++ e' :: post).length = pre.length + 1 + post.length := by simp; omega
      rw [h1, ovs_replicate_split]
    rw [hrep']
    have hplug := ovsOwnValLoanFracList_plug_at env γt (F := F) 0 pre e' post
      (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre v' vs_post .hole F_i' (by simp) (hvspre_len.trans hpre_len.symm) hctx
    rw [Nat.zero_add, hpre_len, BorShrFracMap.plugCtx_hole, symValCtxPath_hole] at hplug
    irevert Hpost; rw [Nat.zero_add, hpre_len]; iintro Hpost
    iapply hplug $$ Hfrac_i' Hpre Hpost
  · iapply (hcoh γt p (.slice (vs_pre ++ v' :: vs_post))).mpr
    have hset_eq : (vs_pre ++ v_i :: vs_post).set i v' = vs_pre ++ v' :: vs_post := by
      rw [← hvspre_len]; exact ovs_list_set_append vs_pre v_i v' vs_post
    rw [← hset_eq]
    iapply Hwp
    iapply (hElemCoh γt (sliceElemPlace p br.elem_sz i) v').mp
    iexact Hpl_i'

/-- Element-level `H_elem.ownHiPlace` index accessor over `slice_ownHiPlace_index_acc_withSem`
    for `OwnValPlace` on `[T]`. -/
theorem OwnValPlace_slice_hiIndex_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (elemTy_v elemTy : SymTy) (es : List SymVal) (slicePolyTy : PolyTyId) (vs : List LLBCVal)
    {H_elem : HiTyRel T GF Eff pc} {I_slice : SemTyInterp T GF pc}
    (br : SliceSemBridge pc H_elem.semInterp I_slice)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx slicePolyTy I_slice)
    (xs_hi : List H_elem.HiTy) (hlen : es.length = xs_hi.length)
    (he : ∀ k (hk : k < es.length) v,
      OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx k) es[k] elemTy v ⊢@{IProp GF}
        H_elem.ownRel γt (xs_hi[k]'(by omega)) v)
    {i : Nat} (hi : i < vs.length) :
    OwnValPlace env L Γ Γ_symB S γt F p (.slice elemTy_v es) (.slice elemTy) slicePolyTy (.slice vs) ⊢@{IProp GF}
      ∃ (hix : i < xs_hi.length),
        H_elem.ownHiPlace γt (sliceElemPlace p br.elem_sz i) (xs_hi[i]'hix) (vs[i]'hi) ∗
        (∀ (a' : H_elem.HiTy) (v' : LLBCVal),
          H_elem.ownHiPlace γt (sliceElemPlace p br.elem_sz i) a' v' -∗
          (sliceHiTyRelWithSem H_elem I_slice br).ownHiPlace γt p (xs_hi.set i a') (.slice (vs.set i v'))) := by
  iintro Hpl
  ihave Hhi := OwnValPlace_to_ownHiPlace_of_ownRel env L Γ Γ_symB S γt F p (.slice elemTy_v es)
    (.slice elemTy) slicePolyTy (.slice vs) (H_τ := sliceHiTyRelWithSem H_elem I_slice br) xs_hi
    (OwnValLoanFrac_slice_ownRel env L Γ Γ_symB S γt F I_slice br elemTy_v elemTy es xs_hi (.slice vs) hlen he)
    hcoh $$ Hpl
  iapply (slice_ownHiPlace_index_acc_withSem H_elem I_slice br γt p xs_hi vs hi)
  iexact Hhi

/-- Placed sized `&mut T` dereference (`*p`) accessor on `OwnValPlace`. -/
theorem OwnValPlace_borrowMut_sized_deref_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (ℓ : LLBC.Loan) (inner : SymVal) (ρ : RegionVar) (innerTy : SymTy)
    (refPolyTy innerPolyTy : PolyTyId) (v_llbc : LLBCVal) {rty : ResolvedTy}
    (hsized : isUnsizedTarget env innerTy = false)
    (hpr : env.hκ.toInstCtx.resolvePoly? refPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle refPolyTy = .ok (.Ref .Mutable innerPolyTy)) :
    OwnValPlace env L Γ Γ_symB S γt F p (.borrowMut ℓ inner) (.ref ρ innerTy .Mut) refPolyTy v_llbc ⊢@{IProp GF}
      ∃ (p' : MrPlace) (v_in : LLBCVal),
        ⌜v_llbc = .borrowMut (L ℓ) v_in⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
        (L ℓ ↦addr p') ∗
        OwnValPlace env L Γ Γ_symB S γt F.atInner p' inner innerTy innerPolyTy v_in ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_in' : BorShrFracMap) (inner' : SymVal) (v_in' : LLBCVal),
          ⌜L' ℓ = L ℓ⌝ -∗
          live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty -∗
          OwnValPlace env L' Γ' Γ_symB' S' γt F_in' p' inner' innerTy innerPolyTy v_in' -∗
          OwnValPlace env L' Γ' Γ_symB' S' γt (F.plugPath [0] F_in') p
            (.borrowMut ℓ inner') (.ref ρ innerTy .Mut) refPolyTy (.borrowMut (L ℓ) v_in')) := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc hsized).mp $$ Hfrac with
    ⟨%v_in, %hv, Hin⟩
  subst hv
  rw [ownValPlace_refMut env.hκ.toInstCtx hpr hgp γt p (L ℓ) v_in]
  icases Hpl with ⟨%p', Hpts, #Haddr, Hpl_in⟩
  iexists p', v_in
  isplitr; · ipureintro; rfl
  isplitl [Hpts]; · iexact Hpts
  isplitr; · iexact Haddr
  isplitl [Hin Hpl_in]; · iframe Hin Hpl_in
  iintro %L' %Γ' %Γ_symB' %S' %F_in' %inner' %v_in' %hLℓ Hpts' ⟨Hin', Hpl_in'⟩
  isplitl [Hin']
  · iapply (OwnValLoanFrac_borrowMut_sized_iff env L' Γ' Γ_symB' S' γt
      (F.plugPath [0] F_in') ℓ inner' ρ innerTy (.borrowMut (L ℓ) v_in') hsized).2
    iexists v_in'; isplitr; · ipureintro; rw [hLℓ]
    have heq_f : ((F.plugPath [0] F_in').atInner) = F_in' := by
      simpa [BorShrFracMap.atInner] using BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 .hole F F_in'
    rw [heq_f]
    iexact Hin'
  · rw [ownValPlace_refMut env.hκ.toInstCtx hpr hgp γt p (L ℓ) v_in']
    iexists p'; iframe Hpts' Haddr Hpl_in'

/-- Uniform placed shared `&T` dereference (`*p`) accessor on `OwnValPlace` for any pinned
    `S.get? (L ℓ) = some e`, exposing `e.tokOf γt q (L ℓ)` alongside `live_place_pts` and `(L ℓ ↦addr p')`. -/
theorem OwnValPlace_borrowShr_deref_pinned (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (ℓ : LLBC.Loan) (ty_b : SymTy) (ρ : RegionVar) (innerTy : SymTy)
    (refPolyTy innerPolyTy : PolyTyId) (v_llbc : LLBCVal)
    {e : ShrLoanPinEntry T GF Eff pc} {rty : ResolvedTy}
    (hp : S.get? (L ℓ) = some e)
    (hpr : env.hκ.toInstCtx.resolvePoly? refPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle refPolyTy = .ok (.Ref .Immutable innerPolyTy))
    (hne : v_llbc ≠ .bot) (hno : v_llbc.hasOuterLoan = false) :
    OwnValPlace env L Γ Γ_symB S γt F p (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) refPolyTy v_llbc ⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (p_wide p_thin : MrPlace) (q : Qp),
        ⌜v_llbc = .borrowShr ℓ_w ∧ F.get? [] ℓ = some q⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p_wide.ptr) rty.ty ∗
        (ℓ_w ↦addr p_wide) ∗
        (L ℓ ↦addr p_thin) ∗
        (⌜ℓ_w = L ℓ ∧ p_wide = p_thin⌝ ∨
          ⌜isUnsizedTarget env innerTy = true⌝ ∗
            ∃ N : Nat,
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                (∃ vs, e.valLlbc = .array vs ∧ vs.length = N)⌝) ∗
        e.tokOf γt q (L ℓ) ∗
        (live_place_pts T pc.env p (.own 1) (.Ptr p_wide.ptr) rty.ty -∗
          e.tokOf γt q (L ℓ) -∗
          OwnValPlace env L Γ Γ_symB S γt F p (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared)
            refPolyTy (.borrowShr ℓ_w)) := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hp).mp $$ Hfrac with
    ⟨%ℓ_w, %q, %⟨hv, hq⟩, Hdisj, Htok⟩
  subst hv
  rw [ownValPlace_refShr env.hκ.toInstCtx hpr hgp γt p hne hno]
  icases Hpl with ⟨%ℓ₀, %p_wide, %hℓ, Hpts, #Haddr_w⟩
  obtain rfl := LLBCVal.borrowShr.inj hℓ
  icases Hdisj with ⟨%heq | ⟨%hu, %p_thin, %p_wide', %N, #Ha_thin, #Ha_wide', %hpw⟩⟩
  · subst heq
    iexists (L ℓ), p_wide, p_wide, q
    isplitr; · ipureintro; exact ⟨rfl, hq⟩
    isplitl [Hpts]; · iexact Hpts
    isplitr; · iexact Haddr_w
    isplitr; · iexact Haddr_w
    isplitr; · ileft; ipureintro; exact ⟨rfl, rfl⟩
    isplitl [Htok]; · iexact Htok
    iintro Hpts' Htok'
    isplitl [Htok']
    · iapply (OwnValLoanFrac_borrowShr_of_native env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy hq hp)
      iexact Htok'
    · rw [ownValPlace_refShr env.hκ.toInstCtx hpr hgp γt p (by simp) (by simp [LLBCVal.hasOuterLoan])]
      iexists (L ℓ), p_wide; isplitr; · ipureintro; rfl
      iframe Hpts' Haddr_w
  · ihave %heq_w := loanAddrTok_agree_wand $$ Haddr_w Ha_wide'
    subst heq_w
    iexists ℓ_w, p_wide, p_thin, q
    isplitr; · ipureintro; exact ⟨rfl, hq⟩
    isplitl [Hpts]; · iexact Hpts
    isplitr; · iexact Haddr_w
    isplitr; · iexact Ha_thin
    isplitr
    · iright; isplitr; · ipureintro; exact hu
      iexists N; ipureintro; exact hpw
    isplitl [Htok]; · iexact Htok
    iintro Hpts' Htok'
    isplitl [Htok']
    · iapply (OwnValLoanFrac_borrowShr_of_wide env L Γ Γ_symB S γt F ℓ ℓ_w ty_b ρ innerTy
        p_thin p_wide N hu hq hp hpw.1 hpw.2.1 hpw.2.2.1 hpw.2.2.2.1 hpw.2.2.2.2)
      iframe Ha_thin Haddr_w Htok'
    · rw [ownValPlace_refShr env.hκ.toInstCtx hpr hgp γt p (by simp) (by simp [LLBCVal.hasOuterLoan])]
      iexists ℓ_w, p_wide; isplitr; · ipureintro; rfl
      iframe Hpts' Haddr_w

/-- Placed shared `&T` dereference (`*p`) accessor on `OwnValPlace`, exposing `H_inner.shrHiPlace` at `p_thin`. -/
theorem OwnValPlace_borrowShr_deref_shrHiPlace (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (ℓ : LLBC.Loan) (ty_b : SymTy) (ρ : RegionVar) (innerTy : SymTy)
    (refPolyTy innerPolyTy : PolyTyId) (v_llbc : LLBCVal)
    {H_inner : HiTyRel T GF Eff pc} {a : H_inner.HiTy} {w : H_inner.ShrWit} {u : LLBCVal}
    {rty : ResolvedTy}
    (hp : S.Pins (L ℓ) H_inner a w u)
    (hpr : env.hκ.toInstCtx.resolvePoly? refPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle refPolyTy = .ok (.Ref .Immutable innerPolyTy))
    (hne : v_llbc ≠ .bot) (hno : v_llbc.hasOuterLoan = false) :
    OwnValPlace env L Γ Γ_symB S γt F p (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) refPolyTy v_llbc ⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (p_wide p_thin : MrPlace) (q : Qp),
        ⌜v_llbc = .borrowShr ℓ_w ∧ F.get? [] ℓ = some q⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p_wide.ptr) rty.ty ∗
        (ℓ_w ↦addr p_wide) ∗
        (L ℓ ↦addr p_thin) ∗
        (⌜ℓ_w = L ℓ ∧ p_wide = p_thin⌝ ∨
          ⌜isUnsizedTarget env innerTy = true⌝ ∗
            ∃ N : Nat,
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                (∃ vs, u = .array vs ∧ vs.length = N)⌝) ∗
        H_inner.shrHiPlace γt q p_thin a w u ∗
        (live_place_pts T pc.env p (.own 1) (.Ptr p_wide.ptr) rty.ty -∗
          H_inner.shrHiPlace γt q p_thin a w u -∗
          OwnValPlace env L Γ Γ_symB S γt F p (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared)
            refPolyTy (.borrowShr ℓ_w)) := by
  iintro H
  icases (OwnValPlace_borrowShr_deref_pinned env L Γ Γ_symB S γt F p ℓ ty_b ρ innerTy
      refPolyTy innerPolyTy v_llbc hp hpr hgp hne hno) $$ H with
    ⟨%ℓ_w, %p_wide, %p_thin, %q, %hpq, Hpts, #Haddr_w, #Haddr_thin, Hdisj, Htok, Hclose⟩
  irevert Htok; rw [ShrLoanPinEntry.tokOf_hi_one]; iintro Htok
  icases hiLoanShrTok_addr_agree H_inner γt q (L ℓ) p_thin a w u $$ Haddr_thin Htok with ⟨_, Hshr⟩
  iexists ℓ_w, p_wide, p_thin, q
  isplitr; · ipureintro; exact hpq
  isplitl [Hpts]; · iexact Hpts
  isplitr; · iexact Haddr_w
  isplitr; · iexact Haddr_thin
  isplitl [Hdisj]; · irevert Hdisj; rw [ShrLoanPinEntry.valLlbc_hi]; iintro Hdisj; iexact Hdisj
  isplitl [Hshr]; · iexact Hshr
  iintro Hpts' Hshr'
  iapply Hclose $$ Hpts' [Hshr']
  iapply hiLoanShrTok_of_shrHiPlace H_inner γt q (L ℓ) p_thin a w u $$ Haddr_thin Hshr'

/-- Placed shared `&T` dereference (`*p`) accessor for scaled field-pinned `.hi` entries (`[P2-1]`). -/
theorem OwnValPlace_borrowShr_deref_shrHiPlace_scaled (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (ℓ : LLBC.Loan) (ty_b : SymTy) (ρ : RegionVar) (innerTy : SymTy)
    (refPolyTy innerPolyTy : PolyTyId) (v_llbc : LLBCVal)
    {H_inner : HiTyRel T GF Eff pc} {a : H_inner.HiTy} {w : H_inner.ShrWit} {u : LLBCVal}
    {scale? : Option Qp} {rty : ResolvedTy}
    (hp : S.PinsScaled (L ℓ) H_inner a w u scale?)
    (hpr : env.hκ.toInstCtx.resolvePoly? refPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle refPolyTy = .ok (.Ref .Immutable innerPolyTy))
    (hne : v_llbc ≠ .bot) (hno : v_llbc.hasOuterLoan = false) :
    OwnValPlace env L Γ Γ_symB S γt F p (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) refPolyTy v_llbc ⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (p_wide p_thin : MrPlace) (q : Qp),
        ⌜v_llbc = .borrowShr ℓ_w ∧ F.get? [] ℓ = some q⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p_wide.ptr) rty.ty ∗
        (ℓ_w ↦addr p_wide) ∗
        (L ℓ ↦addr p_thin) ∗
        (⌜ℓ_w = L ℓ ∧ p_wide = p_thin⌝ ∨
          ⌜isUnsizedTarget env innerTy = true⌝ ∗
            ∃ N : Nat,
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                (∃ vs, u = .array vs ∧ vs.length = N)⌝) ∗
        H_inner.shrHiPlace γt (optScaleQp scale? q) p_thin a w u ∗
        (live_place_pts T pc.env p (.own 1) (.Ptr p_wide.ptr) rty.ty -∗
          H_inner.shrHiPlace γt (optScaleQp scale? q) p_thin a w u -∗
          OwnValPlace env L Γ Γ_symB S γt F p (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared)
            refPolyTy (.borrowShr ℓ_w)) := by
  iintro H
  icases (OwnValPlace_borrowShr_deref_pinned env L Γ Γ_symB S γt F p ℓ ty_b ρ innerTy
      refPolyTy innerPolyTy v_llbc hp hpr hgp hne hno) $$ H with
    ⟨%ℓ_w, %p_wide, %p_thin, %q, %hpq, Hpts, #Haddr_w, #Haddr_thin, Hdisj, Htok, Hclose⟩
  irevert Htok; rw [ShrLoanPinEntry.tokOf_hi_scaled]; iintro Htok
  icases hiLoanShrTok_addr_agree H_inner γt (optScaleQp scale? q) (L ℓ) p_thin a w u $$
    Haddr_thin Htok with ⟨_, Hshr⟩
  iexists ℓ_w, p_wide, p_thin, q
  isplitr; · ipureintro; exact hpq
  isplitl [Hpts]; · iexact Hpts
  isplitr; · iexact Haddr_w
  isplitr; · iexact Haddr_thin
  isplitl [Hdisj]; · irevert Hdisj; rw [ShrLoanPinEntry.valLlbc_hi]; iintro Hdisj; iexact Hdisj
  isplitl [Hshr]; · iexact Hshr
  iintro Hpts' Hshr'
  iapply Hclose $$ Hpts' [Hshr']
  iapply hiLoanShrTok_of_shrHiPlace H_inner γt (optScaleQp scale? q) (L ℓ) p_thin a w u $$ Haddr_thin Hshr'

/-- Placed `Box<T>` dereference (`*b`) accessor on `OwnValPlace` (built-in `PolyTyDef.Box`). -/
theorem OwnValPlace_box_deref_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p p_heap : MrPlace)
    (inner : SymVal) (innerTy : SymTy) (boxPolyTy innerPolyTy : PolyTyId)
    {alloc? : Option PolyTyId} {rty : ResolvedTy} (inner_v : LLBCVal)
    (hres : env.hκ.toInstCtx.resolvePoly? boxPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle boxPolyTy = .ok (.Box innerPolyTy alloc?)) :
    OwnValPlace env L Γ Γ_symB S γt F p (.box inner) (.box innerTy) boxPolyTy (.box p_heap inner_v) ⊢@{IProp GF}
      live_place_pts T pc.env p (.own 1) (.Ptr p_heap.ptr) rty.ty ∗
      OwnValPlace env L Γ Γ_symB S γt F.atInner p_heap inner innerTy innerPolyTy inner_v ∗
      (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
         (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
         (F_in' : BorShrFracMap) (inner' : SymVal) (inner_v' : LLBCVal),
        live_place_pts T pc.env p (.own 1) (.Ptr p_heap.ptr) rty.ty -∗
        OwnValPlace env L' Γ' Γ_symB' S' γt F_in' p_heap inner' innerTy innerPolyTy inner_v' -∗
        OwnValPlace env L' Γ' Γ_symB' S' γt (F.plugPath [0] F_in') p
          (.box inner') (.box innerTy) boxPolyTy (.box p_heap inner_v')) := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).mp $$ Hfrac with Hin
  icases ownValPlace_box_focus env.hκ.toInstCtx hres hgp γt p p_heap inner_v $$ Hpl with
    ⟨Hpts, Hpl_in, Hwand⟩
  isplitl [Hpts]; · iexact Hpts
  isplitl [Hin Hpl_in]; · iframe Hin Hpl_in
  iintro %L' %Γ' %Γ_symB' %S' %F_in' %inner' %inner_v' Hpts' ⟨Hin', Hpl_in'⟩
  isplitl [Hin']
  · iapply (OwnValLoanFrac_box_iff env L' Γ' Γ_symB' S' γt (F.plugPath [0] F_in') inner' innerTy p_heap inner_v').mpr
    have heq_f : ((F.plugPath [0] F_in').atInner) = F_in' := by
      simpa [BorShrFracMap.atInner] using BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 .hole F F_in'
    rw [heq_f]
    iexact Hin'
  · iapply Hwand $$ %inner_v' Hpts' Hpl_in'

/-- Placed `alloc::boxed::Box<T, Global>` (`adt.isBox = true`) dereference (`*b`) accessor. -/
theorem OwnValPlace_adtBox_deref_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p p_heap : MrPlace)
    (inner : SymVal) (innerTy : SymTy) (boxPolyTy innerPolyTy : PolyTyId)
    {rty : ResolvedTy} {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst}
    {trArgs' : List TraitRefId} {adt : PolyAdtDecl} {mConsts' : List Int}
    {rTraits' : List ResolvedTraitRef} (inner_v : LLBCVal)
    (hres : env.hκ.toInstCtx.resolvePoly? boxPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle boxPolyTy = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotAlias : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle env.hκ.toInstCtx.monoEnv cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hbox : adt.isBox = true) (ht0 : tArgs[0]? = some innerPolyTy) :
    OwnValPlace env L Γ Γ_symB S γt F p (.box inner) (.box innerTy) boxPolyTy (.box p_heap inner_v) ⊢@{IProp GF}
      live_place_pts T pc.env p (.own 1) (.Ptr p_heap.ptr) rty.ty ∗
      OwnValPlace env L Γ Γ_symB S γt F.atInner p_heap inner innerTy innerPolyTy inner_v ∗
      (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
         (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
         (F_in' : BorShrFracMap) (inner' : SymVal) (inner_v' : LLBCVal),
        live_place_pts T pc.env p (.own 1) (.Ptr p_heap.ptr) rty.ty -∗
        OwnValPlace env L' Γ' Γ_symB' S' γt F_in' p_heap inner' innerTy innerPolyTy inner_v' -∗
        OwnValPlace env L' Γ' Γ_symB' S' γt (F.plugPath [0] F_in') p
          (.box inner') (.box innerTy) boxPolyTy (.box p_heap inner_v')) := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).mp $$ Hfrac with Hin
  icases ownValPlace_adtBox_focus env.hκ.toInstCtx hres hgp hadt hnotAlias hct rfl hbox ht0
      γt p p_heap inner_v $$ Hpl with ⟨Hpts, Hpl_in, Hwand⟩
  isplitl [Hpts]; · iexact Hpts
  isplitl [Hin Hpl_in]; · iframe Hin Hpl_in
  iintro %L' %Γ' %Γ_symB' %S' %F_in' %inner' %inner_v' Hpts' ⟨Hin', Hpl_in'⟩
  isplitl [Hin']
  · iapply (OwnValLoanFrac_box_iff env L' Γ' Γ_symB' S' γt (F.plugPath [0] F_in') inner' innerTy p_heap inner_v').mpr
    have heq_f : ((F.plugPath [0] F_in').atInner) = F_in' := by
      simpa [BorShrFracMap.atInner] using BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 .hole F F_in'
    rw [heq_f]
    iexact Hin'
  · iapply Hwand $$ %inner_v' Hpts' Hpl_in'

/-- Placed unsized `&mut [T]` dereference (`*p`, stored at Layer 3 as `.borrowRes (L ℓ)`) accessor,
    returning `(L ℓ ↦addr p')`, `I_slice.ownPlace`, and `OwnValLoanFrac` on the inner slice. -/
theorem OwnValPlace_borrowMut_slice_deref_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (ℓ : LLBC.Loan) (inner : SymVal) (ρ : RegionVar) (elemTy : SymTy)
    (refPolyTy innerPolyTy : PolyTyId) (v_llbc : LLBCVal)
    {I_slice : SemTyInterp T GF pc} {rty : ResolvedTy}
    (hsem : env.resolveSem? (.slice elemTy) = some I_slice)
    (hunsized : I_slice.resolvedTy.pointee.layout.isSized = false)
    (hpr : env.hκ.toInstCtx.resolvePoly? refPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle refPolyTy = .ok (.Ref .Mutable innerPolyTy)) :
    OwnValPlace env L Γ Γ_symB S γt F p (.borrowMut ℓ inner) (.ref ρ (.slice elemTy) .Mut) refPolyTy v_llbc ⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (p' : MrPlace) (v_in : LLBCVal),
        ⌜v_llbc = .borrowRes ℓ_w⌝ ∗
        live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty ∗
        (ℓ_w ↦addr p') ∗
        I_slice.ownPlace γt p' v_in ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.atInner inner (.slice elemTy) v_in ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_in' : BorShrFracMap) (inner' : SymVal) (v_in' : LLBCVal),
          ⌜L' ℓ = L ℓ ∧
            (∀ elemTy' es', inner' = .slice elemTy' es' →
              (∃ elemTy es, inner = .slice elemTy es ∧ es'.length = es.length) ∨
                p'.ptr.metadata = some (.ElementCount (Int.ofNat es'.length)))⌝ -∗
          live_place_pts T pc.env p (.own 1) (.Ptr p'.ptr) rty.ty -∗
          I_slice.ownPlace γt p' v_in' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_in' inner' (.slice elemTy) v_in' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugPath [0] F_in') (.borrowMut ℓ inner')
            (.ref ρ (.slice elemTy) .Mut) (.borrowRes ℓ_w) ∗
          ownValPlace env.hκ.toInstCtx γt p refPolyTy (.borrowRes ℓ_w)) := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ inner ρ (.slice elemTy) v_llbc
      hsem hunsized).mp $$ Hfrac with ⟨%ℓ_w, %p', %v_in, %hv, #Haddr, Hdisj, Hsl_pl, Hsl_val⟩
  subst hv
  icases ovs_eq_entails (ownValPlace_refMut_borrowRes env.hκ.toInstCtx hpr hgp γt p ℓ_w) $$ Hpl with
    ⟨%p₀', Hpts, #Haddr0⟩
  ihave %heq := loanAddrTok_agree_wand $$ Haddr0 Haddr
  subst heq
  iexists ℓ_w, p₀', v_in
  isplitr; · ipureintro; rfl
  isplitl [Hpts]; · iexact Hpts
  isplitr; · iexact Haddr0
  isplitl [Hsl_pl]; · iexact Hsl_pl
  isplitl [Hsl_val]; · iexact Hsl_val
  icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ha_thin, #Hpm, %hmeta, %hw, %hal, %hlen, %harrTy⟩⟩
  · iintro %L' %Γ' %Γ_symB' %S' %F_in' %inner' %v_in' %⟨hLℓ, _⟩ Hpts' Hsl_pl' Hsl_val'
    have heq' : ℓ_w = L' ℓ := heq.trans hLℓ.symm
    isplitl [Hsl_pl' Hsl_val']
    · rw [heq']
      iapply (OwnValLoanFrac_borrowMut_unsized_of_native env L' Γ' Γ_symB' S' γt
        (F.plugPath [0] F_in') ℓ inner' ρ (.slice elemTy) p₀' v_in' hsem hunsized)
      isplitr; · rw [← heq']; iexact Haddr0
      isplitl [Hsl_pl']; · iexact Hsl_pl'
      have heq_f : ((F.plugPath [0] F_in').atInner) = F_in' := by
        simpa [BorShrFracMap.atInner] using BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 .hole F F_in'
      rw [heq_f]
      iexact Hsl_val'
    · iapply (ovs_eq_entails (ownValPlace_refMut_borrowRes env.hκ.toInstCtx hpr hgp γt p ℓ_w).symm)
      iexists p₀'; iframe Hpts' Haddr0
  · iintro %L' %Γ' %Γ_symB' %S' %F_in' %inner' %v_in' %⟨hLℓ, hsliceLen⟩ Hpts' Hsl_pl' Hsl_val'
    have hpm_wide : p₀'.ptr.metadata = some (.ElementCount (Int.ofNat N)) := by
      rw [hw]; simp [ThinPointer.widen]
    isplitl [Hsl_pl' Hsl_val']
    · iapply (OwnValLoanFrac_borrowMut_unsized_of_wide env L' Γ' Γ_symB' S' γt
        (F.plugPath [0] F_in') ℓ ℓ_w inner' ρ (.slice elemTy) p_thin p₀' N arrMiniTy id off v_in' hsem hunsized
        hmeta hw hal (slice_match_of_eq_len inner inner' p₀' N hlen hpm_wide hsliceLen) harrTy)
      isplitr; · iexact Haddr0
      isplitr; · rw [hLℓ]; iexact Ha_thin
      isplitr; · iexact Hpm
      isplitl [Hsl_pl']; · iexact Hsl_pl'
      have heq_f : ((F.plugPath [0] F_in').atInner) = F_in' := by
        simpa [BorShrFracMap.atInner] using BorShrFracMap.plugPath_atIdx_eq_plugCtx 0 .hole F F_in'
      rw [heq_f]
      iexact Hsl_val'
    · iapply (ovs_eq_entails (ownValPlace_refMut_borrowRes env.hκ.toInstCtx hpr hgp γt p ℓ_w).symm)
      iexists p₀'; iframe Hpts' Haddr0

end PlacedSubAccessors

/-! ### 1.5 Multi-Step Pure Field/Element Offsets & Placed Projection Accessors (`[P2-3]`) -/

section PureProjOffsetsAndPlacedFocus

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Structural byte-offset and MiniRust pointee-type computation along pure value-projection
    contexts (`tuple`, `variant`, `array`, `slice`) starting from `ty_mr : MiniRust.Ty`. -/
def _root_.Aeneas.Sym.SymValCtx.fieldPlaceOffsetWithTy? (T : Type) [Target T] :
    SymValCtx → _root_.MiniRust.Ty → Option (Offset × _root_.MiniRust.Ty)
  | .hole, ty_mr => some (Size.ZERO, ty_mr)
  | .tuple pre C_i _, .Tuple sizedFields _ _ => do
    let (off_i, ty_i) ← sizedFields[pre.length]?
    let (off_in, ty_in) ← fieldPlaceOffsetWithTy? T C_i ty_i
    return (off_i + off_in, ty_in)
  | .variant _ _ disc pre C_i _, .Enum vmap _ _ _ _ => do
    let var ← vmap.get disc
    match var.ty with
    | .Tuple vSized _ _ =>
      let (off_i, ty_i) ← vSized[pre.length]?
      let (off_in, ty_in) ← fieldPlaceOffsetWithTy? T C_i ty_i
      return (off_i + off_in, ty_in)
    | _ => none
  | .array _ pre C_i _, .Array mElem _ =>
    match mElem.layout? T with
    | some (.Sized elemSz _) => do
      let (off_in, ty_in) ← fieldPlaceOffsetWithTy? T C_i mElem
      return (({ raw := pre.length * elemSz.raw } : Offset) + off_in, ty_in)
    | _ => none
  | .slice _ pre C_i _, .Slice mElem =>
    match mElem.layout? T with
    | some (.Sized elemSz _) => do
      let (off_in, ty_in) ← fieldPlaceOffsetWithTy? T C_i mElem
      return (({ raw := pre.length * elemSz.raw } : Offset) + off_in, ty_in)
    | _ => none
  | _, _ => none

/-- Structural byte-offset along pure value-projection contexts (`SymValCtx.fieldPlaceOffsetWithTy?`). -/
def _root_.Aeneas.Sym.SymValCtx.fieldPlaceOffset? (T : Type) [Target T]
    (C : SymValCtx) (ty_mr : _root_.MiniRust.Ty) : Option Offset :=
  (SymValCtx.fieldPlaceOffsetWithTy? T C ty_mr).map Prod.fst

/-- Place projection matching `C` (`p` unchanged at `.hole` to preserve DST metadata, and
    `placeOffset p off` for non-hole projections). -/
def _root_.Aeneas.Sym.SymValCtx.projPlace (C : SymValCtx) (p : MrPlace) (off : Offset) : MrPlace :=
  match C with
  | .hole => p
  | _ => placeOffset p off

@[simp] theorem SymValCtx.fieldPlaceOffsetWithTy?_hole (T : Type) [Target T]
    (ty_mr : _root_.MiniRust.Ty) :
    SymValCtx.fieldPlaceOffsetWithTy? T .hole ty_mr = some (Size.ZERO, ty_mr) := rfl

@[simp] theorem SymValCtx.fieldPlaceOffset?_hole (T : Type) [Target T]
    (ty_mr : _root_.MiniRust.Ty) :
    SymValCtx.fieldPlaceOffset? T .hole ty_mr = some Size.ZERO := rfl

@[simp] theorem SymValCtx.projPlace_hole (p : MrPlace) (off : Offset) :
    SymValCtx.projPlace .hole p off = p := rfl

private theorem offset_add_zero (o : Offset) : o + Size.ZERO = o := by
  cases o; rfl

theorem SymValCtx.projPlace_step_nonHole {C_outer C_in : SymValCtx} (hne : C_outer ≠ .hole)
    (p : MrPlace) (o₁ o₂ : Offset) (hzero : C_in = .hole → o₂ = Size.ZERO) :
    C_outer.projPlace p (o₁ + o₂) = C_in.projPlace (placeOffset p o₁) o₂ := by
  cases C_outer
  case hole => exact absurd rfl hne
  all_goals
    cases C_in
    case hole => simp [SymValCtx.projPlace, hzero rfl, offset_add_zero]
    all_goals simp [SymValCtx.projPlace]; cases o₁; cases o₂; rfl

theorem ovs_list_append_cons_inj {α : Type} :
    ∀ {pre₁ pre₂ post₁ post₂ : List α} {x₁ x₂ : α},
      pre₁ ++ x₁ :: post₁ = pre₂ ++ x₂ :: post₂ →
      pre₁.length = pre₂.length →
      pre₁ = pre₂ ∧ x₁ = x₂ ∧ post₁ = post₂
  | [], [], _, _, _, _, heq, _ => by
    simp only [List.nil_append, List.cons.injEq] at heq; exact ⟨rfl, heq.1, heq.2⟩
  | [], _ :: _, _, _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, _, _, hlen => by simp at hlen
  | a :: pre₁, b :: pre₂, post₁, post₂, x₁, x₂, heq, hlen => by
    simp only [List.cons_append, List.cons.injEq, List.length_cons, Nat.succ.injEq] at heq hlen
    obtain ⟨rfl, rfl, rfl⟩ := ovs_list_append_cons_inj heq.2 hlen
    exact ⟨congrArg (· :: pre₁) heq.1, rfl, rfl⟩

theorem BorShrFracMap.plugPath_cons_plugCtx (k : Nat) (C : SymValCtx) (F F_hole : BorShrFracMap) :
    F.plugPath [k] ((F.atIdx k).plugCtx C F_hole) = F.plugPath (k :: symValCtxPath C) F_hole := by
  apply congrArg BorShrFracMap.mk
  funext p ℓ
  cases p with
  | nil => simp
  | cons hd tl =>
    by_cases h : hd = k
    · subst h
      simp only [BorShrFracMap.plugPath, BorShrFracMap.plugCtx, BorShrFracMap.atIdx,
        List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
        beq_self_eq_true, List.drop_succ_cons, List.drop_zero, ↓reduceIte]
      have hbeq : (hd :: tl.take (symValCtxPath C).length == hd :: symValCtxPath C) =
          (tl.take (symValCtxPath C).length == symValCtxPath C) := by simp
      rw [hbeq]
    · simp only [BorShrFracMap.plugPath, BorShrFracMap.plugCtx,
        List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero]
      have hf1 : ([hd] == [k]) = false := beq_false_of_ne (fun heq => h (List.cons.inj heq).1)
      have hf2 : (hd :: tl.take (symValCtxPath C).length == k :: symValCtxPath C) = false :=
        beq_false_of_ne (fun heq => h (List.cons.inj heq).1)
      simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte]

/-- Witness relating a multi-step pure projection context `C` and outer `(p, τ, polyTy, v_llbc)` to
    the focused `(p_sub, τ_sub, polySub, v_sub)` and Layer-3 plugger `repl : LLBCVal → LLBCVal`. -/
inductive OwnValPureProjShape {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) :
    MrPlace → SymValCtx → SymTy → PolyTyId → LLBCVal →
    MrPlace → SymTy → PolyTyId → LLBCVal → (LLBCVal → LLBCVal) → Prop where
  | hole (p : MrPlace) (τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal) :
      OwnValPureProjShape env p .hole τ polyTy v_llbc p τ polyTy v_llbc id
  | tuple (p : MrPlace) {pre post : List SymVal} {C_i : SymValCtx}
      {τ_pre : List SymTy} {τ_mid : SymTy} {τ_post : List SymTy}
      {polyTy fieldPolyTy : PolyTyId}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {p_sub : MrPlace} {τ_sub : SymTy} {polySub : PolyTyId} {v_sub : LLBCVal}
      {repl : LLBCVal → LLBCVal}
      {fs : FieldHiList T GF Eff pc} {tupSem : SemTyInterp T GF pc}
      (br : TupleSemBridge pc fs tupSem)
      (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy tupSem)
      (j : Fin fs.len) (hjs : j.1 < br.sizedFields.length)
      (hfieldCoh : PolyTyMatchesSem env.hκ.toInstCtx fieldPolyTy (fs.get j).semInterp)
      (hpre_j : pre.length = j.1)
      (hlen_fs : pre.length + 1 + post.length = fs.len)
      (hτ_pre : τ_pre.length = pre.length) (hτ_post : τ_post.length = post.length)
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : OwnValPureProjShape env (placeOffset p (br.sizedFields[j.1]'hjs).1) C_i
        τ_mid fieldPolyTy v_mid p_sub τ_sub polySub v_sub repl) :
      OwnValPureProjShape env p (.tuple pre C_i post) (.tuple (τ_pre ++ τ_mid :: τ_post))
        polyTy (.tuple (vs_pre ++ v_mid :: vs_post)) p_sub τ_sub polySub v_sub
        (fun u => .tuple (vs_pre ++ repl u :: vs_post))
  | struct (p : MrPlace) {tid : TypeDeclId} {rs : List RegionVar} {ts : List SymTy}
      {cs : List Int} {trs : List SymTraitRef}
      {pre post : List SymVal} {C_i : SymValCtx}
      {τ_pre : List SymTy} {τ_mid : SymTy} {τ_post : List SymTy}
      {polyTy fieldPolyTy : PolyTyId}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {p_sub : MrPlace} {τ_sub : SymTy} {polySub : PolyTyId} {v_sub : LLBCVal}
      {repl : LLBCVal → LLBCVal}
      {fs : FieldHiList T GF Eff pc} {tupSem : SemTyInterp T GF pc}
      (br : TupleSemBridge pc fs tupSem)
      (hstruct : structFieldSymTys? env.krate tid rs ts cs trs = some (τ_pre ++ τ_mid :: τ_post))
      (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy tupSem)
      (j : Fin fs.len) (hjs : j.1 < br.sizedFields.length)
      (hfieldCoh : PolyTyMatchesSem env.hκ.toInstCtx fieldPolyTy (fs.get j).semInterp)
      (hpre_j : pre.length = j.1)
      (hlen_fs : pre.length + 1 + post.length = fs.len)
      (hτ_pre : τ_pre.length = pre.length) (hτ_post : τ_post.length = post.length)
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : OwnValPureProjShape env (placeOffset p (br.sizedFields[j.1]'hjs).1) C_i
        τ_mid fieldPolyTy v_mid p_sub τ_sub polySub v_sub repl) :
      OwnValPureProjShape env p (.tuple pre C_i post) (.adt tid rs ts cs trs)
        polyTy (.tuple (vs_pre ++ v_mid :: vs_post)) p_sub τ_sub polySub v_sub
        (fun u => .tuple (vs_pre ++ repl u :: vs_post))
  | variant (p : MrPlace) {tyId : TypeDeclId} {vid_sym : VariantId} {disc : Int}
      {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {pre post : List SymVal} {C_i : SymValCtx}
      {τ_pre : List SymTy} {τ_mid : SymTy} {τ_post : List SymTy}
      {polyTy fieldPolyTy : PolyTyId}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {p_sub : MrPlace} {τ_sub : SymTy} {polySub : PolyTyId} {v_sub : LLBCVal}
      {repl : LLBCVal → LLBCVal}
      {vars : List (EnumVariantHiSpec T GF Eff pc)} {enumSem : SemTyInterp T GF pc}
      (br : EnumSemBridge pc vars enumSem) (vid : Fin vars.length)
      (hdisc : (vars[vid]).disc = disc)
      (henum : enumVariantFieldSymTys? env.krate tyId vid_sym disc rs ts cs trs =
        some (τ_pre ++ τ_mid :: τ_post))
      (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy enumSem)
      (j : Fin (vars[vid]).fields.len) (hjs : j.1 < (vars[vid]).sizedFields.length)
      (hfieldCoh : PolyTyMatchesSem env.hκ.toInstCtx fieldPolyTy ((vars[vid]).fields.get j).semInterp)
      (hpre_j : pre.length = j.1)
      (hlen_fs : pre.length + 1 + post.length = (vars[vid]).fields.len)
      (hτ_pre : τ_pre.length = pre.length) (hτ_post : τ_post.length = post.length)
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : OwnValPureProjShape env (placeOffset p ((vars[vid]).sizedFields[j.1]'hjs).1) C_i
        τ_mid fieldPolyTy v_mid p_sub τ_sub polySub v_sub repl) :
      OwnValPureProjShape env p (.variant tyId vid_sym disc pre C_i post) (.adt tyId rs ts cs trs)
        polyTy (.variant disc (vs_pre ++ v_mid :: vs_post)) p_sub τ_sub polySub v_sub
        (fun u => .variant disc (vs_pre ++ repl u :: vs_post))
  | array (p : MrPlace) {elemTy elemTy' : SymTy} {pre post : List SymVal} {C_i : SymValCtx}
      {N : Nat} {arrPolyTy elemPolyTy : PolyTyId}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {p_sub : MrPlace} {τ_sub : SymTy} {polySub : PolyTyId} {v_sub : LLBCVal}
      {repl : LLBCVal → LLBCVal}
      {I_elem arrSem : SemTyInterp T GF pc} (br : ArraySemBridge pc I_elem arrSem N)
      (hcoh : PolyTyMatchesSem env.hκ.toInstCtx arrPolyTy arrSem)
      (hElemCoh : PolyTyMatchesSem env.hκ.toInstCtx elemPolyTy I_elem)
      (hN : pre.length + 1 + post.length = N)
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : OwnValPureProjShape env (placeOffset p ⟨pre.length * br.elem_sz.raw⟩) C_i
        elemTy' elemPolyTy v_mid p_sub τ_sub polySub v_sub repl) :
      OwnValPureProjShape env p (.array elemTy pre C_i post) (.array elemTy' N)
        arrPolyTy (.array (vs_pre ++ v_mid :: vs_post)) p_sub τ_sub polySub v_sub
        (fun u => .array (vs_pre ++ repl u :: vs_post))
  | slice (p : MrPlace) {elemTy elemTy' : SymTy} {pre post : List SymVal} {C_i : SymValCtx}
      {slicePolyTy elemPolyTy : PolyTyId}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {p_sub : MrPlace} {τ_sub : SymTy} {polySub : PolyTyId} {v_sub : LLBCVal}
      {repl : LLBCVal → LLBCVal}
      {I_elem sliceSem : SemTyInterp T GF pc} (br : SliceSemBridge pc I_elem sliceSem)
      (hcoh : PolyTyMatchesSem env.hκ.toInstCtx slicePolyTy sliceSem)
      (hElemCoh : PolyTyMatchesSem env.hκ.toInstCtx elemPolyTy I_elem)
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : OwnValPureProjShape env (sliceElemPlace p br.elem_sz pre.length) C_i
        elemTy' elemPolyTy v_mid p_sub τ_sub polySub v_sub repl) :
      OwnValPureProjShape env p (.slice elemTy pre C_i post) (.slice elemTy')
        slicePolyTy (.slice (vs_pre ++ v_mid :: vs_post)) p_sub τ_sub polySub v_sub
        (fun u => .slice (vs_pre ++ repl u :: vs_post))

/-- Multi-step placed projection focus & magic-wand plug over `OwnValPlace` (`[P2-3]`). -/
theorem OwnValPlace_pureProj_acc {env : HiTypeEnv T GF Eff pc}
    {p : MrPlace} {C : SymValCtx} {τ : SymTy} {polyTy : PolyTyId} {v_llbc : LLBCVal}
    {p_sub : MrPlace} {τ_sub : SymTy} {polySub : PolyTyId} {v_sub : LLBCVal}
    {repl : LLBCVal → LLBCVal}
    (hshape : OwnValPureProjShape env p C τ polyTy v_llbc p_sub τ_sub polySub v_sub repl) :
    ∀ (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal),
      OwnValPlace env L Γ Γ_symB S γt F p (C.plug v_hole) τ polyTy v_llbc ⊢@{IProp GF}
        OwnValPlace env L Γ Γ_symB S γt (F.atCtx C) p_sub v_hole τ_sub polySub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          OwnValPlace env L' Γ' Γ_symB' S' γt F_hole' p_sub v_hole' τ_sub polySub v_sub' -∗
          OwnValPlace env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') p (C.plug v_hole') τ polyTy
            (repl v_sub')) := by
  induction hshape with
  | hole p τ polyTy v_llbc =>
    intro L Γ Γ_symB S γt F v_hole
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole, BorShrFracMap.plugCtx_hole]
    iintro H; isplitl [H]; · iexact H
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' _ H'
    dsimp only [id]; iexact H'
  | @tuple p pre post C_i τ_pre τ_mid τ_post polyTy fieldPolyTy vs_pre v_mid vs_post
      p_sub τ_sub polySub v_sub repl fs tupSem br hcoh j hjs hfieldCoh
      hpre_j hlen_fs hτ_pre hτ_post hvs_pre hvs_post hinner ih =>
    intro L Γ Γ_symB S γt F v_hole
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_tuple]
    have hlen_sym : (pre ++ C_i.plug v_hole :: post).length = fs.len := by
      simp only [List.length_append, List.length_cons]; omega
    refine (OwnValPlace_tuple_field_acc env L Γ Γ_symB S γt F p
      (pre ++ C_i.plug v_hole :: post) (τ_pre ++ τ_mid :: τ_post) polyTy fieldPolyTy
      (vs_pre ++ v_mid :: vs_post) br hcoh j hjs hfieldCoh hlen_sym).trans ?_
    iintro ⟨%pre', %post', %f_j, %τ_pre', %τ_post', %τ_j, %vs_pre', %vs_post', %v_j,
      %⟨hfs_eq, hτ_eq, hvs_eq, hpre'_len, hτ'_len, hvs'_len⟩, Hmid, Hclose⟩
    obtain ⟨rfl, rfl, rfl⟩ := ovs_list_append_cons_inj hfs_eq (hpre_j.trans hpre'_len.symm)
    obtain ⟨rfl, rfl, rfl⟩ := ovs_list_append_cons_inj hτ_eq (hτ_pre.trans (hpre_j.trans hτ'_len.symm))
    obtain ⟨rfl, rfl, rfl⟩ := ovs_list_append_cons_inj hvs_eq (hvs_pre.trans (hpre_j.trans hvs'_len.symm))
    icases (ih L Γ Γ_symB S γt (F.atIdx j.1) v_hole) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]
    · irevert Hsub; rw [hpre_j]; iintro Hsub; iexact Hsub
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hsub'
    have hlist_ctx := ovs_list_hctx_of_ctx hctx
    have hctx_in := ovs_inner_hctx_of_list hctx
    ihave Hmid' := Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub'
    have hplug_eq : F.plugPath (j.1 :: []) ((F.atIdx j.1).plugCtx C_i F_hole') =
        F.plugCtx (.tuple pre C_i post) F_hole' := by
      rw [← hpre_j]; exact BorShrFracMap.plugPath_cons_plugCtx pre.length C_i F F_hole'
    rw [← hplug_eq]
    iapply Hclose $$ %L' %Γ' %Γ_symB' %S' %((F.atIdx j.1).plugCtx C_i F_hole') %(C_i.plug v_hole') %(repl v_sub')
    · ipureintro; exact hlist_ctx
    · iapply Hmid'
      · ipureintro; exact hctx_in
      · iexact Hsub'
  | @struct p tid rs ts cs trs pre post C_i τ_pre τ_mid τ_post polyTy fieldPolyTy vs_pre v_mid vs_post
      p_sub τ_sub polySub v_sub repl fs tupSem br hstruct hcoh j hjs hfieldCoh
      hpre_j hlen_fs hτ_pre hτ_post hvs_pre hvs_post hinner ih =>
    intro L Γ Γ_symB S γt F v_hole
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_tuple]
    have hlen_sym : (pre ++ C_i.plug v_hole :: post).length = fs.len := by
      simp only [List.length_append, List.length_cons]; omega
    refine (OwnValPlace_struct_field_acc env L Γ Γ_symB S γt F p
      (pre ++ C_i.plug v_hole :: post) tid rs ts cs trs (τ_pre ++ τ_mid :: τ_post) polyTy fieldPolyTy
      (vs_pre ++ v_mid :: vs_post) br hstruct hcoh j hjs hfieldCoh hlen_sym).trans ?_
    iintro ⟨%pre', %post', %f_j, %τ_pre', %τ_post', %τ_j, %vs_pre', %vs_post', %v_j,
      %⟨hfs_eq, hτ_eq, hvs_eq, hpre'_len, hτ'_len, hvs'_len⟩, Hmid, Hclose⟩
    obtain ⟨rfl, rfl, rfl⟩ := ovs_list_append_cons_inj hfs_eq (hpre_j.trans hpre'_len.symm)
    obtain ⟨rfl, rfl, rfl⟩ := ovs_list_append_cons_inj hτ_eq (hτ_pre.trans (hpre_j.trans hτ'_len.symm))
    obtain ⟨rfl, rfl, rfl⟩ := ovs_list_append_cons_inj hvs_eq (hvs_pre.trans (hpre_j.trans hvs'_len.symm))
    icases (ih L Γ Γ_symB S γt (F.atIdx j.1) v_hole) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]
    · irevert Hsub; rw [hpre_j]; iintro Hsub; iexact Hsub
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hsub'
    have hlist_ctx := ovs_list_hctx_of_ctx hctx
    have hctx_in := ovs_inner_hctx_of_list hctx
    ihave Hmid' := Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub'
    have hplug_eq : F.plugPath (j.1 :: []) ((F.atIdx j.1).plugCtx C_i F_hole') =
        F.plugCtx (.tuple pre C_i post) F_hole' := by
      rw [← hpre_j]; exact BorShrFracMap.plugPath_cons_plugCtx pre.length C_i F F_hole'
    rw [← hplug_eq]
    iapply Hclose $$ %L' %Γ' %Γ_symB' %S' %((F.atIdx j.1).plugCtx C_i F_hole') %(C_i.plug v_hole') %(repl v_sub')
    · ipureintro; exact hlist_ctx
    · iapply Hmid'
      · ipureintro; exact hctx_in
      · iexact Hsub'
  | @variant p tyId vid_sym disc rs ts cs trs pre post C_i τ_pre τ_mid τ_post polyTy fieldPolyTy
      vs_pre v_mid vs_post p_sub τ_sub polySub v_sub repl vars enumSem br vid hdisc henum hcoh
      j hjs hfieldCoh hpre_j hlen_fs hτ_pre hτ_post hvs_pre hvs_post hinner ih =>
    intro L Γ Γ_symB S γt F v_hole
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_variant]
    have hlen_sym : (pre ++ C_i.plug v_hole :: post).length = (vars[vid]).fields.len := by
      simp only [List.length_append, List.length_cons]; omega
    refine (OwnValPlace_enum_variant_field_acc env L Γ Γ_symB S γt F p tyId vid_sym disc
      (pre ++ C_i.plug v_hole :: post) rs ts cs trs (τ_pre ++ τ_mid :: τ_post) polyTy fieldPolyTy
      (vs_pre ++ v_mid :: vs_post) br vid hdisc henum hcoh j hjs hfieldCoh hlen_sym).trans ?_
    iintro ⟨%pre', %post', %f_j, %τ_pre', %τ_post', %τ_j, %vs_pre', %vs_post', %v_j,
      %⟨hfs_eq, hτ_eq, hvs_eq, hpre'_len, hτ'_len, hvs'_len⟩, Hmid, Hclose⟩
    obtain ⟨rfl, rfl, rfl⟩ := ovs_list_append_cons_inj hfs_eq (hpre_j.trans hpre'_len.symm)
    obtain ⟨rfl, rfl, rfl⟩ := ovs_list_append_cons_inj hτ_eq (hτ_pre.trans (hpre_j.trans hτ'_len.symm))
    obtain ⟨rfl, rfl, rfl⟩ := ovs_list_append_cons_inj hvs_eq (hvs_pre.trans (hpre_j.trans hvs'_len.symm))
    icases (ih L Γ Γ_symB S γt (F.atIdx j.1) v_hole) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]
    · irevert Hsub; rw [hpre_j]; iintro Hsub; iexact Hsub
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hsub'
    have hlist_ctx := ovs_list_hctx_of_ctx (pre := pre) (C := C_i) (post := post)
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
    have hctx_in := ovs_inner_hctx_of_list (pre := pre) (C := C_i) (post := post)
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
    ihave Hmid' := Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub'
    have hplug_eq : F.plugPath (j.1 :: []) ((F.atIdx j.1).plugCtx C_i F_hole') =
        F.plugCtx (.variant tyId vid_sym disc pre C_i post) F_hole' := by
      rw [← hpre_j]; exact BorShrFracMap.plugPath_cons_plugCtx pre.length C_i F F_hole'
    rw [← hplug_eq]
    iapply Hclose $$ %L' %Γ' %Γ_symB' %S' %((F.atIdx j.1).plugCtx C_i F_hole') %(C_i.plug v_hole') %(repl v_sub')
    · ipureintro; exact hlist_ctx
    · iapply Hmid'
      · ipureintro; exact hctx_in
      · iexact Hsub'
  | @array p elemTy elemTy' pre post C_i N arrPolyTy elemPolyTy vs_pre v_mid vs_post
      p_sub τ_sub polySub v_sub repl I_elem arrSem br hcoh hElemCoh hN hvs_pre hvs_post hinner ih =>
    intro L Γ Γ_symB S γt F v_hole
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_array]
    have hi : pre.length < N := by omega
    refine (OwnValPlace_array_index_acc env L Γ Γ_symB S γt F p elemTy elemTy'
      (pre ++ C_i.plug v_hole :: post) N arrPolyTy elemPolyTy (vs_pre ++ v_mid :: vs_post)
      br hcoh hElemCoh hi).trans ?_
    iintro ⟨%pre', %post', %e_i, %vs_pre', %vs_post', %v_i,
      %⟨hes_eq, hvs_eq, hpre'_len, hvs'_len⟩, Hmid, Hclose⟩
    obtain ⟨rfl, rfl, rfl⟩ := ovs_list_append_cons_inj hes_eq hpre'_len.symm
    obtain ⟨rfl, rfl, rfl⟩ := ovs_list_append_cons_inj hvs_eq (hvs_pre.trans hvs'_len.symm)
    icases (ih L Γ Γ_symB S γt (F.atIdx pre.length) v_hole) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hsub'
    have hlist_ctx := ovs_list_hctx_of_ctx (pre := pre) (C := C_i) (post := post)
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
    have hctx_in := ovs_inner_hctx_of_list (pre := pre) (C := C_i) (post := post)
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
    ihave Hmid' := Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub'
    have hplug_eq : F.plugPath (pre.length :: []) ((F.atIdx pre.length).plugCtx C_i F_hole') =
        F.plugCtx (.array elemTy pre C_i post) F_hole' :=
      BorShrFracMap.plugPath_cons_plugCtx pre.length C_i F F_hole'
    rw [← hplug_eq]
    iapply Hclose $$ %L' %Γ' %Γ_symB' %S' %((F.atIdx pre.length).plugCtx C_i F_hole')
      %(C_i.plug v_hole') %(repl v_sub')
    · ipureintro; exact hlist_ctx
    · iapply Hmid'
      · ipureintro; exact hctx_in
      · iexact Hsub'
  | @slice p elemTy elemTy' pre post C_i slicePolyTy elemPolyTy vs_pre v_mid vs_post
      p_sub τ_sub polySub v_sub repl I_elem sliceSem br hcoh hElemCoh hvs_pre hvs_post hinner ih =>
    intro L Γ Γ_symB S γt F v_hole
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_slice]
    have hi : pre.length < (pre ++ C_i.plug v_hole :: post).length := by simp
    refine (OwnValPlace_slice_index_acc env L Γ Γ_symB S γt F p elemTy elemTy'
      (pre ++ C_i.plug v_hole :: post) slicePolyTy elemPolyTy (vs_pre ++ v_mid :: vs_post)
      br hcoh hElemCoh hi).trans ?_
    iintro ⟨%pre', %post', %e_i, %vs_pre', %vs_post', %v_i,
      %⟨hes_eq, hvs_eq, hpre'_len, hvs'_len⟩, Hmid, Hclose⟩
    obtain ⟨rfl, rfl, rfl⟩ := ovs_list_append_cons_inj hes_eq hpre'_len.symm
    obtain ⟨rfl, rfl, rfl⟩ := ovs_list_append_cons_inj hvs_eq (hvs_pre.trans hvs'_len.symm)
    icases (ih L Γ Γ_symB S γt (F.atIdx pre.length) v_hole) $$ Hmid with ⟨Hsub, Hwand⟩
    isplitl [Hsub]; · iexact Hsub
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx Hsub'
    have hlist_ctx := ovs_list_hctx_of_ctx (pre := pre) (C := C_i) (post := post)
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
    have hctx_in := ovs_inner_hctx_of_list (pre := pre) (C := C_i) (post := post)
      ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2⟩
    ihave Hmid' := Hwand $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub'
    have hplug_eq : F.plugPath (pre.length :: []) ((F.atIdx pre.length).plugCtx C_i F_hole') =
        F.plugCtx (.slice elemTy pre C_i post) F_hole' :=
      BorShrFracMap.plugPath_cons_plugCtx pre.length C_i F F_hole'
    rw [← hplug_eq]
    iapply Hclose $$ %L' %Γ' %Γ_symB' %S' %((F.atIdx pre.length).plugCtx C_i F_hole')
      %(C_i.plug v_hole') %(repl v_sub')
    · ipureintro; exact hlist_ctx
    · iapply Hmid'
      · ipureintro; exact hctx_in
      · iexact Hsub'

/-- In-place specialization of `OwnValPlace_pureProj_acc` preserving `(L, Γ, Γ_symB, S, F)`. -/
theorem OwnValPlace_pureProj_acc_same {env : HiTypeEnv T GF Eff pc}
    {p : MrPlace} {C : SymValCtx} {τ : SymTy} {polyTy : PolyTyId} {v_llbc : LLBCVal}
    {p_sub : MrPlace} {τ_sub : SymTy} {polySub : PolyTyId} {v_sub : LLBCVal}
    {repl : LLBCVal → LLBCVal}
    (hshape : OwnValPureProjShape env p C τ polyTy v_llbc p_sub τ_sub polySub v_sub repl)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (v_hole : SymVal) :
    OwnValPlace env L Γ Γ_symB S γt F p (C.plug v_hole) τ polyTy v_llbc ⊢@{IProp GF}
      OwnValPlace env L Γ Γ_symB S γt (F.atCtx C) p_sub v_hole τ_sub polySub v_sub ∗
      (∀ (v_hole' : SymVal) (v_sub' : LLBCVal),
        OwnValPlace env L Γ Γ_symB S γt (F.atCtx C) p_sub v_hole' τ_sub polySub v_sub' -∗
        OwnValPlace env L Γ Γ_symB S γt F p (C.plug v_hole') τ polyTy (repl v_sub')) := by
  iintro H
  icases (OwnValPlace_pureProj_acc hshape L Γ Γ_symB S γt F v_hole) $$ H with ⟨Hsub, Hwand⟩
  isplitl [Hsub]; · iexact Hsub
  iintro %v_hole' %v_sub' Hsub'
  have hfeq : F.plugCtx C (F.atCtx C) = F := by
    cases F; apply congrArg BorShrFracMap.mk; funext p' ℓ'
    exact BorShrFracMap.plugCtx_atCtx_self C _ p' ℓ'
  have hgoal : OwnValPlace env L Γ Γ_symB S γt (F.plugCtx C (F.atCtx C)) p (C.plug v_hole') τ polyTy
      (repl v_sub') = OwnValPlace env L Γ Γ_symB S γt F p (C.plug v_hole') τ polyTy (repl v_sub') := by
    rw [hfeq]
  ihave Hout := Hwand $$ %L %Γ %Γ_symB %S %(F.atCtx C) %v_hole' %v_sub'
  rw [← hgoal]
  iapply Hout
  · ipureintro; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  · iexact Hsub'

end PureProjOffsetsAndPlacedFocus

end Aeneas.IrisWP
