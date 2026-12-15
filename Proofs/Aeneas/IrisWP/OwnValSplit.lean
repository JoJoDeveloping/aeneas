/-
  Wave-3A Pending Mutable-Borrow Splitting (`OwnValSplitProj`), `MergeAbs`,
  & Projector Splitting (`Aeneas.IrisWP.OwnValSplit`).

  Builds on `Proofs.Aeneas.IrisWP.OwnValSplitAbs` (Sections 1, 2, 3.1, 3.2):
  - **Section 3.3**: `MergeAbs`, `splitProjTuple` / `splitProjAdt` / `splitProjRegions`,
      `absEnd*`, Stage 3b-1 linear `.borrowShr` transfer, `OwnValLoanFrac_splitPendingByTy_abs`
      (`OwnValSplitProj`), `OwnValLoanFrac_splitPendingByTyDag_multi`, and `_abs`.
  - **Section 4**: Silent `private example` surface canaries.
-/
import Proofs.Aeneas.IrisWP.OwnValSplitPendingFrac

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


/-! ### 3.3 `MergeAbs`, Projector Splitting (`splitProj*`), `absEnd*`, & Stage 3b-1 / `OwnValSplitProj` -/

section PendingSplitAndProjectorLaws

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem ovs_interpAbsEntries_emp_of_forall (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ es : List AbsProjEntry,
      (∀ e ∈ es, InterpAbsEntry env L Γ Γ_symB S γt e = iprop(emp)) →
      ⊢@{IProp GF} InterpAbsEntries env L Γ Γ_symB S γt es
  | [], _ => by iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | e :: es, h => by
    have he := h e (.head _)
    have hes := ovs_interpAbsEntries_emp_of_forall env L Γ Γ_symB S γt es (fun x hx => h x (.tail _ hx))
    iapply (InterpAbsEntries_cons ..).mpr
    isplitl []; · { rw [he]; itrivial }
    iapply hes

/-- Affinely drop a middle entry `e` from `pre ++ [e] ++ suf` (e.g., `absEndSharedLoanDrop`, `MergeAbs`). -/
theorem InterpAbsEntries_weak_drop (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (pre : List AbsProjEntry) (e : AbsProjEntry) (suf : List AbsProjEntry) :
    InterpAbsEntries env L Γ Γ_symB S γt (pre ++ [e] ++ suf) ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt (pre ++ suf) := by
  iintro H
  icases (InterpAbsEntries_append env L Γ Γ_symB S γt (pre ++ [e]) suf).mp $$ H with ⟨Hpre_e, Hsuf⟩
  icases (InterpAbsEntries_append env L Γ Γ_symB S γt pre [e]).mp $$ Hpre_e with ⟨Hpre, _⟩
  iapply (InterpAbsEntries_append ..).mpr
  iframe Hpre Hsuf

theorem ovs_tokOf_add (e : ShrLoanPinEntry T GF Eff pc)
    (γt : LLBCThreadId) (q₁ q₂ : Qp) (ℓ_phys : LLBC.Loan) :
    e.tokOf γt q₁ ℓ_phys ∗ e.tokOf γt q₂ ℓ_phys ⊣⊢@{IProp GF}
      e.tokOf γt (q₁ + q₂) ℓ_phys :=
  ((ShrLoanPinEntry.instFractionalTokOf e γt ℓ_phys).fractional q₁ q₂).symm

private theorem ovs_interpAbsEntries_extract_mid (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (suf : List AbsProjEntry) :
    InterpAbsEntries env L Γ Γ_symB S γt (pre ++ [e] ++ suf) ⊣⊢@{IProp GF}
      InterpAbsEntry env L Γ Γ_symB S γt e ∗ InterpAbsEntries env L Γ Γ_symB S γt (pre ++ suf) := by
  have h1 : pre ++ [e] ++ suf = pre ++ (e :: suf) := by simp [List.append_assoc]
  rw [h1]
  refine (InterpAbsEntries_append env L Γ Γ_symB S γt pre (e :: suf)).trans ?_
  refine (BI.sep_congr .rfl (InterpAbsEntries_cons env L Γ Γ_symB S γt e suf)).trans ?_
  isplit
  · iintro ⟨Hpre, ⟨He, Hsuf⟩⟩
    isplitl [He]; · iexact He
    iapply (InterpAbsEntries_append ..).mpr; iframe Hpre Hsuf
  · iintro ⟨He, Hrest⟩
    icases (InterpAbsEntries_append env L Γ Γ_symB S γt pre suf).mp $$ Hrest with ⟨Hpre, Hsuf⟩
    isplitl [Hpre]; · iexact Hpre
    iframe He Hsuf

/-- `Qp`-conserving `absEndDupSharedBorrow`: combines `e.tokOf γt q₁ (L ℓ) ∗ e.tokOf γt q₂ (L ℓ)`
    into `e.tokOf γt (q₁ + q₂) (L ℓ)` (and splits back via `tokOf_half`). -/
theorem InterpAbsEntries_absEndDupSharedBorrow_conserving (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (pre : List AbsProjEntry) (ℓ : LLBC.Loan) (ty₁ ty₂ : SymTy) (suf : List AbsProjEntry) :
    InterpAbsEntries env L Γ Γ_symB S γt (pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂] ++ suf) ⊣⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt (pre ++ [.borrowShr ℓ ty₁] ++ suf) := by
  have hpair : InterpAbsEntry env L Γ Γ_symB S γt (.borrowShr ℓ ty₁) ∗
        InterpAbsEntry env L Γ Γ_symB S γt (.borrowShr ℓ ty₂) ⊣⊢@{IProp GF}
      InterpAbsEntry env L Γ Γ_symB S γt (.borrowShr ℓ ty₁) := by
    unfold InterpAbsEntry; dsimp only
    cases S.get? (L ℓ) with
    | none =>
      isplit
      · iintro ⟨H1, _⟩; iexact H1
      · iintro H1; icases H1 with %hf; cases hf
    | some e =>
      isplit
      · iintro ⟨⟨%q₁, H1⟩, ⟨%q₂, H2⟩⟩
        iexists (q₁ + q₂); iapply (ovs_tokOf_add e γt q₁ q₂ (L ℓ)).mp; iframe H1 H2
      · iintro ⟨%q, H⟩
        icases (e.tokOf_half γt q (L ℓ)).1 $$ H with ⟨H1, H2⟩
        isplitl [H1]
        · iexists q.half; iexact H1
        · iexists q.half; iexact H2
  have h_assoc : pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂] ++ suf =
      pre ++ [.borrowShr ℓ ty₁] ++ (.borrowShr ℓ ty₂ :: suf) := by
    simp [List.append_assoc]
  rw [h_assoc]
  refine (ovs_interpAbsEntries_extract_mid env L Γ Γ_symB S γt pre (.borrowShr ℓ ty₁)
    (.borrowShr ℓ ty₂ :: suf)).trans ?_
  refine (BI.sep_congr .rfl (InterpAbsEntries_append env L Γ Γ_symB S γt pre (.borrowShr ℓ ty₂ :: suf))).trans ?_
  refine (BI.sep_congr .rfl (BI.sep_congr .rfl (InterpAbsEntries_cons ..))).trans ?_
  refine BI.BiEntails.trans ?_ (ovs_interpAbsEntries_extract_mid env L Γ Γ_symB S γt pre (.borrowShr ℓ ty₁) suf).symm
  isplit
  · iintro ⟨H1, ⟨Hpre, ⟨H2, Hsuf⟩⟩⟩
    isplitl [H1 H2]
    · iapply hpair.mp; iframe H1 H2
    · iapply (InterpAbsEntries_append ..).mpr; iframe Hpre Hsuf
  · iintro ⟨H1, Hrest⟩
    icases (InterpAbsEntries_append env L Γ Γ_symB S γt pre suf).mp $$ Hrest with ⟨Hpre, Hsuf⟩
    icases hpair.mpr $$ H1 with ⟨H1', H2'⟩
    isplitl [H1']; · iexact H1'
    isplitl [Hpre]; · iexact Hpre
    iframe H2' Hsuf

/-- `absEndDupSharedBorrow` (`pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂] ++ suf` ⊢
    `pre ++ [.borrowShr ℓ ty₁] ++ suf`). -/
theorem InterpAbsEntries_absEndDupSharedBorrow (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (pre : List AbsProjEntry) (ℓ : LLBC.Loan) (ty₁ ty₂ : SymTy) (suf : List AbsProjEntry) :
    InterpAbsEntries env L Γ Γ_symB S γt (pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂] ++ suf) ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt (pre ++ [.borrowShr ℓ ty₁] ++ suf) :=
  (InterpAbsEntries_absEndDupSharedBorrow_conserving env L Γ Γ_symB S γt pre ℓ ty₁ ty₂ suf).1

/-- Explicit-fraction `absEndDupSharedBorrow`: combines `.shr q₁` and `.shr q₂` into `.shr (q₁ + q₂)`
    at index `pre.length` in `InterpAbsEntriesF`. -/
theorem InterpAbsEntriesF_absEndDupSharedBorrow_conserving (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (pre : List AbsProjEntry) (ℓ : LLBC.Loan) (ty₁ ty₂ : SymTy) (suf : List AbsProjEntry)
    (fsp fss : List AbsEntryFrac) (q₁ q₂ : Qp) (hlen : pre.length = fsp.length) :
    InterpAbsEntriesF env L Γ Γ_symB S γt
        (pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂] ++ suf) (fsp ++ [.shr q₁, .shr q₂] ++ fss) ⊣⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt
        (pre ++ [.borrowShr ℓ ty₁] ++ suf) (fsp ++ [.shr (q₁ + q₂)] ++ fss) := by
  have hpair : InterpAbsEntryF env L Γ Γ_symB S γt (.borrowShr ℓ ty₁) (.shr q₁) ∗
        InterpAbsEntryF env L Γ Γ_symB S γt (.borrowShr ℓ ty₂) (.shr q₂) ⊣⊢@{IProp GF}
      InterpAbsEntryF env L Γ Γ_symB S γt (.borrowShr ℓ ty₁) (.shr (q₁ + q₂)) := by
    unfold InterpAbsEntryF; dsimp only
    cases S.get? (L ℓ) with
    | none =>
      isplit
      · iintro ⟨%hf, _⟩; cases hf
      · iintro %hf; cases hf
    | some e => exact ovs_tokOf_add e γt q₁ q₂ (L ℓ)
  have h_assoc1 : pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂] ++ suf =
      pre ++ [.borrowShr ℓ ty₁] ++ (.borrowShr ℓ ty₂ :: suf) := by
    simp [List.append_assoc]
  have h_assoc2 : fsp ++ [.shr q₁, .shr q₂] ++ fss =
      fsp ++ [.shr q₁] ++ (.shr q₂ :: fss) := by
    simp [List.append_assoc]
  rw [h_assoc1, h_assoc2]
  refine (InterpAbsEntriesF_extract_mid env L Γ Γ_symB S γt pre (.borrowShr ℓ ty₁)
    (.borrowShr ℓ ty₂ :: suf) fsp (.shr q₁) (.shr q₂ :: fss) hlen).trans ?_
  refine (BI.sep_congr .rfl (InterpAbsEntriesF_append env L Γ Γ_symB S γt pre
    (.borrowShr ℓ ty₂ :: suf) fsp (.shr q₂ :: fss) hlen)).trans ?_
  refine (BI.sep_congr .rfl (BI.sep_congr .rfl (InterpAbsEntriesF_cons ..))).trans ?_
  refine BI.BiEntails.trans ?_ (InterpAbsEntriesF_extract_mid env L Γ Γ_symB S γt pre
    (.borrowShr ℓ ty₁) suf fsp (.shr (q₁ + q₂)) fss hlen).symm
  isplit
  · iintro ⟨H1, ⟨Hpre, ⟨H2, Hsuf⟩⟩⟩
    isplitl [H1 H2]
    · iapply hpair.mp; iframe H1 H2
    · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt pre suf fsp fss hlen).mpr
      iframe Hpre Hsuf
  · iintro ⟨H1, Hrest⟩
    icases (InterpAbsEntriesF_append env L Γ Γ_symB S γt pre suf fsp fss hlen).mp $$ Hrest with
      ⟨Hpre, Hsuf⟩
    icases hpair.mpr $$ H1 with ⟨H1', H2'⟩
    isplitl [H1']; · iexact H1'
    isplitl [Hpre]; · iexact Hpre
    iframe H2' Hsuf

theorem absEntriesShrFracSum_absEndDupSharedBorrow_eq (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan)
    (pre : List AbsProjEntry) (ℓ : LLBC.Loan) (ty₁ ty₂ : SymTy) (suf : List AbsProjEntry)
    (fsp fss : List AbsEntryFrac) (q₁ q₂ : Qp) (ℓ_phys : LLBC.Loan)
    (hlen : pre.length = fsp.length) :
    absEntriesShrFracSum ownsSnap L (pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂] ++ suf)
        (fsp ++ [.shr q₁, .shr q₂] ++ fss) ℓ_phys =
      absEntriesShrFracSum ownsSnap L (pre ++ [.borrowShr ℓ ty₁] ++ suf)
        (fsp ++ [.shr (q₁ + q₂)] ++ fss) ℓ_phys := by
  have h1 : pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂] ++ suf =
      pre ++ ([.borrowShr ℓ ty₁, .borrowShr ℓ ty₂] ++ suf) := by simp [List.append_assoc]
  have h2 : fsp ++ [.shr q₁, .shr q₂] ++ fss =
      fsp ++ ([.shr q₁, .shr q₂] ++ fss) := by simp [List.append_assoc]
  have h3 : pre ++ [.borrowShr ℓ ty₁] ++ suf = pre ++ ([.borrowShr ℓ ty₁] ++ suf) := by
    simp [List.append_assoc]
  have h4 : fsp ++ [.shr (q₁ + q₂)] ++ fss = fsp ++ ([.shr (q₁ + q₂)] ++ fss) := by
    simp [List.append_assoc]
  rw [h1, h2, h3, h4]
  rw [absEntriesShrFracSum_append ownsSnap L pre _ fsp _ ℓ_phys hlen,
      absEntriesShrFracSum_append ownsSnap L pre _ fsp _ ℓ_phys hlen]
  by_cases hℓ : (L ℓ == ℓ_phys) = true
  · simp [absEntriesShrFracSum_cons, absEntryFracVal, hℓ]; grind
  · simp [absEntriesShrFracSum_cons, absEntryFracVal, hℓ, Rat.zero_add]

/-- `absEndSharedLoanDrop` (`pre ++ [.loanShr ℓ snap] ++ suf` ⊢ `pre ++ suf`). -/
theorem InterpAbsEntries_absEndSharedLoanDrop (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (pre : List AbsProjEntry) (ℓ : LLBC.Loan) (snap : SymVal) (suf : List AbsProjEntry) :
    InterpAbsEntries env L Γ Γ_symB S γt (pre ++ [.loanShr ℓ snap] ++ suf) ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt (pre ++ suf) :=
  InterpAbsEntries_weak_drop env L Γ Γ_symB S γt pre (.loanShr ℓ snap) suf

/-- Extract `OwnValLoanFrac` from a released `.borrowShr ℓ ty` abstraction entry (`ReleaseAbsEntries.borrowShr`). -/
theorem InterpAbsEntry_borrowShr_to_OwnValLoanFrac (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ : LLBC.Loan) (ty : SymTy)
    {e_pin : ShrLoanPinEntry T GF Eff pc} (hp : S.get? (L ℓ) = some e_pin) :
    InterpAbsEntry env L Γ Γ_symB S γt (.borrowShr ℓ ty) ⊢@{IProp GF}
      ∃ F_anon : BorShrFracMap,
        OwnValLoanFrac env L Γ Γ_symB S γt F_anon (.borrowShr ℓ ty) (.ref .erased ty .Shared)
          (.borrowShr (L ℓ)) := by
  unfold InterpAbsEntry; dsimp only
  rw [hp]; dsimp only
  iintro ⟨%q, Htok⟩
  iexists BorShrFracMap.singleton ℓ q
  iapply (OwnValLoanFrac_borrowShr_of_native env L Γ Γ_symB S γt (BorShrFracMap.singleton ℓ q) ℓ ty
    .erased ty (BorShrFracMap.get?_singleton_self ℓ q) hp)
  iexact Htok

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_projMaskMatch_R_eq {τ₁ τ₂ : SymTy} {R₁ R₂ : List RegionVar}
    (h : projMaskMatch τ₁ R₁ τ₂ R₂ = true) :
    ∀ r, R₁.contains r = R₂.contains r := by
  simp only [projMaskMatch, Bool.and_eq_true, List.all_eq_true] at h
  intro r
  cases h1 : R₁.contains r with
  | true => exact (h.1.1.2 r (List.contains_iff_mem.mp h1)).symm
  | false =>
    cases h2 : R₂.contains r with
    | false => rfl
    | true =>
      have hmem := h.1.2 r (List.contains_iff_mem.mp h2)
      rw [h1] at hmem; cases hmem

/-- `ReleaseAbsEntries.projBorrows` bridge: matching region masks yield equal `.projBorrows`
    resources (`typedValShrTokBag`). -/
theorem InterpAbsEntry_projBorrows_of_projMaskMatch (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (σ : SymId)
    {τ₁ τ₂ : SymTy} {R₁ R₂ : List RegionVar} (h : projMaskMatch τ₁ R₁ τ₂ R₂ = true) :
    InterpAbsEntry env L Γ Γ_symB S γt (.projBorrows σ τ₁ R₁) =
      InterpAbsEntry env L Γ Γ_symB S γt (.projBorrows σ τ₂ R₂) := by
  unfold InterpAbsEntry; dsimp only
  cases Γ_symB.get? σ with
  | none => rfl
  | some e =>
    dsimp only
    rw [typedValShrTokBag_eq_of_set_eq env.krate L S γt (ovs_projMaskMatch_R_eq h)
        e.fracMap e.valSym e.origTy,
      symBInnerTokBag_eq_of_set_eq env.krate L S γt (ovs_projMaskMatch_R_eq h) e]

/-- Cancelled `.borrowShr` / `.projBorrows` entries recorded along a `MergeAbs` derivation. -/
inductive MergeCancelledEntries : RegionAbs → RegionAbs → RegionAbs → List AbsProjEntry → Prop where
  | union (A₁ A₂ : RegionAbs) (newId : AbsId) (hne : A₁.id ≠ A₂.id)
      (hwaits : A₁.id ∉ A₂.parents ∧ A₂.id ∉ A₁.parents)
      (hnoErased : A₁.regions.all (· != .erased) = true ∧ A₂.regions.all (· != .erased) = true) :
      MergeCancelledEntries A₁ A₂
        { id := newId, regions := (A₁.regions ++ A₂.regions).eraseDups
          parents := ((A₁.parents ++ A₂.parents).filter (fun id => id != A₁.id && id != A₂.id && id != newId)).eraseDups
          entries := A₁.entries ++ A₂.entries, canEnd := A₁.canEnd && A₂.canEnd } []
  | mutCancel {A₁ A₂ A : RegionAbs} {ℓ : LLBC.Loan} {ty : SymTy} {v : SymVal}
      {pre₁ suf₁ pre₂ suf₂ : List AbsProjEntry} {cancelled : List AbsProjEntry}
      (hes₁ : A₁.entries = pre₁ ++ [.loanMut ℓ ty] ++ suf₁)
      (hes₂ : A₂.entries = pre₂ ++ [.borrowMut ℓ v] ++ suf₂)
      (hplain : v.hasNoLoansOrBorrows = true)
      (hmerge : MergeCancelledEntries { A₁ with entries := pre₁ ++ suf₁ }
        { A₂ with entries := pre₂ ++ suf₂ } A cancelled) :
      MergeCancelledEntries A₁ A₂ A cancelled
  | shrCancel {A₁ A₂ A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal} {ty : SymTy}
      {pre₂ suf₂ cancelled : List AbsProjEntry}
      (hloan : .loanShr ℓ snap ∈ A₁.entries)
      (hes₂ : A₂.entries = pre₂ ++ [.borrowShr ℓ ty] ++ suf₂)
      (hmerge : MergeCancelledEntries A₁ { A₂ with entries := pre₂ ++ suf₂ } A cancelled) :
      MergeCancelledEntries A₁ A₂ A (.borrowShr ℓ ty :: cancelled)
  | projCancel {A₁ A₂ A : RegionAbs} {σ : SymId} {τ₁ τ₂ : SymTy} {R₁ R₂ : List RegionVar}
      {pre₁ suf₁ pre₂ suf₂ cancelled : List AbsProjEntry}
      (hes₁ : A₁.entries = pre₁ ++ [.projLoans σ τ₁ R₁] ++ suf₁)
      (hes₂ : A₂.entries = pre₂ ++ [.projBorrows σ τ₂ R₂] ++ suf₂)
      (hmatch : projMaskMatch τ₁ R₁ τ₂ R₂ = true)
      (hmerge : MergeCancelledEntries { A₁ with entries := pre₁ ++ suf₁ }
        { A₂ with entries := pre₂ ++ suf₂ } A cancelled) :
      MergeCancelledEntries A₁ A₂ A (.projBorrows σ τ₂ R₂ :: cancelled)

/-- Harvested shared-borrow / `.projBorrows` resources cancelled during `MergeAbs`
    (`shrCancel` / `projCancel`), preserving 100% of `Qp` permissions. -/
noncomputable def CancelledMergeShrResources (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (A₁ A₂ A_merged : RegionAbs) : IProp GF :=
  iprop(∃ cancelled : List AbsProjEntry,
    ⌜MergeCancelledEntries A₁ A₂ A_merged cancelled⌝ ∗
    InterpAbsEntries env L Γ Γ_symB S γt cancelled)

/-- `Qp`-conserving `MergeAbs`: retains all cancelled `.borrowShr` and `.projBorrows` resources
    inside `CancelledMergeShrResources`. -/
theorem InterpAbsEntries_mergeAbs_conserving (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) {A₁ A₂ A_merged : RegionAbs}
    (hm : MergeAbs A₁ A₂ A_merged) :
    InterpAbsEntries env L Γ Γ_symB S γt A₁.entries ∗
      InterpAbsEntries env L Γ Γ_symB S γt A₂.entries ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt A_merged.entries ∗
        CancelledMergeShrResources env L Γ Γ_symB S γt A₁ A₂ A_merged := by
  induction hm with
  | union _ _ newId hne hwaits hnoErased =>
    iintro ⟨H1, H2⟩
    isplitl [H1 H2]
    · iapply (InterpAbsEntries_append ..).mpr; iframe H1 H2
    · unfold CancelledMergeShrResources
      iexists []; isplitr; · { ipureintro; exact .union _ _ newId hne hwaits hnoErased }
      iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | @mutCancel A₁ A₂ A ℓ ty v pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ hplain _ ih =>
    iintro ⟨H1, H2⟩
    irevert H1; rw [hes₁]; iintro H1
    irevert H2; rw [hes₂]; iintro H2
    ihave H1' := InterpAbsEntries_weak_drop env L Γ Γ_symB S γt pre₁ (.loanMut ℓ ty) suf₁ $$ H1
    ihave H2' := InterpAbsEntries_weak_drop env L Γ Γ_symB S γt pre₂ (.borrowMut ℓ v) suf₂ $$ H2
    icases ih $$ [H1' H2'] with ⟨Hm, Hcanc⟩
    · iframe H1' H2'
    isplitl [Hm]; · iexact Hm
    irevert Hcanc; unfold CancelledMergeShrResources; iintro ⟨%cancelled, %hmc, Hes⟩
    iexists cancelled; isplitr; · { ipureintro; exact .mutCancel hes₁ hes₂ hplain hmc }
    iexact Hes
  | @shrCancel A₁ A₂ A ℓ snap ty pre₂ suf₂ hloan hes₂ _ ih =>
    iintro ⟨H1, H2⟩
    irevert H2; rw [hes₂]; iintro H2
    icases (ovs_interpAbsEntries_extract_mid env L Γ Γ_symB S γt pre₂ (.borrowShr ℓ ty) suf₂).mp $$
      H2 with ⟨Hbor, H2'⟩
    icases ih $$ [H1 H2'] with ⟨Hm, Hcanc⟩
    · iframe H1 H2'
    isplitl [Hm]; · iexact Hm
    irevert Hcanc; unfold CancelledMergeShrResources; iintro ⟨%cancelled, %hmc, Hes⟩
    iexists (.borrowShr ℓ ty :: cancelled)
    isplitr; · { ipureintro; exact .shrCancel hloan hes₂ hmc }
    iapply (InterpAbsEntries_cons ..).mpr; iframe Hbor Hes
  | @projCancel A₁ A₂ A σ τ₁ τ₂ R₁ R₂ pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ hmatch _ ih =>
    iintro ⟨H1, H2⟩
    irevert H1; rw [hes₁]; iintro H1
    irevert H2; rw [hes₂]; iintro H2
    ihave H1' := InterpAbsEntries_weak_drop env L Γ Γ_symB S γt pre₁ (.projLoans σ τ₁ R₁) suf₁ $$ H1
    icases (ovs_interpAbsEntries_extract_mid env L Γ Γ_symB S γt pre₂ (.projBorrows σ τ₂ R₂) suf₂).mp $$
      H2 with ⟨Hpb, H2'⟩
    icases ih $$ [H1' H2'] with ⟨Hm, Hcanc⟩
    · iframe H1' H2'
    isplitl [Hm]; · iexact Hm
    irevert Hcanc; unfold CancelledMergeShrResources; iintro ⟨%cancelled, %hmc, Hes⟩
    iexists (.projBorrows σ τ₂ R₂ :: cancelled)
    isplitr; · { ipureintro; exact .projCancel hes₁ hes₂ hmatch hmc }
    iapply (InterpAbsEntries_cons ..).mpr; iframe Hpb Hes

/-- `MergeAbs` resource preservation (`union`, `mutCancel`, `shrCancel`, `projCancel`). -/
theorem InterpAbsEntries_mergeAbs (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) {A₁ A₂ A_merged : RegionAbs} (hm : MergeAbs A₁ A₂ A_merged) :
    InterpAbsEntries env L Γ Γ_symB S γt A₁.entries ∗
      InterpAbsEntries env L Γ Γ_symB S γt A₂.entries ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt A_merged.entries :=
  (InterpAbsEntries_mergeAbs_conserving env L Γ Γ_symB S γt hm).trans <|
    by iintro ⟨Hm, _⟩; iexact Hm

private theorem ovs_interpAbsEntriesF_extract_mid_split (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (suf : List AbsProjEntry) (fs : List AbsEntryFrac) :
    InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ [e] ++ suf) fs ⊢@{IProp GF}
      ∃ (f : AbsEntryFrac) (fsp fss : List AbsEntryFrac),
        ⌜fs = fsp ++ [f] ++ fss ∧ pre.length = fsp.length ∧
          (∀ ℓ_phys, absEntriesShrFracSum S.ownsSnapFn L (pre ++ [e] ++ suf) fs ℓ_phys =
            absEntryFracVal S.ownsSnapFn L ℓ_phys e f +
              absEntriesShrFracSum S.ownsSnapFn L (pre ++ suf) (fsp ++ fss) ℓ_phys)⌝ ∗
        InterpAbsEntryF env L Γ Γ_symB S γt e f ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ suf) (fsp ++ fss) := by
  iintro H
  have h_assoc : pre ++ [e] ++ suf = pre ++ (e :: suf) := by simp [List.append_assoc]
  irevert H; rw [h_assoc]; iintro H
  icases (InterpAbsEntriesF_append_split env L Γ Γ_symB S γt pre (e :: suf) fs) $$ H with
    ⟨%fsp, %fs_rest, %⟨hsplit, hlenp, hlenr⟩, Hpre, Hrest⟩
  cases fs_rest with
  | nil => simp at hlenr
  | cons f fss =>
    icases (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e suf f fss).mp $$ Hrest with ⟨He, Hsuf⟩
    iexists f, fsp, fss
    isplitr
    · ipureintro
      refine ⟨by simpa [List.append_assoc] using hsplit, hlenp, fun ℓ_phys => ?_⟩
      rw [hsplit, absEntriesShrFracSum_append S.ownsSnapFn L pre (e :: suf) fsp (f :: fss) ℓ_phys hlenp,
        absEntriesShrFracSum_cons, absEntriesShrFracSum_append S.ownsSnapFn L pre suf fsp fss ℓ_phys hlenp]
      grind
    isplitl [He]; · iexact He
    iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt pre suf fsp fss hlenp).mpr
    iframe Hpre Hsuf

private theorem ovs_interpAbsEntriesF_drop_zero_entry (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (suf : List AbsProjEntry) (fs : List AbsEntryFrac)
    (hzero : ∀ f, InterpAbsEntryF env L Γ Γ_symB S γt e f ⊢@{IProp GF}
      ⌜∀ ℓ_phys, absEntryFracVal S.ownsSnapFn L ℓ_phys e f = 0⌝) :
    InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ [e] ++ suf) fs ⊢@{IProp GF}
      ∃ fs' : List AbsEntryFrac,
        ⌜∀ ℓ_phys, absEntriesShrFracSum S.ownsSnapFn L (pre ++ [e] ++ suf) fs ℓ_phys =
          absEntriesShrFracSum S.ownsSnapFn L (pre ++ suf) fs' ℓ_phys⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ suf) fs' := by
  refine (ovs_interpAbsEntriesF_extract_mid_split env L Γ Γ_symB S γt pre e suf fs).trans ?_
  iintro ⟨%f, %fsp, %fss, %⟨_, _, hsum⟩, He, Hrest⟩
  ihave %hz := hzero f $$ He
  iexists (fsp ++ fss)
  isplitr
  · ipureintro; intro ℓ_phys
    rw [hsum ℓ_phys, hz ℓ_phys, Rat.zero_add]
  · iexact Hrest

private theorem ovs_entryZero_of_loanMut (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (ℓ : LLBC.Loan) (ty : SymTy) (f : AbsEntryFrac) :
    InterpAbsEntryF env L Γ Γ_symB S γt (.loanMut ℓ ty) f ⊢@{IProp GF}
      ⌜∀ ℓ_phys, absEntryFracVal S.ownsSnapFn L ℓ_phys (.loanMut ℓ ty) f = 0⌝ := by
  unfold InterpAbsEntryF; dsimp only; iintro ⟨%hf, _⟩; subst hf
  ipureintro; intro _; rfl

private theorem ovs_entryZero_of_projLoans (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (σ : SymId) (τ : SymTy) (R : List RegionVar) (f : AbsEntryFrac) :
    InterpAbsEntryF env L Γ Γ_symB S γt (.projLoans σ τ R) f ⊢@{IProp GF}
      ⌜∀ ℓ_phys, absEntryFracVal S.ownsSnapFn L ℓ_phys (.projLoans σ τ R) f = 0⌝ := by
  unfold InterpAbsEntryF; dsimp only; iintro ⟨%hf, _⟩; subst hf
  ipureintro; intro _; rfl

private theorem ovs_entryZero_of_borrowMut_noLB (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ : LLBC.Loan) (v : SymVal)
    (hplain : v.hasNoLoansOrBorrows = true) (f : AbsEntryFrac) :
    InterpAbsEntryF env L Γ Γ_symB S γt (.borrowMut ℓ v) f ⊢@{IProp GF}
      ⌜∀ ℓ_phys, absEntryFracVal S.ownsSnapFn L ℓ_phys (.borrowMut ℓ v) f = 0⌝ := by
  by_cases hig : ∃ t, v = .ignored t
  · obtain ⟨t, rfl⟩ := hig
    unfold InterpAbsEntryF; iintro %hf; subst hf; ipureintro; intro _; rfl
  · have hne : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
    have hmatch : InterpAbsEntryF env L Γ Γ_symB S γt (.borrowMut ℓ v) f =
        match f with
        | .sub F_in => iprop(∃ (τ_v : SymTy) (v_llbc : LLBCVal),
            OwnValLoanFrac env L Γ Γ_symB S γt F_in v τ_v v_llbc)
        | _ => iprop(⌜False⌝) := by
      cases v
      case ignored t => exact absurd rfl (hne t)
      all_goals cases f <;> rfl
    rw [hmatch]
    cases f with
    | none | parked | shr _ => iintro %hf; cases hf
    | sub F_in =>
      iintro _
      ipureintro; intro ℓ_phys
      have hval : absEntryFracVal S.ownsSnapFn L ℓ_phys (.borrowMut ℓ v) (.sub F_in) =
          valShrFracSum S.ownsSnapFn L F_in ℓ_phys v := by
        cases v
        case ignored t => exact absurd rfl (hne t)
        all_goals rfl
      rw [hval, valShrFracSum_zero_of_noLB S.ownsSnapFn L ℓ_phys F_in v hplain]

/-- Explicit-fraction harvested shared/projected resources cancelled during `MergeAbs`. -/
noncomputable def CancelledMergeShrResourcesF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (A₁ A₂ A_merged : RegionAbs) (fs_c : List AbsEntryFrac) : IProp GF :=
  iprop(∃ cancelled : List AbsProjEntry,
    ⌜MergeCancelledEntries A₁ A₂ A_merged cancelled⌝ ∗
    InterpAbsEntriesF env L Γ Γ_symB S γt cancelled fs_c)

/-- Explicit-fraction `MergeAbs` (`union`, `mutCancel`, `shrCancel`, `projCancel`):
    returns exact `fs_m` on `A_merged.entries` and `fs_c` on `cancelled`, conserving 100% of
    `absEntriesShrFracSum S.ownsSnapFn` across `A₁.entries`, `A₂.entries`, `A_merged.entries`, and `cancelled`. -/
theorem InterpAbsEntriesF_mergeAbs_conserving (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) {A₁ A₂ A_merged : RegionAbs}
    (hm : MergeAbs A₁ A₂ A_merged) (fs₁ fs₂ : List AbsEntryFrac) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A₁.entries fs₁ ∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A₂.entries fs₂ ⊢@{IProp GF}
      ∃ (fs_m fs_c : List AbsEntryFrac) (cancelled : List AbsProjEntry),
        ⌜MergeCancelledEntries A₁ A₂ A_merged cancelled ∧
          (∀ ℓ_phys : LLBC.Loan,
            absEntriesShrFracSum S.ownsSnapFn L A₁.entries fs₁ ℓ_phys +
              absEntriesShrFracSum S.ownsSnapFn L A₂.entries fs₂ ℓ_phys =
            absEntriesShrFracSum S.ownsSnapFn L A_merged.entries fs_m ℓ_phys +
              absEntriesShrFracSum S.ownsSnapFn L cancelled fs_c ℓ_phys)⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt A_merged.entries fs_m ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt cancelled fs_c := by
  induction hm generalizing fs₁ fs₂ with
  | union A₁ A₂ newId hne hwaits hnoErased =>
    iintro ⟨H1, H2⟩
    ihave %hl1 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt A₁.entries fs₁ $$ H1
    iexists (fs₁ ++ fs₂), [], []
    isplitr
    · ipureintro
      refine ⟨.union A₁ A₂ newId hne hwaits hnoErased, fun ℓ_phys => ?_⟩
      simp only [absEntriesShrFracSum_append S.ownsSnapFn L A₁.entries A₂.entries fs₁ fs₂ ℓ_phys hl1,
        absEntriesShrFracSum_nil, Rat.add_zero]
    isplitl [H1 H2]
    · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt A₁.entries A₂.entries fs₁ fs₂ hl1).mpr
      iframe H1 H2
    · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
  | @mutCancel A₁ A₂ A ℓ ty v pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ hplain _ ih =>
    iintro ⟨H1, H2⟩
    irevert H1; rw [hes₁]; iintro H1
    irevert H2; rw [hes₂]; iintro H2
    icases (ovs_interpAbsEntriesF_drop_zero_entry env L Γ Γ_symB S γt pre₁ (.loanMut ℓ ty) suf₁
      fs₁ (ovs_entryZero_of_loanMut env L Γ Γ_symB S γt ℓ ty)) $$ H1 with ⟨%fs₁', %hsum1, H1'⟩
    icases (ovs_interpAbsEntriesF_drop_zero_entry env L Γ Γ_symB S γt pre₂ (.borrowMut ℓ v) suf₂
      fs₂ (ovs_entryZero_of_borrowMut_noLB env L Γ Γ_symB S γt ℓ v hplain)) $$ H2 with ⟨%fs₂', %hsum2, H2'⟩
    icases (ih fs₁' fs₂') $$ [H1' H2'] with ⟨%fs_m, %fs_c, %cancelled, %⟨hmc, hsum⟩, Hm, Hcanc⟩
    · iframe H1' H2'
    iexists fs_m, fs_c, cancelled
    isplitr
    · ipureintro
      refine ⟨.mutCancel hes₁ hes₂ hplain hmc, fun ℓ_phys => ?_⟩
      rw [hsum1 ℓ_phys, hsum2 ℓ_phys]
      exact hsum ℓ_phys
    iframe Hm Hcanc
  | @shrCancel A₁ A₂ A ℓ snap ty pre₂ suf₂ hloan hes₂ _ ih =>
    iintro ⟨H1, H2⟩
    irevert H2; rw [hes₂]; iintro H2
    icases (ovs_interpAbsEntriesF_extract_mid_split env L Γ Γ_symB S γt pre₂ (.borrowShr ℓ ty)
      suf₂ fs₂) $$ H2 with ⟨%f, %fsp, %fss, %⟨_, _, hsum2⟩, Hbor, H2'⟩
    icases (ih fs₁ (fsp ++ fss)) $$ [H1 H2'] with ⟨%fs_m, %fs_c, %cancelled, %⟨hmc, hsum⟩, Hm, Hcanc⟩
    · iframe H1 H2'
    iexists fs_m, (f :: fs_c), (.borrowShr ℓ ty :: cancelled)
    isplitr
    · ipureintro
      refine ⟨.shrCancel hloan hes₂ hmc, fun ℓ_phys => ?_⟩
      rw [hsum2 ℓ_phys, absEntriesShrFracSum_cons]
      have h := hsum ℓ_phys
      grind
    isplitl [Hm]; · iexact Hm
    iapply (InterpAbsEntriesF_cons ..).mpr; iframe Hbor Hcanc
  | @projCancel A₁ A₂ A σ τ₁ τ₂ R₁ R₂ pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ hmatch _ ih =>
    iintro ⟨H1, H2⟩
    irevert H1; rw [hes₁]; iintro H1
    irevert H2; rw [hes₂]; iintro H2
    icases (ovs_interpAbsEntriesF_drop_zero_entry env L Γ Γ_symB S γt pre₁ (.projLoans σ τ₁ R₁) suf₁
      fs₁ (ovs_entryZero_of_projLoans env L Γ Γ_symB S γt σ τ₁ R₁)) $$ H1 with ⟨%fs₁', %hsum1, H1'⟩
    icases (ovs_interpAbsEntriesF_extract_mid_split env L Γ Γ_symB S γt pre₂ (.projBorrows σ τ₂ R₂)
      suf₂ fs₂) $$ H2 with ⟨%f, %fsp, %fss, %⟨_, _, hsum2⟩, Hpb, H2'⟩
    icases (ih fs₁' (fsp ++ fss)) $$ [H1' H2'] with ⟨%fs_m, %fs_c, %cancelled, %⟨hmc, hsum⟩, Hm, Hcanc⟩
    · iframe H1' H2'
    iexists fs_m, (f :: fs_c), (.projBorrows σ τ₂ R₂ :: cancelled)
    isplitr
    · ipureintro
      refine ⟨.projCancel hes₁ hes₂ hmatch hmc, fun ℓ_phys => ?_⟩
      rw [hsum1 ℓ_phys, hsum2 ℓ_phys, absEntriesShrFracSum_cons]
      have h := hsum ℓ_phys
      grind
    isplitl [Hm]; · iexact Hm
    iapply (InterpAbsEntriesF_cons ..).mpr; iframe Hpb Hcanc

/-- Explicit single-step `shrCancel`: extracts the cancelled `.borrowShr ℓ`'s `pin.tokOf γt q (L ℓ)`
    and exact `Rat` fraction `q.val` instead of affinely dropping it. -/
theorem InterpAbsEntriesF_mergeAbs_shrCancel_step (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (A₂ : RegionAbs) (ℓ : LLBC.Loan) (ty : SymTy) (pre₂ suf₂ : List AbsProjEntry)
    (fs₂ : List AbsEntryFrac) {pin : ShrLoanPinEntry T GF Eff pc} (hp : S.get? (L ℓ) = some pin)
    (hes₂ : A₂.entries = pre₂ ++ [.borrowShr ℓ ty] ++ suf₂)
    (hnp : ∀ f ∈ fs₂, f ≠ .parked) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A₂.entries fs₂ ⊢@{IProp GF}
      ∃ (q : Qp) (fs₂' : List AbsEntryFrac),
        ⌜∀ ℓ_phys : LLBC.Loan,
          absEntriesShrFracSum S.ownsSnapFn L A₂.entries fs₂ ℓ_phys =
            (if L ℓ == ℓ_phys then q.val else 0) +
              absEntriesShrFracSum S.ownsSnapFn L (pre₂ ++ suf₂) fs₂' ℓ_phys⌝ ∗
        pin.tokOf γt q (L ℓ) ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (pre₂ ++ suf₂) fs₂' := by
  iintro H2
  irevert H2; rw [hes₂]; iintro H2
  icases (ovs_interpAbsEntriesF_extract_mid_split env L Γ Γ_symB S γt pre₂ (.borrowShr ℓ ty)
    suf₂ fs₂) $$ H2 with ⟨%f, %fsp, %fss, %⟨hfs_eq, _, hsum⟩, Hbor, H2'⟩
  irevert Hbor; unfold InterpAbsEntryF; dsimp only; rw [hp]
  cases f with
  | none | sub _ => iintro %hf; cases hf
  | parked => exact absurd rfl (hnp .parked (by rw [hfs_eq]; simp))
  | shr q =>
    iintro Htok
    iexists q, (fsp ++ fss)
    isplitr
    · ipureintro; intro ℓ_phys
      rw [hsum ℓ_phys]; rfl
    iframe Htok H2'

/-- Explicit single-step `projCancel`: extracts the cancelled `.projBorrows σ τ₂ R₂`'s
    `typedValShrTokBag` and `symBInnerTokBag` (when `Γ_symB.get? σ = some e`) with exact `absEntriesShrFracSum` conservation. -/
theorem InterpAbsEntriesF_mergeAbs_projCancel_step (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (A₁ A₂ : RegionAbs) (σ : SymId) (τ₁ τ₂ : SymTy) (R₁ R₂ : List RegionVar)
    (pre₁ suf₁ pre₂ suf₂ : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac)
    {e : SymBValEntry} (hget : Γ_symB.get? σ = some e)
    (hes₁ : A₁.entries = pre₁ ++ [.projLoans σ τ₁ R₁] ++ suf₁)
    (hes₂ : A₂.entries = pre₂ ++ [.projBorrows σ τ₂ R₂] ++ suf₂) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A₁.entries fs₁ ∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A₂.entries fs₂ ⊢@{IProp GF}
      ∃ (fs₁' fs₂' : List AbsEntryFrac),
        ⌜∀ ℓ_phys : LLBC.Loan,
          absEntriesShrFracSum S.ownsSnapFn L A₁.entries fs₁ ℓ_phys +
            absEntriesShrFracSum S.ownsSnapFn L A₂.entries fs₂ ℓ_phys =
          absEntriesShrFracSum S.ownsSnapFn L (pre₁ ++ suf₁) fs₁' ℓ_phys +
            absEntriesShrFracSum S.ownsSnapFn L (pre₂ ++ suf₂) fs₂' ℓ_phys⌝ ∗
        typedValShrTokBag env.krate L S γt R₂ e.fracMap e.valSym e.origTy ∗
        symBInnerTokBag env.krate L S γt R₂ e ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (pre₁ ++ suf₁) fs₁' ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (pre₂ ++ suf₂) fs₂' := by
  iintro ⟨H1, H2⟩
  irevert H1; rw [hes₁]; iintro H1
  irevert H2; rw [hes₂]; iintro H2
  icases (ovs_interpAbsEntriesF_drop_zero_entry env L Γ Γ_symB S γt pre₁ (.projLoans σ τ₁ R₁)
    suf₁ fs₁ (ovs_entryZero_of_projLoans env L Γ Γ_symB S γt σ τ₁ R₁)) $$ H1 with ⟨%fs₁', %hsum1, H1'⟩
  icases (ovs_interpAbsEntriesF_extract_mid_split env L Γ Γ_symB S γt pre₂ (.projBorrows σ τ₂ R₂)
    suf₂ fs₂) $$ H2 with ⟨%f, %fsp, %fss, %⟨_, _, hsum2⟩, Hpb, H2'⟩
  irevert Hpb; unfold InterpAbsEntryF InterpAbsEntry; dsimp only; rw [hget]
  iintro ⟨%hqn, Hbag, Hbin⟩
  subst hqn
  iexists fs₁', (fsp ++ fss)
  isplitr
  · ipureintro; intro ℓ_phys
    rw [hsum1 ℓ_phys, hsum2 ℓ_phys]
    simp only [absEntryFracVal, Rat.zero_add]
  iframe Hbag Hbin H1' H2'

/-- Replace `e` in `pre ++ [e] ++ suf` with `repl` whenever `InterpAbsEntry e ⊣⊢ InterpAbsEntries repl`. -/
theorem InterpAbsEntries_replace_iff (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (pre : List AbsProjEntry) (e : AbsProjEntry)
    (repl suf : List AbsProjEntry)
    (hiff : InterpAbsEntry env L Γ Γ_symB S γt e ⊣⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt repl) :
    InterpAbsEntries env L Γ Γ_symB S γt (pre ++ [e] ++ suf) ⊣⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt (pre ++ repl ++ suf) := by
  refine (ovs_interpAbsEntries_extract_mid env L Γ Γ_symB S γt pre e suf).trans ?_
  refine (BI.sep_congr hiff .rfl).trans ?_
  isplit
  · iintro ⟨Hrepl, Hrest⟩
    icases (InterpAbsEntries_append env L Γ Γ_symB S γt pre suf).mp $$ Hrest with ⟨Hpre, Hsuf⟩
    iapply (InterpAbsEntries_append env L Γ Γ_symB S γt (pre ++ repl) suf).mpr
    isplitl [Hpre Hrepl]
    · iapply (InterpAbsEntries_append ..).mpr; iframe Hpre Hrepl
    · iexact Hsuf
  · iintro H
    icases (InterpAbsEntries_append env L Γ Γ_symB S γt (pre ++ repl) suf).mp $$ H with ⟨H1, Hsuf⟩
    icases (InterpAbsEntries_append env L Γ Γ_symB S γt pre repl).mp $$ H1 with ⟨Hpre, Hrepl⟩
    isplitl [Hrepl]; · iexact Hrepl
    iapply (InterpAbsEntries_append ..).mpr; iframe Hpre Hsuf

/-- Replace `e` in `pre ++ [e] ++ suf` with `repl` whenever `⊢ InterpAbsEntries ... repl`. -/
theorem InterpAbsEntries_replace_emp (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (pre : List AbsProjEntry) (e : AbsProjEntry)
    (repl suf : List AbsProjEntry) (hemp : ⊢@{IProp GF} InterpAbsEntries env L Γ Γ_symB S γt repl) :
    InterpAbsEntries env L Γ Γ_symB S γt (pre ++ [e] ++ suf) ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt (pre ++ repl ++ suf) := by
  iintro H
  ihave Hdrop := InterpAbsEntries_weak_drop env L Γ Γ_symB S γt pre e suf $$ H
  icases (InterpAbsEntries_append ..).mp $$ Hdrop with ⟨Hpre, Hsuf⟩
  iapply (InterpAbsEntries_append ..).mpr
  isplitl [Hpre]
  · iapply (InterpAbsEntries_append ..).mpr
    isplitl [Hpre]; · iexact Hpre
    iapply hemp
  · iexact Hsuf

private def ovsSplitProjRegsList (rs : List RegionVar) (fieldTys : List SymTy) :
    List (List RegionVar) :=
  fieldTys.filterMap fun ft =>
    let rs_f := rs.filter (ft.containsRegion ·)
    if ft.hasBorrows && !rs_f.isEmpty then some rs_f else none

omit [LLBCBaseGS GF] in
private theorem ovs_bigSepL_sep_distrib {α : Type _} (Φ Ψ : α → IProp GF) :
    ∀ xs : List α,
      ([∗list] x ∈ xs, Φ x ∗ Ψ x) ⊣⊢@{IProp GF}
        ([∗list] x ∈ xs, Φ x) ∗ ([∗list] x ∈ xs, Ψ x)
  | [] => by
    isplit
    · iintro _; isplitl [] <;> iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr <;> itrivial
    · iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | x :: xs => by
    refine BigSepL.bigSepL_cons.trans ?_
    refine (BI.sep_congr .rfl (ovs_bigSepL_sep_distrib Φ Ψ xs)).trans ?_
    isplit
    · iintro ⟨⟨Hx1, Hx2⟩, ⟨Hxs1, Hxs2⟩⟩
      isplitl [Hx1 Hxs1] <;> iapply BigSepL.bigSepL_cons.mpr
      · iframe Hx1 Hxs1
      · iframe Hx2 Hxs2
    · iintro ⟨H1, H2⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H1 with ⟨Hx1, Hxs1⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H2 with ⟨Hx2, Hxs2⟩
      isplitl [Hx1 Hx2]; · iframe Hx1 Hx2
      iframe Hxs1 Hxs2

private theorem ovs_splitProjEntriesForTys_false_bigSepL (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (σ : SymId) {e : SymBValEntry} (hget : Γ_symB.get? σ = some e)
    (rs : List RegionVar) (fieldTys : List SymTy) :
    InterpAbsEntries env L Γ Γ_symB S γt (splitProjEntriesForTys false σ rs fieldTys) ⊣⊢@{IProp GF}
      [∗list] R ∈ ovsSplitProjRegsList rs fieldTys,
        typedValShrTokBag env.krate L S γt R e.fracMap e.valSym e.origTy ∗
          symBInnerTokBag env.krate L S γt R e := by
  induction fieldTys with
  | nil =>
    simp only [splitProjEntriesForTys, ovsSplitProjRegsList, List.filterMap_nil]
    isplit <;> iintro _
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | cons ft fts ih =>
    by_cases hc : (ft.hasBorrows && !(rs.filter (ft.containsRegion ·)).isEmpty) = true
    · have h1 : splitProjEntriesForTys false σ rs (ft :: fts) =
          .projBorrows σ ft (rs.filter (ft.containsRegion ·)) :: splitProjEntriesForTys false σ rs fts := by
        rw [splitProjEntriesForTys, List.filterMap_cons]; dsimp only
        simp only [hc, ↓reduceIte]; rfl
      have h2 : ovsSplitProjRegsList rs (ft :: fts) =
          rs.filter (ft.containsRegion ·) :: ovsSplitProjRegsList rs fts := by
        rw [ovsSplitProjRegsList, List.filterMap_cons]; dsimp only
        simp only [hc, ↓reduceIte]; rfl
      rw [h1, h2]
      have hhd : InterpAbsEntry env L Γ Γ_symB S γt
            (.projBorrows σ ft (rs.filter (ft.containsRegion ·))) =
          iprop(typedValShrTokBag env.krate L S γt (rs.filter (ft.containsRegion ·))
            e.fracMap e.valSym e.origTy ∗
            symBInnerTokBag env.krate L S γt (rs.filter (ft.containsRegion ·)) e) := by
        unfold InterpAbsEntry; dsimp only; rw [hget]
      refine (InterpAbsEntries_cons ..).trans ?_
      rw [hhd]
      refine (BI.sep_congr .rfl ih).trans ?_
      · isplit
        · iintro ⟨H0, Htl⟩; iapply BigSepL.bigSepL_cons.mpr; iframe H0 Htl
        · iintro H; iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R =>
            iprop(typedValShrTokBag env.krate L S γt R e.fracMap e.valSym e.origTy ∗
              symBInnerTokBag env.krate L S γt R e))).mp; iexact H
    · have h1 : splitProjEntriesForTys false σ rs (ft :: fts) = splitProjEntriesForTys false σ rs fts := by
        rw [splitProjEntriesForTys, List.filterMap_cons]; dsimp only
        simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
      have h2 : ovsSplitProjRegsList rs (ft :: fts) = ovsSplitProjRegsList rs fts := by
        rw [ovsSplitProjRegsList, List.filterMap_cons]; dsimp only
        simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [h1, h2]; exact ih

private theorem ovs_splitProjRegsList_disjoint_and_cov (rs : List RegionVar) :
    ∀ (fieldTys : List SymTy),
      (∀ r ∈ rs, fieldTys.countP (fun ft => ft.hasBorrows && ft.containsRegion r) ≤ 1) →
      (ovsSplitProjRegsList rs fieldTys).Pairwise List.Disjoint ∧
      ∀ r, r ∈ (ovsSplitProjRegsList rs fieldTys).flatten ↔
        r ∈ rs ∧ 1 ≤ fieldTys.countP (fun ft => ft.hasBorrows && ft.containsRegion r)
  | [], _ => ⟨.nil, fun r => by simp [ovsSplitProjRegsList]⟩
  | ft :: fts, hcp => by
    have hcp_rest : ∀ r ∈ rs, fts.countP (fun f => f.hasBorrows && f.containsRegion r) ≤ 1 := by
      intro r hr; have h := hcp r hr; simp only [List.countP_cons] at h; split at h <;> omega
    obtain ⟨hp_rest, hcov_rest⟩ := ovs_splitProjRegsList_disjoint_and_cov rs fts hcp_rest
    by_cases hc : (ft.hasBorrows && !(rs.filter (ft.containsRegion ·)).isEmpty) = true
    · have h2 : ovsSplitProjRegsList rs (ft :: fts) =
          rs.filter (ft.containsRegion ·) :: ovsSplitProjRegsList rs fts := by
        rw [ovsSplitProjRegsList, List.filterMap_cons]; dsimp only
        simp only [hc, ↓reduceIte]; rfl
      have hbc : ft.hasBorrows = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
      have hdisj_head : ∀ R' ∈ ovsSplitProjRegsList rs fts, (rs.filter (ft.containsRegion ·)).Disjoint R' := by
        intro R' hR' r hr1 hr2
        simp only [List.mem_filter] at hr1
        have hm_flat : r ∈ (ovsSplitProjRegsList rs fts).flatten := List.mem_flatten.mpr ⟨R', hR', hr2⟩
        have h1_rest := ((hcov_rest r).mp hm_flat).2
        have hle := hcp r hr1.1
        simp only [List.countP_cons, hbc, hr1.2, Bool.and_self, ↓reduceIte] at hle
        omega
      rw [h2]
      refine ⟨List.pairwise_cons.mpr ⟨hdisj_head, hp_rest⟩, fun r => ?_⟩
      simp only [List.flatten_cons, List.mem_append, List.mem_filter, List.countP_cons]
      rw [hcov_rest r]
      by_cases hb : ft.hasBorrows = true ∧ ft.containsRegion r = true
      · simp only [hb.1, hb.2, Bool.and_self, ↓reduceIte]
        constructor
        · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact ⟨hr, by omega⟩
        · rintro ⟨hr, _⟩; exact Or.inl ⟨hr, trivial⟩
      · have hbf : (ft.hasBorrows && ft.containsRegion r) = false := Bool.eq_false_iff.mpr fun h => by
          simp only [Bool.and_eq_true] at h; exact hb h
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        constructor
        · rintro (⟨_, hcr⟩ | hrest)
          · exact absurd ⟨hbc, hcr⟩ hb
          · exact hrest
        · exact Or.inr
    · have h2 : ovsSplitProjRegsList rs (ft :: fts) = ovsSplitProjRegsList rs fts := by
        rw [ovsSplitProjRegsList, List.filterMap_cons]; dsimp only
        simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [h2]
      refine ⟨hp_rest, fun r => ?_⟩
      rw [hcov_rest r]
      simp only [List.countP_cons]
      by_cases hb : ft.hasBorrows = true ∧ ft.containsRegion r = true
      · simp only [hb.1, hb.2, Bool.and_self, ↓reduceIte]
        constructor
        · rintro ⟨hr, _⟩; exact ⟨hr, by omega⟩
        · rintro ⟨hr, _⟩
          have hmem : r ∈ rs.filter (ft.containsRegion ·) := List.mem_filter.mpr ⟨hr, hb.2⟩
          have hne : (rs.filter (ft.containsRegion ·)).isEmpty = false :=
            List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hmem)
          exact absurd (by simp [hb.1, hne]) hc
      · have hbf : (ft.hasBorrows && ft.containsRegion r) = false := Bool.eq_false_iff.mpr fun h => by
          simp only [Bool.and_eq_true] at h; exact hb h
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem ovs_splitProjEntriesForTys_iff (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (σ : SymId) (ty : SymTy) (rs : List RegionVar) (fieldTys : List SymTy)
    (hcp : rs.all (fun r => fieldTys.countP (fun ft => ft.hasBorrows && ft.containsRegion r) == 1) = true) :
    InterpAbsEntry env L Γ Γ_symB S γt (.projBorrows σ ty rs) ⊣⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt (splitProjEntriesForTys false σ rs fieldTys) := by
  unfold InterpAbsEntry; dsimp only
  cases hget : Γ_symB.get? σ with
  | none =>
    have hemp : ∀ e ∈ splitProjEntriesForTys false σ rs fieldTys,
        InterpAbsEntry env L Γ Γ_symB S γt e = iprop(emp) := by
      intro e he
      simp only [splitProjEntriesForTys, List.mem_filterMap] at he
      rcases he with ⟨ft, _, hsome⟩
      split at hsome <;> try contradiction
      simp only [Bool.false_eq_true, ↓reduceIte] at hsome
      cases hsome; unfold InterpAbsEntry; dsimp only; rw [hget]
    isplit
    · iintro _; iapply (ovs_interpAbsEntries_emp_of_forall env L Γ Γ_symB S γt _ hemp)
    · iintro _; itrivial
  | some entry =>
    have hcp' : ∀ r ∈ rs, fieldTys.countP (fun ft => ft.hasBorrows && ft.containsRegion r) ≤ 1 := by
      intro r hr
      have hc := beq_iff_eq.mp (List.all_eq_true.mp hcp r hr)
      omega
    obtain ⟨hdisj, hcov⟩ := ovs_splitProjRegsList_disjoint_and_cov rs fieldTys hcp'
    have heq : ∀ r, rs.contains r = (ovsSplitProjRegsList rs fieldTys).flatten.contains r := by
      intro r
      cases hr : rs.contains r with
      | true =>
        have hrm := List.contains_iff_mem.mp hr
        have hc := beq_iff_eq.mp (List.all_eq_true.mp hcp r hrm)
        exact (List.contains_iff_mem.mpr ((hcov r).mpr ⟨hrm, by omega⟩)).symm
      | false =>
        refine (Bool.eq_false_iff.mpr fun hm => ?_).symm
        have hrm := ((hcov r).mp (List.contains_iff_mem.mp hm)).1
        rw [List.contains_iff_mem.mpr hrm] at hr; cases hr
    dsimp only
    rw [typedValShrTokBag_eq_of_set_eq env.krate L S γt heq entry.fracMap entry.valSym entry.origTy,
        symBInnerTokBag_eq_of_set_eq env.krate L S γt heq entry]
    refine (BI.sep_congr
      (typedValShrTokBag_split_pairwise env.krate L S γt entry.fracMap entry.valSym entry.origTy
        (ovsSplitProjRegsList rs fieldTys) hdisj)
      (symBInnerTokBag_split_pairwise env.krate L S γt entry
        (ovsSplitProjRegsList rs fieldTys) hdisj)).trans ?_
    exact (ovs_bigSepL_sep_distrib
      (fun R => typedValShrTokBag env.krate L S γt R entry.fracMap entry.valSym entry.origTy)
      (fun R => symBInnerTokBag env.krate L S γt R entry)
      (ovsSplitProjRegsList rs fieldTys)).symm.trans
      (ovs_splitProjEntriesForTys_false_bigSepL env L Γ Γ_symB S γt σ hget rs fieldTys).symm

/-- `Qp`-conserving `splitProjTuple` (`pre ++ [e] ++ suf ⊣⊢ pre ++ repl ++ suf`). -/
theorem InterpAbsEntries_splitProjTuple (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (pre : List AbsProjEntry) (e : AbsProjEntry)
    (repl suf : List AbsProjEntry) (hsplit : splitProjTupleEntry? e = some repl) :
    InterpAbsEntries env L Γ Γ_symB S γt (pre ++ [e] ++ suf) ⊣⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt (pre ++ repl ++ suf) := by
  apply InterpAbsEntries_replace_iff
  cases e with
  | projLoans σ ty rs =>
    cases ty with
    | tuple elems =>
      simp only [splitProjTupleEntry?] at hsplit
      split at hsplit <;> try contradiction
      cases hsplit
      isplit
      · iintro _; iapply (ovs_interpAbsEntries_emp_of_forall env L Γ Γ_symB S γt _)
        intro x hx
        simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
        rcases hx with ⟨ft, _, hs⟩; split at hs <;> try contradiction
        simp only [↓reduceIte] at hs; cases hs; rfl
      · iintro _; unfold InterpAbsEntry; itrivial
    | _ => simp [splitProjTupleEntry?] at hsplit
  | projBorrows σ ty rs =>
    cases ty with
    | tuple elems =>
      simp only [splitProjTupleEntry?] at hsplit
      split at hsplit <;> try contradiction
      rename_i hcp; cases hsplit
      exact ovs_splitProjEntriesForTys_iff env L Γ Γ_symB S γt σ (.tuple elems) rs elems hcp
    | _ => simp [splitProjTupleEntry?] at hsplit
  | _ => simp [splitProjTupleEntry?] at hsplit

/-- `Qp`-conserving `splitProjAdt` (`pre ++ [e] ++ suf ⊣⊢ pre ++ repl ++ suf`). -/
theorem InterpAbsEntries_splitProjAdt (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (krate : Crate) (opaqueAdts : List TypeDeclId)
    (pre : List AbsProjEntry) (e : AbsProjEntry)
    (repl suf : List AbsProjEntry)
    (hsplit : splitProjAdtEntry? krate opaqueAdts 16 e = some repl) :
    InterpAbsEntries env L Γ Γ_symB S γt (pre ++ [e] ++ suf) ⊣⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt (pre ++ repl ++ suf) := by
  apply InterpAbsEntries_replace_iff
  cases e with
  | projLoans σ ty rs =>
    cases ty with
    | adt id rsArgs tsArgs csArgs trsArgs =>
      simp only [splitProjAdtEntry?, Option.bind_eq_some_iff] at hsplit
      rcases hsplit with ⟨fieldTys, _, hsp⟩
      split at hsp <;> try contradiction
      cases hsp
      isplit
      · iintro _; iapply (ovs_interpAbsEntries_emp_of_forall env L Γ Γ_symB S γt _)
        intro x hx
        simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
        rcases hx with ⟨ft, _, hs⟩; split at hs <;> try contradiction
        simp only [↓reduceIte] at hs; cases hs; rfl
      · iintro _; unfold InterpAbsEntry; itrivial
    | _ => simp [splitProjAdtEntry?] at hsplit
  | projBorrows σ ty rs =>
    cases ty with
    | adt id rsArgs tsArgs csArgs trsArgs =>
      simp only [splitProjAdtEntry?, Option.bind_eq_some_iff] at hsplit
      rcases hsplit with ⟨fieldTys, _, hsp⟩
      split at hsp <;> try contradiction
      rename_i hcp; cases hsp
      exact ovs_splitProjEntriesForTys_iff env L Γ Γ_symB S γt σ
        (.adt id rsArgs tsArgs csArgs trsArgs) rs fieldTys hcp
    | _ => simp [splitProjAdtEntry?] at hsplit
  | _ => simp [splitProjAdtEntry?] at hsplit

/-- `Qp`-conserving `splitProjRegions` (`pre ++ [e] ++ suf ⊣⊢ pre ++ repl ++ suf`). -/
theorem InterpAbsEntries_splitProjRegions (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (R₁ R₂ : List RegionVar)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hsplit : splitProjRegionsEntry? R₁ R₂ e = some repl) :
    InterpAbsEntries env L Γ Γ_symB S γt (pre ++ [e] ++ suf) ⊣⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt (pre ++ repl ++ suf) := by
  apply InterpAbsEntries_replace_iff
  cases e with
  | projLoans σ ty rs =>
    simp only [splitProjRegionsEntry?] at hsplit
    split at hsplit <;> try contradiction
    cases hsplit
    isplit
    · iintro _; iapply (ovs_interpAbsEntries_emp_of_forall env L Γ Γ_symB S γt _)
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    · iintro _; unfold InterpAbsEntry; itrivial
  | projBorrows σ ty rs =>
    simp only [splitProjRegionsEntry?] at hsplit
    split at hsplit <;> try contradiction
    rename_i hcond; cases hsplit
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hR1⟩, hR2⟩, hdisjB⟩, hcovB⟩, _⟩, _⟩
    have hdisj : R₁.Disjoint R₂ := fun r hr1 hr2 => by
      have hf := hdisjB r hr1
      rw [List.contains_iff_mem.mpr hr2] at hf; cases hf
    have hcov : ∀ r, rs.contains r = (R₁.contains r || R₂.contains r) := fun r => by
      cases h1 : R₁.contains r with
      | true =>
        simp only [Bool.true_or]
        exact hR1 r (List.contains_iff_mem.mp h1)
      | false =>
        cases h2 : R₂.contains r with
        | true =>
          simp only [Bool.false_or]
          exact hR2 r (List.contains_iff_mem.mp h2)
        | false =>
          simp only [Bool.false_or]
          cases hrs : rs.contains r with
          | false => rfl
          | true =>
            have hor := hcovB r (List.contains_iff_mem.mp hrs)
            rw [h1, h2] at hor; cases hor
    refine .trans ?_ (InterpAbsEntries_cons ..).symm
    refine .trans ?_ (BI.sep_congr .rfl (InterpAbsEntries_cons ..).symm)
    refine .trans ?_ (BI.sep_congr .rfl (BI.sep_congr .rfl (InterpAbsEntries_nil ..).symm))
    unfold InterpAbsEntry; dsimp only
    cases hget : Γ_symB.get? σ with
    | none =>
      dsimp only
      isplit <;> iintro _
      · isplitl []
        · itrivial
        · isplitl [] <;> itrivial
      · itrivial
    | some entry =>
      dsimp only
      refine (BI.sep_congr
        (typedValShrTokBag_split_of_set_union env.krate L S γt entry.fracMap entry.valSym
          entry.origTy hdisj hcov)
        (symBInnerTokBag_split_of_set_union env.krate L S γt entry hdisj hcov)).trans ?_
      isplit
      · iintro ⟨⟨H1, H2⟩, ⟨I1, I2⟩⟩
        isplitl [H1 I1]; · iframe H1 I1
        isplitl [H2 I2]; · iframe H2 I2
        itrivial
      · iintro ⟨⟨H1, I1⟩, ⟨⟨H2, I2⟩, _⟩⟩
        isplitl [H1 H2]; · iframe H1 H2
        iframe I1 I2
  | _ => simp [splitProjRegionsEntry?] at hsplit

private theorem ovs_interpAbsEntries_to_F_replicate_none (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ es : List AbsProjEntry,
      (∀ e ∈ es, (∀ ℓ ty, e ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e ≠ .borrowMut ℓ v) ∧
        (∀ ℓ snap, e ≠ .loanShr ℓ snap)) →
      InterpAbsEntries env L Γ Γ_symB S γt es ⊢@{IProp GF}
        InterpAbsEntriesF env L Γ Γ_symB S γt es (List.replicate es.length .none)
  | [], _ => by simp only [List.length_nil, List.replicate_zero]; exact (InterpAbsEntries_nil ..).1.trans (InterpAbsEntriesF_nil ..).2
  | e :: es, h => by
    simp only [List.length_cons, List.replicate_succ]
    refine (InterpAbsEntries_cons ..).1.trans ?_
    iintro ⟨He, Hes⟩
    have ⟨h1, h2, h3⟩ := h e (.head _)
    iapply (InterpAbsEntriesF_cons ..).mpr
    isplitl [He]
    · cases e with
      | borrowShr ℓ ty => exact absurd rfl (h1 ℓ ty)
      | borrowMut ℓ v => exact absurd rfl (h2 ℓ v)
      | loanShr ℓ snap => exact absurd rfl (h3 ℓ snap)
      | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
        unfold InterpAbsEntryF; dsimp only; isplitr; · ipureintro; rfl
        iexact He
    · iapply (ovs_interpAbsEntries_to_F_replicate_none env L Γ Γ_symB S γt es (fun x hx => h x (.tail _ hx)))
      iexact Hes

private theorem ovs_interpAbsEntriesF_replace_none (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (fs : List AbsEntryFrac)
    (he_none : (∀ ℓ ty, e ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e ≠ .borrowMut ℓ v) ∧
      (∀ ℓ snap, e ≠ .loanShr ℓ snap))
    (hrepl_none : ∀ e' ∈ repl, (∀ ℓ ty, e' ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e' ≠ .borrowMut ℓ v) ∧
      (∀ ℓ snap, e' ≠ .loanShr ℓ snap))
    (hiff : InterpAbsEntry env L Γ Γ_symB S γt e ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt repl) :
    InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ [e] ++ suf) fs ⊢@{IProp GF}
      ∃ fs' : List AbsEntryFrac,
        ⌜∀ ℓ_phys : LLBC.Loan,
          absEntriesShrFracSum S.ownsSnapFn L (pre ++ [e] ++ suf) fs ℓ_phys =
            absEntriesShrFracSum S.ownsSnapFn L (pre ++ repl ++ suf) fs' ℓ_phys⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ repl ++ suf) fs' := by
  refine (ovs_interpAbsEntriesF_extract_mid_split env L Γ Γ_symB S γt pre e suf fs).trans ?_
  iintro ⟨%f, %fsp, %fss, %⟨_, hlen, hsum⟩, He, Hrest⟩
  have hfn : InterpAbsEntryF env L Γ Γ_symB S γt e f ⊢@{IProp GF}
      ⌜f = .none⌝ ∗ InterpAbsEntry env L Γ Γ_symB S γt e := by
    cases e with
    | borrowShr ℓ ty => exact absurd rfl (he_none.1 ℓ ty)
    | borrowMut ℓ v => exact absurd rfl (he_none.2.1 ℓ v)
    | loanShr ℓ snap => exact absurd rfl (he_none.2.2 ℓ snap)
    | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
      unfold InterpAbsEntryF; exact .rfl
  icases hfn $$ He with ⟨%hf, He'⟩
  subst hf
  ihave Hrepl := hiff $$ He'
  ihave HreplF := ovs_interpAbsEntries_to_F_replicate_none env L Γ Γ_symB S γt repl hrepl_none $$ Hrepl
  icases (InterpAbsEntriesF_append env L Γ Γ_symB S γt pre suf fsp fss hlen).mp $$ Hrest with ⟨Hpre, Hsuf⟩
  iexists (fsp ++ List.replicate repl.length .none ++ fss)
  isplitr
  · ipureintro; intro ℓ_phys
    have hz : absEntryFracVal S.ownsSnapFn L ℓ_phys e .none = 0 := by
      cases e with
      | borrowShr ℓ ty => exact absurd rfl (he_none.1 ℓ ty)
      | borrowMut ℓ v => exact absurd rfl (he_none.2.1 ℓ v)
      | loanShr ℓ snap => exact absurd rfl (he_none.2.2 ℓ snap)
      | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => rfl
    rw [hsum ℓ_phys, hz, Rat.zero_add]
    have h_assoc1 : pre ++ repl ++ suf = (pre ++ repl) ++ suf := by simp [List.append_assoc]
    have h_assoc2 : fsp ++ List.replicate repl.length .none ++ fss =
        (fsp ++ List.replicate repl.length .none) ++ fss := by simp [List.append_assoc]
    rw [h_assoc1, h_assoc2]
    rw [absEntriesShrFracSum_append S.ownsSnapFn L (pre ++ repl) suf _ fss ℓ_phys
          (by simp [hlen]),
        absEntriesShrFracSum_append S.ownsSnapFn L pre repl fsp _ ℓ_phys hlen,
        absEntriesShrFracSum_append S.ownsSnapFn L pre suf fsp fss ℓ_phys hlen,
        absEntriesShrFracSum_replicate_none S.ownsSnapFn L repl ℓ_phys, Rat.add_zero]
  · have h_assoc1 : pre ++ repl ++ suf = (pre ++ repl) ++ suf := by simp [List.append_assoc]
    have h_assoc2 : fsp ++ List.replicate repl.length .none ++ fss =
        (fsp ++ List.replicate repl.length .none) ++ fss := by simp [List.append_assoc]
    rw [h_assoc1, h_assoc2]
    iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt (pre ++ repl) suf _ fss (by simp [hlen])).mpr
    isplitl [Hpre HreplF]
    · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt pre repl fsp _ hlen).mpr
      iframe Hpre HreplF
    · iexact Hsuf

private theorem ovs_splitProjEntriesForTys_noShr (isLoan : Bool) (σ : SymId)
    (rs : List RegionVar) (fieldTys : List SymTy) :
    ∀ e' ∈ splitProjEntriesForTys isLoan σ rs fieldTys,
      (∀ ℓ ty, e' ≠ .borrowShr ℓ ty) ∧ (∀ ℓ v, e' ≠ .borrowMut ℓ v) ∧
      (∀ ℓ snap, e' ≠ .loanShr ℓ snap) := by
  intro e' he'
  simp only [splitProjEntriesForTys, List.mem_filterMap] at he'
  rcases he' with ⟨ft, _, hs⟩
  split at hs <;> try contradiction
  cases isLoan <;> cases hs <;> exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

/-- Explicit-fraction `splitProjTuple` (`[P2-2]`): replaces `e` with `repl` in `InterpAbsEntriesF`
    while conserving `absEntriesShrFracSum S.ownsSnapFn`. -/
theorem InterpAbsEntriesF_splitProjTuple (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (pre : List AbsProjEntry) (e : AbsProjEntry)
    (repl suf : List AbsProjEntry) (fs : List AbsEntryFrac)
    (hsplit : splitProjTupleEntry? e = some repl) :
    InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ [e] ++ suf) fs ⊢@{IProp GF}
      ∃ fs' : List AbsEntryFrac,
        ⌜∀ ℓ_phys : LLBC.Loan,
          absEntriesShrFracSum S.ownsSnapFn L (pre ++ [e] ++ suf) fs ℓ_phys =
            absEntriesShrFracSum S.ownsSnapFn L (pre ++ repl ++ suf) fs' ℓ_phys⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ repl ++ suf) fs' := by
  cases e with
  | projLoans σ ty rs =>
    cases ty with
    | tuple elems =>
      simp only [splitProjTupleEntry?] at hsplit; split at hsplit <;> try contradiction
      cases hsplit
      refine ovs_interpAbsEntriesF_replace_none env L Γ Γ_symB S γt pre _ _ suf fs
        ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        (ovs_splitProjEntriesForTys_noShr true σ rs elems) ?_
      iintro _; iapply (ovs_interpAbsEntries_emp_of_forall env L Γ Γ_symB S γt _)
      intro x hx; simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
      rcases hx with ⟨ft, _, hs⟩; split at hs <;> try contradiction
      simp only [↓reduceIte] at hs; cases hs; rfl
    | _ => simp [splitProjTupleEntry?] at hsplit
  | projBorrows σ ty rs =>
    cases ty with
    | tuple elems =>
      simp only [splitProjTupleEntry?] at hsplit; split at hsplit <;> try contradiction
      rename_i hcp; cases hsplit
      refine ovs_interpAbsEntriesF_replace_none env L Γ Γ_symB S γt pre _ _ suf fs
        ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        (ovs_splitProjEntriesForTys_noShr false σ rs elems)
        (ovs_splitProjEntriesForTys_iff env L Γ Γ_symB S γt σ (.tuple elems) rs elems hcp).1
    | _ => simp [splitProjTupleEntry?] at hsplit
  | _ => simp [splitProjTupleEntry?] at hsplit

/-- Explicit-fraction `splitProjAdt` (`[P2-2]`): replaces `e` with `repl` in `InterpAbsEntriesF`
    while conserving `absEntriesShrFracSum S.ownsSnapFn`. -/
theorem InterpAbsEntriesF_splitProjAdt (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (krate : Crate) (opaqueAdts : List TypeDeclId)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (fs : List AbsEntryFrac)
    (hsplit : splitProjAdtEntry? krate opaqueAdts 16 e = some repl) :
    InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ [e] ++ suf) fs ⊢@{IProp GF}
      ∃ fs' : List AbsEntryFrac,
        ⌜∀ ℓ_phys : LLBC.Loan,
          absEntriesShrFracSum S.ownsSnapFn L (pre ++ [e] ++ suf) fs ℓ_phys =
            absEntriesShrFracSum S.ownsSnapFn L (pre ++ repl ++ suf) fs' ℓ_phys⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ repl ++ suf) fs' := by
  cases e with
  | projLoans σ ty rs =>
    cases ty with
    | adt id rsArgs tsArgs csArgs trsArgs =>
      simp only [splitProjAdtEntry?, Option.bind_eq_some_iff] at hsplit
      rcases hsplit with ⟨fieldTys, _, hsp⟩
      split at hsp <;> try contradiction
      cases hsp
      refine ovs_interpAbsEntriesF_replace_none env L Γ Γ_symB S γt pre _ _ suf fs
        ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        (ovs_splitProjEntriesForTys_noShr true σ rs fieldTys) ?_
      iintro _; iapply (ovs_interpAbsEntries_emp_of_forall env L Γ Γ_symB S γt _)
      intro x hx; simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
      rcases hx with ⟨ft, _, hs⟩; split at hs <;> try contradiction
      simp only [↓reduceIte] at hs; cases hs; rfl
    | _ => simp [splitProjAdtEntry?] at hsplit
  | projBorrows σ ty rs =>
    cases ty with
    | adt id rsArgs tsArgs csArgs trsArgs =>
      simp only [splitProjAdtEntry?, Option.bind_eq_some_iff] at hsplit
      rcases hsplit with ⟨fieldTys, _, hsp⟩
      split at hsp <;> try contradiction
      rename_i hcp; cases hsp
      refine ovs_interpAbsEntriesF_replace_none env L Γ Γ_symB S γt pre _ _ suf fs
        ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        (ovs_splitProjEntriesForTys_noShr false σ rs fieldTys)
        (ovs_splitProjEntriesForTys_iff env L Γ Γ_symB S γt σ
          (.adt id rsArgs tsArgs csArgs trsArgs) rs fieldTys hcp).1
    | _ => simp [splitProjAdtEntry?] at hsplit
  | _ => simp [splitProjAdtEntry?] at hsplit

/-- Explicit-fraction `splitProjRegions` (`[P2-2]`): replaces `e` with `repl` in `InterpAbsEntriesF`
    while conserving `absEntriesShrFracSum S.ownsSnapFn`. -/
theorem InterpAbsEntriesF_splitProjRegions (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (R₁ R₂ : List RegionVar)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (fs : List AbsEntryFrac)
    (hsplit : splitProjRegionsEntry? R₁ R₂ e = some repl) :
    InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ [e] ++ suf) fs ⊢@{IProp GF}
      ∃ fs' : List AbsEntryFrac,
        ⌜∀ ℓ_phys : LLBC.Loan,
          absEntriesShrFracSum S.ownsSnapFn L (pre ++ [e] ++ suf) fs ℓ_phys =
            absEntriesShrFracSum S.ownsSnapFn L (pre ++ repl ++ suf) fs' ℓ_phys⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ repl ++ suf) fs' := by
  have hiff := (InterpAbsEntries_splitProjRegions env L Γ Γ_symB S γt R₁ R₂ [] e repl [] hsplit).1
  cases e with
  | projLoans σ ty rs =>
    simp only [splitProjRegionsEntry?] at hsplit; split at hsplit <;> try contradiction
    cases hsplit
    refine ovs_interpAbsEntriesF_replace_none env L Γ Γ_symB S γt pre _ _ suf fs
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil] at hx
        rcases hx with rfl | rfl | ⟨⟨⟩⟩ <;> exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩)
      ?_
    iintro _; iapply (ovs_interpAbsEntries_emp_of_forall env L Γ Γ_symB S γt _)
    intro x hx; simp only [List.mem_cons, List.not_mem_nil] at hx; rcases hx with rfl | rfl | ⟨⟨⟩⟩ <;> rfl
  | projBorrows σ ty rs =>
    simp only [splitProjRegionsEntry?] at hsplit; split at hsplit <;> try contradiction
    cases hsplit
    refine ovs_interpAbsEntriesF_replace_none env L Γ Γ_symB S γt pre _ _ suf fs
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil] at hx
        rcases hx with rfl | rfl | ⟨⟨⟩⟩ <;> exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩)
      ?_
    iintro He
    have hiff' : InterpAbsEntries env L Γ Γ_symB S γt [.projBorrows σ ty rs] ⊢@{IProp GF}
        InterpAbsEntries env L Γ Γ_symB S γt [.projBorrows σ ty R₁, .projBorrows σ ty R₂] := by
      simpa only [List.nil_append, List.append_nil] using hiff
    iapply hiff'
    iapply (InterpAbsEntries_cons ..).mpr
    isplitl [He]; · iexact He
    iapply (InterpAbsEntries_nil ..).mpr; itrivial
  | _ => simp [splitProjRegionsEntry?] at hsplit

end PendingSplitAndProjectorLaws

/-! ## Section 4: Silent Surface Canaries -/

section SurfaceCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F_loan : BorShrFracMap) (p : MrPlace) (v_snap : SymVal)
    (τ : SymTy) (refPolyTy innerPolyTy : PolyTyId) (ℓ₀ ℓ : LLBC.Loan) (ρ : RegionVar)
    (q_loan q_bor : Qp) (hq : q_loan + q_bor = 1) {rty : ResolvedTy}
    (hpr : env.hκ.toInstCtx.resolvePoly? refPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle refPolyTy = .ok (.Ref .Immutable innerPolyTy))
    (hFin : F_loan.atInner = F)
    (hfresh1 : ∀ ℓ', L ℓ' = L ℓ → v_snap.containsLoanShr ℓ' = false)
    (hfresh2 : ∀ ℓ', L ℓ' = L ℓ → v_snap.containsBorrowShrRes ℓ' = false)
    (hfresh_symB : ∀ σ e, v_snap.containsSymB σ = true → Γ_symB.get? σ = some e →
      ∀ ℓ', L ℓ' = L ℓ →
        e.valSym.containsBorrowShrRes ℓ' = false ∧ e.inner.containsBorrowShrRes ℓ' = false) :
    (L ℓ ↦addr p) ∗ OwnValPlace env L Γ Γ_symB S γt F p v_snap τ refPolyTy (.borrowShr (L ℓ₀)) ⊢@{IProp GF}
      |={⊤}=>
        let u_sh := LLBCVal.borrowShr (L ℓ₀)
        let tok := compoundShrTok env.hκ.toInstCtx p refPolyTy u_sh
        let S' := S.insertCompound (L ℓ) u_sh false tok (compoundShrTok_fractional env.hκ.toInstCtx p refPolyTy u_sh)
        iprop(OwnValPlace env L Γ Γ_symB S' γt F_loan p (.loanShr ℓ v_snap) τ refPolyTy (.loanShr (L ℓ) u_sh) ∗
          tok γt q_loan (L ℓ) ∗
          OwnValLoanFrac env L Γ Γ_symB S' γt (BorShrFracMap.singleton ℓ q_bor)
            (.borrowShr ℓ τ) (.ref ρ τ .Shared) (.borrowShr (L ℓ))) :=
  OwnValPlace_share_refShr_to_loanShr_compound env L Γ Γ_symB S γt F F_loan p v_snap τ
    refPolyTy innerPolyTy ℓ₀ ℓ ρ q_loan q_bor hq ⊤ hpr hgp hFin hfresh1 hfresh2 hfresh_symB

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (R : List RegionVar)
    (v_inner : SymVal) (ty_in : SymTy) (v_llbc : LLBCVal) (outerEs : List AbsProjEntry)
    (hcan : v_inner.canSplitPendingMut = true) (hok : splitPendingArgOK R v_inner ty_in = true)
    (hOrig : SymBOrigTyOk env.krate Γ_symB v_inner ty_in)
    (hve : valToAbsEntries? (splitPendingByTy R v_inner ty_in).1 = some outerEs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_inner ty_in v_llbc ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt outerEs ∗
        InterpAbsEntries env L Γ Γ_symB S γt (splitPendingByTy R v_inner ty_in).2 :=
  OwnValSplitProj env L Γ Γ_symB S γt F R v_inner ty_in v_llbc outerEs hcan hok hOrig hve

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (targets : List SplitPendingTarget)
    (v_inner : SymVal) (ty_in : SymTy) (v_llbc : LLBCVal) (outerEs : List AbsProjEntry)
    (hdisj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hcan : v_inner.canSplitPendingMut = true)
    (hok : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
    (hOrig : SymBOrigTyOk env.krate Γ_symB v_inner ty_in)
    (hve : valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 =
      some outerEs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_inner ty_in v_llbc ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt outerEs ∗
        [∗list] t ∈ targets,
          InterpAbsEntries env L Γ Γ_symB S γt (splitPendingByTyDag t.R_reg v_inner ty_in).2 :=
  OwnValLoanFrac_splitPendingByTyDag_multi env L Γ Γ_symB S γt F targets v_inner ty_in v_llbc
    outerEs hdisj hcan hok hOrig hve

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) {A₁ A₂ A_merged : RegionAbs} (hm : MergeAbs A₁ A₂ A_merged) :
    InterpAbsEntries env L Γ Γ_symB S γt A₁.entries ∗
      InterpAbsEntries env L Γ Γ_symB S γt A₂.entries ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt A_merged.entries ∗
        CancelledMergeShrResources env L Γ Γ_symB S γt A₁ A₂ A_merged :=
  InterpAbsEntries_mergeAbs_conserving env L Γ Γ_symB S γt hm

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (v : SymVal) (σ : SymId) (τ_b ty : SymTy)
    (v_llbc : LLBCVal) {krate : Crate} {opaqueAdts : List TypeDeclId} {As : List RegionAbs}
    (hnoSymB : v.hasNoSymB = true) (hnoLoans : v.hasNoLoans = true)
    (hcanMove : v.canMove = true) (hmutPlain : v.mutBorrowPayloadsPlain = true)
    (hto : ToAbs krate opaqueAdts v As) :
    let hnl_false : v.hasLoans = false := by simpa [SymVal.hasNoLoans] using hnoLoans
    let Γ_symB' := Γ_symB.insert σ ⟨v, ty, F.half, hnoSymB, hnl_false, hcanMove, .none⟩
    OwnValLoanFrac env L Γ Γ_symB S γt F v ty v_llbc ⊢@{IProp GF}
      ∃ fs_new : List AbsEntryFrac,
        ⌜∀ ℓ_phys : LLBC.Loan,
          valShrFracSum S.ownsSnapFn L F ℓ_phys v =
            valShrFracSum S.ownsSnapFn L F.half ℓ_phys v +
              absEntriesShrFracSum S.ownsSnapFn L (As.flatMap RegionAbs.entries) fs_new ℓ_phys⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB' S γt F' (.symB σ τ_b) ty v_llbc ∗
        InterpAbsEntriesF env L Γ Γ_symB' S γt (As.flatMap RegionAbs.entries) fs_new :=
  OwnValLoanFrac_valToSymB_toAbsF env L Γ Γ_symB S γt F F' v σ τ_b ty v_llbc
    hnoSymB hnoLoans hcanMove hmutPlain hto

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) {krate : Crate} {opaqueAdts : List TypeDeclId}
    {v : SymVal} {As : List RegionAbs} (hto : ToAbs krate opaqueAdts v As)
    (τ : SymTy) (v_llbc : LLBCVal) (hOrig : SymBOrigTyOk env.krate Γ_symB v τ) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
      ∃ fs : List AbsEntryFrac,
        ⌜∀ ℓ_phys : LLBC.Loan,
          absEntriesShrFracSum S.ownsSnapFn L (As.flatMap RegionAbs.entries) fs ℓ_phys =
            valShrFracSum S.ownsSnapFn L F ℓ_phys v⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) fs ∗
        symValErasedComplBag env.krate L S γt Γ_symB v :=
  OwnValLoanFrac_toAbsF env L Γ Γ_symB S γt F hto τ v_llbc hOrig

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) {A₁ A₂ A_merged : RegionAbs} (hm : MergeAbs A₁ A₂ A_merged)
    (fs₁ fs₂ : List AbsEntryFrac) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A₁.entries fs₁ ∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A₂.entries fs₂ ⊢@{IProp GF}
      ∃ (fs_m fs_c : List AbsEntryFrac) (cancelled : List AbsProjEntry),
        ⌜MergeCancelledEntries A₁ A₂ A_merged cancelled ∧
          (∀ ℓ_phys : LLBC.Loan,
            absEntriesShrFracSum S.ownsSnapFn L A₁.entries fs₁ ℓ_phys +
              absEntriesShrFracSum S.ownsSnapFn L A₂.entries fs₂ ℓ_phys =
            absEntriesShrFracSum S.ownsSnapFn L A_merged.entries fs_m ℓ_phys +
              absEntriesShrFracSum S.ownsSnapFn L cancelled fs_c ℓ_phys)⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt A_merged.entries fs_m ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt cancelled fs_c :=
  InterpAbsEntriesF_mergeAbs_conserving env L Γ Γ_symB S γt hm fs₁ fs₂

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (targets : List SplitPendingTarget)
    (v_inner : SymVal) (ty_in : SymTy) (v_llbc : LLBCVal) (outerEs : List AbsProjEntry)
    (hdisj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hR_ne : ∀ t ∈ targets, .erased ∉ t.R_reg)
    (hcan : v_inner.canSplitPendingMut = true)
    (hok : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
    (hOrig : SymBOrigTyOk env.krate Γ_symB v_inner ty_in)
    (hve : valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 =
      some outerEs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_inner ty_in v_llbc ⊢@{IProp GF}
      ∃ (fs_out : List AbsEntryFrac) (fss_pipes : List (List AbsEntryFrac)),
        ⌜fss_pipes.length = targets.length ∧
          ∀ ℓ_phys : LLBC.Loan,
            valShrFracSum S.ownsSnapFn L F ℓ_phys v_inner =
              absEntriesShrFracSum S.ownsSnapFn L outerEs fs_out ℓ_phys +
                ovsTargetsFracSum S.ownsSnapFn L (fun t => (splitPendingByTyDag t.R_reg v_inner ty_in).2)
                  targets fss_pipes ℓ_phys⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt outerEs fs_out ∗
        ([∗list] p ∈ targets.zip fss_pipes,
          InterpAbsEntriesF env L Γ Γ_symB S γt (splitPendingByTyDag p.1.R_reg v_inner ty_in).2 p.2) ∗
        symValErasedComplBag env.krate L S γt Γ_symB v_inner :=
  OwnValLoanFrac_splitPendingByTyDag_multiF env L Γ Γ_symB S γt F targets v_inner ty_in v_llbc
    outerEs hdisj hR_ne hcan hok hOrig hve

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (pre : List AbsProjEntry) (e : AbsProjEntry)
    (repl suf : List AbsProjEntry) (fs : List AbsEntryFrac)
    (hsplit : splitProjTupleEntry? e = some repl) :
    InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ [e] ++ suf) fs ⊢@{IProp GF}
      ∃ fs' : List AbsEntryFrac,
        ⌜∀ ℓ_phys : LLBC.Loan,
          absEntriesShrFracSum S.ownsSnapFn L (pre ++ [e] ++ suf) fs ℓ_phys =
            absEntriesShrFracSum S.ownsSnapFn L (pre ++ repl ++ suf) fs' ℓ_phys⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ repl ++ suf) fs' :=
  InterpAbsEntriesF_splitProjTuple env L Γ Γ_symB S γt pre e repl suf fs hsplit

end SurfaceCanaries

end Aeneas.IrisWP
