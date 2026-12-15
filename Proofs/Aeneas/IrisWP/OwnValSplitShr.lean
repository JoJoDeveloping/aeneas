/-
  Wave-3A Shared Reborrowing, Symbolic Coarsening, & Projector Splitting
  (`Aeneas.IrisWP.OwnValSplit`).

  Builds on `Proofs.Aeneas.IrisWP.OwnValSplitCore` (Section 1: `SymValCtx` 1-hole
  focus/plug & `OwnValPlace` placed sub-accessors):
  - **Section 2**: Fractional shared-loan creation (`OwnValPlace_share_to_loanShr`,
      `OwnVal_create_loanShr`, and Layer-3 `shrValPlace`-backed `.compound` sharing
      with `ownsSnap = false`), two-phase `.borrowRes` creation/activation/splitting/ending
      (supporting both sized and wide-loan unsized `.borrowRes`, `[P2-1]`), shared
      reborrow/splitting, dead shared/reserved/fake borrow absorption (`endShrBorHole`),
      and shared-loan unsharing (`endShrLoan`).
  - **Section 3**: Symbolic coarsening (`valToSym`, `valToSymB`), `AbsProjEntry`
      resource interpretation (`InterpAbsEntry`, `InterpAbsEntries`), `OwnValSplitProj`
      (`splitPendingByTy` / `splitPendingByTyDag`, Stage 3b-1 linear `.borrowShr`
      transfer), and `MergeAbs` / `splitProjTuple` / `splitProjAdt` / `splitProjRegions`.
  - **Section 4**: Silent `private example` surface canaries (`0` `#check`).
-/
import Proofs.Aeneas.IrisWP.OwnValSplitCore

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

/-! ## Section 2: Fractional Shared-Loan Creation, Reborrowing, & Ending -/

section SharedLoanLifecycle

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovsBupd_to_fupd (E : CoPset) (P : IProp GF) :
    (|==> P) ⊢@{IProp GF} |={E}=> P := by
  iintro H
  imod H with HP
  imodintro
  iexact HP

omit [Target T] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_step_fupdN_fupd_apply_wand {E : CoPset} {n : Nat} {P Q R : IProp GF}
    (h : P ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> Q) :
    P ∗ (Q -∗ R) ⊢@{IProp GF} |={E}[∅]▷=>^[n] |={E}=> R := by
  have h1 : P ∗ (Q -∗ R) ⊢@{IProp GF} (Q -∗ R) ∗ (|={E}[∅]▷=>^[n] |={E}=> Q) := by
    iintro ⟨HP, HW⟩; iframe HW; iapply h; iexact HP
  refine h1.trans (step_fupdN_frame_left.trans (step_fupdN_mono (fupd_frame_left.trans (BIFUpdate.mono ?_))))
  iintro ⟨HW, HQ⟩; iapply HW; iexact HQ

/-- Shared-loan creation (`freshSharedLoan` at an existing `(L ℓ ↦addr p)` for `HiTyRel`):
    runs 0-step `H_τ.hi_share`, pins `(H_τ, a, w_sh, u_sh)` at `S.insert (L ℓ) ...`, keeps
    `.loanShr ℓ v_snap` at `p` plus `hiLoanShrTok ... q_loan (L ℓ)`, and mints
    `OwnValLoanFrac ... (.borrowShr ℓ τ)` at `q_bor` (`q_loan + q_bor = 1`). -/
theorem OwnValPlace_share_to_loanShr (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F_loan : BorShrFracMap) (p : MrPlace)
    (v_snap : SymVal) (τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal)
    {H_τ : HiTyRel T GF Eff pc} (a : H_τ.HiTy)
    (ℓ : LLBC.Loan) (ρ : RegionVar) (q_loan q_bor : Qp) (hq : q_loan + q_bor = 1)
    (E F_na : CoPset) (hsub : ↑syncN ⊆ E)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy H_τ.semInterp)
    (hrel : OwnValLoanFrac env L Γ Γ_symB S γt F v_snap τ v_llbc ⊢@{IProp GF} H_τ.ownRel γt a v_llbc) :
    (L ℓ ↦addr p) ∗ OwnValPlace env L Γ Γ_symB S γt F p v_snap τ polyTy v_llbc ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}=> ∃ (w_sh : H_τ.ShrWit) (u_sh : LLBCVal),
        let S' := S.insert (L ℓ) H_τ a w_sh u_sh
        iprop(⌜ShareRel v_llbc u_sh⌝ ∗
          OwnValPlace env L Γ Γ_symB S' γt F_loan p (.loanShr ℓ v_snap) τ polyTy (.loanShr (L ℓ) u_sh) ∗
          hiLoanShrTok H_τ γt q_loan (L ℓ) a w_sh u_sh ∗
          OwnValLoanFrac env L Γ Γ_symB S' γt (BorShrFracMap.singleton ℓ q_bor)
            (.borrowShr ℓ τ) (.ref ρ τ .Shared) (.borrowShr (L ℓ)) ∗
          NaPool γt F_na) := by
  iintro ⟨#Haddr, Hpl, Hpool⟩
  ihave Hhi := OwnValPlace_to_ownHiPlace_of_ownRel env L Γ Γ_symB S γt F p v_snap τ polyTy v_llbc a hrel hcoh $$ Hpl
  imod (H_τ.hi_share_hiPlace γt p a v_llbc E F_na hsub) $$ [Hhi Hpool] with
    ⟨%w_sh, %u_sh, %hsh, Hshr, Hpool'⟩
  · iframe Hhi Hpool
  imodintro
  iexists w_sh, u_sh
  isplitr; · ipureintro; exact hsh
  have htok1 : hiLoanShrTok H_τ γt 1 (L ℓ) a w_sh u_sh ⊣⊢@{IProp GF}
      hiLoanShrTok H_τ γt q_loan (L ℓ) a w_sh u_sh ∗ hiLoanShrTok H_τ γt q_bor (L ℓ) a w_sh u_sh := by
    rw [← hq]; exact hiLoanShrTok_split H_τ γt q_loan q_bor (L ℓ) a w_sh u_sh
  ihave Htok_full := hiLoanShrTok_of_shrHiPlace H_τ γt 1 (L ℓ) p a w_sh u_sh $$ Haddr Hshr
  icases htok1.mp $$ Htok_full with ⟨Htok_loan, Htok_bor⟩
  let S' := S.insert (L ℓ) H_τ a w_sh u_sh
  have hp_self : S'.get? (L ℓ) = some (.hi H_τ a w_sh u_sh) :=
    ShrLoanPin.get?_insert_self S (L ℓ) H_τ a w_sh u_sh
  isplitl []
  · unfold OwnValPlace
    isplitr
    · iapply (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB S' γt F_loan ℓ v_snap τ
        (.loanShr (L ℓ) u_sh) hp_self rfl).mpr
      ipureintro; rfl
    · iapply (hcoh γt p (.loanShr (L ℓ) u_sh)).mpr
      iapply (H_τ.semInterp.ownPlace_loanShr γt p (L ℓ) u_sh).mpr
      iexact Haddr
  isplitl [Htok_loan]; · iexact Htok_loan
  isplitl [Htok_bor]
  · iapply (OwnValLoanFrac_borrowShr_of_native env L Γ Γ_symB S' γt (BorShrFracMap.singleton ℓ q_bor)
      ℓ τ ρ τ (BorShrFracMap.get?_singleton_self ℓ q_bor) hp_self)
    rw [ShrLoanPinEntry.tokOf_hi_one]
    iexact Htok_bor
  · iexact Hpool'

/-- Cofinite shared-loan creation allocating a fresh physical loan ID `ℓ_phys ∉ L_phys` via
    `loanAddrTok_alloc_cofinite` and updating `L' ℓ := ℓ_phys` (preserving `L` on `v_snap`/`Γ_symB`). -/
theorem OwnVal_create_loanShr (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F_loan : BorShrFracMap) (p : MrPlace)
    (v_snap : SymVal) (τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal)
    {H_τ : HiTyRel T GF Eff pc} (a : H_τ.HiTy)
    (ℓ : LLBC.Loan) (L_phys : List LLBC.Loan) (ρ : RegionVar)
    (q_loan q_bor : Qp) (hq : q_loan + q_bor = 1)
    (E F_na : CoPset) (hsub : ↑syncN ⊆ E)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy H_τ.semInterp)
    (hfresh_v : v_snap.containsLoan ℓ = false)
    (hfresh_symB : ∀ σ e, v_snap.containsSymB σ = true → Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ = false ∧ e.inner.containsLoan ℓ = false)
    (hrel : OwnValLoanFrac env L Γ Γ_symB S γt F v_snap τ v_llbc ⊢@{IProp GF} H_τ.ownRel γt a v_llbc) :
    OwnValPlace env L Γ Γ_symB S γt F p v_snap τ polyTy v_llbc ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}=> ∃ (ℓ_phys : LLBC.Loan) (w_sh : H_τ.ShrWit) (u_sh : LLBCVal),
        let L' := fun ℓ' => if ℓ' == ℓ then ℓ_phys else L ℓ'
        let S' := S.insert ℓ_phys H_τ a w_sh u_sh
        iprop(⌜ℓ_phys ∉ L_phys ∧ ShareRel v_llbc u_sh⌝ ∗
          (ℓ_phys ↦addr p) ∗
          OwnValPlace env L' Γ Γ_symB S' γt F_loan p (.loanShr ℓ v_snap) τ polyTy (.loanShr ℓ_phys u_sh) ∗
          hiLoanShrTok H_τ γt q_loan ℓ_phys a w_sh u_sh ∗
          OwnValLoanFrac env L' Γ Γ_symB S' γt (BorShrFracMap.singleton ℓ q_bor)
            (.borrowShr ℓ τ) (.ref ρ τ .Shared) (.borrowShr ℓ_phys) ∗
          NaPool γt F_na) := by
  iintro ⟨Hpl, Hpool⟩
  have hall : ⊢@{IProp GF} |={E}=> ∃ ℓ_phys : LLBC.Loan, ⌜ℓ_phys ∉ L_phys⌝ ∗ (ℓ_phys ↦addr p) :=
    (loanAddrTok_alloc_cofinite (GF := GF) L_phys p).trans (ovsBupd_to_fupd E _)
  imod hall with ⟨%ℓ_phys, %hfresh, #Haddr⟩
  let L' : LLBC.Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_phys else L ℓ'
  have hL'_self : L' ℓ = ℓ_phys := by simp [L']
  have hL'_ne : ∀ ℓ', v_snap.containsLoan ℓ' = true → L ℓ' = L' ℓ' := by
    intro ℓ' hl
    have hne : ℓ' ≠ ℓ := by intro heq; subst heq; rw [hfresh_v] at hl; cases hl
    simp [L', hne]
  have hL'_symB : ∀ σ e, v_snap.containsSymB σ = true → Γ_symB.get? σ = some e →
      (∀ ℓ', (e.valSym.containsLoan ℓ' = true ∨ e.inner.containsLoan ℓ' = true) → L ℓ' = L' ℓ') ∧
      (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ.get? σ' = Γ.get? σ') ∧
      (∀ ℓ', (e.valSym.containsLoanShr ℓ' = true ∨ e.valSym.containsBorrowShrRes ℓ' = true ∨
          e.inner.containsLoanShr ℓ' = true ∨ e.inner.containsBorrowShrRes ℓ' = true) →
        S.get? (L ℓ') = S.get? (L' ℓ')) := by
    intro σ e hs hgB
    have hsub : ∀ ℓ', (e.valSym.containsLoan ℓ' = true ∨ e.inner.containsLoan ℓ' = true) → L ℓ' = L' ℓ' := by
      intro ℓ' hl
      have hfr := hfresh_symB σ e hs hgB
      have hne : ℓ' ≠ ℓ := by
        intro heq; subst heq
        rcases hl with h1 | h2
        · rw [hfr.1] at h1; cases h1
        · rw [hfr.2] at h2; cases h2
      simp [L', hne]
    refine ⟨hsub, fun _ _ => rfl, fun ℓ' ho => ?_⟩
    apply congrArg S.get?
    apply hsub ℓ'
    rcases ho with h1 | h2 | h3 | h4
    · exact Or.inl (SymVal.containsLoan_of_containsLoanShr h1)
    · exact Or.inl (SymVal.containsLoan_of_containsBorrowShrRes h2)
    · exact Or.inr (SymBInnerSnap.containsLoan_of_containsLoanShr h3)
    · exact Or.inr (SymBInnerSnap.containsLoan_of_containsBorrowShrRes h4)
  have hcongr : OwnValPlace env L Γ Γ_symB S γt F p v_snap τ polyTy v_llbc ⊢@{IProp GF}
      OwnValPlace env L' Γ Γ_symB S γt F p v_snap τ polyTy v_llbc := by
    unfold OwnValPlace
    refine BI.sep_mono (OwnValLoanFrac_congr_ctx env γt hL'_ne (fun _ _ => rfl) (fun _ _ => rfl)
      hL'_symB (fun ℓ' ho => by rw [hL'_ne ℓ' (ho.elim SymVal.containsLoan_of_containsLoanShr
        SymVal.containsLoan_of_containsBorrowShrRes)]) (fun _ _ => rfl)).1 .rfl
  have hrel' : OwnValLoanFrac env L' Γ Γ_symB S γt F v_snap τ v_llbc ⊢@{IProp GF} H_τ.ownRel γt a v_llbc :=
    (OwnValLoanFrac_congr_ctx env γt (fun ℓ' hl => (hL'_ne ℓ' hl).symm) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun σ e hs hgB => ⟨fun ℓ' hl => ((hL'_symB σ e hs hgB).1 ℓ' hl).symm, fun _ _ => rfl,
        fun ℓ' ho => ((hL'_symB σ e hs hgB).2.2 ℓ' ho).symm⟩)
      (fun ℓ' ho => by rw [hL'_ne ℓ' (ho.elim SymVal.containsLoan_of_containsLoanShr
        SymVal.containsLoan_of_containsBorrowShrRes)]) (fun _ _ => rfl)).1.trans hrel
  ihave Hpl' := hcongr $$ Hpl
  imod (OwnValPlace_share_to_loanShr env L' Γ Γ_symB S γt F F_loan p v_snap τ polyTy v_llbc a ℓ ρ
      q_loan q_bor hq E F_na hsub hcoh hrel') $$ [Hpl' Hpool] with
    ⟨%w_sh, %u_sh, %hsh, Hloan, Htok, Hbor, Hpool'⟩
  · isplitr; · rw [hL'_self]; iexact Haddr
    iframe Hpl' Hpool
  imodintro
  iexists ℓ_phys, w_sh, u_sh
  isplitr; · ipureintro; exact ⟨hfresh, hsh⟩
  isplitr; · iexact Haddr
  irevert Hloan Htok Hbor; rw [hL'_self]; iintro Hloan Htok Hbor
  iframe Hloan Htok Hbor Hpool'

/-- Fractional token for `.compound` shared-loan pins backed by Layer-3 `shrValPlace`,
    pairing `(ℓ_p ↦addr p)` with `shrValPlace κ γt q p polyTy u_sh`. -/
noncomputable def compoundShrTok (κ : InstCtx T GF pc SemCtx.empty) (p : MrPlace)
    (polyTy : PolyTyId) (u_sh : LLBCVal) : LLBCThreadId → Qp → LLBC.Loan → IProp GF :=
  fun γt q ℓ_p => iprop((ℓ_p ↦addr p) ∗ shrValPlace κ γt q p polyTy u_sh)

theorem compoundShrTok_fractional (κ : InstCtx T GF pc SemCtx.empty) (p : MrPlace)
    (polyTy : PolyTyId) (u_sh : LLBCVal) (γt : LLBCThreadId) (ℓ_p : LLBC.Loan) :
    Fractional (PROP := IProp GF) (fun q => compoundShrTok κ p polyTy u_sh γt q ℓ_p) := by
  constructor
  intro q₁ q₂
  unfold compoundShrTok
  have hf := shrValPlace_fractional SemCtxPredsWf.empty κ γt p polyTy u_sh
  isplit
  · iintro ⟨#Haddr, Hshr⟩
    icases (hf.fractional q₁ q₂).mp $$ Hshr with ⟨H1, H2⟩
    isplitl [H1] <;> (isplitr; · iexact Haddr)
    · iexact H1
    · iexact H2
  · iintro ⟨⟨#Haddr, H1⟩, ⟨_, H2⟩⟩
    isplitr; · iexact Haddr
    iapply (hf.fractional q₁ q₂).mpr; iframe H1 H2

theorem compoundShrTok_hsemPlace (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc SemCtx.empty) (p : MrPlace) (polyTy : PolyTyId) (u_sh : LLBCVal)
    {rty : ResolvedTy} (hres : κ.resolvePoly? polyTy false 64 = .ok rty)
    (hShareable : ShareablePoly κ polyTy) :
    ∀ I, some (evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty
        SemCtxShareWf.empty κ hres hShareable) = some I →
      ∀ γt q ℓ_p p₀,
        (ℓ_p ↦addr p₀) -∗ compoundShrTok κ p polyTy u_sh γt q ℓ_p -∗
          ∃ q_eff : Qp, I.shrPlace γt q_eff p₀ u_sh ∗
            (I.shrPlace γt q_eff p₀ u_sh -∗ compoundShrTok κ p polyTy u_sh γt q ℓ_p) := by
  intro I hI γt q ℓ_p p₀
  cases hI
  unfold compoundShrTok
  iintro #Haddr0 ⟨#Haddr, Hshr⟩
  ihave %heq := loanAddrTok_agree_wand $$ Haddr0 Haddr
  subst heq
  rw [← evalPolyTySem_shrPlace hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty
    SemCtxShareWf.empty κ hres hShareable γt q p₀ u_sh]
  iexists q
  isplitl [Hshr]; · iexact Hshr
  iintro Hshr'; iframe Haddr0 Hshr'

/-- Compound shared-loan creation (`S.insertCompound (L ℓ) ...` with `ownsSnap = false`) for
    deep-freeze borrow-bearing `ShareablePoly` types (e.g., `&&'a T`), retaining inner
    `OwnValLoanFrac` at `F_loan.atInner = F` via `OwnValLoanFrac_loanShr_compound_iff`. -/
theorem OwnValPlace_share_to_loanShr_compound (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F F_loan : BorShrFracMap) (p : MrPlace)
    (v_snap : SymVal) (τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal)
    (ℓ : LLBC.Loan) (ρ : RegionVar) (q_loan q_bor : Qp) (hq : q_loan + q_bor = 1)
    (E F_na : CoPset)
    (hShareable : ShareablePoly env.hκ.toInstCtx polyTy)
    (hno : v_llbc.hasNoLoans = true) (hbot : v_llbc.hasNoBot = true)
    (hdf : v_llbc.isDeepFreezeVal = true)
    (hFin : F_loan.atInner = F)
    (hfresh1 : ∀ ℓ', L ℓ' = L ℓ → v_snap.containsLoanShr ℓ' = false)
    (hfresh2 : ∀ ℓ', L ℓ' = L ℓ → v_snap.containsBorrowShrRes ℓ' = false)
    (hfresh_symB : ∀ σ e, v_snap.containsSymB σ = true → Γ_symB.get? σ = some e →
      ∀ ℓ', L ℓ' = L ℓ →
        e.valSym.containsBorrowShrRes ℓ' = false ∧ e.inner.containsBorrowShrRes ℓ' = false)
    (hown_loanShr : ∀ u_sh, ownValPlace env.hκ.toInstCtx γt p polyTy (.loanShr (L ℓ) u_sh) ⊣⊢@{IProp GF}
      (L ℓ ↦addr p)) :
    (L ℓ ↦addr p) ∗ OwnValPlace env L Γ Γ_symB S γt F p v_snap τ polyTy v_llbc ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}[∅]▷=>^[shareStepsPoly env.hκ.toInstCtx polyTy v_llbc] |={E}=>
        ∃ (u_sh : LLBCVal),
          let tok := compoundShrTok env.hκ.toInstCtx p polyTy u_sh
          let S' := S.insertCompound (L ℓ) u_sh false tok (compoundShrTok_fractional env.hκ.toInstCtx p polyTy u_sh)
          iprop(⌜ShareRel v_llbc u_sh⌝ ∗
            OwnValPlace env L Γ Γ_symB S' γt F_loan p (.loanShr ℓ v_snap) τ polyTy (.loanShr (L ℓ) u_sh) ∗
            tok γt q_loan (L ℓ) ∗
            OwnValLoanFrac env L Γ Γ_symB S' γt (BorShrFracMap.singleton ℓ q_bor)
              (.borrowShr ℓ τ) (.ref ρ τ .Shared) (.borrowShr (L ℓ)) ∗
            NaPool γt F_na) := by
  unfold OwnValPlace
  iintro ⟨#Haddr, ⟨Hfrac, Hpl⟩, Hpool⟩
  have hsteps := shareValPlace env.hκ.toInstCtx SemCtxShareWf.empty polyTy hShareable
    γt p v_llbc E F_na hno hbot
  iapply (ovs_step_fupdN_fupd_apply_wand hsteps)
  isplitl [Hpl Hpool]; · iframe Hpl Hpool
  iintro ⟨%u_sh, %hsh, Hshr, Hpool'⟩
  iexists u_sh
  let tok := compoundShrTok env.hκ.toInstCtx p polyTy u_sh
  let htf := compoundShrTok_fractional env.hκ.toInstCtx p polyTy u_sh
  let S' := S.insertCompound (L ℓ) u_sh false tok htf
  have hp_self : S'.get? (L ℓ) = some (.compound u_sh false tok htf) :=
    ShrLoanPin.get?_insertCompound_self S (L ℓ) u_sh false tok htf
  have htok1 : tok γt 1 (L ℓ) ⊣⊢@{IProp GF} tok γt q_loan (L ℓ) ∗ tok γt q_bor (L ℓ) := by
    rw [← hq]; exact (htf γt (L ℓ)).fractional q_loan q_bor
  icases htok1.mp $$ [Hshr] with ⟨Htok_loan, Htok_bor⟩
  · dsimp only [tok, compoundShrTok]; isplitr; · { iexact Haddr }; iexact Hshr
  isplitr; · ipureintro; exact hsh
  isplitl [Hfrac]
  · isplitl [Hfrac]
    · iapply (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S' γt F_loan ℓ v_snap τ
        (.loanShr (L ℓ) u_sh) hp_self rfl).mpr
      isplitr; · ipureintro; rfl
      dsimp only [ShrLoanPinEntry.valLlbc]
      rw [hFin]
      have hu_eq : u_sh = v_llbc := ShareRel.eq_of_isDeepFreezeVal_left hsh hdf
      subst hu_eq
      iapply (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun σ e hs hgB => ⟨fun _ _ => rfl, fun _ _ => rfl, fun ℓ' ho => by
          have hne : L ℓ' ≠ L ℓ := by
            intro heq; rcases ho with h1 | h2 | h3 | h4
            · have h1' := ovs_containsLoanShr_imp_hasLoans h1; rw [e.noLoans] at h1'; cases h1'
            · rw [(hfresh_symB σ e hs hgB ℓ' heq).1] at h2; cases h2
            · rw [symBInnerSnap_containsLoanShr_false ℓ' e.inner] at h3; cases h3
            · rw [(hfresh_symB σ e hs hgB ℓ' heq).2] at h4; cases h4
          exact ShrLoanPin.get?_insertCompound_ne S hne u_sh false tok htf⟩)
        (fun ℓ' ho => by
          have hne : L ℓ' ≠ L ℓ := by
            intro heq; rcases ho with h1 | h2
            · rw [hfresh1 ℓ' heq] at h1; cases h1
            · rw [hfresh2 ℓ' heq] at h2; cases h2
          exact ShrLoanPin.get?_insertCompound_ne S hne u_sh false tok htf)
        (fun _ _ => rfl)).mpr
      iexact Hfrac
    · iapply (hown_loanShr u_sh).mpr; iexact Haddr
  isplitl [Htok_loan]; · iexact Htok_loan
  isplitl [Htok_bor]
  · iapply (OwnValLoanFrac_borrowShr_of_native env L Γ Γ_symB S' γt (BorShrFracMap.singleton ℓ q_bor)
      ℓ τ ρ τ (BorShrFracMap.get?_singleton_self ℓ q_bor) hp_self)
    dsimp only [ShrLoanPinEntry.tokOf]
    iexact Htok_bor
  · iexact Hpool'

/-- 0-step compound shared-loan creation for `&&'a T` (`v_snap` at `&'a T` with `ShareRel v_llbc v_llbc`),
    splitting `ownValPlace_refShr` directly into `shrValPlace_refShr` with `0` laters (`|={E}=>`). -/
theorem OwnValPlace_share_refShr_to_loanShr_compound (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F F_loan : BorShrFracMap) (p : MrPlace)
    (v_snap : SymVal) (τ : SymTy) (refPolyTy innerPolyTy : PolyTyId) (ℓ₀ ℓ : LLBC.Loan)
    (ρ : RegionVar) (q_loan q_bor : Qp) (hq : q_loan + q_bor = 1) (E : CoPset)
    {rty : ResolvedTy}
    (hpr : env.hκ.toInstCtx.resolvePoly? refPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle refPolyTy = .ok (.Ref .Immutable innerPolyTy))
    (hFin : F_loan.atInner = F)
    (hfresh1 : ∀ ℓ', L ℓ' = L ℓ → v_snap.containsLoanShr ℓ' = false)
    (hfresh2 : ∀ ℓ', L ℓ' = L ℓ → v_snap.containsBorrowShrRes ℓ' = false)
    (hfresh_symB : ∀ σ e, v_snap.containsSymB σ = true → Γ_symB.get? σ = some e →
      ∀ ℓ', L ℓ' = L ℓ →
        e.valSym.containsBorrowShrRes ℓ' = false ∧ e.inner.containsBorrowShrRes ℓ' = false) :
    (L ℓ ↦addr p) ∗
      OwnValPlace env L Γ Γ_symB S γt F p v_snap τ refPolyTy (.borrowShr (L ℓ₀)) ⊢@{IProp GF}
      |={E}=>
        let u_sh := LLBCVal.borrowShr (L ℓ₀)
        let tok := compoundShrTok env.hκ.toInstCtx p refPolyTy u_sh
        let S' := S.insertCompound (L ℓ) u_sh false tok (compoundShrTok_fractional env.hκ.toInstCtx p refPolyTy u_sh)
        iprop(OwnValPlace env L Γ Γ_symB S' γt F_loan p (.loanShr ℓ v_snap) τ refPolyTy (.loanShr (L ℓ) u_sh) ∗
          tok γt q_loan (L ℓ) ∗
          OwnValLoanFrac env L Γ Γ_symB S' γt (BorShrFracMap.singleton ℓ q_bor)
            (.borrowShr ℓ τ) (.ref ρ τ .Shared) (.borrowShr (L ℓ))) := by
  unfold OwnValPlace
  iintro ⟨#Haddr, ⟨Hfrac, Hpl⟩⟩
  imodintro
  let u_sh := LLBCVal.borrowShr (L ℓ₀)
  let tok := compoundShrTok env.hκ.toInstCtx p refPolyTy u_sh
  let htf := compoundShrTok_fractional env.hκ.toInstCtx p refPolyTy u_sh
  let S' := S.insertCompound (L ℓ) u_sh false tok htf
  have hp_self : S'.get? (L ℓ) = some (.compound u_sh false tok htf) :=
    ShrLoanPin.get?_insertCompound_self S (L ℓ) u_sh false tok htf
  have hshr_eq : shrValPlace env.hκ.toInstCtx γt 1 p refPolyTy u_sh =
      ownValPlace env.hκ.toInstCtx γt p refPolyTy u_sh := by
    rw [shrValPlace_refShr env.hκ.toInstCtx hpr hgp γt 1 p u_sh,
        ownValPlace_refShr env.hκ.toInstCtx hpr hgp γt p (v := u_sh) (by simp [u_sh])
          (by simp [u_sh, LLBCVal.hasOuterLoan])]
  have htok1 : tok γt 1 (L ℓ) ⊣⊢@{IProp GF} tok γt q_loan (L ℓ) ∗ tok γt q_bor (L ℓ) := by
    rw [← hq]; exact (htf γt (L ℓ)).fractional q_loan q_bor
  icases htok1.mp $$ [Hpl] with ⟨Htok_loan, Htok_bor⟩
  · dsimp only [tok, compoundShrTok]; isplitr; · { iexact Haddr }; rw [hshr_eq]; iexact Hpl
  isplitl [Hfrac]
  · isplitl [Hfrac]
    · iapply (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S' γt F_loan ℓ v_snap τ
        (.loanShr (L ℓ) u_sh) hp_self rfl).mpr
      isplitr; · ipureintro; rfl
      dsimp only [ShrLoanPinEntry.valLlbc]
      rw [hFin]
      iapply (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun σ e hs hgB => ⟨fun _ _ => rfl, fun _ _ => rfl, fun ℓ' ho => by
          have hne : L ℓ' ≠ L ℓ := by
            intro heq; rcases ho with h1 | h2 | h3 | h4
            · have h1' := ovs_containsLoanShr_imp_hasLoans h1; rw [e.noLoans] at h1'; cases h1'
            · rw [(hfresh_symB σ e hs hgB ℓ' heq).1] at h2; cases h2
            · rw [symBInnerSnap_containsLoanShr_false ℓ' e.inner] at h3; cases h3
            · rw [(hfresh_symB σ e hs hgB ℓ' heq).2] at h4; cases h4
          exact ShrLoanPin.get?_insertCompound_ne S hne u_sh false tok htf⟩)
        (fun ℓ' ho => by
          have hne : L ℓ' ≠ L ℓ := by
            intro heq; rcases ho with h1 | h2
            · rw [hfresh1 ℓ' heq] at h1; cases h1
            · rw [hfresh2 ℓ' heq] at h2; cases h2
          exact ShrLoanPin.get?_insertCompound_ne S hne u_sh false tok htf)
        (fun _ _ => rfl)).mpr
      iexact Hfrac
    · rw [ownValPlace_loanShr env.hκ.toInstCtx hpr hgp γt p (L ℓ) u_sh]
      iexact Haddr
  isplitl [Htok_loan]; · iexact Htok_loan
  iapply (OwnValLoanFrac_borrowShr_of_native env L Γ Γ_symB S' γt (BorShrFracMap.singleton ℓ q_bor)
      ℓ τ ρ τ (BorShrFracMap.get?_singleton_self ℓ q_bor) hp_self)
  dsimp only [ShrLoanPinEntry.tokOf]
  iexact Htok_bor

/-- Halving compound shared-loan creation (`[P1-4]`): splits `F ↦ F.half + F.half` on
    `v_snap` when sharing a shared-borrow-bearing value, retaining `F.half` inside `.loanShr ℓ`
    and returning the detached `OwnValLoanFrac ... F.half v_snap τ v_llbc` (to populate
    `SymBValEntry.inner` for nested `&'a &'b T`). -/
theorem OwnValPlace_share_to_loanShr_compound_split (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F F_loan : BorShrFracMap) (p : MrPlace)
    (v_snap : SymVal) (τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal)
    (ℓ : LLBC.Loan) (ρ : RegionVar) (q_loan q_bor : Qp) (hq : q_loan + q_bor = 1)
    (E F_na : CoPset)
    (hShareable : ShareablePoly env.hκ.toInstCtx polyTy)
    (hno : v_llbc.hasNoLoans = true) (hbot : v_llbc.hasNoBot = true)
    (hdf : v_llbc.isDeepFreezeVal = true)
    (hFin : F_loan.atInner = F.half)
    (hsplit : OwnValLoanFrac env L Γ Γ_symB S γt F v_snap τ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F.half v_snap τ v_llbc ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.half v_snap τ v_llbc)
    (hfresh1 : ∀ ℓ', L ℓ' = L ℓ → v_snap.containsLoanShr ℓ' = false)
    (hfresh2 : ∀ ℓ', L ℓ' = L ℓ → v_snap.containsBorrowShrRes ℓ' = false)
    (hfresh_symB : ∀ σ e, v_snap.containsSymB σ = true → Γ_symB.get? σ = some e →
      ∀ ℓ', L ℓ' = L ℓ →
        e.valSym.containsBorrowShrRes ℓ' = false ∧ e.inner.containsBorrowShrRes ℓ' = false)
    (hown_loanShr : ∀ u_sh, ownValPlace env.hκ.toInstCtx γt p polyTy (.loanShr (L ℓ) u_sh) ⊣⊢@{IProp GF}
      (L ℓ ↦addr p)) :
    (L ℓ ↦addr p) ∗ OwnValPlace env L Γ Γ_symB S γt F p v_snap τ polyTy v_llbc ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}[∅]▷=>^[shareStepsPoly env.hκ.toInstCtx polyTy v_llbc] |={E}=>
        ∃ (u_sh : LLBCVal),
          let tok := compoundShrTok env.hκ.toInstCtx p polyTy u_sh
          let S' := S.insertCompound (L ℓ) u_sh false tok (compoundShrTok_fractional env.hκ.toInstCtx p polyTy u_sh)
          iprop(⌜ShareRel v_llbc u_sh⌝ ∗
            OwnValPlace env L Γ Γ_symB S' γt F_loan p (.loanShr ℓ v_snap) τ polyTy (.loanShr (L ℓ) u_sh) ∗
            tok γt q_loan (L ℓ) ∗
            OwnValLoanFrac env L Γ Γ_symB S' γt (BorShrFracMap.singleton ℓ q_bor)
              (.borrowShr ℓ τ) (.ref ρ τ .Shared) (.borrowShr (L ℓ)) ∗
            OwnValLoanFrac env L Γ Γ_symB S' γt F.half v_snap τ v_llbc ∗
            NaPool γt F_na) := by
  iintro ⟨#Haddr, Hpl_all, Hpool⟩
  iunfold OwnValPlace at Hpl_all
  icases Hpl_all with ⟨Hfrac, Hpl⟩
  icases hsplit $$ Hfrac with ⟨Hfrac1, Hfrac2⟩
  have hbase := OwnValPlace_share_to_loanShr_compound env L Γ Γ_symB S γt F.half F_loan p v_snap τ
    polyTy v_llbc ℓ ρ q_loan q_bor hq E F_na hShareable hno hbot hdf hFin hfresh1 hfresh2 hfresh_symB hown_loanShr
  iapply (ovs_step_fupdN_fupd_apply_wand hbase)
  isplitl [Hfrac1 Hpl Hpool]
  · isplitr; · iexact Haddr
    isplitl [Hfrac1 Hpl]; · unfold OwnValPlace; iframe Hfrac1 Hpl
    iexact Hpool
  · iintro ⟨%u_sh, %hsh, Hloan, Htok, Hbor, Hpool'⟩
    iexists u_sh
    isplitr; · ipureintro; exact hsh
    isplitl [Hloan]; · iexact Hloan
    isplitl [Htok]; · iexact Htok
    isplitl [Hbor]; · iexact Hbor
    isplitl [Hfrac2]
    · let tok := compoundShrTok env.hκ.toInstCtx p polyTy u_sh
      let htf := compoundShrTok_fractional env.hκ.toInstCtx p polyTy u_sh
      iapply (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun σ e hs hgB => ⟨fun _ _ => rfl, fun _ _ => rfl, fun ℓ' ho => by
          have hne : L ℓ' ≠ L ℓ := by
            intro heq; rcases ho with h1 | h2 | h3 | h4
            · have h1' := ovs_containsLoanShr_imp_hasLoans h1; rw [e.noLoans] at h1'; cases h1'
            · rw [(hfresh_symB σ e hs hgB ℓ' heq).1] at h2; cases h2
            · rw [symBInnerSnap_containsLoanShr_false ℓ' e.inner] at h3; cases h3
            · rw [(hfresh_symB σ e hs hgB ℓ' heq).2] at h4; cases h4
          exact ShrLoanPin.get?_insertCompound_ne S hne u_sh false tok htf⟩)
        (fun ℓ' ho => by
          have hne : L ℓ' ≠ L ℓ := by
            intro heq; rcases ho with h1 | h2
            · rw [hfresh1 ℓ' heq] at h1; cases h1
            · rw [hfresh2 ℓ' heq] at h2; cases h2
          exact ShrLoanPin.get?_insertCompound_ne S hne u_sh false tok htf)
        (fun _ _ => rfl)).mpr
      iexact Hfrac2
    · iexact Hpool'

/-- Two-phase shared-loan reservation (`EvalRval.refTwoPhase`, `[P2-1]`):
    shares `H_τ` via 0-step `hi_share`, pins `(H_τ, a, w_sh, u_sh)` at `S.insert (L ℓ)`,
    keeps `.loanShr ℓ v_snap` at `p` + `hiLoanShrTok ... q_loan (L ℓ)`, and mints
    `OwnValLoanFrac ... (.borrowRes ℓ τ) (.ref ρ τ .Mut) (.borrowRes (L ℓ))` at `q_bor`. -/
theorem OwnValPlace_share_to_borrowRes (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F_loan : BorShrFracMap) (p : MrPlace)
    (v_snap : SymVal) (τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal)
    {H_τ : HiTyRel T GF Eff pc} (a : H_τ.HiTy)
    (ℓ : LLBC.Loan) (ρ : RegionVar) (q_loan q_bor : Qp) (hq : q_loan + q_bor = 1)
    (E F_na : CoPset) (hsub : ↑syncN ⊆ E)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy H_τ.semInterp)
    (hrel : OwnValLoanFrac env L Γ Γ_symB S γt F v_snap τ v_llbc ⊢@{IProp GF} H_τ.ownRel γt a v_llbc)
    (hnotArr : isUnsizedTarget env τ = true → ∀ vs, v_llbc ≠ .array vs) :
    (L ℓ ↦addr p) ∗ OwnValPlace env L Γ Γ_symB S γt F p v_snap τ polyTy v_llbc ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}=> ∃ (w_sh : H_τ.ShrWit) (u_sh : LLBCVal),
        let S' := S.insert (L ℓ) H_τ a w_sh u_sh
        iprop(⌜ShareRel v_llbc u_sh⌝ ∗
          OwnValPlace env L Γ Γ_symB S' γt F_loan p (.loanShr ℓ v_snap) τ polyTy (.loanShr (L ℓ) u_sh) ∗
          hiLoanShrTok H_τ γt q_loan (L ℓ) a w_sh u_sh ∗
          OwnValLoanFrac env L Γ Γ_symB S' γt (BorShrFracMap.singleton ℓ q_bor)
            (.borrowRes ℓ τ) (.ref ρ τ .Mut) (.borrowRes (L ℓ)) ∗
          NaPool γt F_na) := by
  iintro ⟨#Haddr, Hpl, Hpool⟩
  ihave Hhi := OwnValPlace_to_ownHiPlace_of_ownRel env L Γ Γ_symB S γt F p v_snap τ polyTy v_llbc a hrel hcoh $$ Hpl
  imod (H_τ.hi_share_hiPlace γt p a v_llbc E F_na hsub) $$ [Hhi Hpool] with
    ⟨%w_sh, %u_sh, %hsh, Hshr, Hpool'⟩
  · iframe Hhi Hpool
  imodintro
  iexists w_sh, u_sh
  isplitr; · ipureintro; exact hsh
  have htok1 : hiLoanShrTok H_τ γt 1 (L ℓ) a w_sh u_sh ⊣⊢@{IProp GF}
      hiLoanShrTok H_τ γt q_loan (L ℓ) a w_sh u_sh ∗ hiLoanShrTok H_τ γt q_bor (L ℓ) a w_sh u_sh := by
    rw [← hq]; exact hiLoanShrTok_split H_τ γt q_loan q_bor (L ℓ) a w_sh u_sh
  ihave Htok_full := hiLoanShrTok_of_shrHiPlace H_τ γt 1 (L ℓ) p a w_sh u_sh $$ Haddr Hshr
  icases htok1.mp $$ Htok_full with ⟨Htok_loan, Htok_bor⟩
  let S' := S.insert (L ℓ) H_τ a w_sh u_sh
  have hp_self : S'.get? (L ℓ) = some (.hi H_τ a w_sh u_sh) :=
    ShrLoanPin.get?_insert_self S (L ℓ) H_τ a w_sh u_sh
  isplitl []
  · unfold OwnValPlace
    isplitr
    · iapply (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB S' γt F_loan ℓ v_snap τ
        (.loanShr (L ℓ) u_sh) hp_self rfl).mpr
      ipureintro; rfl
    · iapply (hcoh γt p (.loanShr (L ℓ) u_sh)).mpr
      iapply (H_τ.semInterp.ownPlace_loanShr γt p (L ℓ) u_sh).mpr
      iexact Haddr
  isplitl [Htok_loan]; · iexact Htok_loan
  isplitl [Htok_bor]
  · have hnotArr_u : isUnsizedTarget env τ = true → ∀ us, u_sh ≠ .array us :=
      fun hu us heq => by subst heq; cases hsh with | array _ => exact hnotArr hu _ rfl
    iapply (OwnValLoanFrac_borrowRes_of_native env L Γ Γ_symB S' γt (BorShrFracMap.singleton ℓ q_bor)
      ℓ τ ρ τ (BorShrFracMap.get?_singleton_self ℓ q_bor) hp_self hnotArr_u)
    rw [ShrLoanPinEntry.tokOf_hi_one]; iexact Htok_bor
  · iexact Hpool'

/-- Two-phase borrow activation (`ReorgOne.activateResBor`, `[P2-1]`):
    supports **both** sized/native (`borInnerTy = τ`, `ℓ_w = L ℓ`) and wide-loan unsized
    (`.borrowRes ℓ ty_b` unsized from `[T; N]` to `[T]` before activation, `borInnerTy = .slice elemTy`),
    recombining `hiLoanShrTok ... q_loan` with `OwnValLoanFrac ... (.borrowRes ℓ ty_b)` (`q_loan + q_bor = 1`),
    running 0-step `hi_unshare_hiPlace` (`|={E}=>`), and restoring `(L ℓ ↦addr p)` + `H_τ.ownHiPlace γt p a v'`
    while preserving wide `(ℓ_w ↦addr p_wide)` for `.borrowMut ℓ_w`. -/
theorem OwnValPlace_activateResBor (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F_bor : BorShrFracMap) (p : MrPlace)
    (ℓ : LLBC.Loan) (v_snap : SymVal) (ty_b τ borInnerTy : SymTy) (ρ : RegionVar)
    (polyTy : PolyTyId) (v_llbc v_res_llbc : LLBCVal)
    {H_τ : HiTyRel T GF Eff pc} (a : H_τ.HiTy) (w_sh : H_τ.ShrWit) (u_sh : LLBCVal)
    (q_loan q_bor : Qp) (hq : q_loan + q_bor = 1)
    (E F_na : CoPset) (hsub : H_τ.hiUnshareMask a w_sh u_sh ⊆ E)
    (hpin : S.Pins (L ℓ) H_τ a w_sh u_sh)
    (hq_bor : F_bor.get? [] ℓ = some q_bor)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy H_τ.semInterp) :
    OwnValPlace env L Γ Γ_symB S γt F p (.loanShr ℓ v_snap) τ polyTy v_llbc ∗
      hiLoanShrTok H_τ γt q_loan (L ℓ) a w_sh u_sh ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F_bor (.borrowRes ℓ ty_b) (.ref ρ borInnerTy .Mut)
        v_res_llbc ∗
      NaPool γt F_na ⊢@{IProp GF}
      |={E}=> ∃ (ℓ_w : LLBC.Loan) (v' : LLBCVal),
        ⌜ShareRel v' u_sh ∧ v_res_llbc = .borrowRes ℓ_w⌝ ∗
        (L ℓ ↦addr p) ∗
        (⌜ℓ_w = L ℓ ∧ (isUnsizedTarget env borInnerTy = true → ∀ vs, u_sh ≠ .array vs)⌝ ∨
          ⌜isUnsizedTarget env borInnerTy = true⌝ ∗
            ∃ (p_wide : MrPlace) (N : Nat),
              (ℓ_w ↦addr p_wide) ∗
              ⌜p.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p.aligned ∧
                (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                (∃ vs, u_sh = .array vs ∧ vs.length = N)⌝) ∗
        H_τ.ownHiPlace γt p a v' ∗
        NaPool γt F_na := by
  unfold OwnValPlace
  iintro ⟨⟨Hfrac_loan, Hpl_loan⟩, Htok_loan, Hbor_res, Hpool⟩
  icases (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB S γt F ℓ v_snap τ v_llbc hpin rfl).mp $$
    Hfrac_loan with %hv_loan
  dsimp only [ShrLoanPinEntry.valLlbc] at hv_loan; subst hv_loan
  icases (OwnValLoanFrac_borrowRes_pinned_iff env L Γ Γ_symB S γt F_bor ℓ ty_b ρ borInnerTy v_res_llbc hpin).mp $$
    Hbor_res with ⟨%ℓ_w, %q_b, %⟨hv_res, hqb⟩, Hdisj, Htok_bor⟩
  rw [hq_bor] at hqb; cases hqb
  ihave Hpl_shr := (hcoh γt p (.loanShr (L ℓ) u_sh)).mp $$ Hpl_loan
  ihave #Haddr := (H_τ.semInterp.ownPlace_loanShr γt p (L ℓ) u_sh).mp $$ Hpl_shr
  irevert Htok_bor; rw [ShrLoanPinEntry.tokOf_hi_one]; iintro Htok_bor
  ihave Htok_full : hiLoanShrTok H_τ γt 1 (L ℓ) a w_sh u_sh $$ [Htok_loan Htok_bor]
  · rw [← hq]
    iapply (hiLoanShrTok_split H_τ γt q_loan q_bor (L ℓ) a w_sh u_sh).mpr
    iframe Htok_loan Htok_bor
  icases hiLoanShrTok_addr_agree H_τ γt 1 (L ℓ) p a w_sh u_sh $$ Haddr Htok_full with ⟨_, Hshr⟩
  imod (H_τ.hi_unshare_hiPlace γt p a w_sh u_sh E F_na hsub) $$ [Hshr Hpool] with
    ⟨%v', %hsh, Hhi, Hpool'⟩
  · iframe Hshr Hpool
  imodintro
  iexists ℓ_w, v'
  isplitr; · ipureintro; exact ⟨hsh, hv_res⟩
  isplitr; · iexact Haddr
  isplitl [Hdisj]
  · icases Hdisj with ⟨%heq | ⟨%hu, %p_thin, %p_wide, %N, #Ha_thin, #Ha_wide, %hpw⟩⟩
    · ileft; ipureintro; exact heq
    · ihave %hp_eq := loanAddrTok_agree_wand $$ Ha_thin Haddr
      subst hp_eq
      iright; isplitr; · ipureintro; exact hu
      iexists p_wide, N
      isplitr; · iexact Ha_wide
      ipureintro; exact hpw
  iframe Hhi Hpool'

/-- Sized specialization of `OwnValPlace_activateResBor` (`borInnerTy = τ`, `isUnsizedTarget env τ = false`),
    directly concluding `v_res_llbc = .borrowRes (L ℓ)`. -/
theorem OwnValPlace_activateResBor_sized (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F_bor : BorShrFracMap) (p : MrPlace)
    (ℓ : LLBC.Loan) (v_snap : SymVal) (ty_b τ : SymTy) (ρ : RegionVar) (polyTy : PolyTyId)
    (v_llbc v_res_llbc : LLBCVal)
    {H_τ : HiTyRel T GF Eff pc} (a : H_τ.HiTy) (w_sh : H_τ.ShrWit) (u_sh : LLBCVal)
    (q_loan q_bor : Qp) (hq : q_loan + q_bor = 1)
    (E F_na : CoPset) (hsub : H_τ.hiUnshareMask a w_sh u_sh ⊆ E)
    (hsized : isUnsizedTarget env τ = false)
    (hpin : S.Pins (L ℓ) H_τ a w_sh u_sh)
    (hq_bor : F_bor.get? [] ℓ = some q_bor)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy H_τ.semInterp) :
    OwnValPlace env L Γ Γ_symB S γt F p (.loanShr ℓ v_snap) τ polyTy v_llbc ∗
      hiLoanShrTok H_τ γt q_loan (L ℓ) a w_sh u_sh ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F_bor (.borrowRes ℓ ty_b) (.ref ρ τ .Mut) v_res_llbc ∗
      NaPool γt F_na ⊢@{IProp GF}
      |={E}=> ∃ v' : LLBCVal,
        ⌜ShareRel v' u_sh ∧ v_res_llbc = .borrowRes (L ℓ)⌝ ∗
        (L ℓ ↦addr p) ∗
        H_τ.ownHiPlace γt p a v' ∗
        NaPool γt F_na := by
  refine (OwnValPlace_activateResBor env L Γ Γ_symB S γt F F_bor p ℓ v_snap ty_b τ τ ρ polyTy
    v_llbc v_res_llbc a w_sh u_sh q_loan q_bor hq E F_na hsub hpin hq_bor hcoh).trans
    (BIFUpdate.mono ?_)
  iintro ⟨%ℓ_w, %v', %⟨hsh, hv⟩, #Haddr, Hdisj, Hhi, Hpool⟩
  icases Hdisj with ⟨%⟨heq, _⟩ | ⟨%hu, _⟩⟩
  · subst heq; iexists v'; isplitr; · ipureintro; exact ⟨hsh, hv⟩
    isplitr; · iexact Haddr
    iframe Hhi Hpool
  · rw [hsized] at hu; cases hu

/-- Pack a detached `e.tokOf γt q (L ℓ)` + `live_place_pts` + `(L ℓ ↦addr p_target)`
    into `OwnValPlace ... (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared)` uniformly over `ShrLoanPinEntry`. -/
theorem OwnValPlace_borrowShr_of_tok (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (p_bor p_target : MrPlace)
    (ℓ : LLBC.Loan) (ty_b : SymTy) (ρ : RegionVar) (innerTy : SymTy)
    (refPolyTy innerPolyTy : PolyTyId)
    {q : Qp} {e : ShrLoanPinEntry T GF Eff pc} {rty : ResolvedTy}
    (hq : F.get? [] ℓ = some q) (hp : S.get? (L ℓ) = some e)
    (hpr : env.hκ.toInstCtx.resolvePoly? refPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle refPolyTy = .ok (.Ref .Immutable innerPolyTy)) :
    live_place_pts T pc.env p_bor (.own 1) (.Ptr p_target.ptr) rty.ty ∗
      (L ℓ ↦addr p_target) ∗ e.tokOf γt q (L ℓ) ⊢@{IProp GF}
      OwnValPlace env L Γ Γ_symB S γt F p_bor (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared)
        refPolyTy (.borrowShr (L ℓ)) := by
  iintro ⟨Hpts, #Haddr, Htok⟩
  unfold OwnValPlace
  isplitl [Htok]
  · iapply (OwnValLoanFrac_borrowShr_of_native env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy hq hp)
    iexact Htok
  · rw [ownValPlace_refShr env.hκ.toInstCtx hpr hgp γt p_bor (by simp) (by simp [LLBCVal.hasOuterLoan])]
    iexists (L ℓ), p_target; isplitr; · ipureintro; rfl
    iframe Hpts Haddr

/-- Split a live `.borrowShr ℓ ty_b` across arbitrary `q₁ + q₂` uniformly via `e.tokOf γt q (L ℓ)`. -/
theorem OwnValLoanFrac_borrowShr_split (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F₁ F₂ : BorShrFracMap) (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal) (q₁ q₂ : Qp)
    {e : ShrLoanPinEntry T GF Eff pc} (hp : S.get? (L ℓ) = some e)
    (hF : F.get? [] ℓ = some (q₁ + q₂))
    (hF₁ : F₁.get? [] ℓ = some q₁) (hF₂ : F₂.get? [] ℓ = some q₂) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F₁ (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F₂ (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc := by
  iintro H
  icases (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hp).mp $$ H with
    ⟨%ℓ_w, %q, %⟨hv, hq⟩, Hdisj, Htok⟩
  rw [hF] at hq; cases hq
  icases ((e.instFractionalTokOf γt (L ℓ)).fractional q₁ q₂).mp $$ Htok with ⟨H1, H2⟩
  icases Hdisj with ⟨%heq | ⟨%hu, %p_thin, %p_wide, %N, #Ha1, #Ha2, %hpw⟩⟩
  · isplitl [H1] <;>
      iapply (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt _ ℓ ty_b ρ innerTy v_llbc hp).mpr
    · iexists ℓ_w, q₁; isplitr; · { ipureintro; exact ⟨hv, hF₁⟩ }
      isplitr; · { ileft; ipureintro; exact heq }
      iexact H1
    · iexists ℓ_w, q₂; isplitr; · { ipureintro; exact ⟨hv, hF₂⟩ }
      isplitr; · { ileft; ipureintro; exact heq }
      iexact H2
  · isplitl [H1] <;>
      iapply (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt _ ℓ ty_b ρ innerTy v_llbc hp).mpr
    · iexists ℓ_w, q₁; isplitr; · { ipureintro; exact ⟨hv, hF₁⟩ }
      isplitr
      · iright; isplitr
        · ipureintro; exact hu
        · iexists p_thin, p_wide, N
          isplitr; · iexact Ha1
          isplitr; · iexact Ha2
          ipureintro; exact hpw
      iexact H1
    · iexists ℓ_w, q₂; isplitr; · { ipureintro; exact ⟨hv, hF₂⟩ }
      isplitr
      · iright; isplitr
        · ipureintro; exact hu
        · iexists p_thin, p_wide, N
          isplitr; · iexact Ha1
          isplitr; · iexact Ha2
          ipureintro; exact hpw
      iexact H2

/-- Split a reserved two-phase `.borrowRes ℓ ty_b` across `q₁ + q₂` uniformly via `e.tokOf γt q (L ℓ)`,
    supporting both native and wide-loan unsized `.borrowRes` (`[P2-1]`). -/
theorem OwnValLoanFrac_borrowRes_split (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F₁ F₂ : BorShrFracMap) (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal) (q₁ q₂ : Qp)
    {e : ShrLoanPinEntry T GF Eff pc} (hp : S.get? (L ℓ) = some e)
    (hF : F.get? [] ℓ = some (q₁ + q₂))
    (hF₁ : F₁.get? [] ℓ = some q₁) (hF₂ : F₂.get? [] ℓ = some q₂) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut) v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F₁ (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut) v_llbc ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F₂ (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut) v_llbc := by
  iintro H
  icases (OwnValLoanFrac_borrowRes_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hp).mp $$ H with
    ⟨%ℓ_w, %q, %⟨hv, hq⟩, Hdisj, Htok⟩
  rw [hF] at hq; cases hq
  icases ((e.instFractionalTokOf γt (L ℓ)).fractional q₁ q₂).mp $$ Htok with ⟨H1, H2⟩
  icases Hdisj with ⟨%heq | ⟨%hu, %p_thin, %p_wide, %N, #Ha1, #Ha2, %hpw⟩⟩
  · isplitl [H1] <;>
      iapply (OwnValLoanFrac_borrowRes_pinned_iff env L Γ Γ_symB S γt _ ℓ ty_b ρ innerTy v_llbc hp).mpr
    · iexists ℓ_w, q₁; isplitr; · { ipureintro; exact ⟨hv, hF₁⟩ }
      isplitr; · { ileft; ipureintro; exact heq }
      iexact H1
    · iexists ℓ_w, q₂; isplitr; · { ipureintro; exact ⟨hv, hF₂⟩ }
      isplitr; · { ileft; ipureintro; exact heq }
      iexact H2
  · isplitl [H1] <;>
      iapply (OwnValLoanFrac_borrowRes_pinned_iff env L Γ Γ_symB S γt _ ℓ ty_b ρ innerTy v_llbc hp).mpr
    · iexists ℓ_w, q₁; isplitr; · { ipureintro; exact ⟨hv, hF₁⟩ }
      isplitr
      · iright; isplitr
        · ipureintro; exact hu
        · iexists p_thin, p_wide, N
          isplitr; · iexact Ha1
          isplitr; · iexact Ha2
          ipureintro; exact hpw
      iexact H1
    · iexists ℓ_w, q₂; isplitr; · { ipureintro; exact ⟨hv, hF₂⟩ }
      isplitr
      · iright; isplitr
        · ipureintro; exact hu
        · iexists p_thin, p_wide, N
          isplitr; · iexact Ha1
          isplitr; · iexact Ha2
          ipureintro; exact hpw
      iexact H2

/-- Reborrow / duplicate a placed `.borrowShr ℓ ty_b` at `p₁` (`q₁ + q₂`) uniformly via
    `e.tokOf γt q (L ℓ)`, keeping `p₁` at `q₁` and returning `e.tokOf γt q₂ (L ℓ)`. -/
theorem OwnValPlace_borrowShr_reborrow (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F₁ : BorShrFracMap) (p₁ : MrPlace)
    (ℓ : LLBC.Loan) (ty_b : SymTy) (ρ : RegionVar) (innerTy : SymTy)
    (refPolyTy innerPolyTy : PolyTyId) (v_llbc : LLBCVal) (q₁ q₂ : Qp)
    {e : ShrLoanPinEntry T GF Eff pc} {rty : ResolvedTy}
    (hp : S.get? (L ℓ) = some e)
    (hF : F.get? [] ℓ = some (q₁ + q₂)) (hF₁ : F₁.get? [] ℓ = some q₁)
    (hpr : env.hκ.toInstCtx.resolvePoly? refPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle refPolyTy = .ok (.Ref .Immutable innerPolyTy))
    (hne : v_llbc ≠ .bot) (hno : v_llbc.hasOuterLoan = false) :
    OwnValPlace env L Γ Γ_symB S γt F p₁ (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) refPolyTy v_llbc ⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (p_target : MrPlace),
        ⌜v_llbc = .borrowShr ℓ_w⌝ ∗
        (ℓ_w ↦addr p_target) ∗
        OwnValPlace env L Γ Γ_symB S γt F₁ p₁ (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared)
          refPolyTy (.borrowShr ℓ_w) ∗
        e.tokOf γt q₂ (L ℓ) := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hp).mp $$ Hfrac with
    ⟨%ℓ_w, %q, %⟨hv, hq⟩, Hdisj, Htok⟩
  subst hv
  rw [hF] at hq; cases hq
  rw [ownValPlace_refShr env.hκ.toInstCtx hpr hgp γt p₁ hne hno]
  icases Hpl with ⟨%ℓ₀, %p_target, %hℓ, Hpts, #Haddr⟩
  obtain rfl := LLBCVal.borrowShr.inj hℓ
  icases ((e.instFractionalTokOf γt (L ℓ)).fractional q₁ q₂).mp $$ Htok with ⟨Htok1, Htok2⟩
  iexists ℓ_w, p_target
  isplitr; · ipureintro; rfl
  isplitr; · iexact Haddr
  isplitl [Hdisj Htok1 Hpts]
  · isplitl [Hdisj Htok1]
    · iapply (OwnValLoanFrac_borrowShr_iff env L Γ Γ_symB S γt F₁ ℓ ty_b ρ innerTy
        (.borrowShr ℓ_w) hF₁ hp).mpr
      iexists ℓ_w
      isplitr; · ipureintro; rfl
      isplitl [Hdisj]; · iexact Hdisj
      iexact Htok1
    · rw [ownValPlace_refShr env.hκ.toInstCtx hpr hgp γt p₁ (by simp) (by simp [LLBCVal.hasOuterLoan])]
      iexists ℓ_w, p_target; isplitr; · ipureintro; rfl
      iframe Hpts Haddr
  · iexact Htok2

/-- Absorb a dead `.borrowShr ℓ ty_b` (`endShrBorHole`) uniformly into `e.tokOf γt q_rem (L ℓ)`
    (`q_rem + q_dead`), replacing the dead borrow with `.bot (.ref .erased innerTy .Shared)`. -/
theorem OwnValLoanFrac_endShrBorHole_borrowShr (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    {e : ShrLoanPinEntry T GF Eff pc} (hp : S.get? (L ℓ) = some e) (q_rem : Qp) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) v_llbc ∗
      e.tokOf γt q_rem (L ℓ) ⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (q_dead : Qp),
        ⌜v_llbc = .borrowShr ℓ_w ∧ F.get? [] ℓ = some q_dead⌝ ∗
        e.tokOf γt (q_rem + q_dead) (L ℓ) ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F' (.bot (.ref .erased innerTy .Shared))
          (.ref ρ innerTy .Shared) .bot := by
  iintro ⟨Hbor, Hrem⟩
  icases (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hp).mp $$ Hbor with
    ⟨%ℓ_w, %q_dead, %⟨hv, hq⟩, _, Hdead⟩
  iexists ℓ_w, q_dead
  isplitr; · ipureintro; exact ⟨hv, hq⟩
  isplitl [Hrem Hdead]
  · iapply ((e.instFractionalTokOf γt (L ℓ)).fractional q_rem q_dead).mpr; iframe Hrem Hdead
  · iapply (OwnValLoanFrac_bot_iff env L Γ Γ_symB S γt F' (.ref .erased innerTy .Shared)
      (.ref ρ innerTy .Shared) .bot).mpr
    ipureintro; rfl

/-- Placed `endShrBorHole` on `OwnValPlace` for `.borrowShr ℓ ty_b`: absorbs `q_dead` into
    `e.tokOf γt (q_rem + q_dead) (L ℓ)` and weakens the place to `.bot` (`live_place_pts_uninit`). -/
theorem OwnValPlace_endShrBorHole_borrowShr (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (p : MrPlace) (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (refPolyTy innerPolyTy : PolyTyId) (v_llbc : LLBCVal)
    {e : ShrLoanPinEntry T GF Eff pc} (hp : S.get? (L ℓ) = some e) (q_rem : Qp)
    {rty : ResolvedTy}
    (hpr : env.hκ.toInstCtx.resolvePoly? refPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle refPolyTy = .ok (.Ref .Immutable innerPolyTy))
    (hne : v_llbc ≠ .bot) (hno : v_llbc.hasOuterLoan = false) :
    OwnValPlace env L Γ Γ_symB S γt F p (.borrowShr ℓ ty_b) (.ref ρ innerTy .Shared) refPolyTy v_llbc ∗
      e.tokOf γt q_rem (L ℓ) ⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (q_dead : Qp),
        ⌜v_llbc = .borrowShr ℓ_w ∧ F.get? [] ℓ = some q_dead⌝ ∗
        e.tokOf γt (q_rem + q_dead) (L ℓ) ∗
        OwnValPlace env L Γ Γ_symB S γt F' p (.bot (.ref .erased innerTy .Shared))
          (.ref ρ innerTy .Shared) refPolyTy .bot := by
  unfold OwnValPlace
  iintro ⟨⟨Hfrac, Hpl⟩, Hrem⟩
  icases (OwnValLoanFrac_endShrBorHole_borrowShr env L Γ Γ_symB S γt F F' ℓ ty_b ρ innerTy v_llbc
      hp q_rem) $$ [Hfrac Hrem] with ⟨%ℓ_w, %q_dead, %hqd, Hcomb, Hbot_frac⟩
  · iframe Hfrac Hrem
  rw [ownValPlace_refShr env.hκ.toInstCtx hpr hgp γt p hne hno]
  icases Hpl with ⟨%ℓ₀, %p', _, Hpts, _⟩
  iexists ℓ_w, q_dead
  isplitr; · ipureintro; exact hqd
  isplitl [Hcomb]; · iexact Hcomb
  isplitl [Hbot_frac]; · iexact Hbot_frac
  rw [ownValPlace_bot env.hκ.toInstCtx hpr hgp γt p]
  iapply live_place_pts_to_uninit pc.env p (.own 1) (.Ptr p'.ptr) rty.ty $$ Hpts

/-- Absorb a dead two-phase `.borrowRes ℓ ty_b` (`endShrBorHole`) uniformly into `e.tokOf γt q_rem (L ℓ)`,
    supporting both native and wide-loan unsized `.borrowRes` (`[P2-1]`). -/
theorem OwnValLoanFrac_endShrBorHole_borrowRes (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (ℓ : LLBC.Loan) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal)
    {e : ShrLoanPinEntry T GF Eff pc} (hp : S.get? (L ℓ) = some e) (q_rem : Qp) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ innerTy .Mut) v_llbc ∗
      e.tokOf γt q_rem (L ℓ) ⊢@{IProp GF}
      ∃ (ℓ_w : LLBC.Loan) (q_dead : Qp),
        ⌜v_llbc = .borrowRes ℓ_w ∧ F.get? [] ℓ = some q_dead⌝ ∗
        e.tokOf γt (q_rem + q_dead) (L ℓ) ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F' (.bot (.ref .erased innerTy .Mut))
          (.ref ρ innerTy .Mut) .bot := by
  iintro ⟨Hbor, Hrem⟩
  icases (OwnValLoanFrac_borrowRes_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hp).mp $$ Hbor with
    ⟨%ℓ_w, %q_dead, %⟨hv, hq⟩, _, Hdead⟩
  iexists ℓ_w, q_dead
  isplitr; · ipureintro; exact ⟨hv, hq⟩
  isplitl [Hrem Hdead]
  · iapply ((e.instFractionalTokOf γt (L ℓ)).fractional q_rem q_dead).mpr; iframe Hrem Hdead
  · iapply (OwnValLoanFrac_bot_iff env L Γ Γ_symB S γt F' (.ref .erased innerTy .Mut)
      (.ref ρ innerTy .Mut) .bot).mpr
    ipureintro; rfl

/-- End a `.borrowFake ty_b` (`endShrBorHole`), replacing it with `.bot (.ref .erased innerTy .Shared)`. -/
theorem OwnValLoanFrac_endShrBorHole_borrowFake (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (ty_b : SymTy)
    (ρ : RegionVar) (innerTy : SymTy) (k : RefKind) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowFake ty_b) (.ref ρ innerTy k) v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F' (.bot (.ref .erased innerTy .Shared)) (.ref ρ innerTy k) .bot := by
  iintro Hfake
  icases (OwnValLoanFrac_borrowFake_iff env L Γ Γ_symB S γt F ty_b ρ innerTy k v_llbc).mp $$ Hfake with
    ⟨%ℓ_f, %p_f, _, _⟩
  iapply (OwnValLoanFrac_bot_iff env L Γ Γ_symB S γt F' (.ref .erased innerTy .Shared)
    (.ref ρ innerTy k) .bot).mpr
  ipureintro; rfl

/-- End a pinned `.hi` shared loan `.loanShr ℓ v_snap` (`endShrLoan`) once full `hiLoanShrTok ... 1`
    is reassembled: executes 0-step `H_τ.hi_unshare_hiPlace` (`|={E}=>`). -/
theorem OwnValPlace_endShrLoan_unshare (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (ℓ : LLBC.Loan) (v_snap : SymVal) (τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal)
    {H_τ : HiTyRel T GF Eff pc} (a : H_τ.HiTy) (w_sh : H_τ.ShrWit) (u_sh : LLBCVal)
    (E F_na : CoPset) (hsub : H_τ.hiUnshareMask a w_sh u_sh ⊆ E)
    (hpin : S.Pins (L ℓ) H_τ a w_sh u_sh)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy H_τ.semInterp) :
    OwnValPlace env L Γ Γ_symB S γt F p (.loanShr ℓ v_snap) τ polyTy v_llbc ∗
      hiLoanShrTok H_τ γt 1 (L ℓ) a w_sh u_sh ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}=> ∃ v_llbc' : LLBCVal,
        ⌜ShareRel v_llbc' u_sh⌝ ∗
        H_τ.ownHiPlace γt p a v_llbc' ∗
        NaPool γt F_na := by
  unfold OwnValPlace
  iintro ⟨⟨Hfrac, Hpl⟩, Htok, Hpool⟩
  icases (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB S γt F ℓ v_snap τ v_llbc hpin rfl).mp $$ Hfrac with %hv
  dsimp only [ShrLoanPinEntry.valLlbc] at hv
  subst hv
  ihave Hpl_shr := (hcoh γt p (.loanShr (L ℓ) u_sh)).mp $$ Hpl
  ihave #Haddr := (H_τ.semInterp.ownPlace_loanShr γt p (L ℓ) u_sh).mp $$ Hpl_shr
  icases hiLoanShrTok_addr_agree H_τ γt 1 (L ℓ) p a w_sh u_sh $$ Haddr Htok with ⟨_, Hshr⟩
  iapply (H_τ.hi_unshare_hiPlace γt p a w_sh u_sh E F_na hsub)
  iframe Hshr Hpool

/-- End a pinned `.hi` shared loan `.loanShr ℓ v_snap` and pack the recovered value into `.sym σ τ`. -/
theorem OwnValPlace_endShrLoan_to_sym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (p : MrPlace)
    (ℓ : LLBC.Loan) (v_snap : SymVal) (σ : SymId) (τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal)
    {H_τ : HiTyRel T GF Eff pc} (a : H_τ.HiTy) (w_sh : H_τ.ShrWit) (u_sh : LLBCVal)
    (E F_na : CoPset) (hsub : H_τ.hiUnshareMask a w_sh u_sh ⊆ E)
    (hpin : S.Pins (L ℓ) H_τ a w_sh u_sh)
    (hres : env.resolve? τ = some H_τ)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy H_τ.semInterp) :
    OwnValPlace env L Γ Γ_symB S γt F p (.loanShr ℓ v_snap) τ polyTy v_llbc ∗
      hiLoanShrTok H_τ γt 1 (L ℓ) a w_sh u_sh ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}=> ∃ v_llbc' : LLBCVal,
        ⌜ShareRel v_llbc' u_sh⌝ ∗
        OwnValPlace env L (Γ.insert σ H_τ a) Γ_symB S γt F' p (.sym σ τ) τ polyTy v_llbc' ∗
        NaPool γt F_na := by
  iintro ⟨Hpl, Htok, Hpool⟩
  imod (OwnValPlace_endShrLoan_unshare env L Γ Γ_symB S γt F p ℓ v_snap τ polyTy v_llbc a w_sh u_sh
      E F_na hsub hpin hcoh) $$ [Hpl Htok Hpool] with ⟨%v_llbc', %hsh, Hhi, Hpool'⟩
  · iframe Hpl Htok Hpool
  imodintro
  iexists v_llbc'
  isplitr; · ipureintro; exact hsh
  isplitr [Hpool']
  · iapply (OwnValPlace_sym_iff_ownHiPlace env L (Γ.insert σ H_τ a) Γ_symB S γt F' p σ τ τ polyTy v_llbc' a
      hres (SymValTypedEnv.binds_insert_self Γ σ H_τ a) hcoh).mpr
    iexact Hhi
  · iexact Hpool'

/-- End a pinned `.hi` shared loan `.loanShr ℓ v_snap` for `[HiCopy H_τ]`, restoring `H_τ.ownHiPlace`
    at `u_sh` unchanged. -/
theorem OwnValPlace_endShrLoan_copy (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (ℓ : LLBC.Loan) (v_snap : SymVal) (τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal)
    {H_τ : HiTyRel T GF Eff pc} [hc : HiCopy H_τ]
    (a : H_τ.HiTy) (w_sh : H_τ.ShrWit) (u_sh : LLBCVal)
    (E F_na : CoPset) (hsub : H_τ.hiUnshareMask a w_sh u_sh ⊆ E)
    (hpin : S.Pins (L ℓ) H_τ a w_sh u_sh)
    (hcoh : PolyTyMatchesSem env.hκ.toInstCtx polyTy H_τ.semInterp) :
    OwnValPlace env L Γ Γ_symB S γt F p (.loanShr ℓ v_snap) τ polyTy v_llbc ∗
      hiLoanShrTok H_τ γt 1 (L ℓ) a w_sh u_sh ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}=> H_τ.ownHiPlace γt p a u_sh ∗ NaPool γt F_na := by
  iintro ⟨Hpl, Htok, Hpool⟩
  imod (OwnValPlace_endShrLoan_unshare env L Γ Γ_symB S γt F p ℓ v_snap τ polyTy v_llbc a w_sh u_sh
      E F_na hsub hpin hcoh) $$ [Hpl Htok Hpool] with ⟨%v_llbc', %hsh, Hhi, Hpool'⟩
  · iframe Hpl Htok Hpool
  icases copy_ownHiPlace γt p a v_llbc' $$ Hhi with ⟨Hown, Hhi⟩
  icases hc.ownRel_deepFreeze γt a v_llbc' $$ Hown with %hdf
  have heq : u_sh = v_llbc' := ShareRel.eq_of_isDeepFreezeVal_left hsh hdf
  subst heq
  imodintro
  iframe Hhi Hpool'

/-- End a `.compound` (`ownsSnap = false`) shared loan `.loanShr ℓ v_snap` at `q = 1`,
    unsharing `compoundShrTok` via `unshareValPlace` and recovering `OwnValLoanFrac` at `F.atInner`. -/
theorem OwnValPlace_endShrLoan_compound_unshare (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (ℓ : LLBC.Loan) (v_snap : SymVal) (τ : SymTy) (polyTy : PolyTyId) (v_llbc u_sh : LLBCVal)
    (E F_na : CoPset)
    (hShareable : ShareablePoly env.hκ.toInstCtx polyTy)
    (hmask : unshareMaskPoly env.hκ.toInstCtx SemCtxShareWf.empty polyTy u_sh ⊆ E)
    (hp : S.get? (L ℓ) = some (.compound u_sh false (compoundShrTok env.hκ.toInstCtx p polyTy u_sh)
      (compoundShrTok_fractional env.hκ.toInstCtx p polyTy u_sh))) :
    OwnValPlace env L Γ Γ_symB S γt F p (.loanShr ℓ v_snap) τ polyTy v_llbc ∗
      compoundShrTok env.hκ.toInstCtx p polyTy u_sh γt 1 (L ℓ) ∗ NaPool γt F_na ⊢@{IProp GF}
      |={E}[∅]▷=>^[unshareStepsPoly env.hκ.toInstCtx polyTy u_sh] |={E}=>
        ∃ v' : LLBCVal,
          ⌜ShareRel v' u_sh⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt F.atInner v_snap τ u_sh ∗
          ownValPlace env.hκ.toInstCtx γt p polyTy v' ∗
          NaPool γt F_na := by
  unfold OwnValPlace compoundShrTok
  iintro ⟨⟨Hfrac, _⟩, ⟨_, Hshr⟩, Hpool⟩
  icases (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ v_snap τ v_llbc hp rfl).mp $$
    Hfrac with ⟨_, Hsnap⟩
  have hsteps := unshareValPlace env.hκ.toInstCtx SemCtxShareWf.empty polyTy hShareable
    γt p u_sh E F_na hmask
  iapply (ovs_step_fupdN_fupd_apply_wand hsteps)
  isplitl [Hshr Hpool]; · iframe Hshr Hpool
  iintro ⟨%v', %hsh, Hpl', Hpool'⟩
  iexists v'
  isplitr; · ipureintro; exact hsh
  irevert Hsnap; dsimp only [ShrLoanPinEntry.valLlbc]; iintro Hsnap
  iframe Hsnap Hpl' Hpool'

/-- 0-step specialization of `OwnValPlace_endShrLoan_compound_unshare` for `&&'a T`, recovering
    full `OwnValPlace env L Γ Γ_symB S γt F.atInner p v_snap τ refPolyTy (.borrowShr (L ℓ₀))`. -/
theorem OwnValPlace_endShrLoan_compound_refShr (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    (ℓ ℓ₀ : LLBC.Loan) (v_snap : SymVal) (τ : SymTy) (refPolyTy innerPolyTy : PolyTyId)
    (v_llbc : LLBCVal) {rty : ResolvedTy}
    (hpr : env.hκ.toInstCtx.resolvePoly? refPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle refPolyTy = .ok (.Ref .Immutable innerPolyTy))
    (hp : S.get? (L ℓ) = some (.compound (.borrowShr (L ℓ₀)) false
      (compoundShrTok env.hκ.toInstCtx p refPolyTy (.borrowShr (L ℓ₀)))
      (compoundShrTok_fractional env.hκ.toInstCtx p refPolyTy (.borrowShr (L ℓ₀))))) :
    OwnValPlace env L Γ Γ_symB S γt F p (.loanShr ℓ v_snap) τ refPolyTy v_llbc ∗
      compoundShrTok env.hκ.toInstCtx p refPolyTy (.borrowShr (L ℓ₀)) γt 1 (L ℓ) ⊢@{IProp GF}
      OwnValPlace env L Γ Γ_symB S γt F.atInner p v_snap τ refPolyTy (.borrowShr (L ℓ₀)) := by
  unfold OwnValPlace compoundShrTok
  iintro ⟨⟨Hfrac, _⟩, ⟨_, Hshr⟩⟩
  icases (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ v_snap τ v_llbc hp rfl).mp $$
    Hfrac with ⟨_, Hsnap⟩
  isplitl [Hsnap]; · irevert Hsnap; dsimp only [ShrLoanPinEntry.valLlbc]; iintro Hsnap; iexact Hsnap
  rw [shrValPlace_refShr env.hκ.toInstCtx hpr hgp γt 1 p (.borrowShr (L ℓ₀)),
      ownValPlace_refShr env.hκ.toInstCtx hpr hgp γt p (v := .borrowShr (L ℓ₀)) (by simp)
        (by simp [LLBCVal.hasOuterLoan])]
  iexact Hshr

/-- Unwrap an unpinned `.loanShr ℓ v_snap` (`S.get? (L ℓ) = none`) back to `v_snap`. -/
theorem OwnValLoanFrac_endShrLoan_unpinned (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (ℓ : LLBC.Loan) (v_snap : SymVal)
    (τ : SymTy) (v_llbc : LLBCVal) (hunpinned : S.get? (L ℓ) = none) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.loanShr ℓ v_snap) τ v_llbc ⊢@{IProp GF}
      ∃ u_snap : LLBCVal,
        ⌜v_llbc = .loanShr (L ℓ) u_snap⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F.atInner v_snap τ u_snap :=
  (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ v_snap τ v_llbc hunpinned).1

end SharedLoanLifecycle

/-! ## Section 3: Symbolic Coarsening, `.symB` Expansion, `InterpAbsEntry`, & Projector Splitting -/

section SymbolicCoarseningAndExpansion

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Symbolic coarsening (`valToSym` at value level): converts `OwnValLoanFrac` into `.sym σ τ_b`
    in `Γ.insert σ H_τ a` whenever `hrel` extracts `H_τ.ownRel γt a v_llbc`. -/
theorem OwnValLoanFrac_valToSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (v : SymVal) (σ : SymId) (τ_b τ : SymTy)
    (v_llbc : LLBCVal) {H_τ : HiTyRel T GF Eff pc} (a : H_τ.HiTy)
    (hres : env.resolve? τ = some H_τ)
    (hrel : OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF} H_τ.ownRel γt a v_llbc) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L (Γ.insert σ H_τ a) Γ_symB S γt F' (.sym σ τ_b) τ v_llbc :=
  hrel.trans (OwnValLoanFrac_sym_iff env L (Γ.insert σ H_τ a) Γ_symB S γt F' σ τ_b τ v_llbc a
    hres (SymValTypedEnv.binds_insert_self Γ σ H_τ a)).2

/-- Placed symbolic coarsening (`valToSym`): converts `OwnValPlace` into `.sym σ τ_b`. -/
theorem OwnValPlace_valToSym (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (p : MrPlace) (v : SymVal) (σ : SymId)
    (τ_b τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal)
    {H_τ : HiTyRel T GF Eff pc} (a : H_τ.HiTy) (hres : env.resolve? τ = some H_τ)
    (hrel : OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF} H_τ.ownRel γt a v_llbc) :
    OwnValPlace env L Γ Γ_symB S γt F p v τ polyTy v_llbc ⊢@{IProp GF}
      OwnValPlace env L (Γ.insert σ H_τ a) Γ_symB S γt F' p (.sym σ τ_b) τ polyTy v_llbc := by
  unfold OwnValPlace
  exact BI.sep_mono (OwnValLoanFrac_valToSym env L Γ Γ_symB S γt F F' v σ τ_b τ v_llbc a hres hrel) .rfl

/-- Placed borrow-bearing symbolic coarsening (`valToSymB`): lifts `OwnValLoanFrac_valToSymB`
    to `OwnValPlace`, preserving the underlying `ownValPlace` resource unchanged. -/
theorem OwnValPlace_valToSymB (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (p : MrPlace) (v : SymVal) (σ : SymId)
    (τ_b τ : SymTy) (polyTy : PolyTyId) (v_llbc : LLBCVal)
    (hnoSymB : v.hasNoSymB = true) (hnoLoans : v.hasLoans = false) (hcanMove : v.canMove = true) :
    OwnValPlace env L Γ Γ_symB S γt F p v τ polyTy v_llbc ⊢@{IProp GF}
      OwnValPlace env L Γ (Γ_symB.insert σ ⟨v, τ, F, hnoSymB, hnoLoans, hcanMove, .none⟩) S γt F'
        p (.symB σ τ_b) τ polyTy v_llbc := by
  unfold OwnValPlace
  exact BI.sep_mono (OwnValLoanFrac_valToSymB env L Γ Γ_symB S γt F F' v σ τ_b τ v_llbc
    hnoSymB hnoLoans hcanMove) .rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_hasNoSymB_list_mem {fs : List SymVal}
    (h : (!(fs.attach.any fun ⟨f, _⟩ => !f.hasNoSymB)) = true) :
    ∀ f ∈ fs, f.hasNoSymB = true := by
  intro f hf
  rw [Bool.not_eq_true', List.any_eq_false] at h
  have hmem := h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩)
  simpa using hmem

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_hasLoans_false_list_mem {fs : List SymVal}
    (h : (fs.attach.any fun ⟨f, _⟩ => f.hasLoans) = false) :
    ∀ f ∈ fs, f.hasLoans = false := by
  intro f hf
  rw [List.any_eq_false] at h
  exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_canMove_list_mem {fs : List SymVal}
    (h : (fs.attach.all fun ⟨f, _⟩ => f.canMove) = true) :
    ∀ f ∈ fs, f.canMove = true := by
  intro f hf
  exact List.all_eq_true.mp h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩)

/-- `Type 0`-safe wrapper for extracting `∃ a : H_τ.HiTy, H_τ.ownRel γt a v` at resolved `ty`. -/
noncomputable def ovsResolveOwnRel (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId)
    (ty : SymTy) (v : LLBCVal) : IProp GF :=
  match env.resolve? ty with
  | some H_τ => iprop(∃ a : H_τ.HiTy, H_τ.ownRel γt a v)
  | none => iprop(⌜False⌝)

theorem ovsResolveOwnRel_elim {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    {ty : SymTy} {v : LLBCVal} {H_τ : HiTyRel T GF Eff pc} (hres : env.resolve? ty = some H_τ) :
    ovsResolveOwnRel env γt ty v ⊢@{IProp GF} ∃ a : H_τ.HiTy, H_τ.ownRel γt a v := by
  unfold ovsResolveOwnRel; rw [hres]

theorem ovsResolveOwnRel_none_false {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    {ty : SymTy} {v : LLBCVal} (hres : env.resolve? ty = none) :
    ovsResolveOwnRel env γt ty v ⊢@{IProp GF} ⌜False⌝ := by
  unfold ovsResolveOwnRel; rw [hres]

theorem ovs_mkSym_containsSym_false {σ' σ : SymId} {ty : SymTy} (hne : σ ≠ σ') :
    (SymVal.mkSym σ ty).containsSym σ' = false := by
  unfold SymVal.mkSym
  split <;> simp [SymVal.containsSym, beq_false_of_ne hne.symm]

theorem ovs_mkSym_containsSymB_false {σ' σ : SymId} {ty : SymTy} (hne : σ ≠ σ') :
    (SymVal.mkSym σ ty).containsSymB σ' = false := by
  unfold SymVal.mkSym
  split <;> simp [SymVal.containsSymB, beq_false_of_ne hne.symm]

theorem ovs_mkSym_containsSym_fresh_list {σ' : SymId} {σs : List SymId} {tys : List SymTy}
    (hnot : σ' ∉ σs) :
    ∀ g ∈ (σs.zip tys).map (fun (σ, ty) => SymVal.mkSym σ ty), g.containsSym σ' = false := by
  intro g hg
  simp only [List.mem_map, Prod.exists] at hg
  rcases hg with ⟨σ, ty, hmem, rfl⟩
  have hm := List.of_mem_zip hmem
  exact ovs_mkSym_containsSym_false (fun heq => hnot (heq ▸ hm.1))

theorem ovs_mkSym_containsSymB_fresh_list {σ' : SymId} {σs : List SymId} {tys : List SymTy}
    (hnot : σ' ∉ σs) :
    ∀ g ∈ (σs.zip tys).map (fun (σ, ty) => SymVal.mkSym σ ty), g.containsSymB σ' = false := by
  intro g hg
  simp only [List.mem_map, Prod.exists] at hg
  rcases hg with ⟨σ, ty, hmem, rfl⟩
  have hm := List.of_mem_zip hmem
  exact ovs_mkSym_containsSymB_false (fun heq => hnot (heq ▸ hm.1))

theorem ovs_mkSym_containsSymB_mem {σ' : SymId} {σs : List SymId} {tys : List SymTy}
    {g : SymVal} (hg : g ∈ (σs.zip tys).map (fun (σ, ty) => SymVal.mkSym σ ty))
    (hs : g.containsSymB σ' = true) : σ' ∈ σs := by
  simp only [List.mem_map, Prod.exists] at hg
  rcases hg with ⟨σ, ty, hmem, rfl⟩
  unfold SymVal.mkSym at hs
  split at hs <;> simp [SymVal.containsSymB] at hs
  subst hs
  exact (List.of_mem_zip hmem).1

theorem ovs_containsSymB_false_of_hasNoSymB :
    ∀ (v : SymVal) (_ : v.hasNoSymB = true) (σ : SymId), v.containsSymB σ = false
  | .symB _ _, h, _ => by simp [SymVal.hasNoSymB] at h
  | .borrowMut _ inner, h, σ => by
    simpa [SymVal.containsSymB] using
      ovs_containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .loanShr _ inner, h, σ => by
    simpa [SymVal.containsSymB] using
      ovs_containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .box inner, h, σ => by
    simpa [SymVal.containsSymB] using
      ovs_containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .tuple fs, h, σ | .variant _ _ _ fs, h, σ | .array _ fs, h, σ | .slice _ fs, h, σ => by
    have hmem := ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h)
    rw [SymVal.containsSymB, List.any_eq_false]
    intro ⟨f, hf⟩ _
    dsimp only
    rw [ovs_containsSymB_false_of_hasNoSymB f (hmem f hf) σ]; decide
  | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _
  | .boxDerefPtr _ _, _, _ | .bot _, _, _ | .loanMut _ _, _, _
  | .borrowShr _ _, _, _ | .borrowRes _ _, _, _ | .borrowFake _, _, _
  | .sym _ _, _, _ | .ignored _, _, _ => by simp [SymVal.containsSymB]
termination_by v => sizeOf v

theorem ovs_mkSymList_frac_irrel (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F₁ F₂ : BorShrFracMap) :
    ∀ (σs : List SymId) (k : Nat) (tys : List SymTy) (vs : List LLBCVal),
      OwnValLoanFracList env L Γ Γ_symB S γt F₁ k
        ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys vs ⊣⊢@{IProp GF}
      OwnValLoanFracList env L Γ Γ_symB S γt F₂ k
        ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys vs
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
        have hih := ovs_mkSymList_frac_irrel env L Γ Γ_symB S γt F₁ F₂ σs (k + 1) tys vs
        have hhd : OwnValLoanFrac env L Γ Γ_symB S γt (F₁.atIdx k) (SymVal.mkSym σ ty) ty v ⊣⊢@{IProp GF}
            OwnValLoanFrac env L Γ Γ_symB S γt (F₂.atIdx k) (SymVal.mkSym σ ty) ty v := by
          rw [SymVal.mkSym]
          split <;> unfold OwnValLoanFrac <;>
            rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def] <;> exact .rfl
        refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F₁ k
          (SymVal.mkSym σ ty) ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty) ty tys v vs).trans ?_
        refine BI.BiEntails.trans ⟨BI.sep_mono hhd.1 hih.1, BI.sep_mono hhd.2 hih.2⟩ ?_
        exact (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F₂ k
          (SymVal.mkSym σ ty) ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty) ty tys v vs).symm

private theorem ovs_ownSymBInner_stripPatterns (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (snap : SymBInnerSnap) (v_sym : SymVal) :
    ∀ τ : SymTy, OwnSymBInner env L Γ Γ_symB S γt snap v_sym τ ⊣⊢@{IProp GF}
      OwnSymBInner env L Γ Γ_symB S γt snap v_sym (ovsStripPatternsCore τ)
  | .pattern base pat =>
    (OwnSymBInner_pattern_iff env L Γ Γ_symB S γt snap v_sym base pat).trans
      (ovs_ownSymBInner_stripPatterns env L Γ Γ_symB S γt snap v_sym base)
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => .rfl

private theorem ovs_ownSymBInnerList_none_emp (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) :
    ∀ (fs : List SymVal) (tys : List SymTy),
      fs.length = tys.length →
      iprop(emp) ⊢@{IProp GF} OwnSymBInnerList env L Γ Γ_symB S γt (List.replicate fs.length .none) fs tys
  | [], [], _ => (OwnSymBInnerList_nil_iff env L Γ Γ_symB S γt).mpr
  | f :: fs, ty :: tys, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.length_cons, List.replicate_succ]
    refine BI.entails_trans ?_ (OwnSymBInnerList_cons_iff env L Γ Γ_symB S γt .none _ f fs ty tys).mpr
    iintro _
    isplitr
    · iapply (OwnSymBInner_none_iff env L Γ Γ_symB S γt f ty).mpr; itrivial
    · iapply (ovs_ownSymBInnerList_none_emp env L Γ Γ_symB S γt fs tys hlen); itrivial
  | [], _ :: _, hlen | _ :: _, [], hlen => by simp at hlen

private theorem ovs_inner_containsPlainSym_fields_false {σ : SymId} {ss : List SymBInnerSnap}
    (h : (SymBInnerSnap.fields ss).containsPlainSym σ = false) :
    ∀ s ∈ ss, s.containsPlainSym σ = false := by
  rw [SymBInnerSnap.containsPlainSym.eq_def] at h
  simp only [List.any_eq_false, List.mem_attach, true_implies] at h
  intro s hs; exact Bool.eq_false_iff.mpr (h ⟨s, hs⟩)

theorem ovs_insertMkSymList (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (P : SymId → Prop)
    (hFreshB : ∀ s, P s → Γ_symB.get? s = none) :
    ∀ (k : Nat) (σs : List SymId) (tys : List SymTy) (fs : List SymVal)
      (snaps : List SymBInnerSnap) (vs : List LLBCVal),
      σs.Nodup →
      (∀ σ ∈ σs, P σ) →
      σs.length = tys.length →
      fs.length = tys.length →
      snaps.length = tys.length →
      vs.length = fs.length →
      (∀ f ∈ fs, f.hasNoSymB = true ∧ f.hasLoans = false ∧ f.canMove = true) →
      (∀ f ∈ fs, ∀ s, P s → f.containsSym s = false) →
      (∀ sn ∈ snaps, ∀ s, P s → sn.containsPlainSym s = false) →
      (∀ (i : Nat) (ty : SymTy) (sn : SymBInnerSnap),
        tys[i]? = some ty → snaps[i]? = some sn → ty.hasBorrows = false → sn = .none) →
      (∀ f ty F_f v, f ∈ fs → ty.hasBorrows = false →
        ownValLoanFracCore env L Γ Γ_symB S γt false F_f f ty v ⊢@{IProp GF} ovsResolveOwnRel env γt ty v) →
      ownValLoanFracListCore env L Γ Γ_symB S γt false F k fs tys vs ∗
        OwnSymBInnerList env L Γ Γ_symB S γt snaps fs tys ⊢@{IProp GF}
        ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
          ⌜(∀ σ', ¬ P σ' → Γ'.get? σ' = Γ.get? σ' ∧ Γ_symB'.get? σ' = Γ_symB.get? σ') ∧
           (∀ σ', σ' ∉ σs → Γ'.get? σ' = Γ.get? σ' ∧ Γ_symB'.get? σ' = Γ_symB.get? σ') ∧
           (∀ σ' e', σ' ∈ σs → Γ_symB'.get? σ' = some e' →
             (∀ s, P s → e'.valSym.containsSym s = false ∧ e'.inner.containsPlainSym s = false) ∧
             e'.valSym.hasNoSymB = true) ∧
           (∀ i σᵢ tyᵢ fᵢ snᵢ,
             σs[i]? = some σᵢ → tys[i]? = some tyᵢ → fs[i]? = some fᵢ → snaps[i]? = some snᵢ →
             (tyᵢ.hasBorrows = true →
               ∃ eᵢ, Γ_symB'.get? σᵢ = some eᵢ ∧
                 eᵢ.valSym = fᵢ ∧
                 eᵢ.origTy = tyᵢ ∧
                 eᵢ.fracMap = F.atIdx (k + i) ∧
                 eᵢ.inner = snᵢ) ∧
             (tyᵢ.hasBorrows = false →
               Γ_symB'.get? σᵢ = none))⌝ ∗
          OwnValLoanFracList env L Γ' Γ_symB' S γt F k
            ((σs.zip tys).map fun (σ', ty) => SymVal.mkSym σ' ty) tys vs
  | k, [], [], [], [], [], _, _, _, _, _, _, _, _, _, _, _ => by
    iintro ⟨_, _⟩
    iexists Γ, Γ_symB
    isplitr
    · ipureintro; exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
        (fun _ _ h => False.elim (by cases h)), (fun _ _ _ _ _ hs => False.elim (by simp at hs))⟩
    · simp only [List.zip_nil_left, List.map_nil]
      iapply (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F k).mpr; itrivial
  | k, σ :: σs, ty :: tys, f :: fs, sn :: snaps, v :: vs,
      hnd, hP, hlen1, hlen2, hlenS, hlen3, hwf, hfr, hfrS, hplS, hex => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen1 hlen2 hlenS hlen3
    simp only [List.nodup_cons] at hnd
    have ⟨hnoSymB, hnoLoans, hcanMove⟩ := hwf f (.head _)
    iintro ⟨Hlist, Hin_list⟩
    rw [ownValLoanFracListCore.eq_def]
    icases Hlist with ⟨Hhd, Htl⟩
    icases (OwnSymBInnerList_cons_iff env L Γ Γ_symB S γt sn snaps f fs ty tys).mp $$ Hin_list with
      ⟨Hin_hd, Hin_tl⟩
    have htl_rec := ovs_insertMkSymList env L Γ Γ_symB S γt F P hFreshB (k + 1) σs tys fs snaps vs
      hnd.2 (fun s hs => hP s (.tail _ hs)) hlen1 hlen2 hlenS hlen3
      (fun g hg => hwf g (.tail _ hg))
      (fun g hg => hfr g (.tail _ hg))
      (fun s hs => hfrS s (.tail _ hs))
      (fun i ty' sn' ht hs hb => hplS (i + 1) ty' sn' ht hs hb)
      (fun g ty' F_g v' hg => hex g ty' F_g v' (.tail _ hg))
    icases htl_rec $$ [Htl Hin_tl] with ⟨%Γ₁, %Γ_symB₁, %⟨hpres₁, hpres_ns₁, hsymB_fr₁, hbind_rest⟩, Htl₁⟩
    · iframe Htl Hin_tl
    cases hb : ty.hasBorrows with
    | true =>
      let e_new : SymBValEntry := ⟨f, ty, F.atIdx k, hnoSymB, hnoLoans, hcanMove, sn⟩
      let Γ_symB₂ := Γ_symB₁.insert σ e_new
      iexists Γ₁, Γ_symB₂
      isplitr
      · ipureintro
        refine ⟨fun σ' hnot => ?_, fun σ' hnot => ?_, fun σ' e' hmem hg' => ?_,
          fun i σᵢ tyᵢ fᵢ snᵢ hs ht hf hsn => ?_⟩
        · have hne : σ' ≠ σ := fun heq => hnot (heq ▸ hP σ (.head _))
          exact ⟨(hpres₁ σ' hnot).1, (SymBValEnv.get?_insert_ne Γ_symB₁ hne e_new).trans (hpres₁ σ' hnot).2⟩
        · have hne : σ' ≠ σ := fun heq => hnot (heq ▸ .head _)
          have hnot' : σ' ∉ σs := fun hm => hnot (.tail _ hm)
          exact ⟨(hpres_ns₁ σ' hnot').1, (SymBValEnv.get?_insert_ne Γ_symB₁ hne e_new).trans (hpres_ns₁ σ' hnot').2⟩
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · rw [SymBValEnv.get?_insert_self] at hg'; cases hg'
            exact ⟨fun s hps => ⟨hfr f (.head _) s hps, hfrS sn (.head _) s hps⟩, hnoSymB⟩
          · have hne : σ' ≠ σ := fun heq => hnd.1 (heq ▸ hmem')
            rw [SymBValEnv.get?_insert_ne Γ_symB₁ hne e_new] at hg'
            exact hsymB_fr₁ σ' e' hmem' hg'
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hs ht hf hsn
            subst hs ht hf hsn
            refine ⟨fun _ => ⟨e_new, SymBValEnv.get?_insert_self Γ_symB₁ σ e_new, rfl, rfl,
              rfl, rfl⟩, (fun hbf => by rw [hb] at hbf; cases hbf)⟩
          | succ j =>
            simp only [List.getElem?_cons_succ] at hs ht hf hsn
            have ihj := hbind_rest j σᵢ tyᵢ fᵢ snᵢ hs ht hf hsn
            have hne : σᵢ ≠ σ := fun heq => hnd.1 (heq ▸ List.mem_of_getElem? hs)
            refine ⟨fun hbt => ?_, fun hbf =>
              (SymBValEnv.get?_insert_ne Γ_symB₁ hne e_new).trans (ihj.2 hbf)⟩
            obtain ⟨eⱼ, hgⱼ, hvⱼ, hoⱼ, hfⱼ, hiⱼ⟩ := ihj.1 hbt
            exact ⟨eⱼ, (SymBValEnv.get?_insert_ne Γ_symB₁ hne e_new).trans hgⱼ, hvⱼ, hoⱼ,
              hfⱼ.trans (congrArg F.atIdx (by omega)), hiⱼ⟩
      · simp only [List.zip_cons_cons, List.map_cons]
        iapply (OwnValLoanFracList_cons_iff env L Γ₁ Γ_symB₂ S γt F k
          (SymVal.mkSym σ ty) ((σs.zip tys).map fun p => SymVal.mkSym p.1 p.2) ty tys v vs).mpr
        isplitl [Hhd Hin_hd]
        · rw [SymVal.mkSym, hb]; simp only [↓reduceIte]
          iapply (OwnValLoanFrac_symB_of_get?_iff env L Γ₁ Γ_symB₂ S γt (F.atIdx k) σ ty ty v
            (SymBValEnv.get?_insert_self Γ_symB₁ σ e_new)).mpr
          dsimp only [e_new]
          isplitl [Hhd]
          · have hhd_congr : ownValLoanFracCore env L Γ Γ_symB S γt false (F.atIdx k) f ty v ⊢@{IProp GF}
                ownValLoanFracCore env L Γ₁ Γ_symB₂ S γt false (F.atIdx k) f ty v :=
              (ownValLoanFracCore_congr_ctx env γt false (fun _ _ => rfl)
                (fun σ' hσ' =>
                  have hnot : ¬ P σ' := fun hp => by rw [hfr f (.head _) σ' hp] at hσ'; cases hσ'
                  (hpres₁ σ' hnot).1.symm)
                (fun σ' hσ' => by
                  rw [ovs_containsSymB_false_of_hasNoSymB f hnoSymB σ'] at hσ'; cases hσ')
                (fun σ' _ hσ' => by
                  rw [ovs_containsSymB_false_of_hasNoSymB f hnoSymB σ'] at hσ'; cases hσ')
                (fun _ _ => rfl) (fun _ _ => rfl)).1
            iapply hhd_congr; iexact Hhd
          · have hin_congr : OwnSymBInner env L Γ Γ_symB S γt sn f ty ⊢@{IProp GF}
                OwnSymBInner env L Γ₁ Γ_symB₂ S γt sn f ty :=
              (OwnSymBInner_congr_ctx env γt sn f ty (fun _ _ => rfl)
                (fun σ' hσ' =>
                  have hnot : ¬ P σ' := fun hp => by rw [hfrS sn (.head _) σ' hp] at hσ'; cases hσ'
                  (hpres₁ σ' hnot).1.symm)
                (fun _ _ => rfl)).1
            iapply hin_congr; iexact Hin_hd
        · have htl_congr : OwnValLoanFracList env L Γ₁ Γ_symB₁ S γt F (k + 1)
              ((σs.zip tys).map fun p => SymVal.mkSym p.1 p.2) tys vs ⊢@{IProp GF}
              OwnValLoanFracList env L Γ₁ Γ_symB₂ S γt F (k + 1)
                ((σs.zip tys).map fun p => SymVal.mkSym p.1 p.2) tys vs :=
            (OwnValLoanFracList_congr_ctx env γt (L₁ := L) (L₂ := L) (Γ₁ := Γ₁) (Γ₂ := Γ₁)
              (Γ_symB₁ := Γ_symB₁) (Γ_symB₂ := Γ_symB₂) (S₁ := S) (S₂ := S) (F₁ := F) (F₂ := F)
              (k + 1) ((σs.zip tys).map fun p => SymVal.mkSym p.1 p.2) tys vs
              (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
              (fun g hg σ' hσ' =>
                have hne : σ' ≠ σ := fun heq => by
                  subst heq; rw [ovs_mkSym_containsSymB_fresh_list hnd.1 g hg] at hσ'; cases hσ'
                (SymBValEnv.get?_insert_ne Γ_symB₁ hne e_new).symm)
              (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
              (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1
          iapply htl_congr; iexact Htl₁
    | false =>
      icases hex f ty (F.atIdx k) v (.head _) hb $$ Hhd with Hres
      cases hres : env.resolve? ty with
      | none =>
        iexfalso
        iapply (ovsResolveOwnRel_none_false hres)
        iexact Hres
      | some H_τ =>
        icases (ovsResolveOwnRel_elim hres) $$ Hres with ⟨%a, Hown⟩
        let Γ₂ := Γ₁.insert σ H_τ a
        iexists Γ₂, Γ_symB₁
        isplitr
        · ipureintro
          refine ⟨fun σ' hnot => ?_, fun σ' hnot => ?_, fun σ' e' hmem hg' => ?_,
            fun i σᵢ tyᵢ fᵢ snᵢ hs ht hf hsn => ?_⟩
          · have hne : σ' ≠ σ := fun heq => hnot (heq ▸ hP σ (.head _))
            exact ⟨(SymValTypedEnv.get?_insert_ne Γ₁ hne H_τ a).trans (hpres₁ σ' hnot).1,
              (hpres₁ σ' hnot).2⟩
          · have hne : σ' ≠ σ := fun heq => hnot (heq ▸ .head _)
            have hnot' : σ' ∉ σs := fun hm => hnot (.tail _ hm)
            exact ⟨(SymValTypedEnv.get?_insert_ne Γ₁ hne H_τ a).trans (hpres_ns₁ σ' hnot').1,
              (hpres_ns₁ σ' hnot').2⟩
          · rcases List.mem_cons.mp hmem with hhead | hmem'
            · subst hhead
              rw [(hpres_ns₁ σ' hnd.1).2, hFreshB σ' (hP σ' (.head _))] at hg'; cases hg'
            · exact hsymB_fr₁ σ' e' hmem' hg'
          · cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hs ht hf hsn
              subst hs ht hf hsn
              refine ⟨(fun hbt => by rw [hb] at hbt; exact Bool.noConfusion hbt), fun _ => ?_⟩
              exact (hpres_ns₁ σ hnd.1).2.trans (hFreshB σ (hP σ (.head _)))
            | succ j =>
              simp only [List.getElem?_cons_succ] at hs ht hf hsn
              have ihj := hbind_rest j σᵢ tyᵢ fᵢ snᵢ hs ht hf hsn
              refine ⟨fun hbt => ?_, fun hbf => ihj.2 hbf⟩
              obtain ⟨eⱼ, hgⱼ, hvⱼ, hoⱼ, hfⱼ, hiⱼ⟩ := ihj.1 hbt
              exact ⟨eⱼ, hgⱼ, hvⱼ, hoⱼ, hfⱼ.trans (congrArg F.atIdx (by omega)), hiⱼ⟩
        · simp only [List.zip_cons_cons, List.map_cons]
          iapply (OwnValLoanFracList_cons_iff env L Γ₂ Γ_symB₁ S γt F k
            (SymVal.mkSym σ ty) ((σs.zip tys).map fun p => SymVal.mkSym p.1 p.2) ty tys v vs).mpr
          isplitl [Hown]
          · rw [SymVal.mkSym, hb]; simp only [Bool.false_eq_true, ↓reduceIte]
            iapply (OwnValLoanFrac_sym_iff env L Γ₂ Γ_symB₁ S γt (F.atIdx k) σ ty ty v a hres
              (SymValTypedEnv.binds_insert_self Γ₁ σ H_τ a)).mpr
            iexact Hown
          · have htl_congr : OwnValLoanFracList env L Γ₁ Γ_symB₁ S γt F (k + 1)
                ((σs.zip tys).map fun p => SymVal.mkSym p.1 p.2) tys vs ⊢@{IProp GF}
                OwnValLoanFracList env L Γ₂ Γ_symB₁ S γt F (k + 1)
                  ((σs.zip tys).map fun p => SymVal.mkSym p.1 p.2) tys vs :=
              (OwnValLoanFracList_congr_ctx env γt (L₁ := L) (L₂ := L) (Γ₁ := Γ₁) (Γ₂ := Γ₂)
                (Γ_symB₁ := Γ_symB₁) (Γ_symB₂ := Γ_symB₁) (S₁ := S) (S₂ := S) (F₁ := F) (F₂ := F)
                (k + 1) ((σs.zip tys).map fun p => SymVal.mkSym p.1 p.2) tys vs
                (fun _ _ _ _ => rfl)
                (fun g hg σ' hσ' =>
                  have hne : σ' ≠ σ := fun heq => by
                    subst heq; rw [ovs_mkSym_containsSym_fresh_list hnd.1 g hg] at hσ'; cases hσ'
                  (SymValTypedEnv.get?_insert_ne Γ₁ hne H_τ a).symm)
                (fun _ _ _ _ => rfl)
                (fun g hg σ' e' hs' hg' => ⟨fun _ _ => rfl, fun s hs_e => by
                  have hmem_σ' : σ' ∈ σs := ovs_mkSym_containsSymB_mem hg hs'
                  have hne : s ≠ σ := fun heq => by
                    rw [heq] at hs_e
                    have hfr_pair := (hsymB_fr₁ σ' e' hmem_σ' hg').1 σ (hP σ (.head _))
                    rcases hs_e with h1 | h2
                    · rw [hfr_pair.1] at h1; cases h1
                    · rw [hfr_pair.2] at h2; cases h2
                  exact (SymValTypedEnv.get?_insert_ne Γ₁ hne H_τ a).symm, fun _ _ => rfl⟩)
                (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)).1
            iapply htl_congr; iexact Htl₁

/-- Expand `.symB σ (.tuple elemTys)` (`expandSymBTuple`) into `.tuple (mkSym σᵢ tyᵢ)` over
    extended `(Γ', Γ_symB')` preserving all IDs outside `σs` and propagating `e.inner.fieldAt i`. -/
theorem OwnValLoanFrac_expandSymBTuple (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (σ : SymId) (elemTys : List SymTy)
    (σs : List SymId) (v_llbc : LLBCVal) {e : SymBValEntry} {fs : List SymVal}
    (hget : Γ_symB.get? σ = some e) (he : e.valSym = .tuple fs)
    (hs_ok : e.inner = .none ∨
      ∃ ss, e.inner = .fields ss ∧ ss.length = fs.length ∧ ovsStripPatternsCore e.origTy = .tuple elemTys)
    (hnd : σs.Nodup) (hlen : σs.length = elemTys.length)
    (hFreshB : ∀ s ∈ σs, Γ_symB.get? s = none)
    (hfr : ∀ f ∈ fs, ∀ s ∈ σs, f.containsSym s = false)
    (hfr_in : ∀ s ∈ σs, e.inner.containsPlainSym s = false)
    (hplain_in : ∀ i tyᵢ, elemTys[i]? = some tyᵢ → tyᵢ.hasBorrows = false → e.inner.fieldAt i = .none)
    (hex : ∀ f ty F_f v, f ∈ fs → ty.hasBorrows = false →
      ownValLoanFracCore env L Γ Γ_symB S γt false F_f f ty v ⊢@{IProp GF} ovsResolveOwnRel env γt ty v) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ (.tuple elemTys)) (.tuple elemTys) v_llbc ⊢@{IProp GF}
      ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
        ⌜(∀ σ', σ' ∉ σs → Γ'.get? σ' = Γ.get? σ' ∧ Γ_symB'.get? σ' = Γ_symB.get? σ') ∧
          (∀ i σᵢ tyᵢ fᵢ,
            σs[i]? = some σᵢ → elemTys[i]? = some tyᵢ → fs[i]? = some fᵢ →
            (tyᵢ.hasBorrows = true →
              ∃ eᵢ, Γ_symB'.get? σᵢ = some eᵢ ∧
                eᵢ.valSym = fᵢ ∧
                eᵢ.origTy = tyᵢ ∧
                eᵢ.fracMap = e.fracMap.atIdx i ∧
                eᵢ.inner = e.inner.fieldAt i) ∧
            (tyᵢ.hasBorrows = false →
              Γ_symB'.get? σᵢ = none))⌝ ∗
        OwnValLoanFrac env L Γ' Γ_symB' S γt F'
          (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) (.tuple elemTys) v_llbc := by
  refine (OwnValLoanFrac_symB_of_get?_iff env L Γ Γ_symB S γt F σ (.tuple elemTys) (.tuple elemTys) v_llbc hget).1.trans ?_
  rw [he]
  cases v_llbc with
  | tuple vs =>
    iintro ⟨Hfrac, Hinner⟩
    irevert Hfrac; rw [ownValLoanFracCore.eq_def]; dsimp only
    by_cases hlen_ok : (fs.length == elemTys.length && vs.length == fs.length) = true
    · simp only [hlen_ok, ↓reduceIte]; iintro Hlist
      have ⟨hl1, hl2⟩ : fs.length = elemTys.length ∧ vs.length = fs.length := by
        simpa [Bool.and_eq_true, beq_iff_eq] using hlen_ok
      have hwf : ∀ f ∈ fs, f.hasNoSymB = true ∧ f.hasLoans = false ∧ f.canMove = true := by
        have h1 := e.noSymB; have h2 := e.noLoans; have h3 := e.canMove
        rw [he] at h1 h2 h3
        intro f hf
        exact ⟨ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h1) f hf,
          ovs_hasLoans_false_list_mem (by simpa [SymVal.hasLoans] using h2) f hf,
          ovs_canMove_list_mem (by simpa [SymVal.canMove] using h3) f hf⟩
      rcases hs_ok with hnone | ⟨ss, hfields, hss_len, horig⟩
      · have hrec := ovs_insertMkSymList env L Γ Γ_symB S γt e.fracMap (fun s => s ∈ σs) hFreshB 0 σs
          elemTys fs (List.replicate fs.length .none) vs hnd (fun _ hm => hm) hlen hl1 (by simp [hl1]) hl2
          hwf hfr (fun s hs sig _ => by cases List.mem_replicate.mp hs |>.2; simp)
          (fun i ty sn ht hsn hb => by simp only [List.getElem?_replicate] at hsn; split at hsn <;> cases hsn; rfl) hex
        icases hrec $$ [Hlist] with ⟨%Γ', %Γ_symB', %⟨_, hpres_ns, _, hbind⟩, Hlist'⟩
        · isplitl [Hlist]; · iexact Hlist
          iapply (ovs_ownSymBInnerList_none_emp env L Γ Γ_symB S γt fs elemTys hl1); itrivial
        iexists Γ', Γ_symB'
        isplitr
        · ipureintro; refine ⟨hpres_ns, fun i σᵢ tyᵢ fᵢ hs ht hf => ?_⟩
          have hlt : i < fs.length := (List.getElem?_eq_some_iff.mp hf).1
          have hsn_some : (List.replicate fs.length SymBInnerSnap.none)[i]? = some (e.inner.fieldAt i) := by
            rw [hnone, SymBInnerSnap.fieldAt_none]; simp [hlt]
          simpa using hbind i σᵢ tyᵢ fᵢ (e.inner.fieldAt i) hs ht hf hsn_some
        iapply (OwnValLoanFrac_tuple_iff env L Γ' Γ_symB' S γt F'
          ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty) elemTys vs).mpr
        isplitr; · ipureintro; simp [hl2, hl1, hlen]
        iapply (ovs_mkSymList_frac_irrel env L Γ' Γ_symB' S γt e.fracMap F' σs 0 elemTys vs).mp
        iexact Hlist'
      · irevert Hinner
        rw [hfields, ← he]
        iintro Hinner
        ihave Hinner' := (ovs_ownSymBInner_stripPatterns env L Γ Γ_symB S γt (.fields ss) e.valSym e.origTy).1 $$ Hinner
        irevert Hinner'; rw [he, horig]; iintro Hinner'
        icases (OwnSymBInner_fields_tuple_iff env L Γ Γ_symB S γt ss fs elemTys).mp $$ Hinner' with
          ⟨_, Hin_list⟩
        have hfr_ss : ∀ sn ∈ ss, ∀ s, s ∈ σs → sn.containsPlainSym s = false := by
          intro sn hsn s hs
          exact ovs_inner_containsPlainSym_fields_false (hfields ▸ hfr_in s hs) sn hsn
        have hpl_ss : ∀ (i : Nat) (ty : SymTy) (sn : SymBInnerSnap), elemTys[i]? = some ty → ss[i]? = some sn → ty.hasBorrows = false → sn = .none := by
          intro i ty sn ht hsn hb
          have hfi : e.inner.fieldAt i = sn := by rw [hfields, SymBInnerSnap.fieldAt_fields, hsn]; rfl
          exact hfi.symm.trans (hplain_in i ty ht hb)
        have hrec := ovs_insertMkSymList env L Γ Γ_symB S γt e.fracMap (fun s => s ∈ σs) hFreshB 0 σs
          elemTys fs ss vs hnd (fun _ hm => hm) hlen hl1 (hss_len.trans hl1) hl2 hwf hfr hfr_ss hpl_ss hex
        icases hrec $$ [Hlist Hin_list] with ⟨%Γ', %Γ_symB', %⟨_, hpres_ns, _, hbind⟩, Hlist'⟩
        · iframe Hlist Hin_list
        iexists Γ', Γ_symB'
        isplitr
        · ipureintro; refine ⟨hpres_ns, fun i σᵢ tyᵢ fᵢ hs ht hf => ?_⟩
          have hlt : i < ss.length := hss_len ▸ (List.getElem?_eq_some_iff.mp hf).1
          have hsn_some : ss[i]? = some (e.inner.fieldAt i) := by
            rw [hfields, SymBInnerSnap.fieldAt_fields, List.getElem?_eq_getElem hlt]; rfl
          simpa [hfields] using hbind i σᵢ tyᵢ fᵢ (e.inner.fieldAt i) hs ht hf hsn_some
        iapply (OwnValLoanFrac_tuple_iff env L Γ' Γ_symB' S γt F'
          ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty) elemTys vs).mpr
        isplitr; · ipureintro; simp [hl2, hl1, hlen]
        iapply (ovs_mkSymList_frac_irrel env L Γ' Γ_symB' S γt e.fracMap F' σs 0 elemTys vs).mp
        iexact Hlist'
    · simp only [Bool.eq_false_iff.mpr hlen_ok, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
  | _ =>
    iintro ⟨Hfrac, _⟩
    irevert Hfrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

/-- Expand `.symB σ (.adt id rs ts cs trs)` (`expandSymBStruct` struct case) into
    `.tuple (mkSym σᵢ fieldTyᵢ)` over extended `(Γ', Γ_symB')` propagating `e.inner.fieldAt i`. -/
theorem OwnValLoanFrac_expandSymBStruct (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (σ : SymId)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int)
    (trs : List SymTraitRef) (fieldTys : List SymTy) (σs : List SymId) (v_llbc : LLBCVal)
    {e : SymBValEntry} {fs : List SymVal}
    (hstruct : structFieldSymTys? env.krate id rs ts cs trs = some fieldTys)
    (hget : Γ_symB.get? σ = some e) (he : e.valSym = .tuple fs)
    (hs_ok : e.inner = .none ∨
      ∃ ss id' rs' ts' cs' trs', e.inner = .fields ss ∧ ss.length = fs.length ∧
        ovsStripPatternsCore e.origTy = .adt id' rs' ts' cs' trs' ∧
        structFieldSymTys? env.krate id' rs' ts' cs' trs' = some fieldTys)
    (hnd : σs.Nodup) (hlen : σs.length = fieldTys.length)
    (hFreshB : ∀ s ∈ σs, Γ_symB.get? s = none)
    (hfr : ∀ f ∈ fs, ∀ s ∈ σs, f.containsSym s = false)
    (hfr_in : ∀ s ∈ σs, e.inner.containsPlainSym s = false)
    (hplain_in : ∀ i tyᵢ, fieldTys[i]? = some tyᵢ → tyᵢ.hasBorrows = false → e.inner.fieldAt i = .none)
    (hex : ∀ f ty F_f v, f ∈ fs → ty.hasBorrows = false →
      ownValLoanFracCore env L Γ Γ_symB S γt false F_f f ty v ⊢@{IProp GF} ovsResolveOwnRel env γt ty v) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ (.adt id rs ts cs trs)) (.adt id rs ts cs trs) v_llbc ⊢@{IProp GF}
      ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
        ⌜(∀ σ', σ' ∉ σs → Γ'.get? σ' = Γ.get? σ' ∧ Γ_symB'.get? σ' = Γ_symB.get? σ') ∧
          (∀ i σᵢ tyᵢ fᵢ,
            σs[i]? = some σᵢ → fieldTys[i]? = some tyᵢ → fs[i]? = some fᵢ →
            (tyᵢ.hasBorrows = true →
              ∃ eᵢ, Γ_symB'.get? σᵢ = some eᵢ ∧
                eᵢ.valSym = fᵢ ∧
                eᵢ.origTy = tyᵢ ∧
                eᵢ.fracMap = e.fracMap.atIdx i ∧
                eᵢ.inner = e.inner.fieldAt i) ∧
            (tyᵢ.hasBorrows = false →
              Γ_symB'.get? σᵢ = none))⌝ ∗
        OwnValLoanFrac env L Γ' Γ_symB' S γt F'
          (.tuple ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) (.adt id rs ts cs trs) v_llbc := by
  refine (OwnValLoanFrac_symB_of_get?_iff env L Γ Γ_symB S γt F σ
    (.adt id rs ts cs trs) (.adt id rs ts cs trs) v_llbc hget).1.trans ?_
  rw [he]
  cases v_llbc with
  | tuple vs =>
    iintro ⟨Hfrac, Hinner⟩
    irevert Hfrac; rw [ownValLoanFracCore.eq_def]; simp only [hstruct]
    by_cases hlen_ok : (fs.length == fieldTys.length && vs.length == fs.length) = true
    · simp only [hlen_ok, ↓reduceIte]; iintro Hlist
      have ⟨hl1, hl2⟩ : fs.length = fieldTys.length ∧ vs.length = fs.length := by
        simpa [Bool.and_eq_true, beq_iff_eq] using hlen_ok
      have hwf : ∀ f ∈ fs, f.hasNoSymB = true ∧ f.hasLoans = false ∧ f.canMove = true := by
        have h1 := e.noSymB; have h2 := e.noLoans; have h3 := e.canMove
        rw [he] at h1 h2 h3
        intro f hf
        exact ⟨ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h1) f hf,
          ovs_hasLoans_false_list_mem (by simpa [SymVal.hasLoans] using h2) f hf,
          ovs_canMove_list_mem (by simpa [SymVal.canMove] using h3) f hf⟩
      rcases hs_ok with hnone | ⟨ss, id', rs', ts', cs', trs', hfields, hss_len, horig, hstruct'⟩
      · have hrec := ovs_insertMkSymList env L Γ Γ_symB S γt e.fracMap (fun s => s ∈ σs) hFreshB 0 σs
          fieldTys fs (List.replicate fs.length .none) vs hnd (fun _ hm => hm) hlen hl1 (by simp [hl1]) hl2
          hwf hfr (fun s hs sig _ => by cases List.mem_replicate.mp hs |>.2; simp)
          (fun i ty sn ht hsn hb => by simp only [List.getElem?_replicate] at hsn; split at hsn <;> cases hsn; rfl) hex
        icases hrec $$ [Hlist] with ⟨%Γ', %Γ_symB', %⟨_, hpres_ns, _, hbind⟩, Hlist'⟩
        · isplitl [Hlist]; · iexact Hlist
          iapply (ovs_ownSymBInnerList_none_emp env L Γ Γ_symB S γt fs fieldTys hl1); itrivial
        iexists Γ', Γ_symB'
        isplitr
        · ipureintro; refine ⟨hpres_ns, fun i σᵢ tyᵢ fᵢ hs ht hf => ?_⟩
          have hlt : i < fs.length := (List.getElem?_eq_some_iff.mp hf).1
          have hsn_some : (List.replicate fs.length SymBInnerSnap.none)[i]? = some (e.inner.fieldAt i) := by
            rw [hnone, SymBInnerSnap.fieldAt_none]; simp [hlt]
          simpa using hbind i σᵢ tyᵢ fᵢ (e.inner.fieldAt i) hs ht hf hsn_some
        iapply (OwnValLoanFrac_struct_iff env L Γ' Γ_symB' S γt F'
          ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty) id rs ts cs trs vs hstruct).mpr
        isplitr; · ipureintro; simp [hl2, hl1, hlen]
        iapply (ovs_mkSymList_frac_irrel env L Γ' Γ_symB' S γt e.fracMap F' σs 0 fieldTys vs).mp
        iexact Hlist'
      · irevert Hinner
        rw [hfields, ← he]
        iintro Hinner
        ihave Hinner' := (ovs_ownSymBInner_stripPatterns env L Γ Γ_symB S γt (.fields ss) e.valSym e.origTy).1 $$ Hinner
        irevert Hinner'; rw [he, horig]; iintro Hinner'
        icases (OwnSymBInner_fields_struct_iff env L Γ Γ_symB S γt ss fs id' rs' ts' cs' trs' hstruct').mp $$ Hinner' with
          ⟨_, Hin_list⟩
        have hfr_ss : ∀ sn ∈ ss, ∀ s, s ∈ σs → sn.containsPlainSym s = false := by
          intro sn hsn s hs
          exact ovs_inner_containsPlainSym_fields_false (hfields ▸ hfr_in s hs) sn hsn
        have hpl_ss : ∀ (i : Nat) (ty : SymTy) (sn : SymBInnerSnap), fieldTys[i]? = some ty → ss[i]? = some sn → ty.hasBorrows = false → sn = .none := by
          intro i ty sn ht hsn hb
          have hfi : e.inner.fieldAt i = sn := by rw [hfields, SymBInnerSnap.fieldAt_fields, hsn]; rfl
          exact hfi.symm.trans (hplain_in i ty ht hb)
        have hrec := ovs_insertMkSymList env L Γ Γ_symB S γt e.fracMap (fun s => s ∈ σs) hFreshB 0 σs
          fieldTys fs ss vs hnd (fun _ hm => hm) hlen hl1 (hss_len.trans hl1) hl2 hwf hfr hfr_ss hpl_ss hex
        icases hrec $$ [Hlist Hin_list] with ⟨%Γ', %Γ_symB', %⟨_, hpres_ns, _, hbind⟩, Hlist'⟩
        · iframe Hlist Hin_list
        iexists Γ', Γ_symB'
        isplitr
        · ipureintro; refine ⟨hpres_ns, fun i σᵢ tyᵢ fᵢ hs ht hf => ?_⟩
          have hlt : i < ss.length := hss_len ▸ (List.getElem?_eq_some_iff.mp hf).1
          have hsn_some : ss[i]? = some (e.inner.fieldAt i) := by
            rw [hfields, SymBInnerSnap.fieldAt_fields, List.getElem?_eq_getElem hlt]; rfl
          simpa [hfields] using hbind i σᵢ tyᵢ fᵢ (e.inner.fieldAt i) hs ht hf hsn_some
        iapply (OwnValLoanFrac_struct_iff env L Γ' Γ_symB' S γt F'
          ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty) id rs ts cs trs vs hstruct).mpr
        isplitr; · ipureintro; simp [hl2, hl1, hlen]
        iapply (ovs_mkSymList_frac_irrel env L Γ' Γ_symB' S γt e.fracMap F' σs 0 fieldTys vs).mp
        iexact Hlist'
    · simp only [Bool.eq_false_iff.mpr hlen_ok, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
  | _ =>
    iintro ⟨Hfrac, _⟩
    irevert Hfrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

/-- Expand `.symB σ (.adt id rs ts cs trs)` (`expandSymBStruct` single-variant enum case) into
    `.variant id vid disc (mkSym σᵢ fieldTyᵢ)` over extended `(Γ', Γ_symB')` propagating `e.inner.fieldAt i`. -/
theorem OwnValLoanFrac_expandSymBVariant (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (σ : SymId)
    (id : TypeDeclId) (vid : VariantId) (disc : Int) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef) (fieldTys : List SymTy) (σs : List SymId) (v_llbc : LLBCVal)
    {e : SymBValEntry} {fs : List SymVal}
    (henum : enumVariantFieldSymTys? env.krate id vid disc rs ts cs trs = some fieldTys)
    (hget : Γ_symB.get? σ = some e) (he : e.valSym = .variant id vid disc fs)
    (hs_ok : e.inner = .none ∨
      ∃ ss rs' ts' cs' trs', e.inner = .fields ss ∧ ss.length = fs.length ∧
        ovsStripPatternsCore e.origTy = .adt id rs' ts' cs' trs' ∧
        enumVariantFieldSymTys? env.krate id vid disc rs' ts' cs' trs' = some fieldTys)
    (hnd : σs.Nodup) (hlen : σs.length = fieldTys.length)
    (hFreshB : ∀ s ∈ σs, Γ_symB.get? s = none)
    (hfr : ∀ f ∈ fs, ∀ s ∈ σs, f.containsSym s = false)
    (hfr_in : ∀ s ∈ σs, e.inner.containsPlainSym s = false)
    (hplain_in : ∀ i tyᵢ, fieldTys[i]? = some tyᵢ → tyᵢ.hasBorrows = false → e.inner.fieldAt i = .none)
    (hex : ∀ f ty F_f v, f ∈ fs → ty.hasBorrows = false →
      ownValLoanFracCore env L Γ Γ_symB S γt false F_f f ty v ⊢@{IProp GF} ovsResolveOwnRel env γt ty v) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ (.adt id rs ts cs trs)) (.adt id rs ts cs trs) v_llbc ⊢@{IProp GF}
      ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
        ⌜(∀ σ', σ' ∉ σs → Γ'.get? σ' = Γ.get? σ' ∧ Γ_symB'.get? σ' = Γ_symB.get? σ') ∧
          (∀ i σᵢ tyᵢ fᵢ,
            σs[i]? = some σᵢ → fieldTys[i]? = some tyᵢ → fs[i]? = some fᵢ →
            (tyᵢ.hasBorrows = true →
              ∃ eᵢ, Γ_symB'.get? σᵢ = some eᵢ ∧
                eᵢ.valSym = fᵢ ∧
                eᵢ.origTy = tyᵢ ∧
                eᵢ.fracMap = e.fracMap.atIdx i ∧
                eᵢ.inner = e.inner.fieldAt i) ∧
            (tyᵢ.hasBorrows = false →
              Γ_symB'.get? σᵢ = none))⌝ ∗
        OwnValLoanFrac env L Γ' Γ_symB' S γt F'
          (.variant id vid disc ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty))
          (.adt id rs ts cs trs) v_llbc := by
  refine (OwnValLoanFrac_symB_of_get?_iff env L Γ Γ_symB S γt F σ
    (.adt id rs ts cs trs) (.adt id rs ts cs trs) v_llbc hget).1.trans ?_
  rw [he]
  cases v_llbc with
  | variant d' vs =>
    by_cases hdisc : disc = d'
    · subst hdisc
      iintro ⟨Hfrac, Hinner⟩
      irevert Hfrac; rw [ownValLoanFracCore.eq_def]; simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte, henum]
      by_cases hlen_ok : (fs.length == fieldTys.length && vs.length == fs.length) = true
      · simp only [hlen_ok, ↓reduceIte]; iintro Hlist
        have ⟨hl1, hl2⟩ : fs.length = fieldTys.length ∧ vs.length = fs.length := by
          simpa [Bool.and_eq_true, beq_iff_eq] using hlen_ok
        have hwf : ∀ f ∈ fs, f.hasNoSymB = true ∧ f.hasLoans = false ∧ f.canMove = true := by
          have h1 := e.noSymB; have h2 := e.noLoans; have h3 := e.canMove
          rw [he] at h1 h2 h3
          intro f hf
          exact ⟨ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h1) f hf,
            ovs_hasLoans_false_list_mem (by simpa [SymVal.hasLoans] using h2) f hf,
            ovs_canMove_list_mem (by simpa [SymVal.canMove] using h3) f hf⟩
        rcases hs_ok with hnone | ⟨ss, rs', ts', cs', trs', hfields, hss_len, horig, henum'⟩
        · have hrec := ovs_insertMkSymList env L Γ Γ_symB S γt e.fracMap (fun s => s ∈ σs) hFreshB 0 σs
            fieldTys fs (List.replicate fs.length .none) vs hnd (fun _ hm => hm) hlen hl1 (by simp [hl1]) hl2
            hwf hfr (fun s hs sig _ => by cases List.mem_replicate.mp hs |>.2; simp)
            (fun i ty sn ht hsn hb => by simp only [List.getElem?_replicate] at hsn; split at hsn <;> cases hsn; rfl) hex
          icases hrec $$ [Hlist] with ⟨%Γ', %Γ_symB', %⟨_, hpres_ns, _, hbind⟩, Hlist'⟩
          · isplitl [Hlist]; · iexact Hlist
            iapply (ovs_ownSymBInnerList_none_emp env L Γ Γ_symB S γt fs fieldTys hl1); itrivial
          iexists Γ', Γ_symB'
          isplitr
          · ipureintro; refine ⟨hpres_ns, fun i σᵢ tyᵢ fᵢ hs ht hf => ?_⟩
            have hlt : i < fs.length := (List.getElem?_eq_some_iff.mp hf).1
            have hsn_some : (List.replicate fs.length SymBInnerSnap.none)[i]? = some (e.inner.fieldAt i) := by
              rw [hnone, SymBInnerSnap.fieldAt_none]; simp [hlt]
            simpa using hbind i σᵢ tyᵢ fᵢ (e.inner.fieldAt i) hs ht hf hsn_some
          iapply (OwnValLoanFrac_variant_iff env L Γ' Γ_symB' S γt F' id vid disc
            ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty) rs ts cs trs vs henum).mpr
          isplitr; · ipureintro; simp [hl2, hl1, hlen]
          iapply (ovs_mkSymList_frac_irrel env L Γ' Γ_symB' S γt e.fracMap F' σs 0 fieldTys vs).mp
          iexact Hlist'
        · irevert Hinner
          rw [hfields, ← he]
          iintro Hinner
          ihave Hinner' := (ovs_ownSymBInner_stripPatterns env L Γ Γ_symB S γt (.fields ss) e.valSym e.origTy).1 $$ Hinner
          irevert Hinner'; rw [he, horig]; iintro Hinner'
          icases (OwnSymBInner_fields_variant_iff env L Γ Γ_symB S γt ss id vid disc fs rs' ts' cs' trs' henum').mp $$
              Hinner' with ⟨_, Hin_list⟩
          have hfr_ss : ∀ sn ∈ ss, ∀ s, s ∈ σs → sn.containsPlainSym s = false := by
            intro sn hsn s hs
            exact ovs_inner_containsPlainSym_fields_false (hfields ▸ hfr_in s hs) sn hsn
          have hpl_ss : ∀ (i : Nat) (ty : SymTy) (sn : SymBInnerSnap), fieldTys[i]? = some ty → ss[i]? = some sn → ty.hasBorrows = false → sn = .none := by
            intro i ty sn ht hsn hb
            have hfi : e.inner.fieldAt i = sn := by rw [hfields, SymBInnerSnap.fieldAt_fields, hsn]; rfl
            exact hfi.symm.trans (hplain_in i ty ht hb)
          have hrec := ovs_insertMkSymList env L Γ Γ_symB S γt e.fracMap (fun s => s ∈ σs) hFreshB 0 σs
            fieldTys fs ss vs hnd (fun _ hm => hm) hlen hl1 (hss_len.trans hl1) hl2 hwf hfr hfr_ss hpl_ss hex
          icases hrec $$ [Hlist Hin_list] with ⟨%Γ', %Γ_symB', %⟨_, hpres_ns, _, hbind⟩, Hlist'⟩
          · iframe Hlist Hin_list
          iexists Γ', Γ_symB'
          isplitr
          · ipureintro; refine ⟨hpres_ns, fun i σᵢ tyᵢ fᵢ hs ht hf => ?_⟩
            have hlt : i < ss.length := hss_len ▸ (List.getElem?_eq_some_iff.mp hf).1
            have hsn_some : ss[i]? = some (e.inner.fieldAt i) := by
              rw [hfields, SymBInnerSnap.fieldAt_fields, List.getElem?_eq_getElem hlt]; rfl
            simpa [hfields] using hbind i σᵢ tyᵢ fᵢ (e.inner.fieldAt i) hs ht hf hsn_some
          iapply (OwnValLoanFrac_variant_iff env L Γ' Γ_symB' S γt F' id vid disc
            ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty) rs ts cs trs vs henum).mpr
          isplitr; · ipureintro; simp [hl2, hl1, hlen]
          iapply (ovs_mkSymList_frac_irrel env L Γ' Γ_symB' S γt e.fracMap F' σs 0 fieldTys vs).mp
          iexact Hlist'
      · simp only [Bool.eq_false_iff.mpr hlen_ok, Bool.false_eq_true, ↓reduceIte]; iintro %hf; cases hf
    · iintro ⟨Hfrac, _⟩
      irevert Hfrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne hdisc]; iintro %hf; cases hf
  | _ =>
    iintro ⟨Hfrac, _⟩
    irevert Hfrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

/-- Expand `.symB σ (.box innerTy)` (`expandSymBBox`) into `.box (mkSym σ' innerTy)` over
    extended `(Γ', Γ_symB')` propagating `e.inner.fieldAt 0`. -/
theorem OwnValLoanFrac_expandSymBBox (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (σ σ' : SymId) (innerTy : SymTy) (v_llbc : LLBCVal)
    {e : SymBValEntry} {inner : SymVal}
    (hget : Γ_symB.get? σ = some e) (he : e.valSym = .box inner)
    (hs_ok : e.inner = .none ∨ ∃ s, e.inner = .fields [s] ∧ ovsStripPatternsCore e.origTy = .box innerTy)
    (hFreshB : Γ_symB.get? σ' = none)
    (hex : ∀ F_f v, innerTy.hasBorrows = false →
      ownValLoanFracCore env L Γ Γ_symB S γt false F_f inner innerTy v ⊢@{IProp GF} ovsResolveOwnRel env γt innerTy v) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ (.box innerTy)) (.box innerTy) v_llbc ⊢@{IProp GF}
      ∃ (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv),
        ⌜(∀ s, s ≠ σ' → Γ'.get? s = Γ.get? s ∧ Γ_symB'.get? s = Γ_symB.get? s) ∧
          (innerTy.hasBorrows = true →
            ∃ e', Γ_symB'.get? σ' = some e' ∧
              e'.valSym = inner ∧ e'.origTy = innerTy ∧
              e'.fracMap = e.fracMap.atInner ∧ e'.inner = e.inner.fieldAt 0) ∧
          (innerTy.hasBorrows = false → Γ_symB'.get? σ' = none)⌝ ∗
        OwnValLoanFrac env L Γ' Γ_symB' S γt F' (.box (SymVal.mkSym σ' innerTy)) (.box innerTy) v_llbc := by
  refine (OwnValLoanFrac_symB_of_get?_iff env L Γ Γ_symB S γt F σ (.box innerTy) (.box innerTy) v_llbc hget).1.trans ?_
  rw [he]
  cases v_llbc with
  | box p_heap inner_v =>
    iintro ⟨Hfrac_in, Hinner⟩
    irevert Hfrac_in; rw [ownValLoanFracCore.eq_def]; dsimp only; iintro Hfrac_in
    have h1 := e.noSymB; have h2 := e.noLoans; have h3 := e.canMove
    rw [he] at h1 h2 h3
    simp only [SymVal.hasNoSymB, SymVal.hasLoans, SymVal.canMove] at h1 h2 h3
    cases hb : innerTy.hasBorrows with
    | true =>
      let e_new : SymBValEntry := ⟨inner, innerTy, e.fracMap.atInner, h1, h2, h3, e.inner.fieldAt 0⟩
      let Γ_symB' := Γ_symB.insert σ' e_new
      iexists Γ, Γ_symB'
      isplitr
      · ipureintro
        refine ⟨fun s hne => ⟨rfl, SymBValEnv.get?_insert_ne Γ_symB hne e_new⟩,
          fun _ => ⟨e_new, SymBValEnv.get?_insert_self Γ_symB σ' e_new, rfl, rfl, rfl, rfl⟩,
          fun hbf => by cases hbf⟩
      iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB' S γt F' (SymVal.mkSym σ' innerTy) innerTy p_heap inner_v).mpr
      rw [SymVal.mkSym, hb]; simp only [↓reduceIte]
      iapply (OwnValLoanFrac_symB_of_get?_iff env L Γ Γ_symB' S γt F'.atInner σ' innerTy innerTy inner_v
        (SymBValEnv.get?_insert_self Γ_symB σ' e_new)).mpr
      dsimp only [e_new]
      isplitl [Hfrac_in]
      · iapply (ownValLoanFracCore_congr_ctx (Γ_symB₁ := Γ_symB) env γt false (fun _ _ => rfl) (fun _ _ => rfl)
          (fun s hs => by rw [ovs_containsSymB_false_of_hasNoSymB inner h1 s] at hs; cases hs)
          (fun s _ hs => by rw [ovs_containsSymB_false_of_hasNoSymB inner h1 s] at hs; cases hs)
          (fun _ _ => rfl) (fun _ _ => rfl)).mp
        iexact Hfrac_in
      · have hcongr_in : OwnSymBInner env L Γ Γ_symB S γt (e.inner.fieldAt 0) inner innerTy ⊢@{IProp GF}
            OwnSymBInner env L Γ Γ_symB' S γt (e.inner.fieldAt 0) inner innerTy :=
          (OwnSymBInner_congr_ctx env γt (e.inner.fieldAt 0) inner innerTy (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).1
        iapply hcongr_in
        rcases hs_ok with hnone | ⟨s, hfields, horig⟩
        · rw [hnone, SymBInnerSnap.fieldAt_none]
          iapply (OwnSymBInner_none_iff env L Γ Γ_symB S γt inner innerTy).mpr; itrivial
        · irevert Hinner; rw [hfields, ← he]; iintro Hinner
          ihave Hinner' := (ovs_ownSymBInner_stripPatterns env L Γ Γ_symB S γt (.fields [s]) e.valSym e.origTy).1 $$ Hinner
          irevert Hinner'; rw [he, horig]; iintro Hinner'
          ihave Hbox_in := (OwnSymBInner_fields_box_iff env L Γ Γ_symB S γt s inner innerTy).mp $$ Hinner'
          simp only [SymBInnerSnap.fieldAt_fields, List.getElem?_cons_zero, Option.getD_some]; iexact Hbox_in
    | false =>
      icases hex e.fracMap.atInner inner_v hb $$ Hfrac_in with Hres
      cases hres : env.resolve? innerTy with
      | none =>
        iexfalso
        iapply (ovsResolveOwnRel_none_false hres)
        iexact Hres
      | some H_τ =>
        icases (ovsResolveOwnRel_elim hres) $$ Hres with ⟨%a, Hown⟩
        let Γ' := Γ.insert σ' H_τ a
        iexists Γ', Γ_symB
        isplitr
        · ipureintro
          exact ⟨fun s hne => ⟨SymValTypedEnv.get?_insert_ne Γ hne H_τ a, rfl⟩,
            (fun hbt => Bool.noConfusion hbt), fun _ => hFreshB⟩
        iapply (OwnValLoanFrac_box_iff env L Γ' Γ_symB S γt F' (SymVal.mkSym σ' innerTy) innerTy p_heap inner_v).mpr
        rw [SymVal.mkSym, hb]; simp only [Bool.false_eq_true, ↓reduceIte]
        iapply (OwnValLoanFrac_sym_iff env L Γ' Γ_symB S γt F'.atInner σ' innerTy innerTy inner_v a hres
          (SymValTypedEnv.binds_insert_self Γ σ' H_τ a)).mpr
        iexact Hown
  | _ =>
    iintro ⟨Hfrac, _⟩
    irevert Hfrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

/-- Expand `.symB σ (.ref ρ innerTy .Mut)` (`expandSymRefMut`) into `.borrowMut ℓ (.sym σ_in innerTy)`
    over `L' ℓ := L ℓ_old` and `Γ.insert σ_in H_in a_in`. -/
theorem OwnValLoanFrac_expandSymRefMut (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (σ σ_in : SymId) (ρ : RegionVar)
    (innerTy : SymTy) (ℓ ℓ_old : LLBC.Loan) (v_llbc : LLBCVal)
    {e : SymBValEntry} {inner : SymVal} {H_in : HiTyRel T GF Eff pc}
    (hget : Γ_symB.get? σ = some e) (he : e.valSym = .borrowMut ℓ_old inner)
    (hnoIn : e.inner = .none)
    (hsized : isUnsizedTarget env innerTy = false)
    (hres : env.resolve? innerTy = some H_in)
    (hnotRes : ∀ ℓ_r, v_llbc ≠ .borrowRes ℓ_r)
    (hex : ∀ F_f v, ownValLoanFracCore env L Γ Γ_symB S γt false F_f inner innerTy v ⊢@{IProp GF}
      ∃ a : H_in.HiTy, H_in.ownRel γt a v) :
    let L' := fun ℓ' => if ℓ' == ℓ then L ℓ_old else L ℓ'
    OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ (.ref ρ innerTy .Mut)) (.ref ρ innerTy .Mut) v_llbc ⊢@{IProp GF}
      ∃ a_in : H_in.HiTy,
        OwnValLoanFrac env L' (Γ.insert σ_in H_in a_in) Γ_symB S γt F'
          (.borrowMut ℓ (.sym σ_in innerTy)) (.ref ρ innerTy .Mut) v_llbc := by
  intro L'
  refine (OwnValLoanFrac_symB_of_get?_none_iff env L Γ Γ_symB S γt F σ (.ref ρ innerTy .Mut)
    (.ref ρ innerTy .Mut) v_llbc hget hnoIn).1.trans ?_
  rw [he, ownValLoanFracCore.eq_def]; simp only [hsized, Bool.false_eq_true, ↓reduceIte]
  cases v_llbc with
  | borrowRes ℓ_r => exact False.elim (hnotRes ℓ_r rfl)
  | borrowMut ℓ' v_in =>
    iintro ⟨%hℓ', Hin⟩; subst hℓ'
    icases hex e.fracMap.atInner v_in $$ Hin with ⟨%a_in, Hown⟩
    iexists a_in
    iapply (OwnValLoanFrac_borrowMut_sized_iff env L' (Γ.insert σ_in H_in a_in) Γ_symB S γt F' ℓ
      (.sym σ_in innerTy) ρ innerTy (.borrowMut (L ℓ_old) v_in) hsized).mpr
    iexists v_in
    isplitr; · ipureintro; simp [L']
    iapply (OwnValLoanFrac_sym_iff env L' (Γ.insert σ_in H_in a_in) Γ_symB S γt F'.atInner σ_in innerTy
      innerTy v_in a_in hres (SymValTypedEnv.binds_insert_self Γ σ_in H_in a_in)).mpr
    iexact Hown
  | _ => iintro %hf; cases hf

/-- Expand `.symB σ (.ref ρ innerTy .Shared)` (`expandSymRefShr`) into `.borrowShr ℓ innerTy`
    over `L' ℓ := L ℓ_old`, preserving the pinned shared token `e_pin.tokOf γt q_old (L ℓ_old)`. -/
theorem OwnValLoanFrac_expandSymRefShr (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (σ : SymId) (ρ : RegionVar)
    (innerTy ty_b : SymTy) (ℓ ℓ_old : LLBC.Loan) (v_llbc : LLBCVal)
    {e : SymBValEntry} {e_pin : ShrLoanPinEntry T GF Eff pc} {q_old : Qp}
    (hget : Γ_symB.get? σ = some e) (he : e.valSym = .borrowShr ℓ_old ty_b)
    (hnoIn : e.inner = .none)
    (hp : S.get? (L ℓ_old) = some e_pin) (hq : e.fracMap.get? [] ℓ_old = some q_old)
    (hq' : F'.get? [] ℓ = some q_old) :
    let L' := fun ℓ' => if ℓ' == ℓ then L ℓ_old else L ℓ'
    OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ (.ref ρ innerTy .Shared))
        (.ref ρ innerTy .Shared) v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L' Γ Γ_symB S γt F' (.borrowShr ℓ innerTy) (.ref ρ innerTy .Shared) v_llbc := by
  intro L'
  have hL'_self : L' ℓ = L ℓ_old := by simp [L']
  have hp' : S.get? (L' ℓ) = some e_pin := by rw [hL'_self]; exact hp
  refine (OwnValLoanFrac_symB_of_get?_none_iff env L Γ Γ_symB S γt F σ (.ref ρ innerTy .Shared)
    (.ref ρ innerTy .Shared) v_llbc hget hnoIn).1.trans ?_
  rw [he]
  refine (ownValLoanFracCore_false_iff_of_noBorrowMut env L Γ Γ_symB S γt e.fracMap (.borrowShr ℓ_old ty_b)
    (.ref ρ innerTy .Shared) v_llbc (by simp [SymVal.hasNoSymB]) (fun _ => by simp [SymVal.containsBorrowMut])).1.trans ?_
  refine (OwnValLoanFrac_borrowShr_iff env L Γ Γ_symB S γt e.fracMap ℓ_old ty_b ρ innerTy
    v_llbc hq hp).1.trans ?_
  iintro ⟨%ℓ_w, %hv, Hdisj, Htok⟩
  iapply (OwnValLoanFrac_borrowShr_iff env L' Γ Γ_symB S γt F' ℓ innerTy ρ innerTy
    v_llbc hq' hp').mpr
  iexists ℓ_w
  isplitr; · ipureintro; exact hv
  isplitl [Hdisj]
  · icases Hdisj with ⟨%heq | ⟨%hu, %p_thin, %p_wide, %N, #Ha1, #Ha2, %hpw⟩⟩
    · ileft; ipureintro; rw [hL'_self]; exact heq
    · iright; isplitr
      · ipureintro; exact hu
      · iexists p_thin, p_wide, N
        isplitr; · rw [hL'_self]; iexact Ha1
        isplitr; · iexact Ha2
        ipureintro; exact hpw
  rw [hL'_self]; iexact Htok

/-- Sub-pinning fractional shared token scaling `e_pin.tokOf` by `q.mul q_old`. -/
def subpinShrTok (e_pin : ShrLoanPinEntry T GF Eff pc) (q_old : Qp) (ℓ_old_phys : LLBC.Loan) :
    LLBCThreadId → Qp → LLBC.Loan → IProp GF :=
  fun γt q _ => e_pin.tokOf γt (q.mul q_old) ℓ_old_phys

theorem subpinShrTok_fractional (e_pin : ShrLoanPinEntry T GF Eff pc) (q_old : Qp)
    (ℓ_old_phys : LLBC.Loan) (γt : LLBCThreadId) (ℓ_p : LLBC.Loan) :
    Fractional (PROP := IProp GF) (fun q => subpinShrTok e_pin q_old ℓ_old_phys γt q ℓ_p) := by
  constructor; intro q₁ q₂
  dsimp only [subpinShrTok]
  rw [Qp.add_mul]
  exact (e_pin.instFractionalTokOf γt ℓ_old_phys).fractional (q₁.mul q_old) (q₂.mul q_old)

theorem subpinShrTok_recombine (e_pin : ShrLoanPinEntry T GF Eff pc) (q_old : Qp)
    (ℓ_old_phys : LLBC.Loan) (γt : LLBCThreadId) (q_loan q_bor : Qp) (hq : q_loan + q_bor = 1)
    (ℓ_phys : LLBC.Loan) :
    subpinShrTok e_pin q_old ℓ_old_phys γt q_loan ℓ_phys ∗
      subpinShrTok e_pin q_old ℓ_old_phys γt q_bor ℓ_phys ⊢@{IProp GF}
      e_pin.tokOf γt q_old ℓ_old_phys := by
  iintro ⟨H1, H2⟩
  ihave H := ((subpinShrTok_fractional e_pin q_old ℓ_old_phys γt ℓ_phys).fractional q_loan q_bor).mpr $$
    [H1 H2]
  · iframe H1 H2
  rw [hq]; dsimp only [subpinShrTok]; rw [Qp.one_mul]; iexact H

/-- Sub-pinning `expandSymRefShr` (`[P1-4]`): allocates a fresh `ℓ_phys ∉ L_phys` at `p'`,
    sets `L' ℓ := ℓ_phys`, splits `q_old = q_old.half + q_old.half`, updates
    `Γ_symB' := Γ_symB.insert σ e_half` (retaining `e_pin.tokOf γt q_old.half (L ℓ_old)` for
    `A_exp`'s `.projBorrows σ ... [ρ]`), sub-pins `ℓ_phys` via `.compound` with
    `subpinShrTok e_pin q_old.half (L ℓ_old)`, and splits `1 = q_loan + q_bor` across
    `A_exp.loanShr ℓ` and `.borrowShr ℓ innerTy`. -/
theorem OwnValLoanFrac_expandSymRefShr_subpin (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F F' : BorShrFracMap)
    (σ : SymId) (ρ : RegionVar) (innerTy ty_b : SymTy) (ℓ ℓ_old : LLBC.Loan)
    (L_phys : List LLBC.Loan) (p' : MrPlace) (v_llbc : LLBCVal)
    (q_loan q_bor : Qp) (hq : q_loan + q_bor = 1) (E : CoPset)
    {e : SymBValEntry} {e_pin : ShrLoanPinEntry T GF Eff pc} {q_old : Qp}
    (hget : Γ_symB.get? σ = some e) (he : e.valSym = .borrowShr ℓ_old ty_b)
    (hnoIn : e.inner = .none)
    (hp : S.get? (L ℓ_old) = some e_pin) (hq_old : e.fracMap.get? [] ℓ_old = some q_old)
    (hq' : F'.get? [] ℓ = some q_bor) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ (.ref ρ innerTy .Shared))
        (.ref ρ innerTy .Shared) v_llbc ⊢@{IProp GF}
      |={E}=> ∃ ℓ_phys : LLBC.Loan,
        let L' := fun ℓ' => if ℓ' == ℓ then ℓ_phys else L ℓ'
        let tok := subpinShrTok e_pin q_old.half (L ℓ_old)
        let S' := S.insertCompound ℓ_phys e_pin.valLlbc true tok
          (subpinShrTok_fractional e_pin q_old.half (L ℓ_old))
        let e_half : SymBValEntry := { e with fracMap := e.fracMap.half }
        let Γ_symB' := Γ_symB.insert σ e_half
        iprop(⌜ℓ_phys ∉ L_phys ∧ ∃ ℓ_w, v_llbc = .borrowShr ℓ_w⌝ ∗
          (ℓ_phys ↦addr p') ∗
          OwnValLoanFrac env L' Γ Γ_symB' S' γt F' (.borrowShr ℓ innerTy)
            (.ref ρ innerTy .Shared) (.borrowShr ℓ_phys) ∗
          tok γt q_loan ℓ_phys ∗
          e_pin.tokOf γt q_old.half (L ℓ_old)) := by
  iintro H
  icases (OwnValLoanFrac_symB_of_get?_none_iff env L Γ Γ_symB S γt F σ (.ref ρ innerTy .Shared)
      (.ref ρ innerTy .Shared) v_llbc hget hnoIn).mp $$ H with Hval
  ihave Hval' : OwnValLoanFrac env L Γ Γ_symB S γt e.fracMap (.borrowShr ℓ_old ty_b)
      (.ref ρ innerTy .Shared) v_llbc $$ [Hval]
  · iapply (ownValLoanFracCore_false_iff_of_noBorrowMut env L Γ Γ_symB S γt e.fracMap (.borrowShr ℓ_old ty_b)
      (.ref ρ innerTy .Shared) v_llbc (by simp [SymVal.hasNoSymB]) (fun _ => by simp [SymVal.containsBorrowMut])).mp
    rw [← he]; iexact Hval
  icases (OwnValLoanFrac_borrowShr_iff env L Γ Γ_symB S γt e.fracMap ℓ_old ty_b ρ innerTy
      v_llbc hq_old hp).mp $$ Hval' with ⟨%ℓ_w, %hv, _, Htok⟩
  have hall : ⊢@{IProp GF} |={E}=> ∃ ℓ_phys : LLBC.Loan, ⌜ℓ_phys ∉ L_phys⌝ ∗ (ℓ_phys ↦addr p') :=
    (loanAddrTok_alloc_cofinite (GF := GF) L_phys p').trans (ovsBupd_to_fupd E _)
  imod hall with ⟨%ℓ_phys, %hfresh, #Haddr⟩
  imodintro
  iexists ℓ_phys
  let L' := fun ℓ' => if ℓ' == ℓ then ℓ_phys else L ℓ'
  let tok := subpinShrTok e_pin q_old.half (L ℓ_old)
  let hfrac := subpinShrTok_fractional e_pin q_old.half (L ℓ_old)
  let S' := S.insertCompound ℓ_phys e_pin.valLlbc true tok hfrac
  let e_half : SymBValEntry := { e with fracMap := e.fracMap.half }
  let Γ_symB' := Γ_symB.insert σ e_half
  have hL'_self : L' ℓ = ℓ_phys := by simp [L']
  have hp' : S'.get? (L' ℓ) = some (.compound e_pin.valLlbc true tok hfrac) := by
    rw [hL'_self]; exact ShrLoanPin.get?_insertCompound_self S ℓ_phys e_pin.valLlbc true tok hfrac
  icases (e_pin.tokOf_half γt q_old (L ℓ_old)).mp $$ Htok with ⟨Htok_a, Htok_proj⟩
  have htok_one : e_pin.tokOf γt q_old.half (L ℓ_old) = tok γt 1 ℓ_phys := by
    dsimp only [tok, subpinShrTok]; rw [Qp.one_mul]
  have hsplit : tok γt 1 ℓ_phys ⊣⊢@{IProp GF} tok γt q_loan ℓ_phys ∗ tok γt q_bor ℓ_phys := by
    rw [← hq]; exact (hfrac γt ℓ_phys).fractional q_loan q_bor
  icases hsplit.mp $$ [Htok_a] with ⟨Hloan, Hbor⟩
  · rw [← htok_one]; iexact Htok_a
  isplitr; · ipureintro; exact ⟨hfresh, ⟨ℓ_w, hv⟩⟩
  isplitr; · iexact Haddr
  isplitl [Hbor]
  · have hbor_nat := OwnValLoanFrac_borrowShr_of_native env L' Γ Γ_symB' S' γt F' ℓ innerTy ρ innerTy hq' hp'
    rw [hL'_self] at hbor_nat
    iapply hbor_nat
    dsimp only [ShrLoanPinEntry.tokOf]; iexact Hbor
  iframe Hloan Htok_proj

/-- External nested-borrow `expandSymRefShr` (`[P1-1]`, e.g. `deref_nested<'a, 'b>(r: &'a &'b u32) -> &'b u32`):
    unfolds `e.inner = .shr v_in F_in sub` directly inside `OwnValLoanFrac (.symB σ)` (no external
    `OwnValLoanFrac` input needed), transfers `100%` of `(F_in, sub)` from `σ` (`e_half.inner := .none`)
    into `σ_in ↦ ⟨v_in, innerTy, F_in, ..., sub⟩`, and sub-pins `ℓ_phys` with `ownsSnap = false`. -/
theorem OwnValLoanFrac_expandSymRefShr_subpin_nested (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F F' F_in_arg : BorShrFracMap)
    (σ σ_in : SymId) (ρ ρ_o : RegionVar) (innerTy ty_b : SymTy) (ℓ ℓ_old : LLBC.Loan)
    (L_phys : List LLBC.Loan) (p' : MrPlace) (v_llbc : LLBCVal)
    (q_loan q_bor : Qp) (hq : q_loan + q_bor = 1) (E : CoPset)
    {e : SymBValEntry} {e_pin : ShrLoanPinEntry T GF Eff pc} {q_old : Qp}
    {v_in : SymVal} {F_in : BorShrFracMap} {sub : SymBInnerSnap}
    {hnoSymB : v_in.hasNoSymB = true} {hnoLoans : v_in.hasLoans = false} {hcanMove : v_in.canMove = true}
    (_hne : σ_in ≠ σ) (hb_in : innerTy.hasBorrows = true)
    (hget : Γ_symB.get? σ = some e) (he : e.valSym = .borrowShr ℓ_old ty_b)
    (horig : ovsStripPatternsCore e.origTy = .ref ρ_o innerTy .Shared)
    (hinner : e.inner = .shr v_in F_in sub hnoSymB hnoLoans hcanMove)
    (hfresh_vin : v_in.containsLoan ℓ = false)
    (hfresh_vin_S : ∀ ℓ', (v_in.containsLoanShr ℓ' = true ∨ v_in.containsBorrowShrRes ℓ' = true) →
      L ℓ' ∈ L_phys)
    (hfresh_sub : sub.containsLoan ℓ = false)
    (hfresh_sub_S : ∀ ℓ', sub.containsBorrowShrRes ℓ' = true → L ℓ' ∈ L_phys)
    (hp : S.get? (L ℓ_old) = some e_pin) (hq_old : e.fracMap.get? [] ℓ_old = some q_old)
    (hq' : F'.get? [] ℓ = some q_bor) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ (.ref ρ innerTy .Shared))
        (.ref ρ innerTy .Shared) v_llbc ⊢@{IProp GF}
      |={E}=> ∃ (ℓ_phys : LLBC.Loan) (u_in : LLBCVal),
        let L' := fun ℓ' => if ℓ' == ℓ then ℓ_phys else L ℓ'
        let tok := subpinShrTok e_pin q_old.half (L ℓ_old)
        let S' := S.insertCompound ℓ_phys u_in false tok
          (subpinShrTok_fractional e_pin q_old.half (L ℓ_old))
        let e_half : SymBValEntry := { e with fracMap := e.fracMap.half, inner := .none }
        let e_in : SymBValEntry := ⟨v_in, innerTy, F_in, hnoSymB, hnoLoans, hcanMove, sub⟩
        let Γ_symB' := (Γ_symB.insert σ e_half).insert σ_in e_in
        iprop(⌜ℓ_phys ∉ L_phys ∧ ∃ ℓ_w, v_llbc = .borrowShr ℓ_w⌝ ∗
          (ℓ_phys ↦addr p') ∗
          OwnValLoanFrac env L' Γ Γ_symB' S' γt F' (.borrowShr ℓ innerTy)
            (.ref ρ innerTy .Shared) (.borrowShr ℓ_phys) ∗
          tok γt q_loan ℓ_phys ∗
          e_pin.tokOf γt q_old.half (L ℓ_old) ∗
          OwnValLoanFrac env L' Γ Γ_symB' S' γt F_in_arg (SymVal.mkSym σ_in innerTy) innerTy u_in) := by
  iintro H
  icases (OwnValLoanFrac_symB_of_get?_iff env L Γ Γ_symB S γt F σ (.ref ρ innerTy .Shared)
      (.ref ρ innerTy .Shared) v_llbc hget).mp $$ H with ⟨Hval, Hinner⟩
  ihave Hval' : OwnValLoanFrac env L Γ Γ_symB S γt e.fracMap (.borrowShr ℓ_old ty_b)
      (.ref ρ innerTy .Shared) v_llbc $$ [Hval]
  · iapply (ownValLoanFracCore_false_iff_of_noBorrowMut env L Γ Γ_symB S γt e.fracMap (.borrowShr ℓ_old ty_b)
      (.ref ρ innerTy .Shared) v_llbc (by simp [SymVal.hasNoSymB]) (fun _ => by simp [SymVal.containsBorrowMut])).mp
    rw [← he]; iexact Hval
  icases (OwnValLoanFrac_borrowShr_iff env L Γ Γ_symB S γt e.fracMap ℓ_old ty_b ρ innerTy
      v_llbc hq_old hp).mp $$ Hval' with ⟨%ℓ_w, %hv, _, Htok⟩
  irevert Hinner
  rw [hinner]
  iintro Hinner
  icases (OwnSymBInner_shr_of_strip_iff env L Γ Γ_symB S γt v_in F_in sub hnoSymB hnoLoans hcanMove
      e.valSym horig).mp $$ Hinner with ⟨%u_in, Hin, Hsub⟩
  have hall : ⊢@{IProp GF} |={E}=> ∃ ℓ_phys : LLBC.Loan, ⌜ℓ_phys ∉ L_phys⌝ ∗ (ℓ_phys ↦addr p') :=
    (loanAddrTok_alloc_cofinite (GF := GF) L_phys p').trans (ovsBupd_to_fupd E _)
  imod hall with ⟨%ℓ_phys, %hfresh, #Haddr⟩
  imodintro
  iexists ℓ_phys, u_in
  let L' := fun ℓ' => if ℓ' == ℓ then ℓ_phys else L ℓ'
  let tok := subpinShrTok e_pin q_old.half (L ℓ_old)
  let hfrac := subpinShrTok_fractional e_pin q_old.half (L ℓ_old)
  let S' := S.insertCompound ℓ_phys u_in false tok hfrac
  let e_half : SymBValEntry := { e with fracMap := e.fracMap.half, inner := .none }
  let e_in : SymBValEntry := ⟨v_in, innerTy, F_in, hnoSymB, hnoLoans, hcanMove, sub⟩
  let Γ_symB' := (Γ_symB.insert σ e_half).insert σ_in e_in
  have hL'_self : L' ℓ = ℓ_phys := by simp [L']
  have hp' : S'.get? (L' ℓ) = some (.compound u_in false tok hfrac) := by
    rw [hL'_self]; exact ShrLoanPin.get?_insertCompound_self S ℓ_phys u_in false tok hfrac
  icases (e_pin.tokOf_half γt q_old (L ℓ_old)).mp $$ Htok with ⟨Htok_a, Htok_proj⟩
  have htok_one : e_pin.tokOf γt q_old.half (L ℓ_old) = tok γt 1 ℓ_phys := by
    dsimp only [tok, subpinShrTok]; rw [Qp.one_mul]
  have hsplit : tok γt 1 ℓ_phys ⊣⊢@{IProp GF} tok γt q_loan ℓ_phys ∗ tok γt q_bor ℓ_phys := by
    rw [← hq]; exact (hfrac γt ℓ_phys).fractional q_loan q_bor
  icases hsplit.mp $$ [Htok_a] with ⟨Hloan, Hbor⟩
  · rw [← htok_one]; iexact Htok_a
  have hcongr_vin : ownValLoanFracCore env L Γ Γ_symB S γt false F_in v_in innerTy u_in ⊢@{IProp GF}
      ownValLoanFracCore env L' Γ Γ_symB' S' γt false F_in v_in innerTy u_in := by
    refine (ownValLoanFracCore_congr_ctx env γt false
      (fun ℓ' hl => by
        have hne' : ℓ' ≠ ℓ := fun heq => by subst heq; rw [hfresh_vin] at hl; cases hl
        simp [L', hne'])
      (fun _ _ => rfl)
      (fun s hs => by rw [ovs_containsSymB_false_of_hasNoSymB v_in hnoSymB s] at hs; cases hs)
      (fun s _ hs => by rw [ovs_containsSymB_false_of_hasNoSymB v_in hnoSymB s] at hs; cases hs)
      (fun ℓ' ho => by
        have hne_l : ℓ' ≠ ℓ := by
          intro heq; subst heq
          have hl := ho.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
          rw [hfresh_vin] at hl; cases hl
        have hL'_eq : L' ℓ' = L ℓ' := by simp [L', hne_l]
        have hne_p : L' ℓ' ≠ ℓ_phys := by
          intro heq; rw [hL'_eq] at heq; exact hfresh (heq ▸ hfresh_vin_S ℓ' ho)
        rw [hL'_eq]; exact (ShrLoanPin.get?_insertCompound_ne S (by rw [← hL'_eq]; exact hne_p)
          u_in false tok hfrac).symm)
      (fun _ _ => rfl)).1
  have hcongr_sub : OwnSymBInner env L Γ Γ_symB S γt sub v_in innerTy ⊢@{IProp GF}
      OwnSymBInner env L' Γ Γ_symB' S' γt sub v_in innerTy := by
    refine (OwnSymBInner_congr_ctx env γt sub v_in innerTy
      (fun ℓ' hl => by
        have hne' : ℓ' ≠ ℓ := fun heq => by subst heq; rw [hfresh_sub] at hl; cases hl
        simp [L', hne'])
      (fun _ _ => rfl)
      (fun ℓ' ho => by
        rcases ho with h1 | h2
        · rw [symBInnerSnap_containsLoanShr_false ℓ' sub] at h1; cases h1
        · have hne_l : ℓ' ≠ ℓ := by
            intro heq; subst heq
            have hl := SymBInnerSnap.containsLoan_of_containsBorrowShrRes h2
            rw [hfresh_sub] at hl; cases hl
          have hL'_eq : L' ℓ' = L ℓ' := by simp [L', hne_l]
          have hne_p : L' ℓ' ≠ ℓ_phys := by
            intro heq; rw [hL'_eq] at heq; exact hfresh (heq ▸ hfresh_sub_S ℓ' h2)
          rw [hL'_eq]; exact (ShrLoanPin.get?_insertCompound_ne S (by rw [← hL'_eq]; exact hne_p)
            u_in false tok hfrac).symm)).1
  ihave Hin' := hcongr_vin $$ Hin
  ihave Hsub' := hcongr_sub $$ Hsub
  isplitr; · ipureintro; exact ⟨hfresh, ⟨ℓ_w, hv⟩⟩
  isplitr; · iexact Haddr
  isplitl [Hbor]
  · have hbor_nat := OwnValLoanFrac_borrowShr_of_native env L' Γ Γ_symB' S' γt F' ℓ innerTy ρ innerTy hq' hp'
    rw [hL'_self] at hbor_nat
    iapply hbor_nat
    dsimp only [ShrLoanPinEntry.tokOf]; iexact Hbor
  isplitl [Hloan]; · iexact Hloan
  isplitl [Htok_proj]; · iexact Htok_proj
  rw [SymVal.mkSym, hb_in]; simp only [↓reduceIte]
  iapply (OwnValLoanFrac_symB_of_get?_iff env L' Γ Γ_symB' S' γt F_in_arg σ_in innerTy innerTy u_in
    (SymBValEnv.get?_insert_self (Γ_symB.insert σ e_half) σ_in e_in)).mpr
  dsimp only [e_in]
  iframe Hin' Hsub'

/-- Local nested-borrow `expandSymRefShr` (`[P1-1]` for `valToSymB`-coarsened `&'a &'b T` or
    `&'a &'a T` with `e.inner = .none`): splits an external/local `OwnValLoanFrac ... F_in v_in` 50/50
    into `σ_in ↦ ⟨v_in, innerTy, F_in.half, ..., .none⟩` (under sub-pinned `ℓ_phys`, `ownsSnap = false`)
    and `OwnValLoanFrac ... F_in.half v_in innerTy u_in` (`e_half.inner := .none`). -/
theorem OwnValLoanFrac_expandSymRefShr_subpin_local_nested (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F F' F_in_arg F_in : BorShrFracMap)
    (σ σ_in : SymId) (ρ : RegionVar) (innerTy ty_b : SymTy) (ℓ ℓ_old : LLBC.Loan)
    (L_phys : List LLBC.Loan) (p' : MrPlace) (v_llbc u_in : LLBCVal)
    (q_loan q_bor : Qp) (hq : q_loan + q_bor = 1) (E : CoPset)
    {e : SymBValEntry} {e_pin : ShrLoanPinEntry T GF Eff pc} {q_old : Qp} {v_in : SymVal}
    (_hne : σ_in ≠ σ) (hb_in : innerTy.hasBorrows = true)
    (hget : Γ_symB.get? σ = some e) (he : e.valSym = .borrowShr ℓ_old ty_b)
    (hnoIn : e.inner = .none)
    (hnoSymB : v_in.hasNoSymB = true) (hnoLoans : v_in.hasLoans = false) (hcanMove : v_in.canMove = true)
    (hfresh_vin : v_in.containsLoan ℓ = false)
    (hfresh_vin_S : ∀ ℓ', (v_in.containsLoanShr ℓ' = true ∨ v_in.containsBorrowShrRes ℓ' = true) →
      L ℓ' ∈ L_phys)
    (hp : S.get? (L ℓ_old) = some e_pin) (hq_old : e.fracMap.get? [] ℓ_old = some q_old)
    (hq' : F'.get? [] ℓ = some q_bor)
    (hsplit_in : OwnValLoanFrac env L Γ Γ_symB S γt F_in v_in innerTy u_in ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F_in.half v_in innerTy u_in ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F_in.half v_in innerTy u_in) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.symB σ (.ref ρ innerTy .Shared))
        (.ref ρ innerTy .Shared) v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F_in v_in innerTy u_in ⊢@{IProp GF}
      |={E}=> ∃ ℓ_phys : LLBC.Loan,
        let L' := fun ℓ' => if ℓ' == ℓ then ℓ_phys else L ℓ'
        let tok := subpinShrTok e_pin q_old.half (L ℓ_old)
        let S' := S.insertCompound ℓ_phys u_in false tok
          (subpinShrTok_fractional e_pin q_old.half (L ℓ_old))
        let e_half : SymBValEntry := { e with fracMap := e.fracMap.half, inner := .none }
        let e_in : SymBValEntry := ⟨v_in, innerTy, F_in.half, hnoSymB, hnoLoans, hcanMove, .none⟩
        let Γ_symB' := (Γ_symB.insert σ e_half).insert σ_in e_in
        iprop(⌜ℓ_phys ∉ L_phys ∧ ∃ ℓ_w, v_llbc = .borrowShr ℓ_w⌝ ∗
          (ℓ_phys ↦addr p') ∗
          OwnValLoanFrac env L' Γ Γ_symB' S' γt F' (.borrowShr ℓ innerTy)
            (.ref ρ innerTy .Shared) (.borrowShr ℓ_phys) ∗
          tok γt q_loan ℓ_phys ∗
          e_pin.tokOf γt q_old.half (L ℓ_old) ∗
          OwnValLoanFrac env L' Γ Γ_symB' S' γt F_in_arg (SymVal.mkSym σ_in innerTy) innerTy u_in ∗
          OwnValLoanFrac env L' Γ Γ_symB' S' γt F_in.half v_in innerTy u_in) := by
  iintro ⟨H, Hin⟩
  icases (OwnValLoanFrac_symB_of_get?_none_iff env L Γ Γ_symB S γt F σ (.ref ρ innerTy .Shared)
      (.ref ρ innerTy .Shared) v_llbc hget hnoIn).mp $$ H with Hval
  ihave Hval' : OwnValLoanFrac env L Γ Γ_symB S γt e.fracMap (.borrowShr ℓ_old ty_b)
      (.ref ρ innerTy .Shared) v_llbc $$ [Hval]
  · iapply (ownValLoanFracCore_false_iff_of_noBorrowMut env L Γ Γ_symB S γt e.fracMap (.borrowShr ℓ_old ty_b)
      (.ref ρ innerTy .Shared) v_llbc (by simp [SymVal.hasNoSymB]) (fun _ => by simp [SymVal.containsBorrowMut])).mp
    rw [← he]; iexact Hval
  icases (OwnValLoanFrac_borrowShr_iff env L Γ Γ_symB S γt e.fracMap ℓ_old ty_b ρ innerTy
      v_llbc hq_old hp).mp $$ Hval' with ⟨%ℓ_w, %hv, _, Htok⟩
  have hall : ⊢@{IProp GF} |={E}=> ∃ ℓ_phys : LLBC.Loan, ⌜ℓ_phys ∉ L_phys⌝ ∗ (ℓ_phys ↦addr p') :=
    (loanAddrTok_alloc_cofinite (GF := GF) L_phys p').trans (ovsBupd_to_fupd E _)
  imod hall with ⟨%ℓ_phys, %hfresh, #Haddr⟩
  imodintro
  iexists ℓ_phys
  let L' := fun ℓ' => if ℓ' == ℓ then ℓ_phys else L ℓ'
  let tok := subpinShrTok e_pin q_old.half (L ℓ_old)
  let hfrac := subpinShrTok_fractional e_pin q_old.half (L ℓ_old)
  let S' := S.insertCompound ℓ_phys u_in false tok hfrac
  let e_half : SymBValEntry := { e with fracMap := e.fracMap.half, inner := .none }
  let e_in : SymBValEntry := ⟨v_in, innerTy, F_in.half, hnoSymB, hnoLoans, hcanMove, .none⟩
  let Γ_symB' := (Γ_symB.insert σ e_half).insert σ_in e_in
  have hL'_self : L' ℓ = ℓ_phys := by simp [L']
  have hp' : S'.get? (L' ℓ) = some (.compound u_in false tok hfrac) := by
    rw [hL'_self]; exact ShrLoanPin.get?_insertCompound_self S ℓ_phys u_in false tok hfrac
  icases (e_pin.tokOf_half γt q_old (L ℓ_old)).mp $$ Htok with ⟨Htok_a, Htok_proj⟩
  have htok_one : e_pin.tokOf γt q_old.half (L ℓ_old) = tok γt 1 ℓ_phys := by
    dsimp only [tok, subpinShrTok]; rw [Qp.one_mul]
  have hsplit : tok γt 1 ℓ_phys ⊣⊢@{IProp GF} tok γt q_loan ℓ_phys ∗ tok γt q_bor ℓ_phys := by
    rw [← hq]; exact (hfrac γt ℓ_phys).fractional q_loan q_bor
  icases hsplit.mp $$ [Htok_a] with ⟨Hloan, Hbor⟩
  · rw [← htok_one]; iexact Htok_a
  icases hsplit_in $$ Hin with ⟨Hin1, Hin2⟩
  have hcongr_vin : OwnValLoanFrac env L Γ Γ_symB S γt F_in.half v_in innerTy u_in ⊢@{IProp GF}
      OwnValLoanFrac env L' Γ Γ_symB' S' γt F_in.half v_in innerTy u_in := by
    refine (OwnValLoanFrac_congr_ctx env γt
      (fun ℓ' hl => by
        have hne' : ℓ' ≠ ℓ := fun heq => by subst heq; rw [hfresh_vin] at hl; cases hl
        simp [L', hne'])
      (fun _ _ => rfl)
      (fun s hs => by rw [ovs_containsSymB_false_of_hasNoSymB v_in hnoSymB s] at hs; cases hs)
      (fun s _ hs => by rw [ovs_containsSymB_false_of_hasNoSymB v_in hnoSymB s] at hs; cases hs)
      (fun ℓ' ho => by
        have hne_l : ℓ' ≠ ℓ := by
          intro heq; subst heq
          have hl := ho.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
          rw [hfresh_vin] at hl; cases hl
        have hL'_eq : L' ℓ' = L ℓ' := by simp [L', hne_l]
        have hne_p : L' ℓ' ≠ ℓ_phys := by
          intro heq; rw [hL'_eq] at heq; exact hfresh (heq ▸ hfresh_vin_S ℓ' ho)
        rw [hL'_eq]; exact (ShrLoanPin.get?_insertCompound_ne S (by rw [← hL'_eq]; exact hne_p)
          u_in false tok hfrac).symm)
      (fun _ _ => rfl)).1
  ihave Hin1' := hcongr_vin $$ Hin1
  ihave Hin2' := hcongr_vin $$ Hin2
  isplitr; · ipureintro; exact ⟨hfresh, ⟨ℓ_w, hv⟩⟩
  isplitr; · iexact Haddr
  isplitl [Hbor]
  · have hbor_nat := OwnValLoanFrac_borrowShr_of_native env L' Γ Γ_symB' S' γt F' ℓ innerTy ρ innerTy hq' hp'
    rw [hL'_self] at hbor_nat
    iapply hbor_nat
    dsimp only [ShrLoanPinEntry.tokOf]; iexact Hbor
  isplitl [Hloan]; · iexact Hloan
  isplitl [Htok_proj]; · iexact Htok_proj
  isplitl [Hin1']
  · rw [SymVal.mkSym, hb_in]; simp only [↓reduceIte]
    iapply (OwnValLoanFrac_symB_of_get?_none_iff env L' Γ Γ_symB' S' γt F_in_arg σ_in innerTy innerTy u_in
      (SymBValEnv.get?_insert_self (Γ_symB.insert σ e_half) σ_in e_in) rfl).mpr
    dsimp only [e_in]
    iapply (OwnValLoanFrac_to_core_false env L' Γ Γ_symB' S' γt F_in.half v_in innerTy u_in hnoSymB)
    iexact Hin1'
  · iexact Hin2'

/-- Placed sub-pinning `expandSymRefShr` on `OwnValPlace` (`[P1-4]`), splitting `q_old` into
    `q_old.half` (`Γ_symB' := Γ_symB.insert σ e_half` + `e_pin.tokOf γt q_old.half`) and
    `subpinShrTok e_pin q_old.half` across `q_loan + q_bor = 1`. -/
theorem OwnValPlace_expandSymRefShr (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F F' : BorShrFracMap) (p : MrPlace)
    (σ : SymId) (ρ : RegionVar) (innerTy ty_b : SymTy) (ℓ ℓ_old : LLBC.Loan)
    (refPolyTy innerPolyTy : PolyTyId) (L_phys : List LLBC.Loan) (v_llbc : LLBCVal)
    (q_loan q_bor : Qp) (hq : q_loan + q_bor = 1) (E : CoPset)
    {e : SymBValEntry} {e_pin : ShrLoanPinEntry T GF Eff pc} {q_old : Qp} {rty : ResolvedTy}
    (hget : Γ_symB.get? σ = some e) (he : e.valSym = .borrowShr ℓ_old ty_b)
    (hnoIn : e.inner = .none)
    (hp : S.get? (L ℓ_old) = some e_pin) (hq_old : e.fracMap.get? [] ℓ_old = some q_old)
    (hq' : F'.get? [] ℓ = some q_bor)
    (hpr : env.hκ.toInstCtx.resolvePoly? refPolyTy false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle refPolyTy = .ok (.Ref .Immutable innerPolyTy)) :
    OwnValPlace env L Γ Γ_symB S γt F p (.symB σ (.ref ρ innerTy .Shared))
        (.ref ρ innerTy .Shared) refPolyTy v_llbc ⊢@{IProp GF}
      |={E}=> ∃ (ℓ_phys : LLBC.Loan) (p' : MrPlace),
        let L' := fun ℓ' => if ℓ' == ℓ then ℓ_phys else L ℓ'
        let tok := subpinShrTok e_pin q_old.half (L ℓ_old)
        let S' := S.insertCompound ℓ_phys e_pin.valLlbc true tok
          (subpinShrTok_fractional e_pin q_old.half (L ℓ_old))
        let e_half : SymBValEntry := { e with fracMap := e.fracMap.half }
        let Γ_symB' := Γ_symB.insert σ e_half
        iprop(⌜ℓ_phys ∉ L_phys ∧ ∃ ℓ_w, v_llbc = .borrowShr ℓ_w⌝ ∗
          (ℓ_phys ↦addr p') ∗
          OwnValPlace env L' Γ Γ_symB' S' γt F' p (.borrowShr ℓ innerTy)
            (.ref ρ innerTy .Shared) refPolyTy (.borrowShr ℓ_phys) ∗
          tok γt q_loan ℓ_phys ∗
          e_pin.tokOf γt q_old.half (L ℓ_old)) := by
  unfold OwnValPlace
  iintro ⟨Hfrac, Hpl⟩
  icases (OwnValLoanFrac_symB_of_get?_none_iff env L Γ Γ_symB S γt F σ (.ref ρ innerTy .Shared)
      (.ref ρ innerTy .Shared) v_llbc hget hnoIn).mp $$ Hfrac with Hval
  ihave Hval' : OwnValLoanFrac env L Γ Γ_symB S γt e.fracMap (.borrowShr ℓ_old ty_b)
      (.ref ρ innerTy .Shared) v_llbc $$ [Hval]
  · iapply (ownValLoanFracCore_false_iff_of_noBorrowMut env L Γ Γ_symB S γt e.fracMap (.borrowShr ℓ_old ty_b)
      (.ref ρ innerTy .Shared) v_llbc (by simp [SymVal.hasNoSymB]) (fun _ => by simp [SymVal.containsBorrowMut])).mp
    rw [← he]; iexact Hval
  icases (OwnValLoanFrac_borrowShr_iff env L Γ Γ_symB S γt e.fracMap ℓ_old ty_b ρ innerTy
      v_llbc hq_old hp).mp $$ Hval' with ⟨%ℓ_w, %hv, _, Htok⟩
  subst hv
  rw [ownValPlace_refShr env.hκ.toInstCtx hpr hgp γt p (by simp) (by simp [LLBCVal.hasOuterLoan])]
  icases Hpl with ⟨%ℓ₀, %p', %hℓ, Hpts, _⟩
  obtain rfl := LLBCVal.borrowShr.inj hℓ
  have hall : ⊢@{IProp GF} |={E}=> ∃ ℓ_phys : LLBC.Loan, ⌜ℓ_phys ∉ L_phys⌝ ∗ (ℓ_phys ↦addr p') :=
    (loanAddrTok_alloc_cofinite (GF := GF) L_phys p').trans (ovsBupd_to_fupd E _)
  imod hall with ⟨%ℓ_phys, %hfresh, #Haddr⟩
  imodintro
  iexists ℓ_phys, p'
  let L' := fun ℓ' => if ℓ' == ℓ then ℓ_phys else L ℓ'
  let tok := subpinShrTok e_pin q_old.half (L ℓ_old)
  let hfrac := subpinShrTok_fractional e_pin q_old.half (L ℓ_old)
  let S' := S.insertCompound ℓ_phys e_pin.valLlbc true tok hfrac
  let e_half : SymBValEntry := { e with fracMap := e.fracMap.half }
  let Γ_symB' := Γ_symB.insert σ e_half
  have hL'_self : L' ℓ = ℓ_phys := by simp [L']
  have hp' : S'.get? (L' ℓ) = some (.compound e_pin.valLlbc true tok hfrac) := by
    rw [hL'_self]; exact ShrLoanPin.get?_insertCompound_self S ℓ_phys e_pin.valLlbc true tok hfrac
  icases (e_pin.tokOf_half γt q_old (L ℓ_old)).mp $$ Htok with ⟨Htok_a, Htok_proj⟩
  have htok_one : e_pin.tokOf γt q_old.half (L ℓ_old) = tok γt 1 ℓ_phys := by
    dsimp only [tok, subpinShrTok]; rw [Qp.one_mul]
  have hsplit : tok γt 1 ℓ_phys ⊣⊢@{IProp GF} tok γt q_loan ℓ_phys ∗ tok γt q_bor ℓ_phys := by
    rw [← hq]; exact (hfrac γt ℓ_phys).fractional q_loan q_bor
  icases hsplit.mp $$ [Htok_a] with ⟨Hloan, Hbor⟩
  · rw [← htok_one]; iexact Htok_a
  isplitr; · ipureintro; exact ⟨hfresh, ⟨ℓ_w, rfl⟩⟩
  isplitr; · iexact Haddr
  isplitl [Hbor Hpts]
  · isplitl [Hbor]
    · have hbor_nat := OwnValLoanFrac_borrowShr_of_native env L' Γ Γ_symB' S' γt F' ℓ innerTy ρ innerTy hq' hp'
      rw [hL'_self] at hbor_nat
      iapply hbor_nat
      dsimp only [ShrLoanPinEntry.tokOf]; iexact Hbor
    · rw [ownValPlace_refShr env.hκ.toInstCtx hpr hgp γt p (by simp) (by simp [LLBCVal.hasOuterLoan])]
      iexists ℓ_phys, p'; isplitr; · ipureintro; rfl
      iframe Hpts Haddr
  iframe Hloan Htok_proj

/-- Cofinite-allocating 1-step unsizing bridge for `&[T; N] → &[T]` (`EvalRval.unsizeArrayShr`),
    allocating fresh derived wide physical loan `ℓ_w ∉ L_phys` at `p_wide`. -/
theorem OwnValLoanFrac_unsize_array_to_slice_shr_alloc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (ty_b ty_b' : SymTy) (ρ ρ' : RegionVar) (elemTy : SymTy) (N : Nat)
    (p_thin : MrPlace) (L_phys : List LLBC.Loan) (E : CoPset)
    (hunsized : isUnsizedTarget env (.slice elemTy) = true)
    (hmeta : p_thin.ptr.metadata = none)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat N) = true)
    (harr_pin : ∀ e, S.get? (L ℓ) = some e → ∃ vs, e.valLlbc = .array vs ∧ vs.length = N) :
    let p_wide : MrPlace :=
      { ptr := ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N)))
        aligned := p_thin.aligned }
    (L ℓ ↦addr p_thin) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) (.ref ρ (.array elemTy N) .Shared)
        (.borrowShr (L ℓ)) ⊢@{IProp GF}
      |={E}=> ∃ ℓ_w : LLBC.Loan,
        ⌜ℓ_w ∉ L_phys⌝ ∗ (ℓ_w ↦addr p_wide) ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b') (.ref ρ' (.slice elemTy) .Shared)
          (.borrowShr ℓ_w) := by
  intro p_wide
  iintro ⟨#Haddr_thin, Hfrac⟩
  have hall : ⊢@{IProp GF} |={E}=> ∃ ℓ_w : LLBC.Loan, ⌜ℓ_w ∉ L_phys⌝ ∗ (ℓ_w ↦addr p_wide) :=
    (loanAddrTok_alloc_cofinite (GF := GF) L_phys p_wide).trans (ovsBupd_to_fupd E _)
  imod hall with ⟨%ℓ_w, %hfresh, #Haddr_wide⟩
  imodintro
  iexists ℓ_w
  isplitr; · ipureintro; exact hfresh
  isplitr; · iexact Haddr_wide
  iapply (OwnValLoanFrac_unsize_array_to_slice_shr env L Γ Γ_symB S γt F ℓ ℓ_w ty_b ty_b'
    ρ ρ' elemTy N p_thin p_wide hunsized hmeta rfl rfl husize harr_pin)
  iframe Haddr_thin Haddr_wide Hfrac

/-- Cofinite-allocating 1-step unsizing bridge for two-phase `&two-phase mut [T; N] → &two-phase mut [T]`
    (`EvalRval.unsizeArrayRes`, `[P2-1]`), allocating fresh derived wide physical loan `ℓ_w ∉ L_phys`
    at `p_wide`. -/
theorem OwnValLoanFrac_unsize_array_to_slice_res_alloc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (ty_b ty_b' : SymTy) (ρ ρ' : RegionVar) (elemTy : SymTy) (N : Nat)
    (p_thin : MrPlace) (L_phys : List LLBC.Loan) (E : CoPset)
    (hunsized : isUnsizedTarget env (.slice elemTy) = true)
    (hmeta : p_thin.ptr.metadata = none)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat N) = true)
    (harr_pin : ∀ e, S.get? (L ℓ) = some e → ∃ vs, e.valLlbc = .array vs ∧ vs.length = N) :
    let p_wide : MrPlace :=
      { ptr := ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N)))
        aligned := p_thin.aligned }
    (L ℓ ↦addr p_thin) ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b) (.ref ρ (.array elemTy N) .Mut)
        (.borrowRes (L ℓ)) ⊢@{IProp GF}
      |={E}=> ∃ ℓ_w : LLBC.Loan,
        ⌜ℓ_w ∉ L_phys⌝ ∗ (ℓ_w ↦addr p_wide) ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowRes ℓ ty_b') (.ref ρ' (.slice elemTy) .Mut)
          (.borrowRes ℓ_w) := by
  intro p_wide
  iintro ⟨#Haddr_thin, Hfrac⟩
  have hall : ⊢@{IProp GF} |={E}=> ∃ ℓ_w : LLBC.Loan, ⌜ℓ_w ∉ L_phys⌝ ∗ (ℓ_w ↦addr p_wide) :=
    (loanAddrTok_alloc_cofinite (GF := GF) L_phys p_wide).trans (ovsBupd_to_fupd E _)
  imod hall with ⟨%ℓ_w, %hfresh, #Haddr_wide⟩
  imodintro
  iexists ℓ_w
  isplitr; · ipureintro; exact hfresh
  isplitr; · iexact Haddr_wide
  iapply (OwnValLoanFrac_unsize_array_to_slice_res env L Γ Γ_symB S γt F ℓ ℓ_w ty_b ty_b'
    ρ ρ' elemTy N p_thin p_wide hunsized hmeta rfl rfl husize harr_pin)
  iframe Haddr_thin Haddr_wide Hfrac

/-- Cofinite-allocating 1-step unsizing bridge for `&mut [T; N] → &mut [T]` (`EvalRval.unsizeArrayMut`),
    allocating fresh derived wide physical loan `ℓ_w ∉ L_phys` at `p_wide`. -/
theorem OwnValLoanFrac_unsize_array_to_slice_mut_alloc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (elemTy_v elemTy : SymTy) (es : List SymVal) (N : Nat)
    (ρ ρ' : RegionVar) (p_thin : MrPlace) (v_in : LLBCVal)
    (L_phys : List LLBC.Loan) (E : CoPset)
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
    (hmeta : p_thin.ptr.metadata = none) :
    let p_wide : MrPlace :=
      { ptr := ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N)))
        aligned := p_thin.aligned }
    (L ℓ ↦addr p_thin) ∗
      ownValPlace env.hκ.toInstCtx γt p_thin arrPty v_in ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ (.array elemTy_v es))
        (.ref ρ (.array elemTy N) .Mut) (.borrowMut (L ℓ) v_in) ⊢@{IProp GF}
      |={E}=> ∃ ℓ_w : LLBC.Loan,
        ⌜ℓ_w ∉ L_phys⌝ ∗ (ℓ_w ↦addr p_wide) ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ (.slice elemTy_v es))
          (.ref ρ' (.slice elemTy) .Mut) (.borrowRes ℓ_w) := by
  intro p_wide
  iintro ⟨#Haddr_thin, Harr_pl, Hfrac⟩
  have hall : ⊢@{IProp GF} |={E}=> ∃ ℓ_w : LLBC.Loan, ⌜ℓ_w ∉ L_phys⌝ ∗ (ℓ_w ↦addr p_wide) :=
    (loanAddrTok_alloc_cofinite (GF := GF) L_phys p_wide).trans (ovsBupd_to_fupd E _)
  imod hall with ⟨%ℓ_w, %hfresh, #Haddr_wide⟩
  imodintro
  iexists ℓ_w
  isplitr; · ipureintro; exact hfresh
  isplitr; · iexact Haddr_wide
  iapply (OwnValLoanFrac_unsize_array_to_slice_mut env L Γ Γ_symB S γt F ℓ ℓ_w elemTy_v elemTy
    es N ρ ρ' p_thin p_wide v_in br hsized_arr hsem hunsized hres_arr hgp hres_elem harr hsliceTy
    hOwnEquiv hnz husize hmeta rfl rfl)
  iframe Haddr_wide Haddr_thin Harr_pl Hfrac

end SymbolicCoarseningAndExpansion

end Aeneas.IrisWP
