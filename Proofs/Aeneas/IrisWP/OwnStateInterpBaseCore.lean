/-
  Wave-3A Core `CharonStateCtx`, Complement Token Bag, `LUpd` Slot Focusers, &
  Shared-Loan Ledger/Reserve Bridges (`Aeneas.IrisWP.OwnStateInterpBaseCore`,
  companion to `OwnStateInterpBase`).
-/
import Proofs.Aeneas.IrisWP.OwnStateCore
import Proofs.Aeneas.IrisWP.OwnStateFrame
import Proofs.Aeneas.IrisWP.OwnStateAbsBase
import Proofs.Aeneas.IrisWP.OwnStateSpecs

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

/-! ## Section 1: `CharonStateCtx` & `ComplSymsTokBag` -/

section CtxAndComplBag

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Fixed function-body verification context (`Type 2`) for `CharonStateInterp`.
    `anonTy? : LLBC.Unnamed → Option SymTy` lives in `CharonStateWit` so fresh anonymous
    slots can extend it dynamically. -/
structure CharonStateCtx (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T) (krate : Crate) (fd : FunDecl) : Type 2 where
  opaqueAdts : List TypeDeclId := []
  ext        : ExtSigEnv := {}
  env        : HiTypeEnv T GF Eff pc
  henv_krate : env.krate = krate
  ctx        : PolyTyCtx Eff krate fd
  bridge     : HiCarrierBridge env ctx
  sglob      : StaticGlobalEnv T GF Eff pc
  sglobSig   : StaticGlobalSig Eff krate fd ctx
  MSpecs     : LLBCThreadId → MagicSpecs GF Eff
  localTy?   : LocalId → Option SymTy
  localPty?  : LocalId → Option PolyTyId
  argCount   : Nat
  dropRoot?  : Option (DropGlueRootSlotCfg env) := none

/-- Per-entry `.erased`-region shared-loan token bag for a completed `.symB` entry `σ ∈ complSyms`,
    paired 1-for-1 with `OwnStateCore.complSymsShrFracSum`. -/
noncomputable def ComplSymTokEntry (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (σ : SymId) : IProp GF :=
  match Γ_symB.get? σ with
  | some e =>
    iprop(typedValShrTokBag krate L S γt [.erased] e.fracMap e.valSym e.origTy ∗
      symBInnerTokBag krate L S γt [.erased] e)
  | none => iprop(emp)

/-- List-level `.erased`-region complement shared-loan token bag over `complSyms : List SymId`,
    paired 1-for-1 with `OwnStateCore.complSymsShrFracSum`. -/
noncomputable def ComplSymsTokBag (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (complSyms : List SymId) : IProp GF :=
  iprop([∗list] σ ∈ complSyms, ComplSymTokEntry krate L Γ_symB S γt σ)

theorem ComplSymsTokBag_nil (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ComplSymsTokBag krate L Γ_symB S γt [] ⊣⊢@{IProp GF} emp := by
  unfold ComplSymsTokBag; exact BigSepL.bigSepL_nil

theorem ComplSymsTokBag_cons (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (σ : SymId) (complSyms : List SymId) :
    ComplSymsTokBag krate L Γ_symB S γt (σ :: complSyms) ⊣⊢@{IProp GF}
      ComplSymTokEntry krate L Γ_symB S γt σ ∗
        ComplSymsTokBag krate L Γ_symB S γt complSyms := by
  unfold ComplSymsTokBag; exact BigSepL.bigSepL_cons

theorem ComplSymsTokBag_append (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (cs₁ cs₂ : List SymId) :
    ComplSymsTokBag krate L Γ_symB S γt (cs₁ ++ cs₂) ⊣⊢@{IProp GF}
      ComplSymsTokBag krate L Γ_symB S γt cs₁ ∗
        ComplSymsTokBag krate L Γ_symB S γt cs₂ := by
  unfold ComplSymsTokBag; exact BigSepL.bigSepL_append

theorem ComplSymsTokBag_perm (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {cs₁ cs₂ : List SymId} (hp : cs₁.Perm cs₂) :
    ComplSymsTokBag krate L Γ_symB S γt cs₁ ⊣⊢@{IProp GF}
      ComplSymsTokBag krate L Γ_symB S γt cs₂ := by
  unfold ComplSymsTokBag; exact BigSepL.bigSepL_perm hp

theorem ComplSymTokEntry_congr_env (krate : Crate)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ_symB₁ Γ_symB₂ : SymBValEnv}
    {S₁ S₂ : ShrLoanPin T GF Eff pc} (γt : LLBCThreadId) (σ : SymId)
    (hΓ : Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hExt : ∀ entry, Γ_symB₁.get? σ = some entry →
      ∀ ℓ, (entry.valSym.containsBorrowShrRes ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
        L₁ ℓ = L₂ ℓ ∧ S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) :
    ComplSymTokEntry krate L₁ Γ_symB₁ S₁ γt σ =
      ComplSymTokEntry krate L₂ Γ_symB₂ S₂ γt σ := by
  unfold ComplSymTokEntry
  cases hget : Γ_symB₁.get? σ with
  | none => rw [← hΓ, hget]
  | some entry =>
    rw [← hΓ, hget]; dsimp only
    rw [typedValShrTokBag_congr krate γt [.erased] entry.fracMap entry.valSym entry.origTy
        (fun ℓ h => hExt entry hget ℓ (Or.inl h)),
      symBInnerTokBag_congr krate γt [.erased] entry
        (fun ℓ h => hExt entry hget ℓ (Or.inr h))]

theorem ComplSymsTokBag_congr_env (krate : Crate)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ_symB₁ Γ_symB₂ : SymBValEnv}
    {S₁ S₂ : ShrLoanPin T GF Eff pc} (γt : LLBCThreadId) (complSyms : List SymId)
    (hΓ : ∀ σ ∈ complSyms, Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hExt : ∀ σ ∈ complSyms, ∀ entry, Γ_symB₁.get? σ = some entry →
      ∀ ℓ, (entry.valSym.containsBorrowShrRes ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
        L₁ ℓ = L₂ ℓ ∧ S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) :
    ComplSymsTokBag krate L₁ Γ_symB₁ S₁ γt complSyms ⊣⊢@{IProp GF}
      ComplSymsTokBag krate L₂ Γ_symB₂ S₂ γt complSyms := by
  induction complSyms with
  | nil => exact (ComplSymsTokBag_nil ..).trans (ComplSymsTokBag_nil ..).symm
  | cons σ rest ih =>
    refine (ComplSymsTokBag_cons ..).trans ?_
    refine .trans ?_ (ComplSymsTokBag_cons ..).symm
    have hhd := ComplSymTokEntry_congr_env krate γt σ (hΓ σ (.head _)) (hExt σ (.head _))
    exact BI.sep_congr (hhd ▸ .rfl)
      (ih (fun s hs => hΓ s (.tail _ hs)) (fun s hs => hExt s (.tail _ hs)))

theorem osib_substLoan_loan_eq {L L' : LLBC.Loan → LLBC.Loan} {ℓ_new ℓ_old ℓ : LLBC.Loan}
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ', ℓ' ≠ ℓ_new → L' ℓ' = L ℓ')
    (hne : ℓ ≠ ℓ_new) : L' (if ℓ == ℓ_old then ℓ_new else ℓ) = L ℓ := by
  by_cases h : ℓ = ℓ_old
  · subst h; simp [hL_new]
  · simp [beq_false_of_ne h, hL_ne ℓ hne]

theorem osib_map_attach_substLoan (ℓ_new ℓ_old : LLBC.Loan) (fs : List SymVal) :
    (fs.attach.map fun x => x.val.substLoan ℓ_new ℓ_old) = fs.map (SymVal.substLoan ℓ_new ℓ_old) := by
  induction fs with | nil => rfl | cons x xs ih => simp [List.attach_cons]

theorem osib_substLoan_containsSym_iff (ℓ_new ℓ_old : LLBC.Loan) (σ : SymId) :
    ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).containsSym σ = v.containsSym σ := by
  intro v; apply Bool.eq_iff_iff.mpr; constructor <;>
  · induction v using SymVal.ind with
    | sym _ _ | symB _ _ => simp [SymVal.substLoan, SymVal.containsSym]
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [SymVal.substLoan, SymVal.containsSym]; exact ih
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsSym,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h ⊢
      first | (rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩; exact ⟨f, hf, (ih f hf) hc⟩)
            | (rcases h with ⟨f, hf, hc⟩; exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf) hc⟩)
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
      simp [SymVal.substLoan, SymVal.containsSym]

theorem osib_substLoan_containsSymB_iff (ℓ_new ℓ_old : LLBC.Loan) (σ : SymId) :
    ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).containsSymB σ = v.containsSymB σ := by
  intro v; apply Bool.eq_iff_iff.mpr; constructor <;>
  · induction v using SymVal.ind with
    | symB _ _ => simp [SymVal.substLoan, SymVal.containsSymB]
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [SymVal.substLoan, SymVal.containsSymB]; exact ih
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsSymB,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h ⊢
      first | (rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩; exact ⟨f, hf, (ih f hf) hc⟩)
            | (rcases h with ⟨f, hf, hc⟩; exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf) hc⟩)
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
      simp [SymVal.substLoan, SymVal.containsSymB]

theorem osib_substLoan_containsLoanShr (ℓ_new ℓ_old ℓ' : LLBC.Loan) :
    ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).containsLoanShr ℓ' = true →
      ∃ ℓ₀, v.containsLoanShr ℓ₀ = true ∧ ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
  intro v; induction v using SymVal.ind with
  | loanShr ℓ₀ snap ih =>
    intro h; simp only [SymVal.substLoan, SymVal.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with heq | hs
    · exact ⟨ℓ₀, by simp [SymVal.containsLoanShr], by simpa using heq⟩
    · obtain ⟨ℓ₁, h1, he⟩ := ih hs; exact ⟨ℓ₁, by simp [SymVal.containsLoanShr, h1], he⟩
  | box _ ih | borrowMut _ _ ih =>
    intro h; obtain ⟨ℓ₀, h0, he⟩ := ih (by simpa [SymVal.substLoan, SymVal.containsLoanShr] using h)
    exact ⟨ℓ₀, by simpa [SymVal.containsLoanShr] using h0, he⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsLoanShr,
      List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
    rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩; obtain ⟨ℓ₀, h0, he⟩ := ih f hf hc
    exact ⟨ℓ₀, by simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h0⟩, he⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro h; simp [SymVal.substLoan, SymVal.containsLoanShr] at h

theorem osib_containsLoanShr_substLoan (ℓ_new ℓ_old ℓ₀ : LLBC.Loan) :
    ∀ v : SymVal, v.containsLoanShr ℓ₀ = true →
      (v.substLoan ℓ_new ℓ_old).containsLoanShr (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) = true := by
  intro v; induction v using SymVal.ind with
  | loanShr _ _ ih =>
    intro h; simp only [SymVal.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at h
    exact h.elim (fun he => by subst he; simp [SymVal.substLoan, SymVal.containsLoanShr])
      (fun hs => by simp only [SymVal.substLoan, SymVal.containsLoanShr, Bool.or_eq_true]; exact Or.inr (ih hs))
  | box _ ih | borrowMut _ _ ih =>
    intro h; simpa [SymVal.substLoan, SymVal.containsLoanShr] using ih (by simpa [SymVal.containsLoanShr] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hc⟩
    simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsLoanShr,
      List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
    exact ⟨_, ⟨f, hf, rfl⟩, ih f hf hc⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro h; simp [SymVal.containsLoanShr] at h

theorem osib_substLoan_containsBorrowShrRes (ℓ_new ℓ_old ℓ' : LLBC.Loan) :
    ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ' = true →
      ∃ ℓ₀, v.containsBorrowShrRes ℓ₀ = true ∧ ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
  intro v; induction v using SymVal.ind with
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    intro h; exact ⟨ℓ₀, by simp [SymVal.containsBorrowShrRes],
      by simpa [SymVal.substLoan, SymVal.containsBorrowShrRes] using h.symm⟩
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; obtain ⟨ℓ₀, h0, he⟩ := ih (by simpa [SymVal.substLoan, SymVal.containsBorrowShrRes] using h)
    exact ⟨ℓ₀, by simpa [SymVal.containsBorrowShrRes] using h0, he⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsBorrowShrRes,
      List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
    rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩; obtain ⟨ℓ₀, h0, he⟩ := ih f hf hc
    exact ⟨ℓ₀, by simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h0⟩, he⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro h; simp [SymVal.substLoan, SymVal.containsBorrowShrRes] at h

theorem osib_containsBorrowShrRes_substLoan (ℓ_new ℓ_old ℓ₀ : LLBC.Loan) :
    ∀ v : SymVal, v.containsBorrowShrRes ℓ₀ = true →
      (v.substLoan ℓ_new ℓ_old).containsBorrowShrRes (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) = true := by
  intro v; induction v using SymVal.ind with
  | borrowShr _ _ | borrowRes _ _ =>
    intro h; simp only [SymVal.containsBorrowShrRes, beq_iff_eq] at h; subst h
    simp [SymVal.substLoan, SymVal.containsBorrowShrRes]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; simpa [SymVal.substLoan, SymVal.containsBorrowShrRes] using ih (by simpa [SymVal.containsBorrowShrRes] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hc⟩
    simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsBorrowShrRes,
      List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
    exact ⟨_, ⟨f, hf, rfl⟩, ih f hf hc⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro h; simp [SymVal.containsBorrowShrRes] at h

private theorem osib_containsBorrowShrRes_list {fs : List SymVal} {f : SymVal} (hf : f ∈ fs)
    {ℓ : LLBC.Loan} (h : f.containsBorrowShrRes ℓ = true) :
    (fs.attach.any fun ⟨g, _⟩ => g.containsBorrowShrRes ℓ) = true :=
  List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach fs ⟨f, hf⟩, h⟩

theorem osib_containsBorrowShrRes_list_false {ℓ : LLBC.Loan} {fs : List SymVal}
    (hfr : (fs.attach.any fun ⟨f, _⟩ => f.containsBorrowShrRes ℓ) = false) :
    ∀ f ∈ fs, f.containsBorrowShrRes ℓ = false := by
  rw [List.any_eq_false] at hfr
  intro f hf; exact Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

theorem osib_containsLoanShr_list_false {ℓ : LLBC.Loan} {fs : List SymVal}
    (hfr : (fs.attach.any fun ⟨f, _⟩ => f.containsLoanShr ℓ) = false) :
    ∀ f ∈ fs, f.containsLoanShr ℓ = false := by
  rw [List.any_eq_false] at hfr
  intro f hf; exact Bool.eq_false_iff.mpr (hfr ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

theorem osib_substLoan_hasNoSymB (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ v : SymVal, v.hasNoSymB = true → (v.substLoan ℓ_new ℓ_old).hasNoSymB = true := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    intro h; simp [SymVal.substLoan, SymVal.hasNoSymB] at h ⊢
  | symB _ _ => intro h; simp [SymVal.hasNoSymB] at h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; simpa [SymVal.substLoan, SymVal.hasNoSymB] using ih (by simpa [SymVal.hasNoSymB] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
    simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false]
    rintro ⟨_, hm⟩ _; simp only [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
    have hf_no : f.hasNoSymB = true := by
      cases hb : f.hasNoSymB with
      | true => rfl
      | false => have := h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩); simp [hb] at this
    simp [ih f hf hf_no]

theorem osib_substLoan_hasLoans (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ v : SymVal, v.hasLoans = false → (v.substLoan ℓ_new ℓ_old).hasLoans = false := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro _; simp [SymVal.substLoan, SymVal.hasLoans]
  | loanMut _ _ | loanShr _ _ _ => intro h; simp [SymVal.hasLoans] at h
  | box _ ih | borrowMut _ _ ih =>
    intro h; simpa [SymVal.substLoan, SymVal.hasLoans] using ih (by simpa [SymVal.hasLoans] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; rw [SymVal.hasLoans, List.any_eq_false] at h
    simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.hasLoans, List.any_eq_false]
    rintro ⟨_, hm⟩ _; simp only [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
    have hf_nl : f.hasLoans = false := Bool.eq_false_iff.mpr fun ht => by
      have := h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩); simp [ht] at this
    simp [ih f hf hf_nl]

theorem osib_substLoan_canMove (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ v : SymVal, v.canMove = true → (v.substLoan ℓ_new ℓ_old).canMove = true := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ =>
    intro _; simp [SymVal.substLoan, SymVal.canMove]
  | bot _ | ignored _ | loanMut _ _ | loanShr _ _ _ => intro h; simp [SymVal.canMove] at h
  | box _ ih | borrowMut _ _ ih =>
    intro h; simpa [SymVal.substLoan, SymVal.canMove] using ih (by simpa [SymVal.canMove] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; rw [SymVal.canMove, List.all_eq_true] at h
    simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.canMove, List.all_eq_true]
    rintro ⟨_, hm⟩ _; simp only [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
    have hf_cm : f.canMove = true := by simpa using h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩)
    exact ih f hf hf_cm

/-- Rename loan `ℓ_old ↦ ℓ_new` across a `SymBValEntry` (`valSym`, `fracMap`, and `inner`). -/
def _root_.Aeneas.IrisWP.SymBValEntry.substLoan (ℓ_new ℓ_old : LLBC.Loan) (e : SymBValEntry) : SymBValEntry :=
  { valSym := e.valSym.substLoan ℓ_new ℓ_old
    origTy := e.origTy
    fracMap := e.fracMap.renameLoan ℓ_new ℓ_old
    noSymB := osib_substLoan_hasNoSymB ℓ_new ℓ_old e.valSym e.noSymB
    noLoans := osib_substLoan_hasLoans ℓ_new ℓ_old e.valSym e.noLoans
    canMove := osib_substLoan_canMove ℓ_new ℓ_old e.valSym e.canMove
    inner := e.inner.substLoan ℓ_new ℓ_old }

/-- Pointwise `substLoan ℓ_new ℓ_old` over `SymBValEnv`. -/
def _root_.Aeneas.IrisWP.SymBValEnv.substLoan (ℓ_new ℓ_old : LLBC.Loan) (Γ_symB : SymBValEnv) : SymBValEnv :=
  ⟨Γ_symB.map.map fun _ e => e.substLoan ℓ_new ℓ_old⟩

@[simp] theorem _root_.Aeneas.IrisWP.SymBValEnv.get?_substLoan (ℓ_new ℓ_old : LLBC.Loan)
    (Γ_symB : SymBValEnv) (σ : SymId) :
    (Γ_symB.substLoan ℓ_new ℓ_old).get? σ = (Γ_symB.get? σ).map (SymBValEntry.substLoan ℓ_new ℓ_old) := by
  simp [SymBValEnv.get?, SymBValEnv.substLoan, Std.ExtTreeMap.getElem?_map]

mutual
  theorem typedValShrTokBag_substLoan (krate : Crate)
      {L L' : LLBC.Loan → LLBC.Loan} (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (R : List RegionVar) (F : BorShrFracMap) (ℓ_new ℓ_old : LLBC.Loan)
      (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ (v : SymVal) (τ : SymTy),
        v.containsBorrowShrRes ℓ_new = false →
        typedValShrTokBag krate L' S γt R (F.renameLoan ℓ_new ℓ_old) (v.substLoan ℓ_new ℓ_old) τ =
          typedValShrTokBag krate L S γt R F v τ
    | .borrowShr ℓ _, τ, hfr => by
      simp only [SymVal.containsBorrowShrRes, beq_eq_false_iff_ne] at hfr
      have hne : ℓ ≠ ℓ_new := hfr.symm
      rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]; simp only [SymVal.substLoan]
      cases ovsStripPatterns τ with
      | ref _ _ k =>
        cases k with
        | Mut => rfl
        | Shared =>
          dsimp only
          have hL_eq := osib_substLoan_loan_eq hL_new hL_ne hne
          have hF_eq : (F.renameLoan ℓ_new ℓ_old).get? [] (if ℓ == ℓ_old then ℓ_new else ℓ) = F.get? [] ℓ := by
            by_cases h0 : ℓ = ℓ_old <;> simp [h0, BorShrFracMap.renameLoan, hne]
          rw [hL_eq, hF_eq]
      | _ => rfl
    | .box inner, τ, hfr => by
      rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]; simp only [SymVal.substLoan]
      cases ovsStripPatterns τ with
      | box innerTy =>
        have hrn : (F.renameLoan ℓ_new ℓ_old).atInner = F.atInner.renameLoan ℓ_new ℓ_old := rfl
        rw [hrn]
        exact typedValShrTokBag_substLoan krate S γt R F.atInner ℓ_new ℓ_old hL_new hL_ne inner innerTy
          (by simpa [SymVal.containsBorrowShrRes] using hfr)
      | _ => rfl
    | .tuple fs, τ, hfr => by
      rw [SymVal.containsBorrowShrRes] at hfr; have hm := osib_containsBorrowShrRes_list_false hfr
      rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
      cases ovsStripPatterns τ with
      | tuple τs => exact typedValShrTokBagList_substLoan krate S γt R F ℓ_new ℓ_old hL_new hL_ne 0 fs τs hm
      | adt id rs ts cs trs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl
        | some fTys => exact typedValShrTokBagList_substLoan krate S γt R F ℓ_new ℓ_old hL_new hL_ne 0 fs fTys hm
      | _ => rfl
    | .variant tyId vid disc fs, τ, hfr => by
      rw [SymVal.containsBorrowShrRes] at hfr; have hm := osib_containsBorrowShrRes_list_false hfr
      rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
      cases ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => rfl
          | some vTys => exact typedValShrTokBagList_substLoan krate S γt R F ℓ_new ℓ_old hL_new hL_ne 0 fs vTys hm
        · rfl
      | _ => rfl
    | .array _ es, τ, hfr => by
      rw [SymVal.containsBorrowShrRes] at hfr; have hm := osib_containsBorrowShrRes_list_false hfr
      rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]
      simp only [SymVal.substLoan, osib_map_attach_substLoan, List.length_map]
      cases ovsStripPatterns τ with
      | array elemTy' _ => exact typedValShrTokBagList_substLoan krate S γt R F ℓ_new ℓ_old hL_new hL_ne 0 es _ hm
      | _ => rfl
    | .slice _ es, τ, hfr => by
      rw [SymVal.containsBorrowShrRes] at hfr; have hm := osib_containsBorrowShrRes_list_false hfr
      rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]
      simp only [SymVal.substLoan, osib_map_attach_substLoan, List.length_map]
      cases ovsStripPatterns τ with
      | slice elemTy' => exact typedValShrTokBagList_substLoan krate S γt R F ℓ_new ℓ_old hL_new hL_ne 0 es _ hm
      | array elemTy' _ => exact typedValShrTokBagList_substLoan krate S γt R F ℓ_new ℓ_old hL_new hL_ne 0 es _ hm
      | _ => rfl
    | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _ | .boxDerefPtr _ _, _, _
    | .bot _, _, _ | .loanMut _ _, _, _ | .borrowMut _ _, _, _ | .loanShr _ _, _, _
    | .borrowRes _ _, _, _ | .borrowFake _, _, _ | .sym _ _, _, _ | .symB _ _, _, _
    | .ignored _, _, _ => by
      rw [typedValShrTokBag.eq_def, typedValShrTokBag.eq_def]; simp [SymVal.substLoan]
  termination_by v _ _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem typedValShrTokBagList_substLoan (krate : Crate)
      {L L' : LLBC.Loan → LLBC.Loan} (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (R : List RegionVar) (F : BorShrFracMap) (ℓ_new ℓ_old : LLBC.Loan)
      (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy),
        (∀ f ∈ fs, f.containsBorrowShrRes ℓ_new = false) →
        typedValShrTokBagList krate L' S γt R (F.renameLoan ℓ_new ℓ_old) k
            (fs.map (SymVal.substLoan ℓ_new ℓ_old)) τs =
          typedValShrTokBagList krate L S γt R F k fs τs
    | _, [], [], _ | _, [], _ :: _, _ | _, _ :: _, [], _ => by
      simp only [List.map_nil, List.map_cons]
      rw [typedValShrTokBagList.eq_def, typedValShrTokBagList.eq_def]
    | k, f :: fs, t :: ts, hfr => by
      simp only [List.map_cons]
      rw [typedValShrTokBagList.eq_def, typedValShrTokBagList.eq_def]; dsimp only
      have hrn : (F.renameLoan ℓ_new ℓ_old).atIdx k = (F.atIdx k).renameLoan ℓ_new ℓ_old := rfl
      rw [hrn, typedValShrTokBag_substLoan krate S γt R (F.atIdx k) ℓ_new ℓ_old hL_new hL_ne f t (hfr f (.head _)),
          typedValShrTokBagList_substLoan krate S γt R F ℓ_new ℓ_old hL_new hL_ne (k + 1) fs ts (fun g hg => hfr g (.tail _ hg))]
  termination_by _ fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  theorem symBInnerTokBagCore_substLoan (krate : Crate)
      {L L' : LLBC.Loan → LLBC.Loan} (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (R : List RegionVar) (ℓ_new ℓ_old : LLBC.Loan)
      (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        snap.containsBorrowShrRes ℓ_new = false →
        symBInnerTokBagCore krate L' S γt R (snap.substLoan ℓ_new ℓ_old)
            (v_sym.substLoan ℓ_new ℓ_old) τ =
          symBInnerTokBagCore krate L S γt R snap v_sym τ
    | .none, _, _, _ => by simp [SymBInnerSnap.substLoan_none, symBInnerTokBagCore.eq_def]
    | .shr v_in F_in sub _ _ _, _, τ, hfr => by
      rw [SymBInnerSnap.containsBorrowShrRes.eq_def, Bool.or_eq_false_iff] at hfr
      rw [SymBInnerSnap.substLoan.eq_def, symBInnerTokBagCore.eq_def, symBInnerTokBagCore.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | ref _ innerTy k =>
        cases k with
        | Mut => rfl
        | Shared =>
          dsimp only
          rw [typedValShrTokBag_substLoan krate S γt R F_in ℓ_new ℓ_old hL_new hL_ne v_in innerTy hfr.1,
              symBInnerTokBagCore_substLoan krate S γt R ℓ_new ℓ_old hL_new hL_ne sub v_in innerTy hfr.2]
      | _ => rfl
    | .fields ss, v_sym, τ, hfr => by
      have hfr_ss := SymBInnerSnap.containsBorrowShrRes_fields_false hfr
      rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
      have hmap := SymBInnerSnap.map_attach_substLoan ℓ_new ℓ_old ss
      rw [hmap, symBInnerTokBagCore.eq_def, symBInnerTokBagCore.eq_def]; dsimp only
      cases v_sym with
      | tuple fs =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]
        cases ovsStripPatterns τ with
        | tuple τs =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerTokBagListCore_substLoan krate S γt R ℓ_new ℓ_old hL_new hL_ne ss _ _ hfr_ss
          · rfl
        | adt id rs ts cs trs =>
          dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
          | none => rfl
          | some fTys =>
            dsimp only; simp only [List.length_map]; split
            · exact symBInnerTokBagListCore_substLoan krate S γt R ℓ_new ℓ_old hL_new hL_ne ss _ _ hfr_ss
            · rfl
        | _ => rfl
      | variant tyId vid disc fs =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]
        cases ovsStripPatterns τ with
        | adt tyId' rs ts cs trs =>
          dsimp only; split
          · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none => rfl
            | some vTys =>
              dsimp only; simp only [List.length_map]; split
              · exact symBInnerTokBagListCore_substLoan krate S γt R ℓ_new ℓ_old hL_new hL_ne ss _ _ hfr_ss
              · rfl
          · rfl
        | _ => rfl
      | array _ es =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]
        cases ovsStripPatterns τ with
        | array elemTy' _ =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerTokBagListCore_substLoan krate S γt R ℓ_new ℓ_old hL_new hL_ne ss _ _ hfr_ss
          · rfl
        | _ => rfl
      | slice _ es =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]
        cases ovsStripPatterns τ with
        | slice elemTy' =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerTokBagListCore_substLoan krate S γt R ℓ_new ℓ_old hL_new hL_ne ss _ _ hfr_ss
          · rfl
        | array elemTy' _ =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerTokBagListCore_substLoan krate S γt R ℓ_new ℓ_old hL_new hL_ne ss _ _ hfr_ss
          · rfl
        | _ => rfl
      | box inner =>
        simp only [SymVal.substLoan]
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
              exact symBInnerTokBagCore_substLoan krate S γt R ℓ_new ℓ_old hL_new hL_ne s inner innerTy
                (hfr_ss s (by subst h2 h1; exact .head _))
            | cons _ _ => rfl
        | _ => rfl
      | borrowMut _ inner =>
        simp only [SymVal.substLoan]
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
                exact symBInnerTokBagCore_substLoan krate S γt R ℓ_new ℓ_old hL_new hL_ne s inner innerTy
                  (hfr_ss s (by subst h2 h1; exact .head _))
              | cons _ _ => rfl
        | _ => rfl
      | _ => simp only [SymVal.substLoan]; try (cases ovsStripPatterns τ <;> (try dsimp only) <;> try rfl)
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem symBInnerTokBagListCore_substLoan (krate : Crate)
      {L L' : LLBC.Loan → LLBC.Loan} (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (R : List RegionVar) (ℓ_new ℓ_old : LLBC.Loan)
      (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ s ∈ ss, s.containsBorrowShrRes ℓ_new = false) →
        symBInnerTokBagListCore krate L' S γt R (ss.map (SymBInnerSnap.substLoan ℓ_new ℓ_old))
            (fs.map (SymVal.substLoan ℓ_new ℓ_old)) τs =
          symBInnerTokBagListCore krate L S γt R ss fs τs
    | [], [], [], _ | [], _ :: _, _, _ | [], [], _ :: _, _
    | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by
      simp only [List.map_nil, List.map_cons]
      rw [symBInnerTokBagListCore.eq_def, symBInnerTokBagListCore.eq_def]
    | s :: ss, f :: fs, t :: ts, hfr => by
      simp only [List.map_cons]
      rw [symBInnerTokBagListCore.eq_def, symBInnerTokBagListCore.eq_def]; dsimp only
      rw [symBInnerTokBagCore_substLoan krate S γt R ℓ_new ℓ_old hL_new hL_ne s f t (hfr s (.head _)),
          symBInnerTokBagListCore_substLoan krate S γt R ℓ_new ℓ_old hL_new hL_ne ss fs ts
            (fun g hg => hfr g (.tail _ hg))]
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem symBInnerTokBag_substLoan (krate : Crate)
    {L L' : LLBC.Loan → LLBC.Loan} (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (R : List RegionVar) (e : SymBValEntry) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr : e.inner.containsBorrowShrRes ℓ_new = false) :
    symBInnerTokBag krate L' S γt R (e.substLoan ℓ_new ℓ_old) = symBInnerTokBag krate L S γt R e :=
  symBInnerTokBagCore_substLoan krate S γt R ℓ_new ℓ_old hL_new hL_ne e.inner e.valSym e.origTy hfr

theorem ComplSymsTokBag_substLoan (krate : Crate)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (complSyms : List SymId) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh_symB : ∀ σ ∈ complSyms, ∀ entry, Γ_symB.get? σ = some entry →
      entry.valSym.containsBorrowShrRes ℓ_new = false ∧
      entry.inner.containsBorrowShrRes ℓ_new = false) :
    ComplSymsTokBag krate L' (Γ_symB.substLoan ℓ_new ℓ_old) S γt complSyms ⊣⊢@{IProp GF}
      ComplSymsTokBag krate L Γ_symB S γt complSyms := by
  unfold ComplSymsTokBag
  suffices h : ∀ σ ∈ complSyms,
      ComplSymTokEntry krate L' (Γ_symB.substLoan ℓ_new ℓ_old) S γt σ =
        ComplSymTokEntry krate L Γ_symB S γt σ by
    constructor <;> apply BigSepL.bigSepL_mono <;> intro _ σ hm <;>
      rw [h σ (List.mem_of_getElem? hm)]
  intro σ hσ; unfold ComplSymTokEntry; rw [SymBValEnv.get?_substLoan]
  cases hget : Γ_symB.get? σ with
  | none => rfl
  | some entry =>
    dsimp only [Option.map_some]
    have hfr := hfresh_symB σ hσ entry hget
    rw [symBInnerTokBag_substLoan krate S γt [.erased] entry ℓ_new ℓ_old hL_new hL_ne hfr.2]
    dsimp only [SymBValEntry.substLoan]
    rw [typedValShrTokBag_substLoan krate S γt [.erased] entry.fracMap ℓ_new ℓ_old hL_new hL_ne
        entry.valSym entry.origTy hfr.1]

mutual
  theorem typedValShrFracSum_congr_L (krate : Crate) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
      (R : List RegionVar) (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) :
      ∀ (v : SymVal) (τ : SymTy),
        (∀ ℓ, v.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) →
        typedValShrFracSum krate L₁ R F ℓ_phys v τ = typedValShrFracSum krate L₂ R F ℓ_phys v τ
    | .borrowShr ℓ _, τ, hL => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | ref _ _ k => cases k with | Mut => rfl | Shared => dsimp only; rw [hL ℓ (by simp [SymVal.containsBorrowShrRes])]
      | _ => rfl
    | .box inner, τ, hL => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | box innerTy =>
        exact typedValShrFracSum_congr_L krate R F.atInner ℓ_phys inner innerTy
          (fun ℓ h => hL ℓ (by simpa [SymVal.containsBorrowShrRes] using h))
      | _ => rfl
    | .tuple fs, τ, hL => by
      have hm : ∀ f ∈ fs, ∀ ℓ, f.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ :=
        fun f hf ℓ h => hL ℓ (by rw [SymVal.containsBorrowShrRes]; exact osib_containsBorrowShrRes_list hf h)
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | tuple τs => exact typedValShrFracSumList_congr_L krate R F ℓ_phys 0 fs τs hm
      | adt id rs ts cs trs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl | some fTys => exact typedValShrFracSumList_congr_L krate R F ℓ_phys 0 fs fTys hm
      | _ => rfl
    | .variant tyId vid disc fs, τ, hL => by
      have hm : ∀ f ∈ fs, ∀ ℓ, f.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ :=
        fun f hf ℓ h => hL ℓ (by rw [SymVal.containsBorrowShrRes]; exact osib_containsBorrowShrRes_list hf h)
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => rfl | some vTys => exact typedValShrFracSumList_congr_L krate R F ℓ_phys 0 fs vTys hm
        · rfl
      | _ => rfl
    | .array _ es, τ, hL => by
      have hm : ∀ f ∈ es, ∀ ℓ, f.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ :=
        fun f hf ℓ h => hL ℓ (by rw [SymVal.containsBorrowShrRes]; exact osib_containsBorrowShrRes_list hf h)
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | array elemTy' _ => exact typedValShrFracSumList_congr_L krate R F ℓ_phys 0 es _ hm
      | _ => rfl
    | .slice _ es, τ, hL => by
      have hm : ∀ f ∈ es, ∀ ℓ, f.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ :=
        fun f hf ℓ h => hL ℓ (by rw [SymVal.containsBorrowShrRes]; exact osib_containsBorrowShrRes_list hf h)
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | slice elemTy' => exact typedValShrFracSumList_congr_L krate R F ℓ_phys 0 es _ hm
      | array elemTy' _ => exact typedValShrFracSumList_congr_L krate R F ℓ_phys 0 es _ hm
      | _ => rfl
    | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _ | .boxDerefPtr _ _, _, _
    | .bot _, _, _ | .loanMut _ _, _, _ | .borrowMut _ _, _, _ | .loanShr _ _, _, _
    | .borrowRes _ _, _, _ | .borrowFake _, _, _ | .sym _ _, _, _ | .symB _ _, _, _
    | .ignored _, _, _ => by rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]
  termination_by v _ _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem typedValShrFracSumList_congr_L (krate : Crate) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
      (R : List RegionVar) (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy),
        (∀ f ∈ fs, ∀ ℓ, f.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) →
        typedValShrFracSumList krate L₁ R F ℓ_phys k fs τs =
          typedValShrFracSumList krate L₂ R F ℓ_phys k fs τs
    | _, [], [], _ | _, [], _ :: _, _ | _, _ :: _, [], _ => by
      rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]
    | k, f :: fs, t :: ts, hL => by
      rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; dsimp only
      rw [typedValShrFracSum_congr_L krate R (F.atIdx k) ℓ_phys f t (hL f (.head _)),
          typedValShrFracSumList_congr_L krate R F ℓ_phys (k + 1) fs ts (fun g hg => hL g (.tail _ hg))]
  termination_by _ fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  theorem symBInnerFracSumCore_congr_L (krate : Crate) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
      (R : List RegionVar) (ℓ_phys : LLBC.Loan) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        (∀ ℓ, snap.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) →
        symBInnerFracSumCore krate L₁ R ℓ_phys snap v_sym τ =
          symBInnerFracSumCore krate L₂ R ℓ_phys snap v_sym τ
    | .none, _, _, _ => by rw [symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]
    | .shr v_in F_in sub _ _ _, _, τ, hL => by
      rw [symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | ref _ innerTy k =>
        cases k with
        | Mut => rfl
        | Shared =>
          dsimp only
          rw [typedValShrFracSum_congr_L krate R F_in ℓ_phys v_in innerTy
                (fun ℓ h => hL ℓ (by rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; simp [h])),
              symBInnerFracSumCore_congr_L krate R ℓ_phys sub v_in innerTy
                (fun ℓ h => hL ℓ (by rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; simp [h]))]
      | _ => rfl
    | .fields ss, v_sym, τ, hL => by
      have hL_ss : ∀ s ∈ ss, ∀ ℓ, s.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ := fun s hs ℓ h =>
        hL ℓ (by rw [SymBInnerSnap.containsBorrowShrRes.eq_def]; exact List.any_eq_true.mpr ⟨⟨s, hs⟩, List.mem_attach _ _, h⟩)
      rw [symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
      cases v_sym with
      | tuple fs =>
        cases ovsStripPatterns τ with
        | tuple τs =>
          dsimp only; split
          · exact symBInnerFracSumListCore_congr_L krate R ℓ_phys ss _ _ hL_ss
          · rfl
        | adt id rs ts cs trs =>
          dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
          | none => rfl
          | some fTys =>
            dsimp only; split
            · exact symBInnerFracSumListCore_congr_L krate R ℓ_phys ss _ _ hL_ss
            · rfl
        | _ => rfl
      | variant tyId vid disc fs =>
        cases ovsStripPatterns τ with
        | adt tyId' rs ts cs trs =>
          dsimp only; split
          · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none => rfl
            | some vTys =>
              dsimp only; split
              · exact symBInnerFracSumListCore_congr_L krate R ℓ_phys ss _ _ hL_ss
              · rfl
          · rfl
        | _ => rfl
      | array _ es =>
        cases ovsStripPatterns τ with
        | array elemTy' _ =>
          dsimp only; split
          · exact symBInnerFracSumListCore_congr_L krate R ℓ_phys ss _ _ hL_ss
          · rfl
        | _ => rfl
      | slice _ es =>
        cases ovsStripPatterns τ with
        | slice elemTy' =>
          dsimp only; split
          · exact symBInnerFracSumListCore_congr_L krate R ℓ_phys ss _ _ hL_ss
          · rfl
        | array elemTy' _ =>
          dsimp only; split
          · exact symBInnerFracSumListCore_congr_L krate R ℓ_phys ss _ _ hL_ss
          · rfl
        | _ => rfl
      | box inner =>
        cases ovsStripPatterns τ with
        | box innerTy =>
          dsimp only
          cases h1 : ss with
          | nil => rfl
          | cons s ss' =>
            cases h2 : ss' with
            | nil =>
              have _hsz : sizeOf s < sizeOf ss := by subst h2 h1; simp_wf; omega
              exact symBInnerFracSumCore_congr_L krate R ℓ_phys s inner innerTy
                (hL_ss s (by subst h2 h1; exact .head _))
            | cons _ _ => rfl
        | _ => rfl
      | borrowMut _ inner =>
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
                exact symBInnerFracSumCore_congr_L krate R ℓ_phys s inner innerTy
                  (hL_ss s (by subst h2 h1; exact .head _))
              | cons _ _ => rfl
        | _ => rfl
      | _ => cases ovsStripPatterns τ <;> (try dsimp only) <;> try rfl
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem symBInnerFracSumListCore_congr_L (krate : Crate) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
      (R : List RegionVar) (ℓ_phys : LLBC.Loan) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ s ∈ ss, ∀ ℓ, s.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) →
        symBInnerFracSumListCore krate L₁ R ℓ_phys ss fs τs =
          symBInnerFracSumListCore krate L₂ R ℓ_phys ss fs τs
    | [], [], [], _ | [], _ :: _, _, _ | [], [], _ :: _, _
    | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by
      rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]
    | s :: ss, f :: fs, t :: ts, hL => by
      rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]; dsimp only
      rw [symBInnerFracSumCore_congr_L krate R ℓ_phys s f t (hL s (.head _)),
          symBInnerFracSumListCore_congr_L krate R ℓ_phys ss fs ts (fun g hg => hL g (.tail _ hg))]
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem symBInnerFracSum_congr_L (krate : Crate) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (R : List RegionVar) (ℓ_phys : LLBC.Loan) (e : SymBValEntry)
    (hL : ∀ ℓ, e.inner.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) :
    symBInnerFracSum krate L₁ R ℓ_phys e = symBInnerFracSum krate L₂ R ℓ_phys e :=
  symBInnerFracSumCore_congr_L krate R ℓ_phys e.inner e.valSym e.origTy hL

mutual
  theorem typedValShrFracSum_substLoan (krate : Crate) {L L' : LLBC.Loan → LLBC.Loan}
      (R : List RegionVar) (F : BorShrFracMap) (ℓ_new ℓ_old ℓ_phys : LLBC.Loan)
      (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ (v : SymVal) (τ : SymTy),
        v.containsBorrowShrRes ℓ_new = false →
        typedValShrFracSum krate L' R (F.renameLoan ℓ_new ℓ_old) ℓ_phys (v.substLoan ℓ_new ℓ_old) τ =
          typedValShrFracSum krate L R F ℓ_phys v τ
    | .borrowShr ℓ _, τ, hfr => by
      simp only [SymVal.containsBorrowShrRes, beq_eq_false_iff_ne] at hfr
      have hne : ℓ ≠ ℓ_new := hfr.symm
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan]
      cases ovsStripPatterns τ with
      | ref _ _ k =>
        cases k with
        | Mut => rfl
        | Shared =>
          dsimp only
          have hL_eq := osib_substLoan_loan_eq hL_new hL_ne hne
          have hF_eq : (F.renameLoan ℓ_new ℓ_old).get? [] (if ℓ == ℓ_old then ℓ_new else ℓ) = F.get? [] ℓ := by
            by_cases h0 : ℓ = ℓ_old <;> simp [h0, BorShrFracMap.renameLoan, hne]
          rw [hL_eq, hF_eq]
      | _ => rfl
    | .box inner, τ, hfr => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan]
      cases ovsStripPatterns τ with
      | box innerTy =>
        have hrn : (F.renameLoan ℓ_new ℓ_old).atInner = F.atInner.renameLoan ℓ_new ℓ_old := rfl
        rw [hrn]
        exact typedValShrFracSum_substLoan krate R F.atInner ℓ_new ℓ_old ℓ_phys hL_new hL_ne inner innerTy
          (by simpa [SymVal.containsBorrowShrRes] using hfr)
      | _ => rfl
    | .tuple fs, τ, hfr => by
      rw [SymVal.containsBorrowShrRes] at hfr; have hm := osib_containsBorrowShrRes_list_false hfr
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
      cases ovsStripPatterns τ with
      | tuple τs => exact typedValShrFracSumList_substLoan krate R F ℓ_new ℓ_old ℓ_phys hL_new hL_ne 0 fs τs hm
      | adt id rs ts cs trs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl
        | some fTys => exact typedValShrFracSumList_substLoan krate R F ℓ_new ℓ_old ℓ_phys hL_new hL_ne 0 fs fTys hm
      | _ => rfl
    | .variant tyId vid disc fs, τ, hfr => by
      rw [SymVal.containsBorrowShrRes] at hfr; have hm := osib_containsBorrowShrRes_list_false hfr
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan, osib_map_attach_substLoan]
      cases ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => rfl
          | some vTys => exact typedValShrFracSumList_substLoan krate R F ℓ_new ℓ_old ℓ_phys hL_new hL_ne 0 fs vTys hm
        · rfl
      | _ => rfl
    | .array _ es, τ, hfr => by
      rw [SymVal.containsBorrowShrRes] at hfr; have hm := osib_containsBorrowShrRes_list_false hfr
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]
      simp only [SymVal.substLoan, osib_map_attach_substLoan, List.length_map]
      cases ovsStripPatterns τ with
      | array elemTy' _ => exact typedValShrFracSumList_substLoan krate R F ℓ_new ℓ_old ℓ_phys hL_new hL_ne 0 es _ hm
      | _ => rfl
    | .slice _ es, τ, hfr => by
      rw [SymVal.containsBorrowShrRes] at hfr; have hm := osib_containsBorrowShrRes_list_false hfr
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]
      simp only [SymVal.substLoan, osib_map_attach_substLoan, List.length_map]
      cases ovsStripPatterns τ with
      | slice elemTy' => exact typedValShrFracSumList_substLoan krate R F ℓ_new ℓ_old ℓ_phys hL_new hL_ne 0 es _ hm
      | array elemTy' _ => exact typedValShrFracSumList_substLoan krate R F ℓ_new ℓ_old ℓ_phys hL_new hL_ne 0 es _ hm
      | _ => rfl
    | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _ | .boxDerefPtr _ _, _, _
    | .bot _, _, _ | .loanMut _ _, _, _ | .borrowMut _ _, _, _ | .loanShr _ _, _, _
    | .borrowRes _ _, _, _ | .borrowFake _, _, _ | .sym _ _, _, _ | .symB _ _, _, _
    | .ignored _, _, _ => by
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp [SymVal.substLoan]
  termination_by v _ _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem typedValShrFracSumList_substLoan (krate : Crate) {L L' : LLBC.Loan → LLBC.Loan}
      (R : List RegionVar) (F : BorShrFracMap) (ℓ_new ℓ_old ℓ_phys : LLBC.Loan)
      (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy),
        (∀ f ∈ fs, f.containsBorrowShrRes ℓ_new = false) →
        typedValShrFracSumList krate L' R (F.renameLoan ℓ_new ℓ_old) ℓ_phys k
            (fs.map (SymVal.substLoan ℓ_new ℓ_old)) τs =
          typedValShrFracSumList krate L R F ℓ_phys k fs τs
    | _, [], [], _ | _, [], _ :: _, _ | _, _ :: _, [], _ => by
      simp only [List.map_nil, List.map_cons]
      rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]
    | k, f :: fs, t :: ts, hfr => by
      simp only [List.map_cons]
      rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; dsimp only
      have hrn : (F.renameLoan ℓ_new ℓ_old).atIdx k = (F.atIdx k).renameLoan ℓ_new ℓ_old := rfl
      rw [hrn, typedValShrFracSum_substLoan krate R (F.atIdx k) ℓ_new ℓ_old ℓ_phys hL_new hL_ne f t (hfr f (.head _)),
          typedValShrFracSumList_substLoan krate R F ℓ_new ℓ_old ℓ_phys hL_new hL_ne (k + 1) fs ts (fun g hg => hfr g (.tail _ hg))]
  termination_by _ fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  theorem symBInnerFracSumCore_substLoan (krate : Crate) {L L' : LLBC.Loan → LLBC.Loan}
      (R : List RegionVar) (ℓ_new ℓ_old ℓ_phys : LLBC.Loan)
      (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        snap.containsBorrowShrRes ℓ_new = false →
        symBInnerFracSumCore krate L' R ℓ_phys (snap.substLoan ℓ_new ℓ_old)
            (v_sym.substLoan ℓ_new ℓ_old) τ =
          symBInnerFracSumCore krate L R ℓ_phys snap v_sym τ
    | .none, _, _, _ => by simp [SymBInnerSnap.substLoan_none, symBInnerFracSumCore.eq_def]
    | .shr v_in F_in sub _ _ _, _, τ, hfr => by
      rw [SymBInnerSnap.containsBorrowShrRes.eq_def, Bool.or_eq_false_iff] at hfr
      rw [SymBInnerSnap.substLoan.eq_def, symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | ref _ innerTy k =>
        cases k with
        | Mut => rfl
        | Shared =>
          dsimp only
          rw [typedValShrFracSum_substLoan krate R F_in ℓ_new ℓ_old ℓ_phys hL_new hL_ne v_in innerTy hfr.1,
              symBInnerFracSumCore_substLoan krate R ℓ_new ℓ_old ℓ_phys hL_new hL_ne sub v_in innerTy hfr.2]
      | _ => rfl
    | .fields ss, v_sym, τ, hfr => by
      have hfr_ss := SymBInnerSnap.containsBorrowShrRes_fields_false hfr
      rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
      have hmap := SymBInnerSnap.map_attach_substLoan ℓ_new ℓ_old ss
      rw [hmap, symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
      cases v_sym with
      | tuple fs =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]
        cases ovsStripPatterns τ with
        | tuple τs =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerFracSumListCore_substLoan krate R ℓ_new ℓ_old ℓ_phys hL_new hL_ne ss _ _ hfr_ss
          · rfl
        | adt id rs ts cs trs =>
          dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
          | none => rfl
          | some fTys =>
            dsimp only; simp only [List.length_map]; split
            · exact symBInnerFracSumListCore_substLoan krate R ℓ_new ℓ_old ℓ_phys hL_new hL_ne ss _ _ hfr_ss
            · rfl
        | _ => rfl
      | variant tyId vid disc fs =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]
        cases ovsStripPatterns τ with
        | adt tyId' rs ts cs trs =>
          dsimp only; split
          · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none => rfl
            | some vTys =>
              dsimp only; simp only [List.length_map]; split
              · exact symBInnerFracSumListCore_substLoan krate R ℓ_new ℓ_old ℓ_phys hL_new hL_ne ss _ _ hfr_ss
              · rfl
          · rfl
        | _ => rfl
      | array _ es =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]
        cases ovsStripPatterns τ with
        | array elemTy' _ =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerFracSumListCore_substLoan krate R ℓ_new ℓ_old ℓ_phys hL_new hL_ne ss _ _ hfr_ss
          · rfl
        | _ => rfl
      | slice _ es =>
        simp only [SymVal.substLoan, osib_map_attach_substLoan]
        cases ovsStripPatterns τ with
        | slice elemTy' =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerFracSumListCore_substLoan krate R ℓ_new ℓ_old ℓ_phys hL_new hL_ne ss _ _ hfr_ss
          · rfl
        | array elemTy' _ =>
          dsimp only; simp only [List.length_map]; split
          · exact symBInnerFracSumListCore_substLoan krate R ℓ_new ℓ_old ℓ_phys hL_new hL_ne ss _ _ hfr_ss
          · rfl
        | _ => rfl
      | box inner =>
        simp only [SymVal.substLoan]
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
              exact symBInnerFracSumCore_substLoan krate R ℓ_new ℓ_old ℓ_phys hL_new hL_ne s inner innerTy
                (hfr_ss s (by subst h2 h1; exact .head _))
            | cons _ _ => rfl
        | _ => rfl
      | borrowMut _ inner =>
        simp only [SymVal.substLoan]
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
                exact symBInnerFracSumCore_substLoan krate R ℓ_new ℓ_old ℓ_phys hL_new hL_ne s inner innerTy
                  (hfr_ss s (by subst h2 h1; exact .head _))
              | cons _ _ => rfl
        | _ => rfl
      | _ => simp only [SymVal.substLoan]; try (cases ovsStripPatterns τ <;> (try dsimp only) <;> try rfl)
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem symBInnerFracSumListCore_substLoan (krate : Crate) {L L' : LLBC.Loan → LLBC.Loan}
      (R : List RegionVar) (ℓ_new ℓ_old ℓ_phys : LLBC.Loan)
      (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ s ∈ ss, s.containsBorrowShrRes ℓ_new = false) →
        symBInnerFracSumListCore krate L' R ℓ_phys (ss.map (SymBInnerSnap.substLoan ℓ_new ℓ_old))
            (fs.map (SymVal.substLoan ℓ_new ℓ_old)) τs =
          symBInnerFracSumListCore krate L R ℓ_phys ss fs τs
    | [], [], [], _ | [], _ :: _, _, _ | [], [], _ :: _, _
    | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by
      simp only [List.map_nil, List.map_cons]
      rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]
    | s :: ss, f :: fs, t :: ts, hfr => by
      simp only [List.map_cons]
      rw [symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]; dsimp only
      rw [symBInnerFracSumCore_substLoan krate R ℓ_new ℓ_old ℓ_phys hL_new hL_ne s f t (hfr s (.head _)),
          symBInnerFracSumListCore_substLoan krate R ℓ_new ℓ_old ℓ_phys hL_new hL_ne ss fs ts
            (fun g hg => hfr g (.tail _ hg))]
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem symBInnerFracSum_substLoan (krate : Crate) {L L' : LLBC.Loan → LLBC.Loan}
    (R : List RegionVar) (ℓ_new ℓ_old ℓ_phys : LLBC.Loan) (e : SymBValEntry)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr : e.inner.containsBorrowShrRes ℓ_new = false) :
    symBInnerFracSum krate L' R ℓ_phys (e.substLoan ℓ_new ℓ_old) = symBInnerFracSum krate L R ℓ_phys e :=
  symBInnerFracSumCore_substLoan krate R ℓ_new ℓ_old ℓ_phys hL_new hL_ne e.inner e.valSym e.origTy hfr

theorem complSymsShrFracSum_substLoan (krate : Crate) (Γ_symB : SymBValEnv)
    {L L' : LLBC.Loan → LLBC.Loan} (ℓ_phys : LLBC.Loan) (complSyms : List SymId)
    (ℓ_new ℓ_old : LLBC.Loan) (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh_symB : ∀ σ ∈ complSyms, ∀ entry, Γ_symB.get? σ = some entry →
      entry.valSym.containsBorrowShrRes ℓ_new = false ∧
      entry.inner.containsBorrowShrRes ℓ_new = false) :
    complSymsShrFracSum krate (Γ_symB.substLoan ℓ_new ℓ_old) L' ℓ_phys complSyms =
      complSymsShrFracSum krate Γ_symB L ℓ_phys complSyms := by
  unfold complSymsShrFracSum; congr 1; apply List.map_congr_left; intro σ hσ
  rw [SymBValEnv.get?_substLoan]
  cases hget : Γ_symB.get? σ with
  | none => rfl
  | some entry =>
    dsimp only [Option.map_some]
    have hfr := hfresh_symB σ hσ entry hget
    rw [symBInnerFracSum_substLoan krate [.erased] ℓ_new ℓ_old ℓ_phys entry hL_new hL_ne hfr.2]
    dsimp only [SymBValEntry.substLoan]
    rw [typedValShrFracSum_substLoan krate [.erased] entry.fracMap ℓ_new ℓ_old ℓ_phys hL_new hL_ne
        entry.valSym entry.origTy hfr.1]

end CtxAndComplBag

/-! ## Section 2: Composable Focus, `LUpd` Accessors, & Shared-Loan Unshare -/

/-! ### 2.1 `OwnLocalSlots` `LUpd` Focus/Update Accessors -/

section LocalAndAnonLUpdAccessors

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem erased_locals_congr_slot_upd (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) (γf : GName) {fr₁ fr₂ : StackFrame (BasicMem T)}
    (localTy? : LocalId → Option SymTy) (localPty? : LocalId → Option PolyTyId)
    (argCount : Nat) {F₁ F₂ : LocalId → BorShrFracMap}
    (dropRoot? : Option (DropGlueRootSlotCfg env))
    {llbcLoc₁ llbcLoc₂ : LocalId → LLBCVal} (Ω : SymState) (x : LocalId)
    (hL_root : ∀ cfg, dropRoot? = some cfg → L₁ cfg.ptrLoan = L₂ cfg.ptrLoan)
    (hL : ∀ y s, y ≠ x → Ω.getLocal? y = some s → ∀ ℓ, s.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ y s, y ≠ x → Ω.getLocal? y = some s → ∀ σ, s.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ y v, y ≠ x → Ω.getLocal? y = some (.live v) →
      ∀ σ, v.containsSymB σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ y v, y ≠ x → Ω.getLocal? y = some (.live v) →
      ∀ σ e, v.containsSymB σ = true → Γ_symB₁.get? σ = some e →
        (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
        (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ₁.get? σ' = Γ₂.get? σ') ∧
        (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
            e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
          S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ y v, y ≠ x → Ω.getLocal? y = some (.live v) →
      ∀ ℓ, (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ))
    (hF : ∀ y, y ≠ x → (Ω.getLocal? y).isSome → ∀ p ℓ, (F₁ y).get? p ℓ = (F₂ y).get? p ℓ)
    (hll : ∀ y, y ≠ x → (Ω.getLocal? y).isSome → llbcLoc₁ y = llbcLoc₂ y)
    (hfr : ∀ y, y ≠ x → (Ω.getLocal? y).isSome → FramePreservesLocal fr₁ fr₂ y) :
    iprop([∗list] p ∈ (Ω.locals.erase x).toList,
        OwnLocalSlot env L₁ Γ₁ Γ_symB₁ S₁ γt γf fr₁ localTy? localPty? argCount F₁ dropRoot? llbcLoc₁ p.1 p.2) ⊢@{IProp GF}
      iprop([∗list] p ∈ (Ω.locals.erase x).toList,
        OwnLocalSlot env L₂ Γ₂ Γ_symB₂ S₂ γt γf fr₂ localTy? localPty? argCount F₂ dropRoot? llbcLoc₂ p.1 p.2) := by
  apply BigSepL.bigSepL_mono
  intro _ ⟨y, s⟩ hmem
  have hmem' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
  rw [Std.ExtTreeMap.getElem?_erase] at hmem'
  by_cases hyx : y = x
  · subst hyx; simp at hmem'
  · have hy : Ω.getLocal? y = some s := by
      simpa [SymState.getLocal?, Std.LawfulEqCmp.compare_eq_iff_eq, Ne.symm hyx] using hmem'
    have hc1 := OwnLocalSlot_frame env L₁ Γ₁ Γ_symB₁ S₁ γt γf localTy? localPty? argCount F₁ dropRoot?
      llbcLoc₁ y s (hfr y hyx (by simp [hy]))
    have hc2 : OwnLocalSlot env L₁ Γ₁ Γ_symB₁ S₁ γt γf fr₂ localTy? localPty? argCount F₁ dropRoot?
        llbcLoc₁ y s =
      OwnLocalSlot env L₁ Γ₁ Γ_symB₁ S₁ γt γf fr₂ localTy? localPty? argCount F₁ dropRoot?
        llbcLoc₂ y s :=
      OwnLocalSlot_congr_llbc env L₁ Γ₁ Γ_symB₁ S₁ γt γf fr₂ localTy? localPty? argCount F₁ dropRoot?
        s (hll y hyx (by simp [hy]))
    have hc3 := (OwnLocalSlot_congr_ctx env γt γf fr₂ localTy? localPty? argCount dropRoot? llbcLoc₂ y s
      (fun cfg hcfg _ => hL_root cfg hcfg) (hL y s hyx hy) (hΓ y s hyx hy)
      (fun σ v hv => hΓ_symB y v hyx (hv ▸ hy) σ)
      (fun σ e v hv => hSymB_ext y v hyx (hv ▸ hy) σ e)
      (fun ℓ v hv => hS y v hyx (hv ▸ hy) ℓ)
      (hF y hyx (by simp [hy]))).1
    exact hc1.trans (hc2 ▸ hc3)

/-- Context-flexible re-entrant `LUpd1` accessor over `OwnLocalSlots` for a live non-dropRoot
    local `x`, opening `OwnValPlace` at `llbcLoc x` and returning a closing wand updating
    `(L', Γ', Γ_symB', S', fr', F_loc', v_sym', v_llbc')` at `x`. -/
theorem OwnLocalSlots_lupd_live_ownValPlace_acc_ctx (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    {dropRoot? : Option (DropGlueRootSlotCfg env)} (llbcLoc : LocalId → LLBCVal)
    {E F : CoPset} (Ω : SymState) {x : LocalId} {v_sym : SymVal} {τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ dropRoot? = none)
    (hget : Ω.getLocal? x = some (.live v_sym))
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
      LUpd1 env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          alloc_info (T := T) id .Stack ba sz al ∗
          OwnValPlace env L Γ Γ_symB S γt (F_loc x) (stackPlace id ba) v_sym τ_x pty (llbcLoc x) ∗
          (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
             (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
             (fr' : StackFrame (BasicMem T)) (F_loc' : LocalId → BorShrFracMap)
             (v_sym' : SymVal) (v_llbc' : LLBCVal) (E' F' : CoPset),
            ⌜FramePreservesLocal fr fr' x ∧
              (∀ cfg, dropRoot? = some cfg → L' cfg.ptrLoan = L cfg.ptrLoan) ∧
              (∀ y s, y ≠ x → Ω.getLocal? y = some s → ∀ ℓ, s.containsLoan ℓ = true → L' ℓ = L ℓ) ∧
              (∀ y s, y ≠ x → Ω.getLocal? y = some s → ∀ σ, s.containsSym σ = true → Γ'.get? σ = Γ.get? σ) ∧
              (∀ y v, y ≠ x → Ω.getLocal? y = some (.live v) →
                ∀ σ, v.containsSymB σ = true → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
              (∀ y v, y ≠ x → Ω.getLocal? y = some (.live v) →
                ∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e →
                  (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L' ℓ = L ℓ) ∧
                  (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ'.get? σ' = Γ.get? σ') ∧
                  (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
                      e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
                    S'.get? (L' ℓ) = S.get? (L ℓ))) ∧
              (∀ y v, y ≠ x → Ω.getLocal? y = some (.live v) →
                ∀ ℓ, (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) →
                  S'.get? (L' ℓ) = S.get? (L ℓ)) ∧
              (∀ y, y ≠ x → (Ω.getLocal? y).isSome → ∀ p ℓ, (F_loc' y).get? p ℓ = (F_loc y).get? p ℓ) ∧
              (∀ y, y ≠ x → (Ω.getLocal? y).isSome → FramePreservesLocal fr fr' y)⌝ -∗
            OwnValPlace env L' Γ' Γ_symB' S' γt (F_loc' x) (stackPlace id ba) v_sym' τ_x pty v_llbc' -∗
            LUpd1 env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots env L' Γ' Γ_symB' S' γt γf fr' localTy? localPty? argCount
                F_loc' dropRoot? (fun y => if y = x then v_llbc' else llbcLoc y)
                (Ω.setLocal x (.live v_sym')))))) := by
  iintro Hlocs
  icases (OwnLocalSlots_focus env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot?
    llbcLoc Ω hget).mp $$ Hlocs with ⟨Hx, Hrest⟩
  ihave Hupd := lupd_local_ownValPlace_acc_ctx env L Γ Γ_symB S γt γf fr F_loc llbcLoc (E := E) (F := F)
    hndg hty hpty $$ Hx
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [Hrest] Hupd
  iintro ⟨%id, %ba, %sz, %al, %rty, %hm, #Hloc, #Hinfo, Hvp, Hclose⟩
  iexists id, ba, sz, al, rty
  isplitr; · ipureintro; exact hm
  isplitr; · iexact Hloc
  isplitr; · iexact Hinfo
  iframe Hvp
  iintro %L' %Γ' %Γ_symB' %S' %fr' %F_loc' %v_sym' %v_llbc' %E' %F'
    %⟨hpres, hL_root, hL, hΓ, hΓ_symB, hSymB_ext, hS, hF, hfr_rest⟩ Hvp'
  ihave Hcl := Hclose $$ %L' %Γ' %Γ_symB' %S' %fr' %F_loc' %v_sym' %v_llbc' %E' %F' [] Hvp'
  · ipureintro; exact hpres
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [Hrest] Hcl
  iintro Hx'
  ihave Hrest' := erased_locals_congr_slot_upd env γt γf localTy? localPty? argCount dropRoot? Ω x
    (fun cfg hcfg => (hL_root cfg hcfg).symm)
    (fun y s hyx hy ℓ hl => (hL y s hyx hy ℓ hl).symm)
    (fun y s hyx hy σ hs => (hΓ y s hyx hy σ hs).symm)
    (fun y v hyx hy σ hs => (hΓ_symB y v hyx hy σ hs).symm)
    (fun y v hyx hy σ e hs hgB => by
      have ⟨h1, h2, h3⟩ := hSymB_ext y v hyx hy σ e hs hgB
      exact ⟨fun ℓ h => (h1 ℓ h).symm, fun σ' h => (h2 σ' h).symm, fun ℓ h => (h3 ℓ h).symm⟩)
    (fun y v hyx hy ℓ ho => (hS y v hyx hy ℓ ho).symm)
    (fun y hyx hy p ℓ => (hF y hyx hy p ℓ).symm)
    (fun y hyx _ => (ite_eq_right (c := y = x) hyx).symm)
    hfr_rest $$ Hrest
  iapply (OwnLocalSlots_update_of_erased env L' Γ' Γ_symB' S' γt γf fr' localTy? localPty? argCount
    F_loc' dropRoot? (fun y => if y = x then v_llbc' else llbcLoc y) Ω (.live v_sym') hget).1
  iframe Hx' Hrest'

/-- Fixed-context re-entrant `LUpd1` accessor `OwnLocalSlots_lupd_live_ownValPlace_acc`:
    focuses local `x` (`Ω.getLocal? x = some (.live v_sym)` and `x ≠ 1 ∨ dropRoot? = none`),
    opens `OwnValPlace` at `llbcLoc x` against `LLBCFrame`, and returns a clean closing wand
    updating `(x, .live v_sym', v_llbc', F_x')` in `OwnLocalSlots`. -/
theorem OwnLocalSlots_lupd_live_ownValPlace_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    {dropRoot? : Option (DropGlueRootSlotCfg env)} (llbcLoc : LocalId → LLBCVal)
    {E F : CoPset} (Ω : SymState) {x : LocalId} {v_sym : SymVal} {τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ dropRoot? = none)
    (hget : Ω.getLocal? x = some (.live v_sym))
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
      LUpd1 env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          alloc_info (T := T) id .Stack ba sz al ∗
          OwnValPlace env L Γ Γ_symB S γt (F_loc x) (stackPlace id ba) v_sym τ_x pty (llbcLoc x) ∗
          (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (F_x' : BorShrFracMap) (E' F' : CoPset),
            OwnValPlace env L Γ Γ_symB S γt F_x' (stackPlace id ba) v_sym' τ_x pty v_llbc' -∗
            LUpd1 env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
                (fun y => if y = x then F_x' else F_loc y) dropRoot?
                (fun y => if y = x then v_llbc' else llbcLoc y)
                (Ω.setLocal x (.live v_sym')))))) := by
  iintro Hlocs
  ihave Hupd := OwnLocalSlots_lupd_live_ownValPlace_acc_ctx env L Γ Γ_symB S γt γf fr F_loc llbcLoc
    (E := E) (F := F) Ω hndg hget hty hpty $$ Hlocs
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [] Hupd
  iintro ⟨%id, %ba, %sz, %al, %rty, %hm, #Hloc, #Hinfo, Hvp, Hclose⟩
  iexists id, ba, sz, al, rty
  isplitr; · ipureintro; exact hm
  isplitr; · iexact Hloc
  isplitr; · iexact Hinfo
  iframe Hvp
  iintro %v_sym' %v_llbc' %F_x' %E' %F' Hvp'
  have hFx : (fun y => if y = x then F_x' else F_loc y) x = F_x' := ite_eq_left rfl
  iapply Hclose $$ %L %Γ %Γ_symB %S %fr %(fun y => if y = x then F_x' else F_loc y)
    %v_sym' %v_llbc' %E' %F' [] [Hvp']
  · ipureintro
    refine ⟨⟨rfl, rfl⟩, (fun _ _ => rfl), (fun _ _ _ _ _ _ => rfl), (fun _ _ _ _ _ _ => rfl),
      (fun _ _ _ _ _ _ => rfl), (fun _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩),
      (fun _ _ _ _ _ _ => rfl), (fun y hyx _ p ℓ => by dsimp only; rw [ite_eq_right hyx]), (fun _ _ _ => ⟨rfl, rfl⟩)⟩
  · rw [hFx]; iexact Hvp'

/-- Re-entrant `LUpd1` accessor focusing a `.dead τ_d` pre-allocated local (`x = 0 ∨ x ≤ argCount`),
    exposing `alloc_info` and uninitialized `ownValPlace ... .bot`, and returning a closing wand
    to `.live v_sym'` (with `(v_llbc', F_x')`). -/
theorem OwnLocalSlots_lupd_dead_uninit_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    {dropRoot? : Option (DropGlueRootSlotCfg env)} (llbcLoc : LocalId → LLBCVal)
    {E F : CoPset} (Ω : SymState) {x : LocalId} {τ_d τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ dropRoot? = none)
    (hget : Ω.getLocal? x = some (.dead τ_d))
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty)
    (hskip : Bool.or (x == 0) (decide (x ≤ argCount)) = true) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
      LUpd1 env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜llbcLoc x = .bot ∧ env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          alloc_info (T := T) id .Stack ba sz al ∗
          ownValPlace env.hκ.toInstCtx γt (stackPlace id ba) pty .bot ∗
          (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (F_x' : BorShrFracMap) (E' F' : CoPset),
            OwnValPlace env L Γ Γ_symB S γt F_x' (stackPlace id ba) v_sym' τ_x pty v_llbc' -∗
            LUpd1 env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
                (fun y => if y = x then F_x' else F_loc y) dropRoot?
                (fun y => if y = x then v_llbc' else llbcLoc y)
                (Ω.setLocal x (.live v_sym')))))) := by
  iintro Hlocs
  icases (OwnLocalSlots_focus env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot?
    llbcLoc Ω hget).mp $$ Hlocs with ⟨Hx, Hrest⟩
  rw [OwnLocalSlot_dead_prealloc_eq env L Γ Γ_symB S γt γf fr F_loc llbcLoc hndg hty hpty hskip τ_d]
  icases Hx with ⟨%hbot, %id, %ba, %sz, %al, %rty, %⟨hres, hlay⟩, #Hloc, Hown⟩
  ihave Hacc := lupd_loc_stack_acc_reentrant env.hκ.toInstCtx γt γf id pty .bot $$ Hown
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [Hrest] Hacc
  iintro ⟨%ba', %sz', %al', %rty', %hmeta', #Hinfo, Hval, Hclose⟩
  icases localPlace_agree_alloc_info $$ Hloc Hinfo with %⟨hba, hsz, hal⟩
  subst ba' sz' al'
  have hrty_eq : rty' = rty := Except.ok.inj (hmeta'.1.symm.trans hres)
  subst rty'
  iexists id, ba, sz, al, rty
  isplitr; · ipureintro; exact ⟨hbot, hres, hlay⟩
  isplitr; · iexact Hloc
  isplitr; · iexact Hinfo
  isplitl [Hval]; · iexact Hval
  iintro %v_sym' %v_llbc' %F_x' %E' %F'
  unfold OwnValPlace
  iintro ⟨Hfrac', Hval'⟩
  ihave Hcl := Hclose $$ %v_llbc' %E' %F' Hval'
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [Hrest Hfrac'] Hcl
  iintro Hown'
  let F_loc' : LocalId → BorShrFracMap := fun y => if y = x then F_x' else F_loc y
  let llbcLoc' : LocalId → LLBCVal := fun y => if y = x then v_llbc' else llbcLoc y
  ihave Hrest' := erased_locals_congr_slot_upd env (fr₂ := fr) (F₂ := F_loc') (llbcLoc₂ := llbcLoc')
    γt γf localTy? localPty? argCount dropRoot? Ω x
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun _ _ _ _ _ _ => rfl) (fun y hyx _ p ℓ => by dsimp only [F_loc']; rw [ite_eq_right hyx])
    (fun y hyx _ => by dsimp only [llbcLoc']; rw [ite_eq_right hyx]) (fun _ _ _ => ⟨rfl, rfl⟩) $$ Hrest
  iapply (OwnLocalSlots_update_of_erased env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
    F_loc' dropRoot? llbcLoc' Ω (.live v_sym') hget).1
  isplitr [Hrest']
  · rw [OwnLocalSlot_live_eq env L Γ Γ_symB S γt γf fr argCount F_loc' llbcLoc' hndg hty hpty v_sym']
    iexists id, ba, sz, al, rty
    isplitr; · ipureintro; exact ⟨hres, hlay⟩
    isplitr; · iexact Hloc
    simp only [F_loc', llbcLoc', ↓reduceIte]
    iframe Hown' Hfrac'
  · iexact Hrest'

/-- Re-entrant `LUpd1` accessor focusing a `StorageLive`-allocated local (`Ω.getLocal? x = some (.live (.bot τ_b))`),
    unpacking `llbcLoc x = .bot` and exposing uninitialized `ownValPlace ... .bot` alongside a closing
    wand to `.live v_sym'`. -/
theorem OwnLocalSlots_lupd_live_bot_uninit_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    {dropRoot? : Option (DropGlueRootSlotCfg env)} (llbcLoc : LocalId → LLBCVal)
    {E F : CoPset} (Ω : SymState) {x : LocalId} {τ_b τ_x : SymTy} {pty : PolyTyId}
    (hndg : x ≠ 1 ∨ dropRoot? = none)
    (hget : Ω.getLocal? x = some (.live (.bot τ_b)))
    (hty : localTy? x = some τ_x) (hpty : localPty? x = some pty) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc dropRoot? llbcLoc Ω ⊢@{IProp GF}
      LUpd1 env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id : AllocId) (ba : Address) (sz : Size) (al : Align) (rty : ResolvedTy),
          ⌜llbcLoc x = .bot ∧ env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty ∧
            rty.ty.layout? T = some (.Sized sz al) ∧
            0 < ba ∧ al.isAligned ba = true ∧
            SpecInt.inBounds (ba + sz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr x id ba rty.ty sz al ∗
          alloc_info (T := T) id .Stack ba sz al ∗
          ownValPlace env.hκ.toInstCtx γt (stackPlace id ba) pty .bot ∗
          (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (F_x' : BorShrFracMap) (E' F' : CoPset),
            OwnValPlace env L Γ Γ_symB S γt F_x' (stackPlace id ba) v_sym' τ_x pty v_llbc' -∗
            LUpd1 env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
                (fun y => if y = x then F_x' else F_loc y) dropRoot?
                (fun y => if y = x then v_llbc' else llbcLoc y)
                (Ω.setLocal x (.live v_sym')))))) := by
  iintro Hlocs
  ihave Hupd := OwnLocalSlots_lupd_live_ownValPlace_acc env L Γ Γ_symB S γt γf fr F_loc llbcLoc
    (E := E) (F := F) Ω hndg hget hty hpty $$ Hlocs
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [] Hupd
  iintro ⟨%id, %ba, %sz, %al, %rty, %hm, #Hloc, #Hinfo, Hvp, Hclose⟩
  irevert Hvp; unfold OwnValPlace; iintro ⟨Hfrac, Hval⟩
  icases (OwnValLoanFrac_bot_iff env L Γ Γ_symB S γt (F_loc x) τ_b τ_x (llbcLoc x)).mp $$ Hfrac with %hbot
  iexists id, ba, sz, al, rty
  isplitr; · ipureintro; exact ⟨hbot, hm⟩
  isplitr; · iexact Hloc
  isplitr; · iexact Hinfo
  isplitl [Hval]; · irevert Hval; rw [hbot]; iintro Hval; iexact Hval
  iexact Hclose

/-- `OwnLocalSlots` `LUpd1` accessor for `DropGlueRootSlot` on local `1` (`M65` `FnSoundDropGlue`),
    allowing `F_loc 1` updates. -/
theorem OwnLocalSlots_dropGlueRoot_acc (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    (cfg : DropGlueRootSlotCfg env) (llbcLoc : LocalId → LLBCVal) {E F : CoPset}
    (Ω : SymState) {ℓ : LLBC.Loan} {v_in : SymVal}
    (hget : Ω.getLocal? 1 = some (.live (.borrowMut ℓ v_in))) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc (some cfg) llbcLoc Ω ⊢@{IProp GF}
      LUpd1 env.hκ.toInstCtx γt γf E F
        (iprop(∃ (id₁ : AllocId) (ba₁ : Address) (sz₁ : Size) (al₁ : Align) (rty₁ : ResolvedTy),
          ⌜ℓ = cfg.ptrLoan ∧ llbcLoc 1 = .rawPtr cfg.p_target.ptr ∧
            env.hκ.toInstCtx.resolvePoly? cfg.rawPtrPty false 64 = .ok rty₁ ∧
            rty₁.ty.layout? T = some (.Sized sz₁ al₁) ∧ rty₁.ty = .Ptr (.Raw cfg.ptrMk) ∧
            0 < ba₁ ∧ al₁.isAligned ba₁ = true ∧
            SpecInt.inBounds (ba₁ + sz₁.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          localPlace T fr 1 id₁ ba₁ rty₁.ty sz₁ al₁ ∗
          alloc_info (T := T) id₁ .Stack ba₁ sz₁ al₁ ∗
          ownValPlace env.hκ.toInstCtx γt (stackPlace id₁ ba₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr) ∗
          (L cfg.ptrLoan ↦addr cfg.p_target) ∗
          (∃ v_in_llbc : LLBCVal,
            cfg.H_ty.semInterp.ownPlace γt cfg.p_target v_in_llbc ∗
            OwnValLoanFrac env L Γ Γ_symB S γt (F_loc 1).atInner v_in cfg.innerSymTy v_in_llbc) ∗
          (∀ (v_in' : SymVal) (v_in_llbc' : LLBCVal) (F_1' : BorShrFracMap) (E' F' : CoPset),
            ownValPlace env.hκ.toInstCtx γt (stackPlace id₁ ba₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr) -∗
            cfg.H_ty.semInterp.ownPlace γt cfg.p_target v_in_llbc' -∗
            OwnValLoanFrac env L Γ Γ_symB S γt F_1'.atInner v_in' cfg.innerSymTy v_in_llbc' -∗
            LUpd1 env.hκ.toInstCtx γt γf E' F'
              (OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
                (fun y => if y = 1 then F_1' else F_loc y) (some cfg) llbcLoc
                (Ω.setLocal 1 (.live (.borrowMut cfg.ptrLoan v_in'))))))) := by
  iintro Hlocs
  icases (OwnLocalSlots_focus env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc (some cfg)
    llbcLoc Ω hget).mp $$ Hlocs with ⟨Hx, Hrest⟩
  rw [OwnLocalSlot_dropRoot_eq]
  icases Hx with ⟨%hll1, Hdg⟩
  ihave Hupd := lupd_dropGlueRootSlot_acc env L Γ Γ_symB S γt γf fr (F_loc 1) cfg (E := E) (F := F) $$ Hdg
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [Hrest] Hupd
  iintro ⟨%id₁, %ba₁, %sz₁, %al₁, %rty₁, %hm, #Hloc, #Hinfo, Hval, #Haddr, Htarget, Hclose⟩
  iexists id₁, ba₁, sz₁, al₁, rty₁
  isplitr; · ipureintro; exact ⟨hm.1, hll1, hm.2⟩
  isplitr; · iexact Hloc
  isplitr; · iexact Hinfo
  isplitl [Hval]; · iexact Hval
  isplitr; · iexact Haddr
  isplitl [Htarget]; · iexact Htarget
  iintro %v_in' %v_in_llbc' %F_1' %E' %F' Hval' Hin' Hfrac'
  ihave Hcl := Hclose $$ %L %Γ %Γ_symB %S %fr %F_1' %v_in' %v_in_llbc' %E' %F' [] Hval' Hin' Hfrac'
  · ipureintro; exact ⟨rfl, ⟨rfl, rfl⟩⟩
  iapply (LUpd_mono env.hκ.toInstCtx γt γf) $$ [Hrest] Hcl
  iintro Hdg'
  let F_loc' : LocalId → BorShrFracMap := fun y => if y = 1 then F_1' else F_loc y
  ihave Hrest' := erased_locals_congr_slot_upd env (fr₂ := fr) (F₂ := F_loc') (llbcLoc₂ := llbcLoc)
    γt γf localTy? localPty? argCount (some cfg) Ω 1
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun _ _ _ _ _ _ => rfl) (fun y hy1 _ p ℓ => by dsimp only [F_loc']; rw [ite_eq_right hy1])
    (fun _ _ _ => rfl) (fun _ _ _ => ⟨rfl, rfl⟩) $$ Hrest
  iapply (OwnLocalSlots_update_of_erased env L Γ Γ_symB S γt γf fr localTy? localPty? argCount
    F_loc' (some cfg) llbcLoc Ω (.live (.borrowMut cfg.ptrLoan v_in')) hget).1
  isplitr [Hrest']
  · rw [OwnLocalSlot_dropRoot_eq]
    isplitr; · ipureintro; exact hll1
    dsimp only [F_loc']; rw [ite_eq_left rfl]; iexact Hdg'
  · iexact Hrest'

/-- Final `FinalSymDropGlue` extraction on local `1` (`M65`): consumes `OwnLocalSlots` at
    `dropRoot? = some cfg`, returning `cfg.H_ty.deinitPlace cfg.p_target`, physical local `1`
    `localPlace` + `locOwn`, and the remaining erased local slots. -/
theorem OwnLocalSlots_dropGlueRoot_extract_final (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T))
    {localTy? : LocalId → Option SymTy} {localPty? : LocalId → Option PolyTyId}
    {argCount : Nat} (F_loc : LocalId → BorShrFracMap)
    (cfg : DropGlueRootSlotCfg env) (llbcLoc : LocalId → LLBCVal)
    (Ω : SymState) {ℓ : LLBC.Loan} {ty_b : SymTy}
    (hget : Ω.getLocal? 1 = some (.live (.borrowMut ℓ (.bot ty_b)))) :
    OwnLocalSlots env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc (some cfg) llbcLoc Ω ⊢@{IProp GF}
      ∃ (id₁ : AllocId) (ba₁ : Address) (sz₁ : Size) (al₁ : Align) (rty₁ : ResolvedTy),
        ⌜ℓ = cfg.ptrLoan ∧ llbcLoc 1 = .rawPtr cfg.p_target.ptr ∧
          env.hκ.toInstCtx.resolvePoly? cfg.rawPtrPty false 64 = .ok rty₁ ∧
          rty₁.ty.layout? T = some (.Sized sz₁ al₁) ∧ rty₁.ty = .Ptr (.Raw cfg.ptrMk) ∧
          0 < ba₁ ∧ al₁.isAligned ba₁ = true ∧
          SpecInt.inBounds (ba₁ + sz₁.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        localPlace T fr 1 id₁ ba₁ rty₁.ty sz₁ al₁ ∗
        locOwn (GF := GF) γf (.alloc id₁) cfg.rawPtrPty (.rawPtr cfg.p_target.ptr) ∗
        (L cfg.ptrLoan ↦addr cfg.p_target) ∗
        cfg.H_ty.deinitPlace cfg.p_target ∗
        ([∗list] p ∈ (Ω.locals.erase 1).toList,
          OwnLocalSlot env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc (some cfg)
            llbcLoc p.1 p.2) := by
  iintro Hlocs
  icases (OwnLocalSlots_focus env L Γ Γ_symB S γt γf fr localTy? localPty? argCount F_loc (some cfg)
    llbcLoc Ω hget).mp $$ Hlocs with ⟨Hx, Hrest⟩
  rw [OwnLocalSlot_dropRoot_eq]
  icases Hx with ⟨%hll1, Hdg⟩
  icases (DropGlueRootSlot_extract_final_deinit env L Γ Γ_symB S γt γf fr (F_loc 1) cfg ℓ ty_b) $$ Hdg with
    ⟨⟨%id₁, %ba₁, %sz₁, %al₁, %rty₁, %hm, #Hloc, Hown⟩, #Haddr, %hℓ, Hde⟩
  iexists id₁, ba₁, sz₁, al₁, rty₁
  isplitr; · ipureintro; exact ⟨hℓ, hll1, hm⟩
  isplitr; · iexact Hloc
  iframe Hown Haddr Hde Hrest

/-! ### 2.2 `OwnAnonSlots` Allocation, Focus, & Erasure Helpers -/

private theorem osib_setAnon_eraseAnon_self (Ω : SymState) (u : LLBC.Unnamed) (v : SymVal) :
    (Ω.eraseAnon u).setAnon u v = Ω.setAnon u v := by
  refine SymState.ext rfl ?_ rfl rfl
  apply Std.ExtTreeMap.ext_getElem?; intro k
  by_cases hk : u = k
  · subst hk; simp [SymState.setAnon]
  · change ((Ω.anons.erase u).insert u v)[k]? = (Ω.anons.insert u v)[k]?
    have hne : ¬ (compare u k = .eq) := fun h => hk (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
    rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_insert]
    simp only [hne, ↓reduceIte, Std.ExtTreeMap.getElem?_erase]

/-- Allocate a fresh anonymous slot `u` (`Ω.getAnon? u = none`) while extending `anonTy?`,
    `F_anon`, and `llbcAnon` at `u` without perturbing existing anonymous slots in `Ω`. -/
theorem OwnAnonSlots_alloc_ext (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) {u : LLBC.Unnamed} (v_sym : SymVal) (τ_u : SymTy)
    (F_u : BorShrFracMap) (v_llbc : LLBCVal) (hnone : Ω.getAnon? u = none) :
    OwnValLoanFrac env L Γ Γ_symB S γt F_u v_sym τ_u v_llbc -∗
      OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω -∗
      OwnAnonSlots env L Γ Γ_symB S γt
        (fun w => if w = u then some τ_u else anonTy? w)
        (fun w => if w = u then F_u else F_anon w)
        (fun w => if w = u then v_llbc else llbcAnon w)
        (Ω.setAnon u v_sym) := by
  let anonTy?' : LLBC.Unnamed → Option SymTy := fun w => if w = u then some τ_u else anonTy? w
  let F_anon' : LLBC.Unnamed → BorShrFracMap := fun w => if w = u then F_u else F_anon w
  let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then v_llbc else llbcAnon w
  iintro Hnew Han
  iapply (OwnAnonSlots_alloc env L Γ Γ_symB S γt anonTy?' F_anon' llbcAnon' Ω v_sym hnone).mpr
  isplitl [Hnew]
  · rw [OwnAnonSlot_eq env L Γ Γ_symB S γt F_anon' llbcAnon' (u := u) (τ_a := τ_u) (by simp [anonTy?'])]
    simp only [F_anon', llbcAnon', ↓reduceIte]
    iexact Hnew
  · have hne_mem : ∀ w, (Ω.getAnon? w).isSome → w ≠ u := by
      intro w hw heq; subst heq; rw [hnone] at hw; cases hw
    have hcongr : OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ⊢@{IProp GF}
        OwnAnonSlots env L Γ Γ_symB S γt anonTy?' F_anon' llbcAnon' Ω := by
      unfold OwnAnonSlots
      apply BigSepL.bigSepL_mono
      intro _ ⟨w, v⟩ hmem
      have hw := (Ω.getAnon?_eq_some_iff_mem_toList w v).mpr (List.mem_of_getElem? hmem)
      have hne := hne_mem w (by simp [hw])
      rw [OwnAnonSlot_congr_llbc env L Γ Γ_symB S γt anonTy? F_anon (llbcAnon₂ := llbcAnon') v
        (by simp [llbcAnon', hne])]
      exact (OwnAnonSlot_congr_ctx env γt llbcAnon' w v (by simp [anonTy?', hne])
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
        (fun _ _ => rfl) (fun p ℓ => by simp [F_anon', hne])).1
    iapply hcongr; iexact Han


/-- Focus a live anonymous slot `Ω.getAnon? u = some v_sym`, returning `τ_u` (`anonTy? u = some τ_u`),
    `OwnValLoanFrac`, and a closing wand updating `(v_sym', v_llbc', F_u')` in `OwnAnonSlots`. -/
theorem OwnAnonSlots_focus_val (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) {u : LLBC.Unnamed} {v_sym : SymVal} (hsome : Ω.getAnon? u = some v_sym) :
    OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ⊢@{IProp GF}
      ∃ τ_u : SymTy,
        ⌜anonTy? u = some τ_u⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F_anon u) v_sym τ_u (llbcAnon u) ∗
        (∀ (v_sym' : SymVal) (v_llbc' : LLBCVal) (F_u' : BorShrFracMap),
          OwnValLoanFrac env L Γ Γ_symB S γt F_u' v_sym' τ_u v_llbc' -∗
          OwnAnonSlots env L Γ Γ_symB S γt anonTy?
            (fun w => if w = u then F_u' else F_anon w)
            (fun w => if w = u then v_llbc' else llbcAnon w)
            (Ω.setAnon u v_sym')) := by
  iintro Han
  icases (OwnAnonSlots_extract env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω hsome).1 $$ Han with
    ⟨Hu, Hrest⟩
  cases hτ : anonTy? u with
  | none =>
    irevert Hu; unfold OwnAnonSlot; rw [hτ]; iintro %hf; cases hf
  | some τ_u =>
    iexists τ_u
    isplitr; · ipureintro; rfl
    isplitl [Hu]
    · irevert Hu; rw [OwnAnonSlot_eq env L Γ Γ_symB S γt F_anon llbcAnon hτ v_sym]; iintro Hu; iexact Hu
    iintro %v_sym' %v_llbc' %F_u' Hu'
    let F_anon' : LLBC.Unnamed → BorShrFracMap := fun w => if w = u then F_u' else F_anon w
    let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then v_llbc' else llbcAnon w
    have hnone_er : (Ω.eraseAnon u).getAnon? u = none := SymState.getAnon?_eraseAnon_self Ω u
    have hcongr_rest :
        OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon (Ω.eraseAnon u) ⊢@{IProp GF}
          OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon' llbcAnon' (Ω.eraseAnon u) := by
      unfold OwnAnonSlots
      apply BigSepL.bigSepL_mono
      intro _ ⟨w, v⟩ hmem
      have hw := ((Ω.eraseAnon u).getAnon?_eq_some_iff_mem_toList w v).mpr (List.mem_of_getElem? hmem)
      have hne : w ≠ u := fun heq => by subst heq; rw [hnone_er] at hw; cases hw
      rw [OwnAnonSlot_congr_llbc env L Γ Γ_symB S γt anonTy? F_anon (llbcAnon₂ := llbcAnon') v
        (by simp [llbcAnon', hne])]
      exact (OwnAnonSlot_congr_ctx env γt llbcAnon' w v rfl
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
        (fun _ _ => rfl) (fun p ℓ => by simp [F_anon', hne])).1
    ihave Hrest' := hcongr_rest $$ Hrest
    rw [← osib_setAnon_eraseAnon_self Ω u v_sym']
    iapply (OwnAnonSlots_alloc env L Γ Γ_symB S γt anonTy? F_anon' llbcAnon' (Ω.eraseAnon u)
      v_sym' hnone_er).mpr
    isplitl [Hu']
    · rw [OwnAnonSlot_eq env L Γ Γ_symB S γt F_anon' llbcAnon' hτ v_sym']
      simp only [F_anon', llbcAnon', ↓reduceIte]
      iexact Hu'
    · iexact Hrest'

/-- Erase an anonymous slot `Ω.getAnon? u = some v_sym` from `OwnAnonSlots`, returning its
    type `τ_u` and `OwnValLoanFrac` alongside `OwnAnonSlots ... (Ω.eraseAnon u)`. -/
theorem OwnAnonSlots_erase_plain (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) {u : LLBC.Unnamed} {v_sym : SymVal} (hsome : Ω.getAnon? u = some v_sym) :
    OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ⊢@{IProp GF}
      ∃ τ_u : SymTy,
        ⌜anonTy? u = some τ_u⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F_anon u) v_sym τ_u (llbcAnon u) ∗
        OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon (Ω.eraseAnon u) := by
  iintro Han
  icases (OwnAnonSlots_extract env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω hsome).1 $$ Han with
    ⟨Hu, Hrest⟩
  cases hτ : anonTy? u with
  | none =>
    irevert Hu; unfold OwnAnonSlot; rw [hτ]; iintro %hf; cases hf
  | some τ_u =>
    iexists τ_u
    isplitr; · ipureintro; rfl
    isplitl [Hu]
    · irevert Hu; rw [OwnAnonSlot_eq env L Γ Γ_symB S γt F_anon llbcAnon hτ v_sym]; iintro Hu; iexact Hu
    · iexact Hrest

end LocalAndAnonLUpdAccessors

/-! ### 2.3 Shared-Loan Ledger Unshare & `StaticShrLoanReserve` Pin/Split Bridges -/

section SharedLoanAndStaticReserve

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem osib_nodup_map_append_cons {α β : Type _} (f : α → β)
    {pre post : List α} {e : α} (hnd : ((pre ++ e :: post).map f).Nodup) :
    ((pre ++ post).map f).Nodup ∧ ∀ x ∈ pre ++ post, f x ≠ f e := by
  rw [List.map_append, List.map_cons] at hnd
  have hperm : (pre.map f ++ f e :: post.map f).Perm (f e :: (pre.map f ++ post.map f)) :=
    List.perm_middle
  have hnd' := List.nodup_cons.mp (hperm.nodup_iff.mp hnd)
  refine ⟨by simpa [List.map_append] using hnd'.2, fun x hx heq => ?_⟩
  apply hnd'.1; rw [← heq, ← List.map_append]; exact List.mem_map_of_mem hx

private theorem osib_ledger_split_at
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    {ℓ_root : LLBC.Loan} (hosted : SymHoleHostedLoanShr Ω ℓ_root) :
    ledger.inv ⊢@{IProp GF}
      ∃ (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
        (rem : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)),
        ⌜e.ℓ_root = ℓ_root ∧ (rem.map LocalShrLoanLedgerEntry.ℓ_root).Nodup ∧
          (∀ e' ∈ rem, e'.ℓ_root ≠ ℓ_root) ∧
          (∀ ℓ', ℓ' ≠ ℓ_root → SymHoleHostedLoanShr Ω ℓ' → ∃ e' ∈ rem, e'.ℓ_root = ℓ')⌝ ∗
        e.retTok ∗ ([∗list] x ∈ rem, x.retTok) := by
  obtain ⟨e, hmem, rfl⟩ := ledger.covers ℓ_root hosted
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  have hnd_all := ledger.nodupRoot; rw [hsplit] at hnd_all
  obtain ⟨hnd_rem, hne_rem⟩ := osib_nodup_map_append_cons LocalShrLoanLedgerEntry.ℓ_root hnd_all
  iintro Hinv
  irevert Hinv; unfold LocalShrLoanLedger.inv; rw [hsplit]; iintro Hinv
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hinv with ⟨Hpre, Hcons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨He, Hpost⟩
  iexists e, (pre ++ post)
  isplitr
  · ipureintro
    refine ⟨rfl, hnd_rem, hne_rem, fun ℓ' hne' hhost' => ?_⟩
    obtain ⟨e', hmem', heq'⟩ := ledger.covers ℓ' hhost'
    rw [hsplit, List.mem_append, List.mem_cons] at hmem'
    rcases hmem' with hp | (rfl | hq)
    · exact ⟨e', List.mem_append_left _ hp, heq'⟩
    · exact absurd heq'.symm hne'
    · exact ⟨e', List.mem_append_right _ hq, heq'⟩
  isplitl [He]; · iexact He
  · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hpre Hpost

/-- Extract and fire `endShrLoan` on a `SymHole`-hosted `.loanShr ℓ_root snap` entry in
    `LocalShrLoanLedger`: splits `ledger.inv` at `e` (`e.ℓ_root = ℓ_root`), combines `q_ret = some 1`
    with `e.unshareWand` under `NaPool γt F_na` (e.g. `↑unsyncN ∪ F`) at `E` (`↑syncN ⊆ E`),
    and recovers full `ownValPlace` at `e.place` alongside remaining ledger tokens. -/
theorem LocalShrLoanLedger_endShrLoan_extract
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    {ℓ_root : LLBC.Loan} (hosted : SymHoleHostedLoanShr Ω ℓ_root)
    (hno : ¬ Ω.containsBorrowShrRes ℓ_root)
    (E F_na : CoPset) (hsub : ↑syncN ⊆ E) :
    ledger.inv ⊢@{IProp GF}
      ∃ (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
        (rem : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)),
        ⌜e.ℓ_root = ℓ_root ∧ (rem.map LocalShrLoanLedgerEntry.ℓ_root).Nodup ∧
          (∀ e' ∈ rem, e'.ℓ_root ≠ ℓ_root) ∧
          (∀ ℓ', ℓ' ≠ ℓ_root → SymHoleHostedLoanShr Ω ℓ' → ∃ e' ∈ rem, e'.ℓ_root = ℓ')⌝ ∗
        ([∗list] x ∈ rem, x.retTok) ∗
        ((e.ℓ_phys ↦addr e.place) -∗ NaPool γt F_na -∗
          |={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' e.pin.valLlbc⌝ ∗
            ownValPlace env.hκ.toInstCtx γt e.place e.polyTy v' ∗
            (if e.pin.ownsSnap then e.ownSnapRel v' else emp) ∗
            NaPool γt F_na) := by
  iintro Hinv
  icases (osib_ledger_split_at ledger hosted) $$ Hinv with ⟨%e, %rem, %hmeta, He, Hrem⟩
  iexists e, rem
  isplitr; · ipureintro; exact hmeta
  isplitl [Hrem]; · iexact Hrem
  iintro #Haddr Hpool
  rcases hmeta with ⟨rfl, _⟩
  iapply (e.reassemble_unshare_of_not_containsBorrowShrRes hno E F_na hsub)
  iframe He Haddr Hpool

/-- Extract and fire `activateResBor` on a `SymHole`-hosted `.loanShr ℓ_root snap` entry in
    `LocalShrLoanLedger`: splits `ledger.inv` at `e` (`e.ℓ_root = ℓ_root`), unpacks `q_resBor`
    from `OwnValLoanFrac ... (.borrowRes ℓ_root ty_b)`, combines `optQpVal q_ret + q_resBor = 1`
    with `e.unshareWand`, and recovers full `ownValPlace` at `e.place`. -/
theorem LocalShrLoanLedger_activateResBor_extract
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    {ℓ_root : LLBC.Loan} (hosted : SymHoleHostedLoanShr Ω ℓ_root)
    (hnoShr : ¬ SymStateContainsBorrowShr Ω ℓ_root)
    (E F_na : CoPset) (hsub : ↑syncN ⊆ E) :
    ledger.inv ⊢@{IProp GF}
      ∃ (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
        (rem : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)),
        ⌜e.ℓ_root = ℓ_root ∧ (rem.map LocalShrLoanLedgerEntry.ℓ_root).Nodup ∧
          (∀ e' ∈ rem, e'.ℓ_root ≠ ℓ_root) ∧
          (∀ ℓ', ℓ' ≠ ℓ_root → SymHoleHostedLoanShr Ω ℓ' → ∃ e' ∈ rem, e'.ℓ_root = ℓ')⌝ ∗
        ([∗list] x ∈ rem, x.retTok) ∗
        (∀ (F_bor : BorShrFracMap) (ty_b : SymTy) (ρ : RegionVar) (innerTy : SymTy)
           (v_res_llbc : LLBCVal),
          ⌜stateResOnlyFracSum S.ownsSnapFn Ω L F_loc F_anon F_abs e.ℓ_phys =
              optQpVal (F_bor.get? [] ℓ_root)⌝ -∗
          OwnValLoanFrac env L Γ Γ_symB S γt F_bor (.borrowRes ℓ_root ty_b) (.ref ρ innerTy .Mut)
            v_res_llbc -∗
          (e.ℓ_phys ↦addr e.place) -∗ NaPool γt F_na -∗
          |={E}=> ∃ (ℓ_w : LLBC.Loan) (v' : LLBCVal),
            ⌜ShareRel v' e.pin.valLlbc ∧ v_res_llbc = .borrowRes ℓ_w⌝ ∗
            (⌜ℓ_w = e.ℓ_phys ∧ (isUnsizedTarget env innerTy = true → ∀ vs, e.pin.valLlbc ≠ .array vs)⌝ ∨
              ⌜isUnsizedTarget env innerTy = true⌝ ∗
                ∃ (p_thin p_wide : MrPlace) (N : Nat),
                  (e.ℓ_phys ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
                  ⌜p_thin.ptr.metadata = none ∧
                    p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                    p_wide.aligned = p_thin.aligned ∧
                    (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                    (∃ vs, e.pin.valLlbc = .array vs ∧ vs.length = N)⌝) ∗
            ownValPlace env.hκ.toInstCtx γt e.place e.polyTy v' ∗
            (if e.pin.ownsSnap then e.ownSnapRel v' else emp) ∗
            NaPool γt F_na) := by
  iintro Hinv
  icases (osib_ledger_split_at ledger hosted) $$ Hinv with ⟨%e, %rem, %hmeta, He, Hrem⟩
  iexists e, rem
  isplitr; · ipureintro; exact hmeta
  isplitl [Hrem]; · iexact Hrem
  iintro %F_bor %ty_b %ρ %innerTy %v_res_llbc %hres_eq Hres #Haddr Hpool
  rcases hmeta with ⟨rfl, _⟩
  have hp : S.get? (L e.ℓ_root) = some e.pin := e.hL ▸ e.hS
  icases (OwnValLoanFrac_borrowRes_pinned_iff env L Γ Γ_symB S γt F_bor e.ℓ_root ty_b ρ innerTy
      v_res_llbc hp).mp $$ Hres with ⟨%ℓ_w, %q_resBor, %⟨hv, hq⟩, #Hdisj, Htok⟩
  rw [hq, optQpVal_some] at hres_eq
  irevert Htok; rw [e.hL]; iintro Htok
  ihave Hact := e.reassemble_unshare_activateResBor hnoShr q_resBor hres_eq E F_na hsub $$
    [He Htok Haddr Hpool]
  · iframe He Htok Haddr Hpool
  imod Hact with ⟨%v', %hsh, Hpl, Hsn, Hpool'⟩
  imodintro; iexists ℓ_w, v'; isplitr; · ipureintro; exact ⟨hsh, hv⟩
  isplitr
  · icases Hdisj with ⟨%heq | ⟨%huns, %p_thin, %p_wide, %N, #Ha1, #Ha2, %hpw⟩⟩
    · ileft; ipureintro; exact heq
    · iright; isplitr; · ipureintro; exact huns
      iexists p_thin, p_wide, N; isplitr; · iexact Ha1
      isplitr; · iexact Ha2
      ipureintro; exact hpw
  iframe Hpl Hsn Hpool'

private def staticReserveEntryTransport {sglob : StaticGlobalEnv T GF Eff pc}
    {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {ℓ : LLBC.Loan} {symTy : SymTy}
    (hS_get : S'.get? ℓ = S.get? ℓ)
    (hS_pins : ∀ eg : StaticGlobalEntry T GF Eff pc, ∀ w_pin u_pin,
      S.Pins ℓ eg.H eg.hiVal w_pin u_pin → S'.Pins ℓ eg.H eg.hiVal w_pin u_pin) :
    StaticShrLoanReserveEntry T GF Eff pc sglob S γt ℓ symTy →
    StaticShrLoanReserveEntry T GF Eff pc sglob S' γt ℓ symTy
  | .unmaterialized eg hmem hloan hsym hunpin =>
      .unmaterialized eg hmem hloan hsym (hS_get.trans hunpin)
  | .pinned eg hmem hloan hsym w_pin u_pin q_res hpin =>
      .pinned eg hmem hloan hsym w_pin u_pin q_res (hS_pins eg w_pin u_pin hpin)

private theorem staticReserveEntryTransport_resTok {sglob : StaticGlobalEnv T GF Eff pc}
    {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {ℓ : LLBC.Loan} {symTy : SymTy}
    (hS_get : S'.get? ℓ = S.get? ℓ)
    (hS_pins : ∀ eg : StaticGlobalEntry T GF Eff pc, ∀ w_pin u_pin,
      S.Pins ℓ eg.H eg.hiVal w_pin u_pin → S'.Pins ℓ eg.H eg.hiVal w_pin u_pin)
    (e : StaticShrLoanReserveEntry T GF Eff pc sglob S γt ℓ symTy) :
    (staticReserveEntryTransport hS_get hS_pins e).resTok = e.resTok := by
  cases e <;> rfl

private def staticReserveReplaceSelf {sglob : StaticGlobalEnv T GF Eff pc}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {Ω : SymState}
    (res : StaticShrLoanReserve T GF Eff pc sglob S L γt Ω)
    {ℓ : LLBC.Loan} {symTy : SymTy}
    {pre post : List (Σ p : LLBC.Loan × SymTy, StaticShrLoanReserveEntry T GF Eff pc sglob S γt p.1 p.2)}
    {entry : StaticShrLoanReserveEntry T GF Eff pc sglob S γt ℓ symTy}
    (hsplit : res.entries = pre ++ ⟨(ℓ, symTy), entry⟩ :: post)
    (entry' : StaticShrLoanReserveEntry T GF Eff pc sglob S γt ℓ symTy) :
    StaticShrLoanReserve T GF Eff pc sglob S L γt Ω :=
  let x' : Σ p : LLBC.Loan × SymTy, StaticShrLoanReserveEntry T GF Eff pc sglob S γt p.1 p.2 :=
    ⟨(ℓ, symTy), entry'⟩
  { entries := pre ++ x' :: post
    nodupLoans := by simpa [hsplit, x'] using res.nodupLoans
    staticL := fun y hy => by
      rw [List.mem_append, List.mem_cons] at hy
      rcases hy with hp | rfl | hq
      · exact res.staticL y (by rw [hsplit]; exact List.mem_append_left _ hp)
      · exact res.staticL ⟨(ℓ, symTy), entry⟩ (by rw [hsplit]; exact List.mem_append_right _ (.head _))
      · exact res.staticL y (by rw [hsplit]; exact List.mem_append_right _ (.tail _ hq))
    inView := fun y hy => by
      rw [List.mem_append, List.mem_cons] at hy
      rcases hy with hp | rfl | hq
      · exact res.inView y (by rw [hsplit]; exact List.mem_append_left _ hp)
      · exact res.inView ⟨(ℓ, symTy), entry⟩ (by rw [hsplit]; exact List.mem_append_right _ (.head _))
      · exact res.inView y (by rw [hsplit]; exact List.mem_append_right _ (.tail _ hq))
    covers := fun ℓ' τ' hs' => by
      obtain ⟨y, hym, hy⟩ := res.covers ℓ' τ' hs'
      rw [hsplit, List.mem_append, List.mem_cons] at hym
      rcases hym with hp | rfl | hq
      · exact ⟨y, List.mem_append_left _ hp, hy⟩
      · exact ⟨x', List.mem_append_right _ (.head _), hy⟩
      · exact ⟨y, List.mem_append_right _ (.tail _ hq), hy⟩ }

/-- 0-step reserve split for an already-pinned `'static` global in `StaticShrLoanReserve`:
    halves `q_res` into `res'.inv ∗ hiLoanShrTok H_p γt q_read ℓ a_p w_pin u_pin`. -/
theorem StaticShrLoanReserve_halve_pinned
    {sglob : StaticGlobalEnv T GF Eff pc} {S : ShrLoanPin T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {Ω : SymState}
    (res : StaticShrLoanReserve T GF Eff pc sglob S L γt Ω)
    {ℓ : LLBC.Loan} {symTy : SymTy}
    {H_p : HiTyRel T GF Eff pc} {a_p : H_p.HiTy} {w_pin : H_p.ShrWit} {u_pin : LLBCVal}
    (hstat : Ω.getStaticLoan? ℓ = some symTy)
    (hpin : S.Pins ℓ H_p a_p w_pin u_pin) :
    res.inv ⊢@{IProp GF}
      ∃ (q_read : Qp) (res' : StaticShrLoanReserve T GF Eff pc sglob S L γt Ω),
        hiLoanShrTok H_p γt q_read ℓ a_p w_pin u_pin ∗ res'.inv := by
  obtain ⟨x, hmem, hx⟩ := res.covers ℓ symTy hstat
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  rcases x with ⟨⟨ℓ₀, τ₀⟩, entry⟩; dsimp only at hx; cases hx
  cases entry with
  | unmaterialized _ _ _ _ hunpin => rw [ShrLoanPin.Pins] at hpin; rw [hpin] at hunpin; cases hunpin
  | pinned eg₀ hmem₀ hloan₀ hsym₀ w₀ u₀ q_res hpin₀ =>
    have heq : ShrLoanPinEntry.hi eg₀.H eg₀.hiVal w₀ u₀ = ShrLoanPinEntry.hi H_p a_p w_pin u_pin :=
      Option.some.inj (hpin₀.symm.trans hpin)
    cases heq
    let entry' : StaticShrLoanReserveEntry T GF Eff pc sglob S γt ℓ symTy :=
      .pinned eg₀ hmem₀ hloan₀ hsym₀ w₀ u_pin q_res.half hpin₀
    let res' := staticReserveReplaceSelf res hsplit entry'
    iintro Hinv; irevert Hinv; unfold StaticShrLoanReserve.inv; rw [hsplit]; iintro Hinv
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hinv with ⟨Hpre, Hcons⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨Hx, Hpost⟩
    have hhalf := StaticShrLoanReserveEntry.halve_pinned (γt := γt) hmem₀ hloan₀ hsym₀ w₀ u_pin q_res hpin₀
    icases hhalf $$ Hx with ⟨Hx', Htok⟩
    iexists q_res.half, res'
    isplitl [Htok]; · dsimp only at hloan₀; rw [← hloan₀]; iexact Htok
    dsimp only [StaticShrLoanReserve.inv, res', staticReserveReplaceSelf]
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hpre]; · iexact Hpre
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hx' Hpost

/-- Lookup or first-time materialize a `'static` literal loan `ℓ ∈ Ω.staticLoans` inside
    `StaticShrLoanReserve`, extracting a fractional `q_read : Qp` `hiLoanShrTok` while preserving
    `res'.inv`. -/
theorem StaticShrLoanReserve_lookup_or_pin
    {sglob : StaticGlobalEnv T GF Eff pc} {S : ShrLoanPin T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {Ω : SymState}
    (res : StaticShrLoanReserve T GF Eff pc sglob S L γt Ω)
    {ℓ : LLBC.Loan} {symTy : SymTy} (hstat : Ω.getStaticLoan? ℓ = some symTy)
    (hlit : S.get? ℓ = none → ∀ eg ∈ sglob.entries, eg.staticLoan = ℓ →
      ∃ gName vaultN, eg.backing = .literal gName vaultN) :
    sglob.inv ∗ res.inv ⊢@{IProp GF}
      |={⊤}=> ∃ (S' : ShrLoanPin T GF Eff pc)
        (eg : StaticGlobalEntry T GF Eff pc) (w_pin : eg.H.ShrWit) (u_pin : LLBCVal) (q_read : Qp)
        (res' : StaticShrLoanReserve T GF Eff pc sglob S' L γt Ω),
        ⌜eg ∈ sglob.entries ∧ eg.staticLoan = ℓ ∧ eg.symTy = symTy ∧
          S'.Pins ℓ eg.H eg.hiVal w_pin u_pin ∧
          (∀ ℓ', ℓ' ≠ ℓ → S'.get? ℓ' = S.get? ℓ') ∧
          (∀ ℓ' H' a' w' u', S.Pins ℓ' H' a' w' u' → S'.Pins ℓ' H' a' w' u')⌝ ∗
        hiLoanShrTok eg.H γt q_read ℓ eg.hiVal w_pin u_pin ∗ res'.inv := by
  obtain ⟨x, hmem, hx⟩ := res.covers ℓ symTy hstat
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  rcases x with ⟨⟨ℓ₀, τ₀⟩, entry⟩; dsimp only at hx; cases hx
  have hnd_all := res.nodupLoans; rw [hsplit] at hnd_all
  obtain ⟨_, hne_rem⟩ := osib_nodup_map_append_cons
    (fun y : Σ p : LLBC.Loan × SymTy, StaticShrLoanReserveEntry T GF Eff pc sglob S γt p.1 p.2 => y.1.1)
    hnd_all
  iintro ⟨#Hsglob, Hinv⟩
  irevert Hinv; unfold StaticShrLoanReserve.inv; rw [hsplit]; iintro Hinv
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hinv with ⟨Hpre, Hcons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨Hx, Hpost⟩
  cases entry with
  | pinned eg hmem₀ hloan₀ hsym₀ w_pin u_pin q_res hpin =>
    imodintro
    let res' := staticReserveReplaceSelf res hsplit (.pinned eg hmem₀ hloan₀ hsym₀ w_pin u_pin q_res.half hpin)
    have hhalf := StaticShrLoanReserveEntry.halve_pinned (γt := γt) hmem₀ hloan₀ hsym₀ w_pin u_pin q_res hpin
    icases hhalf $$ Hx with ⟨Hx', Htok⟩
    iexists S, eg, w_pin, u_pin, q_res.half, res'
    isplitr; · ipureintro; exact ⟨hmem₀, hloan₀, hsym₀, hpin, (fun _ _ => rfl), fun _ _ _ _ _ h => h⟩
    isplitl [Htok]; · dsimp only at hloan₀; rw [← hloan₀]; iexact Htok
    dsimp only [StaticShrLoanReserve.inv, res', staticReserveReplaceSelf]
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hpre]; · iexact Hpre
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hx' Hpost
  | unmaterialized eg hmem₀ hloan₀ hsym₀ hunpin =>
    obtain ⟨gName, vaultN, hbak⟩ := hlit hunpin eg hmem₀ hloan₀
    imod (StaticShrLoanReserveEntry.materialize_literal hmem₀ hloan₀ hbak (γt := γt)) $$ Hsglob with
      ⟨%w_pin, %u_pin, %q_half, Htok1, Htok2⟩
    imodintro
    let S' := S.insert ℓ eg.H eg.hiVal w_pin u_pin
    have hS'_ne : ∀ ℓ', ℓ' ≠ ℓ → S'.get? ℓ' = S.get? ℓ' := fun _ hne =>
      ShrLoanPin.get?_insert_ne S hne eg.H eg.hiVal w_pin u_pin
    let tr := fun (y : Σ p : LLBC.Loan × SymTy, StaticShrLoanReserveEntry T GF Eff pc sglob S γt p.1 p.2)
        (hy : y.1.1 ≠ ℓ) =>
      (⟨y.1, staticReserveEntryTransport (hS'_ne y.1.1 hy)
        (fun eg' w' u' hp' => (ShrLoanPin.pins_insert_ne S hy eg.H eg.hiVal w_pin u_pin).mpr hp')
        y.2⟩ : Σ p : LLBC.Loan × SymTy, StaticShrLoanReserveEntry T GF Eff pc sglob S' γt p.1 p.2)
    let pre' := pre.attach.map fun ⟨y, hy⟩ => tr y (hne_rem y (List.mem_append_left _ hy))
    let post' := post.attach.map fun ⟨y, hy⟩ => tr y (hne_rem y (List.mem_append_right _ hy))
    let x' : Σ p : LLBC.Loan × SymTy, StaticShrLoanReserveEntry T GF Eff pc sglob S' γt p.1 p.2 :=
      ⟨(ℓ, symTy), .pinned eg hmem₀ hloan₀ hsym₀ w_pin u_pin q_half
        (ShrLoanPin.pins_insert_self S ℓ eg.H eg.hiVal w_pin u_pin)⟩
    have hmap_pre : pre'.map (fun y => y.1.1) = pre.map (fun y => y.1.1) := by simp [pre', tr]
    have hmap_post : post'.map (fun y => y.1.1) = post.map (fun y => y.1.1) := by simp [post', tr]
    let res' : StaticShrLoanReserve T GF Eff pc sglob S' L γt Ω :=
      { entries := pre' ++ x' :: post'
        nodupLoans := by
          have hnd0 := res.nodupLoans
          rw [hsplit, List.map_append, List.map_cons] at hnd0
          rw [List.map_append, List.map_cons, hmap_pre, hmap_post]; exact hnd0
        staticL := fun y hy => by
          rw [List.mem_append, List.mem_cons] at hy
          rcases hy with hp | rfl | hq
          · simp only [pre', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hp
            rcases hp with ⟨z, hz, rfl⟩; exact res.staticL z (by rw [hsplit]; exact List.mem_append_left _ hz)
          · exact res.staticL ⟨(ℓ, symTy), _⟩ (by rw [hsplit]; exact List.mem_append_right _ (.head _))
          · simp only [post', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hq
            rcases hq with ⟨z, hz, rfl⟩; exact res.staticL z (by rw [hsplit]; exact List.mem_append_right _ (.tail _ hz))
        inView := fun y hy => by
          rw [List.mem_append, List.mem_cons] at hy
          rcases hy with hp | rfl | hq
          · simp only [pre', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hp
            rcases hp with ⟨z, hz, rfl⟩; exact res.inView z (by rw [hsplit]; exact List.mem_append_left _ hz)
          · exact res.inView ⟨(ℓ, symTy), _⟩ (by rw [hsplit]; exact List.mem_append_right _ (.head _))
          · simp only [post', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hq
            rcases hq with ⟨z, hz, rfl⟩; exact res.inView z (by rw [hsplit]; exact List.mem_append_right _ (.tail _ hz))
        covers := fun ℓ' τ' hs' => by
          obtain ⟨y, hym, hy⟩ := res.covers ℓ' τ' hs'
          rw [hsplit, List.mem_append, List.mem_cons] at hym
          rcases hym with hp | rfl | hq
          · exact ⟨tr y (hne_rem y (List.mem_append_left _ hp)),
              List.mem_append_left _ (by simp only [pre', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨y, hp, rfl⟩), hy⟩
          · exact ⟨x', List.mem_append_right _ (.head _), hy⟩
          · exact ⟨tr y (hne_rem y (List.mem_append_right _ hq)),
              List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨y, hq⟩, List.mem_attach _ _, rfl⟩)), hy⟩ }
    have haux_tok : ∀ (l : List (Σ p : LLBC.Loan × SymTy, StaticShrLoanReserveEntry T GF Eff pc sglob S γt p.1 p.2))
        (hl : ∀ y ∈ l, y.1.1 ≠ ℓ),
        ([∗list] y ∈ l, y.2.resTok) ⊢@{IProp GF} ([∗list] y ∈ l.attach.map fun p => tr p.1 (hl p.1 p.2), y.2.resTok) := by
      intro l hl; induction l with
      | nil => exact .rfl
      | cons y ys ih =>
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
        iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hy, Hys⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Hy]
        · dsimp only [tr]; rw [staticReserveEntryTransport_resTok]; iexact Hy
        · iapply (ih fun z hz => hl z (.tail _ hz)); iexact Hys
    have hpre_tok : ([∗list] y ∈ pre, y.2.resTok) ⊢@{IProp GF} ([∗list] y ∈ pre', y.2.resTok) :=
      haux_tok pre (fun y hy => hne_rem y (List.mem_append_left _ hy))
    have hpost_tok : ([∗list] y ∈ post, y.2.resTok) ⊢@{IProp GF} ([∗list] y ∈ post', y.2.resTok) :=
      haux_tok post (fun y hy => hne_rem y (List.mem_append_right _ hy))
    iexists S', eg, w_pin, u_pin, q_half, res'
    isplitr
    · ipureintro
      refine ⟨hmem₀, hloan₀, hsym₀, ShrLoanPin.pins_insert_self S ℓ eg.H eg.hiVal w_pin u_pin, hS'_ne,
        fun ℓ' H' a' w' u' hp' => ?_⟩
      have hne : ℓ' ≠ ℓ := fun heq => by subst heq; rw [ShrLoanPin.Pins, hunpin] at hp'; cases hp'
      exact (ShrLoanPin.pins_insert_ne S hne eg.H eg.hiVal w_pin u_pin).mpr hp'
    isplitl [Htok1]; · iexact Htok1
    dsimp only [StaticShrLoanReserve.inv, res']
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hpre]; · iapply hpre_tok; iexact Hpre
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Htok2]; · dsimp only [x', StaticShrLoanReserveEntry.resTok]; iexact Htok2
      · iapply hpost_tok; iexact Hpost

end SharedLoanAndStaticReserve

end Aeneas.IrisWP
