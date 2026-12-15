/-
  Phase-2 Wave-3C Flat Function Call Soundness Core
  (`Aeneas.IrisWP.StmtSoundCallFlatCore`, Milestone `M62` Part 1 / Phase 2).

  Modular foundation for `M62` (`StmtSoundCallFlat`) and `M63` (`StmtSoundCallDag`):
  - **Section 1**: Pure DAG/loan helpers (`callFreshLoans`, `mem_callFreshLoans_iff`,
      `InterpAbsShrDagEager_pushAbsList`, `buildDagAbsList_flat_eq`, `callRetShrLoans`,
      `callArgListShrFracSum`), Phase-2 un-ledgered transit core (`CharonStateWitCore`,
      `CharonStateCoreBody`, `_split_ledgers`, `_join_ledgers`), `OwnValAppPlace`,
      `CallRetAppCompat`, `CallRetPlaceWand`, `CallArgValRes`, and `CallArgValListRes`.
  - **Section 2**: `callArgsToAbs_build_step`, `callArgsToAbs_build_list_step`, &
      `callArgsToAbs_build_ownCallArgs` (Stage 3) with exact `stateShrFracSumPhys` conservation
      and `.borrowShr` entry/fraction invariants for `CallShrWandsBag`.
  - **Section 3a**: `callFreshLoans_mint` (Stage 5) & Stage 6 contracts (`PendingRetAbsShr`,
      `PendingRetAbsShrToks`, `ProjRetCompoundHook`, `OwnValAppPlace_pattern_of_nonSym`,
      `CallRetPlaceBridge`).
-/
import Proofs.Aeneas.IrisWP.OwnStateLedger
import Proofs.Aeneas.IrisWP.OwnStateSpecs
import Proofs.Aeneas.IrisWP.OwnStateFrame
import Proofs.Aeneas.Sym.SemanticsITreeStmts
import Proofs.LLBC.CallWP
import Proofs.LLBC.AstWPCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Pure DAG/Loan Helpers & Decoupled `M57` / MiniRust Interfaces -/

section PureCallDagHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Pure list of fresh loans minted across Stage 5 (`SymEval.call`), matching
    `SemanticsITreeStmts.lean`. -/
def callFreshLoans (info : InferredSigSlots) (A_out : RegionVar → List AbsProjEntry)
    (S_ret : List (LLBC.Loan × SymTy)) (v_ret : SymVal) : List LLBC.Loan :=
  (loansInVal v_ret ++
    (info.outlivesDagOrder.flatMap fun ρ => (A_out ρ).flatMap loansInAbsEntry) ++
    S_ret.map Prod.fst).eraseDups

theorem mem_callFreshLoans_iff (info : InferredSigSlots) (A_out : RegionVar → List AbsProjEntry)
    (S_ret : List (LLBC.Loan × SymTy)) (v_ret : SymVal) (ℓ : LLBC.Loan) :
    ℓ ∈ callFreshLoans info A_out S_ret v_ret ↔
      ℓ ∈ loansInVal v_ret ∨
      (∃ ρ ∈ info.outlivesDagOrder, ∃ e ∈ A_out ρ, ℓ ∈ loansInAbsEntry e) ∨
      ℓ ∈ S_ret.map Prod.fst := by
  dsimp only [callFreshLoans]
  rw [List.mem_eraseDups, List.mem_append, List.mem_append]
  simp only [List.mem_flatMap]
  constructor
  · rintro ((h1 | ⟨ρ, hρ, e, he, hℓ⟩) | h3)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨ρ, hρ, e, he, hℓ⟩)
    · exact Or.inr (Or.inr h3)
  · rintro (h1 | ⟨ρ, hρ, e, he, hℓ⟩ | h3)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨ρ, hρ, e, he, hℓ⟩)
    · exact Or.inr h3

mutual
  /-- Collect all `.sym σ` identifiers appearing in a `SymVal` (not `.symB`),
      listing every `.sym` needed for pre-evacuation. -/
  def callSymsInVal : SymVal → List SymId
    | .sym σ _ => [σ]
    | .box v | .borrowMut _ v | .loanShr _ v => callSymsInVal v
    | .tuple vs | .variant _ _ _ vs | .array _ vs | .slice _ vs => callSymsInValList vs
    | _ => []

  def callSymsInValList : List SymVal → List SymId
    | [] => []
    | v :: vs => callSymsInVal v ++ callSymsInValList vs
end

theorem mem_callSymsInVal_iff {σ : SymId} :
    ∀ {v : SymVal}, v.containsPlainSym σ = true → σ ∈ callSymsInVal v := by
  intro v; induction v using SymVal.ind with
  | sym σ' _ =>
    intro h; simp only [SymVal.containsPlainSym, beq_iff_eq] at h; subst h; simp [callSymsInVal]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; simp only [SymVal.containsPlainSym] at h; simpa [callSymsInVal] using ih h
  | tuple vs ih | variant _ _ _ vs ih | array _ vs ih | slice _ vs ih =>
    intro h
    simp only [SymVal.containsPlainSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    have hmem := ih f hf hcf
    simp only [callSymsInVal]
    clear ih hcf
    induction vs with
    | nil => cases hf
    | cons u us ihu =>
      simp only [callSymsInValList, List.mem_append]
      rcases List.mem_cons.mp hf with rfl | hus
      · exact Or.inl hmem
      · exact Or.inr (ihu hus)
  | _ => intro h; simp [SymVal.containsPlainSym] at h

theorem mem_callSymsInVal_of_symValContainsSymTy {σ : SymId} {τ : SymTy} :
    ∀ {v : SymVal}, SymValContainsSymTy σ τ v → σ ∈ callSymsInVal v
  | _, .sym => by simp [callSymsInVal]
  | _, .box h | _, .borrowMut h | _, .loanShr h => by
    simpa [callSymsInVal] using mem_callSymsInVal_of_symValContainsSymTy h
  | _, .tuple (fs := vs) (f := f) hm h
  | _, .variant (fs := vs) (f := f) hm h
  | _, .array (es := vs) (e := f) hm h
  | _, .slice (es := vs) (e := f) hm h => by
    have hcf := mem_callSymsInVal_of_symValContainsSymTy h
    simp only [callSymsInVal]
    suffices haux : ∀ (us : List SymVal), f ∈ us → σ ∈ callSymsInValList us from haux vs hm
    intro us hus; induction us with
    | nil => cases hus
    | cons u us ih =>
      simp only [callSymsInValList, List.mem_append]
      rcases List.mem_cons.mp hus with rfl | htl
      · exact Or.inl hcf
      · exact Or.inr (ih htl)

def callSymsInAbsEntry : AbsProjEntry → List SymId
  | .borrowMut _ v | .loanShr _ v => callSymsInVal v
  | .projLoans σ _ _ | .projBorrows σ _ _ | .symProj σ _ _ _ => [σ]
  | _ => []

theorem mem_callSymsInAbsEntry_loanShr_sym (ℓ : LLBC.Loan) (σ : SymId) (τ : SymTy) :
    σ ∈ callSymsInAbsEntry (.loanShr ℓ (.sym σ τ)) := by
  simp [callSymsInAbsEntry, callSymsInVal]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem call_bigSepL_mono_mem {α : Type} {xs : List α} {Φ Ψ : α → IProp GF}
    (h : ∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) :
    ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans
      (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
    exact BI.sep_mono (h x (.head _)) (ih fun y hy => h y (.tail _ hy))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem call_bigSepL_of_mem {α : Type} {xs : List α} {Φ : α → IProp GF}
    (h : ∀ x ∈ xs, ⊢@{IProp GF} Φ x) : ⊢@{IProp GF} ([∗list] x ∈ xs, Φ x) := by
  induction xs with
  | nil => iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons x xs ih =>
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl []
    · iapply (h x (.head _))
    · iapply (ih fun y hy => h y (.tail _ hy))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem call_bigSepL_single_elem {α : Type} [DecidableEq α] (x₀ : α) (P : IProp GF) (Φ : α → IProp GF)
    (h_hit : P ⊢@{IProp GF} Φ x₀) (h_miss : ∀ x, x ≠ x₀ → ⊢@{IProp GF} Φ x) :
    ∀ xs : List α, xs.Nodup → P ⊢@{IProp GF} ([∗list] x ∈ xs, Φ x)
  | [], _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases hx : x = x₀
    · subst hx; iintro Hp
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hp]; · iapply h_hit; iexact Hp
      · iapply (call_bigSepL_of_mem fun y hy => h_miss y (fun he => hnd.1 (he ▸ hy)))
    · iintro Hp
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl []; · iapply (h_miss x hx)
      · iapply (call_bigSepL_single_elem x₀ P Φ h_hit h_miss xs hnd.2); iexact Hp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem call_bigSepL_zip_combine {α : Type} (Φ₁ Φ₂ Ψ : α → IProp GF)
    (h : ∀ x, Φ₁ x -∗ Φ₂ x -∗ Ψ x) :
    ∀ xs : List α, ([∗list] x ∈ xs, Φ₁ x) -∗ ([∗list] x ∈ xs, Φ₂ x) -∗ ([∗list] x ∈ xs, Ψ x)
  | [] => by iintro _ _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | x :: xs => by
    iintro H1 H2
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H1 with ⟨Hx1, Hxs1⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2 with ⟨Hx2, Hxs2⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hx1 Hx2]; · iapply h x $$ Hx1 Hx2
    · iapply (call_bigSepL_zip_combine Φ₁ Φ₂ Ψ h xs) $$ Hxs1 Hxs2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem call_bigSepL_sublist_of_nodup {α : Type} (Φ : α → IProp GF) :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
      ([∗list] y ∈ ys, Φ y) ⊢@{IProp GF} ([∗list] x ∈ xs, Φ x)
  | [], _, _, _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | x :: xs, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ys₁, ys₂, rfl⟩ := List.append_of_mem (hsub x (.head _))
    iintro Hys
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hys with ⟨H1, Hcons⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hcons with ⟨Hx, H2⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hx]; · iexact Hx
    iapply (call_bigSepL_sublist_of_nodup Φ xs (ys₁ ++ ys₂) hnd.2 fun z hz => by
      have hm := hsub z (.tail _ hz)
      simp only [List.mem_append, List.mem_cons] at hm ⊢
      rcases hm with h | (rfl | h)
      · exact Or.inl h
      · exact absurd hz hnd.1
      · exact Or.inr h)
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
    iframe H1 H2

/-- Batch push of `As : List RegionAbs` into `InterpAbsShrDagEager`, supporting intra-`As` DAG edges
    without requiring `A.parents = []` and keeping `shrReqs := fun _ => []` in Phase 2. -/
theorem InterpAbsShrDagEager_pushAbsList
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)}
    {F_abs : AbsId → List AbsEntryFrac} {Ω : SymState} (As : List RegionAbs)
    (hfr_eq : ∀ aid, Ω.AbsIdFresh aid → (∀ A ∈ As, A.id ≠ aid) → shrReqs' aid = [])
    (hB_eq : ∀ B ∈ Ω.abs, shrReqs' B.id = shrReqs B.id)
    (hnd_new : ((As.flatMap fun A => shrReqs' A.id).map Prod.fst).Nodup)
    (hdisj_old : ∀ A ∈ As, ∀ p ∈ shrReqs' A.id, ∀ B ∈ Ω.abs, ∀ q ∈ shrReqs B.id, p.1 ≠ q.1)
    (hmem_new : ∀ A ∈ As, ∀ p ∈ shrReqs' A.id, ∃ snap, .loanShr p.1 snap ∈ A.entries) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω -∗
    ([∗list] A ∈ As, OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs' A.id) A (F_abs A.id)) -∗
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs' F_abs (Ω.pushAbsList As) := by
  unfold InterpAbsShrDagEager
  iintro ⟨%⟨hnd, hmem, _⟩, Hlist⟩ HAs
  have hfm_old : (Ω.abs.flatMap fun B => shrReqs' B.id) = Ω.abs.flatMap fun B => shrReqs B.id := by
    suffices haux : ∀ Bs : List RegionAbs, (∀ B ∈ Bs, shrReqs' B.id = shrReqs B.id) →
        (Bs.flatMap fun B => shrReqs' B.id) = Bs.flatMap fun B => shrReqs B.id from haux Ω.abs hB_eq
    intro Bs hBs; induction Bs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.flatMap_cons, hBs B (.head _)]
      exact congrArg (shrReqs B.id ++ ·) (ih fun X hX => hBs X (.tail _ hX))
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · simp only [SymState.pushAbsList, List.flatMap_append, List.map_append, hfm_old]
      refine List.nodup_append.mpr ⟨hnd, hnd_new, fun ℓ₁ h1 ℓ₂ h2 heq => ?_⟩
      subst heq
      rw [List.mem_map] at h1 h2
      rcases h1 with ⟨q, hq, hqeq⟩
      rcases h2 with ⟨p, hp, rfl⟩
      rw [List.mem_flatMap] at hq hp
      rcases hq with ⟨B, hB, hqB⟩
      rcases hp with ⟨A, hA, hpA⟩
      exact absurd hqeq.symm (hdisj_old A hA p hpA B hB q hqB)
    · intro B hB p hp
      simp only [SymState.pushAbsList, List.mem_append] at hB
      rcases hB with hB | hB
      · rw [hB_eq B hB] at hp; exact hmem B hB p hp
      · exact hmem_new B hB p hp
    · intro aid haid
      exact hfr_eq aid (fun ⟨B, hB, hid⟩ => haid ⟨B, by simp [SymState.pushAbsList, hB], hid⟩)
        (fun A hA heq => haid ⟨A, by simp [SymState.pushAbsList, hA], heq⟩)
  · simp only [SymState.pushAbsList]
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hlist]
    · iapply (call_bigSepL_mono_mem fun B hB => by rw [hB_eq B hB])
      iexact Hlist
    · iexact HAs

theorem buildDagAbsList_flat_eq
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (pipeEntries mainEntries : RegionVar → List AbsProjEntry) (canEnd : Bool)
    (hni : info.sig.nestedInnerRegions = []) :
    buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries canEnd =
      info.outlivesDagOrder.map fun ρ =>
        { id := (lookupDagAbsId? mainPairs ρ).getD 0
          regions := [ρ]
          parents := ((outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? mainPairs))
          entries := mainEntries ρ
          canEnd := canEnd } := by
  unfold buildDagAbsList
  simp only [hni, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  induction info.outlivesDagOrder with
  | nil => rfl
  | cons ρ rs ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, ih]

theorem SymExecEnv.foldl_mintFreshLoan_vals {ctx : PolyTyCtx Eff krate fd}
    (liveLoans : List LLBC.Loan) (loans : List LLBC.Loan) (e : SymExecEnv ctx) :
    (loans.foldl (fun acc ℓ => acc.mintFreshLoan liveLoans ℓ) e).vals = e.vals := by
  induction loans generalizing e with
  | nil => rfl
  | cons ℓ ls ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    dsimp only [SymExecEnv.mintFreshLoan]; split <;> rfl

theorem SymExecEnv.registerCallBacksAux_vals {ctx : PolyTyCtx Eff krate fd}
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal) :
    ∀ (regs : List RegionVar)
      (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)))
      (env : SymExecEnv ctx),
      (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? regs backs env).vals = env.vals
  | [], _, _ => by rw [registerCallBacksAux.eq_def]
  | [ρ], br, env => by
    rw [registerCallBacksAux.eq_def]; dsimp only
    cases lookupDagAbsId? mainPairs ρ with
    | none => rfl
    | some _ =>
      dsimp only
      by_cases hni : info.sig.nestedInnerRegions.contains ρ
      · simp only [hni, ↓reduceDIte]
        cases lookupDagAbsId? pipePairs ρ <;> rfl
      · simp only [hni, Bool.false_eq_true, ↓reduceDIte]; rfl
  | ρ₁ :: ρ₂ :: rest, (br₁, tl), env => by
    rw [registerCallBacksAux.eq_def]; dsimp only
    rw [registerCallBacksAux_vals info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal?
          (ρ₂ :: rest) tl _,
        registerCallBacksAux_vals info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal?
          [ρ₁] br₁ env]
termination_by regs _ _ => regs.length

theorem SymExecEnv.registerCallBacksAux_innerOrigin {ctx : PolyTyCtx Eff krate fd}
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal) :
    ∀ (regs : List RegionVar)
      (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)))
      (env : SymExecEnv ctx),
      (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? regs backs env).innerOrigin = env.innerOrigin
  | [], _, _ => by rw [registerCallBacksAux.eq_def]
  | [ρ], br, env => by
    rw [registerCallBacksAux.eq_def]; dsimp only
    cases lookupDagAbsId? mainPairs ρ with
    | none => rfl
    | some _ =>
      dsimp only
      by_cases hni : info.sig.nestedInnerRegions.contains ρ
      · simp only [hni, ↓reduceDIte]
        cases lookupDagAbsId? pipePairs ρ <;> rfl
      · simp only [hni, Bool.false_eq_true, ↓reduceDIte]; rfl
  | ρ₁ :: ρ₂ :: rest, (br₁, tl), env => by
    rw [registerCallBacksAux.eq_def]; dsimp only
    rw [registerCallBacksAux_innerOrigin info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal?
          (ρ₂ :: rest) tl _,
        registerCallBacksAux_innerOrigin info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal?
          [ρ₁] br₁ env]
termination_by regs _ _ => regs.length

theorem SymExecEnv.registerCallBacksAux_usedOrigins {ctx : PolyTyCtx Eff krate fd}
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal) :
    ∀ (regs : List RegionVar)
      (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)))
      (env : SymExecEnv ctx),
      (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? regs backs env).usedOrigins = env.usedOrigins
  | [], _, _ => by rw [registerCallBacksAux.eq_def]
  | [ρ], br, env => by
    rw [registerCallBacksAux.eq_def]; dsimp only
    cases lookupDagAbsId? mainPairs ρ with
    | none => rfl
    | some _ =>
      dsimp only
      by_cases hni : info.sig.nestedInnerRegions.contains ρ
      · simp only [hni, ↓reduceDIte]
        cases lookupDagAbsId? pipePairs ρ <;> rfl
      · simp only [hni, Bool.false_eq_true, ↓reduceDIte]; rfl
  | ρ₁ :: ρ₂ :: rest, (br₁, tl), env => by
    rw [registerCallBacksAux.eq_def]; dsimp only
    rw [registerCallBacksAux_usedOrigins info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal?
          (ρ₂ :: rest) tl _,
        registerCallBacksAux_usedOrigins info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal?
          [ρ₁] br₁ env]
termination_by regs _ _ => regs.length

/-- Pointwise fractional bindability witness for a pinned physical shared loan `S.get? (L ℓ)`. -/
noncomputable def ShrPinBindable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty) (γt : LLBCThreadId)
    (ℓ : LLBC.Loan) (inner : SymTy) (a_in : ctx.carrier inner)
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) : IProp GF :=
  iprop(∀ q : Qp,
    (match S.get? (L ℓ) with
     | some e_pin => e_pin.tokOf γt q (L ℓ)
     | none => iprop(⌜False⌝)) -∗
    ∃ (b : ShrPlaceBind T GF Eff pc) (H_in : HiTyRel T GF Eff pc) (hres : env.resolve? inner = some H_in)
      (hH : b.H_in = H_in),
      ⌜b.innerTy = inner ∧ b.loan = L ℓ ∧ mv = .Ptr b.place.ptr ∧
        ty_mr = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) ∧
        b.place.aligned = true ∧
        bridge.rel inner H_in hres a_in (hH ▸ b.a_hi) ∧
        loanTy? b.loan = some H_in.semInterp.resolvedTy.ty⌝ ∗
      (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗
      PlaceInboundsFor H_in b.place ∗
      ((b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u -∗
        match S.get? (L ℓ) with
        | some e_pin => e_pin.tokOf γt q (L ℓ)
        | none => iprop(⌜False⌝)))

theorem ShrPinBindable_of_hi {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty) (γt : LLBCThreadId)
    {ℓ : LLBC.Loan} {inner : SymTy} {a_in : ctx.carrier inner}
    {H_in : HiTyRel T GF Eff pc} (hres : env.resolve? inner = some H_in)
    (a_hi : H_in.HiTy) (w : H_in.ShrWit) (u : LLBCVal) (p : MrPlace)
    (hS : S.get? (L ℓ) = some (.hi H_in a_hi w u))
    (hal : p.aligned = true) (hrel : bridge.rel inner H_in hres a_in a_hi)
    (hloan : loanTy? (L ℓ) = some H_in.semInterp.resolvedTy.ty) :
    ((L ℓ) ↦addr p) -∗
    PlaceInboundsFor H_in p -∗
    ShrPinBindable env ctx bridge S L loanTy? γt ℓ inner a_in (.Ptr p.ptr)
      (.Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee)) := by
  unfold ShrPinBindable
  iintro #Haddr0 #Hinb %q Htok
  rw [hS]; dsimp only [ShrLoanPinEntry.tokOf]
  icases hiLoanShrTok_addr_agree H_in γt q (L ℓ) p a_hi w u $$ Haddr0 Htok with ⟨#Ha, Hshr⟩
  let b : ShrPlaceBind T GF Eff pc :=
    { innerTy := inner, H_in := H_in, place := p, loan := L ℓ, q := q, a_hi := a_hi, w := w, u := u }
  iexists b, H_in, hres, rfl
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hal, hrel, hloan⟩
  isplitr; · iexact Haddr0
  isplitl [Hshr]; · iexact Hshr
  isplitr; · iexact Hinb
  iintro ⟨#Haddr1, Hshr1⟩
  iapply hiLoanShrTok_of_shrHiPlace H_in γt q (L ℓ) p a_hi w u $$ Haddr1 Hshr1

/-- Positional correspondence tying extracted `Σ τ, ctx.carrier τ` slots to `m_out.getTyped?`
    on expected `BackSlotKey × SymTy` pairs. -/
def CallArgsSlotMatchesMap {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (m_out : SlotValMap ctx) :
    List (BackSlotKey × SymTy) → List (Σ t : SymTy, ctx.carrier t) → Prop
  | [], [] => True
  | (k, τ) :: ks, ⟨τ', a⟩ :: ps =>
    τ' = τ ∧ m_out.getTyped? k τ' = some a ∧ CallArgsSlotMatchesMap ctx m_out ks ps
  | _, _ => False

theorem CallArgsSlotMatchesMap.append {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {m_out : SlotValMap ctx} :
    ∀ {ks₁ ks₂ : List (BackSlotKey × SymTy)} {ps₁ ps₂ : List (Σ t : SymTy, ctx.carrier t)},
      CallArgsSlotMatchesMap ctx m_out ks₁ ps₁ →
      CallArgsSlotMatchesMap ctx m_out ks₂ ps₂ →
      CallArgsSlotMatchesMap ctx m_out (ks₁ ++ ks₂) (ps₁ ++ ps₂)
  | [], _, [], _, _, h2 => h2
  | [], _, _ :: _, _, h1, _ | _ :: _, _, [], _, h1, _ => False.elim h1
  | (_k, _τ) :: _ks₁, _ks₂, ⟨_τ', _a⟩ :: _ps₁, _ps₂, h1, h2 =>
    ⟨h1.1, h1.2.1, CallArgsSlotMatchesMap.append h1.2.2 h2⟩

theorem CallArgsSlotMatchesMap.take_drop {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {m_out : SlotValMap ctx} :
    ∀ {ks₁ ks₂ : List (BackSlotKey × SymTy)} {ps : List (Σ t : SymTy, ctx.carrier t)},
      CallArgsSlotMatchesMap ctx m_out (ks₁ ++ ks₂) ps →
      CallArgsSlotMatchesMap ctx m_out ks₁ (ps.take ks₁.length) ∧
      CallArgsSlotMatchesMap ctx m_out ks₂ (ps.drop ks₁.length)
  | [], _, ps, h => ⟨trivial, h⟩
  | (k, τ) :: ks₁, ks₂, [], h => False.elim h
  | (k, τ) :: ks₁, ks₂, ⟨τ', a⟩ :: ps, h => by
    have ⟨ht, hd⟩ := CallArgsSlotMatchesMap.take_drop (ks₁ := ks₁) (ks₂ := ks₂) h.2.2
    exact ⟨⟨h.1, h.2.1, ht⟩, hd⟩

mutual
  /-- Collect all root loan IDs occurring in `.borrowShr ℓ _` leaves of `v_ret`, in DFS order. -/
  def callRetShrLoans : SymVal → List LLBC.Loan
    | .borrowShr ℓ _ => [ℓ]
    | .box v | .borrowMut _ v | .loanShr _ v => callRetShrLoans v
    | .tuple vs | .variant _ _ _ vs | .array _ vs | .slice _ vs => callRetShrLoansList vs
    | _ => []

  def callRetShrLoansList : List SymVal → List LLBC.Loan
    | [] => []
    | v :: vs => callRetShrLoans v ++ callRetShrLoansList vs
end

theorem mem_callRetShrLoans_containsLoan {ℓ : LLBC.Loan} :
    ∀ {v : SymVal}, ℓ ∈ callRetShrLoans v → v.containsLoan ℓ = true
  | .borrowShr _ _, h => by
    simp only [callRetShrLoans, List.mem_singleton] at h; subst h; simp [SymVal.containsLoan]
  | .box _, h => by
    simp only [callRetShrLoans] at h; simpa [SymVal.containsLoan] using mem_callRetShrLoans_containsLoan h
  | .borrowMut _ _, h | .loanShr _ _, h => by
    simp only [callRetShrLoans] at h; simp [SymVal.containsLoan, mem_callRetShrLoans_containsLoan h]
  | .tuple vs, h | .variant _ _ _ vs, h | .array _ vs, h | .slice _ vs, h => by
    simp only [callRetShrLoans] at h
    have hmem : ∃ v ∈ vs, ℓ ∈ callRetShrLoans v := by
      suffices haux : ∀ (us : List SymVal), ℓ ∈ callRetShrLoansList us → ∃ v ∈ us, ℓ ∈ callRetShrLoans v from
        haux vs h
      intro us; induction us with
      | nil => intro hu; simp [callRetShrLoansList] at hu
      | cons v vs ih =>
        intro hu
        simp only [callRetShrLoansList, List.mem_append] at hu
        rcases hu with hv | hvs
        · exact ⟨v, .head _, hv⟩
        · obtain ⟨u, hu', hlu⟩ := ih hvs; exact ⟨u, .tail _ hu', hlu⟩
    obtain ⟨v, hv, hlv⟩ := hmem
    simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨v, hv, mem_callRetShrLoans_containsLoan hlv⟩
  | .bool _, h | .int _ _, h | .char _, h | .fnDef _, h | .boxDerefPtr _ _, h
  | .bot _, h | .loanMut _ _, h | .borrowRes _ _, h | .borrowFake _, h
  | .sym _ _, h | .symB _ _, h | .ignored _, h => by
    simp [callRetShrLoans] at h

mutual
  /-- Collect all `.borrowShr ℓ _` loan IDs occurring under `.ref .erased _ .Shared` in `(τ, v)`. -/
  def erasedShrBorrowLoans : SymTy → SymVal → List LLBC.Loan
    | .ref .erased _ .Shared, .borrowShr ℓ _ => [ℓ]
    | .pattern base _, v => erasedShrBorrowLoans base v
    | .box base, .box v => erasedShrBorrowLoans base v
    | .tuple τs, .tuple vs => erasedShrBorrowLoansList τs vs
    | _, _ => []

  def erasedShrBorrowLoansList : List SymTy → List SymVal → List LLBC.Loan
    | t :: ts, v :: vs => erasedShrBorrowLoans t v ++ erasedShrBorrowLoansList ts vs
    | _, _ => []
end

theorem erasedShrBorrowLoansList_eq_flatMap_zip :
    ∀ (τs : List SymTy) (vs : List SymVal),
      erasedShrBorrowLoansList τs vs = (τs.zip vs).flatMap fun p => erasedShrBorrowLoans p.1 p.2
  | [], _ | _ :: _, [] => by simp [erasedShrBorrowLoansList]
  | t :: ts, v :: vs => by
    simp [erasedShrBorrowLoansList, erasedShrBorrowLoansList_eq_flatMap_zip ts vs]

mutual
  /-- Collect all `(ℓ, inner)` mutable-borrow argument pairs from `(τ, v)`. -/
  def callArgMutLoans : SymTy → SymVal → List (LLBC.Loan × SymTy)
    | .ref _ inner .Mut, .borrowMut ℓ _ => [(ℓ, inner)]
    | .pattern base _, v => callArgMutLoans base v
    | .box base, .box v => callArgMutLoans base v
    | .tuple τs, .tuple vs => callArgMutLoansList τs vs
    | _, _ => []

  def callArgMutLoansList : List SymTy → List SymVal → List (LLBC.Loan × SymTy)
    | t :: ts, v :: vs => callArgMutLoans t v ++ callArgMutLoansList ts vs
    | _, _ => []
end

theorem callArgMutLoansList_eq_flatMap_zip :
    ∀ (τs : List SymTy) (vs : List SymVal),
      callArgMutLoansList τs vs = (τs.zip vs).flatMap fun p => callArgMutLoans p.1 p.2
  | [], _ | _ :: _, [] => by simp [callArgMutLoansList]
  | t :: ts, v :: vs => by
    simp [callArgMutLoansList, callArgMutLoansList_eq_flatMap_zip ts vs]

/-- Pure shared-borrow `Rat` fraction sum over a list of evaluated call operands. -/
def callArgListShrFracSum (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (getF : Nat → BorShrFracMap) : Nat → List SymVal → LLBC.Loan → Rat
  | _, [], _ => 0
  | k, v :: vs, ℓ_p =>
    valShrFracSum ownsSnap L (getF k) ℓ_p v + callArgListShrFracSum ownsSnap L getF (k + 1) vs ℓ_p

theorem valShrFracSumList_eq_callArgListShrFracSum (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (F : BorShrFracMap) (ℓ_p : LLBC.Loan) :
    ∀ (k : Nat) (vs : List SymVal),
      valShrFracSumList ownsSnap L F ℓ_p k vs =
        callArgListShrFracSum ownsSnap L (fun i => F.atIdx i) k vs ℓ_p
  | k, [] => by simp [valShrFracSumList.eq_def, callArgListShrFracSum]
  | k, v :: vs => by
    rw [valShrFracSumList.eq_def]; dsimp only
    rw [callArgListShrFracSum,
      valShrFracSumList_eq_callArgListShrFracSum ownsSnap L F ℓ_p (k + 1) vs]

theorem call_symValContainsSymTy_containsSym {σ : SymId} {τ : SymTy} :
    ∀ {v : SymVal}, SymValContainsSymTy σ τ v → v.containsSym σ = true
  | _, .sym => by simp [SymVal.containsSym]
  | _, .box h | _, .borrowMut h | _, .loanShr h =>
    by simpa [SymVal.containsSym] using call_symValContainsSymTy_containsSym h
  | _, .tuple hm h | _, .variant hm h | _, .array hm h | _, .slice hm h => by
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, call_symValContainsSymTy_containsSym h⟩

theorem call_symValContainsSymBTy_containsSym {σ : SymId} {τ : SymTy} :
    ∀ {v : SymVal}, SymValContainsSymBTy σ τ v → v.containsSym σ = true
  | _, .symB => by simp [SymVal.containsSym]
  | _, .box h | _, .borrowMut h | _, .loanShr h =>
    by simpa [SymVal.containsSym] using call_symValContainsSymBTy_containsSym h
  | _, .tuple hm h | _, .variant hm h | _, .array hm h | _, .slice hm h => by
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, call_symValContainsSymBTy_containsSym h⟩

theorem call_symValContainsSymTy_containsPlainSym {σ : SymId} {τ : SymTy} :
    ∀ {v : SymVal}, SymValContainsSymTy σ τ v → v.containsPlainSym σ = true
  | _, .sym => by simp [SymVal.containsPlainSym]
  | _, .box h | _, .borrowMut h | _, .loanShr h =>
    by simpa [SymVal.containsPlainSym] using call_symValContainsSymTy_containsPlainSym h
  | _, .tuple hm h | _, .variant hm h | _, .array hm h | _, .slice hm h => by
    simp only [SymVal.containsPlainSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, call_symValContainsSymTy_containsPlainSym h⟩

theorem call_containsPlainSym_iff_exists_symValContainsSymTy {σ : SymId} :
    ∀ {v : SymVal}, v.containsPlainSym σ = true → ∃ τ, SymValContainsSymTy σ τ v := by
  intro v; induction v using SymVal.ind with
  | sym _ τ =>
    intro h; simp only [SymVal.containsPlainSym, beq_iff_eq] at h; subst h; exact ⟨τ, .sym⟩
  | box _ ih =>
    intro h; obtain ⟨τ, h'⟩ := ih (by simpa [SymVal.containsPlainSym] using h); exact ⟨τ, .box h'⟩
  | borrowMut _ _ ih =>
    intro h; obtain ⟨τ, h'⟩ := ih (by simpa [SymVal.containsPlainSym] using h); exact ⟨τ, .borrowMut h'⟩
  | loanShr _ _ ih =>
    intro h; obtain ⟨τ, h'⟩ := ih (by simpa [SymVal.containsPlainSym] using h); exact ⟨τ, .loanShr h'⟩
  | tuple fs ih =>
    intro h
    simp only [SymVal.containsPlainSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩; obtain ⟨τ, h'⟩ := ih f hf hcf; exact ⟨τ, .tuple hf h'⟩
  | variant _ _ _ fs ih =>
    intro h
    simp only [SymVal.containsPlainSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩; obtain ⟨τ, h'⟩ := ih f hf hcf; exact ⟨τ, .variant hf h'⟩
  | array _ fs ih =>
    intro h
    simp only [SymVal.containsPlainSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩; obtain ⟨τ, h'⟩ := ih f hf hcf; exact ⟨τ, .array hf h'⟩
  | slice _ fs ih =>
    intro h
    simp only [SymVal.containsPlainSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩; obtain ⟨τ, h'⟩ := ih f hf hcf; exact ⟨τ, .slice hf h'⟩
  | _ => intro h; simp [SymVal.containsPlainSym] at h

theorem call_containsPlainSym_of_hasNoSymB {σ : SymId} :
    ∀ {v : SymVal}, v.hasNoSymB = true → v.containsSym σ = true → v.containsPlainSym σ = true
  | .sym _ _, _, h => by simpa [SymVal.containsSym, SymVal.containsPlainSym] using h
  | .symB _ _, hno, _ => by simp [SymVal.hasNoSymB] at hno
  | .box _, hno, h | .borrowMut _ _, hno, h | .loanShr _ _, hno, h => by
    simpa [SymVal.containsPlainSym] using
      call_containsPlainSym_of_hasNoSymB (by simpa [SymVal.hasNoSymB] using hno)
        (by simpa [SymVal.containsSym] using h)
  | .tuple fs, hno, h | .variant _ _ _ fs, hno, h | .array _ fs, hno, h | .slice _ fs, hno, h => by
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hno
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    have hfno : f.hasNoSymB = true := by
      cases hb : f.hasNoSymB
      · have := hno ⟨f, hf⟩ (List.mem_attach _ _); simp [hb] at this
      · rfl
    simp only [SymVal.containsPlainSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨f, hf, call_containsPlainSym_of_hasNoSymB hfno hcf⟩
  | .bool _, _, h | .int _ _, _, h | .char _, _, h | .fnDef _, _, h | .boxDerefPtr _ _, _, h
  | .bot _, _, h | .loanMut _ _, _, h | .borrowShr _ _, _, h | .borrowRes _ _, _, h
  | .borrowFake _, _, h | .ignored _, _, h => by
    simp [SymVal.containsSym] at h

theorem call_inner_containsPlainSym_iff_exists {σ : SymId} :
    ∀ {s : SymBInnerSnap}, s.containsPlainSym σ = true ↔ ∃ τ₀, s.ContainsPlainSymTy σ τ₀ := by
  intro s; induction s using SymBInnerSnap.ind with
  | none =>
    rw [SymBInnerSnap.containsPlainSym.eq_def]
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro τ₀; rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy.eq_def]; exact not_false
  | shr v_in _ sub hns _ _ ih =>
    rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true]
    constructor
    · rintro (hv | hs)
      · obtain ⟨τ₀, hτ⟩ := call_containsPlainSym_iff_exists_symValContainsSymTy
          (call_containsPlainSym_of_hasNoSymB hns hv)
        refine ⟨τ₀, ?_⟩
        rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy.eq_def]; exact Or.inl hτ
      · obtain ⟨τ₀, hτ⟩ := ih.mp hs
        refine ⟨τ₀, ?_⟩
        rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy.eq_def]; exact Or.inr hτ
    · rintro ⟨τ₀, hτ⟩
      have h1 := SymBInnerSnap.containsPlainSym_of_ContainsPlainSymTy hτ
      rw [SymBInnerSnap.containsPlainSym.eq_def, Bool.or_eq_true] at h1
      exact h1
  | fields fs ih =>
    rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_true]
    constructor
    · rintro ⟨⟨f, hf⟩, _, hcf⟩
      obtain ⟨τ₀, hτ⟩ := (ih f hf).mp hcf
      refine ⟨τ₀, ?_⟩
      rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy.eq_def]; exact ⟨f, hf, hτ⟩
    · rintro ⟨τ₀, hτ⟩
      rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy.eq_def] at hτ
      rcases hτ with ⟨f, hf, hτ'⟩
      exact ⟨⟨f, hf⟩, List.mem_attach _ _, (ih f hf).mpr ⟨τ₀, hτ'⟩⟩

mutual
  theorem call_evalSymVal_congr_vals_all {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hstat : ∀ ℓ ty, Γ₁.stat ℓ ty = Γ₂.stat ℓ ty) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        (∀ σ, v.containsSym σ = true → ∀ τ', Γ₁ σ τ' = Γ₂ σ τ') →
        (∀ (t : SymReadTarget) (ℓ_s : LLBC.Loan) (snap : SymVal) σ,
          t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ_s snap) →
          snap.containsSym σ = true → ∀ τ', Γ₁ σ τ' = Γ₂ σ τ') →
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ₁ v τ a →
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ₂ v τ a
    | _, _, _, _, _, .bool b => .bool b
    | _, _, _, _, _, .uint u n u' hu => .uint u n u' hu
    | _, _, _, _, _, .sint i n i' hi => .sint i n i' hi
    | _, _, _, _, _, .char c => .char c
    | _, _, _, _, _, .fnDef hfp heq => .fnDef hfp heq
    | _, _, _, _, _, .boxDerefPtr heqTy heq => .boxDerefPtr heqTy heq
    | _, _, _, hΓ, _, .sym hget heqTy heq =>
      .sym (by rw [← hΓ _ (by simp [SymVal.containsSym]) _]; exact hget) heqTy heq
    | _, _, _, hΓ, _, .symB hget heqTy heq =>
      .symB (by rw [← hΓ _ (by simp [SymVal.containsSym]) _]; exact hget) heqTy heq
    | _, _, _, hΓ, _, .symSliceAsArray hget heq hc =>
      .symSliceAsArray (by rw [← hΓ _ (by simp [SymVal.containsSym]) _]; exact hget) heq hc
    | _, _, _, hΓ, _, .symBSliceAsArray hget heq hc =>
      .symBSliceAsArray (by rw [← hΓ _ (by simp [SymVal.containsSym]) _]; exact hget) heq hc
    | _, _, _, hΓ, hsn, .box hi =>
      .box (call_evalSymVal_congr_vals_all hstat (fun σ hs => hΓ σ (by simpa [SymVal.containsSym] using hs)) hsn hi)
    | _, _, _, hΓ, hsn, .borrowMut hi =>
      .borrowMut (call_evalSymVal_congr_vals_all hstat (fun σ hs => hΓ σ (by simpa [SymVal.containsSym] using hs)) hsn hi)
    | _, _, _, _, hsn, .borrowShrLocal hfind ht hread hsnap =>
      .borrowShrLocal hfind ht hread (call_evalSymVal_congr_vals_all hstat (fun σ hs => hsn _ _ _ σ ht hread hs) hsn hsnap)
    | _, _, _, _, hsn, .borrowRes hfind ht hread hsnap =>
      .borrowRes hfind ht hread (call_evalSymVal_congr_vals_all hstat (fun σ hs => hsn _ _ _ σ ht hread hs) hsn hsnap)
    | _, _, _, _, _, .borrowShrStatic hsglob hloan heqTy heq => .borrowShrStatic hsglob hloan heqTy heq
    | _, _, _, _, _, .borrowShrDynStatic hst hn hget heqTy heq =>
      .borrowShrDynStatic hst hn (by rw [← hstat]; exact hget) heqTy heq
    | _, _, _, hΓ, hsn, .loanShr hsnap =>
      .loanShr (call_evalSymVal_congr_vals_all hstat (fun σ hs => hΓ σ (by simpa [SymVal.containsSym] using hs)) hsn hsnap)
    | _, _, _, hΓ, hsn, .array heqTy hlen helems =>
      .array heqTy hlen (call_evalSymValList_congr_vals_all hstat (fun e he σ hs =>
        hΓ σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩)) hsn helems)
    | _, _, _, hΓ, hsn, .slice heqTy helems =>
      .slice heqTy (call_evalSymValList_congr_vals_all hstat (fun e he σ hs =>
        hΓ σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩)) hsn helems)
    | _, _, _, hΓ, hsn, .arrayAsSlice heqTy helems =>
      .arrayAsSlice heqTy (call_evalSymValList_congr_vals_all hstat (fun e he σ hs =>
        hΓ σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩)) hsn helems)
    | _, _, _, hΓ, hsn, .sliceAsArray heqTy hlen helems =>
      .sliceAsArray heqTy hlen (call_evalSymValList_congr_vals_all hstat (fun e he σ hs =>
        hΓ σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩)) hsn helems)
    | _, _, _, hΓ, hsn, .tuple htup heq ha =>
      .tuple (call_evalSymValTuple_congr_vals_all hstat (fun e he σ hs =>
        hΓ σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩)) hsn htup) heq ha
    | _, _, _, hΓ, hsn, .pattern hbase heq =>
      .pattern (call_evalSymVal_congr_vals_all hstat hΓ hsn hbase) heq
    | _, _, _, hΓ, hsn, .structAdt hf htup hp =>
      .structAdt hf (call_evalSymValTuple_congr_vals_all hstat (fun e he σ hs =>
        hΓ σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩)) hsn htup) hp
    | _, _, _, hΓ, hsn, .enumAdt hf htup hp =>
      .enumAdt hf (call_evalSymValTuple_congr_vals_all hstat (fun e he σ hs =>
        hΓ σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨e, he, hs⟩)) hsn htup) hp

  private theorem call_evalSymValList_congr_vals_all {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hstat : ∀ ℓ ty, Γ₁.stat ℓ ty = Γ₂.stat ℓ ty) :
      ∀ {vs : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        (∀ v ∈ vs, ∀ σ, v.containsSym σ = true → ∀ τ', Γ₁ σ τ' = Γ₂ σ τ') →
        (∀ (t : SymReadTarget) (ℓ_s : LLBC.Loan) (snap : SymVal) σ,
          t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ_s snap) →
          snap.containsSym σ = true → ∀ τ', Γ₁ σ τ' = Γ₂ σ τ') →
        EvalSymValList krate opaqueAdts ctx sglob Ω Γ₁ vs elemTy as' →
        EvalSymValList krate opaqueAdts ctx sglob Ω Γ₂ vs elemTy as'
    | _, _, _, _, _, .nil elemTy => .nil elemTy
    | _, _, _, hΓ, hsn, .cons hhd htl =>
      .cons (call_evalSymVal_congr_vals_all hstat (hΓ _ (.head _)) hsn hhd)
        (call_evalSymValList_congr_vals_all hstat (fun u hu => hΓ u (.tail _ hu)) hsn htl)

  private theorem call_evalSymValTuple_congr_vals_all {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
      (hstat : ∀ ℓ ty, Γ₁.stat ℓ ty = Γ₂.stat ℓ ty) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        (∀ v ∈ vs, ∀ σ, v.containsSym σ = true → ∀ τ', Γ₁ σ τ' = Γ₂ σ τ') →
        (∀ (t : SymReadTarget) (ℓ_s : LLBC.Loan) (snap : SymVal) σ,
          t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ_s snap) →
          snap.containsSym σ = true → ∀ τ', Γ₁ σ τ' = Γ₂ σ τ') →
        EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ₁ vs τs tup →
        EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ₂ vs τs tup
    | _, _, _, _, _, .nil => .nil
    | _, _, _, hΓ, hsn, .single ha => .single (call_evalSymVal_congr_vals_all hstat (hΓ _ (.head _)) hsn ha)
    | _, _, _, hΓ, hsn, .cons hhd htl =>
      .cons (call_evalSymVal_congr_vals_all hstat (hΓ _ (.head _)) hsn hhd)
        (call_evalSymValTuple_congr_vals_all hstat (fun u hu => hΓ u (.tail _ hu)) hsn htl)
end

/-- Phase-2 un-ledgered core of `CharonStateWit` used during in-transit Stages 3–6 of
    `SymEval.call` while caller argument shared fractions reside in `CallArgValListRes` / `OwnCallArgs`. -/
structure CharonStateWitCore {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (Ω : SymState) (env_exec : SymExecEnv sc.ctx) : Type 2 where
  L             : LLBC.Loan → LLBC.Loan
  Γ             : SymValTypedEnv T GF Eff pc
  Γ_symB        : SymBValEnv
  vals_symB     : SymValEnv sc.ctx := env_exec.vals
  S             : ShrLoanPin T GF Eff pc
  anonTy?       : LLBC.Unnamed → Option SymTy
  anonApp?      : LLBC.Unnamed → Option TyApp := fun _ => none
  F_loc         : LocalId → BorShrFracMap
  F_anon        : LLBC.Unnamed → BorShrFracMap
  F_abs         : AbsId → List AbsEntryFrac
  complSyms     : List SymId
  llbcLoc       : LocalId → LLBCVal
  llbcAnon      : LLBC.Unnamed → LLBCVal
  slotRes       : SlotResMap sc.ctx GF
  U             : LLBC.Loan → Option Nat := fun _ => none
  ectx          : EdgeResCtx sc.ctx GF
  edges         : List (HandoffEdge sc.ctx GF)
  shrReqs       : AbsId → List (LLBC.Loan × Qp) := fun _ => []
  shrReqsNil    : ∀ aid, shrReqs aid = [] := by
    intro aid; try rfl
    try simp +zetaDelta [*]
  loanTy?       : LLBC.Loan → Option _root_.MiniRust.Ty
  ledSnaps      : List SymVal
  callShrBag    : CallShrWandsBag T GF Eff pc S L γt := CallShrWandsBag.empty S L γt
  callShrBagRetPinned :
    ∀ w ∈ callShrBag.wands, ∀ p ∈ w.retCollected, (S.get? (L p.1)).isSome = true := by
    intro _ h; simp +zetaDelta [CallShrWandsBag.empty] at h
  callShrBagParkedPinned :
    ∀ w ∈ callShrBag.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true := by
    intro _ h; simp +zetaDelta [CallShrWandsBag.empty] at h
  callShrSubpinsPinned :
    ∀ s ∈ callShrBag.subpins,
      (∀ ℓ, s.e_half.valSym.containsBorrowShrRes ℓ = true → (S.get? (L ℓ)).isSome = true) ∧
      (∀ ℓ, (s.e_half.inner.containsLoanShr ℓ = true ∨ s.e_half.inner.containsBorrowShrRes ℓ = true) →
        (S.get? (L ℓ)).isSome = true) := by
    intro _ h; simp +zetaDelta [CallShrWandsBag.empty] at h
  statRes       : StaticShrLoanReserve T GF Eff pc sc.sglob S L γt (Ω.crateStaticView sc.sglobSig)
  dynStatRes    : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig S L γt env_exec.vals Ω
  extShrRetired : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc) := []
  localShrSide  : LocalShrSidecar T GF Eff pc sc.env γt := LocalShrSidecar.empty sc.env γt
  absShrSide    : AbsShrSidecar T GF Eff pc sc.env γt := AbsShrSidecar.empty sc.env γt
  placePin      : BackSlotKey → List MrPlace := fun _ => []
  slotResWit    : Option (CharonSlotResWit sc.env sc.ctx sc.bridge L γt slotRes) := none
  Γ_symB_free   : SymBValEnv := Γ_symB
  F_abs_free    : AbsId → List AbsEntryFrac := F_abs
  extShrLoans   : Std.ExtTreeMap LLBC.Loan SymTy compare := ∅
  extShrLoansSub : ∀ ℓ ty, extShrLoans[ℓ]? = some ty → ℓ ∈ sc.ext.shrLoans := by
    intro _ _ h; simp +zetaDelta at h

attribute [simp] CharonStateWitCore.shrReqsNil

def CharonStateWit.toCore {sc : CharonStateCtx T GF Eff pc krate fd}
    {γt : LLBCThreadId} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec) : CharonStateWitCore sc γt Ω env_exec :=
  { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB,
    S := wit.S, anonTy? := wit.anonTy?, anonApp? := wit.anonApp?,
    F_loc := wit.F_loc, F_anon := wit.F_anon, F_abs := wit.F_abs, complSyms := wit.complSyms,
    llbcLoc := wit.llbcLoc, llbcAnon := wit.llbcAnon, slotRes := wit.slotRes, U := wit.U,
    ectx := wit.ectx, edges := wit.edges, shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil,
    loanTy? := wit.loanTy?, ledSnaps := wit.ledger.entries.map (·.snap),
    callShrBag := wit.callShrBag,
    callShrBagRetPinned := wit.callShrBagRetPinned,
    callShrBagParkedPinned := wit.callShrBagParkedPinned,
    callShrSubpinsPinned := wit.callShrSubpinsPinned,
    statRes := wit.statRes, dynStatRes := wit.dynStatRes, extShrRetired := wit.extShrRetired,
    localShrSide := wit.localShrSide, absShrSide := wit.absShrSide, placePin := wit.placePin,
    slotResWit := wit.slotResWit,
    Γ_symB_free := wit.Γ_symB_free, F_abs_free := wit.F_abs_free,
    extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }

noncomputable def CharonStateCoreBody {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wc : CharonStateWitCore sc γt Ω env_exec) : IProp GF :=
  iprop(
    ⌜SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wc.Γ wc.Γ_symB wc.S wc.L env_exec wc.vals_symB wc.extShrLoans⌝ ∗
    ⌜ExtRootLoanMapInj sc.ext Ω sc.sglob wc.L⌝ ∗
    ⌜CharonWireCoherent Ω env_exec.innerOrigin wc.ectx ∧
      AllShrRefLoansPinned Ω wc.Γ_symB wc.S wc.L wc.ledSnaps wc.complSyms ∧
      UnsizeReadyInv sc.ctx wc.slotRes wc.L wc.U Ω ∧
      SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wc.Γ wc.Γ_symB wc.vals_symB env_exec ∧
      CallShrWandsBag.symBFreeCoherent wc.Γ_symB wc.Γ_symB_free wc.callShrBag ∧
      CallShrWandsBag.fAbsFreeCoherent Ω wc.F_abs wc.F_abs_free wc.callShrBag⌝ ∗
    sc.sglob.inv ∗
    OwnLocalSlots sc.env wc.L wc.Γ wc.Γ_symB wc.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount wc.F_loc sc.dropRoot? wc.llbcLoc Ω ∗
    OwnAnonSlots sc.env wc.L wc.Γ wc.Γ_symB wc.S γt
      wc.anonTy? wc.F_anon wc.llbcAnon Ω ∗
    OwnAnonPolyVals sc.env γt wc.anonTy? wc.anonApp? wc.llbcAnon Ω ∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wc.L γt wc.slotRes wc.U
      sc.opaqueAdts sc.sglobSig wc.anonTy? wc.placePin Ω env_exec wc.anonApp? wc.llbcAnon ∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? wc.llbcLoc wc.llbcAnon Ω ∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wc.L wc.Γ wc.Γ_symB wc.S γt
      wc.slotRes wc.U wc.ectx wc.edges wc.F_abs Ω env_exec ∗
    InterpAbsShrDagEager sc.env wc.L wc.Γ wc.Γ_symB_free wc.S γt wc.shrReqs wc.F_abs_free Ω ∗
    wc.callShrBag.inv ∗
    wc.statRes.inv ∗
    wc.dynStatRes.inv ∗
    ComplSymsTokBag sc.env.krate wc.L wc.Γ_symB wc.S γt wc.complSyms ∗
    LoanPlaceBounds T wc.loanTy? ∗
    CharonExtRetInv wc.callShrBag.relays wc.extShrRetired wc.ectx)

theorem CharonStateInterpBody_split_ledgers
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊣⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω ∧ (∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true) ∧
       wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins) ∧
       wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (some wit.callShrBag.addrPins)⌝ ∗
      CharonStateCoreBody (sc := sc) γt γf fr Ω env_exec wit.toCore ∗
      wit.ledger.inv ∗ wit.absLedger.inv := by
  unfold CharonStateInterpBody CharonStateCoreBody CharonStateWit.toCore; dsimp only
  isplit
  · iintro ⟨%hwf, %hcoh, %hinj, %⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩, #Hs, Hloc, Han, Hpoly, HanM, #Hbdp, Hdag, Hshr, Hbag, Hled, Habs, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    isplitr; · ipureintro; exact ⟨hwf, h5, h6, h7⟩
    isplitr [Hled Habs]
    · isplitr; · ipureintro; exact hcoh
      isplitr; · ipureintro; exact hinj
      isplitr; · ipureintro; exact ⟨h1, h2, h3, h4, h8, h9⟩
      iframe Hs Hloc Han Hpoly HanM Hbdp Hdag Hshr Hbag Hstat Hdyn Hcomp Hlb Hret
    · iframe Hled Habs
  · iintro ⟨%⟨hwf, h5, h6, h7⟩, ⟨%hcoh, %hinj, %⟨h1, h2, h3, h4, h8, h9⟩, #Hs, Hloc, Han, Hpoly, HanM, #Hbdp, Hdag, Hshr, Hbag, Hstat, Hdyn, Hcomp, Hlb, Hret⟩, Hled, Habs⟩
    isplitr; · ipureintro; exact hwf
    isplitr; · ipureintro; exact hcoh
    isplitr; · ipureintro; exact hinj
    isplitr; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, trivial⟩
    iframe Hs Hloc Han Hpoly HanM Hbdp Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret

theorem CharonStateInterpBody_join_ledgers
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wc : CharonStateWitCore sc γt Ω env_exec)
    (ledger : LocalShrLoanLedger T GF Eff pc sc.env wc.L wc.Γ wc.Γ_symB wc.S γt Ω
      wc.F_loc wc.F_anon wc.F_abs wc.complSyms)
    (absLedger : AbsShrLoanLedger T GF Eff pc sc.env wc.L wc.Γ_symB wc.S γt Ω
      wc.F_loc wc.F_anon wc.F_abs wc.shrReqs wc.complSyms wc.callShrBag.cancelledFracSym)
    (hsn : ledger.entries.map (·.snap) = wc.ledSnaps)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hqret : ∀ e ∈ ledger.entries, e.q_ret.isSome = true)
    (hlocSide : wc.localShrSide.Covers ledger (some wc.callShrBag.addrPins))
    (habsSide : wc.absShrSide.Covers (absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (some wc.callShrBag.addrPins)) :
    let wit : CharonStateWit sc γt Ω env_exec :=
      { L := wc.L, Γ := wc.Γ, Γ_symB := wc.Γ_symB, vals_symB := wc.vals_symB,
        S := wc.S, anonTy? := wc.anonTy?, anonApp? := wc.anonApp?,
        F_loc := wc.F_loc, F_anon := wc.F_anon, F_abs := wc.F_abs, complSyms := wc.complSyms,
        llbcLoc := wc.llbcLoc, llbcAnon := wc.llbcAnon, slotRes := wc.slotRes, U := wc.U,
        ectx := wc.ectx, edges := wc.edges, shrReqs := wc.shrReqs,
        loanTy? := wc.loanTy?, ledger := ledger,
        callShrBag := wc.callShrBag, callShrBagRetPinned := wc.callShrBagRetPinned,
        callShrBagParkedPinned := wc.callShrBagParkedPinned, callShrSubpinsPinned := wc.callShrSubpinsPinned,
        absLedger := absLedger, statRes := wc.statRes, dynStatRes := wc.dynStatRes,
        extShrRetired := wc.extShrRetired, localShrSide := wc.localShrSide, absShrSide := wc.absShrSide,
        placePin := wc.placePin, slotResWit := wc.slotResWit,
        Γ_symB_free := wc.Γ_symB_free, F_abs_free := wc.F_abs_free,
        extShrLoans := wc.extShrLoans, extShrLoansSub := wc.extShrLoansSub }
    CharonStateCoreBody (sc := sc) γt γf fr Ω env_exec wc -∗
    ledger.inv -∗ absLedger.inv -∗
    CharonStateInterpBody sc γt γf fr Ω env_exec wit := by
  intro wit
  unfold CharonStateCoreBody CharonStateInterpBody
  iintro ⟨%hcoh, %hinj, %⟨h1, h2, h3, h4, h8, h9⟩, #Hs, Hloc, Han, Hpoly, HanM, #Hbdp, Hdag, Hshr, Hbag, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩ Hled Habs
  rw [← hsn] at h2
  isplitr; · ipureintro; exact hwf
  isplitr; · ipureintro; exact hcoh
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact ⟨h1, h2, h3, h4, hqret, hlocSide, habsSide, h8, h9, trivial⟩
  iframe Hs Hloc Han Hpoly HanM Hbdp Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret

/-- `TyApp`-generalized `OwnValPlace` pairing `OwnValLoanFrac` with `(evalTyAppPreds κ destApp).ownPlace`
    so sub-place destination writes (`OwnLocalHole_focus_acc`) and polymorphic `TyApp.ofPoly`
    slots share a single representation. -/
noncomputable def OwnValAppPlace {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap)
    (p : MrPlace) (v_sym : SymVal) (τ : SymTy) (destApp : TyApp) (v_llbc : LLBCVal) : IProp GF :=
  iprop(OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ∗
    (evalTyAppPreds env.hκ.toInstCtx destApp).ownPlace γt p v_llbc)

/-- Constrained `TyApp` compatibility and alignment guard for Stage-6/7b return-place storage
    (`SymTyAppCompat` + `p_dest.aligned = true` + non-vacuous `TyApp.resolve? = .ok rty`). -/
def CallRetAppCompat {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (τ : SymTy) (ty_ret : _root_.MiniRust.Ty)
    (p_dest : MrPlace) (destApp : TyApp) : Prop :=
  SymTyAppCompat env τ destApp ∧
  p_dest.aligned = true ∧
  ∃ rty : ResolvedTy,
    TyApp.resolve? T pc env.hκ.toInstCtx destApp false 64 = .ok rty ∧
    rty.ty = ty_ret ∧
    ty_ret.Wf T pc.env.prog

theorem SymTyAppCompat_of_pattern {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {base : SymTy} {pat : TypePattern} {t : TyApp}
    (h : SymTyAppCompat env (.pattern base pat) t) :
    SymTyAppCompat env base t := by
  generalize hτ : SymTy.pattern base pat = τ at h
  induction h with
  | typeVar hres hrl htrs hgp hget ha hsz _ ih =>
    exact .typeVar hres hrl htrs hgp hget ha hsz (ih hτ)
  | adtAlias hres hrl htrs hgp hf hk hrc hres_i hown hna hshr _ ih =>
    exact .adtAlias hres hrl htrs hgp hf hk hrc hres_i hown hna hshr (ih hτ)
  | patternPoly hres hrl htrs hgp hres_b hty hown hna hshr _ ih =>
    exact .patternPoly hres hrl htrs hgp hres_b hty hown hna hshr (ih hτ)
  | patternSym _ hbase _ =>
    injection hτ with hb _; subst hb; exact hbase
  | hiResolved hleaf hshape _ _ _ _ _ _ _ _ =>
    subst hτ
    exact False.elim (SymTyIsLeafOrOpaque.of_regionShapeEq hleaf hshape)
  | _ => cases hτ

theorem CallRetAppCompat.of_pattern {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc} {base : SymTy} {pat : TypePattern}
    {ty_ret : _root_.MiniRust.Ty} {p_dest : MrPlace} {destApp : TyApp}
    (h : CallRetAppCompat env (.pattern base pat) ty_ret p_dest destApp) :
    CallRetAppCompat env base ty_ret p_dest destApp :=
  ⟨SymTyAppCompat_of_pattern h.1, h.2⟩

/-- Result of Stage 6 (`projOutputDag_bind_ownCallRet`) ready to be written into `p_dest` in Stage 8:
    consumes `PlaceInboundsForTy`, `live_place_pts T pc.env p_dest (.own 1) rv ty_ret`, and the
    Stage-8 shared-borrow tokens (`callRetShrLoans v_ret` released from `absLedger`) under
    `CallRetAppCompat`, producing `∃ v_llbc, OwnValAppPlace env L Γ Γ_symB S γt F_ret p_dest v_ret τ destApp v_llbc`. -/
noncomputable def CallRetPlaceWand {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (_ctx : PolyTyCtx Eff krate fd) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F_ret : BorShrFracMap) (v_ret : SymVal) (τ : SymTy)
    (rv : MrValue) (ty_ret : _root_.MiniRust.Ty) : IProp GF :=
  iprop(∀ (p_dest : MrPlace) (destApp : TyApp),
    ⌜CallRetAppCompat env τ ty_ret p_dest destApp⌝ -∗
    PlaceInboundsForTy T ty_ret p_dest -∗
    live_place_pts T pc.env p_dest (.own 1) rv ty_ret -∗
    ([∗list] ℓ ∈ callRetShrLoans v_ret,
      match S.get? (L ℓ) with
      | some pin => pin.tokOf γt 1 (L ℓ)
      | none => iprop(⌜False⌝)) -∗
    |={⊤}=> ∃ v_llbc : LLBCVal,
      OwnValAppPlace env L Γ Γ_symB S γt F_ret p_dest v_ret τ destApp v_llbc)

mutual
  /-- Per-argument Layer-2/3 resource tree extracted alongside `EvalOperands`, fraction-indexed by `F_arg`. -/
  noncomputable def CallArgValRes {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty) (U : LLBC.Loan → Option Nat) :
      BorShrFracMap → SymVal → (τ : SymTy) → ctx.carrier τ → MrValue → _root_.MiniRust.Ty → IProp GF
    | F_arg, v, τ, a_l1, mv, ty_mr =>
      if !τ.hasBorrows then
        OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr
      else
        match τ, v with
        | .pattern base pat, v' =>
          CallArgValRes env ctx bridge L Γ Γ_symB S γt loanTy? U
            F_arg v' base (cast (ctx.carrier_pattern base pat) a_l1) mv ty_mr
        | .box inner, .box v_in =>
          iprop(∃ (p_heap : MrPlace) (bid : AllocId) (mv_in : MrValue) (ty_in : _root_.MiniRust.Ty),
            ⌜mv = .Ptr p_heap.ptr⌝ ∗
            boxHeapPointeeRes pc p_heap bid mv_in ty_in ∗
            CallArgValRes env ctx bridge L Γ Γ_symB S γt loanTy? U
              F_arg.atInner v_in inner (cast (ctx.carrier_box inner) a_l1) mv_in ty_in)
        | .tuple elems, .tuple vs =>
          match mrTupleParts? mv ty_mr with
          | some mrParts =>
            iprop(⌜elems.length = mrParts.length⌝ ∗
              CallArgValListRes env ctx bridge L Γ Γ_symB S γt loanTy? U
                (fun i => F_arg.atIdx i) 0 vs elems
                (unpackRightProd ctx elems (cast (ctx.carrier_tuple elems) a_l1)) mrParts)
          | none => iprop(⌜False⌝)
        | .ref ρ inner .Mut, .borrowMut ℓ _ =>
          if !inner.hasBorrows then
            match hres : env.resolve? inner with
            | none => iprop(⌜False⌝)
            | some H_in =>
              iprop(∃ (p_in : MrPlace) (v_llbc_in : LLBCVal) (a_hi : H_in.HiTy),
                ⌜mv = .Ptr p_in.ptr ∧
                  ty_mr = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) ∧
                  p_in.aligned = true ∧
                  (match ovsStripPatternsCore inner with | .slice _ => U (L ℓ) = none | _ => True) ∧
                  bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Mut) a_l1) a_hi⌝ ∗
                (L ℓ ↦addr p_in) ∗ H_in.ownHiPlace γt p_in a_hi v_llbc_in ∗ PlaceInboundsFor H_in p_in)
          else iprop(⌜False⌝)
        | .ref ρ inner .Shared, .borrowShr ℓ _ =>
          if !inner.hasBorrows then
            iprop(∃ q : Qp,
              ⌜F_arg.get? [] ℓ = some q⌝ ∗
              (match S.get? (L ℓ) with
               | some e_pin => e_pin.tokOf γt q (L ℓ)
               | none => iprop(⌜False⌝)) ∗
              ShrPinBindable env ctx bridge S L loanTy? γt ℓ inner
                (cast (ctx.carrier_ref ρ inner .Shared) a_l1) mv ty_mr)
          else iprop(⌜False⌝)
        | _, _ => iprop(⌜False⌝)
  termination_by _ _ τ _ _ _ => (sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals omega

  noncomputable def CallArgValListRes {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty) (U : LLBC.Loan → Option Nat)
      (getF : Nat → BorShrFracMap) :
      Nat → List SymVal → (τs : List SymTy) → List (Σ τ : SymTy, ctx.carrier τ) →
      List (MrValue × _root_.MiniRust.Ty) → IProp GF
    | _, [], [], [], [] => iprop(emp)
    | k, v :: vs, τ :: τs, ⟨τ', a⟩ :: as', (mv, ty_mr) :: mrs =>
      if h : τ' = τ then
        iprop(CallArgValRes env ctx bridge L Γ Γ_symB S γt loanTy? U (getF k) v τ (cast (congrArg ctx.carrier h) a) mv ty_mr ∗
          CallArgValListRes env ctx bridge L Γ Γ_symB S γt loanTy? U getF (k + 1) vs τs as' mrs)
      else iprop(⌜False⌝)
    | _, _, _, _, _ => iprop(⌜False⌝)
  termination_by _ _ τs _ _ => (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; omega
end

end PureCallDagHelpers

/-! ## Section 2: `callArgsToAbs_build_ownCallArgs` (Stage 3) -/

section Stage3CallArgsToAbs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Syntactic flat-argument type predicate ruling out compound shared unfolding, nested mutable borrows,
    and ADT/trait symbolic projections while allowing scalars, tuples, `Box`, patterns, and flat `&`/`&mut`. -/
def _root_.Aeneas.Sym.SymTy.isFlatArgTy : SymTy → Bool
  | .tuple elems => elems.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      e.isFlatArgTy
  | .box inner | .pattern inner _ => inner.isFlatArgTy
  | .ref _ inner _ => !inner.hasBorrows
  | t => !t.hasBorrows
termination_by t => sizeOf t

theorem _root_.Aeneas.Sym.SymTy.isFlatArgTy_box {τ : SymTy} (h : (SymTy.box τ).isFlatArgTy = true) : τ.isFlatArgTy = true := by
  rw [SymTy.isFlatArgTy.eq_def] at h; exact h

theorem _root_.Aeneas.Sym.SymTy.isFlatArgTy_pattern {τ : SymTy} {pat : TypePattern}
    (h : (SymTy.pattern τ pat).isFlatArgTy = true) : τ.isFlatArgTy = true := by
  rw [SymTy.isFlatArgTy.eq_def] at h; exact h

theorem _root_.Aeneas.Sym.SymTy.isFlatArgTy_tuple {τs : List SymTy}
    (h : (SymTy.tuple τs).isFlatArgTy = true) : ∀ t ∈ τs, t.isFlatArgTy = true := by
  rw [SymTy.isFlatArgTy.eq_def] at h
  simp only [List.all_eq_true, List.mem_attach, forall_const, Subtype.forall] at h
  exact h

/-- Hook handling compound/nested `CallArgToAbs` constructors (`.sharedUnfold`, `.refMutNestedSym`,
    `.symProj`) cleanly under an `allowed : SymTy → Prop` shape predicate so
    `callArgsToAbs_build_ownCallArgs` covers 100% of `CallArgToAbs`. -/
structure CallArgCompoundHook {krate : Crate} (opaqueAdts : List TypeDeclId) {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Ω_in : SymState) : Type 2 where
  allowed         : SymTy → Prop
  allowed_box     : ∀ {τ}, allowed (.box τ) → allowed τ
  allowed_pattern : ∀ {τ pat}, allowed (.pattern τ pat) → allowed τ
  allowed_tuple   : ∀ {τs}, allowed (.tuple τs) → ∀ t ∈ τs, allowed t
  onSharedUnfold :
    ∀ {ρ : RegionVar} {τ ty' : SymTy} {ℓ : LLBC.Loan} {t_loan : SymReadTarget} {snap : SymVal}
      {A_in P_in : RegionVar → List AbsProjEntry},
      ρ ≠ .erased → τ.hasBorrows = true → τ.canUnfoldShared = true →
      τ.eqUpToRegions ty' = true →
      findLoanShr? Ω_in ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω_in = some (.loanShr ℓ snap) →
      CallArgToAbs env.krate opaqueAdts Ω_in τ snap A_in P_in →
      allowed (.ref ρ τ .Shared) → False
  onRefMutNestedSym :
    ∀ {ρ' : RegionVar} {τ_in : SymTy},
      ρ' ≠ .erased → τ_in.hasBorrows = true →
      allowed (.ref ρ' τ_in .Mut) → False
  onSymProj :
    ∀ {τ : SymTy},
      τ.hasBorrows = true → τ.flatMut = true →
      τ.isSymProjHeadDag = true → allowed τ → False

/-- Concrete realizable `CallArgCompoundHook` for flat arguments (`τ.isFlatArgTy = true`). -/
def CallArgCompoundHook.flat {krate : Crate} (opaqueAdts : List TypeDeclId) {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Ω_in : SymState) :
    CallArgCompoundHook opaqueAdts env ctx bridge L Γ Γ_symB S γt Ω_in where
  allowed := fun τ => τ.isFlatArgTy = true
  allowed_box h := SymTy.isFlatArgTy_box h
  allowed_pattern h := SymTy.isFlatArgTy_pattern h
  allowed_tuple h := SymTy.isFlatArgTy_tuple h
  onSharedUnfold _ hbor _ _ _ _ _ _ hallow := by
    rw [SymTy.isFlatArgTy.eq_def] at hallow; simp [hbor] at hallow
  onRefMutNestedSym _ hbor hallow := by
    rw [SymTy.isFlatArgTy.eq_def] at hallow; simp [hbor] at hallow
  onSymProj := by
    intro τ hbor _ hhead hallow
    cases τ <;> (rw [SymTy.isFlatArgTy.eq_def] at hallow; simp_all [SymTy.isSymProjHeadDag])

/-- Append two `CallBindCursor`s pointwise per region. -/
def CallBindCursor.append (c₁ c₂ : CallBindCursor T GF Eff pc) : CallBindCursor T GF Eff pc where
  mutBinds           := fun ρ => c₁.mutBinds ρ ++ c₂.mutBinds ρ
  nestedMutBinds     := fun ρ => c₁.nestedMutBinds ρ ++ c₂.nestedMutBinds ρ
  shrBinds           := fun ρ => c₁.shrBinds ρ ++ c₂.shrBinds ρ
  compoundShrBinds   := fun ρ => c₁.compoundShrBinds ρ ++ c₂.compoundShrBinds ρ
  projMutBinds       := fun ρ => c₁.projMutBinds ρ ++ c₂.projMutBinds ρ
  nestedProjMutBinds := fun ρ => c₁.nestedProjMutBinds ρ ++ c₂.nestedProjMutBinds ρ

theorem CallBindCursor.append_assoc (c₁ c₂ c₃ : CallBindCursor T GF Eff pc) :
    (c₁.append c₂).append c₃ = c₁.append (c₂.append c₃) := by
  cases c₁; cases c₂; cases c₃; simp only [CallBindCursor.append, CallBindCursor.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext _ <;> exact List.append_assoc _ _ _
theorem CallBindCursor.empty_append (c : CallBindCursor T GF Eff pc) :
    CallBindCursor.append {} c = c := by cases c; rfl
theorem popCallMutBind_append_single (ρ : RegionVar) (b : MutPlaceBind T GF Eff pc)
    (c : CallBindCursor T GF Eff pc) :
    popCallMutBind false (CallBindCursor.append { mutBinds := fun r => if r == ρ then [b] else [] } c) ρ =
      (some b, c) := by
  dsimp only [popCallMutBind, CallBindCursor.append]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.cons_append, List.nil_append]
  refine congrArg (some b, ·) ?_; cases c; simp only [CallBindCursor.mk.injEq]
  refine ⟨?_, trivial, trivial, trivial, trivial, trivial⟩
  funext r; by_cases hr : r = ρ <;> simp [hr]
theorem popCallShrBind_append_single (ρ : RegionVar) (b : ShrPlaceBind T GF Eff pc)
    (c : CallBindCursor T GF Eff pc) :
    popCallShrBind (CallBindCursor.append { shrBinds := fun r => if r == ρ then [b] else [] } c) ρ =
      (some b, c) := by
  dsimp only [popCallShrBind, CallBindCursor.append]
  simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
  refine congrArg (some b, ·) ?_; cases c; simp only [CallBindCursor.mk.injEq]
  refine ⟨trivial, trivial, ?_, trivial, trivial, trivial⟩
  funext r; by_cases hr : r = ρ <;> simp [hr]

theorem callArgs_ownCallValCore_borrowFree
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (τ : SymTy) (a_l1 : ctx.carrier τ) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur : CallBindCursor T GF Eff pc) (hnb : τ.hasBorrows = false) :
    ownCallValCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false τ a_l1 mv ty_mr cur =
      OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr := by
  rw [ownCallValCore.eq_def]; simp [hnb]

theorem callArgs_ownCallValCore_pattern
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (base : SymTy) (pat : TypePattern)
    (a_l1 : ctx.carrier (.pattern base pat)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur : CallBindCursor T GF Eff pc) (hb : base.hasBorrows = true) :
    ownCallValCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false (.pattern base pat) a_l1 mv ty_mr cur =
      ownCallValCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false base
        (cast (ctx.carrier_pattern base pat) a_l1) mv ty_mr cur := by
  have hbp : (SymTy.pattern base pat).hasBorrows = true := by simpa [SymTy.hasBorrows] using hb
  conv => lhs; rw [ownCallValCore.eq_def]; simp [hbp]

theorem callArgs_ownCallValCore_box
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (inner : SymTy) (a_l1 : ctx.carrier (.box inner))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur : CallBindCursor T GF Eff pc) (hb : inner.hasBorrows = true) :
    ownCallValCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false (.box inner) a_l1 mv ty_mr cur =
      iprop(∃ (p_heap : MrPlace) (bid : AllocId) (mv_in : MrValue) (ty_in : _root_.MiniRust.Ty),
        ⌜mv = .Ptr p_heap.ptr⌝ ∗
        boxHeapPointeeRes pc p_heap bid mv_in ty_in ∗
        ownCallValCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false
          inner (cast (ctx.carrier_box inner) a_l1) mv_in ty_in cur none) := by
  have hbb : (SymTy.box inner).hasBorrows = true := by simpa [SymTy.hasBorrows] using hb
  conv => lhs; rw [ownCallValCore.eq_def]; simp [hbb]

theorem callArgs_ownCallValCore_tuple
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (elems : List SymTy) (a_l1 : ctx.carrier (.tuple elems))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur : CallBindCursor T GF Eff pc) (hb : (SymTy.tuple elems).hasBorrows = true) :
    ownCallValCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false (.tuple elems) a_l1 mv ty_mr cur =
      match mrTupleParts? mv ty_mr with
      | some mrParts =>
        if _ : elems.length = mrParts.length then
          ownCallValListCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false
            elems (unpackRightProd ctx elems (cast (ctx.carrier_tuple elems) a_l1)) mrParts cur none
        else iprop(⌜False⌝)
      | none => iprop(⌜False⌝) := by
  rw [ownCallValCore.eq_def]; simp only [hb, Bool.not_true]
  cases mrTupleParts? mv ty_mr with
  | none => rfl
  | some mrParts =>
    dsimp only; by_cases hlen : elems.length = mrParts.length <;> simp [hlen]

theorem callArgs_ownCallValCore_ref_mut
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy) (a_l1 : ctx.carrier (.ref ρ inner .Mut))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur : CallBindCursor T GF Eff pc)
    (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false) :
    ownCallValCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false (.ref ρ inner .Mut) a_l1 mv ty_mr cur =
      match (popCallMutBind false cur ρ).1 with
      | none => iprop(⌜False⌝)
      | some b =>
        match hres : env.resolve? inner with
        | none => iprop(⌜False⌝)
        | some H_in =>
          iprop(∃ (v_in : LLBCVal) (a_hi : H_in.HiTy),
            ⌜mv = .Ptr b.place.ptr ∧
              ty_mr = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) ∧
              b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
              b.innerTy.hasBorrows = false ∧ b.H_in = H_in ∧
              bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Mut) a_l1) a_hi⌝ ∗
            (b.loan ↦addr b.place) ∗ H_in.ownHiPlace γt b.place a_hi v_in ∗ PlaceInboundsFor H_in b.place) := by
  have hb : (SymTy.ref ρ inner .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [ownCallValCore.eq_def]
  simp only [hb, Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    beq_false_of_ne hne, hnb]
  cases popCallMutBind false cur ρ with
  | mk ob _ => cases ob <;> rfl

theorem callArgs_ownCallValCore_ref_shr
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy) (a_l1 : ctx.carrier (.ref ρ inner .Shared))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur : CallBindCursor T GF Eff pc)
    (hnb : inner.hasBorrows = false) :
    ownCallValCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false (.ref ρ inner .Shared) a_l1 mv ty_mr cur =
      match (popCallShrBind cur ρ).1 with
      | none => iprop(⌜False⌝)
      | some b =>
        match hres : env.resolve? inner with
        | none => iprop(⌜False⌝)
        | some H_in =>
          iprop(∃ hH : b.H_in = H_in,
            ⌜mv = .Ptr b.place.ptr ∧
              ty_mr = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) ∧
              b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
              b.innerTy.hasBorrows = false ∧
              bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Shared) a_l1) (hH ▸ b.a_hi)⌝ ∗
            (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗ PlaceInboundsFor b.H_in b.place) := by
  have hb : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [ownCallValCore.eq_def]
  simp only [hb, Bool.not_true, hnb]
  cases popCallShrBind cur ρ with
  | mk ob _ => cases ob <;> rfl

theorem callArgs_ownCallValListCore_cons
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (τ : SymTy) (τs : List SymTy)
    (a : ctx.carrier τ) (as' : List (Σ t : SymTy, ctx.carrier t))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (mrs : List (MrValue × _root_.MiniRust.Ty))
    (cur : CallBindCursor T GF Eff pc) :
    ownCallValListCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false
        (τ :: τs) (⟨τ, a⟩ :: as') ((mv, ty_mr) :: mrs) cur =
      iprop(ownCallValCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false τ a mv ty_mr cur ∗
        ownCallValListCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false τs as' mrs
          (popCallValBindsVal ctx OpaqueBorrowAdtSpec.empty γt false τ a cur).2) := by
  rw [ownCallValListCore.eq_def]; simp

private theorem callArgs_ownMutBindSlotsExact_append
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)) :
    ∀ (bs₁ bs₂ : List (MutPlaceBind T GF Eff pc)) (ps₁ ps₂ : List (Σ t : SymTy, ctx.carrier t)),
      bs₁.length = ps₁.length →
      OwnMutBindSlotsExact env ctx bridge γt (bs₁ ++ bs₂) (ps₁ ++ ps₂)
        shrPool (fun _ _ _ _ => iprop(emp)) OpaqueBorrowAdtSpec.empty ⊣⊢@{IProp GF}
      OwnMutBindSlotsExact env ctx bridge γt bs₁ ps₁
        shrPool (fun _ _ _ _ => iprop(emp)) OpaqueBorrowAdtSpec.empty ∗
      OwnMutBindSlotsExact env ctx bridge γt bs₂ ps₂
        shrPool (fun _ _ _ _ => iprop(emp)) OpaqueBorrowAdtSpec.empty
  | [], _, [], _, _ => by simp only [List.nil_append, OwnMutBindSlotsExact]; exact BI.emp_sep.symm
  | [], _, _ :: _, _, h | _ :: _, _, [], _, h => by simp at h
  | b :: bs₁, bs₂, ⟨τ, a⟩ :: ps₁, ps₂, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.cons_append, OwnMutBindSlotsExact]
    exact (BI.sep_congr .rfl (callArgs_ownMutBindSlotsExact_append env ctx bridge γt shrPool bs₁ bs₂ ps₁ ps₂ hlen)).trans
      BI.sep_assoc.symm

theorem callArgs_hasBorrows_list_false {τs : List SymTy}
    (hnb : (SymTy.tuple τs).hasBorrows = false) : ∀ τ ∈ τs, τ.hasBorrows = false := by
  rw [SymTy.hasBorrows, List.any_eq_false] at hnb
  intro τ hτ; exact Bool.eq_false_iff.mpr fun hc => hnb ⟨τ, hτ⟩ (List.mem_attach τs ⟨τ, hτ⟩) hc

mutual
  theorem callArgToAbs_hasBorrows_false {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry}
      (hnb : τ.hasBorrows = false) (h : CallArgToAbs krate opaqueAdts Ω_in τ v A P) :
      (∀ ρ, A ρ = []) ∧ (∀ ρ, P ρ = []) := by
    cases h with
    | plain _ _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | sharedStatic _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | shared _ _ _ | «mut» _ _ _ _ | box _ _ | pattern _ _ | sharedUnfold _ _ _ _ _ _ _ _
    | refMutNestedSym _ _ _ _ _ _ _ =>
      rw [SymTy.hasBorrows.eq_def] at hnb; simp_all
    | symProj hbor _ _ _ _ => exact absurd hbor (by simp [hnb])
    | tuple hlist =>
      exact callArgsToAbs_hasBorrows_false (callArgs_hasBorrows_list_false hnb) hlist
  termination_by (sizeOf τ, 0)

  theorem callArgsToAbs_hasBorrows_false {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry}
      (hnb : ∀ τ ∈ τs, τ.hasBorrows = false) (h : CallArgsToAbs krate opaqueAdts Ω_in τs vs A P) :
      (∀ ρ, A ρ = []) ∧ (∀ ρ, P ρ = []) := by
    cases h with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons hhd htl =>
      have h1 := callArgToAbs_hasBorrows_false (hnb _ (.head _)) hhd
      have h2 := callArgsToAbs_hasBorrows_false (fun t ht => hnb t (.tail _ ht)) htl
      exact ⟨fun ρ => by simp [h1.1 ρ, h2.1 ρ], fun ρ => by simp [h1.2 ρ, h2.2 ρ]⟩
  termination_by (sizeOf τs, 1)
end

theorem call_hasNoLoansOrBorrows_split {v : SymVal} (h : v.hasNoLoansOrBorrows = true) :
    v.hasLoans = false ∧ v.hasBorrows = false := by
  simp [SymVal.hasNoLoansOrBorrows] at h; exact h

theorem call_valShrFracSum_zero_of_noLB (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal),
      v.hasLoans = false → v.hasBorrows = false → valShrFracSum ownsSnap L F ℓ_p v = 0 := by
  intro F v; induction v using SymVal.ind generalizing F with
  | loanMut _ _ | loanShr _ _ _ => intro h1 _; simp [SymVal.hasLoans] at h1
  | borrowMut _ _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ => intro _ h2; simp [SymVal.hasBorrows] at h2
  | box inner ih =>
    intro h1 h2; rw [valShrFracSum.eq_def]
    exact ih F.atInner (by simpa [SymVal.hasLoans] using h1) (by simpa [SymVal.hasBorrows] using h2)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h1 h2; rw [valShrFracSum.eq_def]
    have h1' : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
      rw [SymVal.hasLoans, List.any_eq_false] at h1
      exact Bool.eq_false_iff.mpr fun ht => h1 ⟨f, hf⟩ (List.mem_attach _ _) ht
    have h2' : ∀ f ∈ fs, f.hasBorrows = false := fun f hf => by
      rw [SymVal.hasBorrows, List.any_eq_false] at h2
      exact Bool.eq_false_iff.mpr fun ht => h2 ⟨f, hf⟩ (List.mem_attach _ _) ht
    suffices h : ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, valShrFracSum ownsSnap L (F.atIdx k) ℓ_p g = 0 → True) →
        (∀ g ∈ gs, ∀ j, valShrFracSum ownsSnap L (F.atIdx j) ℓ_p g = 0) →
        valShrFracSumList ownsSnap L F ℓ_p k gs = 0 from
      h 0 fs (fun _ _ _ => trivial) (fun f hf j => ih f hf (F.atIdx j) (h1' f hf) (h2' f hf))
    intro k gs _ hgs; induction gs generalizing k with
    | nil => rw [valShrFracSumList.eq_def]
    | cons g gs ihg =>
      rw [valShrFracSumList.eq_def]; dsimp only
      rw [hgs g (.head _) k, ihg (k + 1) (fun _ _ _ => trivial) (fun z hz => hgs z (.tail _ hz)), Rat.zero_add]
  | _ => intro _ _; rw [valShrFracSum.eq_def]

theorem call_absEntriesShrFracSum_append (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) (es₁ es₂ : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac)
    (hlen : es₁.length = fs₁.length) :
    absEntriesShrFracSum ownsSnap L (es₁ ++ es₂) (fs₁ ++ fs₂) ℓ_p =
      absEntriesShrFracSum ownsSnap L es₁ fs₁ ℓ_p + absEntriesShrFracSum ownsSnap L es₂ fs₂ ℓ_p := by
  induction es₁ generalizing fs₁ with
  | nil =>
    cases fs₁ with
    | nil => simp [absEntriesShrFracSum, Rat.zero_add]
    | cons _ _ => simp at hlen
  | cons e es₁ ih =>
    cases fs₁ with
    | nil => simp at hlen
    | cons f fs₁ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, absEntriesShrFracSum_cons, ih fs₁ hlen, Rat.add_assoc]

theorem call_rat_sum_map_zero {α : Type} (xs : List α) (f : α → Rat)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, h x (.head _), ih (fun y hy => h y (.tail _ hy)), Rat.zero_add]

theorem call_rat_sum_map_add {α : Type} (xs : List α) (f g : α → Rat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

theorem call_rat_sum_map_singleton_reg (regs : List RegionVar) (ρ : RegionVar) (q : Rat)
    (hnd : regs.Nodup) (hmem : ρ ∈ regs) :
    (regs.map fun r => if r == ρ then q else 0).sum = q := by
  induction regs with
  | nil => cases hmem
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | hrs
    · simp only [beq_self_eq_true, ↓reduceIte]
      rw [call_rat_sum_map_zero rs _ fun r' hr' => by simp [beq_false_of_ne (fun he : r' = ρ => hnd.1 (he ▸ hr'))],
        Rat.add_zero]
    · have hne : r ≠ ρ := fun he => hnd.1 (he ▸ hrs)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]
      exact ih hnd.2 hrs

mutual
  private theorem call_callArgToAbs_hasBorrows_false_noLB {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry},
        τ.hasBorrows = false → CallArgToAbs krate opaqueAdts Ω_in τ v A P → v.hasNoLoansOrBorrows = true
    | _, _, _, _, _, .plain _ hnoLB _ => hnoLB
    | _, _, _, _, hnb, .sharedStatic _ _ | _, _, _, _, hnb, .shared _ _ _
    | _, _, _, _, hnb, .«mut» _ _ _ _ | _, _, _, _, hnb, .box _ _ | _, _, _, _, hnb, .pattern _ _
    | _, _, _, _, hnb, .sharedUnfold _ _ _ _ _ _ _ _ | _, _, _, _, hnb, .refMutNestedSym _ _ _ _ _ _ _ => by
      rw [SymTy.hasBorrows.eq_def] at hnb; simp_all
    | _, _, _, _, hnb, .symProj hbor _ _ _ _ => absurd hbor (by simp [hnb])
    | _, _, _, _, hnb, .tuple hlist => by
      have h_u := call_callArgsToAbs_hasBorrows_false_noLB (callArgs_hasBorrows_list_false hnb) hlist
      rw [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
        SymVal.hasLoans, SymVal.hasBorrows, List.any_eq_false, List.any_eq_false]
      exact ⟨fun ⟨u, hu⟩ _ => by simp [(call_hasNoLoansOrBorrows_split (h_u u hu)).1],
             fun ⟨u, hu⟩ _ => by simp [(call_hasNoLoansOrBorrows_split (h_u u hu)).2]⟩
  termination_by τ => (sizeOf τ, 0)

  private theorem call_callArgsToAbs_hasBorrows_false_noLB {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {ts : List SymTy} {us : List SymVal} {A P : RegionVar → List AbsProjEntry},
        (∀ t ∈ ts, t.hasBorrows = false) → CallArgsToAbs krate opaqueAdts Ω_in ts us A P →
        ∀ u ∈ us, u.hasNoLoansOrBorrows = true
    | _, _, _, _, _, .nil, _, hu => by cases hu
    | _, _, _, _, hts, .cons hhd htl, u, hu => by
      rcases List.mem_cons.mp hu with rfl | hus
      · exact call_callArgToAbs_hasBorrows_false_noLB (hts _ (.head _)) hhd
      · exact call_callArgsToAbs_hasBorrows_false_noLB (fun t ht => hts t (.tail _ ht)) htl u hus
  termination_by ts => (sizeOf ts, 1)
  decreasing_by all_goals simp_wf; try omega
end

mutual
  private theorem call_callDirectMutKeysAt_hasBorrows_false (ρ : RegionVar) :
      ∀ (τ : SymTy) (v : SymVal), τ.hasBorrows = false → callDirectMutKeysAt ρ τ v = []
    | .ref _ _ _, _, h => by rw [SymTy.hasBorrows.eq_def] at h; cases h
    | .box t, v, h => by
      rw [callDirectMutKeysAt.eq_def]
      cases v with
      | box w => exact call_callDirectMutKeysAt_hasBorrows_false ρ t w (by simpa [SymTy.hasBorrows] using h)
      | _ => rfl
    | .pattern t _, v, h => by
      rw [callDirectMutKeysAt.eq_def]; exact call_callDirectMutKeysAt_hasBorrows_false ρ t v (by simpa [SymTy.hasBorrows] using h)
    | .tuple ts, v, h => by
      rw [callDirectMutKeysAt.eq_def]
      cases v with
      | tuple vs => exact call_callDirectMutKeysAtList_hasBorrows_false ρ ts vs (callArgs_hasBorrows_list_false h)
      | _ => rfl
    | .scalar _, _, _ | .array _ _, _, _ | .slice _, _, _ | .adt _ _ _ _ _, _, _
    | .rawPtr _ _, _, _ | .fnDef _ _, _, _ | .fnPtr _ _, _, _ | .typeVar _, _, _
    | .traitType _ _, _, _ | .never, _, _ => by
      rw [callDirectMutKeysAt.eq_def]

  private theorem call_callDirectMutKeysAtList_hasBorrows_false (ρ : RegionVar) :
      ∀ (ts : List SymTy) (vs : List SymVal), (∀ t ∈ ts, t.hasBorrows = false) → callDirectMutKeysAtList ρ ts vs = []
    | [], _, _ | _ :: _, [], _ => by rw [callDirectMutKeysAtList.eq_def]
    | t :: ts, v :: vs, hnb => by
      rw [callDirectMutKeysAtList.eq_def]; dsimp only
      rw [call_callDirectMutKeysAt_hasBorrows_false ρ t v (hnb t (.head _)),
          call_callDirectMutKeysAtList_hasBorrows_false ρ ts vs (fun x hx => hnb x (.tail _ hx))]
      rfl
end

private theorem call_callDirectMutKeysAtList_eq_zip (ρ : RegionVar) :
    ∀ (τs : List SymTy) (vs : List SymVal),
      callDirectMutKeysAtList ρ τs vs = (τs.zip vs).flatMap fun p => callDirectMutKeysAt ρ p.1 p.2
  | [], [] => by rw [callDirectMutKeysAtList.eq_def]; rfl
  | [], _ :: _ => by rw [callDirectMutKeysAtList.eq_def]; rfl
  | _ :: _, [] => by rw [callDirectMutKeysAtList.eq_def]; rfl
  | t :: ts, v :: vs => by
    rw [callDirectMutKeysAtList.eq_def]; dsimp only
    rw [List.zip_cons_cons, List.flatMap_cons, call_callDirectMutKeysAtList_eq_zip ρ ts vs]

mutual
  private theorem call_erasedShrBorrowLoans_hasBorrows_false :
      ∀ (τ : SymTy) (v : SymVal), τ.hasBorrows = false → erasedShrBorrowLoans τ v = []
    | .ref _ _ _, _, h => by rw [SymTy.hasBorrows.eq_def] at h; cases h
    | .box t, v, h => by
      cases v with
      | box w => exact call_erasedShrBorrowLoans_hasBorrows_false t w (by simpa [SymTy.hasBorrows] using h)
      | _ => rfl
    | .pattern t _, v, h =>
      call_erasedShrBorrowLoans_hasBorrows_false t v (by simpa [SymTy.hasBorrows] using h)
    | .tuple ts, v, h => by
      cases v with
      | tuple vs => exact call_erasedShrBorrowLoansList_hasBorrows_false ts vs (callArgs_hasBorrows_list_false h)
      | _ => rfl
    | .scalar _, _, _ | .array _ _, _, _ | .slice _, _, _ | .adt _ _ _ _ _, _, _
    | .rawPtr _ _, _, _ | .fnDef _ _, _, _ | .fnPtr _ _, _, _ | .typeVar _, _, _
    | .traitType _ _, _, _ | .never, _, _ => rfl

  private theorem call_erasedShrBorrowLoansList_hasBorrows_false :
      ∀ (ts : List SymTy) (vs : List SymVal), (∀ t ∈ ts, t.hasBorrows = false) → erasedShrBorrowLoansList ts vs = []
    | [], _, _ | _ :: _, [], _ => rfl
    | t :: ts, v :: vs, hnb => by
      dsimp only [erasedShrBorrowLoansList]
      rw [call_erasedShrBorrowLoans_hasBorrows_false t v (hnb t (.head _)),
          call_erasedShrBorrowLoansList_hasBorrows_false ts vs (fun x hx => hnb x (.tail _ hx))]
      rfl
end

mutual
  private theorem call_callArgMutLoans_hasBorrows_false :
      ∀ (τ : SymTy) (v : SymVal), τ.hasBorrows = false → callArgMutLoans τ v = []
    | .ref _ _ _, _, h => by rw [SymTy.hasBorrows.eq_def] at h; cases h
    | .box t, v, h => by
      cases v with
      | box w => exact call_callArgMutLoans_hasBorrows_false t w (by simpa [SymTy.hasBorrows] using h)
      | _ => rfl
    | .pattern t _, v, h =>
      call_callArgMutLoans_hasBorrows_false t v (by simpa [SymTy.hasBorrows] using h)
    | .tuple ts, v, h => by
      cases v with
      | tuple vs => exact call_callArgMutLoansList_hasBorrows_false ts vs (callArgs_hasBorrows_list_false h)
      | _ => rfl
    | .scalar _, _, _ | .array _ _, _, _ | .slice _, _, _ | .adt _ _ _ _ _, _, _
    | .rawPtr _ _, _, _ | .fnDef _ _, _, _ | .fnPtr _ _, _, _ | .typeVar _, _, _
    | .traitType _ _, _, _ | .never, _, _ => rfl

  private theorem call_callArgMutLoansList_hasBorrows_false :
      ∀ (ts : List SymTy) (vs : List SymVal), (∀ t ∈ ts, t.hasBorrows = false) → callArgMutLoansList ts vs = []
    | [], _, _ | _ :: _, [], _ => rfl
    | t :: ts, v :: vs, hnb => by
      dsimp only [callArgMutLoansList]
      rw [call_callArgMutLoans_hasBorrows_false t v (hnb t (.head _)),
          call_callArgMutLoansList_hasBorrows_false ts vs (fun x hx => hnb x (.tail _ hx))]
      rfl
end

private theorem call_symValContainsBorrowShrLeaf_noLB {ℓ : LLBC.Loan} {v : SymVal}
    (h1 : symValContainsBorrowShrLeaf ℓ v) (h2 : v.hasBorrows = false) : False := by
  induction h1 with
  | borrowShr => simp [SymVal.hasBorrows] at h2
  | box _ ih | loanShr _ ih =>
    rw [SymVal.hasBorrows.eq_def] at h2; exact ih h2
  | borrowMut _ _ =>
    rw [SymVal.hasBorrows.eq_def] at h2; cases h2
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    rw [SymVal.hasBorrows, List.any_eq_false] at h2
    exact ih (Bool.eq_false_iff.mpr fun ht => h2 ⟨_, hm⟩ (List.mem_attach _ _) ht)

mutual
  theorem call_callArgToAbs_shrLeaf_cov {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry},
        τ.isFlatArgTy = true →
        CallArgToAbs krate opaqueAdts Ω_in τ v A P →
        ∀ ℓ_r, symValContainsBorrowShrLeaf ℓ_r v →
          ℓ_r ∈ erasedShrBorrowLoans τ v ∨ ∃ ρ τ_b, .borrowShr ℓ_r τ_b ∈ A ρ
    | _, _, _, _, _, .plain _ hnoLB _, ℓ_r, hs =>
      False.elim (call_symValContainsBorrowShrLeaf_noLB hs (call_hasNoLoansOrBorrows_split hnoLB).2)
    | _, _, _, _, _, .sharedStatic _ _, ℓ_r, .borrowShr => Or.inl (by simp [erasedShrBorrowLoans])
    | _, _, _, _, _, .shared (ρ := ρ) (τ := τ_in) _ _ _, ℓ_r, .borrowShr => Or.inr ⟨ρ, τ_in, by simp⟩
    | _, _, _, _, _, .«mut» _ _ hclean _, ℓ_r, .borrowMut hs =>
      False.elim (call_symValContainsBorrowShrLeaf_noLB hs hclean.2)
    | _, _, _, _, hfl, .box _ hinner, ℓ_r, .box hs =>
      call_callArgToAbs_shrLeaf_cov (SymTy.isFlatArgTy_box hfl) hinner ℓ_r hs
    | _, _, _, _, hfl, .pattern _ hinner, ℓ_r, hs =>
      call_callArgToAbs_shrLeaf_cov (SymTy.isFlatArgTy_pattern hfl) hinner ℓ_r hs
    | _, _, _, _, hfl, .tuple hlist, ℓ_r, .tuple hm hs =>
      call_callArgsToAbs_shrLeaf_cov (SymTy.isFlatArgTy_tuple hfl) hlist ℓ_r _ hm hs
    | _, _, _, _, hfl, .sharedUnfold _ hbor _ _ _ _ _ _, _, _ => by
      rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
    | _, _, _, _, hfl, .refMutNestedSym _ hbor _ _ _ _ _, _, _ => by
      rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
    | τ, _, _, _, hfl, .symProj hbor _ hhead _ _, _, _ => by
      cases τ <;> (rw [SymTy.isFlatArgTy.eq_def] at hfl; simp_all [SymTy.isSymProjHeadDag])
  termination_by τ => (sizeOf τ, 0)

  theorem call_callArgsToAbs_shrLeaf_cov {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry},
        (∀ t ∈ τs, t.isFlatArgTy = true) →
        CallArgsToAbs krate opaqueAdts Ω_in τs vs A P →
        ∀ ℓ_r v, v ∈ vs → symValContainsBorrowShrLeaf ℓ_r v →
          ℓ_r ∈ erasedShrBorrowLoansList τs vs ∨ ∃ ρ τ_b, .borrowShr ℓ_r τ_b ∈ A ρ
    | _, _, _, _, _, .nil, _, _, hm, _ => by cases hm
    | _, _, _, _, hfl, .cons hhd htl, ℓ_r, u, hm, hs => by
      rcases List.mem_cons.mp hm with rfl | hus
      · rcases call_callArgToAbs_shrLeaf_cov (hfl _ (.head _)) hhd ℓ_r hs with h1 | ⟨ρ, τ_b, h2⟩
        · exact Or.inl (by simp [erasedShrBorrowLoansList, h1])
        · exact Or.inr ⟨ρ, τ_b, by simp [h2]⟩
      · rcases call_callArgsToAbs_shrLeaf_cov (fun t ht => hfl t (.tail _ ht)) htl ℓ_r u hus hs with h1 | ⟨ρ, τ_b, h2⟩
        · exact Or.inl (by simp [erasedShrBorrowLoansList, h1])
        · exact Or.inr ⟨ρ, τ_b, by simp [h2]⟩
  termination_by τs => (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; try omega
end

mutual
  /-- Stage 3 core mutual induction: `CallArgToAbs` / `CallArgsToAbs` constructs the minimal
      `CallBindCursor` prefix in front of any tail cursor `cur_tl`, consuming `CallArgVal{,List}Res`
      into `ownCallVal{,List}Core`, `CallArgsShrInWand`, `WireSlotBag` (`A_in` `absOutKeys`)
      back-builders, and exact `stateShrFracSumPhys` conservation across `F_arg` / `fs_in`.
      Also records `(S.get? (L ℓ)).isSome = true` and `fs_in` `.shr`/`.none` lockstep pairing
      for Phase-2 `CallShrWandsBag` construction. -/
  theorem callArgToAbs_build_step
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
      (U : LLBC.Loan → Option Nat) (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
      {opaqueAdts : List TypeDeclId} {Ω_in : SymState}
      (hook : CallArgCompoundHook opaqueAdts env ctx bridge L Γ Γ_symB S γt Ω_in)
      (regs : List RegionVar) (hregs_nd : regs.Nodup)
      (cur_tl : CallBindCursor T GF Eff pc)
      {τ : SymTy} {v : SymVal} {A_in P_in : RegionVar → List AbsProjEntry}
      (hallow : hook.allowed τ)
      (habs : CallArgToAbs env.krate opaqueAdts Ω_in τ v A_in P_in)
      (hregs_sub : ∀ ρ, A_in ρ ≠ [] → ρ ∈ regs)
      (F_arg : BorShrFracMap) (a_l1 : ctx.carrier τ) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) :
      CallArgValRes env ctx bridge L Γ Γ_symB S γt loanTy? U F_arg v τ a_l1 mv ty_mr ⊢@{IProp GF}
        ∃ (cur_d : CallBindCursor T GF Eff pc) (fs_in : RegionVar → List AbsEntryFrac),
          ⌜(∀ ρ, (A_in ρ).length = (fs_in ρ).length) ∧
           (∀ ρ, (cur_d.mutBinds ρ).length = ((A_in ρ).flatMap absOutKeysOfEntry).length) ∧
           (∀ ρ, cur_d.nestedMutBinds ρ = [] ∧ cur_d.compoundShrBinds ρ = [] ∧
             cur_d.projMutBinds ρ = [] ∧ cur_d.nestedProjMutBinds ρ = []) ∧
           (∀ ρ e, e ∈ A_in ρ → (∀ σ, ovsAbsEntryContainsSymB e σ = false) ∧
             (∀ σ t R, e ≠ .projBorrows σ t R) ∧ (∀ ℓ sn, e ≠ .loanShr ℓ sn) ∧
             (∀ ℓ ty, e ≠ .loanMut ℓ ty) ∧
             (∀ ℓ τ_b, e = .borrowShr ℓ τ_b → (S.get? (L ℓ)).isSome = true) ∧
             (∀ ℓ v_b, e = .borrowMut ℓ v_b → ∃ τ_b, v_b = .ignored τ_b ∧ τ_b.hasBorrows = false ∧
               (ℓ, τ_b) ∈ callArgMutLoans τ v ∧ (∀ e_sl, ovsStripPatternsCore τ_b = .slice e_sl → U (L ℓ) = none))) ∧
           (∀ ρ e f, (e, f) ∈ (A_in ρ).zip (fs_in ρ) →
             (∀ ℓ τ_b, e = .borrowShr ℓ τ_b → ∃ q, f = .shr q) ∧
             (∀ ℓ v_b, e = .borrowMut ℓ v_b → f = .none)) ∧
           (∀ b ∈ cur_d.shrBinds .erased, ∃ ℓ ∈ erasedShrBorrowLoans τ v, b.loan = L ℓ) ∧
           (∀ ρ, ∀ b ∈ cur_d.mutBinds ρ, ∃ p ∈ callArgMutLoans τ v, b.loan = L p.1 ∧ b.innerTy.eraseSlotTy = p.2.eraseSlotTy) ∧
           (∀ ρ, (((A_in ρ).flatMap absOutKeysOfEntry).map Prod.fst) = callDirectMutKeysAt ρ τ v) ∧
           (∀ (ownsSnap : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
             (∀ ℓ ∈ erasedShrBorrowLoans τ v, L₀ ℓ ≠ ℓ_p) →
             (regs.map fun ρ => absEntriesShrFracSum ownsSnap L₀ (A_in ρ) (fs_in ρ) ℓ_p).sum =
               valShrFracSum ownsSnap L₀ F_arg ℓ_p v) ∧
           popCallValBindsVal ctx OpaqueBorrowAdtSpec.empty γt false τ a_l1
             (cur_d.append cur_tl) = (true, cur_tl)⌝ ∗
          ownCallValCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false τ a_l1 mv ty_mr
            (cur_d.append cur_tl) ∗
          ([∗list] _b ∈ cur_d.shrBinds .erased, emp) ∗
          ([∗list] ρ ∈ regs, ⌜ρ ≠ .erased⌝ -∗
            (([∗list] b ∈ cur_d.shrBinds ρ,
                (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u) -∗
              InterpAbsEntriesF env L Γ Γ_symB S γt (A_in ρ) (fs_in ρ))) ∗
          ([∗list] ρ ∈ regs,
            ∀ (m_out : SlotValMap ctx) (a_slots : List (Σ t : SymTy, ctx.carrier t))
              (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)),
            ⌜ρ ≠ .erased ∧ CallArgsSlotMatchesMap ctx m_out ((A_in ρ).flatMap absOutKeysOfEntry) a_slots⌝ -∗
            OwnMutBindSlotsExact env ctx bridge γt (cur_d.mutBinds ρ) a_slots
              shrPool (fun _ _ _ _ => iprop(emp)) OpaqueBorrowAdtSpec.empty -∗
            WireSlotBag env ctx bridge L γt slotRes U ((A_in ρ).flatMap absOutKeysOfEntry) m_out) := by
    cases habs with
    | plain hnoBor hnoLB _ =>
      have hnlb := call_hasNoLoansOrBorrows_split hnoLB
      rw [CallArgValRes.eq_def]; simp only [hnoBor, Bool.not_false, ↓reduceIte]
      iintro Hval
      iexists {}, (fun _ => [])
      isplitr
      · ipureintro; refine ⟨fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
          fun _ _ h => (by cases h),
          fun _ _ _ h => (by cases h),
          fun _ h => (by cases h),
          fun _ _ h => (by cases h),
          fun ρ => (by simp [call_callDirectMutKeysAt_hasBorrows_false ρ _ v hnoBor]),
          fun ownsSnap L₀ ℓ_p _ => (by
            rw [call_rat_sum_map_zero regs _ (fun _ _ => by simp [absEntriesShrFracSum]),
              call_valShrFracSum_zero_of_noLB ownsSnap L₀ ℓ_p F_arg v hnlb.1 hnlb.2]),
          ?_⟩
        exact popCallValBindsVal_borrowFree ctx OpaqueBorrowAdtSpec.empty γt false _ a_l1 cur_tl hnoBor
      isplitl [Hval]
      · rw [callArgs_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ hnoBor]
        iexact Hval
      isplitr; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      isplitr
      · iapply (call_bigSepL_of_mem fun _ _ => by iintro %_ _; iapply (InterpAbsEntriesF_nil env L Γ Γ_symB S γt).mpr; itrivial)
      · iapply (call_bigSepL_of_mem fun _ _ => by
          iintro %m_out %a_slots %shrPool %⟨_, hmat⟩ _
          cases a_slots with | cons _ _ => cases hmat | nil => simp; exact .rfl)
    | @sharedStatic τ_in ty' ℓ hnoBor _heq =>
      rw [CallArgValRes.eq_def]; dsimp only
      have hb_ref : (SymTy.ref .erased τ_in .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
      simp only [hb_ref, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnoBor, Bool.not_false]
      dsimp only [ShrPinBindable]
      iintro ⟨%q, %hFq, Htok, Hbind⟩
      icases Hbind $$ %q Htok with ⟨%b, %H_in, %hres, %hH, %⟨h_ity, h_bl, rfl, rfl, hal, hrel, _⟩, #Haddr, Hshr, #Hinb, _⟩
      let cur_d : CallBindCursor T GF Eff pc := { shrBinds := fun r => if r == .erased then [b] else [] }
      iexists cur_d, (fun _ => [])
      isplitr
      · ipureintro; refine ⟨fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
          fun _ _ h => (by cases h),
          fun _ _ _ h => (by cases h),
          fun b_e hb_e => (by
            simp only [cur_d, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hb_e
            subst hb_e; exact ⟨ℓ, by simp [erasedShrBorrowLoans], h_bl⟩),
          fun _ _ h => (by cases h),
          fun ρ => (by rw [callDirectMutKeysAt.eq_def]; rfl),
          fun ownsSnap L₀ ℓ_p hdisj => (by
            rw [call_rat_sum_map_zero regs _ (fun _ _ => by simp [absEntriesShrFracSum])]
            rw [valShrFracSum.eq_def]; dsimp only
            split
            · rename_i heq_L
              exact absurd (beq_iff_eq.mp heq_L) (hdisj ℓ (by simp [erasedShrBorrowLoans]))
            · rfl),
          ?_⟩
        rw [popCallValBindsVal_ref_shr_borrowFree ctx OpaqueBorrowAdtSpec.empty γt false .erased _ a_l1 _ hnoBor]
        rw [popCallShrBind_append_single]; rfl
      isplitl [Hshr]
      · rw [callArgs_ownCallValCore_ref_shr env ctx bridge γt .erased _ a_l1 _ _ _ hnoBor]
        rw [popCallShrBind_append_single]; dsimp only
        split
        · rename_i hnone; rw [hres] at hnone; cases hnone
        · rename_i H_in_1 hres_1
          have hH_eq : H_in_1 = H_in := Option.some.inj (hres_1.symm.trans hres)
          subst H_in_1
          iexists hH; isplitr; · ipureintro; exact ⟨rfl, rfl, hal, by rw [h_ity], by rwa [h_ity], hrel⟩
          iframe Haddr Hshr; rw [hH]; iexact Hinb
      isplitr
      · simp only [cur_d, beq_self_eq_true, ↓reduceIte]
        iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; itrivial
      isplitr
      · iapply (call_bigSepL_of_mem fun ρ _ => by
          iintro %hne _; simp [cur_d, beq_false_of_ne hne]
          iapply (InterpAbsEntriesF_nil env L Γ Γ_symB S γt).mpr; itrivial)
      · iapply (call_bigSepL_of_mem fun _ _ => by
          iintro %m_out %a_slots %shrPool %⟨_, hmat⟩ _
          cases a_slots with | cons _ _ => cases hmat | nil => simp; exact .rfl)
    | @shared ρ τ_in ty' ℓ hne hnoBor _heq =>
      rw [CallArgValRes.eq_def]; dsimp only
      have hb_ref : (SymTy.ref ρ τ_in .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
      simp only [hb_ref, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnoBor, Bool.not_false]
      dsimp only [ShrPinBindable]
      cases hS_pin : S.get? (L ℓ) with
      | none => iintro ⟨%q, %hFq, %hf, _⟩; cases hf
      | some e_pin =>
        have hS_tok : (S.get? (L ℓ)).isSome = true := by simp [hS_pin]
        iintro ⟨%q, %hFq, Htok, Hbind⟩
        icases Hbind $$ %q Htok with
          ⟨%b, %H_in, %hres, %hH, %⟨h_ity, _h_bl, rfl, rfl, hal, hrel, _⟩, #Haddr, Hshr, #Hinb, Hfold⟩
        let cur_d : CallBindCursor T GF Eff pc := { shrBinds := fun r => if r == ρ then [b] else [] }
        let fs_in : RegionVar → List AbsEntryFrac := fun r => if r == ρ then [.shr q] else []
        have hρ_mem : ρ ∈ regs := hregs_sub ρ (by simp)
        iexists cur_d, fs_in
        isplitr
        · ipureintro; refine ⟨fun r => (by dsimp only [fs_in]; split <;> rfl), fun r => (by
              dsimp only [cur_d]; split <;> simp [absOutKeysOfEntry_borrowShr]),
            fun _ => ⟨rfl, rfl, rfl, rfl⟩,
            fun r e he => (by
              by_cases hrr : r = ρ
              · subst hrr; simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at he; subst he
                exact ⟨fun _ => rfl, fun _ _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                  fun ℓ' _ heq_b => (by injection heq_b with hl'; subst hl'; exact hS_tok),
                  fun _ _ h => (by cases h)⟩
              · simp [beq_false_of_ne hrr] at he),
            fun r e f hef => (by
              by_cases hrr : r = ρ
              · subst hrr; simp only [fs_in, beq_self_eq_true, ↓reduceIte, List.zip_cons_cons,
                  List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hef
                rcases hef with ⟨rfl, rfl⟩
                exact ⟨fun _ _ _ => ⟨q, rfl⟩, fun _ _ h => (by cases h)⟩
              · simp [fs_in, beq_false_of_ne hrr] at hef),
            fun b_e hb_e => (by simp [cur_d, beq_false_of_ne hne.symm] at hb_e),
            fun _ _ h => (by cases h),
            fun r => (by rw [callDirectMutKeysAt.eq_def]; by_cases hrr : r = ρ <;> simp [hrr, absOutKeysOfEntry]),
            fun ownsSnap L₀ ℓ_p _ => (by
              have heq1 : (regs.map fun r => absEntriesShrFracSum ownsSnap L₀ (if r == ρ then [.borrowShr ℓ τ_in] else []) (fs_in r) ℓ_p) =
                  regs.map fun r => if r == ρ then (if L₀ ℓ == ℓ_p then q.val else 0) else 0 := by
                apply List.map_congr_left; intro r _; dsimp only [fs_in]
                by_cases hrr : r = ρ
                · subst hrr; simp [absEntriesShrFracSum, absEntryFracVal]
                · simp [beq_false_of_ne hrr, absEntriesShrFracSum]
              rw [heq1, call_rat_sum_map_singleton_reg regs ρ _ hregs_nd hρ_mem, valShrFracSum.eq_def]
              dsimp only; rw [hFq]; rfl),
            ?_⟩
          rw [popCallValBindsVal_ref_shr_borrowFree ctx OpaqueBorrowAdtSpec.empty γt false ρ τ_in a_l1 _ hnoBor]
          rw [popCallShrBind_append_single]; rfl
        isplitl [Hshr]
        · rw [callArgs_ownCallValCore_ref_shr env ctx bridge γt ρ τ_in a_l1 _ _ _ hnoBor]
          rw [popCallShrBind_append_single]; dsimp only
          split
          · rename_i hnone; rw [hres] at hnone; cases hnone
          · rename_i H_in_1 hres_1
            have hH_eq : H_in_1 = H_in := Option.some.inj (hres_1.symm.trans hres)
            subst H_in_1
            iexists hH; isplitr; · ipureintro; exact ⟨rfl, rfl, hal, by rw [h_ity], by rwa [h_ity], hrel⟩
            iframe Haddr Hshr; rw [hH]; iexact Hinb
        isplitr
        · simp only [cur_d, beq_false_of_ne hne.symm, Bool.false_eq_true, ↓reduceIte]
          iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        isplitl [Hfold]
        · iapply (call_bigSepL_single_elem ρ
            iprop((b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u -∗ e_pin.tokOf γt q (L ℓ))
            (fun r => iprop(⌜r ≠ .erased⌝ -∗ ([∗list] b ∈ cur_d.shrBinds r,
                (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u) -∗
              InterpAbsEntriesF env L Γ Γ_symB S γt (if r == ρ then [.borrowShr ℓ τ_in] else []) (fs_in r)))
            (by
              iintro Hfold' %_
              simp only [cur_d, fs_in, beq_self_eq_true, ↓reduceIte]
              iintro Hret
              icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hret with ⟨⟨#Ha1, Hs1⟩, _⟩
              ihave Htok' := Hfold' $$ [Ha1 Hs1]; · iframe Ha1 Hs1
              iapply (InterpAbsEntriesF_cons env L Γ Γ_symB S γt (.borrowShr ℓ τ_in) [] (.shr q) []).mpr
              isplitl [Htok']
              · unfold InterpAbsEntryF; dsimp only; rw [hS_pin]; iexact Htok'
              · iapply (InterpAbsEntriesF_nil env L Γ Γ_symB S γt).mpr; itrivial)
            (fun r hne_r => by
              iintro %_ _; simp only [fs_in, beq_false_of_ne hne_r, Bool.false_eq_true, ↓reduceIte]
              iapply (InterpAbsEntriesF_nil env L Γ Γ_symB S γt).mpr; itrivial) regs hregs_nd)
          iexact Hfold
        · iapply (call_bigSepL_of_mem fun r _ => by
            iintro %m_out %a_slots %shrPool %⟨_, hmat⟩ _
            by_cases hrr : r = ρ
            · subst hrr
              simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, absOutKeysOfEntry_borrowShr] at hmat ⊢
              cases a_slots with | cons _ _ => exact False.elim hmat | nil => simp only [WireSlotBag_nil]; itrivial
            · simp only [beq_false_of_ne hrr, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil] at hmat ⊢
              cases a_slots with | cons _ _ => exact False.elim hmat | nil => simp only [WireSlotBag_nil]; itrivial)
    | @«mut» ρ τ_in ℓ v_in hne hnoBor hclean _ =>
      rw [CallArgValRes.eq_def]; dsimp only
      have hb_ref : (SymTy.ref ρ τ_in .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
      simp only [hb_ref, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnoBor, Bool.not_false]
      split
      · iintro %hf; cases hf
      · rename_i H_in hres
        iintro ⟨%p_in, %v_llbc_in, %a_hi, %⟨rfl, rfl, hal, hU_none, hrel⟩, #Haddr, Hhi, #Hinb⟩
        let b : MutPlaceBind T GF Eff pc := { innerTy := τ_in, H_in := H_in, place := p_in, loan := L ℓ }
        let cur_d : CallBindCursor T GF Eff pc := { mutBinds := fun r => if r == ρ then [b] else [] }
        let fs_in : RegionVar → List AbsEntryFrac := fun r => if r == ρ then [.none] else []
        iexists cur_d, fs_in
        isplitr
        · ipureintro; refine ⟨fun r => (by dsimp only [fs_in]; split <;> rfl), fun r => (by
            dsimp only [cur_d]; split <;> simp [absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?]), fun _ => ⟨rfl, rfl, rfl, rfl⟩,
            fun r e he => (by
              by_cases hrr : r = ρ
              · subst hrr; simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at he; subst he
                exact ⟨fun _ => by simp [ovsAbsEntryContainsSymB, SymVal.containsSymB],
                  fun _ _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                  fun _ _ h => (by cases h),
                  fun ℓ' v_b heq => (by
                    injection heq with h1 h2; subst h1 h2
                    exact ⟨τ_in, rfl, hnoBor, by simp [callArgMutLoans], fun e_sl hsl => by simpa [hsl] using hU_none⟩)⟩
              · simp [beq_false_of_ne hrr] at he),
            fun r e f hef => (by
              by_cases hrr : r = ρ
              · subst hrr; simp only [fs_in, beq_self_eq_true, ↓reduceIte, List.zip_cons_cons,
                  List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hef
                rcases hef with ⟨rfl, rfl⟩
                exact ⟨fun _ _ h => (by cases h), fun _ _ _ => rfl⟩
              · simp [fs_in, beq_false_of_ne hrr] at hef),
            fun b_e hb_e => (by cases hb_e),
            fun r_b b_e hb_e => (by
              by_cases hrr : r_b = ρ
              · subst hrr; simp only [cur_d, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hb_e
                subst hb_e; exact ⟨(ℓ, τ_in), by simp [callArgMutLoans], rfl, rfl⟩
              · simp [cur_d, beq_false_of_ne hrr] at hb_e),
            fun r => (by
              rw [callDirectMutKeysAt.eq_def]
              by_cases hrr : r = ρ
              · subst hrr; simp [absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?]
              · simp [beq_false_of_ne hrr, beq_false_of_ne (Ne.symm hrr)]),
            fun ownsSnap L₀ ℓ_p _ => (by
              rw [call_rat_sum_map_zero regs _ (fun r _ => by
                  dsimp only [fs_in]; by_cases hrr : r = ρ <;> simp [hrr, absEntriesShrFracSum, absEntryFracVal]),
                valShrFracSum.eq_def]; dsimp only
              rw [call_valShrFracSum_zero_of_noLB ownsSnap L₀ ℓ_p F_arg.atInner v_in hclean.1 hclean.2]),
            ?_⟩
          rw [popCallValBindsVal_ref_mut_borrowFree ctx OpaqueBorrowAdtSpec.empty γt false ρ τ_in a_l1 _ hne hnoBor]
          rw [popCallMutBind_append_single]
        isplitl [Hhi]
        · rw [callArgs_ownCallValCore_ref_mut env ctx bridge γt ρ τ_in a_l1 _ _ _ hne hnoBor]
          rw [popCallMutBind_append_single]; dsimp only [b]
          split
          · rename_i hnone; rw [hres] at hnone; cases hnone
          · rename_i H_in_1 hres_1
            have hH_eq : H_in_1 = H_in := Option.some.inj (hres_1.symm.trans hres)
            subst H_in_1
            iexists v_llbc_in, a_hi
            isplitr; · ipureintro; exact ⟨rfl, rfl, hal, rfl, hnoBor, rfl, hrel⟩
            iframe Haddr Hhi Hinb
        isplitr; · dsimp only [cur_d]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        isplitr
        · iapply (call_bigSepL_of_mem fun r _ => by
            iintro %_ _
            by_cases hrr : r = ρ
            · subst hrr; simp only [fs_in, beq_self_eq_true, ↓reduceIte]
              iapply (InterpAbsEntriesF_cons env L Γ Γ_symB S γt (.borrowMut ℓ (.ignored τ_in)) [] .none []).mpr
              isplitr; · unfold InterpAbsEntryF; ipureintro; rfl
              · iapply (InterpAbsEntriesF_nil env L Γ Γ_symB S γt).mpr; itrivial
            · simp only [fs_in, beq_false_of_ne hrr, Bool.false_eq_true, ↓reduceIte]
              iapply (InterpAbsEntriesF_nil env L Γ Γ_symB S γt).mpr; itrivial)
        · iapply (call_bigSepL_single_elem ρ iprop(True)
            (fun r => iprop(∀ (m_out : SlotValMap ctx) (a_slots : List (Σ t : SymTy, ctx.carrier t))
                (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)),
              ⌜r ≠ .erased ∧ CallArgsSlotMatchesMap ctx m_out
                  ((if r == ρ then [.borrowMut ℓ (.ignored τ_in)] else []).flatMap absOutKeysOfEntry) a_slots⌝ -∗
              OwnMutBindSlotsExact env ctx bridge γt (cur_d.mutBinds r) a_slots
                shrPool (fun _ _ _ _ => iprop(emp)) OpaqueBorrowAdtSpec.empty -∗
              WireSlotBag env ctx bridge L γt slotRes U
                ((if r == ρ then [.borrowMut ℓ (.ignored τ_in)] else []).flatMap absOutKeysOfEntry) m_out))
            (by
              iintro _ %m_out %a_slots %shrPool %⟨_, hmat⟩ Hmut
              simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?, Option.toList_some,
                List.map_cons, List.map_nil] at hmat ⊢
              cases a_slots with | nil => exact False.elim hmat | cons s sl => cases sl with
              | cons _ _ => exact False.elim hmat.2.2
              | nil =>
                rcases s with ⟨τ_s, a_s⟩; rcases hmat with ⟨hτ_s_eq, hget_m, _⟩; subst hτ_s_eq
                iapply (WireSlotBag_cons env ctx bridge L γt slotRes (.loan ℓ, τ_s) [] m_out).mpr
                isplitl [Hmut]
                · irevert Hmut; simp only [cur_d, beq_self_eq_true, ↓reduceIte, OwnMutBindSlotsExact, OwnMutBindPlace]
                  dsimp only [b]
                  split
                  · rename_i H_in_1 hres_1
                    have hH_eq : H_in_1 = H_in := Option.some.inj (hres_1.symm.trans hres)
                    subst H_in_1
                    simp only [↓reduceDIte, cast_eq]
                    iintro ⟨⟨%v_out, %a_hi_out, %⟨_, hrel_out⟩, #Ha_out, Hhi_out, _⟩, _⟩
                    have hbr_s : SlotCarrierBridgeRel env ctx bridge τ_s a_s := fun H' hres' => by
                      rw [hres] at hres'; cases hres'; exact ⟨a_hi_out, hrel_out⟩
                    unfold SlotResEntry; iexists a_s
                    isplitr; · ipureintro; exact ⟨hget_m, hbr_s⟩
                    iapply (LoanMutSlotPayload_of_hiLoanMutTok env ctx bridge L γt slotRes U ℓ τ_s a_s hres a_hi_out hrel_out hU_none)
                    iapply hiLoanMutTok_of_ownHiPlace H_in γt (L ℓ) p_in a_hi_out v_out $$ Ha_out Hhi_out
                  · rename_i hnone; rw [hres] at hnone; cases hnone
                · rw [WireSlotBag_nil]; itrivial)
            (fun r hne_r => by
              iintro %m_out %a_slots %shrPool %⟨_, hmat⟩ _
              simp only [beq_false_of_ne hne_r, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil] at hmat ⊢
              cases a_slots with | cons _ _ => exact False.elim hmat | nil => simp only [WireSlotBag_nil]; itrivial) regs hregs_nd); itrivial
    | @pattern τ_b pat v' A_b P_b hbor hinner =>
      rw [CallArgValRes.eq_def]; dsimp only
      have hbp : (SymTy.pattern τ_b pat).hasBorrows = true := by simpa [SymTy.hasBorrows] using hbor
      simp only [hbp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      iintro Hval
      icases callArgToAbs_build_step env ctx bridge L Γ Γ_symB S γt slotRes U loanTy?
          hook regs hregs_nd cur_tl (hook.allowed_pattern hallow) hinner hregs_sub F_arg (cast (ctx.carrier_pattern τ_b pat) a_l1) mv ty_mr $$ Hval with
        ⟨%cur_d, %fs_in, %⟨hlen, hmut_len, hflat_d, hno_sym, hzip_in, her_b, hmut_b, hkeys_d, hsum, hpop⟩, Hown, Her, Hshr, HmutB⟩
      iexists cur_d, fs_in
      isplitr
      · ipureintro; refine ⟨hlen, hmut_len, hflat_d, fun ρ e he => (by
          have ⟨h1, h2, h3, h4, h5, h6⟩ := hno_sym ρ e he
          exact ⟨h1, h2, h3, h4, h5, fun ℓ v_b heq => by
            obtain ⟨τ_b, rfl, hnb_b, hm_b, hU_b⟩ := h6 ℓ v_b heq
            exact ⟨τ_b, rfl, hnb_b, by simpa [callArgMutLoans] using hm_b, hU_b⟩⟩),
          hzip_in,
          fun b_e hb_e => (by
            obtain ⟨ℓ, hℓ, hb⟩ := her_b b_e hb_e
            exact ⟨ℓ, by simpa [erasedShrBorrowLoans] using hℓ, hb⟩),
          fun r_b b_e hb_e => (by
            obtain ⟨p, hp, h1, h2⟩ := hmut_b r_b b_e hb_e
            exact ⟨p, by simpa [callArgMutLoans] using hp, h1, h2⟩),
          fun r => (by rw [hkeys_d r]; symm; rw [callDirectMutKeysAt.eq_def]),
          fun ownsSnap L₀ ℓ_p hdisj => hsum ownsSnap L₀ ℓ_p (fun ℓ h => hdisj ℓ (by simpa [erasedShrBorrowLoans] using h)), ?_⟩
        rw [popCallValBindsVal.eq_def]; simp only [hbp, Bool.not_true, Bool.false_eq_true,
          Option.isSome_none, Bool.false_and, ↓reduceIte]
        exact hpop
      isplitl [Hown]
      · rw [callArgs_ownCallValCore_pattern env ctx bridge γt τ_b pat a_l1 mv ty_mr _ hbor]
        iexact Hown
      iframe Her Hshr HmutB
    | @box τ_b v_in A_b P_b hbor hinner =>
      rw [CallArgValRes.eq_def]; dsimp only
      have hbb : (SymTy.box τ_b).hasBorrows = true := by simpa [SymTy.hasBorrows] using hbor
      simp only [hbb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨%p_heap, %bid, %mv_in, %ty_in, %hp, Hbox_pts, Hin⟩
      icases callArgToAbs_build_step env ctx bridge L Γ Γ_symB S γt slotRes U loanTy?
          hook regs hregs_nd cur_tl (hook.allowed_box hallow) hinner hregs_sub F_arg.atInner (cast (ctx.carrier_box τ_b) a_l1) mv_in ty_in $$ Hin with
        ⟨%cur_d, %fs_in, %⟨hlen, hmut_len, hflat_d, hno_sym, hzip_in, her_b, hmut_b, hkeys_d, hsum, hpop⟩, Hown, Her, Hshr, HmutB⟩
      iexists cur_d, fs_in
      isplitr
      · ipureintro; refine ⟨hlen, hmut_len, hflat_d, fun ρ e he => (by
          have ⟨h1, h2, h3, h4, h5, h6⟩ := hno_sym ρ e he
          exact ⟨h1, h2, h3, h4, h5, fun ℓ v_b heq => by
            obtain ⟨τ_b, rfl, hnb_b, hm_b, hU_b⟩ := h6 ℓ v_b heq
            exact ⟨τ_b, rfl, hnb_b, by simpa [callArgMutLoans] using hm_b, hU_b⟩⟩),
          hzip_in,
          fun b_e hb_e => (by
            obtain ⟨ℓ, hℓ, hb⟩ := her_b b_e hb_e
            exact ⟨ℓ, by simpa [erasedShrBorrowLoans] using hℓ, hb⟩),
          fun r_b b_e hb_e => (by
            obtain ⟨p, hp, h1, h2⟩ := hmut_b r_b b_e hb_e
            exact ⟨p, by simpa [callArgMutLoans] using hp, h1, h2⟩),
          fun r => (by rw [hkeys_d r]; symm; rw [callDirectMutKeysAt.eq_def]), fun ownsSnap L₀ ℓ_p hdisj => (by
          rw [valShrFracSum.eq_def]; exact hsum ownsSnap L₀ ℓ_p (fun ℓ h => hdisj ℓ (by simpa [erasedShrBorrowLoans] using h))), ?_⟩
        rw [popCallValBindsVal.eq_def]; simp only [hbb, Bool.not_true, Bool.false_eq_true,
          Option.isSome_none, Bool.false_and, ↓reduceIte]
        exact hpop
      isplitl [Hbox_pts Hown]
      · rw [callArgs_ownCallValCore_box env ctx bridge γt τ_b a_l1 mv ty_mr _ hbor]
        iexists p_heap, bid, mv_in, ty_in
        isplitr; · ipureintro; exact hp
        iframe Hbox_pts Hown
      iframe Her Hshr HmutB
    | @tuple τs vs A_t P_t hlist =>
      by_cases hbt : (SymTy.tuple τs).hasBorrows = true
      · rw [CallArgValRes.eq_def]; dsimp only
        simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hmr : mrTupleParts? mv ty_mr with
        | none => iintro %hf; cases hf
        | some mrParts =>
          iintro ⟨%hlen_mr, Hlist⟩
          icases callArgsToAbs_build_list_step env ctx bridge L Γ Γ_symB S γt slotRes U loanTy?
              hook regs hregs_nd cur_tl (hook.allowed_tuple hallow) hlist hregs_sub (fun i => F_arg.atIdx i) 0
              (unpackRightProd ctx τs (cast (ctx.carrier_tuple τs) a_l1)) mrParts $$ Hlist with
            ⟨%cur_d, %fs_in, %⟨hlen, hmut_len, hflat_d, hno_sym, hzip_in, her_b, hmut_b, hkeys_d, hsum, hpop⟩, HownL, Her, Hshr, HmutB⟩
          iexists cur_d, fs_in
          isplitr
          · ipureintro; refine ⟨hlen, hmut_len, hflat_d, fun ρ e he => (by
              have ⟨h1, h2, h3, h4, h5, h6⟩ := hno_sym ρ e he
              exact ⟨h1, h2, h3, h4, h5, fun ℓ v_b heq => by
                obtain ⟨τ_b, rfl, hnb_b, hm_b, hU_b⟩ := h6 ℓ v_b heq
                exact ⟨τ_b, rfl, hnb_b, by simpa [callArgMutLoans] using hm_b, hU_b⟩⟩),
              hzip_in,
              fun b_e hb_e => (by
                obtain ⟨ℓ, hℓ, hb⟩ := her_b b_e hb_e
                exact ⟨ℓ, by simpa [erasedShrBorrowLoans] using hℓ, hb⟩),
              fun r_b b_e hb_e => (by
                obtain ⟨p, hp, h1, h2⟩ := hmut_b r_b b_e hb_e
                exact ⟨p, by simpa [callArgMutLoans] using hp, h1, h2⟩),
              fun r => (by rw [hkeys_d r]; symm; rw [callDirectMutKeysAt.eq_def]; exact call_callDirectMutKeysAtList_eq_zip r τs vs),
              fun ownsSnap L₀ ℓ_p hdisj => (by
              rw [valShrFracSum.eq_def]; dsimp only; rw [valShrFracSumList_eq_callArgListShrFracSum]
              exact hsum ownsSnap L₀ ℓ_p (fun ℓ h => hdisj ℓ (by simpa [erasedShrBorrowLoans] using h))), ?_⟩
            rw [popCallValBindsVal.eq_def]; simp only [hbt, Bool.not_true, Bool.false_eq_true,
              Option.isSome_none, Bool.false_and, ↓reduceIte]
            exact hpop
          isplitl [HownL]
          · rw [callArgs_ownCallValCore_tuple env ctx bridge γt τs a_l1 mv ty_mr _ hbt, hmr]
            simp only [hlen_mr, ↓reduceDIte]; iexact HownL
          iframe Her Hshr HmutB
      · have hnb : (SymTy.tuple τs).hasBorrows = false := Bool.eq_false_iff.mpr hbt
        have hnil := (callArgToAbs_hasBorrows_false hnb (.tuple hlist)).1
        have hnlb := call_hasNoLoansOrBorrows_split (call_callArgToAbs_hasBorrows_false_noLB hnb (.tuple hlist))
        rw [CallArgValRes.eq_def]; simp only [hnb, Bool.not_false, ↓reduceIte]
        iintro Hval
        iexists {}, (fun _ => [])
        isplitr
        · ipureintro
          refine ⟨fun ρ => (by simp [hnil ρ]), fun ρ => (by simp [hnil ρ]), fun _ => ⟨rfl, rfl, rfl, rfl⟩,
            fun ρ e he => (by simp [hnil ρ] at he),
            fun ρ e f hef => (by simp [hnil ρ] at hef),
            fun _ h => (by cases h),
            fun _ _ h => (by cases h),
            fun r => (by simp [hnil r, call_callDirectMutKeysAt_hasBorrows_false r _ (.tuple vs) hnb]),
            fun ownsSnap L₀ ℓ_p _ => (by
              rw [call_rat_sum_map_zero regs _ (fun r _ => by simp [hnil r, absEntriesShrFracSum]),
                call_valShrFracSum_zero_of_noLB ownsSnap L₀ ℓ_p F_arg (.tuple vs) hnlb.1 hnlb.2]),
            ?_⟩
          exact popCallValBindsVal_borrowFree ctx OpaqueBorrowAdtSpec.empty γt false _ a_l1 cur_tl hnb
        isplitl [Hval]
        · rw [callArgs_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ hnb]; iexact Hval
        isplitr; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
        isplitr
        · iapply (call_bigSepL_of_mem fun ρ _ => by
            iintro %_ _; rw [hnil ρ]; iapply (InterpAbsEntriesF_nil env L Γ Γ_symB S γt).mpr; itrivial)
        · iapply (call_bigSepL_of_mem fun ρ _ => by
            iintro %m_out %a_slots %shrPool %⟨_, hmat⟩ _
            rw [hnil ρ] at hmat ⊢
            cases a_slots with | cons _ _ => cases hmat | nil => simp; exact .rfl)
    | sharedUnfold hne hbor hunf heq hfind ht hread hinner =>
      exact False.elim (hook.onSharedUnfold hne hbor hunf heq hfind ht hread hinner hallow)
    | refMutNestedSym hne hbor _ _ _ _ _ =>
      exact False.elim (hook.onRefMutNestedSym hne hbor hallow)
    | symProj hbor hflat hhead _ _ =>
      exact False.elim (hook.onSymProj hbor hflat hhead hallow)
  termination_by (sizeOf τ, 0)

  theorem callArgsToAbs_build_list_step
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
      (U : LLBC.Loan → Option Nat) (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
      {opaqueAdts : List TypeDeclId} {Ω_in : SymState}
      (hook : CallArgCompoundHook opaqueAdts env ctx bridge L Γ Γ_symB S γt Ω_in)
      (regs : List RegionVar) (hregs_nd : regs.Nodup)
      (cur_tl : CallBindCursor T GF Eff pc)
      {τs : List SymTy} {vs : List SymVal} {A_in P_in : RegionVar → List AbsProjEntry}
      (hallow : ∀ t ∈ τs, hook.allowed t)
      (habs : CallArgsToAbs env.krate opaqueAdts Ω_in τs vs A_in P_in)
      (hregs_sub : ∀ ρ, A_in ρ ≠ [] → ρ ∈ regs)
      (getF : Nat → BorShrFracMap) (k : Nat)
      (as_l1 : List (Σ t : SymTy, ctx.carrier t)) (mrs : List (MrValue × _root_.MiniRust.Ty)) :
      CallArgValListRes env ctx bridge L Γ Γ_symB S γt loanTy? U getF k vs τs as_l1 mrs ⊢@{IProp GF}
        ∃ (cur_d : CallBindCursor T GF Eff pc) (fs_in : RegionVar → List AbsEntryFrac),
          ⌜(∀ ρ, (A_in ρ).length = (fs_in ρ).length) ∧
           (∀ ρ, (cur_d.mutBinds ρ).length = ((A_in ρ).flatMap absOutKeysOfEntry).length) ∧
           (∀ ρ, cur_d.nestedMutBinds ρ = [] ∧ cur_d.compoundShrBinds ρ = [] ∧
             cur_d.projMutBinds ρ = [] ∧ cur_d.nestedProjMutBinds ρ = []) ∧
           (∀ ρ e, e ∈ A_in ρ → (∀ σ, ovsAbsEntryContainsSymB e σ = false) ∧
             (∀ σ t R, e ≠ .projBorrows σ t R) ∧ (∀ ℓ sn, e ≠ .loanShr ℓ sn) ∧
             (∀ ℓ ty, e ≠ .loanMut ℓ ty) ∧
             (∀ ℓ τ_b, e = .borrowShr ℓ τ_b → (S.get? (L ℓ)).isSome = true) ∧
             (∀ ℓ v_b, e = .borrowMut ℓ v_b → ∃ τ_b, v_b = .ignored τ_b ∧ τ_b.hasBorrows = false ∧
               (ℓ, τ_b) ∈ callArgMutLoansList τs vs ∧ (∀ e_sl, ovsStripPatternsCore τ_b = .slice e_sl → U (L ℓ) = none))) ∧
           (∀ ρ e f, (e, f) ∈ (A_in ρ).zip (fs_in ρ) →
             (∀ ℓ τ_b, e = .borrowShr ℓ τ_b → ∃ q, f = .shr q) ∧
             (∀ ℓ v_b, e = .borrowMut ℓ v_b → f = .none)) ∧
           (∀ b ∈ cur_d.shrBinds .erased, ∃ ℓ ∈ erasedShrBorrowLoansList τs vs, b.loan = L ℓ) ∧
           (∀ ρ, ∀ b ∈ cur_d.mutBinds ρ, ∃ p ∈ callArgMutLoansList τs vs, b.loan = L p.1 ∧ b.innerTy.eraseSlotTy = p.2.eraseSlotTy) ∧
           (∀ ρ, (((A_in ρ).flatMap absOutKeysOfEntry).map Prod.fst) = (τs.zip vs).flatMap fun (t, v) => callDirectMutKeysAt ρ t v) ∧
           (∀ (ownsSnap : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
             (∀ ℓ ∈ erasedShrBorrowLoansList τs vs, L₀ ℓ ≠ ℓ_p) →
             (regs.map fun ρ => absEntriesShrFracSum ownsSnap L₀ (A_in ρ) (fs_in ρ) ℓ_p).sum =
               callArgListShrFracSum ownsSnap L₀ getF k vs ℓ_p) ∧
           popCallValListBindsVal ctx OpaqueBorrowAdtSpec.empty γt false τs as_l1
             (cur_d.append cur_tl) = (true, cur_tl)⌝ ∗
          ownCallValListCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false τs as_l1 mrs
            (cur_d.append cur_tl) ∗
          ([∗list] _b ∈ cur_d.shrBinds .erased, emp) ∗
          ([∗list] ρ ∈ regs, ⌜ρ ≠ .erased⌝ -∗
            (([∗list] b ∈ cur_d.shrBinds ρ,
                (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u) -∗
              InterpAbsEntriesF env L Γ Γ_symB S γt (A_in ρ) (fs_in ρ))) ∗
          ([∗list] ρ ∈ regs,
            ∀ (m_out : SlotValMap ctx) (a_slots : List (Σ t : SymTy, ctx.carrier t))
              (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)),
            ⌜ρ ≠ .erased ∧ CallArgsSlotMatchesMap ctx m_out ((A_in ρ).flatMap absOutKeysOfEntry) a_slots⌝ -∗
            OwnMutBindSlotsExact env ctx bridge γt (cur_d.mutBinds ρ) a_slots
              shrPool (fun _ _ _ _ => iprop(emp)) OpaqueBorrowAdtSpec.empty -∗
            WireSlotBag env ctx bridge L γt slotRes U ((A_in ρ).flatMap absOutKeysOfEntry) m_out) := by
    cases habs with
    | nil =>
      cases as_l1 with
      | cons _ _ => rw [CallArgValListRes.eq_def]; iintro %hf; cases hf
      | nil =>
        cases mrs with
        | cons _ _ => rw [CallArgValListRes.eq_def]; iintro %hf; cases hf
        | nil =>
          iintro _
          iexists {}, (fun _ => [])
          isplitr
          · ipureintro; refine ⟨fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
              fun _ _ h => (by cases h),
              fun _ _ _ h => (by cases h),
              fun _ h => (by cases h),
              fun _ _ h => (by cases h),
              fun _ => rfl,
              fun ownsSnap L₀ ℓ_p _ => (by
                rw [call_rat_sum_map_zero regs _ (fun _ _ => by simp [absEntriesShrFracSum])]; rfl),
              ?_⟩
            rw [CallBindCursor.empty_append]; exact popCallValListBindsVal_nil _ _ _ _ _
          isplitr; · rw [ownCallValListCore.eq_def]; itrivial
          isplitr; · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
          isplitr
          · iapply (call_bigSepL_of_mem fun _ _ => by iintro %_ _; iapply (InterpAbsEntriesF_nil env L Γ Γ_symB S γt).mpr; itrivial)
          · iapply (call_bigSepL_of_mem fun _ _ => by
              iintro %m_out %a_slots %shrPool %⟨_, hmat⟩ _
              cases a_slots with | cons _ _ => cases hmat | nil => simp; exact .rfl)
    | @cons τ τs v vs Ah Ph At Pt hhd htl =>
      cases as_l1 with
      | nil => rw [CallArgValListRes.eq_def]; iintro %hf; cases hf
      | cons p_hd as' =>
        rcases p_hd with ⟨τ', a_hd⟩
        cases mrs with
        | nil => rw [CallArgValListRes.eq_def]; iintro %hf; cases hf
        | cons m_hd mrs' =>
          rcases m_hd with ⟨mv_hd, ty_hd⟩
          rw [CallArgValListRes.eq_def]; dsimp only
          split
          · rename_i hτ
            subst hτ
            dsimp only [cast_eq]
            have hsub_hd : ∀ ρ, Ah ρ ≠ [] → ρ ∈ regs := fun ρ h =>
              hregs_sub ρ (fun he => h (List.append_eq_nil_iff.mp he).1)
            have hsub_tl : ∀ ρ, At ρ ≠ [] → ρ ∈ regs := fun ρ h =>
              hregs_sub ρ (fun he => h (List.append_eq_nil_iff.mp he).2)
            iintro ⟨Hhd, Htl⟩
            icases callArgsToAbs_build_list_step env ctx bridge L Γ Γ_symB S γt slotRes U loanTy?
                hook regs hregs_nd cur_tl (fun t ht => hallow t (.tail _ ht)) htl hsub_tl getF (k + 1) as' mrs' $$ Htl with
              ⟨%cur_rest, %fs_tl, %⟨hlen_tl, hmut_tl, hflat_tl, hno_sym_tl, hzip_tl, her_tl, hmut_tl_b, hkeys_tl, hsum_tl, hpop_tl⟩, Hown_tl, Her_tl, Hshr_tl, HmutB_tl⟩
            icases callArgToAbs_build_step env ctx bridge L Γ Γ_symB S γt slotRes U loanTy?
                hook regs hregs_nd (cur_rest.append cur_tl) (hallow _ (.head _)) hhd hsub_hd (getF k) a_hd mv_hd ty_hd $$ Hhd with
              ⟨%cur_hd, %fs_hd, %⟨hlen_hd, hmut_hd, hflat_hd, hno_sym_hd, hzip_hd, her_hd, hmut_hd_b, hkeys_hd, hsum_hd, hpop_hd⟩, Hown_hd, Her_hd, Hshr_hd, HmutB_hd⟩
            let cur_d := cur_hd.append cur_rest
            let fs_in : RegionVar → List AbsEntryFrac := fun ρ => fs_hd ρ ++ fs_tl ρ
            iexists cur_d, fs_in
            have hflat_d : ∀ ρ, cur_d.nestedMutBinds ρ = [] ∧ cur_d.compoundShrBinds ρ = [] ∧
                cur_d.projMutBinds ρ = [] ∧ cur_d.nestedProjMutBinds ρ = [] := fun ρ => by
              simp [cur_d, CallBindCursor.append, (hflat_hd ρ).1, (hflat_hd ρ).2.1,
                (hflat_hd ρ).2.2.1, (hflat_hd ρ).2.2.2, (hflat_tl ρ).1, (hflat_tl ρ).2.1,
                (hflat_tl ρ).2.2.1, (hflat_tl ρ).2.2.2]
            isplitr
            · ipureintro
              refine ⟨fun ρ => (by simp [fs_in, hlen_hd ρ, hlen_tl ρ]),
                fun ρ => (by simp [cur_d, CallBindCursor.append, List.flatMap_append, hmut_hd ρ, hmut_tl ρ]),
                hflat_d,
                fun ρ e he => (List.mem_append.mp he).elim
                  (fun h1 => let hh := hno_sym_hd ρ e h1; ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1,
                    fun ℓ vb heq =>
                      let ⟨τb, hvb, hnb_b, hm_b, hU_b⟩ := hh.2.2.2.2.2 ℓ vb heq
                      ⟨τb, hvb, hnb_b, by simp [callArgMutLoansList, hm_b], hU_b⟩⟩)
                  (fun h2 => let hh := hno_sym_tl ρ e h2; ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1,
                    fun ℓ vb heq =>
                      let ⟨τb, hvb, hnb_b, hm_b, hU_b⟩ := hh.2.2.2.2.2 ℓ vb heq
                      ⟨τb, hvb, hnb_b, by simp [callArgMutLoansList, hm_b], hU_b⟩⟩),
                fun ρ e f hef => (by
                  dsimp only [fs_in] at hef
                  rw [List.zip_append (hlen_hd ρ), List.mem_append] at hef
                  exact hef.elim (fun h1 => hzip_hd ρ e f h1) (fun h2 => hzip_tl ρ e f h2)),
                fun b_e hb_e => (by
                  simp only [cur_d, CallBindCursor.append, List.mem_append] at hb_e
                  rcases hb_e with h1 | h2
                  · obtain ⟨ℓ, hℓ, hb⟩ := her_hd b_e h1; exact ⟨ℓ, by simp [erasedShrBorrowLoansList, hℓ], hb⟩
                  · obtain ⟨ℓ, hℓ, hb⟩ := her_tl b_e h2; exact ⟨ℓ, by simp [erasedShrBorrowLoansList, hℓ], hb⟩),
                fun r_b b_e hb_e => (by
                  simp only [cur_d, CallBindCursor.append, List.mem_append] at hb_e
                  rcases hb_e with h1 | h2
                  · obtain ⟨p, hp, h1', h2'⟩ := hmut_hd_b r_b b_e h1; exact ⟨p, by simp [callArgMutLoansList, hp], h1', h2'⟩
                  · obtain ⟨p, hp, h1', h2'⟩ := hmut_tl_b r_b b_e h2; exact ⟨p, by simp [callArgMutLoansList, hp], h1', h2'⟩),
                fun ρ => (by
                  simp only [List.flatMap_append, List.map_append, List.zip_cons_cons, List.flatMap_cons]
                  rw [hkeys_hd ρ, hkeys_tl ρ]),
                fun ownsSnap L₀ ℓ_p hdisj => (by
                  have hd1 : ∀ ℓ ∈ erasedShrBorrowLoans τ' v, L₀ ℓ ≠ ℓ_p := fun ℓ h =>
                    hdisj ℓ (by simp [erasedShrBorrowLoansList, h])
                  have hd2 : ∀ ℓ ∈ erasedShrBorrowLoansList τs vs, L₀ ℓ ≠ ℓ_p := fun ℓ h =>
                    hdisj ℓ (by simp [erasedShrBorrowLoansList, h])
                  have hm_eq : (regs.map fun ρ => absEntriesShrFracSum ownsSnap L₀ (Ah ρ ++ At ρ) (fs_in ρ) ℓ_p) =
                      regs.map fun ρ => absEntriesShrFracSum ownsSnap L₀ (Ah ρ) (fs_hd ρ) ℓ_p +
                        absEntriesShrFracSum ownsSnap L₀ (At ρ) (fs_tl ρ) ℓ_p :=
                    List.map_congr_left fun ρ _ =>
                      call_absEntriesShrFracSum_append ownsSnap L₀ ℓ_p (Ah ρ) (At ρ) (fs_hd ρ) (fs_tl ρ) (hlen_hd ρ)
                  rw [hm_eq, call_rat_sum_map_add, hsum_hd ownsSnap L₀ ℓ_p hd1, hsum_tl ownsSnap L₀ ℓ_p hd2]
                  rfl),
                ?_⟩
              rw [CallBindCursor.append_assoc, popCallValListBindsVal_cons, hpop_hd]; dsimp only; rw [hpop_tl]
            isplitl [Hown_hd Hown_tl]
            · rw [CallBindCursor.append_assoc, callArgs_ownCallValListCore_cons, hpop_hd]
              iframe Hown_hd Hown_tl
            isplitl [Her_hd Her_tl]
            · simp only [cur_d, CallBindCursor.append]
              iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Her_hd Her_tl
            isplitl [Hshr_hd Hshr_tl]
            · iapply (call_bigSepL_zip_combine _ _ _ (fun ρ => by
                iintro H1 H2 %hne
                simp only [cur_d, CallBindCursor.append, fs_in]
                iintro Hshrs
                icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hshrs with ⟨Hsh1, Hsh2⟩
                ihave He1 := H1 $$ %hne Hsh1
                ihave He2 := H2 $$ %hne Hsh2
                iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt (Ah ρ) (At ρ) (fs_hd ρ) (fs_tl ρ) (hlen_hd ρ)).mpr
                iframe He1 He2) regs) $$ Hshr_hd Hshr_tl
            · iapply (call_bigSepL_zip_combine _ _ _ (fun ρ => by
                iintro H1 H2 %m_out %a_slots %shrPool %⟨hne, hmat⟩
                simp only [cur_d, CallBindCursor.append, List.flatMap_append] at hmat ⊢
                have ⟨hm1, hm2⟩ := CallArgsSlotMatchesMap.take_drop (ks₁ := (Ah ρ).flatMap absOutKeysOfEntry) hmat
                have htake_len : (a_slots.take ((Ah ρ).flatMap absOutKeysOfEntry).length).length =
                    ((Ah ρ).flatMap absOutKeysOfEntry).length := by
                  have hle : ((Ah ρ).flatMap absOutKeysOfEntry).length ≤ a_slots.length := by
                    clear hmat hm2; generalize (Ah ρ).flatMap absOutKeysOfEntry = ks at hm1
                    induction ks generalizing a_slots with
                    | nil => simp
                    | cons _ _ ih =>
                      cases a_slots with
                      | nil => exact False.elim hm1
                      | cons _ tl_s => exact Nat.succ_le_succ (ih tl_s hm1.2.2)
                  exact List.length_take_of_le hle
                have ha_sp := (List.take_append_drop ((Ah ρ).flatMap absOutKeysOfEntry).length a_slots).symm
                rw [ha_sp]
                iintro Hmuts
                icases (callArgs_ownMutBindSlotsExact_append env ctx bridge γt shrPool
                    (cur_hd.mutBinds ρ) (cur_rest.mutBinds ρ) _ _ ((hmut_hd ρ).trans htake_len.symm)).mp $$ Hmuts with
                  ⟨Hm1, Hm2⟩
                ihave Hw1 := H1 $$ %m_out %(a_slots.take _) %shrPool %⟨hne, hm1⟩ Hm1
                ihave Hw2 := H2 $$ %m_out %(a_slots.drop _) %shrPool %⟨hne, hm2⟩ Hm2
                iapply (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_out).mpr
                iframe Hw1 Hw2) regs) $$ HmutB_hd HmutB_tl
          · iintro %hf; cases hf
  termination_by (sizeOf τs, 1)
end

/-- Top-level Stage 3 wrapper building `binds : AeneasCallBinds` + `OwnCallArgs` + per-region
    `A_in` shared/mut back-builders directly from `CallArgsToAbs`. -/
theorem callArgsToAbs_build_ownCallArgs
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty)
    {opaqueAdts : List TypeDeclId} {Ω_in : SymState}
    (hook : CallArgCompoundHook opaqueAdts env ctx bridge L Γ Γ_symB S γt Ω_in)
    {info : InferredSigSlots} {argVals : List SymVal}
    {A_in P_in : RegionVar → List AbsProjEntry}
    (hallow : ∀ t ∈ info.sig.inputs, hook.allowed t)
    (hargs : CallArgsToAbs env.krate opaqueAdts Ω_in info.sig.inputs argVals A_in P_in)
    (hregs_nd : info.outlivesDagOrder.Nodup)
    (hregs_sub : ∀ ρ, A_in ρ ≠ [] → ρ ∈ info.outlivesDagOrder)
    (F_args : Nat → BorShrFracMap)
    (a_args : rightProdType (info.sig.inputs.map ctx.carrier))
    (mrArgs : SpecList (MrValue × _root_.MiniRust.Ty))
    (Ψ : (if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output) → IProp GF) :
    CallArgValListRes env ctx bridge L Γ Γ_symB S γt loanTy? U F_args 0
        argVals info.sig.inputs (unpackRightProd ctx info.sig.inputs a_args) mrArgs ⊢@{IProp GF}
      ∃ (binds : AeneasCallBinds T GF Eff pc ctx info) (fs_in : RegionVar → List AbsEntryFrac),
        ⌜binds.a_args = a_args ∧ binds.Ψ = Ψ ∧
         (∀ ρ, (A_in ρ).length = (fs_in ρ).length) ∧
         (∀ ρ, (binds.mutBinds ρ).length = ((A_in ρ).flatMap absOutKeysOfEntry).length) ∧
         (∀ ρ, binds.nestedMutBinds ρ = [] ∧ binds.compoundShrBinds ρ = [] ∧
           binds.projMutBinds ρ = [] ∧ binds.nestedProjMutBinds ρ = []) ∧
         (∀ ρ e, e ∈ A_in ρ → (∀ σ, ovsAbsEntryContainsSymB e σ = false) ∧
           (∀ σ t R, e ≠ .projBorrows σ t R) ∧ (∀ ℓ sn, e ≠ .loanShr ℓ sn) ∧
           (∀ ℓ ty, e ≠ .loanMut ℓ ty) ∧
           (∀ ℓ τ_b, e = .borrowShr ℓ τ_b → (S.get? (L ℓ)).isSome = true) ∧
           (∀ ℓ v_b, e = .borrowMut ℓ v_b → ∃ τ_b, v_b = .ignored τ_b ∧ τ_b.hasBorrows = false ∧
             (ℓ, τ_b) ∈ callArgMutLoansList info.sig.inputs argVals ∧ (∀ e_sl, ovsStripPatternsCore τ_b = .slice e_sl → U (L ℓ) = none))) ∧
         (∀ ρ e f, (e, f) ∈ (A_in ρ).zip (fs_in ρ) →
           (∀ ℓ τ_b, e = .borrowShr ℓ τ_b → ∃ q, f = .shr q) ∧
           (∀ ℓ v_b, e = .borrowMut ℓ v_b → f = .none)) ∧
         (∀ b ∈ binds.shrBinds .erased, ∃ ℓ ∈ erasedShrBorrowLoansList info.sig.inputs argVals, b.loan = L ℓ) ∧
         (∀ ρ, ∀ b ∈ binds.mutBinds ρ, ∃ p ∈ callArgMutLoansList info.sig.inputs argVals, b.loan = L p.1 ∧ b.innerTy.eraseSlotTy = p.2.eraseSlotTy) ∧
         (∀ ρ, (((A_in ρ).flatMap absOutKeysOfEntry).map Prod.fst) = (info.sig.inputs.zip argVals).flatMap fun (t, v) => callDirectMutKeysAt ρ t v) ∧
         (∀ (ownsSnap : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan),
           (∀ ℓ ∈ erasedShrBorrowLoansList info.sig.inputs argVals, L₀ ℓ ≠ ℓ_p) →
           (info.outlivesDagOrder.map fun ρ => absEntriesShrFracSum ownsSnap L₀ (A_in ρ) (fs_in ρ) ℓ_p).sum =
             callArgListShrFracSum ownsSnap L₀ F_args 0 argVals ℓ_p)⌝ ∗
        OwnCallArgs env ctx bridge OpaqueBorrowAdtSpec.empty binds γt mrArgs ∗
        ([∗list] ρ ∈ info.outlivesDagOrder, ⌜ρ ≠ .erased⌝ -∗
          (([∗list] b ∈ binds.shrBinds ρ,
              (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u) -∗
            InterpAbsEntriesF env L Γ Γ_symB S γt (A_in ρ) (fs_in ρ))) ∗
        ([∗list] ρ ∈ info.outlivesDagOrder,
          ∀ (m_out : SlotValMap ctx) (a_slots : List (Σ t : SymTy, ctx.carrier t))
            (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)),
          ⌜ρ ≠ .erased ∧ CallArgsSlotMatchesMap ctx m_out ((A_in ρ).flatMap absOutKeysOfEntry) a_slots⌝ -∗
          OwnMutBindSlotsExact env ctx bridge γt (binds.mutBinds ρ) a_slots
            shrPool (fun _ _ _ _ => iprop(emp)) OpaqueBorrowAdtSpec.empty -∗
          WireSlotBag env ctx bridge L γt slotRes U ((A_in ρ).flatMap absOutKeysOfEntry) m_out) := by
  iintro Hvals
  icases callArgsToAbs_build_list_step env ctx bridge L Γ Γ_symB S γt slotRes U loanTy?
      hook info.outlivesDagOrder hregs_nd {} hallow hargs hregs_sub F_args 0
      (unpackRightProd ctx info.sig.inputs a_args) mrArgs $$ Hvals with
    ⟨%cur_d, %fs_in, %⟨hlen, hmut_len, hflat, hno_sym, hzip_in, her_b, hmut_b, hkeys_d, hsum, hpop⟩, HownL, _, Hshr, HmutB⟩
  have heq_app : cur_d.append {} = cur_d := by
    cases cur_d; simp [CallBindCursor.append]
  rw [heq_app] at hpop
  let binds : AeneasCallBinds T GF Eff pc ctx info :=
    { a_args := a_args
      mutBinds := cur_d.mutBinds
      nestedMutBinds := cur_d.nestedMutBinds
      shrBinds := cur_d.shrBinds
      compoundShrBinds := cur_d.compoundShrBinds
      projMutBinds := cur_d.projMutBinds
      nestedProjMutBinds := cur_d.nestedProjMutBinds
      Ψ := Ψ }
  have hcur_eq : binds.toCursor = cur_d := by cases cur_d; rfl
  iexists binds, fs_in
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hlen, hmut_len, hflat, hno_sym, hzip_in, her_b, hmut_b, hkeys_d, hsum⟩
  isplitl [HownL]
  · unfold OwnCallArgs; dsimp only; rw [hcur_eq, hpop]
    isplitr
    · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · dsimp only [binds]; irevert HownL; rw [heq_app]; iintro HownL; iexact HownL
  iframe Hshr HmutB

end Stage3CallArgsToAbs

/-! ## Section 3a: Stage 5 Minting (`callFreshLoans_mint`) & Stage 6 Contracts -/

section Stage5And6Contracts

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem call_wire_congr_mintFreshLoan
    {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {innerOrigin innerOrigin' : LLBC.Loan → LLBC.Loan}
    {ectx ectx' : EdgeResCtx ctx GF} {ℓ_fresh : LLBC.Loan} (sw : LLBC.Loan → LLBC.Loan)
    (hfr : Ω.LoanFresh ℓ_fresh)
    (hinj : Function.Injective sw)
    (hsw_io : ∀ x ∈ Ω.allLoans, x ≠ ℓ_fresh → sw (innerOrigin x) = innerOrigin' x)
    (h_in : ∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)))
    (h_out : ∀ id, ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)))
    (h_pin : ∀ id, ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)))
    (h_pout : ∀ id, ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ)))
    (hw : CharonWireCoherent Ω innerOrigin ectx) :
    CharonWireCoherent Ω innerOrigin' ectx' where
  outerPipeIn_backed C hC x hx := by
    rw [h_pin] at hx; rcases List.mem_map.mp hx with ⟨⟨o, r, τ⟩, hm, rfl⟩
    obtain ⟨P, hP, hpar, hpo⟩ := hw.outerPipeIn_backed C hC (o, r, τ) hm
    exact ⟨P, hP, hpar, by rw [h_pout]; exact List.mem_map_of_mem hpo⟩
  innerIn_backed C hC o r τ hm := by
    rw [h_in] at hm; rcases List.mem_map.mp hm with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨ho, hr_eq, hτ_eq⟩; subst hr_eq hτ_eq; subst ho
    obtain ⟨hr, hne_e, hdisj⟩ := hw.innerIn_backed C hC o₀ r₀ τ₀ hm₀
    refine ⟨hr, hne_e, ?_⟩
    rcases hdisj with ⟨P, hP, hpar, ℓ₀, v₀, ty₀, heP, hpt, htb, hio, hgb⟩ | hM
    · have hmem_l : ℓ₀ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ₀).mpr
        (Or.inr (Or.inr (Or.inr ⟨P, hP, List.any_eq_true.mpr ⟨.borrowMut ℓ₀ v₀, heP, by simp [AbsProjEntry.containsLoan]⟩⟩)))
      have hne_f : ℓ₀ ≠ ℓ_fresh := fun h => hfr ((mem_allLoans_iff_containsLoan Ω ℓ_fresh).mp (h ▸ hmem_l))
      exact Or.inl ⟨P, hP, hpar, ℓ₀, v₀, ty₀, heP, hpt, htb, (hsw_io ℓ₀ hmem_l hne_f).symm.trans (congrArg sw hio), hgb⟩
    · exact Or.inr hM
  innerOut_backed P hP o r τ hm := by
    rw [h_out] at hm; rcases List.mem_map.mp hm with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨ho, hr_eq, hτ_eq⟩; subst hr_eq hτ_eq; subst ho
    obtain ⟨hr, hne_e, hdisj⟩ := hw.innerOut_backed P hP o₀ r₀ τ₀ hm₀
    refine ⟨hr, hne_e, ?_⟩
    rcases hdisj with ⟨A, hA, hpar, ℓ, ty_in, heA, htb, hio, hgb⟩ | hM
    · have hmem_l : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr
        (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanMut ℓ ty_in, heA, by simp [AbsProjEntry.containsLoan]⟩⟩)))
      have hne_f : ℓ ≠ ℓ_fresh := fun h => hfr ((mem_allLoans_iff_containsLoan Ω ℓ_fresh).mp (h ▸ hmem_l))
      exact Or.inl ⟨A, hA, hpar, ℓ, ty_in, heA, htb, (hsw_io ℓ hmem_l hne_f).symm.trans (congrArg sw hio), hgb⟩
    · exact Or.inr hM
  loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ ℓ₂ ty₂ he₂ heq := by
    have hm1 : ℓ₁ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ₁).mpr
      (Or.inr (Or.inr (Or.inr ⟨A₁, hA₁, List.any_eq_true.mpr ⟨.loanMut ℓ₁ ty₁, he₁, by simp [AbsProjEntry.containsLoan]⟩⟩)))
    have hm2 : ℓ₂ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ₂).mpr
      (Or.inr (Or.inr (Or.inr ⟨A₂, hA₂, List.any_eq_true.mpr ⟨.loanMut ℓ₂ ty₂, he₂, by simp [AbsProjEntry.containsLoan]⟩⟩)))
    have hne1 : ℓ₁ ≠ ℓ_fresh := fun h => hfr ((mem_allLoans_iff_containsLoan Ω ℓ_fresh).mp (h ▸ hm1))
    have hne2 : ℓ₂ ≠ ℓ_fresh := fun h => hfr ((mem_allLoans_iff_containsLoan Ω ℓ_fresh).mp (h ▸ hm2))
    rw [← hsw_io ℓ₁ hm1 hne1, ← hsw_io ℓ₂ hm2 hne2] at heq
    exact hw.loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ ℓ₂ ty₂ he₂ (hinj heq)
  borrowMut_origin_inj A hA hc ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hne heq := by
    have hm1 : ℓ₁ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ₁).mpr
      (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ₁ v₁, he₁, by simp [AbsProjEntry.containsLoan]⟩⟩)))
    have hm2 : ℓ₂ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ₂).mpr
      (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ₂ v₂, he₂, by simp [AbsProjEntry.containsLoan]⟩⟩)))
    have hne1 : ℓ₁ ≠ ℓ_fresh := fun h => hfr ((mem_allLoans_iff_containsLoan Ω ℓ_fresh).mp (h ▸ hm1))
    have hne2 : ℓ₂ ≠ ℓ_fresh := fun h => hfr ((mem_allLoans_iff_containsLoan Ω ℓ_fresh).mp (h ▸ hm2))
    rw [← hsw_io ℓ₁ hm1 hne1, ← hsw_io ℓ₂ hm2 hne2] at heq
    exact hw.borrowMut_origin_inj A hA hc ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hne (hinj heq)
  innerOut_unsplit_complete_exact A_outer hAo ℓ ty_in he htb r τ hne hcr hgb hex := by
    obtain ⟨P_t, hPt, hp_t, hr_t, hin_t, hex_t⟩ :=
      hw.innerOut_unsplit_complete_exact A_outer hAo ℓ ty_in he htb r τ hne hcr hgb hex
    have hm : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr
      (Or.inr (Or.inr (Or.inr ⟨A_outer, hAo, List.any_eq_true.mpr ⟨.loanMut ℓ ty_in, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
    have hne_f : ℓ ≠ ℓ_fresh := fun h => hfr ((mem_allLoans_iff_containsLoan Ω ℓ_fresh).mp (h ▸ hm))
    refine ⟨P_t, hPt, hp_t, hr_t, ?_, fun τ₀ hτ => ?_⟩
    · rw [← hsw_io ℓ hm hne_f, h_out]; exact List.mem_map_of_mem hin_t
    · rw [h_out] at hτ; rcases List.mem_map.mp hτ with ⟨⟨o₀, r₀, τ₀'⟩, hm₀, heq0⟩
      simp only [Prod.mk.injEq] at heq0; rcases heq0 with ⟨ho0, rfl, rfl⟩
      rw [← hsw_io ℓ hm hne_f] at ho0
      exact hex_t τ₀' ((hinj ho0.symm) ▸ hm₀)
  innerIn_unreleased_complete_exact P hP hcP ℓ v₀ ty₀ he hpt htb r τ hne hcr hgb hex := by
    obtain ⟨C_t, hCt, hp_t, hr_t, hin_t, hex_t⟩ :=
      hw.innerIn_unreleased_complete_exact P hP hcP ℓ v₀ ty₀ he hpt htb r τ hne hcr hgb hex
    have hm : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr
      (Or.inr (Or.inr (Or.inr ⟨P, hP, List.any_eq_true.mpr ⟨.borrowMut ℓ v₀, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
    have hne_f : ℓ ≠ ℓ_fresh := fun h => hfr ((mem_allLoans_iff_containsLoan Ω ℓ_fresh).mp (h ▸ hm))
    refine ⟨C_t, hCt, hp_t, hr_t, ?_, fun τ₀ hτ => ?_⟩
    · rw [← hsw_io ℓ hm hne_f, h_in]; exact List.mem_map_of_mem hin_t
    · rw [h_in] at hτ; rcases List.mem_map.mp hτ with ⟨⟨o₀, r₀, τ₀'⟩, hm₀, heq0⟩
      simp only [Prod.mk.injEq] at heq0; rcases heq0 with ⟨ho0, rfl, rfl⟩
      rw [← hsw_io ℓ hm hne_f] at ho0
      exact hex_t τ₀' ((hinj ho0.symm) ▸ hm₀)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_unsized_congr_slotRes_loan
    {ctx : PolyTyCtx Eff krate fd} {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat} {Ω : SymState}
    (hloan : ∀ ℓ, slotRes₂ (.loan ℓ) = slotRes₁ (.loan ℓ))
    (h : UnsizeReadyInv ctx slotRes₁ L U Ω) :
    UnsizeReadyInv ctx slotRes₂ L U Ω := by
  refine ⟨fun ℓ e₁ e₂ len hact hU heq her a₁ a₂ hlen hcast => ?_, h.2.1, h.2.2.1, h.2.2.2⟩
  rw [hloan ℓ]; exact h.1 ℓ e₁ e₂ len hact hU heq her a₁ a₂ hlen hcast

private theorem call_stripTopPat_AnonValMutPayloads {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    (v : SymVal) (v_llbc : LLBCVal) :
    ∀ τ : SymTy,
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc =
        match τ with
        | .pattern τ_in _ => AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ_in v_llbc
        | _ => AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc := by
  intro τ; cases τ with
  | pattern _ _ => rw [AnonValMutPayloads.eq_def]
  | _ => rfl

private theorem call_symVal_sizeOf_2 (vs : List SymVal) : SymVal._sizeOf_2 vs = sizeOf vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change 1 + SymVal._sizeOf_1 v + SymVal._sizeOf_2 vs = 1 + sizeOf v + sizeOf vs
    rw [ih]; rfl

private theorem call_symVal_children_sizeOf_lt :
    (∀ w : SymVal, sizeOf w < sizeOf w.box) ∧
    (∀ ℓ (w : SymVal), sizeOf w < sizeOf (SymVal.borrowMut ℓ w)) ∧
    (∀ vs : List SymVal, sizeOf vs < sizeOf (SymVal.tuple vs)) ∧
    (∀ a b c (vs : List SymVal), sizeOf vs < sizeOf (SymVal.variant a b c vs)) ∧
    (∀ et (es : List SymVal), sizeOf es < sizeOf (SymVal.array et es)) ∧
    (∀ et (es : List SymVal), sizeOf es < sizeOf (SymVal.slice et es)) := by
  refine ⟨fun w => ?_, fun ℓ w => ?_, fun vs => ?_, fun a b c vs => ?_, fun et es => ?_, fun et es => ?_⟩
  · change sizeOf w < 1 + sizeOf w; omega
  · change sizeOf w < 1 + sizeOf ℓ + sizeOf w; omega
  · change sizeOf vs < 1 + SymVal._sizeOf_2 vs; rw [call_symVal_sizeOf_2]; omega
  · change sizeOf vs < 1 + sizeOf a + sizeOf b + sizeOf c + SymVal._sizeOf_2 vs; rw [call_symVal_sizeOf_2]; omega
  · change sizeOf es < 1 + sizeOf et + SymVal._sizeOf_2 es; rw [call_symVal_sizeOf_2]; omega
  · change sizeOf es < 1 + sizeOf et + SymVal._sizeOf_2 es; rw [call_symVal_sizeOf_2]; omega

mutual
  theorem call_nestedInnerAddrPinsStep_congr (krate : Crate)
      {L₁ L₂ io₁ io₂ : LLBC.Loan → LLBC.Loan} {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
      (ℓ_outer : LLBC.Loan)
      (hpin : ∀ r, placePin₂ (.loanInner (io₂ ℓ_outer) r) = placePin₁ (.loanInner (io₁ ℓ_outer) r)) :
      ∀ (v : SymVal) (τ : SymTy) (nextIdx : RegionVar → Nat),
        (∀ ℓ', v.containsLoan ℓ' = true → L₁ ℓ' = L₂ ℓ') →
        NestedInnerAddrPinsStep (GF := GF) krate L₂ io₂ placePin₂ ℓ_outer nextIdx v τ =
          NestedInnerAddrPinsStep (GF := GF) krate L₁ io₁ placePin₁ ℓ_outer nextIdx v τ
    | v, .pattern τ_in _, nextIdx, hL => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      exact call_nestedInnerAddrPinsStep_congr krate ℓ_outer hpin v τ_in nextIdx hL
    | v, .box τ_in, nextIdx, hL => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      cases v with
      | box w =>
        exact call_nestedInnerAddrPinsStep_congr krate ℓ_outer hpin w τ_in nextIdx
          (fun ℓ' h => hL ℓ' (by simpa [SymVal.containsLoan] using h))
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _
      | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _
      | tuple _ | variant _ _ _ _ | array _ _ | slice _ _ => rfl
    | v, .ref r τ_in kd, nextIdx, hL => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      cases kd with
      | Shared => rfl
      | Mut =>
        cases v with
        | borrowMut ℓ_in w_in =>
          dsimp only; rw [hpin r, hL ℓ_in (by simp [SymVal.containsLoan])]
          cases τ_in.hasBorrows with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            rw [call_nestedInnerAddrPinsStep_congr krate ℓ_outer hpin w_in τ_in _
              (fun ℓ' h => hL ℓ' (by simp [SymVal.containsLoan, h]))]
        | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _
        | box _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _
        | tuple _ | variant _ _ _ _ | array _ _ | slice _ _ => rfl
    | v, .tuple τs, nextIdx, hL => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      cases v with
      | tuple vs =>
        exact call_nestedInnerAddrPinsList_congr krate ℓ_outer hpin vs τs nextIdx
          (fun w hw ℓ' h => hL ℓ' (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _
      | box _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _
      | ignored _ | variant _ _ _ _ | array _ _ | slice _ _ => rfl
    | v, .adt id rs ts cs trs, nextIdx, hL => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      cases v with
      | tuple vs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl
        | some fTys =>
          exact call_nestedInnerAddrPinsList_congr krate ℓ_outer hpin vs fTys nextIdx
            (fun w hw ℓ' h => hL ℓ' (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
      | variant tyId vid disc vs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | none => rfl
          | some vTys =>
            exact call_nestedInnerAddrPinsList_congr krate ℓ_outer hpin vs vTys nextIdx
              (fun w hw ℓ' h => hL ℓ' (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
        · rfl
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _
      | box _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _
      | ignored _ | array _ _ | slice _ _ => rfl
    | v, .array elemTy _, nextIdx, hL | v, .slice elemTy, nextIdx, hL => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      cases v with
      | array _ es | slice _ es =>
        exact call_nestedInnerAddrPinsList_congr krate ℓ_outer hpin es (es.map fun _ => elemTy) nextIdx
          (fun w hw ℓ' h => hL ℓ' (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _
      | box _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _
      | ignored _ | tuple _ | variant _ _ _ _ => rfl
    | _, .scalar _, _, _ | _, .rawPtr _ _, _, _ | _, .fnPtr _ _, _, _ | _, .fnDef _ _, _, _
    | _, .typeVar _, _, _ | _, .traitType _ _, _, _ | _, .never, _, _ => by
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
  termination_by v τ _ => (sizeOf v, sizeOf τ)
  decreasing_by all_goals (simp_wf; subst_vars; first
    | (apply Prod.Lex.left; first | exact call_symVal_children_sizeOf_lt.1 _ | exact call_symVal_children_sizeOf_lt.2.1 _ _ | exact call_symVal_children_sizeOf_lt.2.2.1 _ | exact call_symVal_children_sizeOf_lt.2.2.2.1 _ _ _ _ | exact call_symVal_children_sizeOf_lt.2.2.2.2.1 _ _ | exact call_symVal_children_sizeOf_lt.2.2.2.2.2 _ _)
    | (apply Prod.Lex.right; omega))

  theorem call_nestedInnerAddrPinsList_congr (krate : Crate)
      {L₁ L₂ io₁ io₂ : LLBC.Loan → LLBC.Loan} {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
      (ℓ_outer : LLBC.Loan)
      (hpin : ∀ r, placePin₂ (.loanInner (io₂ ℓ_outer) r) = placePin₁ (.loanInner (io₁ ℓ_outer) r)) :
      ∀ (vs : List SymVal) (τs : List SymTy) (nextIdx : RegionVar → Nat),
        (∀ w ∈ vs, ∀ ℓ', w.containsLoan ℓ' = true → L₁ ℓ' = L₂ ℓ') →
        NestedInnerAddrPinsList (GF := GF) krate L₂ io₂ placePin₂ ℓ_outer nextIdx vs τs =
          NestedInnerAddrPinsList (GF := GF) krate L₁ io₁ placePin₁ ℓ_outer nextIdx vs τs
    | v :: vs, τ :: τs, nextIdx, hL => by
      rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; dsimp only
      rw [call_nestedInnerAddrPinsStep_congr krate ℓ_outer hpin v τ nextIdx (hL v (.head _)),
          call_nestedInnerAddrPinsList_congr krate ℓ_outer hpin vs τs _ (fun w hw => hL w (.tail _ hw))]
    | [], _, _, _ | _ :: _, [], _, _ => by
      rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]
  termination_by vs _ _ => (sizeOf vs, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

private theorem call_loanMutSlotPayload_congr_loan_slotRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (ℓ : LLBC.Loan) (τ : SymTy) (a_l1 : ctx.carrier τ)
    (hL : L₁ ℓ = L₂ ℓ) (hsr : slotRes₁ (.loan ℓ) τ a_l1 ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a_l1) :
    LoanMutSlotPayload env ctx bridge L₁ γt slotRes₁ U (.loan ℓ) τ a_l1 ⊢@{IProp GF}
      LoanMutSlotPayload env ctx bridge L₂ γt slotRes₂ U (.loan ℓ) τ a_l1 := by
  unfold LoanMutSlotPayload; dsimp only; split
  · rw [hL]
  · exact BI.sep_mono (by rw [hL]) hsr

mutual
  theorem call_anonValMutPayloads_congr {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
      (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      {Ω₁ Ω₂ : SymState} {env_exec₁ env_exec₂ : SymExecEnv ctx} {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
      (hev : ∀ {w : SymVal} {τ_in : SymTy} {a_in : ctx.carrier τ_in},
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env_exec₁.vals w τ_in a_in →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env_exec₂.vals w τ_in a_in) :
      ∀ (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        (∀ ℓ, v.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        (∀ ℓ_outer r, v.containsLoan ℓ_outer = true →
          placePin₂ (.loanInner (env_exec₂.innerOrigin ℓ_outer) r) =
          placePin₁ (.loanInner (env_exec₁.innerOrigin ℓ_outer) r)) →
        (∀ ℓ' τ' a', v.containsLoan ℓ' = true → slotRes₁ (.loan ℓ') τ' a' ⊢@{IProp GF} slotRes₂ (.loan ℓ') τ' a') →
        (∀ s τ₀, v.containsSym s = true → env_exec₂.vals s τ₀ = env_exec₁.vals s τ₀) →
        AnonValMutPayloads env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ v τ v_llbc ⊢@{IProp GF}
          AnonValMutPayloads env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ v τ v_llbc
    | v, .pattern τ_in _, v_llbc, hL, hpin, hsr, hvals => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact call_anonValMutPayloads_congr env ctx bridge γt U opaqueAdts sglobSig hev v τ_in v_llbc hL hpin hsr hvals
    | v, .box τ_in, v_llbc, hL, hpin, hsr, hvals => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases v with
      | box w =>
        exact call_anonValMutPayloads_congr env ctx bridge γt U opaqueAdts sglobSig hev w τ_in _
          (fun ℓ h => hL ℓ (by simpa [SymVal.containsLoan] using h))
          (fun ℓ r h => hpin ℓ r (by simpa [SymVal.containsLoan] using h))
          (fun ℓ τ' a' h => hsr ℓ τ' a' (by simpa [SymVal.containsLoan] using h))
          (fun s τ₀ h => hvals s τ₀ (by simpa [SymVal.containsSym] using h))
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _
      | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _
      | tuple _ | variant _ _ _ _ | array _ _ | slice _ _ => exact .rfl
    | v, .ref _ τ_in kd, v_llbc, hL, hpin, hsr, hvals => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases kd with
      | Shared => exact .rfl
      | Mut =>
        cases v with
        | borrowMut ℓ w =>
          dsimp only
          have hL_eq : L₁ ℓ = L₂ ℓ := hL ℓ (by simp [SymVal.containsLoan])
          have hL_sub : ∀ ℓ', w.containsLoan ℓ' = true → L₁ ℓ' = L₂ ℓ' :=
            fun ℓ' h => hL ℓ' (by simp [SymVal.containsLoan, h])
          have hpin_eq : NestedInnerAddrPins (GF := GF) krate L₂ env_exec₂.innerOrigin placePin₂ ℓ (fun _ => 0) w τ_in =
              NestedInnerAddrPins (GF := GF) krate L₁ env_exec₁.innerOrigin placePin₁ ℓ (fun _ => 0) w τ_in :=
            congrArg Prod.fst (call_nestedInnerAddrPinsStep_congr krate ℓ
              (fun r => hpin ℓ r (by simp [SymVal.containsLoan])) w τ_in (fun _ => 0) hL_sub)
          have hsr_ℓ : ∀ a_in, slotRes₁ (.loan ℓ) τ_in a_in ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ_in a_in :=
            fun a_in => hsr ℓ τ_in a_in (by simp [SymVal.containsLoan])
          cases isUnsizedTarget env τ_in with
          | true =>
            simp only [↓reduceIte]; rw [hpin_eq]
            iintro ⟨%a_in, %⟨h1, h2⟩, Hp⟩; iexists a_in
            isplitr; · ipureintro; exact ⟨hev h1, h2⟩
            iexact Hp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases env.resolve? τ_in with
            | some _ =>
              rw [hpin_eq, hL_eq]
              iintro ⟨%a_in, %p_loc, %⟨h1, h2⟩, #Haddr, Hpl, Hp⟩
              iexists a_in, p_loc
              isplitr; · ipureintro; exact ⟨hev h1, h2⟩
              isplitr; · iexact Haddr
              iframe Hpl Hp
            | none =>
              rw [hpin_eq]
              iintro ⟨%a_in, %⟨h1, h2⟩, Hw, Hp⟩
              iexists a_in
              isplitr; · ipureintro; exact ⟨hev h1, h2⟩
              isplitr [Hp]
              · iintro %L' %Γ' %ΓB' %S' %valsB' %Fw %⟨hL', hsym', hsymB'⟩ Hfr
                have hL_fwd : ∀ ℓ₀, w.containsLoan ℓ₀ = true → L' ℓ₀ = L₁ ℓ₀ := fun ℓ₀ hc =>
                  (hL' ℓ₀ hc).trans (hL_sub ℓ₀ hc).symm
                have hsym_fwd : ∀ s τ₀, symValContainsSymTy s τ₀ w →
                    OssSymBindingCoherent env ctx bridge Γ' env_exec₁.vals s τ₀ := fun s τ₀ hs => by
                  have hcs : (SymVal.borrowMut ℓ w).containsSym s = true :=
                    by simpa [SymVal.containsSym] using call_symValContainsSymTy_containsSym hs
                  rcases hsym' s τ₀ hs with
                    ⟨H, hres, a_hi, a_l1, hb, hv, hrel⟩ |
                    ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, hv1, hv2, hl, hc', hrel⟩
                  · exact Or.inl ⟨H, hres, a_hi, a_l1, hb, (hvals s τ₀ hcs).symm.trans hv, hrel⟩
                  · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb,
                      (hvals s (.slice el) hcs).symm.trans hv1,
                      (hvals s (.array el len) hcs).symm.trans hv2, hl, hc', hrel⟩
                have hsymB_fwd : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b w → ΓB'.get? σ₀ = some e₀ →
                    e₀.origTy = τ_b ∧
                    (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
                      OssSymBindingCoherent env ctx bridge Γ' valsB' s τ₀) ∧
                    ∃ (a_b : ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
                      env_exec₁.vals σ₀ τ_b = some a_b ∧
                      EvalSymVal krate opaqueAdts ctx sglobSig
                        (SymState.empty.withGhostStaticLoans extShr) valsB' e₀.valSym τ_b a_b := by
                  intro σ₀ τ_b e₀ hb hg
                  obtain ⟨ho, hpl, a_b, extShr, hev_b, heval_b⟩ := hsymB'.1 σ₀ τ_b e₀ hb hg
                  refine ⟨ho, hpl, a_b, extShr, ?_, heval_b⟩
                  have hcs : (SymVal.borrowMut ℓ w).containsSym σ₀ = true :=
                    by simpa [SymVal.containsSym] using call_symValContainsSymBTy_containsSym hb
                  exact (hvals σ₀ τ_b hcs).symm.trans hev_b
                icases Hw $$ %L' %Γ' %ΓB' %S' %valsB' %Fw %⟨hL_fwd, hsym_fwd, ⟨hsymB_fwd, hsymB'.2⟩⟩ Hfr with ⟨Hpay, Hshr⟩
                isplitl [Hpay]
                · iapply (call_loanMutSlotPayload_congr_loan_slotRes env ctx bridge γt U ℓ τ_in a_in hL_eq (hsr_ℓ a_in))
                  iexact Hpay
                · iexact Hshr
              · iexact Hp
        | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _
        | box _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _
        | tuple _ | variant _ _ _ _ | array _ _ | slice _ _ => exact .rfl
    | v, .tuple τs, v_llbc, hL, hpin, hsr, hvals => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases v with
      | tuple vs =>
        exact call_anonValMutPayloadsList_congr env ctx bridge γt U opaqueAdts sglobSig hev vs τs _
          (fun w hw ℓ h => hL ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
          (fun w hw ℓ r h => hpin ℓ r (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
          (fun w hw ℓ τ' a' h => hsr ℓ τ' a' (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
          (fun w hw s τ₀ h => hvals s τ₀ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _
      | box _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _
      | ignored _ | variant _ _ _ _ | array _ _ | slice _ _ => exact .rfl
    | v, .adt id rs ts cs trs, v_llbc, hL, hpin, hsr, hvals => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases v with
      | tuple vs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => exact .rfl
        | some fTys =>
          exact call_anonValMutPayloadsList_congr env ctx bridge γt U opaqueAdts sglobSig hev vs fTys _
            (fun w hw ℓ h => hL ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
            (fun w hw ℓ r h => hpin ℓ r (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
            (fun w hw ℓ τ' a' h => hsr ℓ τ' a' (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
            (fun w hw s τ₀ h => hvals s τ₀ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
      | variant tyId vid disc vs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | none => exact .rfl
          | some vTys =>
            exact call_anonValMutPayloadsList_congr env ctx bridge γt U opaqueAdts sglobSig hev vs vTys _
              (fun w hw ℓ h => hL ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
              (fun w hw ℓ r h => hpin ℓ r (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
              (fun w hw ℓ τ' a' h => hsr ℓ τ' a' (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
              (fun w hw s τ₀ h => hvals s τ₀ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
        · exact .rfl
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _
      | box _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _
      | ignored _ | array _ _ | slice _ _ => exact .rfl
    | v, .array elemTy _, v_llbc, hL, hpin, hsr, hvals | v, .slice elemTy, v_llbc, hL, hpin, hsr, hvals => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases v with
      | array _ es | slice _ es =>
        exact call_anonValMutPayloadsList_congr env ctx bridge γt U opaqueAdts sglobSig hev es (es.map fun _ => elemTy) _
          (fun w hw ℓ h => hL ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
          (fun w hw ℓ r h => hpin ℓ r (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
          (fun w hw ℓ τ' a' h => hsr ℓ τ' a' (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
          (fun w hw s τ₀ h => hvals s τ₀ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _
      | box _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _
      | ignored _ | tuple _ | variant _ _ _ _ => exact .rfl
    | _, .scalar _, _, _, _, _, _ | _, .rawPtr _ _, _, _, _, _, _ | _, .fnPtr _ _, _, _, _, _, _
    | _, .fnDef _ _, _, _, _, _, _ | _, .typeVar _, _, _, _, _, _ | _, .traitType _ _, _, _, _, _, _
    | _, .never, _, _, _, _, _ => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  termination_by v τ _ => (sizeOf v, sizeOf τ)
  decreasing_by all_goals (simp_wf; subst_vars; first
    | (apply Prod.Lex.left; first | exact call_symVal_children_sizeOf_lt.1 _ | exact call_symVal_children_sizeOf_lt.2.1 _ _ | exact call_symVal_children_sizeOf_lt.2.2.1 _ | exact call_symVal_children_sizeOf_lt.2.2.2.1 _ _ _ _ | exact call_symVal_children_sizeOf_lt.2.2.2.2.1 _ _ | exact call_symVal_children_sizeOf_lt.2.2.2.2.2 _ _)
    | (apply Prod.Lex.right; omega))

  theorem call_anonValMutPayloadsList_congr {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
      (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      {Ω₁ Ω₂ : SymState} {env_exec₁ env_exec₂ : SymExecEnv ctx} {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
      (hev : ∀ {w : SymVal} {τ_in : SymTy} {a_in : ctx.carrier τ_in},
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env_exec₁.vals w τ_in a_in →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env_exec₂.vals w τ_in a_in) :
      ∀ (vs : List SymVal) (τs : List SymTy) (vs_l : List LLBCVal),
        (∀ w ∈ vs, ∀ ℓ, w.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        (∀ w ∈ vs, ∀ ℓ_outer r, w.containsLoan ℓ_outer = true →
          placePin₂ (.loanInner (env_exec₂.innerOrigin ℓ_outer) r) =
          placePin₁ (.loanInner (env_exec₁.innerOrigin ℓ_outer) r)) →
        (∀ w ∈ vs, ∀ ℓ' τ' a', w.containsLoan ℓ' = true → slotRes₁ (.loan ℓ') τ' a' ⊢@{IProp GF} slotRes₂ (.loan ℓ') τ' a') →
        (∀ w ∈ vs, ∀ s τ₀, w.containsSym s = true → env_exec₂.vals s τ₀ = env_exec₁.vals s τ₀) →
        AnonValMutPayloadsList env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ vs τs vs_l ⊢@{IProp GF}
          AnonValMutPayloadsList env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ vs τs vs_l
    | v :: vs, τ :: τs, vs_l, hL, hpin, hsr, hvals => by
      rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
      exact BI.sep_mono
        (call_anonValMutPayloads_congr env ctx bridge γt U opaqueAdts sglobSig hev v τ _
          (hL v (.head _)) (hpin v (.head _)) (hsr v (.head _)) (hvals v (.head _)))
        (call_anonValMutPayloadsList_congr env ctx bridge γt U opaqueAdts sglobSig hev vs τs _
          (fun w hw => hL w (.tail _ hw)) (fun w hw => hpin w (.tail _ hw))
          (fun w hw => hsr w (.tail _ hw)) (fun w hw => hvals w (.tail _ hw)))
    | [], _, _, _, _, _, _ | _ :: _, [], _, _, _, _, _ => by
      rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
  termination_by vs _ _ => (sizeOf vs, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

theorem call_anonMutPayloads_congr {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
    {Ω₁ Ω₂ : SymState} {env_exec₁ env_exec₂ : SymExecEnv ctx}
    (anonApp? : LLBC.Unnamed → Option TyApp) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (han : Ω₂.anons = Ω₁.anons)
    (hL : ∀ ℓ ∈ Ω₁.allLoans, L₁ ℓ = L₂ ℓ)
    (hpin : ∀ ℓ_outer ∈ Ω₁.allLoans, ∀ r,
      placePin₂ (.loanInner (env_exec₂.innerOrigin ℓ_outer) r) =
      placePin₁ (.loanInner (env_exec₁.innerOrigin ℓ_outer) r))
    (hsr : ∀ ℓ ∈ Ω₁.allLoans, ∀ τ a, slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a)
    (hvals : ∀ s ∈ Ω₁.allSyms, ∀ τ₀, env_exec₂.vals s τ₀ = env_exec₁.vals s τ₀)
    (hev : ∀ {w : SymVal} {τ_in : SymTy} {a_in : ctx.carrier τ_in},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env_exec₁.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env_exec₂.vals w τ_in a_in) :
    AnonMutPayloads env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig anonTy? placePin₁ Ω₁ env_exec₁ anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig anonTy? placePin₂ Ω₂ env_exec₂ anonApp? llbcAnon := by
  unfold AnonMutPayloads; rw [han]
  apply BigSepL.bigSepL_mono; intro _ ⟨u, v⟩ hm
  have hu := (Ω₁.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hm)
  unfold AnonMutSlot; cases anonTy? u <;> cases anonApp? u <;> try exact .rfl
  exact call_anonValMutPayloads_congr env ctx bridge γt U opaqueAdts sglobSig hev v _ (llbcAnon u)
    (fun ℓ hl => hL ℓ ((mem_allLoans_iff_containsLoan Ω₁ ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu, hl⟩))))
    (fun ℓ r hl => hpin ℓ ((mem_allLoans_iff_containsLoan Ω₁ ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu, hl⟩))) r)
    (fun ℓ τ a hl => hsr ℓ ((mem_allLoans_iff_containsLoan Ω₁ ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu, hl⟩))) τ a)
    (fun s τ₀ hs => hvals s ((mem_allSyms_iff_containsSym Ω₁ s).mpr (Or.inr (Or.inl ⟨u, v, hu, hs⟩))) τ₀)

/-- Stage 5 fold preserving Phase-2 `CharonStateCoreBody` along
    `loans.foldl (fun e ℓ => e.mintFreshLoan Ω.allLoans ℓ) env`,
    exporting `innerOrigin ℓ = ℓ`, `ℓ ∈ usedOrigins`, and `slotRes'` invariance on `.loan`/`.proj`/`.edge`. -/
theorem callFreshLoans_mint
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env : SymExecEnv sc.ctx)
    (wc : CharonStateWitCore sc γt Ω env)
    (loans : List LLBC.Loan)
    (hnd : loans.Nodup) (hfresh : ∀ ℓ ∈ loans, Ω.LoanFresh ℓ) :
    let env' := loans.foldl (fun acc ℓ => acc.mintFreshLoan Ω.allLoans ℓ) env
    CharonStateCoreBody (sc := sc) γt γf fr Ω env wc ⊢@{IProp GF}
      ∃ wc' : CharonStateWitCore sc γt Ω env',
        ⌜wc'.L = wc.L ∧ wc'.Γ = wc.Γ ∧ wc'.Γ_symB = wc.Γ_symB ∧ wc'.vals_symB = wc.vals_symB ∧
         wc'.S = wc.S ∧ wc'.anonTy? = wc.anonTy? ∧ wc'.anonApp? = wc.anonApp? ∧
         wc'.F_loc = wc.F_loc ∧ wc'.F_anon = wc.F_anon ∧ wc'.F_abs = wc.F_abs ∧
         wc'.F_abs_free = wc.F_abs_free ∧ wc'.Γ_symB_free = wc.Γ_symB_free ∧
         wc'.complSyms = wc.complSyms ∧ wc'.llbcLoc = wc.llbcLoc ∧ wc'.llbcAnon = wc.llbcAnon ∧
         wc'.U = wc.U ∧ wc'.edges = wc.edges ∧ wc'.shrReqs = wc.shrReqs ∧
         wc'.loanTy? = wc.loanTy? ∧ wc'.ledSnaps = wc.ledSnaps ∧
         HEq wc'.statRes wc.statRes ∧ HEq wc'.dynStatRes wc.dynStatRes ∧
         wc'.extShrRetired = wc.extShrRetired ∧ wc'.extShrLoans = wc.extShrLoans ∧
         wc'.localShrSide = wc.localShrSide ∧ wc'.absShrSide = wc.absShrSide ∧
         (∀ k, (∀ o r, k ≠ .loanInner o r) → wc'.placePin k = wc.placePin k) ∧
         (∀ x ∈ Ω.allLoans, ∀ r, wc'.placePin (.loanInner (env'.innerOrigin x) r) =
           wc.placePin (.loanInner (env.innerOrigin x) r)) ∧
         (wc'.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
           wc.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn))) ∧
         wc'.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
           wc.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) ∧
         (∀ ℓ, wc'.callShrBag.cancelledFracSym ℓ = wc.callShrBag.cancelledFracSym ℓ) ∧
         wc'.callShrBag.addrPins = wc.callShrBag.addrPins ∧
         (∀ ℓ, wc'.slotRes (.loan ℓ) = wc.slotRes (.loan ℓ)) ∧
         (∀ σ r, wc'.slotRes (.proj σ r) = wc.slotRes (.proj σ r)) ∧
         (∀ p c i, wc'.slotRes (.edge p c i) = wc.slotRes (.edge p c i)) ∧
         (∀ ℓ ∈ loans, env'.innerOrigin ℓ = ℓ ∧ ℓ ∈ env'.usedOrigins) ∧
         (∀ o ∈ env.usedOrigins, o ∈ env'.usedOrigins) ∧
         (∀ x ∈ Ω.allLoans, env'.innerOrigin x ∉ loans)⌝ ∗
        CharonStateCoreBody (sc := sc) γt γf fr Ω env' wc' := by
  intro env'; dsimp only [env']; clear env'
  induction loans generalizing env wc with
  | nil =>
    dsimp only [List.foldl_nil]
    iintro Hb; iexists wc
    isplitr
    · ipureintro; refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl, rfl, rfl, rfl, rfl,
        fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, fun _ => rfl, rfl,
        fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => (by cases h), fun _ h => h,
        fun _ _ h => (by cases h)⟩
    · iexact Hb
  | cons ℓ ls ih =>
    rw [List.nodup_cons] at hnd
    have hfr_ℓ : Ω.LoanFresh ℓ := hfresh ℓ (.head _)
    have hfr_ls : ∀ ℓ' ∈ ls, Ω.LoanFresh ℓ' := fun ℓ' h => hfresh ℓ' (.tail _ h)
    let env₁ := env.mintFreshLoan Ω.allLoans ℓ
    conv => lhs; unfold CharonStateCoreBody
    iintro ⟨%hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hsymBf, hfAbsf⟩, #Hsglob, Hloc, Han, Hpoly, HanM, #Hbdp, Hdag, Hshr, Hbag, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    icases InterpAbsDag_mintFreshLoan Ω.allLoans ℓ $$ Hdag with
      ⟨%slotRes₁, %ectx₁, %⟨hsl_l, hsl_p, hsl_e, ⟨hio1, hmem1, hsub1, hlive1, _⟩, _, ⟨sw, hinj_sw, hsw_io, _, h_ectx_map⟩, _, _, hsp_mint⟩, Hdag₁⟩
    have hm_vals : env₁.vals = env.vals := by dsimp only [env₁, SymExecEnv.mintFreshLoan]; split <;> rfl
    have hwire₁ : CharonWireCoherent Ω env₁.innerOrigin ectx₁ :=
      call_wire_congr_mintFreshLoan sw hfr_ℓ hinj_sw hsw_io
        (fun id => (h_ectx_map id).1) (fun id => (h_ectx_map id).2.1)
        (fun id => (h_ectx_map id).2.2.1) (fun id => (h_ectx_map id).2.2.2) hwire
    have huns₁ : UnsizeReadyInv sc.ctx slotRes₁ wc.L wc.U Ω :=
      call_unsized_congr_slotRes_loan hsl_l huns
    have hcoh₁ : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wc.Γ wc.Γ_symB wc.S wc.L env₁ wc.vals_symB wc.extShrLoans :=
      { staticSigValid := hcoh.staticSigValid
        staticLoansWf := hcoh.staticLoansWf
        symCoherent := by simpa [hm_vals] using hcoh.symCoherent
        symBCoherent := by simpa [hm_vals] using hcoh.symBCoherent
        symBPlainSymCoherent := hcoh.symBPlainSymCoherent
        symBInnerCoherent := hcoh.symBInnerCoherent
        pinCoherent := by simpa [hm_vals] using hcoh.pinCoherent
        sglobCoherent := hcoh.sglobCoherent
        shrLoanSnapEval := by simpa [hm_vals] using hcoh.shrLoanSnapEval
        resLoanSnapEval := by simpa [hm_vals] using hcoh.resLoanSnapEval }
    have hsbLeaf₁ : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω wc.Γ wc.Γ_symB wc.vals_symB env₁ := by
      unfold SymBLeafCoherent at hsbLeaf ⊢; rwa [hm_vals]
    have h_tr_dyn : ∀ {v₁ v₂ : SymValEnv sc.ctx} (heq : v₂ = v₁)
        (d : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig wc.S wc.L γt v₂ Ω),
        HEq (heq ▸ d) d ∧ (heq ▸ d).inv = d.inv := by
      intro _ _ heq _; subst heq; exact ⟨HEq.rfl, rfl⟩
    let hdyn₁ : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig wc.S wc.L γt env₁.vals Ω :=
      hm_vals.symm ▸ wc.dynStatRes
    have ⟨hdyn₁_heq, hdyn₁_inv⟩ := h_tr_dyn hm_vals.symm wc.dynStatRes
    let placePin₁ : BackSlotKey → List MrPlace := open Classical in fun
      | .loanInner o' r => if h : ∃ o, sw o = o' then wc.placePin (.loanInner h.choose r) else []
      | k => wc.placePin k
    have hpin1_sw : ∀ o r, placePin₁ (.loanInner (sw o) r) = wc.placePin (.loanInner o r) := fun o r => by
      dsimp only [placePin₁]
      have hex : ∃ o', sw o' = sw o := ⟨o, rfl⟩
      simp only [hex, ↓reduceDIte]
      rw [hinj_sw (Exists.choose_spec hex)]
    have hpin1_all : ∀ x ∈ Ω.allLoans, ∀ r, placePin₁ (.loanInner (env₁.innerOrigin x) r) =
        wc.placePin (.loanInner (env.innerOrigin x) r) := fun x hx r => by
      have hne : x ≠ ℓ := fun heq => hfr_ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mp (heq ▸ hx))
      rw [← hsw_io x hx hne, hpin1_sw]
    ihave HanM₁ := call_anonMutPayloads_congr sc.env sc.ctx sc.bridge
      (L₁ := wc.L) (L₂ := wc.L) γt (slotRes₁ := wc.slotRes) (slotRes₂ := slotRes₁)
      wc.U sc.opaqueAdts sc.sglobSig wc.anonTy?
      (placePin₁ := wc.placePin) (placePin₂ := placePin₁)
      (Ω₁ := Ω) (Ω₂ := Ω) (env_exec₁ := env) (env_exec₂ := env₁)
      wc.anonApp? wc.llbcAnon rfl (fun _ _ => rfl) hpin1_all
      (fun ℓ' _ τ a => by rw [hsl_l ℓ'])
      (fun _ _ _ => by rw [hm_vals])
      (fun {_ _ _} h => by rw [hm_vals]; exact h) $$ HanM
    let wc₁ : CharonStateWitCore sc γt Ω env₁ :=
      { wc with slotRes := slotRes₁, ectx := ectx₁, dynStatRes := hdyn₁, placePin := placePin₁, slotResWit := none }
    have hwc1_dyn : wc₁.dynStatRes.inv = wc.dynStatRes.inv := hdyn₁_inv
    ihave Hret₁ : CharonExtRetInv wc₁.callShrBag.relays wc₁.extShrRetired wc₁.ectx $$ [Hret]
    · iapply (CharonExtRetInv_congr (fun rel hrel _ => ⟨rel, hrel, rfl, rfl, rfl⟩) hsp_mint)
      iexact Hret
    ihave Hbody₁ : CharonStateCoreBody (sc := sc) γt γf fr Ω env₁ wc₁ $$
      [Hloc Han Hpoly HanM₁ Hdag₁ Hshr Hbag Hstat Hdyn Hcomp Hret₁]
    · unfold CharonStateCoreBody; rw [hwc1_dyn]
      isplitr; · ipureintro; exact hcoh₁
      isplitr; · ipureintro; exact hinj
      isplitr; · ipureintro; exact ⟨hwire₁, hpin_all, huns₁, hsbLeaf₁, hsymBf, hfAbsf⟩
      iframe Hsglob Hloc Han Hpoly HanM₁ Hbdp Hdag₁ Hshr Hbag Hstat Hdyn Hcomp Hlb Hret₁
    ihave Hrec := ih env₁ wc₁ hnd.2 hfr_ls $$ Hbody₁
    icases Hrec with ⟨%wc', %⟨hL', hΓ', hΓB', hvsb', hS', han', happ', hfl', hfa', hfabs', hfabsf', hsb_f',
        hcs', hll', hla', hU', hed', hsrq', hlt', hls', hst', hdyn', hret', hext', hlocS', habsS',
        hpin_other', hpin_in', hbagw', hbagr', hbagc', hbaga', hsr_l', hsr_p', hsr_e', hio_ls', hsub_ls', hdisj_ls'⟩, Hbody'⟩
    have hfoldl_max_ge : ∀ (zs : List Nat) (init z : Nat), init ≤ zs.foldl max init ∧ (z ∈ zs → z ≤ zs.foldl max init) := by
      intro zs; induction zs with
      | nil => intro init _; exact ⟨Nat.le_refl _, fun h => by cases h⟩
      | cons w ws ihw =>
        intro init z; simp only [List.foldl_cons]
        have ⟨h1, h2⟩ := ihw (max init w) z
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hws
        · exact Nat.le_trans (Nat.le_max_right _ _) h1
        · exact h2 hws
    have hmint_pres : ∀ (xs : List LLBC.Loan) (e : SymExecEnv sc.ctx),
        ℓ ∉ xs → (∀ x ∈ xs, Ω.LoanFresh x) → e.innerOrigin ℓ = ℓ → ℓ ∈ e.usedOrigins →
        (xs.foldl (fun acc x => acc.mintFreshLoan Ω.allLoans x) e).innerOrigin ℓ = ℓ ∧
        ℓ ∈ (xs.foldl (fun acc x => acc.mintFreshLoan Ω.allLoans x) e).usedOrigins ∧
        (∀ x ∈ Ω.allLoans, e.innerOrigin x ≠ ℓ →
          (xs.foldl (fun acc y => acc.mintFreshLoan Ω.allLoans y) e).innerOrigin x ≠ ℓ) := by
      intro xs; induction xs with
      | nil => intro e _ _ h1 h2; exact ⟨h1, h2, fun _ _ h3 => h3⟩
      | cons y ys ihy =>
        intro e hnot hfr_ys hio_e hmem_e
        have hne_ly : ℓ ≠ y := fun h => hnot (h ▸ .head _)
        have hfr_y : Ω.LoanFresh y := hfr_ys y (.head _)
        have hnot_all_y : y ∉ Ω.allLoans := fun hm => hfr_y ((mem_allLoans_iff_containsLoan Ω y).mp hm)
        let e1 := e.mintFreshLoan Ω.allLoans y
        have he1 : e1.innerOrigin ℓ = ℓ ∧ ℓ ∈ e1.usedOrigins ∧
            (∀ x ∈ Ω.allLoans, e.innerOrigin x ≠ ℓ → e1.innerOrigin x ≠ ℓ) := by
          dsimp only [e1, SymExecEnv.mintFreshLoan]
          split
          · exact ⟨hio_e, List.mem_cons_of_mem _ hmem_e, fun x _ hx => hx⟩
          · refine ⟨by simp [beq_false_of_ne hne_ly, hio_e], List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem_e), fun x hx hne_x => ?_⟩
            have hxy : x ≠ y := fun h => hnot_all_y (h ▸ hx)
            simp only [beq_false_of_ne hxy, Bool.false_eq_true, ↓reduceIte]
            split
            · have hle : ℓ ≤ (y :: (Ω.allLoans ++ Ω.allLoans.map e.innerOrigin ++ e.usedOrigins)).foldl max 0 :=
                (hfoldl_max_ge _ 0 ℓ).2 (.tail _ (List.mem_append_right _ hmem_e))
              exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hle (Nat.lt_add_of_pos_left Nat.one_pos))
            · exact hne_x
        exact ihy e1 (fun hm => hnot (.tail _ hm)) (fun z hz => hfr_ys z (.tail _ hz)) he1.1 he1.2.1 |>.imp id fun p =>
          ⟨p.1, fun x hx hne_x => p.2 x hx (he1.2.2 x hx hne_x)⟩
    have hℓ_all := hmint_pres ls env₁ hnd.1 hfr_ls hio1 hmem1
    have hlive1' : ∀ x ∈ Ω.allLoans, env₁.innerOrigin x ≠ ℓ := fun x hx =>
      hlive1 x hx (fun heq => hfr_ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mp (heq ▸ hx)))
    have heq_f : (ℓ :: ls).foldl (fun acc x => acc.mintFreshLoan Ω.allLoans x) env =
        ls.foldl (fun acc x => acc.mintFreshLoan Ω.allLoans x) env₁ := rfl
    rw [heq_f]
    iexists wc'
    isplitr
    · ipureintro
      refine ⟨hL', hΓ', hΓB', hvsb', hS', han', happ', hfl', hfa', hfabs', hfabsf', hsb_f',
        hcs', hll', hla', hU', hed', hsrq', hlt', hls', hst', hdyn'.trans hdyn₁_heq, hret', hext', hlocS', habsS',
        fun k hk => (hpin_other' k hk).trans (by cases k <;> first | rfl | exact absurd rfl (hk _ _)),
        fun x hx r => (hpin_in' x hx r).trans (hpin1_all x hx r),
        hbagw', hbagr', hbagc', hbaga',
        fun ℓ' => (hsr_l' ℓ').trans (hsl_l ℓ'),
        fun σ r => (hsr_p' σ r).trans (hsl_p σ r),
        fun p c i => (hsr_e' p c i).trans (hsl_e p c i),
        fun ℓ' hmem => (List.mem_cons.mp hmem).elim (fun heq => heq ▸ ⟨hℓ_all.1, hℓ_all.2.1⟩) (hio_ls' ℓ'),
        fun o ho => hsub_ls' o (hsub1 o ho),
        fun x hx hm => (List.mem_cons.mp hm).elim (fun heq => hℓ_all.2.2 x hx (hlive1' x hx) heq) (hdisj_ls' x hx)⟩
    · iexact Hbody'

/-- Pending caller-created physical shared-loan token produced in Stage 6 (`ProjOutputDag.shared`)
    and transferred into `absLedger` + `absShrSide` (`q_ret = some 1` at `Ω_mid`, then `q_ret = none` at `Ω_dest`). -/
structure PendingRetAbsShr (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (Eff : _root_.ITree.Effect.{0}) (pc : ProgCtx T)
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) : Type 2 where
  ρ      : RegionVar
  ℓ_root : LLBC.Loan
  ℓ_phys : LLBC.Loan
  snap   : SymVal
  τ_snap : SymTy
  pin    : ShrLoanPinEntry T GF Eff pc
  hval   : valToAbsEntries? snap = some []
  hL     : L ℓ_root = ℓ_phys
  hS     : S.get? ℓ_phys = some pin

/-- Transport a `PendingRetAbsShr` across monotonic Stage-6/7 extensions `(L', S')`. -/
def PendingRetAbsShr.transport {pc : ProgCtx T}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {S₁ S₂ : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (x : PendingRetAbsShr T GF Eff pc L₁ S₁ γt)
    (hL : L₂ x.ℓ_root = x.ℓ_phys) (hS : S₂.get? x.ℓ_phys = some x.pin) :
    PendingRetAbsShr T GF Eff pc L₂ S₂ γt :=
  { ρ := x.ρ, ℓ_root := x.ℓ_root, ℓ_phys := x.ℓ_phys, snap := x.snap, τ_snap := x.τ_snap,
    pin := x.pin, hval := x.hval, hL := hL, hS := hS }

/-- Linear tokens for `PendingRetAbsShr` entries (`pin.tokOf γt 1 ℓ_phys`), transferred into
    `absLedger` (`q_ret = some 1`) or `CallShrRegionWand` in Stage 7 (`pushCallAbsFlat`). -/
noncomputable def PendingRetAbsShrToks {pc : ProgCtx T}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (xs : List (PendingRetAbsShr T GF Eff pc L S γt)) : IProp GF :=
  [∗list] x ∈ xs, x.pin.tokOf γt 1 x.ℓ_phys

/-- Syntactic flat-return type predicate ruling out compound shared unfolding, nested mutable borrows,
    ADT/trait symbolic projections, unsized references, and slice `&mut` returns. -/
noncomputable def _root_.Aeneas.Sym.SymTy.isFlatRetTy (env : HiTypeEnv T GF Eff pc) : SymTy → Bool
  | .tuple elems => elems.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      e.isFlatRetTy env
  | .box inner =>
    if inner.hasBorrows then
      (match ovsStripPatternsCore inner with
       | .ref _ _ _ => inner.isFlatRetTy env
       | _ => false)
    else true
  | .pattern inner _ => inner.isFlatRetTy env
  | .ref _ inner .Mut => !inner.hasBorrows && !isUnsizedTarget env inner &&
      (match ovsStripPatternsCore inner with | .slice _ => false | _ => true)
  | .ref _ inner .Shared => !inner.hasBorrows && !isUnsizedTarget env inner
  | t => !t.hasBorrows
termination_by t => sizeOf t

theorem _root_.Aeneas.Sym.SymTy.isFlatRetTy_of_hasBorrows_false {env : HiTypeEnv T GF Eff pc} :
    ∀ {τ : SymTy}, τ.hasBorrows = false → τ.isFlatRetTy env = true
  | .tuple elems, h => by
    rw [SymTy.isFlatRetTy.eq_def, List.all_eq_true]
    intro ⟨e, he⟩ _
    have hnb : e.hasBorrows = false := by
      rw [SymTy.hasBorrows, List.any_eq_false] at h
      exact Bool.eq_false_iff.mpr fun ht => h ⟨e, he⟩ (List.mem_attach _ _) ht
    have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    exact isFlatRetTy_of_hasBorrows_false hnb
  | .box inner, h => by
    have hnb : inner.hasBorrows = false := by simpa [SymTy.hasBorrows] using h
    rw [SymTy.isFlatRetTy.eq_def]; simp [hnb]
  | .pattern inner _, h => by
    have hnb : inner.hasBorrows = false := by simpa [SymTy.hasBorrows] using h
    rw [SymTy.isFlatRetTy.eq_def]; exact isFlatRetTy_of_hasBorrows_false hnb
  | .ref _ _ rk, h => by cases rk <;> simp [SymTy.hasBorrows] at h
  | .scalar _, h | .array _ _, h | .slice _, h | .adt _ _ _ _ _, h
  | .rawPtr _ _, h | .fnDef _ _, h | .fnPtr _ _, h | .typeVar _, h | .traitType _ _, h | .never, h => by
    rw [SymTy.isFlatRetTy.eq_def]; simp [h]
termination_by τ => sizeOf τ

theorem _root_.Aeneas.Sym.SymTy.isFlatRetTy_box {env : HiTypeEnv T GF Eff pc} {τ : SymTy}
    (h : (SymTy.box τ).isFlatRetTy env = true) : τ.isFlatRetTy env = true := by
  rw [SymTy.isFlatRetTy.eq_def] at h
  cases hb : τ.hasBorrows
  · exact SymTy.isFlatRetTy_of_hasBorrows_false hb
  · simp only [hb, ↓reduceIte] at h
    split at h <;> simp_all

theorem _root_.Aeneas.Sym.SymTy.isFlatRetTy_pattern {env : HiTypeEnv T GF Eff pc} {τ : SymTy} {pat : TypePattern}
    (h : (SymTy.pattern τ pat).isFlatRetTy env = true) : τ.isFlatRetTy env = true := by
  rw [SymTy.isFlatRetTy.eq_def] at h; exact h

theorem _root_.Aeneas.Sym.SymTy.isFlatRetTy_tuple {env : HiTypeEnv T GF Eff pc} {τs : List SymTy}
    (h : (SymTy.tuple τs).isFlatRetTy env = true) : ∀ t ∈ τs, t.isFlatRetTy env = true := by
  rw [SymTy.isFlatRetTy.eq_def] at h
  simp only [List.all_eq_true, List.mem_attach, forall_const, Subtype.forall] at h
  exact h

/-- Hook handling non-flat/advanced `ProjOutputDag` constructors (`.sharedUnfold`,
    `.refMutNested`, `.symProj`) and unsized return references under an `allowed : SymTy → Prop`
    shape predicate so `projOutputDag_bind_ownCallRet` stays modular for `M63`. -/
structure ProjRetCompoundHook (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (Ω : SymState) : Type where
  allowed          : SymTy → Prop
  allowed_box      : ∀ {τ}, allowed (.box τ) → allowed τ
  allowed_pattern  : ∀ {τ pat}, allowed (.pattern τ pat) → allowed τ
  allowed_tuple    : ∀ {τs}, allowed (.tuple τs) → ∀ t ∈ τs, allowed t
  onSharedUnfold   : ∀ {ρ : RegionVar} {τ : SymTy},
    ρ ≠ .erased → τ.hasBorrows = true → allowed (.ref ρ τ .Shared) → False
  onRefMutNested   : ∀ {ρ' : RegionVar} {τ_in : SymTy},
    ρ' ≠ .erased → τ_in.hasBorrows = true → allowed (.ref ρ' τ_in .Mut) → False
  onSymProj        : ∀ {τ : SymTy},
    τ.hasBorrows = true → τ.flatMut = true → τ.isSymProjHeadDag = true → allowed τ → False
  onUnsizedRefRet  : ∀ {ρ : RegionVar} {τ_in : SymTy},
    τ_in.hasBorrows = false → isUnsizedTarget env τ_in = true →
    (allowed (.ref ρ τ_in .Mut) ∨ allowed (.ref ρ τ_in .Shared)) → False
  onSliceRefRet    : ∀ {ρ : RegionVar} {τ_in e_sl : SymTy},
    τ_in.hasBorrows = false → ovsStripPatternsCore τ_in = .slice e_sl →
    allowed (.ref ρ τ_in .Mut) → False
  onCompoundBoxRet : ∀ {τ_in : SymTy},
    τ_in.hasBorrows = true → (∀ ρ t k, ovsStripPatternsCore τ_in ≠ .ref ρ t k) →
    allowed (.box τ_in) → False

/-- Concrete realizable `ProjRetCompoundHook` for flat return types (`τ.isFlatRetTy env = true`). -/
def ProjRetCompoundHook.flat {T : Type} [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (Ω : SymState) : ProjRetCompoundHook T GF env Ω where
  allowed := fun τ => τ.isFlatRetTy env = true
  allowed_box h := SymTy.isFlatRetTy_box h
  allowed_pattern h := SymTy.isFlatRetTy_pattern h
  allowed_tuple h := SymTy.isFlatRetTy_tuple h
  onSharedUnfold _ hbor hallow := by
    rw [SymTy.isFlatRetTy.eq_def] at hallow; simp [hbor] at hallow
  onRefMutNested _ hbor hallow := by
    rw [SymTy.isFlatRetTy.eq_def] at hallow; simp [hbor] at hallow
  onSymProj := by
    intro τ hbor _ hhead hallow
    cases τ <;> (rw [SymTy.isFlatRetTy.eq_def] at hallow; simp_all [SymTy.isSymProjHeadDag])
  onUnsizedRefRet _ huns hallow := by
    rcases hallow with h | h <;> (rw [SymTy.isFlatRetTy.eq_def] at h; simp [huns] at h)
  onSliceRefRet _ hsl hallow := by
    rw [SymTy.isFlatRetTy.eq_def] at hallow; simp [hsl] at hallow
  onCompoundBoxRet := by
    intro τ_in hbor hnotRef hallow
    rw [SymTy.isFlatRetTy.eq_def] at hallow
    simp only [hbor, ↓reduceIte] at hallow
    cases hs : ovsStripPatternsCore τ_in with
    | ref ρ t k => exact hnotRef ρ t k hs
    | _ => simp at hallow

/-- Pattern-stripping identity for `OwnValAppPlace` on non-`.sym`/non-`.symB`/non-`.loanShr`
    symbolic values (`ProjOutputDag.pattern` always produces borrow-bearing non-`.sym`,
    non-`.loanShr` values when `base.hasBorrows = true` and `hook.allowed base`). -/
theorem OwnValAppPlace_pattern_of_nonSym
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap)
    (p_dest : MrPlace) (v : SymVal) (base : SymTy) (pat : TypePattern)
    (destApp : TyApp) (v_llbc : LLBCVal)
    (hnsym : ∀ s t, v ≠ .sym s t) (hnsymB : ∀ s t, v ≠ .symB s t)
    (hnls : ∀ ℓ sn, v ≠ .loanShr ℓ sn) :
    OwnValAppPlace env L Γ Γ_symB S γt F p_dest v base destApp v_llbc ⊢@{IProp GF}
      OwnValAppPlace env L Γ Γ_symB S γt F p_dest v (.pattern base pat) destApp v_llbc := by
  have hfrac : OwnValLoanFrac env L Γ Γ_symB S γt F v base v_llbc =
      OwnValLoanFrac env L Γ Γ_symB S γt F v (.pattern base pat) v_llbc := by
    unfold OwnValLoanFrac
    cases v with
    | sym s t => exact False.elim (hnsym s t rfl)
    | symB s t => exact False.elim (hnsymB s t rfl)
    | loanShr ℓ sn => exact False.elim (hnls ℓ sn rfl)
    | bot _ | loanMut _ _ | ignored _ =>
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
    | tuple _ | variant _ _ _ _ | array _ _ | slice _ _ | box _
    | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ =>
      conv => rhs; rw [ownValLoanFracCore.eq_def]
  unfold OwnValAppPlace
  rw [← hfrac]

/-- Constrained `TyApp`-indexed Layer-2/3 return-place storage contract pairing `PlaceInboundsForTy`
    + `live_place_pts` with `OwnCallRet` resources under `CallRetAppCompat` to materialize
    `OwnValAppPlace` at `p_dest` (`[P1-B104-SSCF-5]` hardened). -/
structure CallRetPlaceBridge {T : Type} [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) : Type 2 where
  storeBorrowFree :
    ∀ {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
      (p_dest : MrPlace) (σ : SymId) (τ : SymTy) (destApp : TyApp)
      {H : HiTyRel T GF Eff pc} (hres : env.resolve? τ = some H)
      (a_l1 : ctx.carrier τ) (a_hi : H.HiTy) (rv : MrValue),
      CallRetAppCompat env τ H.semInterp.resolvedTy.ty p_dest destApp →
      Γ.Binds σ H a_hi → bridge.rel τ H hres a_l1 a_hi →
      PlaceInboundsForTy T H.semInterp.resolvedTy.ty p_dest -∗
      live_place_pts T pc.env p_dest (.own 1) rv H.semInterp.resolvedTy.ty -∗
      H.hiOwnVal γt a_hi rv -∗
      |={⊤}=> ∃ v_llbc : LLBCVal,
        OwnValAppPlace env L Γ Γ_symB S γt F p_dest (.sym σ τ) τ destApp v_llbc
  storeBorrowFreeNilTuple :
    ∀ (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
      (p_dest : MrPlace) (destApp : TyApp)
      {H : HiTyRel T GF Eff pc} (a_hi : H.HiTy) (rv : MrValue),
      env.resolve? (.tuple []) = some H →
      CallRetAppCompat env (.tuple []) H.semInterp.resolvedTy.ty p_dest destApp →
      PlaceInboundsForTy T H.semInterp.resolvedTy.ty p_dest -∗
      live_place_pts T pc.env p_dest (.own 1) rv H.semInterp.resolvedTy.ty -∗
      H.hiOwnVal γt a_hi rv -∗
      |={⊤}=> ∃ v_llbc : LLBCVal,
        OwnValAppPlace env L Γ Γ_symB S γt F p_dest (.tuple []) (.tuple []) destApp v_llbc
  unpackBorrowFreeTuple :
    ∀ {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
      (γt : LLBCThreadId) (τs : List SymTy) {H : HiTyRel T GF Eff pc}
      (hres : env.resolve? (.tuple τs) = some H)
      (a_l1 : ctx.carrier (.tuple τs)) (a_hi : H.HiTy) (rv : MrValue),
      bridge.rel (.tuple τs) H hres a_l1 a_hi →
      H.hiOwnVal γt a_hi rv -∗
      ∃ mrParts : List (MrValue × _root_.MiniRust.Ty),
        ⌜mrTupleParts? rv H.semInterp.resolvedTy.ty = some mrParts ∧ τs.length = mrParts.length⌝ ∗
        ([∗list] p ∈ (unpackRightProd ctx τs (cast (ctx.carrier_tuple τs) a_l1)).zip mrParts,
          OwnBorrowFreeArg env ctx bridge γt p.1.1 p.1.2 p.2.1 p.2.2)
  storeRefMut :
    ∀ (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
      (p_dest p_in : MrPlace) (ℓ : LLBC.Loan) (σ : SymId) (ρ : RegionVar) (τ_in : SymTy)
      (destApp : TyApp) {H_in : HiTyRel T GF Eff pc} (a_hi : H_in.HiTy) (v_in : LLBCVal),
      CallRetAppCompat env (.ref ρ τ_in .Mut) (.Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee)) p_dest destApp →
      env.resolve? τ_in = some H_in → Γ.Binds σ H_in a_hi →
      isUnsizedTarget env τ_in = false →
      PlaceInboundsForTy T (.Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee)) p_dest -∗
      live_place_pts T pc.env p_dest (.own 1) (.Ptr p_in.ptr)
        (.Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee)) -∗
      (L ℓ ↦addr p_in) -∗ H_in.ownHiPlace γt p_in a_hi v_in -∗ PlaceInboundsFor H_in p_in -∗
      |={⊤}=> ∃ v_llbc : LLBCVal,
        OwnValAppPlace env L Γ Γ_symB S γt F p_dest (.borrowMut ℓ (.sym σ τ_in)) (.ref ρ τ_in .Mut) destApp v_llbc
  storeRefShr :
    ∀ (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
      (p_dest p_in : MrPlace) (ℓ : LLBC.Loan) (ρ : RegionVar) (τ_in : SymTy)
      (destApp : TyApp) {H_in : HiTyRel T GF Eff pc} {e_pin : ShrLoanPinEntry T GF Eff pc} {q : Qp},
      CallRetAppCompat env (.ref ρ τ_in .Shared) (.Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee)) p_dest destApp →
      S.get? (L ℓ) = some e_pin → F.get? [] ℓ = some q →
      isUnsizedTarget env τ_in = false →
      PlaceInboundsForTy T (.Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee)) p_dest -∗
      live_place_pts T pc.env p_dest (.own 1) (.Ptr p_in.ptr)
        (.Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee)) -∗
      (L ℓ ↦addr p_in) -∗ e_pin.tokOf γt q (L ℓ) -∗
      |={⊤}=> ∃ v_llbc : LLBCVal,
        OwnValAppPlace env L Γ Γ_symB S γt F p_dest (.borrowShr ℓ τ_in) (.ref ρ τ_in .Shared) destApp v_llbc
  storeBox :
    ∀ (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
      (p_dest p_heap : MrPlace) (bid : AllocId)
      (mv_in : MrValue) (ty_in ty_box : _root_.MiniRust.Ty)
      (v_in : SymVal) (τ_in : SymTy) (destApp : TyApp),
      CallRetAppCompat env (.box τ_in) ty_box p_dest destApp →
      (∀ innerApp irty,
        SymTyAppCompat env τ_in innerApp →
        TyApp.resolve? T pc env.hκ.toInstCtx innerApp false 64 = .ok irty →
        irty.ty = ty_in ∧ (∀ el, ty_in ≠ .Slice el) ∧ ty_in.Wf T pc.env.prog) →
      PlaceInboundsForTy T ty_box p_dest -∗
      live_place_pts T pc.env p_dest (.own 1) (.Ptr p_heap.ptr) ty_box -∗
      boxHeapPointeeRes pc p_heap bid mv_in ty_in -∗
      (∀ (innerApp : TyApp),
        ⌜CallRetAppCompat env τ_in ty_in p_heap innerApp⌝ -∗
        PlaceInboundsForTy T ty_in p_heap -∗
        live_place_pts T pc.env p_heap (.own 1) mv_in ty_in -∗
        ([∗list] ℓ ∈ callRetShrLoans v_in,
          match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
        |={⊤}=> ∃ v_llbc_in : LLBCVal,
          OwnValAppPlace env L Γ Γ_symB S γt F.atInner p_heap v_in τ_in innerApp v_llbc_in) -∗
      ([∗list] ℓ ∈ callRetShrLoans v_in,
        match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
      |={⊤}=> ∃ v_llbc : LLBCVal,
        OwnValAppPlace env L Γ Γ_symB S γt F p_dest (.box v_in) (.box τ_in) destApp v_llbc
  storeTuple :
    ∀ (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
      (p_dest : MrPlace) (rv : MrValue) (ty_tup : _root_.MiniRust.Ty)
      (vs : List SymVal) (τs : List SymTy) (mrParts : List (MrValue × _root_.MiniRust.Ty))
      (destApp : TyApp),
      CallRetAppCompat env (.tuple τs) ty_tup p_dest destApp →
      mrTupleParts? rv ty_tup = some mrParts →
      vs.length = τs.length → τs.length = mrParts.length →
      PlaceInboundsForTy T ty_tup p_dest -∗
      live_place_pts T pc.env p_dest (.own 1) rv ty_tup -∗
      ([∗list] i ↦ p ∈ vs.zip (τs.zip mrParts),
        ∀ (p_i : MrPlace) (pt_i : TyApp),
          ⌜CallRetAppCompat env p.2.1 p.2.2.2 p_i pt_i⌝ -∗
          PlaceInboundsForTy T p.2.2.2 p_i -∗
          live_place_pts T pc.env p_i (.own 1) p.2.2.1 p.2.2.2 -∗
          ([∗list] ℓ ∈ callRetShrLoans p.1,
            match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
          |={⊤}=> ∃ v_llbc_i : LLBCVal,
            OwnValAppPlace env L Γ Γ_symB S γt (F.atIdx i) p_i p.1 p.2.1 pt_i v_llbc_i) -∗
      ([∗list] ℓ ∈ callRetShrLoansList vs,
        match S.get? (L ℓ) with | some pin => pin.tokOf γt 1 (L ℓ) | none => iprop(⌜False⌝)) -∗
      |={⊤}=> ∃ v_llbc : LLBCVal,
        OwnValAppPlace env L Γ Γ_symB S γt F p_dest (.tuple vs) (.tuple τs) destApp v_llbc

end Stage5And6Contracts

/-! ## Section 4: Silent Kernel Sanity Canaries -/

section SilentCanaries

private noncomputable example := @CharonStateInterpBody_split_ledgers
private noncomputable example := @CharonStateInterpBody_join_ledgers
private noncomputable example := @callArgsToAbs_build_ownCallArgs
private noncomputable example := @callFreshLoans_mint

end SilentCanaries

end Aeneas.IrisWP
