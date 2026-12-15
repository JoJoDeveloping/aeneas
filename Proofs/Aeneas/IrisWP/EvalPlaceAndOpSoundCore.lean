/-
  Phase-2 Hardened Place & Read-Target Evaluation Soundness — Core
  (`Proofs.Aeneas.IrisWP.EvalPlaceAndOpSoundCore`, Milestone `M57` Part 1).
-/
import Proofs.Aeneas.IrisWP.OwnStateSlotRes
import Proofs.Aeneas.IrisWP.CharonStateOps
import Proofs.Aeneas.IrisWP.CharonStateOpsPlaceCore
import Proofs.Aeneas.Sym.StateWF.SymEvalWFPending
import Proofs.LLBC.ExprValWP
import Proofs.LLBC.AstTactics

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `CharonEvalStaticWf`, Pure `Rat` Conservation, & `PendingRuntimeMatch` Algebra -/

section PendingInterpAndPureLaws

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Stability of `extHook : CharonExtPinHook T GF sc` across intra-procedural expression steps
    that leave `Ω.abs`, `edges`, `F_abs`, `shrReqs`, and `extShrRetired` unchanged, preserve
    `staticLoans`, `ectx.edgeRes`, and `ectx.consumers`, preserve `U` on active/external loans,
    and preserve `slotRes` on `.loan` (for external/abstracted loans), `.proj`, and `.edge`
    (`[[P1-XMOD-1]]`, `[[P1-EPO-2]]`). -/
def CharonExtPinExprStable (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc) : Prop :=
  ∀ (Ω₁ Ω₂ : SymState) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
    (S₁ S₂ : ShrLoanPin T GF Eff pc) (sr₁ sr₂ : SlotResMap sc.ctx GF)
    (U₁ U₂ : LLBC.Loan → Option Nat)
    (edges : List (HandoffEdge sc.ctx GF)) (ectx₁ ectx₂ : EdgeResCtx sc.ctx GF)
    (F_abs : AbsId → List AbsEntryFrac) (shrReqs : AbsId → List (LLBC.Loan × Qp))
    (extShrRetired : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)),
    Ω₂.abs = Ω₁.abs →
    (∀ ℓ ty, Ω₁.getStaticLoan? ℓ = some ty → Ω₂.getStaticLoan? ℓ = some ty ∧ L₂ ℓ = L₁ ℓ) →
    (∀ ℓ, (ℓ ∈ sc.ext.shrLoans ∨ ℓ ∈ sc.ext.mutLoans ∨ ∃ A ∈ Ω₁.abs, A.containsLoan ℓ = true) →
      L₂ ℓ = L₁ ℓ) →
    (∀ ℓp pin, S₁.get? ℓp = some pin → S₂.get? ℓp = some pin) →
    (∀ ℓ, (ℓ ∈ sc.ext.mutLoans ∨ ∃ A ∈ Ω₁.abs, A.containsLoan ℓ = true) →
      sr₂ (.loan ℓ) = sr₁ (.loan ℓ)) →
    (∀ σ r, sr₂ (.proj σ r) = sr₁ (.proj σ r)) →
    (∀ p c i, sr₂ (.edge p c i) = sr₁ (.edge p c i)) →
    (∀ ℓ_p, (∃ ℓ₀, (ℓ₀ ∈ Ω₁.allLoans ∨ ℓ₀ ∈ sc.ext.mutLoans) ∧ L₁ ℓ₀ = ℓ_p) →
      U₂ ℓ_p = U₁ ℓ_p) →
    ectx₂.edgeRes = ectx₁.edgeRes →
    ectx₂.consumers = ectx₁.consumers →
    extHook Ω₁ L₁ S₁ sr₁ U₁ edges ectx₁ F_abs shrReqs extShrRetired →
    extHook Ω₂ L₂ S₂ sr₂ U₂ edges ectx₂ F_abs shrReqs extShrRetired

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem charonExtPinExprStable_true (sc : CharonStateCtx T GF Eff pc krate fd) :
    CharonExtPinExprStable sc (fun _ _ _ _ _ _ _ _ _ _ => True) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem CharonExtPinExprStable.apply_same_ectx_sr_U
    {sc : CharonStateCtx T GF Eff pc krate fd} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    {Ω₁ Ω₂ : SymState} {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {sr : SlotResMap sc.ctx GF} {U : LLBC.Loan → Option Nat}
    {edges : List (HandoffEdge sc.ctx GF)} {ectx : EdgeResCtx sc.ctx GF}
    {F_abs : AbsId → List AbsEntryFrac} {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {extShrRetired : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    (habs : Ω₂.abs = Ω₁.abs)
    (hstat : ∀ ℓ ty, Ω₁.getStaticLoan? ℓ = some ty → Ω₂.getStaticLoan? ℓ = some ty)
    (hp : extHook Ω₁ L S sr U edges ectx F_abs shrReqs extShrRetired) :
    extHook Ω₂ L S sr U edges ectx F_abs shrReqs extShrRetired :=
  hstab Ω₁ Ω₂ L L S S sr sr U U edges ectx ectx F_abs shrReqs extShrRetired habs
    (fun ℓ ty hs => ⟨hstat ℓ ty hs, rfl⟩)
    (fun _ _ => rfl) (fun _ _ h => h)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) rfl rfl hp

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem CharonExtPinExprStable.of_abs_staticLoans_eq
    {sc : CharonStateCtx T GF Eff pc krate fd} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    {Ω₁ Ω₂ : SymState} {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {sr : SlotResMap sc.ctx GF} {U : LLBC.Loan → Option Nat}
    {edges : List (HandoffEdge sc.ctx GF)} {ectx : EdgeResCtx sc.ctx GF}
    {F_abs : AbsId → List AbsEntryFrac} {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {extShrRetired : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    (habs : Ω₂.abs = Ω₁.abs) (hstat : Ω₂.staticLoans = Ω₁.staticLoans)
    (hp : extHook Ω₁ L S sr U edges ectx F_abs shrReqs extShrRetired) :
    extHook Ω₂ L S sr U edges ectx F_abs shrReqs extShrRetired :=
  hstab.apply_same_ectx_sr_U habs (fun _ _ hs => by simpa [SymState.getStaticLoan?, hstat] using hs) hp

/-- Pure scalar carrier-to-MiniRust agreement (`Bool`, `Unsigned`, `Signed`, `Char`). -/
def CharonEvalScalarRel (sc : CharonStateCtx T GF Eff pc krate fd) :
    (s : ScalarTy) → sc.ctx.carrier (.scalar s) → MrValue → _root_.MiniRust.Ty → Prop
  | .Bool, a, mv, ty => mv = .Bool (cast sc.ctx.carrier_bool a) ∧ ty = .Bool
  | .Integer (.Unsigned uty), a, mv, ty =>
    mv = .Int (cast (sc.ctx.carrier_uint uty) a).val ∧ ty = .Int (UIntTy.toMiniIntType T uty)
  | .Integer (.Signed ity), a, mv, ty =>
    mv = .Int (cast (sc.ctx.carrier_int ity) a).val ∧ ty = .Int (IntTy.toMiniIntType T ity)
  | .Char, a, mv, ty =>
    mv = .Int (Int.ofNat (cast sc.ctx.carrier_char a).toNat) ∧ ty = IntType.charType
  | .Float _, _, _, _ => False

/-- Agreement of two `SymExecEnv`s on all active symbols and loans of `Ω` (`[P1-Basic-4]`). -/
def SymEnvValsAgreeOn {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Ω : SymState) (env₀ env₁ : SymExecEnv ctx) : Prop :=
  (∀ σ ∈ Ω.allSyms, ∀ τ, env₁.vals.sym σ τ = env₀.vals.sym σ τ) ∧
  (∀ ℓ ∈ Ω.allLoans, ∀ τ, env₁.vals.stat ℓ τ = env₀.vals.stat ℓ τ) ∧
  env₁.innerOrigin = env₀.innerOrigin

/-- Symbol-valuation agreement of two `SymExecEnv`s on all active symbols of `Ω`
    (preserved across fresh `insertVal`, `RefreshCopyValRange`, and `mintFreshLoan`). -/
def SymEnvValsAgreeSymOn {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Ω : SymState) (env₀ env₁ : SymExecEnv ctx) : Prop :=
  ∀ σ ∈ Ω.allSyms, ∀ τ, env₁.vals.sym σ τ = env₀.vals.sym σ τ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem SymEnvValsAgreeSymOn_refl {ctx : PolyTyCtx Eff krate fd} (Ω : SymState) (env : SymExecEnv ctx) :
    SymEnvValsAgreeSymOn Ω env env := fun _ _ _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem SymEnvValsAgreeSymOn_of_agreeOn {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {e₀ e₁ : SymExecEnv ctx}
    (h : SymEnvValsAgreeOn Ω e₀ e₁) : SymEnvValsAgreeSymOn Ω e₀ e₁ := h.1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem SymEnvValsAgreeSymOn_mono_state {ctx : PolyTyCtx Eff krate fd} {Ω₁ Ω₂ : SymState} {e₀ e₁ : SymExecEnv ctx}
    (h : SymEnvValsAgreeSymOn Ω₁ e₀ e₁) (hsyms : ∀ σ ∈ Ω₂.allSyms, σ ∈ Ω₁.allSyms) :
    SymEnvValsAgreeSymOn Ω₂ e₀ e₁ := fun σ hσ τ => h σ (hsyms σ hσ) τ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem SymEnvValsAgreeSymOn_trans_sub {ctx : PolyTyCtx Eff krate fd} {Ω₁ Ω₂ : SymState} {e₀ e₁ e₂ : SymExecEnv ctx}
    (h01 : SymEnvValsAgreeSymOn Ω₁ e₀ e₁) (h12 : SymEnvValsAgreeSymOn Ω₂ e₁ e₂)
    (hsyms : ∀ σ ∈ Ω₂.allSyms, σ ∈ Ω₁.allSyms) : SymEnvValsAgreeSymOn Ω₂ e₀ e₂ :=
  fun σ hσ τ => (h12 σ hσ τ).trans (h01 σ (hsyms σ hσ) τ)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem SymExecEnv_mintFreshLoan_vals_eq {ctx : PolyTyCtx Eff krate fd}
    (env : SymExecEnv ctx) (liveLoans : List LLBC.Loan) (ℓ : LLBC.Loan) :
    (env.mintFreshLoan liveLoans ℓ).vals = env.vals := by unfold SymExecEnv.mintFreshLoan; dsimp only; split <;> rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem SymEnvValsAgreeSymOn_mintFreshLoan_right {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {e₀ e₁ : SymExecEnv ctx}
    (h : SymEnvValsAgreeSymOn Ω e₀ e₁) (liveLoans : List LLBC.Loan) (ℓ : LLBC.Loan) :
    SymEnvValsAgreeSymOn Ω e₀ (e₁.mintFreshLoan liveLoans ℓ) := by
  intro σ hσ τ; rw [SymExecEnv_mintFreshLoan_vals_eq]; exact h σ hσ τ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem SymEnvValsAgreeSymOn_insertVal_fresh {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} (env : SymExecEnv ctx)
    {σ_new : SymId} (τ_new : SymTy) (a_new : ctx.carrier τ_new) (hfr : Ω.SymFresh σ_new) :
    SymEnvValsAgreeSymOn Ω env (env.insertVal σ_new τ_new a_new) := by
  intro σ hσ τ
  have hne : σ ≠ σ_new := fun he => (SymState.SymFresh_iff_not_mem_allSyms Ω σ_new).mp hfr (he ▸ hσ)
  simp [SymExecEnv.insertVal, SymValEnv.insert, hne]

/-- Monotone preservation of all already-populated `SymExecEnv.vals` bindings. -/
def SymEnvValsMono {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (env₁ env₂ : SymExecEnv ctx) : Prop :=
  (∀ σ τ v, env₁.vals.sym σ τ = some v → env₂.vals.sym σ τ = some v) ∧
  (∀ ℓ τ v, env₁.vals.stat ℓ τ = some v → env₂.vals.stat ℓ τ = some v) ∧
  env₂.innerOrigin = env₁.innerOrigin

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem SymEnvValsAgreeOn_refl {ctx : PolyTyCtx Eff krate fd} (Ω : SymState) (env : SymExecEnv ctx) :
    SymEnvValsAgreeOn Ω env env := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem SymEnvValsAgreeOn_mono_state {ctx : PolyTyCtx Eff krate fd} {Ω₁ Ω₂ : SymState} {e₀ e₁ : SymExecEnv ctx}
    (h : SymEnvValsAgreeOn Ω₁ e₀ e₁) (hsyms : ∀ σ ∈ Ω₂.allSyms, σ ∈ Ω₁.allSyms)
    (hloans : ∀ ℓ ∈ Ω₂.allLoans, ℓ ∈ Ω₁.allLoans) : SymEnvValsAgreeOn Ω₂ e₀ e₁ :=
  ⟨fun σ hσ τ => h.1 σ (hsyms σ hσ) τ, fun ℓ hℓ τ => h.2.1 ℓ (hloans ℓ hℓ) τ, h.2.2⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem SymEnvValsAgreeOn_trans_sub {ctx : PolyTyCtx Eff krate fd} {Ω₁ Ω₂ : SymState} {e₀ e₁ e₂ : SymExecEnv ctx}
    (h01 : SymEnvValsAgreeOn Ω₁ e₀ e₁) (h12 : SymEnvValsAgreeOn Ω₂ e₁ e₂)
    (hsyms : ∀ σ ∈ Ω₂.allSyms, σ ∈ Ω₁.allSyms) (hloans : ∀ ℓ ∈ Ω₂.allLoans, ℓ ∈ Ω₁.allLoans) :
    SymEnvValsAgreeOn Ω₂ e₀ e₂ :=
  ⟨fun σ hσ τ => (h12.1 σ hσ τ).trans (h01.1 σ (hsyms σ hσ) τ),
   fun ℓ hℓ τ => (h12.2.1 ℓ hℓ τ).trans (h01.2.1 ℓ (hloans ℓ hℓ) τ), h12.2.2.trans h01.2.2⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem SymEnvValsMono_refl {ctx : PolyTyCtx Eff krate fd} (env : SymExecEnv ctx) :
    SymEnvValsMono env env := ⟨fun _ _ _ h => h, fun _ _ _ h => h, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem SymEnvValsMono_trans {ctx : PolyTyCtx Eff krate fd} {e₀ e₁ e₂ : SymExecEnv ctx}
    (h01 : SymEnvValsMono e₀ e₁) (h12 : SymEnvValsMono e₁ e₂) : SymEnvValsMono e₀ e₂ :=
  ⟨fun σ τ v h => h12.1 σ τ v (h01.1 σ τ v h), fun ℓ τ v h => h12.2.1 ℓ τ v (h01.2.1 ℓ τ v h), h12.2.2.trans h01.2.2⟩

/-- Cofinite anonymous slot IDs allocated left-to-right by `pushPendingAnons Ω vs`. -/
def pendingSlotIds : SymState → List SymVal → List LLBC.Unnamed
  | _, [] => []
  | Ω, v :: vs => Ω.freshAnon :: pendingSlotIds (pushPendingAnon Ω v) vs

@[simp] theorem pendingSlotIds_nil (Ω : SymState) : pendingSlotIds Ω [] = [] := rfl

@[simp] theorem pendingSlotIds_cons (Ω : SymState) (v : SymVal) (vs : List SymVal) :
    pendingSlotIds Ω (v :: vs) = Ω.freshAnon :: pendingSlotIds (pushPendingAnon Ω v) vs := rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem pendingSlotIds_append (Ω : SymState) :
    ∀ (vs₁ vs₂ : List SymVal),
      pendingSlotIds Ω (vs₁ ++ vs₂) =
        pendingSlotIds Ω vs₁ ++ pendingSlotIds (pushPendingAnons Ω vs₁) vs₂
  | [], _ => rfl
  | v :: vs₁, vs₂ => by
    simp only [List.cons_append, pendingSlotIds_cons, pushPendingAnons_cons,
      pendingSlotIds_append (pushPendingAnon Ω v) vs₁ vs₂]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem pendingSlotIds_fresh_in_base :
    ∀ (Ω : SymState) (vs : List SymVal), ∀ u ∈ pendingSlotIds Ω vs, Ω.getAnon? u = none
  | _, [], _, h => by cases h
  | Ω, v :: vs, u, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact Ω.freshAnon_isFresh
    · have h1 := pendingSlotIds_fresh_in_base (pushPendingAnon Ω v) vs u htl
      by_cases heq : u = Ω.freshAnon
      · subst heq; exact Ω.freshAnon_isFresh
      · simpa [pushPendingAnon, SymState.getAnon?_setAnon_ne Ω v (Ne.symm heq)] using h1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem pendingSlotIds_mem_getAnon?_isSome :
    ∀ (Ω : SymState) (vs : List SymVal),
      ∀ u ∈ pendingSlotIds Ω vs, (pushPendingAnons Ω vs).getAnon? u ≠ none
  | _, [], _, h => by cases h
  | Ω, v :: vs, u, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · intro hnone
      by_cases hmem : Ω.freshAnon ∈ pendingSlotIds (pushPendingAnon Ω v) vs
      · exact pendingSlotIds_mem_getAnon?_isSome (pushPendingAnon Ω v) vs Ω.freshAnon hmem hnone
      · have hpres : ∀ (Ω₀ : SymState) (ws : List SymVal),
            Ω.freshAnon ∉ pendingSlotIds Ω₀ ws →
            (pushPendingAnons Ω₀ ws).getAnon? Ω.freshAnon = Ω₀.getAnon? Ω.freshAnon := by
          intro Ω₀ ws; induction ws generalizing Ω₀ with
          | nil => intro _; rfl
          | cons w ws ih =>
            intro hnm; simp only [pendingSlotIds_cons, List.mem_cons, not_or] at hnm
            rw [pushPendingAnons_cons, ih (pushPendingAnon Ω₀ w) hnm.2]
            exact SymState.getAnon?_setAnon_ne Ω₀ w (Ne.symm hnm.1)
        rw [pushPendingAnons_cons, hpres (pushPendingAnon Ω v) vs hmem,
          pushPendingAnon, SymState.getAnon?_setAnon_self] at hnone
        cases hnone
    · exact pendingSlotIds_mem_getAnon?_isSome (pushPendingAnon Ω v) vs u htl

/-- Witness preservation across an expression step while `pendingVs` is in flight. -/
def PendingWitPreserves {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω₁ Ω₂ : SymState} {pendingVs₁ pendingVs₂ : List SymVal} {env₁ env₂ : SymExecEnv sc.ctx}
    (pendingVs : List SymVal)
    (wit₁ : CharonStateWit sc γt (pushPendingAnons Ω₁ pendingVs₁) env₁)
    (wit₂ : CharonStateWit sc γt (pushPendingAnons Ω₂ pendingVs₂) env₂) : Prop :=
  ∀ u ∈ pendingSlotIds Ω₁ pendingVs,
    wit₂.anonTy? u = wit₁.anonTy? u ∧ wit₂.anonApp? u = wit₁.anonApp? u ∧ wit₂.llbcAnon u = wit₁.llbcAnon u ∧
    ∀ w ∈ pendingVs, ∀ τ_dst v_llbc',
      OwnValLoanFrac sc.env wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S γt (wit₁.F_anon u) w τ_dst v_llbc' ⊣⊢@{IProp GF}
        OwnValLoanFrac sc.env wit₂.L wit₂.Γ wit₂.Γ_symB wit₂.S γt (wit₂.F_anon u) w τ_dst v_llbc'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem PendingWitPreserves_refl {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω : SymState} {pendingVs₀ : List SymVal} {env : SymExecEnv sc.ctx}
    (pendingVs : List SymVal) (wit : CharonStateWit sc γt (pushPendingAnons Ω pendingVs₀) env) :
    PendingWitPreserves pendingVs wit wit := fun _ _ => ⟨rfl, rfl, rfl, fun _ _ _ _ => .rfl⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem PendingWitPreserves_trans {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω₁ Ω₂ Ω₃ : SymState} {vs₁ vs₂ vs₃ : List SymVal} {env₁ env₂ env₃ : SymExecEnv sc.ctx} {pendingVs : List SymVal}
    {wit₁ : CharonStateWit sc γt (pushPendingAnons Ω₁ vs₁) env₁}
    {wit₂ : CharonStateWit sc γt (pushPendingAnons Ω₂ vs₂) env₂}
    {wit₃ : CharonStateWit sc γt (pushPendingAnons Ω₃ vs₃) env₃}
    (hids : pendingSlotIds Ω₂ pendingVs = pendingSlotIds Ω₁ pendingVs)
    (h12 : PendingWitPreserves pendingVs wit₁ wit₂) (h23 : PendingWitPreserves pendingVs wit₂ wit₃) :
    PendingWitPreserves pendingVs wit₁ wit₃ := by
  intro u hu; obtain ⟨a1, a2, a3, a4⟩ := h12 u hu; obtain ⟨b1, b2, b3, b4⟩ := h23 u (hids ▸ hu)
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, fun w hw τ_d v_l => (a4 w hw τ_d v_l).trans (b4 w hw τ_d v_l)⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem PendingWitPreserves_of_eq_ctx {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω₁ Ω₂ : SymState} {vs₁ vs₂ : List SymVal} {env₁ env₂ : SymExecEnv sc.ctx} {pendingVs : List SymVal}
    {wit₁ : CharonStateWit sc γt (pushPendingAnons Ω₁ vs₁) env₁}
    {wit₂ : CharonStateWit sc γt (pushPendingAnons Ω₂ vs₂) env₂}
    (hL : wit₂.L = wit₁.L) (hΓ : wit₂.Γ = wit₁.Γ) (hΓb : wit₂.Γ_symB = wit₁.Γ_symB) (hS : wit₂.S = wit₁.S)
    (han : ∀ u ∈ pendingSlotIds Ω₁ pendingVs,
      wit₂.anonTy? u = wit₁.anonTy? u ∧ wit₂.anonApp? u = wit₁.anonApp? u ∧
      wit₂.F_anon u = wit₁.F_anon u ∧ wit₂.llbcAnon u = wit₁.llbcAnon u) :
    PendingWitPreserves pendingVs wit₁ wit₂ := by
  intro u hu; obtain ⟨h1, h2, h3, h4⟩ := han u hu; refine ⟨h1, h2, h4, fun _ _ _ _ => ?_⟩
  rw [hL, hΓ, hΓb, hS, h3]; exact .rfl

/-- Phase-2 static function-entry invariant bundle for `(sc, ctx)` (`Type 2`). -/
structure CharonEvalStaticWf
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc SemCtx.empty) : Type 2 where
  hkrate            : ctx.krate = krate.erase
  hfd               : ctx.fd = fd.erase
  hptr8             : ctx.ptrSize = 8
  hPtrBytes8        : (Target.ptrSize T).bytesNat = 8
  hWidePtrWf        : Target.WidePtrWf T
  hκ                : sc.env.hκ.toInstCtx = ctx.κ
  henvKrate         : sc.env.krate = krate
  hargCount         : sc.argCount = ctx.sb.argCount
  hFuel             : BundleFuelStable T pc.bundle
  hSemWf            : SemCtxOwnValWf (SemCtx.empty (T := T) (GF := GF) (pc := pc))
  hShareWf          : SemCtxShareWf (SemCtx.empty (T := T) (GF := GF) (pc := pc))
  sglob_loans_nodup : sc.sglob.LoansNodup
  sglobSig_backed   :
    ∀ gid entry, sc.sglobSig gid = some entry →
      ∃ (eg : Aeneas.IrisWP.StaticGlobalEntry T GF Eff pc) (hresH : sc.env.resolve? entry.symTy = some eg.H),
        eg ∈ sc.sglob.entries ∧ eg.staticLoan = entry.loanId ∧
        eg.symTy = entry.symTy ∧ sc.bridge.rel entry.symTy eg.H hresH entry.layer1 eg.hiVal
  sglobSig_noBorrows : ∀ gid entry, sc.sglobSig gid = some entry → entry.symTy.hasBorrows = false
  compat_eqUpToRegions :
    ∀ {τ₁ τ₂ : SymTy} {t₁ t₂ : TyApp} {rty₁ rty₂ : ResolvedTy},
      τ₁.eqUpToRegions τ₂ = true → SymTyAppCompat sc.env τ₁ t₁ → SymTyAppCompat sc.env τ₂ t₂ →
      TyApp.resolve? T pc ctx.κ t₁ false 64 = .ok rty₁ → TyApp.resolve? T pc ctx.κ t₂ false 64 = .ok rty₂ →
      rty₁.ty = rty₂.ty ∧ rty₁.pointee = rty₂.pointee ∧
      (∀ γt p v, (evalTyAppPreds ctx.κ t₁).ownPlace γt p v ⊣⊢@{IProp GF} (evalTyAppPreds ctx.κ t₂).ownPlace γt p v) ∧
      (∀ γt q p v, (evalTyAppPreds ctx.κ t₁).shrPlace γt q p v ⊣⊢@{IProp GF} (evalTyAppPreds ctx.κ t₂).shrPlace γt q p v) ∧
      (∀ γt v, (evalTyAppPreds ctx.κ t₁).ownNoAddr γt v ⊣⊢@{IProp GF} (evalTyAppPreds ctx.κ t₂).ownNoAddr γt v) ∧
      (∀ v mv, concretizesApp ctx.κ t₁ v mv 64 ⊣⊢@{IProp GF} concretizesApp ctx.κ t₂ v mv 64) ∧
      (∀ L Γ Γ_symB S γt F v_sym v_llbc,
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F v_sym τ₁ v_llbc ⊣⊢@{IProp GF}
          OwnValLoanFrac sc.env L Γ Γ_symB S γt F v_sym τ₂ v_llbc)
  operandLoad_inv :
    ∀ (pl : TcbPlace) (isCopy : Bool) (mOp : PolyValueExpr) (mmOp : ValueExpr),
      (∀ base, pl.kind ≠ .Projection base .PtrMetadata) →
      packedSubsliceInfoAny? ctx.krate pl = none →
      OperandLowers ctx.krate ctx.ptrSize pc.bundle (if isCopy then .Copy pl else .Move pl) mOp →
      ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp →
      ∃ mPl mmPl,
        mOp = .Load mPl ∧ mmOp = .Load mmPl ∧
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl mPl ∧
        PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPl mmPl
  /-- Zero-step halving extraction from `wit.dynStatRes` for dynamic `&'static T` loans (`[P1-EPO-2]`). -/
  dynStatRes_halve_keepAnons_p2 :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω_pl : SymState) (pendingVs : List SymVal) (env_exec : SymExecEnv sc.ctx)
      (wit : CharonStateWit sc γt (pushPendingAnons Ω_pl pendingVs) env_exec)
      (extHook : CharonExtPinHook T GF sc)
      {ℓ : LLBC.Loan} {symTy : SymTy},
      (pushPendingAnons Ω_pl pendingVs).getStaticLoan? ℓ = some symTy →
      (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ) →
      CharonStateInterpBodyPending sc γt γf fr Ω_pl pendingVs env_exec wit extHook ⊢@{IProp GF}
        ∃ (e : DynStaticShrLoanReserveEntry T GF sc.env sc.ctx sc.bridge wit.S wit.L γt env_exec.vals ℓ symTy)
          (wit' : CharonStateWit sc γt (pushPendingAnons Ω_pl pendingVs) env_exec),
          ⌜wit'.L = wit.L ∧ wit'.S = wit.S ∧ wit'.placeValWit = wit.placeValWit ∧ PendingWitPreserves pendingVs wit wit'⌝ ∗
          hiLoanShrTok e.H γt e.q_res.half (wit.L ℓ) e.a_hi e.w_pin e.u_pin ∗
          CharonStateInterpBodyPending sc γt γf fr Ω_pl pendingVs env_exec wit' extHook
  /-- Persistent runtime place evaluation pin indexed by `CharonPlaceValWit` (`[XM-EPO-1]`, `[P0-PIN-WIT]`). -/
  placeStepPin :
    CharonPlaceValWit T GF Eff pc → StackFrame (BasicMem T) → SymState → MiniRust.LLBC.Reg.Place → SymPlace →
      MrPlace → _root_.MiniRust.Ty → IProp GF
  placeStepPin_persistent :
    ∀ vw fr Ω pl sp p_mr ty_mr, Persistent (placeStepPin vw fr Ω pl sp p_mr ty_mr)
  placeStepPin_agree :
    ∀ vw fr Ω pl sp p₁ ty₁ p₂ ty₂,
      placeStepPin vw fr Ω pl sp p₁ ty₁ ∗ placeStepPin vw fr Ω pl sp p₂ ty₂ ⊢@{IProp GF} ⌜p₁ = p₂ ∧ ty₁ = ty₂⌝
  /-- Linear lockstep `LPlaceWP` synchronized with `EvalPlaceExprRange` over `[s₀, s₁)` (`[P1-B1]`, `[XM-EPO-1]`, `[P0-PIN-WIT]`). -/
  placeStep_lockstep_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      (fr : StackFrame (BasicMem T)) {s₀ s₁ : SymId} (Ω Ω₁ : SymState)
      (pending : List (PendingEntry T)) (env_exec : SymExecEnv sc.ctx)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr) (isAddrOf : Bool)
      (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonExtPinExprStable sc extHook →
      fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true →
      EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl →
      (∀ σ, s₀ ≤ σ → σ < s₁ → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false) →
      PlaceBoundsOk Ω₁ sp →
      PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace →
      PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv isAddrOf mPlace mmPlace →
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ env₁ (wit₁ : CharonStateWit sc ci.γt (pushPendingAnons Ω₁ (pending.map Prod.fst)) env₁) p_mr ty_mr,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω₁ (pending.map Prod.fst)) env_exec env₁⌝ -∗
        Ψ env₁ -∗
        placeStepPin wit₁.placeValWit fr (pushPendingAnons Ω₁ (pending.map Prod.fst)) pl sp p_mr ty_mr -∗
        CharonSimInvPendingAt sc ci TermPost extPin fr Ω₁ pending env₁ wit₁ extHook -∗
        Φ p_mr ty_mr) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
        mmPlace Φ
  /-- Pre-Rvalue destination evaluation producing persistent `CharonDestPre` (`[P1-B1]`). -/
  destPre_lplaceWP_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
      (fr : StackFrame (BasicMem T)) (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
      (dest : MiniRust.LLBC.Reg.Place) (rv : MiniRust.LLBC.Reg.Rvalue)
      (v_new : SymVal) (τ_new : SymTy) (sp : SymPlace) (h_dest : SymHole)
      (it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new))
      (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
      (mDest : PolyPlaceExpr) (mmDest : PlaceExpr)
      (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF),
      CharonExtPinExprStable sc extHook →
      fdPlaceAstWf krate fd sc.ctx.aliasFuel dest = true →
      EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω rv v_new τ_new Ω₁ it_rv →
      EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl →
      PlaceBoundsOk Ω₂ sp → ResolvePlace Ω₂ sp h_dest →
      noAliasedBoxDerefPtr Ω₂ sp = true →
      PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest →
      PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest →
      CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      (∀ p ty,
        CharonDestPre sc ci TermPost extPin fr Ω dest p ty extHook -∗
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
        Φ p ty) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask
        { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
        mmDest Φ
  /-- Phase-2 `Copy` target focus & shared-borrow fraction halving over `CharonStateInterpBodyPending`
      with concrete `checkValueDerefLang` witness (`[P1-B108-1]`, `[XM-EPO-1]`). -/
  copyTarget_split_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      (fr : StackFrame (BasicMem T)) (Ω_pl : SymState) (pendingVs : List SymVal)
      (env₁ : SymExecEnv sc.ctx) {F_upd : CoPset}
      (wit : CharonStateWit sc ci.γt (pushPendingAnons Ω_pl pendingVs) env₁)
      (extHook : CharonExtPinHook T GF sc)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_mr : MrPlace) (ty_mr : _root_.MiniRust.Ty)
      (t : SymReadTarget) (v v_copy : SymVal) (τ : SymTy) (newSyms : List SymId)
      (upd : SymValEnv sc.ctx → SymValEnv sc.ctx) (a_out : sc.ctx.carrier τ),
      CharonExtPinExprStable sc extHook →
      PlaceBoundsOk Ω_pl sp →
      ResolvePlaceRead Ω_pl sp t →
      ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_pl t v τ →
      (∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ τ.eqUpToRegions ty_pl = true) →
      v.hasLoans = false → v.hasMutOrResBorrows = false → v.hasNoBot = true →
      τ.isCopyable krate sc.opaqueAdts sc.ctx = true →
      RefreshCopyVal krate sc.ctx Ω_pl v v_copy newSyms upd →
      (∀ σ ∈ symsInVal v_copy, ∀ w ∈ pendingVs, w.containsSym σ = false) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_pl env₁.vals v τ a_out →
      placeStepPin wit.placeValWit fr (pushPendingAnons Ω_pl pendingVs) pl sp p_mr ty_mr ∗
        CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω_pl pendingVs env₁ wit extHook ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ F_upd
        (iprop(∃ (t_app : TyApp) (rty : ResolvedTy) (v_sh : LLBCVal) (R_pl : IProp GF),
          ⌜ty_mr = rty.ty ∧
            SymTyAppCompat sc.env τ t_app ∧
            TyApp.TraitRefsWf T pc.env.prog t_app ∧ TyAppNoCycleStubs t_app ∧
            TyApp.resolve? T pc ctx.κ t_app false 64 = .ok rty ∧
            rty.pointee.layout.isSized = true ∧ rty.ty.Wf T pc.env.prog ∧
            IsCopyApp ctx.κ t_app ∧ IsShrCopyApp ctx.κ t_app rty ∧
            v_sh ≠ .bot ∧ v_sh.hasOuterLoan = false ∧ v_sh.hasNoBot = true ∧
            v_sh.hasNoOuterUnsafeCell = true ∧
            (rty.pointee.freeze = true ∨ v_sh.hasNoOuterAdt = true) ∧
            (∀ p_h v_in, v_sh ≠ .box p_h v_in) ∧
            SymEnvValsAgreeOn (pushPendingAnons Ω_pl pendingVs) env₁ (env₁.withVals upd) ∧
            (∀ s (hs : τ = .scalar s) (mv : MrValue),
              concretizesApp ctx.κ t_app v_sh mv 64 ⊢@{IProp GF}
                ⌜CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) a_out) mv rty.ty⌝) ∧
            (∀ mv, iprop(concretizesApp ctx.κ t_app v_sh mv 64 ∗
                (evalTyAppPreds ctx.κ t_app).ownNoAddr ci.γt v_sh ∗ R_pl) ⊢@{IProp GF}
              WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv rty.ty).run) @>
                langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
                {{ fun () => iprop(concretizesApp ctx.κ t_app v_sh mv 64 ∗
                  (evalTyAppPreds ctx.κ t_app).ownNoAddr ci.γt v_sh ∗ R_pl) }})⌝ ∗
          R_pl ∗
          (((evalTyAppPreds ctx.κ t_app).ownPlace ci.γt p_mr v_sh ∗
              (∀ mv,
                val_valid T pc.env mv rty.ty -∗
                concretizesApp ctx.κ t_app v_sh mv 64 -∗
                R_pl -∗
                (evalTyAppPreds ctx.κ t_app).ownPlace ci.γt p_mr v_sh -∗
                (evalTyAppPreds ctx.κ t_app).ownNoAddr ci.γt v_sh -∗
                LUpd1 ctx.κ ci.γt ci.γf ⊤ F_upd
                  (iprop(∃ wit' : CharonStateWit sc ci.γt (pushPendingAnons Ω_pl (pendingVs ++ [v_copy])) (env₁.withVals upd),
                    ⌜PendingWitPreserves pendingVs wit wit'⌝ ∗
                    CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω_pl (pendingVs ++ [v_copy]) (env₁.withVals upd) wit' extHook ∗
                    PendingRuntimeOne sc ci TermPost wit'.L wit'.Γ wit'.Γ_symB wit'.S
                      wit'.anonTy? wit'.anonApp? wit'.F_anon wit'.llbcAnon
                      (pushPendingAnons Ω_pl pendingVs).freshAnon v_copy τ mv rty.ty)))) ∨
           (∃ q : Qp,
              (evalTyAppPreds ctx.κ t_app).shrPlace ci.γt q p_mr v_sh ∗
              (∀ mv,
                val_valid T pc.env mv rty.ty -∗
                concretizesApp ctx.κ t_app v_sh mv 64 -∗
                R_pl -∗
                (evalTyAppPreds ctx.κ t_app).shrPlace ci.γt q p_mr v_sh -∗
                (evalTyAppPreds ctx.κ t_app).ownNoAddr ci.γt v_sh -∗
                LUpd1 ctx.κ ci.γt ci.γf ⊤ F_upd
                  (iprop(∃ wit' : CharonStateWit sc ci.γt (pushPendingAnons Ω_pl (pendingVs ++ [v_copy])) (env₁.withVals upd),
                    ⌜PendingWitPreserves pendingVs wit wit'⌝ ∗
                    CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω_pl (pendingVs ++ [v_copy]) (env₁.withVals upd) wit' extHook ∗
                    PendingRuntimeOne sc ci TermPost wit'.L wit'.Γ wit'.Γ_symB wit'.S
                      wit'.anonTy? wit'.anonApp? wit'.F_anon wit'.llbcAnon
                      (pushPendingAnons Ω_pl pendingVs).freshAnon v_copy τ mv rty.ty)))))))
  /-- Shared-copy decoding for `EvalOperandWith.copyStatic` over `CharonStateInterpBodyPending` (`[P1-1]`). -/
  copyStatic_focus_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      (fr : StackFrame (BasicMem T)) (Ω_pl : SymState) (pendingVs : List SymVal)
      (env₁ : SymExecEnv sc.ctx) {F_upd : CoPset}
      (wit : CharonStateWit sc ci.γt (pushPendingAnons Ω_pl pendingVs) env₁)
      (extHook : CharonExtPinHook T GF sc)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_mr : MrPlace) (ty_mr : _root_.MiniRust.Ty)
      (t : SymReadTarget) (gid : GlobalDeclId)
      (entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd sc.ctx)
      (eg₀ : Aeneas.IrisWP.StaticGlobalEntry T GF Eff pc),
      CharonExtPinExprStable sc extHook →
      PlaceBoundsOk Ω_pl sp → ResolvePlaceRead Ω_pl sp t →
      ((t = .staticLoan entry.loanId entry.symTy [] ∧
          Ω_pl.getStaticLoan? entry.loanId = some entry.symTy) ∨ t = .global gid []) →
      eg₀ ∈ sc.sglob.entries → eg₀.staticLoan = entry.loanId → eg₀.symTy = entry.symTy →
      sc.sglobSig gid = some entry →
      (∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ entry.symTy.eqUpToRegions ty_pl = true) →
      entry.symTy.isCopyable krate sc.opaqueAdts sc.ctx = true →
      entry.symTy.hasBorrows = false →
      (placeStepPin wit.placeValWit fr (pushPendingAnons Ω_pl pendingVs) pl sp p_mr ty_mr ∗
        CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω_pl pendingVs env₁ wit extHook ⊢@{IProp GF}
        LUpd1 ctx.κ ci.γt ci.γf ⊤ F_upd
          (iprop(∃ (q_read : Qp) (t_app : TyApp) (rty : ResolvedTy)
            (u_pin : LLBCVal) (R_pl : IProp GF)
            (wit₁ : CharonStateWit sc ci.γt (pushPendingAnons Ω_pl pendingVs) env₁),
            ⌜ty_mr = rty.ty ∧
              PendingWitPreserves pendingVs wit wit₁ ∧
              SymTyAppCompat sc.env entry.symTy t_app ∧
              TyApp.TraitRefsWf T pc.env.prog t_app ∧ TyAppNoCycleStubs t_app ∧
              TyApp.resolve? T pc ctx.κ t_app false 64 = .ok rty ∧
              rty.pointee.layout.isSized = true ∧ rty.ty.Wf T pc.env.prog ∧
              IsShrCopyApp ctx.κ t_app rty ∧
              u_pin ≠ .bot ∧ u_pin.hasOuterLoan = false ∧ u_pin.hasNoBot = true ∧
              u_pin.hasNoOuterUnsafeCell = true ∧
              (rty.pointee.freeze = true ∨ u_pin.hasNoOuterAdt = true) ∧
              (∀ p_h v_in, u_pin ≠ .box p_h v_in) ∧
              (∀ (hresH : sc.env.resolve? entry.symTy = some eg₀.H),
                sc.bridge.rel entry.symTy eg₀.H hresH entry.layer1 eg₀.hiVal →
                ∀ s (hs : entry.symTy = .scalar s) (mv : MrValue),
                  concretizesApp ctx.κ t_app u_pin mv 64 ⊢@{IProp GF}
                    ⌜CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) entry.layer1) mv rty.ty⌝) ∧
              (∀ mv, iprop(concretizesApp ctx.κ t_app u_pin mv 64 ∗
                  (evalTyAppPreds ctx.κ t_app).ownNoAddr ci.γt u_pin ∗ R_pl) ⊢@{IProp GF}
                WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv rty.ty).run) @>
                  langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
                  {{ fun () => iprop(concretizesApp ctx.κ t_app u_pin mv 64 ∗
                    (evalTyAppPreds ctx.κ t_app).ownNoAddr ci.γt u_pin ∗ R_pl) }})⌝ ∗
            □ eg₀.H.ownRel ci.γt eg₀.hiVal u_pin ∗
            (evalTyAppPreds ctx.κ t_app).shrPlace ci.γt q_read p_mr u_pin ∗
            R_pl ∗
            (∀ mv,
              R_pl -∗
              (evalTyAppPreds ctx.κ t_app).shrPlace ci.γt q_read p_mr u_pin -∗
              LUpd1 ctx.κ ci.γt ci.γf ⊤ F_upd
                (iprop(∃ D_deref : IProp GF,
                  ⌜iprop(concretizesApp ctx.κ t_app u_pin mv 64 ∗
                      (evalTyAppPreds ctx.κ t_app).ownNoAddr ci.γt u_pin ∗ D_deref) ⊢@{IProp GF}
                    WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv rty.ty).run) @>
                      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
                      {{ fun () => iprop(concretizesApp ctx.κ t_app u_pin mv 64 ∗
                        (evalTyAppPreds ctx.κ t_app).ownNoAddr ci.γt u_pin ∗ D_deref) }}⌝ ∗
                  D_deref ∗
                  CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω_pl pendingVs env₁ wit₁ extHook))))))
  /-- Dynamic `&'static T` copy focus over `CharonStateInterpBodyPending` (`[P1-1]`). -/
  copyDynStatic_focus_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      (fr : StackFrame (BasicMem T)) (Ω_pl : SymState) (pendingVs : List SymVal)
      (env₁ : SymExecEnv sc.ctx) {F_upd : CoPset}
      (wit : CharonStateWit sc ci.γt (pushPendingAnons Ω_pl pendingVs) env₁)
      (extHook : CharonExtPinHook T GF sc)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_mr : MrPlace) (ty_mr : _root_.MiniRust.Ty)
      (ℓ : LLBC.Loan) (ty : SymTy)
      (e_dyn : DynStaticShrLoanReserveEntry T GF sc.env sc.ctx sc.bridge wit.S wit.L ci.γt env₁.vals ℓ ty),
      (∀ w ∈ pendingVs, w.hasLoans = false) →
      PlaceBoundsOk Ω_pl sp →
      ResolvePlaceRead Ω_pl sp (.staticLoan ℓ ty []) →
      (pushPendingAnons Ω_pl pendingVs).getStaticLoan? ℓ = some ty →
      (∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true) →
      ty.isCopyable krate sc.opaqueAdts sc.ctx = true →
      placeStepPin wit.placeValWit fr (pushPendingAnons Ω_pl pendingVs) pl sp p_mr ty_mr ∗
        CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω_pl pendingVs env₁ wit extHook ∗
        hiLoanShrTok e_dyn.H ci.γt e_dyn.q_res.half (wit.L ℓ) e_dyn.a_hi e_dyn.w_pin e_dyn.u_pin ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ F_upd
        (iprop(∃ (t_app : TyApp) (rty : ResolvedTy) (R_pl : IProp GF),
          ⌜ty_mr = rty.ty ∧
            SymTyAppCompat sc.env ty t_app ∧
            TyApp.TraitRefsWf T pc.env.prog t_app ∧ TyAppNoCycleStubs t_app ∧
            TyApp.resolve? T pc ctx.κ t_app false 64 = .ok rty ∧
            rty.pointee.layout.isSized = true ∧ rty.ty.Wf T pc.env.prog ∧
            IsShrCopyApp ctx.κ t_app rty ∧
            ty.hasBorrows = false ∧
            e_dyn.u_pin ≠ .bot ∧ e_dyn.u_pin.hasOuterLoan = false ∧
            e_dyn.u_pin.hasNoBot = true ∧ e_dyn.u_pin.hasNoOuterUnsafeCell = true ∧
            (rty.pointee.freeze = true ∨ e_dyn.u_pin.hasNoOuterAdt = true) ∧
            (∀ p_h v_in, e_dyn.u_pin ≠ .box p_h v_in) ∧
            (∀ s (hs : ty = .scalar s) (mv : MrValue),
              concretizesApp ctx.κ t_app e_dyn.u_pin mv 64 ⊢@{IProp GF}
                ⌜CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) e_dyn.a_l1) mv rty.ty⌝) ∧
            (∀ mv, iprop(concretizesApp ctx.κ t_app e_dyn.u_pin mv 64 ∗
                (evalTyAppPreds ctx.κ t_app).ownNoAddr ci.γt e_dyn.u_pin ∗ R_pl) ⊢@{IProp GF}
              WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv rty.ty).run) @>
                langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
                {{ fun () => iprop(concretizesApp ctx.κ t_app e_dyn.u_pin mv 64 ∗
                  (evalTyAppPreds ctx.κ t_app).ownNoAddr ci.γt e_dyn.u_pin ∗ R_pl) }})⌝ ∗
          □ e_dyn.H.ownRel ci.γt e_dyn.a_hi e_dyn.u_pin ∗
          (evalTyAppPreds ctx.κ t_app).shrPlace ci.γt e_dyn.q_res.half p_mr e_dyn.u_pin ∗
          R_pl ∗
          (∀ mv,
            R_pl -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ F_upd
              (iprop(∃ D_deref : IProp GF,
                ⌜iprop(concretizesApp ctx.κ t_app e_dyn.u_pin mv 64 ∗
                    (evalTyAppPreds ctx.κ t_app).ownNoAddr ci.γt e_dyn.u_pin ∗ D_deref) ⊢@{IProp GF}
                  WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv rty.ty).run) @>
                    langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
                    {{ fun () => iprop(concretizesApp ctx.κ t_app e_dyn.u_pin mv 64 ∗
                      (evalTyAppPreds ctx.κ t_app).ownNoAddr ci.γt e_dyn.u_pin ∗ D_deref) }}⌝ ∗
                D_deref ∗
                CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω_pl pendingVs env₁ wit extHook)))))
  /-- `[P1-EPO-1]`, `[P1-5]`, & `[P1-B108-2]` General non-duplicable `Move` `.localHole x C → Ω_pend.freshAnon`
      repack supporting both Mode-B values and non-freeze `UnsafeCell` `HiTyRel` values (`SpinMutex<T>`,
      `Cell<T>`, generic `T`, and compound tuples/structs/enums/arrays containing them). -/
  moveHole_repack_p2 :
    ∀ {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
      (fr : StackFrame (BasicMem T)) (Ω_pl Ω' : SymState) (pendingVs : List SymVal)
      (env₁ : SymExecEnv sc.ctx) {F_upd : CoPset}
      (wit : CharonStateWit sc ci.γt (pushPendingAnons Ω_pl pendingVs) env₁)
      (extHook : CharonExtPinHook T GF sc)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (p_mr : MrPlace) (ty_mr : _root_.MiniRust.Ty)
      (x : LocalId) (C : SymValCtx) (v : SymVal) (τ : SymTy),
      CharonExtPinExprStable sc extHook →
      symPlaceMatchesPlace pl sp = true →
      PlaceBoundsOk Ω_pl sp → ResolvePlace Ω_pl sp (.localHole x C) →
      (noAliasedBoxDerefPtr (pushPendingAnons Ω_pl pendingVs) sp = true ∨
        ∃ s, τ = .scalar s ∧ semValMatchesErasedTy krate sc.opaqueAdts v (.scalar s) = true) →
      C.insideLoanShr = false →
      (SymHole.localHole x C).read? Ω_pl = some v →
      v.hasLoans = false → v.srHasNoBot = true → v.hasIgnored = false →
      placeSymTy? krate sc.ctx.aliasFuel pl = some τ →
      semValMatchesErasedTy krate sc.opaqueAdts v τ = true →
      (SymHole.localHole x C).write? Ω_pl (.bot τ) = some Ω' →
      placeStepPin wit.placeValWit fr (pushPendingAnons Ω_pl pendingVs) pl sp p_mr ty_mr ∗
        CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω_pl pendingVs env₁ wit extHook ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ F_upd
        (iprop(∃ (mv : MrValue) (D : IProp GF),
          ⌜ty_mr.Wf T pc.env.prog ∧
            (∀ s (_hs : τ = .scalar s) (a_out : sc.ctx.carrier (.scalar s)),
              EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_pl env₁.vals v (.scalar s) a_out →
              CharonEvalScalarRel sc s a_out mv ty_mr) ∧
            (D ⊢@{IProp GF}
              WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv ty_mr).run) @>
                langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          val_valid T pc.env mv ty_mr ∗
          live_place_pts T pc.env p_mr (.own 1) mv ty_mr ∗
          D ∗
          (live_place_pts_uninit T pc.env p_mr (.own 1) ty_mr -∗
            D -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ F_upd
              (iprop(∃ wit' : CharonStateWit sc ci.γt (pushPendingAnons Ω' (pendingVs ++ [v])) env₁,
                ⌜PendingWitPreserves pendingVs wit wit'⌝ ∗
                CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω' (pendingVs ++ [v]) env₁ wit' extHook ∗
                PendingRuntimeOne sc ci TermPost wit'.L wit'.Γ wit'.Γ_symB wit'.S
                  wit'.anonTy? wit'.anonApp? wit'.F_anon wit'.llbcAnon
                  (pushPendingAnons Ω' pendingVs).freshAnon v τ mv ty_mr)))))
  /-- Pure `ConstExpr` (`Bool`, `UInt`, `SInt`, `Char`, `FnDef`, `Unit`) decoding & Mode-B push. -/
  constPure_push_p2 :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω_pl : SymState) (pendingVs : List SymVal) (env_exec : SymExecEnv sc.ctx)
      (wit : CharonStateWit sc γt (pushPendingAnons Ω_pl pendingVs) env_exec)
      (extHook : CharonExtPinHook T GF sc)
      (c : MiniRust.LLBC.Reg.ConstExpr) (v : SymVal) (τ : SymTy) (a : sc.ctx.carrier τ)
      (mOp : PolyValueExpr) (mmOp : ValueExpr),
      CharonExtPinExprStable sc extHook →
      StateWF krate sc.opaqueAdts sc.ext (pushPendingAnons Ω_pl (pendingVs ++ [v])) →
      ((∃ b, c.kind = .Bool b ∧ v = .bool b ∧ τ = .scalar .Bool ∧ HEq a (cast sc.ctx.carrier_bool.symm b)) ∨
       (∃ (uty : UIntTy) (n : Int) (u : Aeneas.Std.UScalar 64 uty),
          c.kind = .Integer { ty := .Unsigned uty, value := n } ∧
          Aeneas.Std.UScalar.ofInt? 64 uty n = some u ∧
          v = .int (.Unsigned uty) n ∧ τ = .scalar (.Integer (.Unsigned uty)) ∧
          HEq a (cast (sc.ctx.carrier_uint uty).symm u)) ∨
       (∃ (ity : IntTy) (n : Int) (i : Aeneas.Std.IScalar 64 ity),
          c.kind = .Integer { ty := .Signed ity, value := n } ∧
          Aeneas.Std.IScalar.ofInt? 64 ity n = some i ∧
          v = .int (.Signed ity) n ∧ τ = .scalar (.Integer (.Signed ity)) ∧
          HEq a (cast (sc.ctx.carrier_int ity).symm i)) ∨
       (∃ ch, c.kind = .Char ch ∧ v = .char ch ∧ τ = .scalar .Char ∧ HEq a (cast sc.ctx.carrier_char.symm ch)) ∨
       (∃ (fp : FnPtr) (rs : List RegionVar) (heq : sc.ctx.carrier (.fnDef fp.erase rs) = Unit),
          c.kind = .FnDef fp ∧ v = .fnDef fp.erase ∧ τ = .fnDef fp.erase rs ∧ HEq a (cast heq.symm ())) ∨
       (c.kind = .Adt none [] ∧ v = .tuple [] ∧ τ = .unit ∧ HEq a (cast sc.ctx.carrier_unit.symm ()))) →
      OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const c.erase) mOp →
      ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp →
      ∃ (t_src : TyApp) (rty_src : ResolvedTy) (v_llbc : LLBCVal) (mv : MrValue),
        SymTyAppCompat sc.env τ t_src ∧
        TyApp.TraitRefsWf T pc.env.prog t_src ∧ TyAppNoCycleStubs t_src ∧
        TyApp.resolve? T pc ctx.κ t_src false 64 = .ok rty_src ∧
        rty_src.pointee.layout.isSized = true ∧ rty_src.ty.Wf T pc.env.prog ∧
        rty_src.ty.hasNoSafePtrs = true ∧
        v.hasLoans = false ∧
        v_llbc ≠ .bot ∧ v_llbc.hasOuterLoan = false ∧ v_llbc.hasNoBot = true ∧
        v_llbc.hasNoOuterUnsafeCell = true ∧
        (rty_src.pointee.freeze = true ∨ v_llbc.hasNoOuterAdt = true) ∧
        (∀ p_h v_in, v_llbc ≠ .box p_h v_in) ∧
        (∀ s (hs : τ = .scalar s),
          CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) a) mv rty_src.ty) ∧
        (∀ (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
           (tid : ThreadId) (F : CoPset) (th : Thread (BasicMem T)),
          ⊢@{IProp GF} LValWP ctx.κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid ⊤ F F th mmOp
            (fun mv' ty' => iprop(⌜mv' = mv ∧ ty' = rty_src.ty⌝))) ∧
        (CharonStateInterpBodyPending sc γt γf fr Ω_pl pendingVs env_exec wit extHook ⊢@{IProp GF}
          val_valid T pc.env mv rty_src.ty ∗
          concretizesApp ctx.κ t_src v_llbc mv 64 ∗
          (evalTyAppPreds ctx.κ t_src).ownNoAddr γt v_llbc ∗
          ∃ wit' : CharonStateWit sc γt (pushPendingAnons Ω_pl (pendingVs ++ [v])) env_exec,
            ⌜let u_new := (pushPendingAnons Ω_pl pendingVs).freshAnon;
              wit'.anonTy? u_new = some τ ∧ wit'.anonApp? u_new = some t_src ∧
              wit'.llbcAnon u_new = v_llbc ∧
              PendingWitPreserves pendingVs wit wit'⌝ ∗
            OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S γt (wit'.F_anon (pushPendingAnons Ω_pl pendingVs).freshAnon) v τ v_llbc ∗
            CharonStateInterpBodyPending sc γt γf fr Ω_pl (pendingVs ++ [v]) env_exec wit' extHook)
  /-- `[P1-10]` Local literal-global `.RefGlobal`/`.Str` decoding & Mode-B push over `sc.sglobSig`. -/
  constGlobal_push_p2 :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω_pl : SymState) (pendingVs : List SymVal) (env_exec : SymExecEnv sc.ctx)
      (wit : CharonStateWit sc γt (pushPendingAnons Ω_pl pendingVs) env_exec)
      (extHook : CharonExtPinHook T GF sc)
      (c : MiniRust.LLBC.Reg.ConstExpr) (gid : GlobalDeclId)
      (entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd sc.ctx)
      (eg₀ : Aeneas.IrisWP.StaticGlobalEntry T GF Eff pc)
      (mOp : PolyValueExpr) (mmOp : ValueExpr),
      CharonExtPinExprStable sc extHook →
      eg₀ ∈ sc.sglob.entries → eg₀.staticLoan = entry.loanId → eg₀.symTy = entry.symTy →
      sc.sglobSig gid = some entry →
      (pushPendingAnons Ω_pl pendingVs).getStaticLoan? entry.loanId = some entry.symTy →
      ((∃ gs, c.kind = .RefGlobal gid gs) ∨
       (∃ (s : String) (hty : entry.symTy = .slice (.scalar (.Integer (.Unsigned .U8)))),
         c.kind = .Str s ∧
         (cast (sc.ctx.carrier_slice (.scalar (.Integer (.Unsigned .U8))))
           (cast (congrArg sc.ctx.carrier hty) entry.layer1)).map
           (fun u => (cast (sc.ctx.carrier_uint .U8) u).val.toNat) =
           s.toUTF8.toList.map UInt8.toNat)) →
      OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const c.erase) mOp →
      ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp →
      (StateWF krate sc.opaqueAdts sc.ext
          (pushPendingAnons Ω_pl (pendingVs ++ [.borrowShr entry.loanId entry.symTy])) →
        ∃ (t_ref : TyApp) (rty_ref : ResolvedTy) (p_glob : MrPlace),
          SymTyAppCompat sc.env (.ref .erased entry.symTy .Shared) t_ref ∧
          TyApp.TraitRefsWf T pc.env.prog t_ref ∧ TyAppNoCycleStubs t_ref ∧
          TyApp.resolve? T pc ctx.κ t_ref false 64 = .ok rty_ref ∧
          rty_ref.pointee.layout.isSized = true ∧ rty_ref.ty.Wf T pc.env.prog ∧
          rty_ref.pointee.freeze = true ∧
          (∀ (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (tid : ThreadId),
            sc.sglob.inv ⊢@{IProp GF}
              WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_glob.ptr) rty_ref.ty).run) @>
                langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => iprop(emp) }}) ∧
          (∀ (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
             (tid : ThreadId) (F : CoPset) (th : Thread (BasicMem T)),
            sc.sglob.inv ⊢@{IProp GF}
              LValWP ctx.κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid ⊤ F F th mmOp
                (fun mv' ty' => iprop(⌜mv' = .Ptr p_glob.ptr ∧ ty' = rty_ref.ty⌝))) ∧
          (CharonStateInterpBodyPending sc γt γf fr Ω_pl pendingVs env_exec wit extHook ⊢@{IProp GF}
            |={⊤}=>
              sc.sglob.inv ∗
              val_valid T pc.env (.Ptr p_glob.ptr) rty_ref.ty ∗
              concretizesApp ctx.κ t_ref (.borrowShr eg₀.staticLoan) (.Ptr p_glob.ptr) 64 ∗
              (evalTyAppPreds ctx.κ t_ref).ownNoAddr γt (.borrowShr eg₀.staticLoan) ∗
              ∃ wit' : CharonStateWit sc γt
                  (pushPendingAnons Ω_pl (pendingVs ++ [.borrowShr entry.loanId entry.symTy])) env_exec,
                ⌜let u_new := (pushPendingAnons Ω_pl pendingVs).freshAnon;
                  wit'.anonTy? u_new = some (.ref .erased entry.symTy .Shared) ∧
                  wit'.anonApp? u_new = some t_ref ∧
                  wit'.llbcAnon u_new = .borrowShr eg₀.staticLoan ∧
                  PendingWitPreserves pendingVs wit wit'⌝ ∗
                OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S γt
                  (wit'.F_anon (pushPendingAnons Ω_pl pendingVs).freshAnon)
                  (.borrowShr entry.loanId entry.symTy) (.ref .erased entry.symTy .Shared)
                  (.borrowShr eg₀.staticLoan) ∗
                CharonStateInterpBodyPending sc γt γf fr Ω_pl
                  (pendingVs ++ [.borrowShr entry.loanId entry.symTy]) env_exec wit' extHook))
  insertFreshSym_keepAnons_p2 :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω_pl : SymState) (pendingVs : List SymVal) (env₁ : SymExecEnv sc.ctx)
      (wit : CharonStateWit sc γt (pushPendingAnons Ω_pl pendingVs) env₁)
      (extHook : CharonExtPinHook T GF sc)
      (σ_new : SymId) (τ : SymTy) (a_l1 : sc.ctx.carrier τ),
      (pushPendingAnons Ω_pl pendingVs).SymFresh σ_new →
      CharonStateInterpBodyPending sc γt γf fr Ω_pl pendingVs env₁ wit extHook ⊢@{IProp GF}
        ∃ wit₁ : CharonStateWit sc γt (pushPendingAnons Ω_pl pendingVs) (env₁.insertVal σ_new τ a_l1),
          ⌜PendingWitPreserves pendingVs wit wit₁ ∧
            SymEnvValsAgreeOn (pushPendingAnons Ω_pl pendingVs) env₁ (env₁.insertVal σ_new τ a_l1)⌝ ∗
          CharonStateInterpBodyPending sc γt γf fr Ω_pl pendingVs (env₁.insertVal σ_new τ a_l1) wit₁ extHook
  withVals_refreshCopy_keepAnons_p2 :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω_pl : SymState) (pendingVs : List SymVal) (env₁ : SymExecEnv sc.ctx)
      (wit : CharonStateWit sc γt (pushPendingAnons Ω_pl pendingVs) env₁)
      (extHook : CharonExtPinHook T GF sc)
      {v v_copy : SymVal} {newSyms : List SymId} {upd : SymValEnv sc.ctx → SymValEnv sc.ctx},
      RefreshCopyVal krate sc.ctx Ω_pl v v_copy newSyms upd →
      (∀ σ ∈ symsInVal v_copy, ∀ w ∈ pendingVs, w.containsSym σ = false) →
      CharonStateInterpBodyPending sc γt γf fr Ω_pl pendingVs env₁ wit extHook ⊢@{IProp GF}
        ∃ wit₁ : CharonStateWit sc γt (pushPendingAnons Ω_pl pendingVs) (env₁.withVals upd),
          ⌜PendingWitPreserves pendingVs wit wit₁ ∧
            SymEnvValsAgreeOn (pushPendingAnons Ω_pl pendingVs) env₁ (env₁.withVals upd)⌝ ∗
          CharonStateInterpBodyPending sc γt γf fr Ω_pl pendingVs (env₁.withVals upd) wit₁ extHook
  insertFreshSym_push_modeB_p2 :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω_pl : SymState) (pendingVs : List SymVal) (env₁ : SymExecEnv sc.ctx)
      (wit : CharonStateWit sc γt (pushPendingAnons Ω_pl pendingVs) env₁)
      (extHook : CharonExtPinHook T GF sc)
      (σ_new : SymId) (τ : SymTy) (a_l1 : sc.ctx.carrier τ)
      {H : HiTyRel T GF Eff pc} (hresH : sc.env.resolve? τ = some H)
      (a_hi : H.HiTy) (t_app : TyApp) (v_llbc : LLBCVal),
      CharonExtPinExprStable sc extHook →
      (pushPendingAnons Ω_pl pendingVs).SymFresh σ_new →
      τ.hasBorrows = false →
      sc.bridge.rel τ H hresH a_l1 a_hi →
      SymTyAppCompat sc.env τ t_app →
      v_llbc ≠ .bot → (∀ p_h v_in, v_llbc ≠ .box p_h v_in) →
      CharonStateInterpBodyPending sc γt γf fr Ω_pl pendingVs env₁ wit extHook -∗
      □ H.ownRel γt a_hi v_llbc -∗
      (evalTyAppPreds ctx.κ t_app).ownNoAddr γt v_llbc -∗
      ∃ wit' : CharonStateWit sc γt (pushPendingAnons Ω_pl (pendingVs ++ [.sym σ_new τ])) (env₁.insertVal σ_new τ a_l1),
        ⌜let u_new := (pushPendingAnons Ω_pl pendingVs).freshAnon;
          wit'.anonTy? u_new = some τ ∧ wit'.anonApp? u_new = some t_app ∧
          wit'.llbcAnon u_new = v_llbc ∧
          PendingWitPreserves pendingVs wit wit' ∧
          SymEnvValsAgreeOn (pushPendingAnons Ω_pl pendingVs) env₁ (env₁.insertVal σ_new τ a_l1)⌝ ∗
        OwnValLoanFrac sc.env wit'.L wit'.Γ wit'.Γ_symB wit'.S γt
          (wit'.F_anon (pushPendingAnons Ω_pl pendingVs).freshAnon) (.sym σ_new τ) τ v_llbc ∗
        (evalTyAppPreds ctx.κ t_app).ownNoAddr γt v_llbc ∗
        CharonStateInterpBodyPending sc γt γf fr Ω_pl (pendingVs ++ [.sym σ_new τ])
          (env₁.insertVal σ_new τ a_l1) wit' extHook
  moveScalarHole_drop_p2 :
    ∀ (fr : StackFrame (BasicMem T)) (Ω_pl Ω' : SymState) (pendingVs : List SymVal)
      (env₁ : SymExecEnv sc.ctx) {γt : LLBCThreadId} {γf : GName} {F_upd : CoPset}
      (wit : CharonStateWit sc γt (pushPendingAnons Ω_pl pendingVs) env₁)
      (extHook : CharonExtPinHook T GF sc)
      (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (x : LocalId) (C : SymValCtx)
      (v : SymVal) (s : ScalarTy),
      CharonExtPinExprStable sc extHook →
      symPlaceMatchesPlace pl sp = true →
      PlaceBoundsOk Ω_pl sp → ResolvePlace Ω_pl sp (.localHole x C) →
      noAliasedBoxDerefPtr Ω_pl sp = true →
      C.insideLoanShr = false →
      (SymHole.localHole x C).read? Ω_pl = some v → v.hasLoans = false →
      placeSymTy? krate sc.ctx.aliasFuel pl = some (.scalar s) →
      semValMatchesErasedTy krate sc.opaqueAdts v (.scalar s) = true →
      (SymHole.localHole x C).write? Ω_pl (.bot (.scalar s)) = some Ω' →
      CharonStateInterpBodyPending sc γt γf fr Ω_pl pendingVs env₁ wit extHook ⊢@{IProp GF}
      LUpd1 ctx.κ γt γf ⊤ F_upd
        (iprop(∃ wit' : CharonStateWit sc γt (pushPendingAnons Ω' pendingVs) env₁,
          ⌜PendingWitPreserves pendingVs wit wit'⌝ ∗
          CharonStateInterpBodyPending sc γt γf fr Ω' pendingVs env₁ wit' extHook))
  /-- Pop a loan-free, borrow-free plain scalar pending slot `v_c` (`SwitchInt`/`Assert` condition). -/
  dropPlainScalarPending_p2 :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx) (v_c : SymVal)
      (wit : CharonStateWit sc γt (pushPendingAnons Ω₁ [v_c]) env₁)
      (extHook : CharonExtPinHook T GF sc),
      CharonExtPinExprStable sc extHook →
      StateWF krate sc.opaqueAdts sc.ext Ω₁ →
      v_c.hasLoans = false → v_c.hasBorrows = false →
      CharonStateInterpBodyPending sc γt γf fr Ω₁ [v_c] env₁ wit extHook ⊢@{IProp GF}
        ∃ wit₀ : CharonStateWit sc γt Ω₁ env₁,
          CharonStateInterpBody sc γt γf fr Ω₁ env₁ wit₀ extHook

attribute [instance] CharonEvalStaticWf.placeStepPin_persistent

/-- Witness-coupled post-place-evaluation simulation invariant at `pending = []` (`[P0-PIN-WIT]`):
    couples `placeStepPin wit₁.placeValWit fr Ω₁ pl sp p_mr ty_mr` with the exact existential
    `wit₁` of `CharonStateInterpBody sc ci.γt ci.γf fr Ω₁ env₁ wit₁ extHook`. -/
noncomputable def CharonSimInvFocused
    (placeStepPin :
      CharonPlaceValWit T GF Eff pc → StackFrame (BasicMem T) → SymState →
        MiniRust.LLBC.Reg.Place → SymPlace → MrPlace → _root_.MiniRust.Ty → IProp GF)
    (sc : CharonStateCtx T GF Eff pc krate fd) {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF) (fr : StackFrame (BasicMem T))
    (Ω₁ : SymState) (env₁ : SymExecEnv sc.ctx) (extHook : CharonExtPinHook T GF sc)
    (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
    (p_mr : MrPlace) (ty_mr : _root_.MiniRust.Ty) : IProp GF :=
  iprop(⌜symPlaceMatchesPlace pl sp = true ∧ ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
    (∃ wit₁ : CharonStateWit sc ci.γt Ω₁ env₁,
      placeStepPin wit₁.placeValWit fr Ω₁ pl sp p_mr ty_mr ∗
      CharonStateInterpBody sc ci.γt ci.γf fr Ω₁ env₁ wit₁ extHook) ∗
    NaPool ci.γt (↑unsyncN) ∗ extPin.pinInv)

theorem CharonSimInvFocused.forgetFocus
    {placeStepPin :
      CharonPlaceValWit T GF Eff pc → StackFrame (BasicMem T) → SymState →
        MiniRust.LLBC.Reg.Place → SymPlace → MrPlace → _root_.MiniRust.Ty → IProp GF}
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {fr : StackFrame (BasicMem T)}
    {Ω₁ : SymState} {env₁ : SymExecEnv sc.ctx} {extHook : CharonExtPinHook T GF sc}
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {p_mr : MrPlace} {ty_mr : _root_.MiniRust.Ty} :
    CharonSimInvFocused placeStepPin sc ci TermPost extPin fr Ω₁ env₁ extHook pl sp p_mr ty_mr ⊢@{IProp GF}
      CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook := by
  unfold CharonSimInvFocused CharonSimInv
  iintro ⟨%⟨_, hNoUb⟩, ⟨%wit₁, _Hpin, Hbody⟩, Hpool, Hext⟩
  isplitr; · ipureintro; exact hNoUb
  isplitl [Hbody]; · { iapply (CharonStateInterp_intro wit₁); iexact Hbody }
  iframe Hpool Hext

/-! ### 1.1 Pure `Rat` Conservation for `BorShrFracMap.half`, `plugCtx`, & `RefreshCopyVal` -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem optQpVal_half_add_half :
    ∀ q? : Option Qp, optQpVal (q?.map Qp.half) + optQpVal (q?.map Qp.half) = optQpVal q?
  | none => Rat.add_zero 0
  | some q => optQpVal_half q

mutual
  theorem valShrFracSum_half_add_half (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (v : SymVal),
        valShrFracSum ownsSnap L F.half ℓ_phys v + valShrFracSum ownsSnap L F.half ℓ_phys v =
          valShrFracSum ownsSnap L F ℓ_phys v
    | F, .borrowShr ℓ _ | F, .borrowRes ℓ _ => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
      split
      · simp only [BorShrFracMap.half_get?]; exact optQpVal_half_add_half (F.get? [] ℓ)
      · exact Rat.add_zero 0
    | F, .loanShr ℓ snap => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
      split
      · exact Rat.add_zero 0
      · rw [← BorShrFracMap.half_atInner]; exact valShrFracSum_half_add_half ownsSnap L ℓ_phys F.atInner snap
    | F, .box inner | F, .borrowMut _ inner => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def, ← BorShrFracMap.half_atInner]
      exact valShrFracSum_half_add_half ownsSnap L ℓ_phys F.atInner inner
    | F, .tuple fs | F, .variant _ _ _ fs | F, .array _ fs | F, .slice _ fs => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
      exact valShrFracSumList_half_add_half ownsSnap L ℓ_phys F 0 fs
    | _, .bot _ | _, .loanMut _ _ | _, .ignored _ | _, .sym _ _ | _, .symB _ _
    | _, .bool _ | _, .int _ _ | _, .char _ | _, .fnDef _
    | _, .boxDerefPtr _ _ | _, .borrowFake _ => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; exact Rat.add_zero 0
  termination_by _ v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem valShrFracSumList_half_add_half (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal),
        valShrFracSumList ownsSnap L F.half ℓ_phys k fs +
          valShrFracSumList ownsSnap L F.half ℓ_phys k fs =
          valShrFracSumList ownsSnap L F ℓ_phys k fs
    | _, _, [] => by rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; exact Rat.add_zero 0
    | F, k, f :: fs => by
      rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
      have hhd := valShrFracSum_half_add_half ownsSnap L ℓ_phys (F.atIdx k) f
      have htl := valShrFracSumList_half_add_half ownsSnap L ℓ_phys F (k + 1) fs
      rw [BorShrFracMap.half_atIdx] at hhd; grind
  termination_by _ _ fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  theorem valShrFracSum_refreshCopyValRange_eq (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} :
      ∀ {s₀ s₁ : SymId} {v v' : SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
        (F : BorShrFracMap),
        RefreshCopyValRange krate ctx Ω s₀ s₁ v v' newSyms upd →
        valShrFracSum ownsSnap L F ℓ_phys v' = valShrFracSum ownsSnap L F ℓ_phys v
    | _, _, _, _, _, _, _, .leafPlain _ _ => rfl
    | _, _, _, _, _, _, _, .sym _ _ => by rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    | _, _, _, _, _, _, F, .tuple hl | _, _, _, _, _, _, F, .variant hl | _, _, _, _, _, _, F, .array hl => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
      exact valShrFracSumList_refreshCopyValRange_eq ownsSnap L ℓ_phys F 0 hl

  theorem valShrFracSumList_refreshCopyValRange_eq (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} :
      ∀ {s₀ s₁ : SymId} {vs vs' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
        (F : BorShrFracMap) (k : Nat),
        RefreshCopyValListRange krate ctx Ω s₀ s₁ vs vs' newSyms upd →
        valShrFracSumList ownsSnap L F ℓ_phys k vs' = valShrFracSumList ownsSnap L F ℓ_phys k vs
    | _, _, _, _, _, _, _, _, .nil _ => rfl
    | _, _, _, _, _, _, F, k, .cons hhd htl => by
      rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
      rw [valShrFracSum_refreshCopyValRange_eq ownsSnap L ℓ_phys (F.atIdx k) hhd,
          valShrFracSumList_refreshCopyValRange_eq ownsSnap L ℓ_phys F (k + 1) htl]
end

theorem valShrFracSum_refreshCopyVal_eq (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
    {v v' : SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
    (F : BorShrFracMap) (h : RefreshCopyVal krate ctx Ω v v' newSyms upd) :
    valShrFracSum ownsSnap L F ℓ_phys v' = valShrFracSum ownsSnap L F ℓ_phys v :=
  let ⟨_, _, _, hr⟩ := h
  valShrFracSum_refreshCopyValRange_eq ownsSnap L ℓ_phys F hr

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem valShrFracSum_congr_get (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (F₁ F₂ : BorShrFracMap) (v : SymVal)
    (hF : ∀ p ℓ, F₁.get? p ℓ = F₂.get? p ℓ) :
    valShrFracSum ownsSnap L F₁ ℓ_phys v = valShrFracSum ownsSnap L F₂ ℓ_phys v := by
  induction v using SymVal.ind generalizing F₁ F₂ with
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only; rw [hF [] ℓ]
  | loanShr _ snap ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    split
    · rfl
    · exact ih F₁.atInner F₂.atInner (fun p ℓ' => hF (0 :: p) ℓ')
  | box inner ih | borrowMut _ inner ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    exact ih F₁.atInner F₂.atInner (fun p ℓ' => hF (0 :: p) ℓ')
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    suffices h : ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ G₁ G₂, (∀ p ℓ, G₁.get? p ℓ = G₂.get? p ℓ) →
          valShrFracSum ownsSnap L G₁ ℓ_phys g = valShrFracSum ownsSnap L G₂ ℓ_phys g) →
        valShrFracSumList ownsSnap L F₁ ℓ_phys k gs = valShrFracSumList ownsSnap L F₂ ℓ_phys k gs from
      h 0 fs ih
    intro k gs hgs; induction gs generalizing k with
    | nil => rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]
    | cons g gs ihg =>
      rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
      rw [hgs g (.head _) (F₁.atIdx k) (F₂.atIdx k) (fun p ℓ' => hF (k :: p) ℓ'),
          ihg (k + 1) (fun z hz => hgs z (.tail _ hz))]
  | _ => rw [valShrFracSum.eq_def, valShrFracSum.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem valShrFracSum_plugCtx_add (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ (C : SymValCtx) (F F_sub' : BorShrFracMap) (v : SymVal),
      C.insideLoanShr = false →
      valShrFracSum ownsSnap L (F.plugCtx C F_sub') ℓ_phys (C.plug v) +
        valShrFracSum ownsSnap L (F.atCtx C) ℓ_phys v =
      valShrFracSum ownsSnap L F ℓ_phys (C.plug v) +
        valShrFracSum ownsSnap L F_sub' ℓ_phys v
  | .hole, F, F_sub', v, _ => by
    simp only [SymValCtx.plug, BorShrFracMap.plugCtx_hole, BorShrFracMap.atCtx_hole]; grind
  | .loanShr _ _, _, _, _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .box C', F, F_sub', v, hns => by
    have ih := valShrFracSum_plugCtx_add ownsSnap L ℓ_phys C' F.atInner F_sub' v
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hpl : (F.plugCtx (.box C') F_sub').atInner = F.atInner.plugCtx C' F_sub' :=
      BorShrFracMap.plugPath_cons_atIdx_eq 0 (symValCtxPath C') F F_sub'
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_box]
    rw [valShrFracSum.eq_def (v := .box (C'.plug v)), valShrFracSum.eq_def (F := F) (v := .box (C'.plug v)), hpl]
    exact ih
  | .borrowMut ℓ C', F, F_sub', v, hns => by
    have ih := valShrFracSum_plugCtx_add ownsSnap L ℓ_phys C' F.atInner F_sub' v
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hpl : (F.plugCtx (.borrowMut ℓ C') F_sub').atInner = F.atInner.plugCtx C' F_sub' :=
      BorShrFracMap.plugPath_cons_atIdx_eq 0 (symValCtxPath C') F F_sub'
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_borrowMut]
    rw [valShrFracSum.eq_def (v := .borrowMut ℓ (C'.plug v)),
      valShrFracSum.eq_def (F := F) (v := .borrowMut ℓ (C'.plug v)), hpl]
    exact ih
  | .tuple pre C' post, F, F_sub', v, hns | .variant _ _ _ pre C' post, F, F_sub', v, hns
  | .array _ pre C' post, F, F_sub', v, hns | .slice _ pre C' post, F, F_sub', v, hns => by
    have hsub := valShrFracSum_plugCtx_add ownsSnap L ℓ_phys C' (F.atIdx pre.length) F_sub' v
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hwalk : ∀ (m : Nat) (ps : List SymVal), m + ps.length = pre.length →
        valShrFracSumList ownsSnap L (F.plugPath (pre.length :: symValCtxPath C') F_sub') ℓ_phys m
            (ps ++ C'.plug v :: post) +
          valShrFracSum ownsSnap L ((F.atIdx pre.length).atCtx C') ℓ_phys v =
        valShrFracSumList ownsSnap L F ℓ_phys m (ps ++ C'.plug v :: post) +
          valShrFracSum ownsSnap L F_sub' ℓ_phys v := by
      intro m ps hm; induction ps generalizing m with
      | nil =>
        have hmeq : m = pre.length := by simp at hm; exact hm
        rw [hmeq]; dsimp only [List.nil_append]
        have hplm : (F.plugPath (pre.length :: symValCtxPath C') F_sub').atIdx pre.length =
            (F.atIdx pre.length).plugCtx C' F_sub' :=
          BorShrFracMap.plugPath_cons_atIdx_eq pre.length (symValCtxPath C') F F_sub'
        have htail : ∀ (j : Nat) (qs : List SymVal), pre.length < j →
            valShrFracSumList ownsSnap L (F.plugPath (pre.length :: symValCtxPath C') F_sub') ℓ_phys j qs =
              valShrFracSumList ownsSnap L F ℓ_phys j qs := by
          intro j qs hj; induction qs generalizing j with
          | nil => rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]
          | cons q qs' ihq =>
            rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
            rw [valShrFracSum_congr_get ownsSnap L ℓ_phys _ _ q (fun p ℓ =>
                  BorShrFracMap.plugPath_cons_atIdx_ne (by omega : j ≠ pre.length) (symValCtxPath C') F F_sub' p ℓ),
                ihq (j + 1) (by omega)]
        rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
        rw [hplm, htail (pre.length + 1) post (by omega)]; grind
      | cons q qs' ihq =>
        simp only [List.cons_append, List.length_cons] at hm ⊢
        have ht := ihq (m + 1) (by omega)
        rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
        rw [valShrFracSum_congr_get ownsSnap L ℓ_phys _ _ q (fun p ℓ =>
              BorShrFracMap.plugPath_cons_atIdx_ne (by omega : m ≠ pre.length) (symValCtxPath C') F F_sub' p ℓ)]
        grind
    have hat_eq : valShrFracSum ownsSnap L ((F.atIdx pre.length).atCtx C') ℓ_phys v =
        valShrFracSum ownsSnap L (F.atPath (pre.length :: symValCtxPath C')) ℓ_phys v :=
      valShrFracSum_congr_get ownsSnap L ℓ_phys _ _ v (fun _ _ => rfl)
    rw [hat_eq] at hwalk
    simp only [SymValCtx.plug]
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def (F := F)]
    simpa [BorShrFracMap.plugCtx, symValCtxPath, BorShrFracMap.atCtx] using
      hwalk 0 pre (by simp)

/-- Halving `F.atCtx C` at `C.plug v` and placing `(F.atCtx C).half` on `v_copy` (`RefreshCopyVal`)
    conserves `valShrFracSum` identically (`[P1-EPO-1]`). -/
theorem valShrFracSum_plugCtx_half_add_copy (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (C : SymValCtx) (F : BorShrFracMap)
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
    {v v_copy : SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
    (hns : C.insideLoanShr = false)
    (hrefresh : RefreshCopyVal krate ctx Ω v v_copy newSyms upd) :
    valShrFracSum ownsSnap L (F.plugCtx C (F.atCtx C).half) ℓ_phys (C.plug v) +
      valShrFracSum ownsSnap L (F.atCtx C).half ℓ_phys v_copy =
    valShrFracSum ownsSnap L F ℓ_phys (C.plug v) := by
  rw [valShrFracSum_refreshCopyVal_eq ownsSnap L ℓ_phys (F.atCtx C).half hrefresh]
  have hplug := valShrFracSum_plugCtx_add ownsSnap L ℓ_phys C F (F.atCtx C).half v hns
  have hhalf := valShrFracSum_half_add_half ownsSnap L ℓ_phys (F.atCtx C) v
  grind

/-! ### 1.2 `PendingRuntimeMatch` Snoc / Congruence & `EvalPlaceExpr` ↔ `pushPendingAnons` Commutation -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem epo_scalarTy_beq_iff (a b : ScalarTy) : (a == b) = true ↔ a = b := by
  constructor
  · intro h
    cases a with
    | Bool => cases b <;> first | rfl | cases h
    | Char => cases b <;> first | rfl | cases h
    | Integer ia =>
      cases b with
      | Integer ib =>
        cases ia with
        | Signed sa =>
          cases ib with
          | Signed sb => cases sa <;> cases sb <;> first | rfl | cases h
          | Unsigned _ => cases h
        | Unsigned ua =>
          cases ib with
          | Signed _ => cases h
          | Unsigned ub => cases ua <;> cases ub <;> first | rfl | cases h
      | _ => cases h
    | Float fa =>
      cases b with
      | Float fb => change (fa == fb) = true at h; exact congrArg ScalarTy.Float (beq_iff_eq.mp h)
      | _ => cases h
  · rintro rfl
    cases a with
    | Bool | Char => rfl
    | Integer it =>
      cases it with
      | Signed i => cases i <;> rfl
      | Unsigned u => cases u <;> rfl
    | Float f => change (f == f) = true; simp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem epo_refKind_beq_iff (a b : RefKind) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

mutual
  private def epoEraseRegionsTr : SymTraitRef → SymTraitRef
    | .clause c => .clause c
    | .parentClause b c => .parentClause (epoEraseRegionsTr b) c
    | .itemClause b a c => .itemClause (epoEraseRegionsTr b) a c
    | .traitImpl i _ ts cs trs =>
      .traitImpl i [] (epoEraseRegionsTyList ts) cs (epoEraseRegionsTrList trs)
    | .builtinOrAuto t xs => .builtinOrAuto t (epoEraseRegionsAssoc xs)
    | .selfId => .selfId
  termination_by tr => sizeOf tr

  private def epoEraseRegionsTy : SymTy → SymTy
    | .scalar s => .scalar s
    | .tuple es => .tuple (epoEraseRegionsTyList es)
    | .array e l => .array (epoEraseRegionsTy e) l
    | .slice e => .slice (epoEraseRegionsTy e)
    | .adt i _ ts cs trs =>
      .adt i [] (epoEraseRegionsTyList ts) cs (epoEraseRegionsTrList trs)
    | .box e => .box (epoEraseRegionsTy e)
    | .ref _ e k => .ref .erased (epoEraseRegionsTy e) k
    | .rawPtr e k => .rawPtr (epoEraseRegionsTy e) k
    | .pattern b p => .pattern (epoEraseRegionsTy b) p
    | .fnDef f _ => .fnDef f []
    | .fnPtr ins o => .fnPtr (epoEraseRegionsTyList ins) (epoEraseRegionsTy o)
    | .typeVar v => .typeVar v
    | .traitType tr a => .traitType (epoEraseRegionsTr tr) a
    | .never => .never
  termination_by t => sizeOf t

  private def epoEraseRegionsTyList : List SymTy → List SymTy
    | [] => []
    | t :: ts => epoEraseRegionsTy t :: epoEraseRegionsTyList ts
  termination_by xs => sizeOf xs

  private def epoEraseRegionsTrList : List SymTraitRef → List SymTraitRef
    | [] => []
    | r :: rs => epoEraseRegionsTr r :: epoEraseRegionsTrList rs
  termination_by xs => sizeOf xs

  private def epoEraseRegionsAssoc : List (AssocTypeId × SymTy) → List (AssocTypeId × SymTy)
    | [] => []
    | (a, t) :: xs => (a, epoEraseRegionsTy t) :: epoEraseRegionsAssoc xs
  termination_by xs => sizeOf xs
end

mutual
  private theorem epo_eqUpToRegionsTr_iff (a b : SymTraitRef) :
      SymTraitRef.eqUpToRegions._mutual (.inl ⟨a, b⟩) = true ↔
        epoEraseRegionsTr a = epoEraseRegionsTr b := by
    cases a <;> cases b <;>
      (rw [SymTraitRef.eqUpToRegions._mutual.eq_def, epoEraseRegionsTr.eq_def];
       try rw [epoEraseRegionsTr.eq_def])
    all_goals dsimp only
    all_goals try (simp only [Bool.false_eq_true, reduceCtorEq])
    · simp only [beq_iff_eq, SymTraitRef.clause.injEq]
    · rename_i b1 c1 b2 c2
      simp only [Bool.and_eq_true, beq_iff_eq, SymTraitRef.parentClause.injEq, epo_eqUpToRegionsTr_iff b1 b2]
    · rename_i b1 a1 c1 b2 a2 c2
      simp only [Bool.and_eq_true, beq_iff_eq, SymTraitRef.itemClause.injEq,
        epo_eqUpToRegionsTr_iff b1 b2, and_assoc]
    · rename_i i1 _ ts1 cs1 trs1 i2 _ ts2 cs2 trs2
      simp only [Bool.and_eq_true, beq_iff_eq, SymTraitRef.traitImpl.injEq, _root_.true_and,
        epo_eqUpToRegionsTyList_iff ts1 ts2, epo_eqUpToRegionsTrList_iff trs1 trs2]
      grind
    · rename_i t1 xs1 t2 xs2
      simp only [Bool.and_eq_true, beq_iff_eq, SymTraitRef.builtinOrAuto.injEq,
        epo_eqUpToRegionsAssoc_iff xs1 xs2]
  termination_by sizeOf a

  private theorem epo_symTy_eqUpToRegions_iff (a b : SymTy) :
      SymTraitRef.eqUpToRegions._mutual (.inr (.inr (.inl ⟨a, b⟩))) = true ↔
        epoEraseRegionsTy a = epoEraseRegionsTy b := by
    cases a <;> cases b <;>
      (rw [SymTraitRef.eqUpToRegions._mutual.eq_def, epoEraseRegionsTy.eq_def];
       try rw [epoEraseRegionsTy.eq_def])
    all_goals dsimp only
    all_goals try (simp only [Bool.false_eq_true, reduceCtorEq])
    · rename_i s1 s2; simp only [epo_scalarTy_beq_iff s1 s2, SymTy.scalar.injEq]
    · rename_i es1 es2; simp only [epo_eqUpToRegionsTyList_iff es1 es2, SymTy.tuple.injEq]
    · rename_i e1 l1 e2 l2
      simp only [Bool.and_eq_true, beq_iff_eq, SymTy.array.injEq, epo_symTy_eqUpToRegions_iff e1 e2]
    · rename_i e1 e2; simp only [SymTy.slice.injEq, epo_symTy_eqUpToRegions_iff e1 e2]
    · rename_i i1 _ ts1 cs1 trs1 i2 _ ts2 cs2 trs2
      simp only [Bool.and_eq_true, beq_iff_eq, SymTy.adt.injEq, _root_.true_and,
        epo_eqUpToRegionsTyList_iff ts1 ts2, epo_eqUpToRegionsTrList_iff trs1 trs2]
      grind
    · rename_i e1 e2; simp only [SymTy.box.injEq, epo_symTy_eqUpToRegions_iff e1 e2]
    · rename_i _ e1 k1 _ e2 k2
      simp only [Bool.and_eq_true, epo_refKind_beq_iff k1 k2, SymTy.ref.injEq, _root_.true_and,
        epo_symTy_eqUpToRegions_iff e1 e2, _root_.and_comm]
    · rename_i e1 k1 e2 k2
      simp only [Bool.and_eq_true, epo_refKind_beq_iff k1 k2, SymTy.rawPtr.injEq,
        epo_symTy_eqUpToRegions_iff e1 e2, _root_.and_comm]
    · rename_i b1 p1 b2 p2
      simp only [Bool.and_eq_true, beq_iff_eq, SymTy.pattern.injEq, epo_symTy_eqUpToRegions_iff b1 b2]
    · simp only [beq_iff_eq, SymTy.fnDef.injEq, _root_.and_true]
    · rename_i in1 o1 in2 o2
      simp only [Bool.and_eq_true, SymTy.fnPtr.injEq, epo_eqUpToRegionsTyList_iff in1 in2,
        epo_symTy_eqUpToRegions_iff o1 o2]
    · simp only [beq_iff_eq, SymTy.typeVar.injEq]
    · rename_i tr1 a1 tr2 a2
      simp only [Bool.and_eq_true, beq_iff_eq, SymTy.traitType.injEq, epo_eqUpToRegionsTr_iff tr1 tr2]
  termination_by sizeOf a

  private theorem epo_eqUpToRegionsTyList_iff (a b : List SymTy) :
      SymTraitRef.eqUpToRegions._mutual (.inr (.inr (.inr (.inr ⟨a, b⟩)))) = true ↔
        epoEraseRegionsTyList a = epoEraseRegionsTyList b := by
    cases a <;> cases b <;>
      (rw [SymTraitRef.eqUpToRegions._mutual.eq_def, epoEraseRegionsTyList.eq_def];
       try rw [epoEraseRegionsTyList.eq_def])
    all_goals dsimp only
    all_goals try (simp only [Bool.false_eq_true, reduceCtorEq])
    · rename_i t1 ts1 t2 ts2
      simp only [Bool.and_eq_true, List.cons.injEq, epo_symTy_eqUpToRegions_iff t1 t2,
        epo_eqUpToRegionsTyList_iff ts1 ts2]
  termination_by sizeOf a

  private theorem epo_eqUpToRegionsTrList_iff (a b : List SymTraitRef) :
      SymTraitRef.eqUpToRegions._mutual (.inr (.inr (.inr (.inl ⟨a, b⟩)))) = true ↔
        epoEraseRegionsTrList a = epoEraseRegionsTrList b := by
    cases a <;> cases b <;>
      (rw [SymTraitRef.eqUpToRegions._mutual.eq_def, epoEraseRegionsTrList.eq_def];
       try rw [epoEraseRegionsTrList.eq_def])
    all_goals dsimp only
    all_goals try (simp only [Bool.false_eq_true, reduceCtorEq])
    · rename_i r1 rs1 r2 rs2
      simp only [Bool.and_eq_true, List.cons.injEq, epo_eqUpToRegionsTr_iff r1 r2,
        epo_eqUpToRegionsTrList_iff rs1 rs2]
  termination_by sizeOf a

  private theorem epo_eqUpToRegionsAssoc_iff (a b : List (AssocTypeId × SymTy)) :
      SymTraitRef.eqUpToRegions._mutual (.inr (.inl ⟨a, b⟩)) = true ↔
        epoEraseRegionsAssoc a = epoEraseRegionsAssoc b := by
    cases a <;> cases b <;>
      (rw [SymTraitRef.eqUpToRegions._mutual.eq_def, epoEraseRegionsAssoc.eq_def];
       try rw [epoEraseRegionsAssoc.eq_def])
    all_goals dsimp only
    all_goals try (simp only [Bool.false_eq_true, reduceCtorEq])
    · rename_i p1 xs1 p2 xs2
      rcases p1 with ⟨a1, t1⟩; rcases p2 with ⟨a2, t2⟩
      simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, Prod.mk.injEq,
        epo_symTy_eqUpToRegions_iff t1 t2, epo_eqUpToRegionsAssoc_iff xs1 xs2, and_assoc]
  termination_by sizeOf a
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symTy_eqUpToRegions_refl (τ : SymTy) : τ.eqUpToRegions τ = true := by
  delta SymTy.eqUpToRegions; exact (epo_symTy_eqUpToRegions_iff τ τ).mpr rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symTy_eqUpToRegions_symm {τ₁ τ₂ : SymTy} (h : τ₁.eqUpToRegions τ₂ = true) :
    τ₂.eqUpToRegions τ₁ = true := by
  delta SymTy.eqUpToRegions at h ⊢
  exact (epo_symTy_eqUpToRegions_iff τ₂ τ₁).mpr ((epo_symTy_eqUpToRegions_iff τ₁ τ₂).mp h).symm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symTy_eqUpToRegions_trans {τ₁ τ₂ τ₃ : SymTy}
    (h12 : τ₁.eqUpToRegions τ₂ = true) (h23 : τ₂.eqUpToRegions τ₃ = true) :
    τ₁.eqUpToRegions τ₃ = true := by
  delta SymTy.eqUpToRegions at h12 h23 ⊢
  exact (epo_symTy_eqUpToRegions_iff τ₁ τ₃).mpr
    (((epo_symTy_eqUpToRegions_iff τ₁ τ₂).mp h12).trans ((epo_symTy_eqUpToRegions_iff τ₂ τ₃).mp h23))

theorem PendingRuntimeOne_mono_wit
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (u : LLBC.Unnamed) (v : SymVal) (τ : SymTy) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    {anonTy₁? anonTy₂? : LLBC.Unnamed → Option SymTy}
    {anonApp₁? anonApp₂? : LLBC.Unnamed → Option TyApp}
    {F_anon₁ F_anon₂ : LLBC.Unnamed → BorShrFracMap}
    {llbcAnon₁ llbcAnon₂ : LLBC.Unnamed → LLBCVal}
    (hτ : anonTy₂? u = anonTy₁? u) (ht : anonApp₂? u = anonApp₁? u)
    (hl : llbcAnon₂ u = llbcAnon₁ u)
    (hov : ∀ τ_dst v_llbc',
      OwnValLoanFrac sc.env L₁ Γ₁ Γ_symB₁ S₁ ci.γt (F_anon₁ u) v τ_dst v_llbc' ⊣⊢@{IProp GF}
        OwnValLoanFrac sc.env L₂ Γ₂ Γ_symB₂ S₂ ci.γt (F_anon₂ u) v τ_dst v_llbc') :
    PendingRuntimeOne sc ci TermPost L₁ Γ₁ Γ_symB₁ S₁ anonTy₁? anonApp₁? F_anon₁ llbcAnon₁ u v τ mv ty_mr ⊢@{IProp GF}
      PendingRuntimeOne sc ci TermPost L₂ Γ₂ Γ_symB₂ S₂ anonTy₂? anonApp₂? F_anon₂ llbcAnon₂ u v τ mv ty_mr := by
  unfold PendingRuntimeOne
  simp only [hτ, ht, hl]
  iintro ⟨%τ_i, %t_i, %rty_i, %P_val,
    %⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hstore, hmodeB⟩, Hvv, HP⟩
  iexists τ_i, t_i, rty_i, P_val
  isplitr
  · ipureintro
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ?_, ?_⟩
    · intro p_dst τ_dst t_dst rty_dst heqR hc htr hnc hres hty hsz
      refine (hstore p_dst τ_dst t_dst rty_dst heqR hc htr hnc hres hty hsz).trans (BIFUpdate.mono ?_)
      iintro ⟨%v_l, %hp, Hown, Hov₁⟩
      iexists v_l; isplitr; · ipureintro; exact hp
      isplitl [Hown]; · iexact Hown
      iapply (hov τ_dst v_l).1; iexact Hov₁
    · intro hdir
      obtain ⟨hb1, hb2, hb3, D_d, hd1, hd2⟩ := hmodeB hdir
      refine ⟨hb1, hb2, hb3, D_d, ?_, hd2.trans ?_⟩
      · iintro ⟨Hc, Hna, Hov₂, HD⟩
        ihave Hov₁ := (hov τ_i (llbcAnon₁ u)).2 $$ Hov₂
        ihave Hwp := hd1 $$ [Hc Hna Hov₁ HD]
        · iframe Hc Hna Hov₁ HD
        iapply wpi_wand $$ Hwp
        iintro %u_unit ⟨Hc', Hna', Hov₁', HD'⟩; cases u_unit
        ihave Hov₂' := (hov τ_i (llbcAnon₁ u)).1 $$ Hov₁'
        iframe Hc' Hna' Hov₂' HD'
      · iintro ⟨Hc, Hna, Hov₁, HD⟩
        ihave Hov₂ := (hov τ_i (llbcAnon₁ u)).1 $$ Hov₁
        iframe Hc Hna Hov₂ HD
  · iframe Hvv HP

theorem PendingRuntimeMatch_mono_wit
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    {Ω₁ Ω₂ : SymState} {vs₁ vs₂ : List SymVal} {env₁ env₂ : SymExecEnv sc.ctx}
    {wit₁ : CharonStateWit sc ci.γt (pushPendingAnons Ω₁ vs₁) env₁}
    {wit₂ : CharonStateWit sc ci.γt (pushPendingAnons Ω₂ vs₂) env₂}
    (pending : List (PendingEntry T))
    (han : Ω₁.anons = Ω₂.anons)
    (hpres : PendingWitPreserves (pending.map Prod.fst) wit₁ wit₂) :
    PendingRuntimeMatch sc ci TermPost wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S
        wit₁.anonTy? wit₁.anonApp? wit₁.F_anon wit₁.llbcAnon Ω₁ pending ⊢@{IProp GF}
      PendingRuntimeMatch sc ci TermPost wit₂.L wit₂.Γ wit₂.Γ_symB wit₂.S
        wit₂.anonTy? wit₂.anonApp? wit₂.F_anon wit₂.llbcAnon Ω₂ pending := by
  have haux : ∀ {A B : SymState} (ps : List (PendingEntry T)),
      A.anons = B.anons →
      (∀ u ∈ pendingSlotIds A (ps.map Prod.fst),
        wit₂.anonTy? u = wit₁.anonTy? u ∧ wit₂.anonApp? u = wit₁.anonApp? u ∧
        wit₂.llbcAnon u = wit₁.llbcAnon u ∧
        ∀ w ∈ ps.map Prod.fst, ∀ τ_dst v_llbc',
          OwnValLoanFrac sc.env wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S ci.γt (wit₁.F_anon u) w τ_dst v_llbc' ⊣⊢@{IProp GF}
            OwnValLoanFrac sc.env wit₂.L wit₂.Γ wit₂.Γ_symB wit₂.S ci.γt (wit₂.F_anon u) w τ_dst v_llbc') →
      PendingRuntimeMatch sc ci TermPost wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S
          wit₁.anonTy? wit₁.anonApp? wit₁.F_anon wit₁.llbcAnon A ps ⊢@{IProp GF}
        PendingRuntimeMatch sc ci TermPost wit₂.L wit₂.Γ wit₂.Γ_symB wit₂.S
          wit₂.anonTy? wit₂.anonApp? wit₂.F_anon wit₂.llbcAnon B ps := by
    intro A B ps; induction ps generalizing A B with
    | nil => intro _ _; exact .rfl
    | cons p rest ih =>
      rcases p with ⟨v, τ, mv, ty_mr⟩
      intro hanAB hp
      rw [PendingRuntimeMatch_congr_anons sc ci TermPost wit₂.L wit₂.Γ wit₂.Γ_symB wit₂.S
        wit₂.anonTy? wit₂.anonApp? wit₂.F_anon wit₂.llbcAnon hanAB.symm]
      dsimp only [PendingRuntimeMatch, List.map_cons] at hp ⊢
      obtain ⟨h1, h2, h3, h4⟩ := hp A.freshAnon (.head _)
      exact BI.sep_mono
        (PendingRuntimeOne_mono_wit ci TermPost A.freshAnon v τ mv ty_mr h1 h2 h3 (h4 v (.head _)))
        (ih rfl fun u hu =>
          let ⟨a, b, c, d⟩ := hp u (.tail _ hu)
          ⟨a, b, c, fun w hw => d w (.tail _ hw)⟩)
  exact haux pending han hpres

theorem PendingRuntimeOne_transport_eqUpToRegions
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (u : LLBC.Unnamed) (v : SymVal) {τ' τ : SymTy} (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (heqR : τ'.eqUpToRegions τ = true) :
    PendingRuntimeOne sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon u v τ' mv ty_mr ⊢@{IProp GF}
      PendingRuntimeOne sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon u v τ mv ty_mr := by
  unfold PendingRuntimeOne
  iintro ⟨%τ_i, %t_i, %rty_i, %P_val, %hp, Hvv, HP⟩
  iexists τ_i, t_i, rty_i, P_val
  isplitr
  · ipureintro; exact ⟨hp.1, symTy_eqUpToRegions_trans hp.2.1 heqR, hp.2.2⟩
  · iframe Hvv HP

theorem PendingRuntimeMatch_append_singleton
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal) :
    ∀ (Ω : SymState) (pending : List (PendingEntry T)) (v : SymVal) (τ : SymTy) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty),
      PendingRuntimeMatch sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon Ω (pending ++ [(v, τ, mv, ty_mr)]) ⊣⊢@{IProp GF}
        PendingRuntimeMatch sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon Ω pending ∗
        PendingRuntimeOne sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon
          (pushPendingAnons Ω (pending.map Prod.fst)).freshAnon v τ mv ty_mr
  | Ω, [], v, τ, mv, ty_mr => by
    simp only [List.nil_append, List.map_nil, pushPendingAnons_nil, PendingRuntimeMatch]
    exact ⟨by iintro ⟨H1, _⟩; isplitr [H1]; { itrivial }; { iexact H1 },
           by iintro ⟨_, H1⟩; isplitl [H1]; { iexact H1 }; { itrivial }⟩
  | Ω, (v₀, τ₀, mv₀, ty₀) :: rest, v, τ, mv, ty_mr => by
    simp only [List.cons_append, List.map_cons, pushPendingAnons_cons, PendingRuntimeMatch]
    have ih := PendingRuntimeMatch_append_singleton (sc := sc) ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon
      (pushPendingAnon Ω v₀) rest v τ mv ty_mr
    exact ⟨by iintro ⟨H0, Htl⟩; icases ih.1 $$ Htl with ⟨Hr, Hn⟩; isplitl [H0 Hr]; { iframe H0 Hr }; { iexact Hn },
           by iintro ⟨⟨H0, Hr⟩, Hn⟩; isplitl [H0]; { iexact H0 }; { iapply ih.2; iframe Hr Hn }⟩

theorem CharonSimInvPending_transport_last_ty
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {pending : List (PendingEntry T)}
    {v : SymVal} {τ' τ : SymTy} {mv : MrValue} {ty_mr : _root_.MiniRust.Ty}
    {env : SymExecEnv sc.ctx}
    (heqR : τ'.eqUpToRegions τ = true) :
    CharonSimInvPending sc ci TermPost extPin fr Ω (pending ++ [(v, τ', mv, ty_mr)]) env extHook ⊢@{IProp GF}
      CharonSimInvPending sc ci TermPost extPin fr Ω (pending ++ [(v, τ, mv, ty_mr)]) env extHook := by
  have hmap_eq : (pending ++ [(v, τ', mv, ty_mr)]).map Prod.fst =
      (pending ++ [(v, τ, mv, ty_mr)]).map Prod.fst := by
    simp [List.map_append]
  unfold CharonSimInvPending CharonStateInterpPending
  dsimp only
  rw [hmap_eq]
  iintro ⟨%hNoUb, ⟨%wit, Hbody, Hpend⟩, Hpool, Hext⟩
  isplitr; · ipureintro; exact hNoUb
  isplitr [Hpool Hext]
  · iexists wit
    isplitl [Hbody]; · iexact Hbody
    icases (PendingRuntimeMatch_append_singleton ci TermPost wit.L wit.Γ wit.Γ_symB wit.S
      wit.anonTy? wit.anonApp? wit.F_anon wit.llbcAnon Ω pending v τ' mv ty_mr).1 $$ Hpend with ⟨Hpre, Hone⟩
    iapply (PendingRuntimeMatch_append_singleton ci TermPost wit.L wit.Γ wit.Γ_symB wit.S
      wit.anonTy? wit.anonApp? wit.F_anon wit.llbcAnon Ω pending v τ mv ty_mr).2
    isplitl [Hpre]; · iexact Hpre
    iapply (PendingRuntimeOne_transport_eqUpToRegions ci TermPost wit.L wit.Γ wit.Γ_symB wit.S
      wit.anonTy? wit.anonApp? wit.F_anon wit.llbcAnon _ v mv ty_mr heqR); iexact Hone
  · iframe Hpool Hext

theorem PendingRuntimeMatch_allNoLoans
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {anonTy? : LLBC.Unnamed → Option SymTy} {anonApp? : LLBC.Unnamed → Option TyApp}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {llbcAnon : LLBC.Unnamed → LLBCVal} :
    ∀ {Ω : SymState} {pending : List (PendingEntry T)},
      PendingRuntimeMatch sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon Ω pending ⊢@{IProp GF}
        ⌜∀ w ∈ pending.map Prod.fst, w.hasLoans = false⌝ ∗
        PendingRuntimeMatch sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon Ω pending
  | _, [] => by
    iintro H
    isplitr
    · ipureintro; intro _ hm; cases hm
    · iexact H
  | Ω, (v, τ, mv, ty_mr) :: rest => by
    dsimp only [PendingRuntimeMatch]
    unfold PendingRuntimeOne
    iintro ⟨⟨%τ_i, %t_i, %rty_i, %P_val, %hp, Hvv, HP⟩, Hrest⟩
    icases PendingRuntimeMatch_allNoLoans $$ Hrest with ⟨%htl, Hrest⟩
    isplitr
    · ipureintro; intro w hw; rcases List.mem_cons.mp hw with rfl | h'
      · exact hp.2.2.2.2.2.2.2.2.2.2.2.1
      · exact htl w h'
    · isplitl [Hvv HP]
      · iexists τ_i, t_i, rty_i, P_val
        isplitr
        · ipureintro; exact hp
        · iframe Hvv HP
      · iexact Hrest

/-- Construct `PendingRuntimeOne` for any Mode-B value `(v_new, τ_new, t_new, rty_new, v_llbc, mv)`
    given `OwnValLoanFrac`, `concretizesApp`, `ownNoAddr`, `val_valid`, and `D_deref` (`[P1-B108-1]`). -/
theorem PendingRuntimeOne_of_modeB
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {anonTy? : LLBC.Unnamed → Option SymTy} {anonApp? : LLBC.Unnamed → Option TyApp}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {u : LLBC.Unnamed} {v_new : SymVal} {τ_new : SymTy} {t_new : TyApp} {rty_new : ResolvedTy}
    {v_llbc : LLBCVal} {mv : MrValue} {D_deref : IProp GF}
    (hτ_u : anonTy? u = some τ_new)
    (ht_u : anonApp? u = some t_new)
    (hl_u : llbcAnon u = v_llbc)
    (hc_new : SymTyAppCompat sc.env τ_new t_new)
    (htr_new : TyApp.TraitRefsWf T pc.env.prog t_new) (hnc_new : TyAppNoCycleStubs t_new)
    (hres_new : TyApp.resolve? T pc ctx.κ t_new false 64 = .ok rty_new)
    (hsz_new : rty_new.pointee.layout.isSized = true) (hwf_ty : rty_new.ty.Wf T pc.env.prog)
    (hnl : v_new.hasLoans = false)
    (hv_nb : v_llbc ≠ .bot) (hno_l : v_llbc.hasOuterLoan = false) (hnb_v : v_llbc.hasNoBot = true)
    (huc_v : v_llbc.hasNoOuterUnsafeCell = true)
    (hadt_v : rty_new.pointee.freeze = true ∨ v_llbc.hasNoOuterAdt = true)
    (hbox_v : ∀ p_h v_in, v_llbc = .box p_h v_in →
      (∃ inner_s, v_new = .box inner_s) ∨ (∃ σ ty_b, v_new = .sym σ ty_b) ∨ (∃ σ ty_b, v_new = .symB σ ty_b))
    (hDeref : iprop(concretizesApp ctx.κ t_new v_llbc mv 64 ∗
        (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt v_llbc ∗ D_deref) ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv rty_new.ty).run) @>
        langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
        {{ fun () => iprop(concretizesApp ctx.κ t_new v_llbc mv 64 ∗
          (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt v_llbc ∗ D_deref) }}) :
    OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt (F_anon u) v_new τ_new v_llbc -∗
      concretizesApp ctx.κ t_new v_llbc mv 64 -∗
      (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt v_llbc -∗
      val_valid T pc.env mv rty_new.ty -∗
      D_deref -∗
      PendingRuntimeOne sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon
        u v_new τ_new mv rty_new.ty := by
  let P_val : IProp GF := iprop(
    OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt (F_anon u) v_new τ_new v_llbc ∗
    concretizesApp ctx.κ t_new v_llbc mv 64 ∗
    (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt v_llbc ∗
    D_deref)
  have hcheck : P_val ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv rty_new.ty).run) @>
        langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
        {{ fun () => P_val }} := by
    dsimp only [P_val]
    iintro ⟨Hov', Hcore⟩
    ihave Hwp := hDeref $$ Hcore
    iapply wpi_wand $$ Hwp
    iintro %u_unit Hcore'; cases u_unit; iframe Hov' Hcore'
  have hstore : ∀ (p_dst : MrPlace) (τ_dst : SymTy) (t_dst : TyApp) (rty_dst : ResolvedTy),
      τ_new.eqUpToRegions τ_dst = true →
      SymTyAppCompat sc.env τ_dst t_dst →
      TyApp.TraitRefsWf T pc.env.prog t_dst →
      TyAppNoCycleStubs t_dst →
      TyApp.resolve? T pc ctx.κ t_dst false 64 = .ok rty_dst →
      rty_dst.ty = rty_new.ty →
      rty_dst.pointee.layout.isSized = true →
      (iprop(live_place_pts T pc.env p_dst (.own 1) mv rty_new.ty ∗ P_val) ⊢@{IProp GF}
        |={⊤}=> ∃ v_llbc' : LLBCVal,
          ⌜v_llbc' ≠ .bot ∧
            v_llbc'.hasOuterLoan = false ∧
            (∀ C bp it, C.extract? v_new = some (.boxDerefPtr bp it) →
              symValCtxLLBC? C v_llbc' = symValCtxLLBC? C (llbcAnon u)) ∧
            (∀ p_h v_in, v_llbc' = .box p_h v_in →
              (∃ inner_s, v_new = .box inner_s) ∨
              (∃ σ ty_b, v_new = .sym σ ty_b) ∨
              (∃ σ ty_b, v_new = .symB σ ty_b))⌝ ∗
          (evalTyAppPreds ctx.κ t_dst).ownPlace ci.γt p_dst v_llbc' ∗
          OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt (F_anon u) v_new τ_dst v_llbc') := by
    intro p_dst τ_dst t_dst rty_dst heqR hc_dst _ _ hres_dst _ _
    obtain ⟨_, _, hown_eq, _, _, _, hov_eq⟩ :=
      hwf.compat_eqUpToRegions heqR hc_new hc_dst hres_new hres_dst
    have hiff := (evalTyAppPreds_ownPlace_iff_ownVal hwf.hFuel hwf.hSemWf ctx.κ
      htr_new hnc_new hres_new hsz_new ci.γt p_dst v_llbc hno_l hnb_v huc_v hadt_v).2
    dsimp only [P_val]
    iintro ⟨Hpts, Hov', #Hc', Hna', _HD'⟩
    ihave Hown_new := hiff $$ [Hpts Hna']
    · iexists mv
      isplitl [Hpts]; · iexact Hpts
      isplitr; · iexact Hc'
      iexact Hna'
    ihave Hown_dst := (hown_eq ci.γt p_dst v_llbc).1 $$ Hown_new
    ihave Hov_dst := (hov_eq L Γ Γ_symB S ci.γt (F_anon u) v_new v_llbc).1 $$ Hov'
    imodintro
    iexists v_llbc
    isplitr
    · ipureintro; exact ⟨hv_nb, hno_l, (fun _ _ _ _ => by rw [hl_u]), hbox_v⟩
    · iframe Hown_dst Hov_dst
  have hdir : isDirectModeBPending v_new τ_new = true →
      (llbcAnon u).hasNoBot = true ∧
      (llbcAnon u).hasNoOuterUnsafeCell = true ∧
      (rty_new.pointee.freeze = true ∨ (llbcAnon u).hasNoOuterAdt = true) ∧
      ∃ D_d : IProp GF,
        (iprop(concretizesApp ctx.κ t_new (llbcAnon u) mv 64 ∗
            (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt (llbcAnon u) ∗
            OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt (F_anon u) v_new τ_new (llbcAnon u) ∗
            D_d) ⊢@{IProp GF}
          WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv rty_new.ty).run) @>
            langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
            {{ fun () => iprop(concretizesApp ctx.κ t_new (llbcAnon u) mv 64 ∗
              (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt (llbcAnon u) ∗
              OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt (F_anon u) v_new τ_new (llbcAnon u) ∗
              D_d) }}) ∧
        (P_val ⊢@{IProp GF}
          concretizesApp ctx.κ t_new (llbcAnon u) mv 64 ∗
          (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt (llbcAnon u) ∗
          OwnValLoanFrac sc.env L Γ Γ_symB S ci.γt (F_anon u) v_new τ_new (llbcAnon u) ∗
          D_d) := by
    intro _
    refine ⟨hl_u ▸ hnb_v, hl_u ▸ huc_v, hadt_v.imp id (fun h => hl_u ▸ h), D_deref, ?_, ?_⟩
    · rw [hl_u]
      iintro ⟨Hc', Hna', Hov', HD'⟩
      ihave Hwp := hDeref $$ [Hc' Hna' HD']
      · iframe Hc' Hna' HD'
      iapply wpi_wand $$ Hwp
      iintro %u_unit ⟨Hc'', Hna'', HD''⟩; cases u_unit
      iframe Hc'' Hna'' Hov' HD''
    · dsimp only [P_val]
      rw [hl_u]
      iintro ⟨Hov', Hc', Hna', HD'⟩
      iframe Hc' Hna' Hov' HD'
  iintro Hov #Hc Hna #Hvv HD
  unfold PendingRuntimeOne
  iexists τ_new, t_new, rty_new, P_val
  isplitr
  · ipureintro
    exact ⟨hτ_u, symTy_eqUpToRegions_refl τ_new, ht_u, hc_new, htr_new, hnc_new, hres_new, rfl,
      hsz_new, hwf.hWidePtrWf, hwf_ty, hnl, hl_u ▸ hv_nb, hl_u ▸ hno_l,
      (fun p_h v_in hb => hbox_v p_h v_in (hl_u ▸ hb)), hcheck, hstore, hdir⟩
  · isplitr
    · iexact Hvv
    · dsimp only [P_val]
      isplitl [Hov]
      · iexact Hov
      · isplitr
        · iexact Hc
        · iframe Hna HD

/-- Single Mode-B repack helper appending `(v_new, τ_new, mv, rty_new.ty)` onto `CharonSimInvPending`
    with explicit `D_deref` (`[P1-B108-1]`). -/
theorem CharonSimInvPending_snoc_of_wit
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {fr : StackFrame (BasicMem T)} {Ω₁ Ω₂ : SymState} {pending : List (PendingEntry T)}
    {env₁ env₂ : SymExecEnv sc.ctx}
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (wit₁ : CharonStateWit sc ci.γt (pushPendingAnons Ω₁ (pending.map Prod.fst)) env₁)
    {v_new : SymVal} {τ_new : SymTy} {t_new : TyApp} {rty_new : ResolvedTy}
    {v_llbc : LLBCVal} {mv : MrValue} {D_deref : IProp GF}
    (wit₂ : CharonStateWit sc ci.γt (pushPendingAnons Ω₂ (pending.map Prod.fst ++ [v_new])) env₂)
    (han_eq : Ω₁.anons = Ω₂.anons)
    (hpres : PendingWitPreserves (pending.map Prod.fst) wit₁ wit₂)
    (hτ_u : wit₂.anonTy? (pushPendingAnons Ω₂ (pending.map Prod.fst)).freshAnon = some τ_new)
    (ht_u : wit₂.anonApp? (pushPendingAnons Ω₂ (pending.map Prod.fst)).freshAnon = some t_new)
    (hl_u : wit₂.llbcAnon (pushPendingAnons Ω₂ (pending.map Prod.fst)).freshAnon = v_llbc)
    (hc_new : SymTyAppCompat sc.env τ_new t_new)
    (htr_new : TyApp.TraitRefsWf T pc.env.prog t_new) (hnc_new : TyAppNoCycleStubs t_new)
    (hres_new : TyApp.resolve? T pc ctx.κ t_new false 64 = .ok rty_new)
    (hsz_new : rty_new.pointee.layout.isSized = true) (hwf_ty : rty_new.ty.Wf T pc.env.prog)
    (hnl : v_new.hasLoans = false)
    (hv_nb : v_llbc ≠ .bot) (hno_l : v_llbc.hasOuterLoan = false) (hnb_v : v_llbc.hasNoBot = true)
    (huc_v : v_llbc.hasNoOuterUnsafeCell = true)
    (hadt_v : rty_new.pointee.freeze = true ∨ v_llbc.hasNoOuterAdt = true)
    (hbox_v : ∀ p_h v_in, v_llbc = .box p_h v_in →
      (∃ inner_s, v_new = .box inner_s) ∨ (∃ σ ty_b, v_new = .sym σ ty_b) ∨ (∃ σ ty_b, v_new = .symB σ ty_b))
    (hDeref : iprop(concretizesApp ctx.κ t_new v_llbc mv 64 ∗
        (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt v_llbc ∗ D_deref) ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv rty_new.ty).run) @>
        langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
        {{ fun () => iprop(concretizesApp ctx.κ t_new v_llbc mv 64 ∗
          (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt v_llbc ∗ D_deref) }}) :
    CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω₂ (pending.map Prod.fst ++ [v_new]) env₂ wit₂ extHook -∗
      PendingRuntimeMatch sc ci TermPost wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S
        wit₁.anonTy? wit₁.anonApp? wit₁.F_anon wit₁.llbcAnon Ω₁ pending -∗
      OwnValLoanFrac sc.env wit₂.L wit₂.Γ wit₂.Γ_symB wit₂.S ci.γt
        (wit₂.F_anon (pushPendingAnons Ω₂ (pending.map Prod.fst)).freshAnon) v_new τ_new v_llbc -∗
      concretizesApp ctx.κ t_new v_llbc mv 64 -∗
      (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt v_llbc -∗
      val_valid T pc.env mv rty_new.ty -∗
      D_deref -∗
      NaPool ci.γt (↑unsyncN) -∗ extPin.pinInv -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω₂ (pending ++ [(v_new, τ_new, mv, rty_new.ty)]) env₂ extHook := by
  have hmap_app : (pending ++ [(v_new, τ_new, mv, rty_new.ty)]).map Prod.fst = pending.map Prod.fst ++ [v_new] := by
    simp [List.map_append]
  unfold CharonSimInvPending CharonStateInterpPending
  dsimp only
  rw [hmap_app]
  iintro Hbody₂ Hpend₁ Hov #Hc Hna #Hvv HD Hpool Hext
  isplitr; · ipureintro; exact hNoUb
  isplitr [Hpool Hext]
  · iexists wit₂
    isplitl [Hbody₂]; · iexact Hbody₂
    iapply (PendingRuntimeMatch_append_singleton ci TermPost wit₂.L wit₂.Γ wit₂.Γ_symB wit₂.S
      wit₂.anonTy? wit₂.anonApp? wit₂.F_anon wit₂.llbcAnon Ω₂ pending v_new τ_new mv rty_new.ty).2
    isplitl [Hpend₁]
    · iapply (PendingRuntimeMatch_mono_wit ci TermPost pending han_eq hpres); iexact Hpend₁
    · iapply (PendingRuntimeOne_of_modeB hwf hτ_u ht_u hl_u hc_new htr_new hnc_new hres_new
        hsz_new hwf_ty hnl hv_nb hno_l hnb_v huc_v hadt_v hbox_v hDeref)
        $$ Hov Hc Hna Hvv HD
  · iframe Hpool Hext

abbrev CharonSimInvPending_snoc_modeB := @CharonSimInvPending_snoc_of_wit

/-- Specialization of `CharonSimInvPending_snoc_of_wit` for types without safe pointers
    (`rty_new.ty.hasNoSafePtrs = true`: scalars, `Ordering`, `(Int, Bool)`, `*const T`/`*mut T`, `()`,
    `FnDef`, and borrow-free `Copy` values), discharging `checkValueDerefLang` automatically via
    `iwp_checkValueDerefLang_of_noSafePtrs` with zero extra resources. -/
theorem CharonSimInvPending_snoc_noSafePtrs
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {fr : StackFrame (BasicMem T)} {Ω₁ Ω₂ : SymState} {pending : List (PendingEntry T)}
    {env₁ env₂ : SymExecEnv sc.ctx}
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (wit₁ : CharonStateWit sc ci.γt (pushPendingAnons Ω₁ (pending.map Prod.fst)) env₁)
    {v_new : SymVal} {τ_new : SymTy} {t_new : TyApp} {rty_new : ResolvedTy}
    {v_llbc : LLBCVal} {mv : MrValue}
    (wit₂ : CharonStateWit sc ci.γt (pushPendingAnons Ω₂ (pending.map Prod.fst ++ [v_new])) env₂)
    (han_eq : Ω₁.anons = Ω₂.anons)
    (hpres : PendingWitPreserves (pending.map Prod.fst) wit₁ wit₂)
    (hτ_u : wit₂.anonTy? (pushPendingAnons Ω₂ (pending.map Prod.fst)).freshAnon = some τ_new)
    (ht_u : wit₂.anonApp? (pushPendingAnons Ω₂ (pending.map Prod.fst)).freshAnon = some t_new)
    (hl_u : wit₂.llbcAnon (pushPendingAnons Ω₂ (pending.map Prod.fst)).freshAnon = v_llbc)
    (hc_new : SymTyAppCompat sc.env τ_new t_new)
    (htr_new : TyApp.TraitRefsWf T pc.env.prog t_new) (hnc_new : TyAppNoCycleStubs t_new)
    (hres_new : TyApp.resolve? T pc ctx.κ t_new false 64 = .ok rty_new)
    (hsz_new : rty_new.pointee.layout.isSized = true) (hwf_ty : rty_new.ty.Wf T pc.env.prog)
    (hnoSafe : rty_new.ty.hasNoSafePtrs = true)
    (hnl : v_new.hasLoans = false)
    (hv_nb : v_llbc ≠ .bot) (hno_l : v_llbc.hasOuterLoan = false) (hnb_v : v_llbc.hasNoBot = true)
    (huc_v : v_llbc.hasNoOuterUnsafeCell = true)
    (hadt_v : rty_new.pointee.freeze = true ∨ v_llbc.hasNoOuterAdt = true)
    (hbox_v : ∀ p_h v_in, v_llbc = .box p_h v_in →
      (∃ inner_s, v_new = .box inner_s) ∨ (∃ σ ty_b, v_new = .sym σ ty_b) ∨ (∃ σ ty_b, v_new = .symB σ ty_b)) :
    CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω₂ (pending.map Prod.fst ++ [v_new]) env₂ wit₂ extHook -∗
      PendingRuntimeMatch sc ci TermPost wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S
        wit₁.anonTy? wit₁.anonApp? wit₁.F_anon wit₁.llbcAnon Ω₁ pending -∗
      OwnValLoanFrac sc.env wit₂.L wit₂.Γ wit₂.Γ_symB wit₂.S ci.γt
        (wit₂.F_anon (pushPendingAnons Ω₂ (pending.map Prod.fst)).freshAnon) v_new τ_new v_llbc -∗
      concretizesApp ctx.κ t_new v_llbc mv 64 -∗
      (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt v_llbc -∗
      val_valid T pc.env mv rty_new.ty -∗
      NaPool ci.γt (↑unsyncN) -∗ extPin.pinInv -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω₂ (pending ++ [(v_new, τ_new, mv, rty_new.ty)]) env₂ extHook := by
  have hDeref : iprop(concretizesApp ctx.κ t_new v_llbc mv 64 ∗
      (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt v_llbc ∗ val_valid T pc.env mv rty_new.ty) ⊢@{IProp GF}
    WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv rty_new.ty).run) @>
      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
      {{ fun () => iprop(concretizesApp ctx.κ t_new v_llbc mv 64 ∗
        (evalTyAppPreds ctx.κ t_new).ownNoAddr ci.γt v_llbc ∗ val_valid T pc.env mv rty_new.ty) }} := by
    iintro ⟨#Hc, Hna, #Hvv⟩
    ihave Hwp := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
      ci.tid pc.env mv rty_new.ty hnoSafe $$ Hvv
    iapply wpi_wand $$ Hwp
    iintro %u_unit _; cases u_unit
    isplitr
    · iexact Hc
    · isplitl [Hna]
      · iexact Hna
      · iexact Hvv
  iintro Hbody₂ Hpend₁ Hov #Hc Hna #Hvv Hpool Hext
  iapply (CharonSimInvPending_snoc_of_wit hwf hNoUb wit₁ wit₂ han_eq hpres hτ_u ht_u hl_u
    hc_new htr_new hnc_new hres_new hsz_new hwf_ty hnl hv_nb hno_l hnb_v huc_v hadt_v hbox_v hDeref)
    $$ Hbody₂ Hpend₁ Hov Hc Hna Hvv Hvv Hpool Hext

/-- Non-destructively extract per-entry resolved `TyApp` / `ResolvedTy` witnesses from `CharonSimInvPending`
    (for `CharonRvalStaticWf.pendingEntry_operandTy_resolves` & `repeatEntry_operandTy_resolves`). -/
theorem CharonSimInvPending_extract_entry_types
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {pending : List (PendingEntry T)}
    {env : SymExecEnv sc.ctx} :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env extHook ⊢@{IProp GF}
      ⌜∀ e ∈ pending, ∃ (τ_i : SymTy) (t_i : TyApp) (rty_i : ResolvedTy),
        τ_i.eqUpToRegions e.2.1 = true ∧
        SymTyAppCompat sc.env τ_i t_i ∧
        TyApp.TraitRefsWf T pc.env.prog t_i ∧
        TyAppNoCycleStubs t_i ∧
        TyApp.resolve? T pc ctx.κ t_i false 64 = .ok rty_i ∧
        rty_i.ty = e.2.2.2 ∧
        rty_i.pointee.layout.isSized = true ∧
        e.2.2.2.Wf T pc.env.prog ∧
        e.1.hasLoans = false⌝ ∗
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env extHook := by
  have hlist : ∀ {L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon} (A : SymState) (ps : List (PendingEntry T)),
      PendingRuntimeMatch sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon A ps ⊢@{IProp GF}
        ⌜∀ e ∈ ps, ∃ (τ_i : SymTy) (t_i : TyApp) (rty_i : ResolvedTy),
          τ_i.eqUpToRegions e.2.1 = true ∧ SymTyAppCompat sc.env τ_i t_i ∧
          TyApp.TraitRefsWf T pc.env.prog t_i ∧ TyAppNoCycleStubs t_i ∧
          TyApp.resolve? T pc ctx.κ t_i false 64 = .ok rty_i ∧ rty_i.ty = e.2.2.2 ∧
          rty_i.pointee.layout.isSized = true ∧ e.2.2.2.Wf T pc.env.prog ∧ e.1.hasLoans = false⌝ ∗
        PendingRuntimeMatch sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon A ps := by
    intro L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon A ps
    induction ps generalizing A with
    | nil =>
      iintro H
      isplitr
      · ipureintro; intro _ h; cases h
      · iexact H
    | cons p rest ih =>
      rcases p with ⟨v, τ, mv, ty_mr⟩
      dsimp only [PendingRuntimeMatch]
      unfold PendingRuntimeOne
      iintro ⟨⟨%τ_i, %t_i, %rty_i, %P_val, %hp, Hvv, HP⟩, Htl⟩
      icases ih (pushPendingAnon A v) $$ Htl with ⟨%htl, Htl⟩
      isplitr
      · ipureintro; intro e he; rcases List.mem_cons.mp he with rfl | hm
        · exact ⟨τ_i, t_i, rty_i, hp.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1⟩
        · exact htl e hm
      · isplitl [Hvv HP]
        · iexists τ_i, t_i, rty_i, P_val
          isplitr
          · ipureintro; exact hp
          · iframe Hvv HP
        · iexact Htl
  unfold CharonSimInvPending CharonStateInterpPending
  iintro ⟨%hNoUb, ⟨%wit, Hbody, Hpend⟩, Hpool, Hext⟩
  icases hlist Ω pending $$ Hpend with ⟨%hall, Hpend⟩
  isplitr
  · ipureintro; exact hall
  · isplitr
    · ipureintro; exact hNoUb
    · isplitl [Hbody Hpend]
      · iexists wit; iframe Hbody Hpend
      · iframe Hpool Hext

/-- Temporarily check out `val_valid` and `checkValueDerefLang`-preserving `D` from a singleton
    `CharonSimInvPending` (`aggregateTransmuteStruct_prepare_p2`). -/
theorem CharonSimInvPending_extract_deref
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {fr : StackFrame (BasicMem T)} {Ω : SymState}
    {v : SymVal} {τ : SymTy} {mv : MrValue} {ty_mr : _root_.MiniRust.Ty}
    {env : SymExecEnv sc.ctx} :
    CharonSimInvPending sc ci TermPost extPin fr Ω [(v, τ, mv, ty_mr)] env extHook ⊢@{IProp GF}
      ∃ D : IProp GF,
        ⌜ty_mr.Wf T pc.env.prog ∧
          (D ⊢@{IProp GF}
            WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv ty_mr).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
        val_valid T pc.env mv ty_mr ∗
        D ∗
        (D -∗ CharonSimInvPending sc ci TermPost extPin fr Ω [(v, τ, mv, ty_mr)] env extHook) := by
  unfold CharonSimInvPending CharonStateInterpPending
  dsimp only [PendingRuntimeMatch]
  unfold PendingRuntimeOne
  iintro ⟨%hNoUb, ⟨%wit, Hbody, ⟨%τ_i, %t_i, %rty_i, %P_val, %hp, #Hvv, HP⟩, _⟩, Hpool, Hext⟩
  iexists P_val
  isplitr; · ipureintro; exact ⟨hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  isplitr; · iexact Hvv
  isplitl [HP]; · iexact HP
  iintro HP'
  isplitr; · ipureintro; exact hNoUb
  isplitl [Hbody HP']
  · iexists wit; isplitl [Hbody]; · iexact Hbody
    isplitl [HP']
    · iexists τ_i, t_i, rty_i, P_val
      isplitr
      · ipureintro; exact hp
      · isplitr
        · iexact Hvv
        · iexact HP'
    · itrivial
  · iframe Hpool Hext

/-- Decompose a singleton `CharonSimInvPending` into its in-register Mode-B components whenever
    `isDirectModeBPending v τ_i = true` (e.g. `unsizeArray{Shr,Mut,Res}_repack_p2`). -/
theorem CharonSimInvPending_singleton_elim_directModeB
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {fr : StackFrame (BasicMem T)} {Ω : SymState}
    {v : SymVal} {τ : SymTy} {mv : MrValue} {ty_mr : _root_.MiniRust.Ty}
    {env : SymExecEnv sc.ctx}
    (hdir : ∀ τ_i, τ_i.eqUpToRegions τ = true → isDirectModeBPending v τ_i = true) :
    CharonSimInvPending sc ci TermPost extPin fr Ω [(v, τ, mv, ty_mr)] env extHook ⊢@{IProp GF}
      ⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      ∃ (wit : CharonStateWit sc ci.γt (pushPendingAnons Ω [v]) env)
        (τ_i : SymTy) (t_i : TyApp) (rty_i : ResolvedTy) (D_deref : IProp GF),
        ⌜wit.anonTy? Ω.freshAnon = some τ_i ∧ τ_i.eqUpToRegions τ = true ∧
          wit.anonApp? Ω.freshAnon = some t_i ∧ SymTyAppCompat sc.env τ_i t_i ∧
          TyApp.TraitRefsWf T pc.env.prog t_i ∧ TyAppNoCycleStubs t_i ∧
          TyApp.resolve? T pc ctx.κ t_i false 64 = .ok rty_i ∧
          rty_i.ty = ty_mr ∧ rty_i.pointee.layout.isSized = true ∧ ty_mr.Wf T pc.env.prog ∧
          v.hasLoans = false ∧ wit.llbcAnon Ω.freshAnon ≠ .bot ∧
          (wit.llbcAnon Ω.freshAnon).hasOuterLoan = false ∧ (wit.llbcAnon Ω.freshAnon).hasNoBot = true ∧
          (wit.llbcAnon Ω.freshAnon).hasNoOuterUnsafeCell = true ∧
          (rty_i.pointee.freeze = true ∨ (wit.llbcAnon Ω.freshAnon).hasNoOuterAdt = true) ∧
          (iprop(concretizesApp ctx.κ t_i (wit.llbcAnon Ω.freshAnon) mv 64 ∗
              (evalTyAppPreds ctx.κ t_i).ownNoAddr ci.γt (wit.llbcAnon Ω.freshAnon) ∗
              OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
                (wit.F_anon Ω.freshAnon) v τ_i (wit.llbcAnon Ω.freshAnon) ∗
              D_deref) ⊢@{IProp GF}
            WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv ty_mr).run) @>
              langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
              {{ fun () => iprop(concretizesApp ctx.κ t_i (wit.llbcAnon Ω.freshAnon) mv 64 ∗
                (evalTyAppPreds ctx.κ t_i).ownNoAddr ci.γt (wit.llbcAnon Ω.freshAnon) ∗
                OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
                  (wit.F_anon Ω.freshAnon) v τ_i (wit.llbcAnon Ω.freshAnon) ∗
                D_deref) }})⌝ ∗
        CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω [v] env wit extHook ∗
        concretizesApp ctx.κ t_i (wit.llbcAnon Ω.freshAnon) mv 64 ∗
        (evalTyAppPreds ctx.κ t_i).ownNoAddr ci.γt (wit.llbcAnon Ω.freshAnon) ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon Ω.freshAnon) v τ_i (wit.llbcAnon Ω.freshAnon) ∗
        val_valid T pc.env mv ty_mr ∗ D_deref ∗ NaPool ci.γt (↑unsyncN) ∗ extPin.pinInv := by
  have hmap : [(v, τ, mv, ty_mr)].map Prod.fst = [v] := rfl
  unfold CharonSimInvPending CharonStateInterpPending; dsimp only; rw [hmap]
  dsimp only [PendingRuntimeMatch]; unfold PendingRuntimeOne
  iintro ⟨%hNoUb, ⟨%wit, Hbody, ⟨%τ_i, %t_i, %rty_i, %P_val, %hp, #Hvv, HP⟩, _⟩, Hpool, Hext⟩
  obtain ⟨hnb, huc, hadt, D_d, hd1, hd2⟩ := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hdir τ_i hp.2.1)
  icases hd2 $$ HP with ⟨#Hc, Hna, Hov, HD⟩
  isplitr; · ipureintro; exact hNoUb
  iexists wit, τ_i, t_i, rty_i, D_d
  isplitr
  · ipureintro
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hnb, huc, hadt, hd1⟩
  isplitl [Hbody]; { iexact Hbody }; isplitr; { iexact Hc }; isplitl [Hna]; { iexact Hna }
  isplitl [Hov]; { iexact Hov }; isplitr; { iexact Hvv }; iframe HD Hpool Hext

theorem PendingRuntimeMatch_iff_zip
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal) :
    ∀ (Ω : SymState) (triples : List (PendingEntry T)),
      PendingRuntimeMatch sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon Ω triples ⊣⊢@{IProp GF}
        [∗list] ue ∈ (pendingSlotIds Ω (triples.map Prod.fst)).zip triples,
          PendingRuntimeOne sc ci TermPost L Γ Γ_symB S anonTy? anonApp? F_anon llbcAnon
            ue.1 ue.2.1 ue.2.2.1 ue.2.2.2.1 ue.2.2.2.2
  | _, [] => .rfl
  | Ω, (v, τ, mv, ty_mr) :: rest => by
    simp only [List.map_cons, pendingSlotIds_cons, List.zip_cons_cons, PendingRuntimeMatch]
    exact BI.sep_congr .rfl (PendingRuntimeMatch_iff_zip ci TermPost L Γ Γ_symB S
      anonTy? anonApp? F_anon llbcAnon (pushPendingAnon Ω v) rest)

/-- Unpack `CharonSimInvPending` over multi-operand `triples` into `CharonStateInterpBodyPending`
    and a zipped `[∗list]` of `PendingRuntimeOne` slots. -/
theorem CharonSimInvPending_elim_zip
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {triples : List (PendingEntry T)}
    {env : SymExecEnv sc.ctx} :
    CharonSimInvPending sc ci TermPost extPin fr Ω triples env extHook ⊢@{IProp GF}
      ⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      (∃ wit : CharonStateWit sc ci.γt (pushPendingAnons Ω (triples.map Prod.fst)) env,
        CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω (triples.map Prod.fst) env wit extHook ∗
        [∗list] ue ∈ (pendingSlotIds Ω (triples.map Prod.fst)).zip triples,
          PendingRuntimeOne sc ci TermPost wit.L wit.Γ wit.Γ_symB wit.S
            wit.anonTy? wit.anonApp? wit.F_anon wit.llbcAnon ue.1 ue.2.1 ue.2.2.1 ue.2.2.2.1 ue.2.2.2.2) ∗
      NaPool ci.γt (↑unsyncN) ∗ extPin.pinInv := by
  unfold CharonSimInvPending CharonStateInterpPending
  iintro ⟨%hNoUb, ⟨%wit, Hbody, Hpend⟩, Hpool, Hext⟩
  isplitr
  · ipureintro; exact hNoUb
  · isplitr [Hpool Hext]
    · iexists wit; isplitl [Hbody]
      · iexact Hbody
      · iapply (PendingRuntimeMatch_iff_zip ci TermPost wit.L wit.Γ wit.Γ_symB wit.S
          wit.anonTy? wit.anonApp? wit.F_anon wit.llbcAnon Ω triples).1; iexact Hpend
    · iframe Hpool Hext

/-- General singleton `CharonSimInvPending` constructor for compound/aggregate values (including
    tuples, structs, enums, arrays, and repeats containing non-freeze `UnsafeCell` `HiTyRel` fields)
    where `isDirectModeBPending v τ_i = false`. -/
theorem CharonSimInvPending_singleton_intro_general
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env : SymExecEnv sc.ctx}
    {v : SymVal} {τ_i τ : SymTy} {t_i : TyApp} {rty_i : ResolvedTy} {mv : MrValue} {P_val : IProp GF}
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (wit : CharonStateWit sc ci.γt (pushPendingAnons Ω [v]) env)
    (hWide : Target.WidePtrWf T)
    (hτ_u : wit.anonTy? Ω.freshAnon = some τ_i) (heqR : τ_i.eqUpToRegions τ = true)
    (ht_u : wit.anonApp? Ω.freshAnon = some t_i) (hc_i : SymTyAppCompat sc.env τ_i t_i)
    (htr_i : TyApp.TraitRefsWf T pc.env.prog t_i) (hnc_i : TyAppNoCycleStubs t_i)
    (hres_i : TyApp.resolve? T pc ctx.κ t_i false 64 = .ok rty_i)
    (hsz_i : rty_i.pointee.layout.isSized = true) (hwf_ty : rty_i.ty.Wf T pc.env.prog)
    (hnl : v.hasLoans = false)
    (hv_nb : wit.llbcAnon Ω.freshAnon ≠ .bot) (hno_l : (wit.llbcAnon Ω.freshAnon).hasOuterLoan = false)
    (hbox_v : ∀ p_h v_in, wit.llbcAnon Ω.freshAnon = .box p_h v_in →
      (∃ inner_s, v = .box inner_s) ∨ (∃ σ ty_b, v = .sym σ ty_b) ∨ (∃ σ ty_b, v = .symB σ ty_b))
    (hnotDir : isDirectModeBPending v τ_i = false)
    (hcheck : P_val ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang mv rty_i.ty).run) @>
        langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => P_val }})
    (hstore : ∀ (p_dst : MrPlace) (τ_dst : SymTy) (t_dst : TyApp) (rty_dst : ResolvedTy),
      τ_i.eqUpToRegions τ_dst = true → SymTyAppCompat sc.env τ_dst t_dst →
      TyApp.TraitRefsWf T pc.env.prog t_dst → TyAppNoCycleStubs t_dst →
      TyApp.resolve? T pc ctx.κ t_dst false 64 = .ok rty_dst →
      rty_dst.ty = rty_i.ty → rty_dst.pointee.layout.isSized = true →
      (iprop(live_place_pts T pc.env p_dst (.own 1) mv rty_i.ty ∗ P_val) ⊢@{IProp GF}
        |={⊤}=> ∃ v_llbc' : LLBCVal,
          ⌜v_llbc' ≠ .bot ∧ v_llbc'.hasOuterLoan = false ∧
            (∀ C bp it, C.extract? v = some (.boxDerefPtr bp it) →
              symValCtxLLBC? C v_llbc' = symValCtxLLBC? C (wit.llbcAnon Ω.freshAnon)) ∧
            (∀ p_h v_in, v_llbc' = .box p_h v_in →
              (∃ inner_s, v = .box inner_s) ∨ (∃ σ ty_b, v = .sym σ ty_b) ∨ (∃ σ ty_b, v = .symB σ ty_b))⌝ ∗
          (evalTyAppPreds ctx.κ t_dst).ownPlace ci.γt p_dst v_llbc' ∗
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt (wit.F_anon Ω.freshAnon) v τ_dst v_llbc')) :
    CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω [v] env wit extHook -∗
      val_valid T pc.env mv rty_i.ty -∗ P_val -∗
      NaPool ci.γt (↑unsyncN) -∗ extPin.pinInv -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω [(v, τ, mv, rty_i.ty)] env extHook := by
  have hmap : [(v, τ, mv, rty_i.ty)].map Prod.fst = [v] := rfl
  unfold CharonSimInvPending CharonStateInterpPending
  dsimp only; rw [hmap]; dsimp only [PendingRuntimeMatch]
  unfold PendingRuntimeOne
  iintro Hbody #Hvv HP Hpool Hext
  isplitr; · ipureintro; exact hNoUb
  isplitr [Hpool Hext]
  · iexists wit; isplitl [Hbody]; · iexact Hbody
    isplitl [HP]
    · iexists τ_i, t_i, rty_i, P_val
      isplitr
      · ipureintro
        exact ⟨hτ_u, heqR, ht_u, hc_i, htr_i, hnc_i, hres_i, rfl, hsz_i, hWide, hwf_ty,
          hnl, hv_nb, hno_l, hbox_v, hcheck, hstore, fun hd => by rw [hnotDir] at hd; cases hd⟩
      · isplitr; { iexact Hvv }; { iexact HP }
    · itrivial
  · iframe Hpool Hext

abbrev CharonSimInvPending_repack_tuple  := @CharonSimInvPending_singleton_intro_general
abbrev CharonSimInvPending_repack_struct := @CharonSimInvPending_singleton_intro_general
abbrev CharonSimInvPending_repack_enum   := @CharonSimInvPending_singleton_intro_general
abbrev CharonSimInvPending_repack_array  := @CharonSimInvPending_singleton_intro_general
abbrev CharonSimInvPending_repack_repeat := @CharonSimInvPending_singleton_intro_general

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Writing to a `.localHole x C` commutes identically with `pushPendingAnons` and preserves `anons`! -/
theorem localHole_write?_comm_pushPendingAnons
    {Ω Ω' : SymState} {x : LocalId} {C : SymValCtx} {v_new : SymVal}
    (hw : (SymHole.localHole x C).write? Ω v_new = some Ω') (vs : List SymVal) :
    Ω'.anons = Ω.anons ∧ Ω'.freshAnon = Ω.freshAnon ∧
    pendingSlotIds Ω' vs = pendingSlotIds Ω vs ∧
    (SymHole.localHole x C).write? (pushPendingAnons Ω vs) v_new = some (pushPendingAnons Ω' vs) := by
  simp only [SymHole.write?] at hw
  cases hx : Ω.getLocal? x <;> simp [hx] at hw
  rename_i s; cases s <;> simp at hw
  rename_i root
  rcases hw with ⟨hex, hw_eq⟩
  subst hw_eq
  have hcomm : ∀ (A : SymState) (ws : List SymVal),
      pendingSlotIds (A.setLocal x (.live (C.plug v_new))) ws = pendingSlotIds A ws ∧
      pushPendingAnons (A.setLocal x (.live (C.plug v_new))) ws =
        (pushPendingAnons A ws).setLocal x (.live (C.plug v_new)) := by
    intro A ws; induction ws generalizing A with
    | nil => exact ⟨rfl, rfl⟩
    | cons w ws ih =>
      have hfr : (A.setLocal x (.live (C.plug v_new))).freshAnon = A.freshAnon := rfl
      have h1 : pushPendingAnon (A.setLocal x (.live (C.plug v_new))) w =
          (pushPendingAnon A w).setLocal x (.live (C.plug v_new)) := by
        cases A; rfl
      simp only [pendingSlotIds_cons, pushPendingAnons_cons, hfr, h1]
      exact ⟨congrArg _ (ih (pushPendingAnon A w)).1, (ih (pushPendingAnon A w)).2⟩
  obtain ⟨hids, hpush⟩ := hcomm Ω vs
  refine ⟨rfl, rfl, hids, ?_⟩
  simp only [SymHole.write?, pushPendingAnons_getLocal?, hx, hex, ↓reduceIte, hpush]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem epo_resolvePlace_hole_isLocal {Ω : SymState} {p : SymPlace} {h : SymHole}
    (hres : ResolvePlace Ω p h) : h.isLocal = true := by
  induction hres with
  | loc _ => rfl
  | derefBoxPtr _ _ _ _ _ ihBox => simpa using ihBox
  | _ => simpa using ‹_›

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem epo_hole_isLocal_of_resolve {Ω : SymState} {p : SymPlace} {h : SymHole}
    (hres : ResolvePlace Ω p h) : ∃ x C, h = .localHole x C := by
  have hl := epo_resolvePlace_hole_isLocal hres
  cases h with
  | localHole x C => exact ⟨x, C, rfl⟩
  | anonHole _ _ => simp [SymHole.isLocal] at hl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Every `EvalPlaceExprRange` / `EvalPlaceExpr` preserves `Ω₁.anons = Ω.anons` and `pendingSlotIds`! -/
theorem evalPlaceExprRange_preserves_anons
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} :
    ∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)},
      EvalPlaceExprRange krate opaqueAdts ctx sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl →
      Ω₁.anons = Ω.anons ∧ Ω₁.freshAnon = Ω.freshAnon ∧
      ∀ vs, pendingSlotIds Ω₁ vs = pendingSlotIds Ω vs := by
  suffices hfuel : ∀ n,
      (∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {pl sp it_pl},
        EvalPlaceExprAtRange krate ctx sglobSig opaqueAdts n s₀ s₁ Ω pl sp Ω₁ it_pl →
        Ω₁.anons = Ω.anons ∧ Ω₁.freshAnon = Ω.freshAnon) ∧
      (∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op v τ it_op},
        EvalOperandAtRange krate opaqueAdts ctx sglobSig n s₀ s₁ Ω op v τ Ω₁ it_op →
        Ω₁.anons = Ω.anons ∧ Ω₁.freshAnon = Ω.freshAnon) by
    intro s₀ s₁ Ω Ω₁ pl sp it_pl ⟨n, hn⟩
    obtain ⟨ha, hf⟩ := (hfuel n).1 hn
    have hids : ∀ (A B : SymState), A.anons = B.anons → ∀ vs, pendingSlotIds A vs = pendingSlotIds B vs := by
      intro A B han vs; induction vs generalizing A B with
      | nil => rfl
      | cons w ws ih =>
        have hfr : A.freshAnon = B.freshAnon := by unfold SymState.freshAnon SymState.allAnonIds; rw [han]
        have han' : (pushPendingAnon A w).anons = (pushPendingAnon B w).anons := by
          simp [pushPendingAnon, SymState.setAnon, hfr, han]
        simp only [pendingSlotIds_cons, hfr, ih _ _ han']
    exact ⟨ha, hf, hids Ω₁ Ω ha⟩
  intro n; induction n with
  | zero =>
    refine ⟨(fun h => by cases h), fun hop => ?_⟩
    dsimp only [EvalOperandAtRange] at hop
    cases hop <;> first | cases ‹False› | exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hpl : ∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {pl sp it_pl},
        EvalPlaceExprAtRange krate ctx sglobSig opaqueAdts (n + 1) s₀ s₁ Ω pl sp Ω₁ it_pl →
        Ω₁.anons = Ω.anons ∧ Ω₁.freshAnon = Ω.freshAnon := by
      intro s₀ s₁ Ω Ω₁ pl sp it_pl hp; dsimp only [EvalPlaceExprAtRange] at hp
      induction hp with
      | «local» | global => exact ⟨rfl, rfl⟩
      | deref _ _ _ _ _ ihp | field _ _ _ _ _ _ _ ihp | ptrMetadata _ _ _ _ _ ihp => exact ihp
      | index _ hidx _ ihp => exact ⟨(ih.2 hidx).1.trans ihp.1, (ih.2 hidx).2.trans ihp.2⟩
      | subslice _ hfr hto _ _ ihp =>
        exact ⟨(ih.2 hto).1.trans ((ih.2 hfr).1.trans ihp.1),
               (ih.2 hto).2.trans ((ih.2 hfr).2.trans ihp.2)⟩
    refine ⟨hpl, fun hop => ?_⟩
    dsimp only [EvalOperandAtRange] at hop
    cases hop with
    | copy _ hexpr | copyStatic hexpr | copyDynStatic hexpr => exact hpl hexpr
    | move _ hexpr _ hres _ _ _ _ _ _ _ _ _ hwrite _ =>
      have h1 := hpl hexpr
      obtain ⟨_, _, rfl⟩ := epo_hole_isLocal_of_resolve hres
      obtain ⟨ha, hf, _, _⟩ := localHole_write?_comm_pushPendingAnons hwrite []
      exact ⟨ha.trans h1.1, hf.trans h1.2⟩
    | _ => exact ⟨rfl, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem evalPlaceExpr_preserves_anons
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : EvalPlaceExpr krate opaqueAdts ctx sglobSig Ω pl sp Ω₁ it_pl) :
    Ω₁.anons = Ω.anons ∧ Ω₁.freshAnon = Ω.freshAnon ∧
    ∀ vs, pendingSlotIds Ω₁ vs = pendingSlotIds Ω vs :=
  let ⟨_, _, _, hr⟩ := h; evalPlaceExprRange_preserves_anons hr

end PendingInterpAndPureLaws

/-! ## Section 2: Direct `ownPlace` Loads, Mutual `EvalPlaceExprAt` ITree Stepping, & `evalPlace_*` -/

section PlaceLoadsAndEvalPlaceSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-! ### 2.1 UB Elimination, `NaPool` Disjointness Extraction, & Direct `ownPlace` Copy/Move Rules -/

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem epo_lupd_fupd_false_elim {sem : SemCtx T GF pc} {κ : InstCtx T GF pc sem}
    {γt : LLBCThreadId} {γf : GName} {F : CoPset} {Q : IProp GF} :
    (|={⊤}=> (⌜False⌝ : IProp GF)) ⊢@{IProp GF} LUpd1 κ γt γf ⊤ F Q := by
  iintro Hf; iapply (LUpd_fupd κ γt γf ⊤ ⊤ F); imod Hf with %hf; exact False.elim hf

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem epo_lupd_ub_elim {sem : SemCtx T GF pc} {κ : InstCtx T GF pc sem}
    {γt : LLBCThreadId} {γf : GName} {F : CoPset} (MSpecs : MagicSpecs GF Eff)
    {TermPost : TerminationInfo → IProp GF} (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    {R : Type} (msg : String) (Ψ : R → IProp GF) {Q : IProp GF} :
    wpWith MSpecs ⊤ TermPost (Aeneas.ITree.ub msg) Ψ ⊢@{IProp GF} LUpd1 κ γt γf ⊤ F Q := by
  iintro Hwp; iapply epo_lupd_fupd_false_elim; rw [wpWith_ub]
  imod Hwp with Hub; ihave %hf := hNoUb msg $$ Hub; exact False.elim hf

theorem epo_lval_fupd_false_elim {sem : SemCtx T GF pc} {κ : InstCtx T GF pc sem}
    {γt : LLBCThreadId} {γf : GName} {SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF}
    {TermPost : TerminationInfo → IProp GF} {tid : ThreadId} {F : CoPset}
    {th : Thread (BasicMem T)} {mmOp : ValueExpr} {Φ : MrValue → _root_.MiniRust.Ty → IProp GF} :
    (|={⊤}=> (⌜False⌝ : IProp GF)) ⊢@{IProp GF} LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F th mmOp Φ := by
  iintro Hf; iapply (LValWP_fupd_l κ γt γf SpawnOblig TermPost tid); imod Hf with %hf; exact False.elim hf

theorem epo_lval_ub_elim {sem : SemCtx T GF pc} {κ : InstCtx T GF pc sem}
    {γt : LLBCThreadId} {γf : GName} {SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF}
    {TermPost : TerminationInfo → IProp GF} {tid : ThreadId} {F : CoPset}
    {th : Thread (BasicMem T)} {mmOp : ValueExpr} {Φ : MrValue → _root_.MiniRust.Ty → IProp GF}
    (MSpecs : MagicSpecs GF Eff) (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    {R : Type} (msg : String) (Ψ : R → IProp GF) :
    wpWith MSpecs ⊤ TermPost (Aeneas.ITree.ub msg) Ψ ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F F th mmOp Φ := by
  iintro Hwp; iapply epo_lval_fupd_false_elim; rw [wpWith_ub]
  imod Hwp with Hub; ihave %hf := hNoUb msg $$ Hub; exact False.elim hf

theorem epo_lplaceWP_extract_disjoint {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {E F₁ F₂ F_ext : CoPset} {self : Thread (BasicMem T)} {pe : PlaceExpr}
    {Φ : MrPlace → _root_.MiniRust.Ty → IProp GF} :
    ⊢@{IProp GF} NaPool γt F_ext -∗
      (⌜F₁ ## F_ext⌝ -∗ NaPool γt F_ext -∗ LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ) -∗
      LPlaceWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self pe Φ := by
  have hkeep : NaPool (GF := GF) γt F₁ ∗ NaPool γt F_ext ⊢@{IProp GF}
      ⌜F₁ ## F_ext⌝ ∗ NaPool γt F₁ ∗ NaPool γt F_ext := by
    iintro ⟨H1, H2⟩; ihave %hd := NaPool_disjoint $$ H1 H2
    isplitr; · ipureintro; exact hd
    iframe H1 H2
  unfold LPlaceWP; iintro Hext Hk Hframe Hpool1
  icases hkeep $$ [Hpool1 Hext] with ⟨%hdisj, Hpool1, Hext⟩
  · iframe Hpool1 Hext
  iapply Hk $$ [] Hext Hframe Hpool1; ipureintro; exact hdisj

private theorem epo_lval_load_own_branch
    {sem : SemCtx T GF pc}
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₂ : CoPset} (self : Thread (BasicMem T))
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (p' : MrPlace) (t' : TyApp) (rty' : ResolvedTy) (v_sub : LLBCVal) (D : IProp GF)
    (htr : TyApp.TraitRefsWf T pc.env.prog t') (hnc : TyAppNoCycleStubs t')
    (hres : TyApp.resolve? T pc κ t' false 64 = .ok rty')
    (hwf : rty'.ty.Wf T pc.env.prog) (hsized : rty'.pointee.layout.isSized = true)
    (hCopy : IsCopyApp κ t')
    (hno : v_sub.hasOuterLoan = false) (hbot : v_sub.hasNoBot = true)
    (huc : v_sub.hasNoOuterUnsafeCell = true)
    (hadt_v : rty'.pointee.freeze = true ∨ v_sub.hasNoOuterAdt = true)
    (hDeref : ∀ mv, iprop(concretizesApp κ t' v_sub mv 64 ∗
        (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ D) ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
        langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤
        {{ fun () => iprop(concretizesApp κ t' v_sub mv 64 ∗
          (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ D) }}) :
    LLBCFrame κ γt γf -∗
      NaPool γt F₂ -∗
      D -∗
      (evalTyAppPreds κ t').ownPlace γt p' v_sub -∗
      (∀ mv, val_valid T pc.env mv rty'.ty -∗ (evalTyAppPreds κ t').ownPlace γt p' v_sub -∗
        concretizesApp κ t' v_sub mv 64 -∗ (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗ D -∗ Φ mv rty'.ty) -∗
      ∃ dq mv D',
        ⌜rty'.ty.Wf T pc.env.prog ∧
          (D' ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
            langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D' }})⌝ ∗
        live_place_pts T pc.env p' dq mv rty'.ty ∗ D' ∗
        (live_place_pts T pc.env p' dq mv rty'.ty ∗ D' -∗
          iprop(|={⊤}=> ⌜self = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mv rty'.ty)) := by
  have hiff := evalTyAppPreds_ownPlace_iff_ownVal hFuel hSemWf κ htr hnc hres hsized γt p' v_sub
    hno hbot huc hadt_v
  iintro Hf' Hp' HD Hown Hwand
  icases hiff.1 $$ Hown with ⟨%mv, Hpts, #Hc, Hna⟩
  ihave #Hvv := concretizesApp_valid hFuel κ t' hres $$ Hc
  let D' : IProp GF := iprop(
    (concretizesApp κ t' v_sub mv 64 ∗ (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ D) ∗
    LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗
    (∀ mv, val_valid T pc.env mv rty'.ty -∗ (evalTyAppPreds κ t').ownPlace γt p' v_sub -∗
      concretizesApp κ t' v_sub mv 64 -∗ (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗ D -∗ Φ mv rty'.ty))
  have hd_step : D' ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
      langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D' }} := by
    dsimp only [D']
    iintro ⟨Hcore, Hrest⟩
    ihave Hcd := hDeref mv $$ Hcore
    iapply wpi_wand $$ Hcd
    iintro %u Hcore'; cases u; iframe Hcore' Hrest
  iexists (.own 1), mv, D'
  isplitr; · ipureintro; exact ⟨hwf, hd_step⟩
  isplitl [Hpts]; · iexact Hpts
  isplitl [Hna HD Hf' Hp' Hwand]
  · dsimp only [D']
    isplitl [Hna HD]
    · isplitr
      · iexact Hc
      · iframe Hna HD
    · iframe Hf' Hp' Hwand
  iintro ⟨Hpts', ⟨⟨#Hc', Hna', HD'⟩, Hf'', Hp'', Hwand'⟩⟩
  icases hCopy γt v_sub $$ Hna' with ⟨Hna1, Hna2⟩
  ihave Hown' := hiff.2 $$ [Hpts' Hna1]
  · iexists mv
    isplitl [Hpts']; · iexact Hpts'
    isplitr; · iexact Hc'
    iexact Hna1
  imodintro
  isplitr; · ipureintro; rfl
  iframe Hf'' Hp''
  iapply Hwand' $$ %mv Hvv Hown' Hc' Hna2 HD'

private theorem epo_lval_load_shr_branch
    {sem : SemCtx T GF pc}
    (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₂ : CoPset} (self : Thread (BasicMem T))
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (p' : MrPlace) (t' : TyApp) (rty' : ResolvedTy) (v_sub : LLBCVal) (D : IProp GF) (q : Qp)
    (hres : TyApp.resolve? T pc κ t' false 64 = .ok rty')
    (hwf : rty'.ty.Wf T pc.env.prog) (hShr : IsShrCopyApp κ t' rty')
    (hDeref : ∀ mv, iprop(concretizesApp κ t' v_sub mv 64 ∗
        (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ D) ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
        langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤
        {{ fun () => iprop(concretizesApp κ t' v_sub mv 64 ∗
          (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ D) }}) :
    LLBCFrame κ γt γf -∗
      NaPool γt F₂ -∗
      D -∗
      (evalTyAppPreds κ t').shrPlace γt q p' v_sub -∗
      (∀ mv, val_valid T pc.env mv rty'.ty -∗ (evalTyAppPreds κ t').shrPlace γt q p' v_sub -∗
        concretizesApp κ t' v_sub mv 64 -∗ (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗ D -∗ Φ mv rty'.ty) -∗
      ∃ dq mv D',
        ⌜rty'.ty.Wf T pc.env.prog ∧
          (D' ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
            langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D' }})⌝ ∗
        live_place_pts T pc.env p' dq mv rty'.ty ∗ D' ∗
        (live_place_pts T pc.env p' dq mv rty'.ty ∗ D' -∗
          iprop(|={⊤}=> ⌜self = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mv rty'.ty)) := by
  iintro Hf' Hp' HD Hshr Hwand
  icases hShr γt q p' v_sub $$ Hshr with ⟨%mv, Hpts, Hclose_shr, #Hc, Hna⟩
  ihave #Hvv := concretizesApp_valid hFuel κ t' hres $$ Hc
  let D' : IProp GF := iprop(
    (concretizesApp κ t' v_sub mv 64 ∗ (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ D) ∗
    (live_place_pts T pc.env p' (.own q) mv rty'.ty -∗ (evalTyAppPreds κ t').shrPlace γt q p' v_sub) ∗
    LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗
    (∀ mv, val_valid T pc.env mv rty'.ty -∗ (evalTyAppPreds κ t').shrPlace γt q p' v_sub -∗
      concretizesApp κ t' v_sub mv 64 -∗ (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗ D -∗ Φ mv rty'.ty))
  have hd_step : D' ⊢@{IProp GF} WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
      langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D' }} := by
    dsimp only [D']
    iintro ⟨Hcore, Hrest⟩
    ihave Hcd := hDeref mv $$ Hcore
    iapply wpi_wand $$ Hcd
    iintro %u Hcore'; cases u; iframe Hcore' Hrest
  iexists (.own q), mv, D'
  isplitr; · ipureintro; exact ⟨hwf, hd_step⟩
  isplitl [Hpts]; · iexact Hpts
  isplitl [Hna HD Hclose_shr Hf' Hp' Hwand]
  · dsimp only [D']
    isplitl [Hna HD]
    · isplitr
      · iexact Hc
      · iframe Hna HD
    · iframe Hclose_shr Hf' Hp' Hwand
  iintro ⟨Hpts', ⟨⟨#Hc', Hna', HD'⟩, Hclose_shr', Hf'', Hp'', Hwand'⟩⟩
  ihave Hshr' := Hclose_shr' $$ Hpts'
  imodintro
  isplitr; · ipureintro; rfl
  iframe Hf'' Hp''
  iapply Hwand' $$ %mv Hvv Hshr' Hc' Hna' HD'

/-- Unified `ownPlace` ∨ `shrPlace` LLBC **copy** rule (`LValWP ... (.Load source)`) allowing place
    focusing to happen *after* lockstep `LPlaceWP ... source` (`[XM-EPO-1]`). -/
theorem epo_lval_load_own_or_shr_copy
    {sem : SemCtx T GF pc}
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ (t' : TyApp) (rty' : ResolvedTy) (v_sub : LLBCVal) (D : IProp GF),
          ⌜ty' = rty'.ty ∧
            TyApp.TraitRefsWf T pc.env.prog t' ∧
            TyAppNoCycleStubs t' ∧
            TyApp.resolve? T pc κ t' false 64 = .ok rty' ∧
            rty'.ty.Wf T pc.env.prog ∧
            rty'.pointee.layout.isSized = true ∧
            IsCopyApp κ t' ∧
            IsShrCopyApp κ t' rty' ∧
            v_sub.hasOuterLoan = false ∧ v_sub.hasNoBot = true ∧
            v_sub.hasNoOuterUnsafeCell = true ∧
            (rty'.pointee.freeze = true ∨ v_sub.hasNoOuterAdt = true) ∧
            (∀ mv, iprop(concretizesApp κ t' v_sub mv 64 ∗
                (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ D) ⊢
              WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
                langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤
                {{ fun () => iprop(concretizesApp κ t' v_sub mv 64 ∗
                  (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ D) }})⌝ ∗
          D ∗
          (((evalTyAppPreds κ t').ownPlace γt p' v_sub ∗
              (∀ mv,
                val_valid T pc.env mv rty'.ty -∗
                (evalTyAppPreds κ t').ownPlace γt p' v_sub -∗
                concretizesApp κ t' v_sub mv 64 -∗
                (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗
                D -∗
                Φ mv rty'.ty)) ∨
           (∃ q : Qp,
              (evalTyAppPreds κ t').shrPlace γt q p' v_sub ∗
              (∀ mv,
                val_valid T pc.env mv rty'.ty -∗
                (evalTyAppPreds κ t').shrPlace γt q p' v_sub -∗
                concretizesApp κ t' v_sub mv 64 -∗
                (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗
                D -∗
                Φ mv rty'.ty)))))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  unfold LValWP
  iintro HP Hframe Hpool
  iapply wpi_fupd
  have hplace_wp : iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalPlaceLang pc.env source).run) @>
        langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤
        {{ fun ((p', ty'), th1) => iprop(∃ dq mv D',
          ⌜ty'.Wf T pc.env.prog ∧
            (D' ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang mv ty').run) @>
              langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D' }})⌝ ∗
          live_place_pts T pc.env p' dq mv ty' ∗ D' ∗
          (live_place_pts T pc.env p' dq mv ty' ∗ D' -∗
            iprop(|={⊤}=> ⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mv ty'))) }} := by
    iintro ⟨HP, Hframe, Hpool⟩
    have hp' := hplace; unfold LPlaceWP at hp'
    ihave Hpl := hp' $$ HP Hframe Hpool
    iapply wpi_wand $$ Hpl
    iintro %res ⟨%hth, Hf', Hp', %t', %rty', %v_sub, %D,
      ⟨%hty, %htr, %hnc, %hres, %hwf, %hsized, %hCopy, %hShr, %hno, %hbot, %huc, %hadt_v, %hDeref⟩,
      HD, Hbr⟩
    rcases res with ⟨⟨p', ty'⟩, th1⟩; dsimp only at hth hty ⊢; cases hth; cases hty
    icases Hbr with (⟨Hown, Hwand⟩ | ⟨%q, Hshr, Hwand⟩)
    · iapply (epo_lval_load_own_branch hFuel hSemWf κ γt γf SpawnOblig tid self Φ p' t' rty' v_sub D
        htr hnc hres hwf hsized hCopy hno hbot huc hadt_v hDeref) $$ Hf' Hp' HD Hown Hwand
    · iapply (epo_lval_load_shr_branch hFuel κ γt γf SpawnOblig tid self Φ p' t' rty' v_sub D q
        hres hwf hShr hDeref) $$ Hf' Hp' HD Hshr Hwand
  iapply (iwp_evalValue_load_live SpawnOblig TermPost tid self pc.env source
    (fun (res : (MrValue × _root_.MiniRust.Ty) × Thread (BasicMem T)) =>
      iprop(|={⊤}=> ⌜res.2 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ res.1.1 res.1.2))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) hplace_wp)
  iframe HP Hframe Hpool

/-- Direct `live_place_pts`-based LLBC **move** rule (`LValWP ... (.Load source)`) working uniformly
    across both Mode-B values and non-freeze `UnsafeCell` `HiTyRel` values (`SpinMutex<T>`, `Cell<T>`,
    generic `T`, and compound structs/enums/tuples/arrays containing them) (`[P1-5]`, `[P1-B108-2]`). -/
theorem epo_lval_load_live_move
    {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) (P : IProp GF)
    (hplace : P ⊢@{IProp GF}
      LPlaceWP κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid ⊤ F₁ F₂ self source
        (fun p' ty' => iprop(∃ (mv : MrValue) (D : IProp GF),
          ⌜ty'.Wf T pc.env.prog ∧
            (D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang mv ty').run) @>
              langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
          live_place_pts T pc.env p' (.own 1) mv ty' ∗
          D ∗
          (live_place_pts_uninit T pc.env p' (.own 1) ty' -∗ D -∗ Φ mv ty')))) :
    P ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  unfold LValWP
  iintro HP Hframe Hpool
  iapply wpi_fupd
  have hplace_wp : iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) ⊢@{IProp GF}
      WPi (embedLangStep tid (self.evalPlaceLang pc.env source).run) @>
        langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤
        {{ fun ((p', ty'), th1) => iprop(∃ dq mv D',
          ⌜ty'.Wf T pc.env.prog ∧
            (D' ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang mv ty').run) @>
              langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D' }})⌝ ∗
          live_place_pts T pc.env p' dq mv ty' ∗ D' ∗
          (live_place_pts T pc.env p' dq mv ty' ∗ D' -∗
            iprop(|={⊤}=> ⌜th1 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ mv ty'))) }} := by
    iintro ⟨HP, Hframe, Hpool⟩
    have hp' := hplace; unfold LPlaceWP at hp'
    ihave Hpl := hp' $$ HP Hframe Hpool
    iapply wpi_wand $$ Hpl
    iintro %res ⟨%hth, Hf', Hp', %mv, %D, ⟨%hwf, %hDeref⟩, Hpts, HD, Hwand⟩
    rcases res with ⟨⟨p', ty'⟩, th1⟩; dsimp only at hth ⊢; cases hth
    let D' : IProp GF := iprop(
      D ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗
      (live_place_pts_uninit T pc.env p' (.own 1) ty' -∗ D -∗ Φ mv ty'))
    iexists (.own 1), mv, D'
    isplitr
    · ipureintro; refine ⟨hwf, ?_⟩
      dsimp only [D']
      iintro ⟨HD0, Hrest⟩
      ihave Hcd := hDeref $$ HD0
      iapply wpi_wand $$ Hcd
      iintro %u HD1; cases u; iframe HD1 Hrest
    isplitl [Hpts]; · iexact Hpts
    isplitl [HD Hf' Hp' Hwand]; · { dsimp only [D']; iframe HD Hf' Hp' Hwand }
    iintro ⟨Hpts', ⟨HD', Hf'', Hp'', Hwand'⟩⟩
    ihave Huninit := live_place_pts_to_uninit $$ Hpts'
    imodintro
    isplitr; · ipureintro; rfl
    iframe Hf'' Hp''
    iapply Hwand' $$ Huninit HD'
  iapply (iwp_evalValue_load_live SpawnOblig TermPost tid self pc.env source
    (fun (res : (MrValue × _root_.MiniRust.Ty) × Thread (BasicMem T)) =>
      iprop(|={⊤}=> ⌜res.2 = self⌝ ∗ LLBCFrame κ γt γf ∗ NaPool γt F₂ ∗ Φ res.1.1 res.1.2))
    iprop(P ∗ LLBCFrame κ γt γf ∗ NaPool γt F₁) hplace_wp)
  iframe HP Hframe Hpool

/-! ### 2.2 `[s₀, s₁)` Fresh-Symbol Range Algebra & Monotone Active-Symbol/Loan Inclusion -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symFresh_pushPendingAnons_of_disj {Ω : SymState} {vs : List SymVal} {σ : SymId}
    (hf : Ω.SymFresh σ) (hdisj : ∀ w ∈ vs, w.containsSym σ = false) :
    (pushPendingAnons Ω vs).SymFresh σ := by
  intro hc
  rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hAc⟩
  · rw [pushPendingAnons_getLocal?] at hx; exact hf (Or.inl ⟨x, v, hx, hv⟩)
  · rcases (pushPendingAnons_exists_anon_iff Ω vs v).mp ⟨u, hu⟩ with ⟨u₀, hu₀⟩ | hw
    · exact hf (Or.inr (Or.inl ⟨u₀, v, hu₀, hv⟩))
    · simp [hdisj v hw] at hv
  · rw [pushPendingAnons_abs] at hA; exact hf (Or.inr (Or.inr ⟨A, hA, hAc⟩))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem freshSym_pos (Ω : SymState) : 1 ≤ Ω.freshSym := Nat.succ_pos _

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem freshSym_le_of_all_lt {Ω : SymState} {s₁ : SymId}
    (hs₁ : 1 ≤ s₁) (hall : ∀ σ ∈ Ω.allSyms, σ < s₁) :
    Ω.freshSym ≤ s₁ := by
  unfold SymState.freshSym
  suffices h : ∀ xs : List Nat, (∀ x ∈ xs, x < s₁) → listMaxNat xs + 1 ≤ s₁ from h Ω.allSyms hall
  intro xs; induction xs with
  | nil => intro _; exact hs₁
  | cons x xs ih =>
    intro h
    have hx := h x (.head _)
    have htl := ih (fun y hy => h y (.tail _ hy))
    dsimp only [listMaxNat]
    omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem symFresh_of_freshSym_le {Ω : SymState} {σ : SymId} (hle : Ω.freshSym ≤ σ) :
    Ω.SymFresh σ :=
  (SymState.SymFresh_iff_not_mem_allSyms Ω σ).mpr fun hm =>
    Nat.not_lt.mpr hle (Ω.freshSym_gt_allSyms σ hm)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem disj_pending_of_freshSym_le {Ω : SymState} {vs : List SymVal} {σ : SymId}
    (hle : (pushPendingAnons Ω vs).freshSym ≤ σ) :
    ∀ w ∈ vs, w.containsSym σ = false := by
  intro w hw
  cases hc : w.containsSym σ
  · rfl
  · obtain ⟨u, hu⟩ := (pushPendingAnons_exists_anon_iff Ω vs w).mpr (Or.inr hw)
    exact False.elim ((symFresh_of_freshSym_le hle) (Or.inr (Or.inl ⟨u, w, hu, hc⟩)))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem epo_leafPlain_copy_props (v : SymVal)
    (hl : (match v with
      | .bool _ | .int _ _ | .char _ | .fnDef _
      | .borrowShr _ _ | .borrowFake _ => true
      | _ => false) = true) :
    symsInVal v = [] ∧ v.hasLoans = false ∧ v.hasMutOrResBorrows = false ∧
    (∀ σ ρ, v.countSymBRegion σ ρ = 0) ∧
    (ValWF krate false v → ValWF krate false v) := by
  cases v <;> simp only at hl <;> try contradiction
  all_goals
    exact ⟨symsInVal_leaf _ trivial, by simp [SymVal.hasLoans],
      by simp [SymVal.hasMutOrResBorrows], symVal_countSymBRegion_leaf _ trivial, id⟩

mutual
  theorem refreshCopyValRange_props {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
      {s₀ s₁ : SymId} {v v' : SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (h : RefreshCopyValRange krate ctx Ω s₀ s₁ v v' newSyms upd) :
      symsInVal v' = newSyms ∧ newSyms.Nodup ∧
      (∀ σ ∈ newSyms, Ω.SymFresh σ ∧ s₀ ≤ σ ∧ σ < s₁) ∧
      v'.hasLoans = false ∧ v'.hasMutOrResBorrows = false ∧
      (∀ σ ρ, v'.countSymBRegion σ ρ = 0) ∧
      shrBorrowsInVal v' = shrBorrowsInVal v ∧
      (ValWF krate false v → ValWF krate false v') := by
    match h with
    | .leafPlain _ hl =>
      obtain ⟨h1, h4, h5, h6, h8⟩ := epo_leafPlain_copy_props _ hl
      exact ⟨h1, List.nodup_nil, (fun _ hm => by cases hm), h4, h5, h6, rfl, h8⟩
    | .sym hfr hb =>
      exact ⟨symsInVal_sym _ _, by simp,
        (fun σ' hm => by simp only [List.mem_singleton] at hm; subst hm; exact ⟨hfr, hb.1, hb.2⟩),
        by simp [SymVal.hasLoans], by simp [SymVal.hasMutOrResBorrows],
        symVal_countSymBRegion_leaf _ trivial,
        by rw [shrBorrowsInVal_leaf _ trivial, shrBorrowsInVal_leaf _ trivial],
        fun _ => ValWF.sym _ _⟩
    | .tuple hl =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := refreshCopyValListRange_props hl
      exact ⟨by simp [symsInVal, collectInVal_tuple, h1], h2, h3,
        by simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]; exact fun ⟨x, hx⟩ => h4 x hx,
        by simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]; exact fun ⟨x, hx⟩ => h5 x hx,
        (fun σ ρ => by rw [symVal_countSymBRegion_tuple]; exact h6 σ ρ),
        by simp [shrBorrowsInVal, collectInVal_tuple, h7],
        fun hv => (ValWF.tuple_iff _).mpr (h8 ((ValWF.tuple_iff _).mp hv))⟩
    | .variant hlist =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := refreshCopyValListRange_props hlist
      have hlen := refreshCopyValListRange_length hlist
      exact ⟨by simp [symsInVal, collectInVal_variant, h1], h2, h3,
        by simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]; exact fun ⟨x, hx⟩ => h4 x hx,
        by simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]; exact fun ⟨x, hx⟩ => h5 x hx,
        (fun σ ρ => by rw [symVal_countSymBRegion_variant]; exact h6 σ ρ),
        by simp [shrBorrowsInVal, collectInVal_variant, h7],
        fun hv => by
          obtain ⟨hsh, hfs⟩ := (ValWF.variant_iff _ _ _ _).mp hv
          exact (ValWF.variant_iff _ _ _ _).mpr ⟨hlen ▸ hsh, h8 hfs⟩⟩
    | .array hl =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := refreshCopyValListRange_props hl
      exact ⟨by simp [symsInVal, collectInVal_array, h1], h2, h3,
        by simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]; exact fun ⟨x, hx⟩ => h4 x hx,
        by simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]; exact fun ⟨x, hx⟩ => h5 x hx,
        (fun σ ρ => by rw [symVal_countSymBRegion_array]; exact h6 σ ρ),
        by simp [shrBorrowsInVal, collectInVal_array, h7],
        fun hv => (ValWF.array_iff _ _).mpr (h8 ((ValWF.array_iff _ _).mp hv))⟩

  theorem refreshCopyValListRange_length {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
      {s₀ s₁ : SymId} {vs vs' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (h : RefreshCopyValListRange krate ctx Ω s₀ s₁ vs vs' newSyms upd) :
      vs'.length = vs.length := by
    match h with
    | .nil _ => rfl
    | .cons _ htl => simp [refreshCopyValListRange_length htl]

  theorem refreshCopyValListRange_props {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
      {s₀ s₁ : SymId} {vs vs' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (h : RefreshCopyValListRange krate ctx Ω s₀ s₁ vs vs' newSyms upd) :
      vs'.flatMap symsInVal = newSyms ∧ newSyms.Nodup ∧
      (∀ σ ∈ newSyms, Ω.SymFresh σ ∧ s₀ ≤ σ ∧ σ < s₁) ∧
      (∀ v' ∈ vs', v'.hasLoans = false) ∧ (∀ v' ∈ vs', v'.hasMutOrResBorrows = false) ∧
      (∀ σ ρ, (vs'.map fun v' => v'.countSymBRegion σ ρ).sum = 0) ∧
      vs'.flatMap shrBorrowsInVal = vs.flatMap shrBorrowsInVal ∧
      ((∀ v ∈ vs, ValWF krate false v) → ∀ v' ∈ vs', ValWF krate false v') := by
    match h with
    | .nil _ =>
      exact ⟨rfl, List.nodup_nil, (fun _ hm => by cases hm),
        (fun _ hm => by cases hm), (fun _ hm => by cases hm),
        (fun _ _ => rfl), rfl, (fun _ _ hm => by cases hm)⟩
    | .cons hhd htl =>
      have hle_hd := hhd.le
      have hle_tl := htl.le
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := refreshCopyValRange_props hhd
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := refreshCopyValListRange_props htl
      exact ⟨by simp [List.flatMap_cons, a1, b1],
        List.nodup_append.mpr ⟨a2, b2, fun s hs t ht he => by
          subst he
          exact Nat.lt_irrefl s (Nat.lt_of_lt_of_le (a3 s hs).2.2 (b3 s ht).2.1)⟩,
        (fun σ hm => (List.mem_append.mp hm).elim
          (fun h1 => let ⟨hf, hl, hr⟩ := a3 σ h1; ⟨hf, hl, Nat.lt_of_lt_of_le hr hle_tl⟩)
          (fun h2 => let ⟨hf, hl, hr⟩ := b3 σ h2; ⟨hf, Nat.le_trans hle_hd hl, hr⟩)),
        (fun x hx => (List.mem_cons.mp hx).elim (· ▸ a4) (b4 x)),
        (fun x hx => (List.mem_cons.mp hx).elim (· ▸ a5) (b5 x)),
        (fun σ ρ => by simp [List.map_cons, List.sum_cons, a6 σ ρ, b6 σ ρ]),
        by simp [List.flatMap_cons, a7, b7],
        fun hall x hx => (List.mem_cons.mp hx).elim (· ▸ a8 (hall _ (.head _)))
          (b8 (fun y hy => hall y (.tail _ hy)) x)⟩
end

mutual
  theorem refreshCopyValRange_boxDerefPtrPlaces_eq {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
      {s₀ s₁ : SymId} {v v' : SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (h : RefreshCopyValRange krate ctx Ω s₀ s₁ v v' newSyms upd) :
      boxDerefPtrPlacesInVal v' = boxDerefPtrPlacesInVal v := by
    match h with
    | .leafPlain _ _ => rfl
    | .sym _ _ => rw [boxDerefPtrPlacesInVal.eq_def, boxDerefPtrPlacesInVal.eq_def]
    | .tuple hl =>
      simpa [boxDerefPtrPlacesInVal, collectInVal_tuple] using
        refreshCopyValListRange_boxDerefPtrPlaces_eq hl
    | .variant hl =>
      simpa [boxDerefPtrPlacesInVal, collectInVal_variant] using
        refreshCopyValListRange_boxDerefPtrPlaces_eq hl
    | .array hl =>
      simpa [boxDerefPtrPlacesInVal, collectInVal_array] using
        refreshCopyValListRange_boxDerefPtrPlaces_eq hl

  theorem refreshCopyValListRange_boxDerefPtrPlaces_eq {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
      {s₀ s₁ : SymId} {vs vs' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (h : RefreshCopyValListRange krate ctx Ω s₀ s₁ vs vs' newSyms upd) :
      vs'.flatMap boxDerefPtrPlacesInVal = vs.flatMap boxDerefPtrPlacesInVal := by
    match h with
    | .nil _ => rfl
    | .cons hhd htl =>
      simp [List.flatMap_cons, refreshCopyValRange_boxDerefPtrPlaces_eq hhd,
        refreshCopyValListRange_boxDerefPtrPlaces_eq htl]
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem symValCtx_plug_containsSym (C : SymValCtx) (v : SymVal) (σ : SymId)
    (hv : v.containsSym σ = true) : (C.plug v).containsSym σ = true := by
  induction C with
  | hole => exact hv
  | box C' ih => simpa [SymValCtx.plug, SymVal.containsSym] using ih
  | borrowMut _ C' ih | loanShr _ C' ih => simpa [SymValCtx.plug, SymVal.containsSym] using ih
  | tuple pre C' post ih | variant _ _ _ pre C' post ih
  | array _ pre C' post ih | slice _ pre C' post ih =>
    simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach,
      _root_.true_and, Subtype.exists, List.mem_append, List.mem_cons]
    exact ⟨C'.plug v, Or.inr (Or.inl rfl), ih⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem symValCtx_plug_bot_contains_sub (C : SymValCtx) (v_old : SymVal) (τ : SymTy) :
    (∀ σ, (C.plug (.bot τ)).containsSym σ = true → (C.plug v_old).containsSym σ = true) ∧
    (∀ ℓ, (C.plug (.bot τ)).containsLoan ℓ = true → (C.plug v_old).containsLoan ℓ = true) := by
  induction C with
  | hole =>
    exact ⟨(fun _ h => by simp [SymValCtx.plug, SymVal.containsSym] at h),
           (fun _ h => by simp [SymValCtx.plug, SymVal.containsLoan] at h)⟩
  | box C' ih =>
    exact ⟨fun σ h => by simpa [SymValCtx.plug, SymVal.containsSym] using ih.1 σ (by simpa [SymValCtx.plug, SymVal.containsSym] using h),
           fun ℓ h => by simpa [SymValCtx.plug, SymVal.containsLoan] using ih.2 ℓ (by simpa [SymValCtx.plug, SymVal.containsLoan] using h)⟩
  | borrowMut ℓ₀ C' ih | loanShr ℓ₀ C' ih =>
    refine ⟨fun σ h => by simpa [SymValCtx.plug, SymVal.containsSym] using ih.1 σ (by simpa [SymValCtx.plug, SymVal.containsSym] using h), fun ℓ h => ?_⟩
    simp only [SymValCtx.plug, SymVal.containsLoan, Bool.or_eq_true] at h ⊢
    exact h.imp id (ih.2 ℓ)
  | tuple pre C' post ih | variant _ _ _ pre C' post ih
  | array _ pre C' post ih | slice _ pre C' post ih =>
    refine ⟨fun σ h => ?_, fun ℓ h => ?_⟩
    · simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach,
        _root_.true_and, Subtype.exists, List.mem_append, List.mem_cons] at h ⊢
      rcases h with ⟨f, hpre | rfl | hpost, hf⟩
      · exact ⟨f, Or.inl hpre, hf⟩
      · exact ⟨C'.plug v_old, Or.inr (Or.inl rfl), ih.1 σ hf⟩
      · exact ⟨f, Or.inr (Or.inr hpost), hf⟩
    · simp only [SymValCtx.plug, SymVal.containsLoan, List.any_eq_true, List.mem_attach,
        _root_.true_and, Subtype.exists, List.mem_append, List.mem_cons] at h ⊢
      rcases h with ⟨f, hpre | rfl | hpost, hf⟩
      · exact ⟨f, Or.inl hpre, hf⟩
      · exact ⟨C'.plug v_old, Or.inr (Or.inl rfl), ih.2 ℓ hf⟩
      · exact ⟨f, Or.inr (Or.inr hpost), hf⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem localHole_write_bot_allSyms_allLoans_sub
    {Ω Ω' : SymState} {x : LocalId} {C : SymValCtx} {τ : SymTy}
    (hw : (SymHole.localHole x C).write? Ω (.bot τ) = some Ω') (vs : List SymVal) :
    (∀ σ ∈ (pushPendingAnons Ω' vs).allSyms, σ ∈ (pushPendingAnons Ω vs).allSyms) ∧
    (∀ ℓ ∈ (pushPendingAnons Ω' vs).allLoans, ℓ ∈ (pushPendingAnons Ω vs).allLoans) := by
  obtain ⟨_, _, _, hw_p⟩ := localHole_write?_comm_pushPendingAnons hw vs
  simp only [SymHole.write?] at hw_p
  cases hx : (pushPendingAnons Ω vs).getLocal? x <;> simp [hx] at hw_p
  rename_i s; cases s <;> simp at hw_p
  rename_i root
  rcases hw_p with ⟨hex_some, hw_eq⟩
  obtain ⟨v_old, hex⟩ := Option.isSome_iff_exists.mp hex_some
  have hroot : root = C.plug v_old := SymValCtx.extract?_eq_some_iff.mp hex
  subst hroot
  have hΩp' : pushPendingAnons Ω' vs = (pushPendingAnons Ω vs).setLocal x (.live (C.plug (.bot τ))) := hw_eq.symm
  have hsub_c := symValCtx_plug_bot_contains_sub C v_old τ
  refine ⟨fun σ hσ => ?_, fun ℓ hℓ => ?_⟩
  · rw [mem_allSyms_iff_containsSym] at hσ ⊢
    rw [hΩp'] at hσ
    rcases hσ with ⟨y, w, hy, hw_s⟩ | ⟨u, w, hu, hw_s⟩ | ⟨A, hA, hA_s⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
        subst hy; exact Or.inl ⟨y, C.plug v_old, hx, hsub_c.1 σ hw_s⟩
      · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy
        exact Or.inl ⟨y, w, hy, hw_s⟩
    · exact Or.inr (Or.inl ⟨u, w, hu, hw_s⟩)
    · exact Or.inr (Or.inr ⟨A, hA, hA_s⟩)
  · rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rw [hΩp'] at hℓ
    rcases hℓ with ⟨y, w, hy, hw_l⟩ | ⟨u, w, hu, hw_l⟩ | hst | ⟨A, hA, hA_l⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
        subst hy; exact Or.inl ⟨y, C.plug v_old, hx, hsub_c.2 ℓ hw_l⟩
      · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy
        exact Or.inl ⟨y, w, hy, hw_l⟩
    · exact Or.inr (Or.inl ⟨u, w, hu, hw_l⟩)
    · exact Or.inr (Or.inr (Or.inl hst))
    · exact Or.inr (Or.inr (Or.inr ⟨A, hA, hA_l⟩))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem evalPlaceAndOpAtRange_allSyms_allLoans_sub
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} (vs : List SymVal) :
    ∀ n : Nat,
      (∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {pl sp it_pl},
        EvalPlaceExprAtRange krate ctx sglobSig opaqueAdts n s₀ s₁ Ω pl sp Ω' it_pl →
        (∀ σ ∈ (pushPendingAnons Ω' vs).allSyms, σ ∈ (pushPendingAnons Ω vs).allSyms) ∧
        (∀ ℓ ∈ (pushPendingAnons Ω' vs).allLoans, ℓ ∈ (pushPendingAnons Ω vs).allLoans)) ∧
      (∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {op v τ it_op},
        EvalOperandAtRange krate opaqueAdts ctx sglobSig n s₀ s₁ Ω op v τ Ω' it_op →
        (∀ σ ∈ (pushPendingAnons Ω' vs).allSyms, σ ∈ (pushPendingAnons Ω vs).allSyms) ∧
        (∀ ℓ ∈ (pushPendingAnons Ω' vs).allLoans, ℓ ∈ (pushPendingAnons Ω vs).allLoans))
  | 0 =>
    ⟨(fun h => False.elim h), fun hop => by
      cases hop <;> first | exact False.elim ‹False› | exact ⟨fun _ h => h, fun _ h => h⟩⟩
  | n + 1 =>
    have ih := @evalPlaceAndOpAtRange_allSyms_allLoans_sub opaqueAdts ctx sglobSig vs n
    have hpl : ∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {pl sp it_pl},
        EvalPlaceExprAtRange krate ctx sglobSig opaqueAdts (n + 1) s₀ s₁ Ω pl sp Ω' it_pl →
        (∀ σ ∈ (pushPendingAnons Ω' vs).allSyms, σ ∈ (pushPendingAnons Ω vs).allSyms) ∧
        (∀ ℓ ∈ (pushPendingAnons Ω' vs).allLoans, ℓ ∈ (pushPendingAnons Ω vs).allLoans) := by
      intro s₀ s₁ Ω Ω' pl sp it_pl hp
      induction hp with
      | «local» | global => exact ⟨fun _ h => h, fun _ h => h⟩
      | deref _ _ _ _ _ ihp | field _ _ _ _ _ _ _ ihp | ptrMetadata _ _ _ _ _ ihp => exact ihp
      | index _ hidx _ ihp =>
        have h2 := ih.2 hidx
        exact ⟨fun σ h => ihp.1 σ (h2.1 σ h), fun ℓ h => ihp.2 ℓ (h2.2 ℓ h)⟩
      | subslice _ hfr hto _ _ ihp =>
        have h2 := ih.2 hfr; have h3 := ih.2 hto
        exact ⟨fun σ h => ihp.1 σ (h2.1 σ (h3.1 σ h)), fun ℓ h => ihp.2 ℓ (h2.2 ℓ (h3.2 ℓ h))⟩
    ⟨hpl, fun hop => by
      cases hop with
      | copy _ hexpr | copyStatic hexpr | copyDynStatic hexpr => exact hpl hexpr
      | move _ hexpr _ hres _ _ _ _ _ _ _ _ _ hwrite _ =>
        have h1 := hpl hexpr
        obtain ⟨_, _, rfl⟩ := epo_hole_isLocal_of_resolve hres
        have h2 := localHole_write_bot_allSyms_allLoans_sub hwrite vs
        exact ⟨fun σ h => h1.1 σ (h2.1 σ h), fun ℓ h => h1.2 ℓ (h2.2 ℓ h)⟩
      | _ => exact ⟨fun _ h => h, fun _ h => h⟩⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem pushPendingAnons_allSyms_allLoans_sub_base (Ω₀ : SymState) (ws : List SymVal) :
    (∀ σ ∈ Ω₀.allSyms, σ ∈ (pushPendingAnons Ω₀ ws).allSyms) ∧
    (∀ ℓ ∈ Ω₀.allLoans, ℓ ∈ (pushPendingAnons Ω₀ ws).allLoans) := by
  refine ⟨fun σ hσ => ?_, fun ℓ hℓ => ?_⟩
  · rw [mem_allSyms_iff_containsSym] at hσ ⊢
    rcases hσ with ⟨x, w, hx, hw⟩ | ⟨u, w, hu, hw⟩ | ⟨A, hA, hAs⟩
    · exact Or.inl ⟨x, w, by rwa [pushPendingAnons_getLocal?], hw⟩
    · obtain ⟨u', hu'⟩ := (pushPendingAnons_exists_anon_iff Ω₀ ws w).mpr (Or.inl ⟨u, hu⟩)
      exact Or.inr (Or.inl ⟨u', w, hu', hw⟩)
    · exact Or.inr (Or.inr ⟨A, by rwa [pushPendingAnons_abs], hAs⟩)
  · rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with ⟨x, w, hx, hw⟩ | ⟨u, w, hu, hw⟩ | hst | ⟨A, hA, hAl⟩
    · exact Or.inl ⟨x, w, by rwa [pushPendingAnons_getLocal?], hw⟩
    · obtain ⟨u', hu'⟩ := (pushPendingAnons_exists_anon_iff Ω₀ ws w).mpr (Or.inl ⟨u, hu⟩)
      exact Or.inr (Or.inl ⟨u', w, hu', hw⟩)
    · exact Or.inr (Or.inr (Or.inl (by rwa [pushPendingAnons_getStaticLoan?])))
    · exact Or.inr (Or.inr (Or.inr ⟨A, by rwa [pushPendingAnons_abs], hAl⟩))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem freshSym_base_le_of_pushed {Ω : SymState} {vs : List SymVal} {s : SymId}
    (hs : (pushPendingAnons Ω vs).freshSym ≤ s) : Ω.freshSym ≤ s := by
  refine freshSym_le_of_all_lt (Nat.le_trans (freshSym_pos _) hs) fun σ hσ => ?_
  have hσ_p := (pushPendingAnons_allSyms_allLoans_sub_base Ω vs).1 σ hσ
  exact Nat.lt_of_lt_of_le ((pushPendingAnons Ω vs).freshSym_gt_allSyms σ hσ_p) hs

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem evalPlaceExprRange_freshSym_le
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {vs : List SymVal}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hs₀ : (pushPendingAnons Ω vs).freshSym ≤ s₀)
    (hp : EvalPlaceExprRange krate opaqueAdts ctx sglobSig s₀ s₁ Ω pl sp Ω' it_pl) :
    (pushPendingAnons Ω' vs).freshSym ≤ s₁ := by
  let ⟨n, hn⟩ := hp
  have hsub := (evalPlaceAndOpAtRange_allSyms_allLoans_sub vs n).1 hn
  have hle := hp.le
  refine freshSym_le_of_all_lt (Nat.le_trans (freshSym_pos _) (Nat.le_trans hs₀ hle)) (fun σ hσ => ?_)
  exact Nat.lt_of_lt_of_le ((pushPendingAnons Ω vs).freshSym_gt_allSyms σ (hsub.1 σ hσ)) (Nat.le_trans hs₀ hle)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem epo_localHole_read?_mem_allSyms
    {Ω_pl : SymState} {x : LocalId} {C : SymValCtx} {v : SymVal} {σ : SymId}
    (hread : (SymHole.localHole x C).read? Ω_pl = some v)
    (hvc : v.containsSym σ = true) (vs : List SymVal) :
    σ ∈ (pushPendingAnons Ω_pl vs).allSyms := by
  simp only [SymHole.read?] at hread
  cases hx : Ω_pl.getLocal? x <;> simp [hx] at hread
  rename_i slot; cases slot <;> simp at hread
  rename_i root
  have hroot := SymValCtx.extract?_eq_some_iff.mp hread
  subst hroot
  rw [mem_allSyms_iff_containsSym]
  exact Or.inl ⟨x, C.plug v, by rwa [pushPendingAnons_getLocal?], symValCtx_plug_containsSym C v σ hvc⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem evalOperandRange_freshSym_le
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {vs : List SymVal}
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {op : MiniRust.LLBC.Reg.Operand} {v : SymVal} {τ : SymTy}
    {it_op : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (hs₀ : (pushPendingAnons Ω vs).freshSym ≤ s₀)
    (hop : EvalOperandRange krate opaqueAdts ctx sglobSig s₀ s₁ Ω op v τ Ω' it_op) :
    (pushPendingAnons Ω' (vs ++ [v])).freshSym ≤ s₁ := by
  let ⟨n, hn⟩ := hop
  have hsub := (evalPlaceAndOpAtRange_allSyms_allLoans_sub vs n).2 hn
  have hle := hop.le
  have hv_lt : ∀ σ, v.containsSym σ = true → σ < s₁ := by
    intro σ hvc
    have hmem_v : σ ∈ symsInVal v := (mem_symsInVal_iff σ v).mpr hvc
    cases hn with
    | copy _ _ _ _ _ _ _ _ _ _ href _ =>
      obtain ⟨hsy, _, hb, _⟩ := refreshCopyValRange_props href
      rw [hsy] at hmem_v; exact (hb σ hmem_v).2.2
    | copyStatic _ _ _ _ _ _ _ _ hb | copyDynStatic _ _ _ _ _ _ _ _ hb =>
      rw [symsInVal_sym, List.mem_singleton] at hmem_v; subst hmem_v; exact hb.2
    | move _ hexpr _ hres _ _ hread _ _ _ _ _ _ _ _ =>
      obtain ⟨x, C, rfl⟩ := epo_hole_isLocal_of_resolve hres
      have hσ_pl := epo_localHole_read?_mem_allSyms hread hvc vs
      have hσ₀ : σ ∈ (pushPendingAnons Ω vs).allSyms :=
        (evalPlaceAndOpAtRange_allSyms_allLoans_sub vs n).1 hexpr |>.1 σ hσ_pl
      exact Nat.lt_of_lt_of_le ((pushPendingAnons Ω vs).freshSym_gt_allSyms σ hσ₀) (Nat.le_trans hs₀ hle)
    | constBool | constUInt | constSInt | constChar | constFn | constRefGlobal | constStr =>
      rw [symsInVal_leaf _ trivial] at hmem_v; cases hmem_v
    | constUnit =>
      simp [symsInVal, collectInVal_tuple] at hmem_v
  refine freshSym_le_of_all_lt (Nat.le_trans (freshSym_pos _) (Nat.le_trans hs₀ hle)) (fun σ hσ => ?_)
  rw [mem_allSyms_iff_containsSym] at hσ
  have h_old : σ ∈ (pushPendingAnons Ω' vs).allSyms → σ < s₁ := fun h1 =>
    Nat.lt_of_lt_of_le ((pushPendingAnons Ω vs).freshSym_gt_allSyms σ (hsub.1 σ h1)) (Nat.le_trans hs₀ hle)
  rcases hσ with ⟨x, w, hx, hwc⟩ | ⟨u, w, hu, hwc⟩ | ⟨A, hA, hAc⟩
  · rw [pushPendingAnons_getLocal?] at hx
    exact h_old ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inl ⟨x, w, by rwa [pushPendingAnons_getLocal?], hwc⟩))
  · rcases (pushPendingAnons_exists_anon_iff Ω' (vs ++ [v]) w).mp ⟨u, hu⟩ with ⟨u₀, hu₀⟩ | hmem_wv
    · obtain ⟨u₁, hu₁⟩ := (pushPendingAnons_exists_anon_iff Ω' vs w).mpr (Or.inl ⟨u₀, hu₀⟩)
      exact h_old ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inr (Or.inl ⟨u₁, w, hu₁, hwc⟩)))
    · rcases List.mem_append.mp hmem_wv with hw_vs | hw_v
      · obtain ⟨u₁, hu₁⟩ := (pushPendingAnons_exists_anon_iff Ω' vs w).mpr (Or.inr hw_vs)
        exact h_old ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inr (Or.inl ⟨u₁, w, hu₁, hwc⟩)))
      · simp only [List.mem_singleton] at hw_v; subst hw_v; exact hv_lt σ hwc
  · rw [pushPendingAnons_abs] at hA
    exact h_old ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inr (Or.inr ⟨A, by rwa [pushPendingAnons_abs], hAc⟩)))

/-! ### 2.3 Fuel-Indexed Mutual `EvalPlaceExprAtRange` / `usize` `EvalOperandAtRange` ITree Stepping -/

private theorem epo_evalOperandAtRange_noPush_freshSym_le
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {vs : List SymVal}
    {n : Nat} {s_b s_f : SymId} {Ω₁ Ω₂ : SymState}
    {op : MiniRust.LLBC.Reg.Operand} {v : SymVal} {τ : SymTy}
    {it_op : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (hs_b : (pushPendingAnons Ω₁ vs).freshSym ≤ s_b)
    (hfrom : EvalOperandAtRange krate opaqueAdts ctx sglobSig n s_b s_f Ω₁ op v τ Ω₂ it_op) :
    (pushPendingAnons Ω₂ vs).freshSym ≤ s_f := by
  have hle_bf := EvalOperandAtRange_le hfrom
  have hsub := (evalPlaceAndOpAtRange_allSyms_allLoans_sub vs n).2 hfrom
  refine freshSym_le_of_all_lt (Nat.le_trans (freshSym_pos _) (Nat.le_trans hs_b hle_bf)) fun σ hσ => ?_
  exact Nat.lt_of_lt_of_le ((pushPendingAnons Ω₁ vs).freshSym_gt_allSyms σ (hsub.1 σ hσ))
    (Nat.le_trans hs_b hle_bf)

private theorem epo_evalOperandAtRange_preserves_pendingSlotIds
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {n : Nat} {s_b s_f : SymId} {Ω₁ Ω₂ : SymState}
    {op : MiniRust.LLBC.Reg.Operand} {v : SymVal} {τ : SymTy}
    {it_op : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (hfrom : EvalOperandAtRange krate opaqueAdts ctx sglobSig n s_b s_f Ω₁ op v τ Ω₂ it_op)
    (vs : List SymVal) :
    pendingSlotIds Ω₂ vs = pendingSlotIds Ω₁ vs := by
  cases n with
  | zero =>
    cases hfrom with
    | copy _ hexpr | copyStatic hexpr | copyDynStatic hexpr | move _ hexpr => exact False.elim hexpr
    | _ => rfl
  | succ m =>
    cases hfrom with
    | copy _ hexpr | copyStatic hexpr | copyDynStatic hexpr =>
      exact (evalPlaceExprRange_preserves_anons ⟨m + 1, hexpr⟩).2.2 vs
    | move _ hexpr _ hres _ _ _ _ _ _ _ _ _ hwrite _ =>
      have h1 := (evalPlaceExprRange_preserves_anons ⟨m + 1, hexpr⟩).2.2 vs
      obtain ⟨_, _, rfl⟩ := epo_hole_isLocal_of_resolve hres
      exact (localHole_write?_comm_pushPendingAnons hwrite vs).2.2.1.trans h1
    | _ => rfl

theorem evalPlaceAndUsizeAtRange_body_itree_lupd
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {γt : LLBCThreadId} {γf : GName} {F_upd : CoPset}
    {TermPost : TerminationInfo → IProp GF}
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    {extHook : CharonExtPinHook T GF sc} (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (pendingVs : List SymVal) :
    ∀ n : Nat,
      (∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx}
        (wit : CharonStateWit sc γt (pushPendingAnons Ω pendingVs) env_exec)
        {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
        {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
        (_hp : EvalPlaceExprAtRange krate sc.ctx sc.sglobSig sc.opaqueAdts n s₀ s₁ Ω pl sp Ω' it_pl)
        (_hs₀ : (pushPendingAnons Ω pendingVs).freshSym ≤ s₀)
        (Ψ : SymExecEnv sc.ctx → IProp GF),
        CharonStateInterpBodyPending sc γt γf fr Ω pendingVs env_exec wit extHook -∗
        wpWith (sc.MSpecs γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
        LUpd1 ctx.κ γt γf ⊤ F_upd
          (iprop(∃ (env' : SymExecEnv sc.ctx)
            (wit' : CharonStateWit sc γt (pushPendingAnons Ω' pendingVs) env'),
            ⌜SymEnvValsAgreeOn (pushPendingAnons Ω' pendingVs) env_exec env' ∧
              PendingWitPreserves pendingVs wit wit'⌝ ∗
            Ψ env' ∗
            CharonStateInterpBodyPending sc γt γf fr Ω' pendingVs env' wit' extHook))) ∧
      (∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx}
        (wit : CharonStateWit sc γt (pushPendingAnons Ω pendingVs) env_exec)
        {op : MiniRust.LLBC.Reg.Operand} {v : SymVal} {τ : SymTy}
        {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ)}
        (_hop : EvalOperandAtRange krate sc.opaqueAdts sc.ctx sc.sglobSig n s₀ s₁ Ω op v τ Ω' it_op)
        (_hτ : τ = .scalar (.Integer (.Unsigned .Usize)))
        (_hs₀ : (pushPendingAnons Ω pendingVs).freshSym ≤ s₀)
        (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF),
        CharonStateInterpBodyPending sc γt γf fr Ω pendingVs env_exec wit extHook -∗
        wpWith (sc.MSpecs γt) ⊤ TermPost (it_op env_exec) Ψ -∗
        LUpd1 ctx.κ γt γf ⊤ F_upd
          (iprop(∃ (env' : SymExecEnv sc.ctx) (a_out : sc.ctx.carrier τ)
            (wit' : CharonStateWit sc γt (pushPendingAnons Ω' pendingVs) env'),
            ⌜SymEnvValsAgreeOn (pushPendingAnons Ω' pendingVs) env_exec env' ∧
              PendingWitPreserves pendingVs wit wit'⌝ ∗
            Ψ (env', a_out) ∗
            CharonStateInterpBodyPending sc γt γf fr Ω' pendingVs env' wit' extHook))) := by
  intro n; induction n with
  | zero =>
    refine ⟨(by intro _ _ _ _ _ _ _ _ _ hp; exact False.elim hp), ?_⟩
    intro s₀ s₁ Ω Ω' env_exec wit op v τ it_op hop hτ _hs₀ Ψ
    cases hop with
    | copy _ hexpr | copyStatic hexpr | copyDynStatic hexpr | move _ hexpr => exact False.elim hexpr
    | constBool | constChar | constFn | constUnit | constRefGlobal | constStr | constSInt => cases hτ
    | constUInt _ uty m ty u hu =>
      iintro Hbody Hwp
      rw [wpWith_pure]
      iapply (LUpd_fupd ctx.κ γt γf ⊤ ⊤ F_upd)
      imod Hwp with Hψ; imodintro
      iexists env_exec, (cast (sc.ctx.carrier_uint uty).symm u), wit
      isplitr; · ipureintro; exact ⟨SymEnvValsAgreeOn_refl _ _, PendingWitPreserves_refl _ _⟩
      iframe Hψ Hbody
  | succ n ih =>
    have hpl : ∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} {env_exec : SymExecEnv sc.ctx}
        (wit : CharonStateWit sc γt (pushPendingAnons Ω pendingVs) env_exec)
        {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
        {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
        (hp : EvalPlaceExprAtRange krate sc.ctx sc.sglobSig sc.opaqueAdts (n + 1) s₀ s₁ Ω pl sp Ω' it_pl)
        (hs₀ : (pushPendingAnons Ω pendingVs).freshSym ≤ s₀)
        (Ψ : SymExecEnv sc.ctx → IProp GF),
        CharonStateInterpBodyPending sc γt γf fr Ω pendingVs env_exec wit extHook -∗
        wpWith (sc.MSpecs γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
        LUpd1 ctx.κ γt γf ⊤ F_upd
          (iprop(∃ (env' : SymExecEnv sc.ctx)
            (wit' : CharonStateWit sc γt (pushPendingAnons Ω' pendingVs) env'),
            ⌜SymEnvValsAgreeOn (pushPendingAnons Ω' pendingVs) env_exec env' ∧
              PendingWitPreserves pendingVs wit wit'⌝ ∗
            Ψ env' ∗
            CharonStateInterpBodyPending sc γt γf fr Ω' pendingVs env' wit' extHook)) := by
      intro s₀ s₁ Ω Ω' env_exec wit pl sp it_pl hp hs₀ Ψ
      induction hp generalizing env_exec Ψ with
      | «local» | global =>
        iintro Hbody Hwp
        rw [wpWith_pure]
        iapply (LUpd_fupd ctx.κ γt γf ⊤ ⊤ F_upd)
        imod Hwp with Hψ; imodintro
        iexists env_exec, wit
        isplitr; · ipureintro; exact ⟨SymEnvValsAgreeOn_refl _ _, PendingWitPreserves_refl _ _⟩
        iframe Hψ Hbody
      | deref _ _ _ _ hbase ihp | field _ _ _ _ _ _ hbase ihp | ptrMetadata _ _ _ _ hbase ihp =>
        exact ihp wit hs₀ Ψ
      | index hbase hidx _hnat ihp =>
        rename_i it_idx
        have hs_b := evalPlaceExprRange_freshSym_le hs₀ ⟨n + 1, hbase⟩
        have ⟨_, _, hids₁₀⟩ := evalPlaceExprRange_preserves_anons ⟨n + 1, hbase⟩
        have hsub₁₂ := (evalPlaceAndOpAtRange_allSyms_allLoans_sub pendingVs n).2 hidx
        iintro Hbody Hwp
        ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
        ihave H1 := ihp wit hs₀
          (fun env₁ => wpWith (sc.MSpecs γt) ⊤ TermPost (do let (env₂, _) ← it_idx env₁; pure env₂) Ψ) $$ Hbody Hwp
        iapply (LUpd_bind ctx.κ γt γf) $$ H1
        iintro ⟨%env₁, %wit₁, %⟨hagr₀₁, hpres₀₁⟩, Hwp₁, Hbody₁⟩
        ihave Hwp₁ := wpWith_bind_inv _ _ _ $$ Hwp₁
        ihave H2 := ih.2 wit₁ hidx rfl hs_b
          (fun (env₂, _) => wpWith (sc.MSpecs γt) ⊤ TermPost (pure env₂) Ψ) $$ Hbody₁ Hwp₁
        iapply (LUpd_bind ctx.κ γt γf) $$ H2
        iintro ⟨%env₂, %_, %wit₂, %⟨hagr₁₂, hpres₁₂⟩, Hwp₂, Hbody₂⟩
        dsimp only
        rw [wpWith_pure]
        iapply (LUpd_fupd ctx.κ γt γf ⊤ ⊤ F_upd)
        imod Hwp₂ with Hψ; imodintro
        iexists env₂, wit₂
        isplitr
        · ipureintro
          exact ⟨SymEnvValsAgreeOn_trans_sub hagr₀₁ hagr₁₂ hsub₁₂.1 hsub₁₂.2,
            PendingWitPreserves_trans (hids₁₀ pendingVs) hpres₀₁ hpres₁₂⟩
        iframe Hψ Hbody₂
      | subslice hbase hfrom hto _hf _ht ihp =>
        rename_i it_from it_to
        have hs_b := evalPlaceExprRange_freshSym_le hs₀ ⟨n + 1, hbase⟩
        have hsub₁₂ := (evalPlaceAndOpAtRange_allSyms_allLoans_sub pendingVs n).2 hfrom
        have hsub₂₃ := (evalPlaceAndOpAtRange_allSyms_allLoans_sub pendingVs n).2 hto
        have hs_f := epo_evalOperandAtRange_noPush_freshSym_le hs_b hfrom
        have ⟨_, _, hids₁₀⟩ := evalPlaceExprRange_preserves_anons ⟨n + 1, hbase⟩
        have hids₂₁ := epo_evalOperandAtRange_preserves_pendingSlotIds hfrom pendingVs
        iintro Hbody Hwp
        ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
        ihave H1 := ihp wit hs₀
          (fun env₁ => wpWith (sc.MSpecs γt) ⊤ TermPost
            (do let (env₂, _) ← it_from env₁; let (env₃, _) ← it_to env₂; pure env₃) Ψ) $$ Hbody Hwp
        iapply (LUpd_bind ctx.κ γt γf) $$ H1
        iintro ⟨%env₁, %wit₁, %⟨hagr₀₁, hpres₀₁⟩, Hwp₁, Hbody₁⟩
        ihave Hwp₁ := wpWith_bind_inv _ _ _ $$ Hwp₁
        ihave H2 := ih.2 wit₁ hfrom rfl hs_b
          (fun (env₂, _) => wpWith (sc.MSpecs γt) ⊤ TermPost (do let (env₃, _) ← it_to env₂; pure env₃) Ψ) $$ Hbody₁ Hwp₁
        iapply (LUpd_bind ctx.κ γt γf) $$ H2
        iintro ⟨%env₂, %_, %wit₂, %⟨hagr₁₂, hpres₁₂⟩, Hwp₂, Hbody₂⟩
        dsimp only
        ihave Hwp₂ := wpWith_bind_inv _ _ _ $$ Hwp₂
        ihave H3 := ih.2 wit₂ hto rfl hs_f _ $$ Hbody₂ Hwp₂
        iapply (LUpd_bind ctx.κ γt γf) $$ H3
        iintro ⟨%env₃, %_, %wit₃, %⟨hagr₂₃, hpres₂₃⟩, Hwp₃, Hbody₃⟩
        dsimp only
        rw [wpWith_pure]
        iapply (LUpd_fupd ctx.κ γt γf ⊤ ⊤ F_upd)
        imod Hwp₃ with Hψ; imodintro
        iexists env₃, wit₃
        isplitr
        · ipureintro
          have hagr₀₂ := SymEnvValsAgreeOn_trans_sub hagr₀₁ hagr₁₂ hsub₁₂.1 hsub₁₂.2
          have hpres₀₂ := PendingWitPreserves_trans (hids₁₀ pendingVs) hpres₀₁ hpres₁₂
          exact ⟨SymEnvValsAgreeOn_trans_sub hagr₀₂ hagr₂₃ hsub₂₃.1 hsub₂₃.2,
            PendingWitPreserves_trans (hids₂₁.trans (hids₁₀ pendingVs)) hpres₀₂ hpres₂₃⟩
        iframe Hψ Hbody₃
    refine ⟨hpl, ?_⟩
    intro s₀ s₁ Ω Ω' env_exec wit op v τ it_op hop hτ hs₀ Ψ
    cases hop with
    | copy valOf hexpr _b _r _rd _tp _nl _nm _nb _ct href _hv =>
      rename_i upd
      have hs_pl := evalPlaceExprRange_freshSym_le hs₀ ⟨n + 1, hexpr⟩
      have ⟨_, _, hids_pl⟩ := evalPlaceExprRange_preserves_anons ⟨n + 1, hexpr⟩
      have href_ex : RefreshCopyVal krate sc.ctx _ _ v _ upd :=
        ⟨_, _, freshSym_base_le_of_pushed hs_pl, href⟩
      have hdisj_c : ∀ σ ∈ symsInVal v, ∀ w ∈ pendingVs, w.containsSym σ = false := by
        obtain ⟨hsy, _, hb, _⟩ := refreshCopyValRange_props href
        intro σ hσ; rw [hsy] at hσ
        exact disj_pending_of_freshSym_le (Nat.le_trans hs_pl (hb σ hσ).2.1)
      iintro Hbody Hwp
      ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
      ihave H1 := hpl wit hexpr hs₀ _ $$ Hbody Hwp
      iapply (LUpd_bind ctx.κ γt γf) $$ H1
      iintro ⟨%env₁, %wit₁, %⟨hagr₀₁, hpres₀₁⟩, Hwp₁, Hbody₁⟩
      cases hvo : valOf env₁ with
      | none =>
        dsimp only
        iapply (epo_lupd_ub_elim (sc.MSpecs γt) hNoUb "missing sym val" Ψ); iexact Hwp₁
      | some a_out =>
        dsimp only; rw [wpWith_pure]
        icases hwf.withVals_refreshCopy_keepAnons_p2 γt γf fr _ pendingVs env₁ wit₁ extHook
          href_ex hdisj_c $$ Hbody₁ with ⟨%wit₂, %⟨hpres₁₂, hagr₁₂⟩, Hbody₂⟩
        iapply (LUpd_fupd ctx.κ γt γf ⊤ ⊤ F_upd)
        imod Hwp₁ with Hψ; imodintro
        iexists (env₁.withVals upd), a_out, wit₂
        isplitr
        · ipureintro
          exact ⟨SymEnvValsAgreeOn_trans_sub hagr₀₁ hagr₁₂ (fun _ h => h) (fun _ h => h),
            PendingWitPreserves_trans (hids_pl pendingVs) hpres₀₁ hpres₁₂⟩
        iframe Hψ Hbody₂
    | copyStatic hexpr _b _r _ht _sg _tp _ct _fr hb =>
      rename_i entry σ_new
      have hs_pl := evalPlaceExprRange_freshSym_le hs₀ ⟨n + 1, hexpr⟩
      have ⟨_, _, hids_pl⟩ := evalPlaceExprRange_preserves_anons ⟨n + 1, hexpr⟩
      have hfr_p := symFresh_of_freshSym_le (Nat.le_trans hs_pl hb.1)
      iintro Hbody Hwp
      ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
      ihave H1 := hpl wit hexpr hs₀
        (fun env₁ => wpWith (sc.MSpecs γt) ⊤ TermPost
          (pure (env₁.insertVal σ_new entry.symTy entry.layer1, entry.layer1)) Ψ) $$ Hbody Hwp
      iapply (LUpd_bind ctx.κ γt γf) $$ H1
      iintro ⟨%env₁, %wit₁, %⟨hagr₀₁, hpres₀₁⟩, Hwp₁, Hbody₁⟩
      rw [wpWith_pure]
      icases hwf.insertFreshSym_keepAnons_p2 γt γf fr _ pendingVs env₁ wit₁ extHook σ_new entry.symTy entry.layer1
        hfr_p $$ Hbody₁ with ⟨%wit₂, %⟨hpres₁₂, hagr₁₂⟩, Hbody₂⟩
      iapply (LUpd_fupd ctx.κ γt γf ⊤ ⊤ F_upd)
      imod Hwp₁ with Hψ; imodintro
      iexists (env₁.insertVal σ_new entry.symTy entry.layer1), entry.layer1, wit₂
      isplitr
      · ipureintro
        exact ⟨SymEnvValsAgreeOn_trans_sub hagr₀₁ hagr₁₂ (fun _ h => h) (fun _ h => h),
          PendingWitPreserves_trans (hids_pl pendingVs) hpres₀₁ hpres₁₂⟩
      iframe Hψ Hbody₂
    | copyDynStatic hexpr _b _r _st _ng _tp _ct _fr hb =>
      rename_i ℓ σ_new
      have hs_pl := evalPlaceExprRange_freshSym_le hs₀ ⟨n + 1, hexpr⟩
      have ⟨_, _, hids_pl⟩ := evalPlaceExprRange_preserves_anons ⟨n + 1, hexpr⟩
      have hfr_p := symFresh_of_freshSym_le (Nat.le_trans hs_pl hb.1)
      iintro Hbody Hwp
      ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
      ihave H1 := hpl wit hexpr hs₀ _ $$ Hbody Hwp
      iapply (LUpd_bind ctx.κ γt γf) $$ H1
      iintro ⟨%env₁, %wit₁, %⟨hagr₀₁, hpres₀₁⟩, Hwp₁, Hbody₁⟩
      cases hst : env₁.vals.stat ℓ τ with
      | none =>
        dsimp only
        iapply (epo_lupd_ub_elim (sc.MSpecs γt) hNoUb "missing dynStatic loan val" Ψ); iexact Hwp₁
      | some a_out =>
        dsimp only; rw [wpWith_pure]
        icases hwf.insertFreshSym_keepAnons_p2 γt γf fr _ pendingVs env₁ wit₁ extHook σ_new τ a_out
          hfr_p $$ Hbody₁ with ⟨%wit₂, %⟨hpres₁₂, hagr₁₂⟩, Hbody₂⟩
        iapply (LUpd_fupd ctx.κ γt γf ⊤ ⊤ F_upd)
        imod Hwp₁ with Hψ; imodintro
        iexists (env₁.insertVal σ_new τ a_out), a_out, wit₂
        isplitr
        · ipureintro
          exact ⟨SymEnvValsAgreeOn_trans_sub hagr₀₁ hagr₁₂ (fun _ h => h) (fun _ h => h),
            PendingWitPreserves_trans (hids_pl pendingVs) hpres₀₁ hpres₁₂⟩
        iframe Hψ Hbody₂
    | move valOf hexpr hbnd hres hbox hnotInShr hread hnoL _nb _ni _nbp hty htym hwrite _hv =>
      subst hτ
      obtain ⟨x, C, rfl⟩ := epo_hole_isLocal_of_resolve hres
      have ⟨_, _, hids_pl⟩ := evalPlaceExprRange_preserves_anons ⟨n + 1, hexpr⟩
      have hsub_m := localHole_write_bot_allSyms_allLoans_sub hwrite pendingVs
      iintro Hbody Hwp
      ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
      ihave H1 := hpl wit hexpr hs₀ _ $$ Hbody Hwp
      iapply (LUpd_bind ctx.κ γt γf) $$ H1
      iintro ⟨%env₁, %wit₁, %⟨hagr₀₁, hpres₀₁⟩, Hwp₁, Hbody₁⟩
      cases hvo : valOf env₁ with
      | none =>
        dsimp only
        iapply (epo_lupd_ub_elim (sc.MSpecs γt) hNoUb "missing sym val" Ψ); iexact Hwp₁
      | some a_out =>
        dsimp only; rw [wpWith_pure]
        have hdr_ent := hwf.moveScalarHole_drop_p2 (γf := γf) (F_upd := F_upd) fr _ _ pendingVs env₁ wit₁ extHook _ _ x C v
          (.Integer (.Unsigned .Usize)) hstab (symPlaceMatchesPlace_of_evalPlaceAtRange hexpr)
          hbnd hres hbox hnotInShr hread hnoL hty htym hwrite
        ihave Hdr := hdr_ent $$ Hbody₁
        iapply (LUpd_bind ctx.κ γt γf) $$ Hdr
        iintro ⟨%wit₂, %hpres₁₂, Hbody₂⟩
        iapply (LUpd_fupd ctx.κ γt γf ⊤ ⊤ F_upd)
        imod Hwp₁ with Hψ; imodintro
        iexists env₁, a_out, wit₂
        isplitr
        · ipureintro
          exact ⟨SymEnvValsAgreeOn_mono_state hagr₀₁ hsub_m.1 hsub_m.2,
            PendingWitPreserves_trans (hids_pl pendingVs) hpres₀₁ hpres₁₂⟩
        iframe Hψ Hbody₂
    | constBool | constChar | constFn | constUnit | constRefGlobal | constStr | constSInt => cases hτ
    | constUInt _ uty m ty u hu =>
      iintro Hbody Hwp
      rw [wpWith_pure]
      iapply (LUpd_fupd ctx.κ γt γf ⊤ ⊤ F_upd)
      imod Hwp with Hψ; imodintro
      iexists env_exec, (cast (sc.ctx.carrier_uint uty).symm u), wit
      isplitr; · ipureintro; exact ⟨SymEnvValsAgreeOn_refl _ _, PendingWitPreserves_refl _ _⟩
      iframe Hψ Hbody

/-! ### 2.4 `evalPlace_pending_itree_lupd`, `evalPlace_pending_sound`, `evalPlace_sound`, & `evalDestPre_sound` -/

/-- Step `it_pl` inside `LUpd1` across `CharonSimInvPending` over `[s₀, s₁)` (`PendingRuntimeMatch` preserved via `Ω₁.anons = Ω.anons`). -/
theorem evalPlace_pending_itree_lupd
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (pending : List (PendingEntry T))
    (fr : StackFrame (BasicMem T)) {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hs₀ : (pushPendingAnons Ω (pending.map Prod.fst)).freshSym ≤ s₀)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl)
    (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ env₁,
          ⌜SymEnvValsAgreeOn (pushPendingAnons Ω₁ (pending.map Prod.fst)) env_exec env₁ ∧
            (pushPendingAnons Ω₁ (pending.map Prod.fst)).freshSym ≤ s₁⌝ ∗
          Ψ env₁ ∗
          CharonSimInvPending sc ci TermPost extPin fr Ω₁ pending env₁ extHook)) := by
  have hs₁ := evalPlaceExprRange_freshSym_le hs₀ hexpr
  have ⟨han_eq, _, _⟩ := evalPlaceExprRange_preserves_anons hexpr
  obtain ⟨n, hn⟩ := hexpr
  unfold CharonSimInvPending CharonStateInterpPending
  iintro ⟨%hNoUb, ⟨%wit, Hbody, Hpend⟩, Hpool, Hext⟩ Hwp
  ihave H1 := (evalPlaceAndUsizeAtRange_body_itree_lupd hwf hNoUb hstab fr (pending.map Prod.fst) n).1
    wit hn hs₀ Ψ $$ Hbody Hwp
  iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hpend Hpool Hext] H1
  iintro ⟨%env₁, %wit₁, %⟨hagr, hpres⟩, Hψ, Hbody₁⟩
  iexists env₁
  isplitr; · ipureintro; exact ⟨hagr, hs₁⟩
  isplitl [Hψ]; · iexact Hψ
  isplitr; · ipureintro; exact hNoUb
  isplitr [Hpool Hext]
  · iexists wit₁
    isplitl [Hbody₁]; · iexact Hbody₁
    iapply (PendingRuntimeMatch_mono_wit ci TermPost pending han_eq.symm hpres)
    iexact Hpend
  · iframe Hpool Hext

theorem evalPlace_pending_interval_sound
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx) {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc} (hstab : CharonExtPinExprStable sc extHook)
    (pending : List (PendingEntry T)) (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {mPlace : PolyPlaceExpr} {mmPlace : PlaceExpr} (isAddrOf : Bool)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl)
    (hfresh_pl : ∀ σ, s₀ ≤ σ → σ < s₁ → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false)
    (hbnd : PlaceBoundsOk Ω₁ sp)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
    (hpi : PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv isAddrOf mPlace mmPlace)
    (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ env₁ (wit₁ : CharonStateWit sc ci.γt (pushPendingAnons Ω₁ (pending.map Prod.fst)) env₁) p_mr ty_mr,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω₁ (pending.map Prod.fst)) env_exec env₁⌝ -∗
        Ψ env₁ -∗ hwf.placeStepPin wit₁.placeValWit fr (pushPendingAnons Ω₁ (pending.map Prod.fst)) pl sp p_mr ty_mr -∗
        CharonSimInvPendingAt sc ci TermPost extPin fr Ω₁ pending env₁ wit₁ extHook -∗ Φ p_mr ty_mr) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmPlace Φ := by
  subst hth; exact hwf.placeStep_lockstep_p2 fr Ω Ω₁ pending env_exec pl sp it_pl mPlace mmPlace isAddrOf
    Φ Ψ hstab hpl_ast hexpr hfresh_pl hbnd hpl hpi

theorem evalPlace_pending_sound
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx) {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc} (hstab : CharonExtPinExprStable sc extHook)
    (pending : List (PendingEntry T)) (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {mPlace : PolyPlaceExpr} {mmPlace : PlaceExpr} (isAddrOf : Bool)
    (hs₀ : (pushPendingAnons Ω (pending.map Prod.fst)).freshSym ≤ s₀)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl)
    (hbnd : PlaceBoundsOk Ω₁ sp)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
    (hpi : PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv isAddrOf mPlace mmPlace)
    (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ env₁ p_mr ty_mr,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω₁ (pending.map Prod.fst)) env_exec env₁ ∧
          (pushPendingAnons Ω₁ (pending.map Prod.fst)).freshSym ≤ s₁⌝ -∗
        Ψ env₁ -∗ CharonSimInvPending sc ci TermPost extPin fr Ω₁ pending env₁ extHook -∗ Φ p_mr ty_mr) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmPlace Φ := by
  have hs₁ := evalPlaceExprRange_freshSym_le hs₀ hexpr
  have hfresh_pl : ∀ σ, s₀ ≤ σ → σ < s₁ → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false :=
    fun _ hle _ => disj_pending_of_freshSym_le (Nat.le_trans hs₀ hle)
  iintro Hsim Hwp Hk
  iapply (evalPlace_pending_interval_sound hwf hstab pending fr th hth env_exec isAddrOf
    hexpr hfresh_pl hbnd hpl_ast hpl hpi Φ Ψ) $$ Hsim Hwp
  iintro %env₁ %wit₁ %p_mr %ty_mr %hagr Hψ #_ HsimAt₁
  ihave Hsim₁ := CharonSimInvPendingAt.toPending wit₁ $$ HsimAt₁
  iapply Hk $$ %env₁ %p_mr %ty_mr [] Hψ Hsim₁; ipureintro; exact ⟨hagr, hs₁⟩

theorem evalPlace_sound
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx) {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc} (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx) {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {mPlace : PolyPlaceExpr} {mmPlace : PlaceExpr} (isAddrOf : Bool)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbnd : PlaceBoundsOk Ω₁ sp)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
    (hpi : PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv isAddrOf mPlace mmPlace)
    (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ env₁ p_mr ty_mr, ⌜SymEnvValsAgreeOn Ω₁ env_exec env₁⌝ -∗
        Ψ env₁ -∗ CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗ Φ p_mr ty_mr) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmPlace Φ := by
  obtain ⟨s₀, s₁, hs₀, hrange⟩ := hexpr; iintro Hsim Hwp Hk
  ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).2 $$ Hsim
  iapply (evalPlace_pending_sound hwf hstab [] fr th hth env_exec isAddrOf hs₀ hrange hbnd hpl_ast hpl hpi Φ Ψ) $$ HsimP Hwp
  iintro %env₁ %p_mr %ty_mr %⟨hagr, _⟩ Hψ HsimP₁
  ihave Hsim₁ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω₁ env₁ extHook).1 $$ HsimP₁
  iapply Hk $$ %env₁ %p_mr %ty_mr [] Hψ Hsim₁; ipureintro; exact hagr

theorem evalPlace_mention_sound
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx) {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc} (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx) {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {mPlace : PolyPlaceExpr} {mmPlace : PlaceExpr}
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbnd : PlaceBoundsOk Ω₁ sp)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
    (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace)
    (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      (∀ env₁, Ψ env₁ -∗ CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗ ∀ p ty, Φ p ty) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmPlace Φ := by
  iintro Hsim Hwp Hk
  iapply (evalPlace_sound hwf hstab fr th hth env_exec false hexpr hbnd hpl_ast hpl hpi Φ Ψ) $$ Hsim Hwp
  iintro %env₁ %p_mr %ty_mr %_ Hψ Hsim₁; iapply Hk $$ %env₁ Hψ Hsim₁ %p_mr %ty_mr

theorem evalDestPre_sound
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx) {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc} (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {Ω Ω₁ Ω₂ : SymState} (env_exec : SymExecEnv sc.ctx)
    {dest : MiniRust.LLBC.Reg.Place} {rv : MiniRust.LLBC.Reg.Rvalue}
    {v_new : SymVal} {τ_new : SymTy} {sp : SymPlace} {h_dest : SymHole}
    {it_rv : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_new)}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hrv : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω rv v_new τ_new Ω₁ it_rv)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ dest sp Ω₂ it_pl)
    (hbnd : PlaceBoundsOk Ω₂ sp) (hres : ResolvePlace Ω₂ sp h_dest) (hbox : noAliasedBoxDerefPtr Ω₂ sp = true)
    {mDest : PolyPlaceExpr} {mmDest : PlaceExpr}
    (hdest_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel dest = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest)
    (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest)
    (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      (∀ p ty, CharonDestPre sc ci TermPost extPin fr Ω dest p ty extHook -∗
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗ Φ p ty) -∗
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmDest Φ := by
  subst hth; exact hwf.destPre_lplaceWP_p2 fr Ω Ω₁ Ω₂ env_exec dest rv v_new τ_new sp h_dest
    it_rv it_pl mDest mmDest Φ hstab hdest_ast hrv hexpr hbnd hres hbox hpl hpi

theorem evalPlaceITree_pending_bind
    {sc : CharonStateCtx T GF Eff pc krate fd} {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx) {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc} (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) {s₁ s₂ : SymId} (Ω Ω₁ Ω₂ : SymState)
    (env₁ : SymExecEnv sc.ctx) (pending : List (PendingEntry T))
    (dest : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
    (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (hs₁ : (pushPendingAnons Ω₁ (pending.map Prod.fst)).freshSym ≤ s₁)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₁ s₂ Ω₁ dest sp Ω₂ it_pl)
    (p : MrPlace) (tyd : _root_.MiniRust.Ty) (Φ_pl : SymExecEnv sc.ctx → IProp GF) :
    CharonDestPre sc ci TermPost extPin fr Ω dest p tyd extHook -∗
      CharonSimInvPending sc ci TermPost extPin fr Ω₁ pending env₁ extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env₁) Φ_pl -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(CharonDestPre sc ci TermPost extPin fr Ω dest p tyd extHook ∗
          ∃ env₂, ⌜SymEnvValsAgreeOn (pushPendingAnons Ω₂ (pending.map Prod.fst)) env₁ env₂ ∧
            (pushPendingAnons Ω₂ (pending.map Prod.fst)).freshSym ≤ s₂⌝ ∗
          Φ_pl env₂ ∗ CharonSimInvPending sc ci TermPost extPin fr Ω₂ pending env₂ extHook)) := by
  iintro #Hdest Hsim₁ Hwp
  ihave Hupd := evalPlace_pending_itree_lupd hwf hstab pending fr env₁ hs₁ hexpr Φ_pl $$ Hsim₁ Hwp
  iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd; iintro Hres
  isplitr; · iexact Hdest
  iexact Hres

end PlaceLoadsAndEvalPlaceSound

end Aeneas.IrisWP
