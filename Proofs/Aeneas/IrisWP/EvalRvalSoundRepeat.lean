/-
  Phase-2 `OwnState` Non-Moving `Repeat` & `RefreshCopyValRange` Helpers
  (`Aeneas.IrisWP.EvalRvalSoundRepeat`, Milestone `M58` Companion).

  Target module path: `Proofs.Aeneas.IrisWP.EvalRvalSoundRepeat`
  Imports: `Proofs.Aeneas.IrisWP.EvalRvalSoundArith`
  Imported by: `Proofs.Aeneas.IrisWP.EvalRvalSound` so every staged module stays well
  below the `3,450`-LoC ceiling (`0` banned tokens, complete kernel-checked proofs).
-/
import Proofs.Aeneas.IrisWP.EvalRvalSoundArith
import Proofs.Aeneas.IrisWP.EvalRvalSoundCore
import Proofs.LLBC.AstWP
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.ITree.Tactics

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

section RepeatCopyHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_rep_pack3 {P₁ P₂ P₃ G : IProp GF}
    (h : iprop(P₁ ∗ P₂ ∗ P₃) ⊢@{IProp GF} G) :
    ⊢@{IProp GF} P₁ -∗ P₂ -∗ P₃ -∗ G := by
  iintro H1 H2 H3; iapply h; iframe H1 H2 H3

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_rep_pure_bind {E : _root_.ITree.Effect.{0}} {α β : Type}
    (x : α) (f : α → _root_.ITree.ITree E β) :
    (pure x >>= f) = f x := LawfulMonad.pure_bind x f

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_replicate_append_singleton {α : Type} (n : Nat) (x : α) :
    List.replicate n x ++ [x] = List.replicate (n + 1) x := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_stripLoans_containsSym (σ : SymId) :
    ∀ v : SymVal, v.stripLoans.containsSym σ = true → v.containsSym σ = true
  | .loanShr _ inner => fun h => by
    simpa [SymVal.containsSym] using ers_stripLoans_containsSym σ inner h
  | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .bot _ | .ignored _
  | .loanMut _ _ | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .borrowFake _
  | .sym _ _ | .symB _ _ | .box _ | .tuple _ | .variant _ _ _ _ | .array _ _ | .slice _ _ =>
    fun h => by simpa [SymVal.stripLoans] using h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_no_syms_of_evalSymVal_empty
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω (SymValEnv.empty ctx) v τ a →
      ∀ σ, v.containsSym σ = true → σ ∈ Ω.allSyms := by
  intro v τ a hev
  refine EvalSymVal.rec (motive_1 := fun v _ _ _ =>
      ∀ σ, v.containsSym σ = true → σ ∈ Ω.allSyms)
    (motive_2 := fun vs _ _ _ =>
      ∀ v ∈ vs, ∀ σ, v.containsSym σ = true → σ ∈ Ω.allSyms)
    (motive_3 := fun vs _ _ _ =>
      ∀ v ∈ vs, ∀ σ, v.containsSym σ = true → σ ∈ Ω.allSyms)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hev
  · intro _ _ hc; simp [SymVal.containsSym] at hc
  · intro _ _ _ _ _ hc; simp [SymVal.containsSym] at hc
  · intro _ _ _ _ _ hc; simp [SymVal.containsSym] at hc
  · intro _ _ hc; simp [SymVal.containsSym] at hc
  · intro _ _ _ _ _ _ hc; simp [SymVal.containsSym] at hc
  · intro _ _ _ _ _ _ _ hc; simp [SymVal.containsSym] at hc
  · intro _ _ _ _ hget _ _ _ _; simp at hget
  · intro _ _ _ _ hget _ _ _ _; simp at hget
  · intro _ _ _ _ _ hget _ _ _ _; simp at hget
  · intro _ _ _ _ _ hget _ _ _ _; simp at hget
  · intro _ _ _ _ ih σ hc; exact ih σ (by simpa [SymVal.containsSym] using hc)
  · intro _ _ _ _ _ _ ih σ hc; exact ih σ (by simpa [SymVal.containsSym] using hc)
  · intro _ _ _ _ t_loan _ _ _ ht hread _ _ σ hc
    exact ers_absHole_read_syms_sub_allSyms ht hread σ (by simp [SymVal.containsSym] at hc)
  · intro _ _ _ _ t_loan _ _ _ ht hread _ _ σ hc
    exact ers_absHole_read_syms_sub_allSyms ht hread σ (by simp [SymVal.containsSym] at hc)
  · intro _ _ _ _ _ _ _ _ _ _ _ hc; simp [SymVal.containsSym] at hc
  · intro _ _ _ _ _ _ _ _ hget _ _ _ _; simp at hget
  · intro _ _ _ _ _ ih σ hc; exact ih σ (by simpa [SymVal.containsSym] using hc)
  · intro _ _ _ _ _ _ _ _ ih σ hc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨f, hf, hfc⟩; exact ih f hf σ hfc
  · intro _ _ _ _ _ _ ih σ hc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨f, hf, hfc⟩; exact ih f hf σ hfc
  · intro _ _ _ _ _ _ ih σ hc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨f, hf, hfc⟩; exact ih f hf σ hfc
  · intro _ _ _ _ _ _ _ _ ih σ hc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨f, hf, hfc⟩; exact ih f hf σ hfc
  · intro _ _ _ _ _ _ _ ih σ hc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨f, hf, hfc⟩; exact ih f hf σ hfc
  · intro _ _ _ _ _ _ ih σ hc; exact ih σ hc
  · intro _ _ _ _ _ _ _ _ _ _ _ _ ih σ hc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨f, hf, hfc⟩; exact ih f hf σ hfc
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih σ hc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨f, hf, hfc⟩; exact ih f hf σ hfc
  · intro _ _ hm; cases hm
  · intro _ _ _ _ _ _ _ ih1 ih2 w hw σ hc
    rcases List.mem_cons.mp hw with rfl | htl
    · exact ih1 σ hc
    · exact ih2 w htl σ hc
  · intro _ hm; cases hm
  · intro _ _ _ _ ih w hw σ hc
    rcases List.mem_cons.mp hw with rfl | htl
    · exact ih σ hc
    · cases htl
  · intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 w hw σ hc
    rcases List.mem_cons.mp hw with rfl | htl
    · exact ih1 σ hc
    · exact ih2 w htl σ hc

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_readTargetVal_syms_sub_allSyms
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    {t : SymReadTarget} {v : SymVal} {τ : SymTy}
    (hr : ReadTargetVal krate opaqueAdts ctx sglobSig Ω t v τ) :
    ∀ σ, v.containsSym σ = true → σ ∈ Ω.allSyms := by
  cases hr with
  | hole ht hread hstrip _ =>
    intro σ hc; subst hstrip
    exact ers_absHole_read_syms_sub_allSyms ht hread σ (ers_stripLoans_containsSym σ _ hc)
  | staticLoan _ _ _ _ _ hval | globalBase _ _ hval =>
    exact ers_no_syms_of_evalSymVal_empty (hval (SymValEnv.empty ctx))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private def ersAliasTyMatch (τ₀ τ' : SymTy) : Bool :=
  τ₀.eqUpToErasedRegions τ' ||
    (match τ₀, τ' with | .slice et, .array et₀ _ => et.eqUpToErasedRegions et₀ | _, _ => false)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_aliasSymTyped_eq_if {ctx : PolyTyCtx Eff krate fd}
    (Γ : SymValEnv ctx) (σ₀ : SymId) (τ₀ : SymTy) (σ₁ σ' : SymId) (τ' : SymTy) :
    (Γ.aliasSymTyped σ₀ τ₀ σ₁).sym σ' τ' =
      if σ' == σ₁ then if ersAliasTyMatch τ₀ τ' then Γ.sym σ₀ τ' else Γ.sym σ' τ' else Γ.sym σ' τ' := rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_refreshCopyValRange_recBoth
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
    {motive_1 :
      (a a_1 : SymId) → (a_2 a_3 : SymVal) → (a_4 : List SymId) →
        (a_5 : SymValEnv ctx → SymValEnv ctx) →
        RefreshCopyValRange krate ctx Ω a a_1 a_2 a_3 a_4 a_5 → Prop}
    {motive_2 :
      (a a_1 : SymId) → (a_2 a_3 : List SymVal) → (a_4 : List SymId) →
        (a_5 : SymValEnv ctx → SymValEnv ctx) →
        RefreshCopyValListRange krate ctx Ω a a_1 a_2 a_3 a_4 a_5 → Prop}
    (m_leaf : ∀ {s₀ s₁ : SymId} {v : SymVal} (hle : s₀ ≤ s₁)
      (hleaf :
        (match v with
          | SymVal.bool _ | SymVal.int _ _ | SymVal.char _ | SymVal.fnDef _
          | SymVal.borrowShr _ _ | SymVal.borrowFake _ => true
          | _ => false) = true),
      motive_1 s₀ s₁ v v [] id (.leafPlain hle hleaf))
    (m_sym : ∀ {s₀ s₁ σ σ_new : SymId} {τ : SymTy}
      (hfresh : Ω.SymFresh σ_new) (hbounds : s₀ ≤ σ_new ∧ σ_new < s₁),
      motive_1 s₀ s₁ (.sym σ τ) (.sym σ_new τ) [σ_new] (fun Γ => Γ.aliasSymTyped σ τ σ_new)
        (.sym hfresh hbounds))
    (m_tuple : ∀ {s₀ s₁ : SymId} {fs fs' : List SymVal} {newSyms : List SymId}
      {upd : SymValEnv ctx → SymValEnv ctx}
      (hlist : RefreshCopyValListRange krate ctx Ω s₀ s₁ fs fs' newSyms upd),
      motive_2 s₀ s₁ fs fs' newSyms upd hlist →
      motive_1 s₀ s₁ (.tuple fs) (.tuple fs') newSyms upd (.tuple hlist))
    (m_variant : ∀ {s₀ s₁ : SymId} {tyId : TypeDeclId} {vid : VariantId} {disc : Int}
      {fs fs' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (hlist : RefreshCopyValListRange krate ctx Ω s₀ s₁ fs fs' newSyms upd),
      motive_2 s₀ s₁ fs fs' newSyms upd hlist →
      motive_1 s₀ s₁ (.variant tyId vid disc fs) (.variant tyId vid disc fs') newSyms upd (.variant hlist))
    (m_array : ∀ {s₀ s₁ : SymId} {elemTy : SymTy} {es es' : List SymVal}
      {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (hlist : RefreshCopyValListRange krate ctx Ω s₀ s₁ es es' newSyms upd),
      motive_2 s₀ s₁ es es' newSyms upd hlist →
      motive_1 s₀ s₁ (.array elemTy es) (.array elemTy es') newSyms upd (.array hlist))
    (m_nil : ∀ {s₀ s₁ : SymId} (hle : s₀ ≤ s₁),
      motive_2 s₀ s₁ [] [] [] id (.nil hle))
    (m_cons : ∀ {s₀ s_mid s₁ : SymId} {v v' : SymVal} {vs vs' : List SymVal}
      {ns₁ ns₂ : List SymId} {u₁ u₂ : SymValEnv ctx → SymValEnv ctx}
      (hhd : RefreshCopyValRange krate ctx Ω s₀ s_mid v v' ns₁ u₁)
      (htl : RefreshCopyValListRange krate ctx Ω s_mid s₁ vs vs' ns₂ u₂),
      motive_1 s₀ s_mid v v' ns₁ u₁ hhd →
      motive_2 s_mid s₁ vs vs' ns₂ u₂ htl →
      motive_2 s₀ s₁ (v :: vs) (v' :: vs') (ns₁ ++ ns₂) (u₂ ∘ u₁) (.cons hhd htl)) :
    (∀ {s₀ s₁ a b ns u} (h : RefreshCopyValRange krate ctx Ω s₀ s₁ a b ns u),
      motive_1 s₀ s₁ a b ns u h) ∧
    (∀ {s₀ s₁ as' bs' ns u} (h : RefreshCopyValListRange krate ctx Ω s₀ s₁ as' bs' ns u),
      motive_2 s₀ s₁ as' bs' ns u h) :=
  ⟨fun h => RefreshCopyValRange.rec m_leaf m_sym m_tuple m_variant m_array m_nil m_cons h,
   fun h => RefreshCopyValListRange.rec m_leaf m_sym m_tuple m_variant m_array m_nil m_cons h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_refreshCopyValRange_preserves_ne
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} :
    (∀ {s₁ s₂ : SymId} {a b : SymVal} {ns : List SymId} {u : SymValEnv ctx → SymValEnv ctx},
      RefreshCopyValRange krate ctx Ω s₁ s₂ a b ns u →
      ∀ (Γ : SymValEnv ctx) σ τ, σ ∉ ns → (u Γ) σ τ = Γ σ τ) ∧
    (∀ {s₁ s₂ : SymId} {as' bs' : List SymVal} {ns : List SymId} {u : SymValEnv ctx → SymValEnv ctx},
      RefreshCopyValListRange krate ctx Ω s₁ s₂ as' bs' ns u →
      ∀ (Γ : SymValEnv ctx) σ τ, σ ∉ ns → (u Γ) σ τ = Γ σ τ) := by
  refine ers_refreshCopyValRange_recBoth
    (motive_1 := fun _ _ _ _ ns u _ => ∀ (Γ : SymValEnv ctx) σ τ, σ ∉ ns → (u Γ) σ τ = Γ σ τ)
    (motive_2 := fun _ _ _ _ ns u _ => ∀ (Γ : SymValEnv ctx) σ τ, σ ∉ ns → (u Γ) σ τ = Γ σ τ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ Γ σ τ _; rfl
  · intro _ _ σ₀ σ₁ τ₀ _ _ Γ σ τ hnm
    have hne : σ ≠ σ₁ := fun he => hnm (he ▸ .head _)
    simp [SymValEnv.aliasSymTyped_sym, beq_false_of_ne hne]
  · intro _ _ _ _ _ _ _ ih Γ σ τ hnm; exact ih Γ σ τ hnm
  · intro _ _ _ _ _ _ _ _ _ _ ih Γ σ τ hnm; exact ih Γ σ τ hnm
  · intro _ _ _ _ _ _ _ _ ih Γ σ τ hnm; exact ih Γ σ τ hnm
  · intro _ _ _ Γ σ τ _; rfl
  · intro _ _ _ _ _ _ _ ns₁ ns₂ u₁ u₂ _ _ ih1 ih2 Γ σ τ hnm
    simp only [List.mem_append, not_or] at hnm
    exact (ih2 (u₁ Γ) σ τ hnm.2).trans (ih1 Γ σ τ hnm.1)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_refreshCopyValRange_stat_eq
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} :
    (∀ {s₁ s₂ : SymId} {a b : SymVal} {ns : List SymId} {u : SymValEnv ctx → SymValEnv ctx},
      RefreshCopyValRange krate ctx Ω s₁ s₂ a b ns u → ∀ Γ : SymValEnv ctx, (u Γ).stat = Γ.stat) ∧
    (∀ {s₁ s₂ : SymId} {as' bs' : List SymVal} {ns : List SymId} {u : SymValEnv ctx → SymValEnv ctx},
      RefreshCopyValListRange krate ctx Ω s₁ s₂ as' bs' ns u → ∀ Γ : SymValEnv ctx, (u Γ).stat = Γ.stat) := by
  refine ers_refreshCopyValRange_recBoth
    (motive_1 := fun _ _ _ _ _ u _ => ∀ Γ : SymValEnv ctx, (u Γ).stat = Γ.stat)
    (motive_2 := fun _ _ _ _ _ u _ => ∀ Γ : SymValEnv ctx, (u Γ).stat = Γ.stat)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ ih Γ => ih Γ) (fun _ ih Γ => ih Γ) (fun _ ih Γ => ih Γ) (fun _ _ => rfl)
    (fun {_ _ _ _ _ _ _ _ _ u₁ _} _ _ ih1 ih2 Γ => (ih2 (u₁ Γ)).trans (ih1 Γ))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_refreshCopyValRange_withVals_idem
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} :
    (∀ {s₁ s₂ : SymId} {a b : SymVal} {ns : List SymId} {u : SymValEnv ctx → SymValEnv ctx},
      RefreshCopyValRange krate ctx Ω s₁ s₂ a b ns u →
      (∀ σ, a.containsSym σ = true → σ < Ω.freshSym) → Ω.freshSym ≤ s₁ →
      ∀ (Γ₀ Γ : SymValEnv ctx),
        (∀ σ, a.containsSym σ = true → ∀ τ, Γ σ τ = Γ₀ σ τ) →
        (∀ σ ∈ ns, ∀ τ, Γ σ τ = (u Γ₀) σ τ) →
        u Γ = Γ) ∧
    (∀ {s₁ s₂ : SymId} {as' bs' : List SymVal} {ns : List SymId} {u : SymValEnv ctx → SymValEnv ctx},
      RefreshCopyValListRange krate ctx Ω s₁ s₂ as' bs' ns u →
      (∀ a ∈ as', ∀ σ, a.containsSym σ = true → σ < Ω.freshSym) → Ω.freshSym ≤ s₁ →
      ∀ (Γ₀ Γ : SymValEnv ctx),
        (∀ a ∈ as', ∀ σ, a.containsSym σ = true → ∀ τ, Γ σ τ = Γ₀ σ τ) →
        (∀ σ ∈ ns, ∀ τ, Γ σ τ = (u Γ₀) σ τ) →
        u Γ = Γ) := by
  refine ers_refreshCopyValRange_recBoth
    (motive_1 := fun s₁ _ a _ ns u _ =>
      (∀ σ, a.containsSym σ = true → σ < Ω.freshSym) → Ω.freshSym ≤ s₁ →
      ∀ (Γ₀ Γ : SymValEnv ctx),
        (∀ σ, a.containsSym σ = true → ∀ τ, Γ σ τ = Γ₀ σ τ) →
        (∀ σ ∈ ns, ∀ τ, Γ σ τ = (u Γ₀) σ τ) →
        u Γ = Γ)
    (motive_2 := fun s₁ _ as' _ ns u _ =>
      (∀ a ∈ as', ∀ σ, a.containsSym σ = true → σ < Ω.freshSym) → Ω.freshSym ≤ s₁ →
      ∀ (Γ₀ Γ : SymValEnv ctx),
        (∀ a ∈ as', ∀ σ, a.containsSym σ = true → ∀ τ, Γ σ τ = Γ₀ σ τ) →
        (∀ σ ∈ ns, ∀ τ, Γ σ τ = (u Γ₀) σ τ) →
        u Γ = Γ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ _; rfl
  · intro _ _ σ₀ σ₁ τ₀ _ _ _ _ Γ₀ Γ ha hns
    dsimp only
    have hext : ∀ (G₁ G₂ : SymValEnv ctx), (∀ s t, G₁ s t = G₂ s t) → G₁.stat = G₂.stat → G₁ = G₂ := by
      intro ⟨_, _⟩ ⟨_, _⟩ h1 h2; cases h2; congr 1; funext s t; exact h1 s t
    refine hext _ _ (fun σ' τ' => ?_) rfl
    rw [ers_aliasSymTyped_eq_if]
    by_cases hσ : σ' = σ₁
    · subst hσ; simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hc : ersAliasTyMatch τ₀ τ' = true
      · simp only [hc, ↓reduceIte]
        have h1 := hns σ' (.head _) τ'
        have h2 := ha σ₀ (by simp [SymVal.containsSym]) τ'
        rw [ers_aliasSymTyped_eq_if] at h1
        simp only [beq_self_eq_true, ↓reduceIte, hc] at h1
        exact h2.trans h1.symm
      · have hcf : ersAliasTyMatch τ₀ τ' = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte]
  · intro s₁ s₂ fs fs' ns u _ ih hΩ hs Γ₀ Γ ha hns
    refine ih (fun a ha_m σ hc => hΩ σ ?_) hs Γ₀ Γ (fun a ha_m σ hc => ha σ ?_) hns <;>
      · simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨a, ha_m, hc⟩
  · intro s₁ s₂ tid vid disc fs fs' ns u _ ih hΩ hs Γ₀ Γ ha hns
    refine ih (fun a ha_m σ hc => hΩ σ ?_) hs Γ₀ Γ (fun a ha_m σ hc => ha σ ?_) hns <;>
      · simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨a, ha_m, hc⟩
  · intro s₁ s₂ et es es' ns u _ ih hΩ hs Γ₀ Γ ha hns
    refine ih (fun a ha_m σ hc => hΩ σ ?_) hs Γ₀ Γ (fun a ha_m σ hc => ha σ ?_) hns <;>
      · simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨a, ha_m, hc⟩
  · intro _ _ _ _ _ _ _ _ _; rfl
  · intro s₁ s_m s₂ v _ vs _ ns₁ ns₂ u₁ u₂ hr_hd hr_tl ih1 ih2 hΩ hs Γ₀ Γ ha hns
    have b1 := hr_hd.bounds; have b2 := hr_tl.bounds
    have heq1 : u₁ Γ = Γ := by
      refine ih1 (hΩ v (.head _)) hs Γ₀ Γ (ha v (.head _)) fun σ hm τ => ?_
      have hnm : σ ∉ ns₂ := fun hm2 => Nat.not_lt_of_ge (b2.2 σ hm2).1 (b1.2 σ hm).2
      exact (hns σ (List.mem_append_left _ hm) τ).trans
        (ers_refreshCopyValRange_preserves_ne.2 hr_tl (u₁ Γ₀) σ τ hnm)
    dsimp only [Function.comp_def]
    rw [heq1]
    refine ih2 (fun a ha_m => hΩ a (.tail _ ha_m)) (Nat.le_trans hs b1.1) (u₁ Γ₀) Γ ?_ ?_
    · intro a ha_m σ hc τ
      have hlt := hΩ a (.tail _ ha_m) σ hc
      have hnm : σ ∉ ns₁ := fun hm1 => Nat.not_lt_of_ge (b1.2 σ hm1).1 (Nat.lt_of_lt_of_le hlt hs)
      exact (ha a (.tail _ ha_m) σ hc τ).trans
        (ers_refreshCopyValRange_preserves_ne.1 hr_hd Γ₀ σ τ hnm).symm
    · intro σ hm τ; exact hns σ (List.mem_append_right _ hm) τ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_refreshCopyVal_compose_ex
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} :
    ∀ {s₁ s₂ s₃ s₄ : SymId} {a b c : SymVal} {ns₁ ns₂ : List SymId}
      {u₁ u₂ : SymValEnv ctx → SymValEnv ctx},
      Ω.freshSym ≤ s₁ → s₂ ≤ s₃ →
      (∀ σ, a.containsSym σ = true → σ < Ω.freshSym) →
      RefreshCopyValRange krate ctx Ω s₁ s₂ a b ns₁ u₁ →
      RefreshCopyValRange krate ctx Ω s₃ s₄ b c ns₂ u₂ →
      ∃ ns' u',
        RefreshCopyValRange krate ctx Ω s₃ s₄ a c ns' u' ∧
        (∀ Γ₀ Γ : SymValEnv ctx,
          (∀ σ ∈ ns₁, ∀ τ, Γ σ τ = (u₁ Γ₀) σ τ) →
          (∀ σ, a.containsSym σ = true → ∀ τ, Γ σ τ = Γ₀ σ τ) →
          u₂ Γ = u' Γ) := by
  have hm :
      (∀ {s₁ s₂ : SymId} {a b : SymVal} {ns₁ : List SymId} {u₁ : SymValEnv ctx → SymValEnv ctx},
        RefreshCopyValRange krate ctx Ω s₁ s₂ a b ns₁ u₁ →
        ∀ {s₃ s₄ : SymId} {c : SymVal} {ns₂ : List SymId} {u₂ : SymValEnv ctx → SymValEnv ctx},
          Ω.freshSym ≤ s₁ → s₂ ≤ s₃ →
          (∀ σ, a.containsSym σ = true → σ < Ω.freshSym) →
          RefreshCopyValRange krate ctx Ω s₃ s₄ b c ns₂ u₂ →
          ∃ ns' u',
            RefreshCopyValRange krate ctx Ω s₃ s₄ a c ns' u' ∧
            (∀ Γ₀ Γ : SymValEnv ctx,
              (∀ σ ∈ ns₁, ∀ τ, Γ σ τ = (u₁ Γ₀) σ τ) →
              (∀ σ, a.containsSym σ = true → ∀ τ, Γ σ τ = Γ₀ σ τ) →
              u₂ Γ = u' Γ)) ∧
      (∀ {s₁ s₂ : SymId} {as' bs' : List SymVal} {ns₁ : List SymId} {u₁ : SymValEnv ctx → SymValEnv ctx},
        RefreshCopyValListRange krate ctx Ω s₁ s₂ as' bs' ns₁ u₁ →
        ∀ {s₃ s₄ : SymId} {cs' : List SymVal} {ns₂ : List SymId} {u₂ : SymValEnv ctx → SymValEnv ctx},
          Ω.freshSym ≤ s₁ → s₂ ≤ s₃ →
          (∀ a ∈ as', ∀ σ, a.containsSym σ = true → σ < Ω.freshSym) →
          RefreshCopyValListRange krate ctx Ω s₃ s₄ bs' cs' ns₂ u₂ →
          ∃ ns' u',
            RefreshCopyValListRange krate ctx Ω s₃ s₄ as' cs' ns' u' ∧
            (∀ Γ₀ Γ : SymValEnv ctx,
              (∀ σ ∈ ns₁, ∀ τ, Γ σ τ = (u₁ Γ₀) σ τ) →
              (∀ a ∈ as', ∀ σ, a.containsSym σ = true → ∀ τ, Γ σ τ = Γ₀ σ τ) →
              u₂ Γ = u' Γ)) := by
    refine ers_refreshCopyValRange_recBoth
      (motive_1 := fun s₁ s₂ a b ns₁ u₁ _ =>
        ∀ {s₃ s₄ : SymId} {c : SymVal} {ns₂ : List SymId} {u₂ : SymValEnv ctx → SymValEnv ctx},
          Ω.freshSym ≤ s₁ → s₂ ≤ s₃ →
          (∀ σ, a.containsSym σ = true → σ < Ω.freshSym) →
          RefreshCopyValRange krate ctx Ω s₃ s₄ b c ns₂ u₂ →
          ∃ ns' u',
            RefreshCopyValRange krate ctx Ω s₃ s₄ a c ns' u' ∧
            (∀ Γ₀ Γ : SymValEnv ctx,
              (∀ σ ∈ ns₁, ∀ τ, Γ σ τ = (u₁ Γ₀) σ τ) →
              (∀ σ, a.containsSym σ = true → ∀ τ, Γ σ τ = Γ₀ σ τ) →
              u₂ Γ = u' Γ))
      (motive_2 := fun s₁ s₂ as' bs' ns₁ u₁ _ =>
        ∀ {s₃ s₄ : SymId} {cs' : List SymVal} {ns₂ : List SymId} {u₂ : SymValEnv ctx → SymValEnv ctx},
          Ω.freshSym ≤ s₁ → s₂ ≤ s₃ →
          (∀ a ∈ as', ∀ σ, a.containsSym σ = true → σ < Ω.freshSym) →
          RefreshCopyValListRange krate ctx Ω s₃ s₄ bs' cs' ns₂ u₂ →
          ∃ ns' u',
            RefreshCopyValListRange krate ctx Ω s₃ s₄ as' cs' ns' u' ∧
            (∀ Γ₀ Γ : SymValEnv ctx,
              (∀ σ ∈ ns₁, ∀ τ, Γ σ τ = (u₁ Γ₀) σ τ) →
              (∀ a ∈ as', ∀ σ, a.containsSym σ = true → ∀ τ, Γ σ τ = Γ₀ σ τ) →
              u₂ Γ = u' Γ))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro s₁ s₂ v hle hleaf s₃ s₄ c ns₂ u₂ _ _ _ hr2
      cases hr2 with
      | leafPlain hle2 hl2 => exact ⟨[], id, .leafPlain hle2 hl2, fun _ _ _ _ => rfl⟩
      | sym | tuple | variant | array => simp at hleaf
    · intro s₁ s₂ σ₀ σ₁ τ₀ _ _ s₃ s₄ c ns₂ u₂ _ _ _ hr2
      cases hr2 with
      | leafPlain _ hleaf => simp at hleaf
      | sym hfr₂ hb₂ =>
        rename_i σ_new
        refine ⟨[σ_new], fun Γ => Γ.aliasSymTyped σ₀ τ₀ σ_new, .sym hfr₂ hb₂, fun Γ₀ Γ hns ha => ?_⟩
        dsimp only
        have hext : ∀ (G₁ G₂ : SymValEnv ctx), (∀ s t, G₁ s t = G₂ s t) → G₁.stat = G₂.stat → G₁ = G₂ := by
          intro ⟨_, _⟩ ⟨_, _⟩ h1 h2; cases h2; congr 1; funext s t; exact h1 s t
        refine hext _ _ (fun σ τ => ?_) rfl
        rw [ers_aliasSymTyped_eq_if, ers_aliasSymTyped_eq_if]
        by_cases hσ : σ = σ_new
        · subst hσ; simp only [beq_self_eq_true, ↓reduceIte]
          by_cases hc : ersAliasTyMatch τ₀ τ = true
          · simp only [hc, ↓reduceIte]
            have h1 := hns σ₁ (.head _) τ
            have h2 := ha σ₀ (by simp [SymVal.containsSym]) τ
            rw [ers_aliasSymTyped_eq_if] at h1
            simp only [beq_self_eq_true, ↓reduceIte, hc] at h1
            exact h1.trans h2.symm
          · have hcf : ersAliasTyMatch τ₀ τ = false := Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte]
    · intro s₁ s₂ fs fs' ns₁ u₁ _ ih s₃ s₄ c ns₂ u₂ hs₁ hs₂ hΩ hr2
      cases hr2 with
      | leafPlain _ hleaf => simp at hleaf
      | tuple hlist2 =>
        have hΩ' : ∀ a ∈ fs, ∀ σ, a.containsSym σ = true → σ < Ω.freshSym := fun a ha σ hc => by
          refine hΩ σ ?_
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨a, ha, hc⟩
        obtain ⟨ns', u', hr', heq⟩ := ih hs₁ hs₂ hΩ' hlist2
        refine ⟨ns', u', .tuple hr', fun Γ₀ Γ hns ha => heq Γ₀ Γ hns fun a ha_m σ hc τ => ha σ ?_ τ⟩
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨a, ha_m, hc⟩
    · intro s₁ s₂ tid vid disc fs fs' ns₁ u₁ _ ih s₃ s₄ c ns₂ u₂ hs₁ hs₂ hΩ hr2
      cases hr2 with
      | leafPlain _ hleaf => simp at hleaf
      | variant hlist2 =>
        have hΩ' : ∀ a ∈ fs, ∀ σ, a.containsSym σ = true → σ < Ω.freshSym := fun a ha σ hc => by
          refine hΩ σ ?_
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨a, ha, hc⟩
        obtain ⟨ns', u', hr', heq⟩ := ih hs₁ hs₂ hΩ' hlist2
        refine ⟨ns', u', .variant hr', fun Γ₀ Γ hns ha => heq Γ₀ Γ hns fun a ha_m σ hc τ => ha σ ?_ τ⟩
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨a, ha_m, hc⟩
    · intro s₁ s₂ et es es' ns₁ u₁ _ ih s₃ s₄ c ns₂ u₂ hs₁ hs₂ hΩ hr2
      cases hr2 with
      | leafPlain _ hleaf => simp at hleaf
      | array hlist2 =>
        have hΩ' : ∀ a ∈ es, ∀ σ, a.containsSym σ = true → σ < Ω.freshSym := fun a ha σ hc => by
          refine hΩ σ ?_
          simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨a, ha, hc⟩
        obtain ⟨ns', u', hr', heq⟩ := ih hs₁ hs₂ hΩ' hlist2
        refine ⟨ns', u', .array hr', fun Γ₀ Γ hns ha => heq Γ₀ Γ hns fun a ha_m σ hc τ => ha σ ?_ τ⟩
        simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨a, ha_m, hc⟩
    · intro s₁ s₂ _ s₃ s₄ cs' ns₂ u₂ _ _ _ hr2
      cases hr2 with | nil hle => exact ⟨[], id, .nil hle, fun _ _ _ _ => rfl⟩
    · intro s₁ s_m₁ s₂ _ _ _ _ ns₁₁ ns₁₂ u₁₁ u₁₂ hr_hd hr_tl ih_hd ih_tl
        s₃ s₄ _ ns₂ u₂ hs₁ hs₂ hΩ hr2
      cases hr2 with
      | cons hr2_hd hr2_tl =>
        rename_i s_m₂ _ v _ _ ns₂₁ _ u₂₁ u₂₂
        have b_hd₁ := hr_hd.bounds
        have b_tl₁ := hr_tl.bounds
        have b_hd₂ := hr2_hd.bounds
        obtain ⟨ns_h', u_h', hr_h', heq_h⟩ := ih_hd hs₁ (Nat.le_trans b_tl₁.1 hs₂) (hΩ _ (.head _)) hr2_hd
        obtain ⟨ns_t', u_t', hr_t', heq_t⟩ :=
          ih_tl (Nat.le_trans hs₁ b_hd₁.1) (Nat.le_trans hs₂ b_hd₂.1) (fun a ha => hΩ a (.tail _ ha)) hr2_tl
        refine ⟨ns_h' ++ ns_t', u_t' ∘ u_h', .cons hr_h' hr_t', fun Γ₀ Γ hns ha => ?_⟩
        have hns1 : ∀ σ ∈ ns₁₁, ∀ τ, Γ σ τ = (u₁₁ Γ₀) σ τ := fun σ hm τ => by
          have hnm : σ ∉ ns₁₂ := fun hm2 => Nat.not_lt_of_ge (b_tl₁.2 σ hm2).1 (b_hd₁.2 σ hm).2
          exact (hns σ (List.mem_append_left _ hm) τ).trans
            (ers_refreshCopyValRange_preserves_ne.2 hr_tl (u₁₁ Γ₀) σ τ hnm)
        have heq_hd : u₂₁ Γ = u_h' Γ := heq_h Γ₀ Γ hns1 (ha _ (.head _))
        have heq_tl : u₂₂ (u₂₁ Γ) = u_t' (u₂₁ Γ) := by
          refine heq_t (u₁₁ Γ₀) (u₂₁ Γ) (fun σ hm τ => ?_) (fun a ha_m σ hc τ => ?_)
          · have hnm : σ ∉ ns₂₁ := fun hm2 => Nat.not_lt_of_ge (b_hd₂.2 σ hm2).1
              (Nat.lt_of_lt_of_le (b_tl₁.2 σ hm).2 hs₂)
            exact (ers_refreshCopyValRange_preserves_ne.1 hr2_hd Γ σ τ hnm).trans
              (hns σ (List.mem_append_right _ hm) τ)
          · have hlt : σ < Ω.freshSym := hΩ a (.tail _ ha_m) σ hc
            have hnm2 : σ ∉ ns₂₁ := fun hm2 =>
              Nat.not_lt_of_ge (b_hd₂.2 σ hm2).1 (Nat.lt_of_lt_of_le hlt (Nat.le_trans hs₁ (Nat.le_trans b_hd₁.1 (Nat.le_trans b_tl₁.1 hs₂))))
            have hnm1 : σ ∉ ns₁₁ := fun hm1 =>
              Nat.not_lt_of_ge (b_hd₁.2 σ hm1).1 (Nat.lt_of_lt_of_le hlt hs₁)
            exact (ers_refreshCopyValRange_preserves_ne.1 hr2_hd Γ σ τ hnm2).trans
              ((ha a (.tail _ ha_m) σ hc τ).trans
                (ers_refreshCopyValRange_preserves_ne.1 hr_hd Γ₀ σ τ hnm1).symm)
        dsimp only [Function.comp_def] at heq_tl ⊢
        rw [heq_tl, heq_hd]
  intro _ _ _ _ _ _ _ _ _ _ _ hs₁ hs₂ hΩ r1 r2
  exact hm.1 r1 hs₁ hs₂ hΩ r2

theorem ers_evalPlaceAndOperandAtRange_nonMoving_pure
    {ctx : AstFunCtx T GF pc sem}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝) :
    ∀ n : Nat,
      (∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {it_pl},
        Ω.freshSym ≤ s₀ →
        EvalPlaceExprAtRange krate sc.ctx sc.sglobSig sc.opaqueAdts n s₀ s₁ Ω pl sp Ω₁ it_pl →
        pl.projOperandsAllNonMoving = true →
        ∀ (env_exec : SymExecEnv sc.ctx) (Φ : SymExecEnv sc.ctx → IProp GF),
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Φ ⊢@{IProp GF}
            |={⊤}=> ∃ env₁ : SymExecEnv sc.ctx,
              ⌜SymEnvValsAgreeOn Ω env_exec env₁ ∧
                it_pl env_exec = pure env₁ ∧
                (∀ σ, σ < s₀ → env₁.vals.sym σ = env_exec.vals.sym σ) ∧
                (∀ σ, s₁ ≤ σ → env₁.vals.sym σ = env_exec.vals.sym σ) ∧
                (∀ env' : SymExecEnv sc.ctx,
                  SymEnvValsAgreeOn Ω env₁ env' →
                  (∀ σ, s₀ ≤ σ → σ < s₁ → env'.vals.sym σ = env₁.vals.sym σ) →
                  it_pl env' = pure env')⌝ ∗
              Φ env₁) ∧
      (∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op : MiniRust.LLBC.Reg.Operand} {v : SymVal} {τ : SymTy} {it_op},
        Ω.freshSym ≤ s₀ →
        EvalOperandAtRange krate sc.opaqueAdts sc.ctx sc.sglobSig n s₀ s₁ Ω op v τ Ω₁ it_op →
        op.isNonMoving = true →
        ∀ (env_exec : SymExecEnv sc.ctx) (Φ : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF),
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_op env_exec) Φ ⊢@{IProp GF}
            |={⊤}=> ∃ (env₁ : SymExecEnv sc.ctx) (a₁ : sc.ctx.carrier τ),
              ⌜SymEnvValsAgreeOn Ω env_exec env₁ ∧
                it_op env_exec = pure (env₁, a₁) ∧
                (∀ σ, σ < s₀ → env₁.vals.sym σ = env_exec.vals.sym σ) ∧
                (∀ σ, s₁ ≤ σ → env₁.vals.sym σ = env_exec.vals.sym σ) ∧
                (∀ env' : SymExecEnv sc.ctx,
                  SymEnvValsAgreeOn Ω env₁ env' →
                  (∀ σ, s₀ ≤ σ → σ < s₁ → env'.vals.sym σ = env₁.vals.sym σ) →
                  it_op env' = pure (env', a₁))⌝ ∗
              Φ (env₁, a₁)) := by
  intro n; induction n with
  | zero =>
    refine ⟨fun _ h => False.elim h, fun hs₀ hop hnm env_exec Φ => ?_⟩
    dsimp only [EvalOperandAtRange] at hop
    cases hop with
    | constBool | constUInt | constSInt | constChar | constFn | constUnit | constRefGlobal | constStr =>
      rw [wpWith_pure]; iintro >Hφ; imodintro
      iexists env_exec, _
      isplitr; · ipureintro; exact ⟨SymEnvValsAgreeOn_refl _ _, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
      iexact Hφ
    | copy | copyStatic | copyDynStatic | move => exact False.elim ‹False›
  | succ n ih =>
    have hpl : ∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {it_pl},
        Ω.freshSym ≤ s₀ →
        EvalPlaceExprAtRange krate sc.ctx sc.sglobSig sc.opaqueAdts (n + 1) s₀ s₁ Ω pl sp Ω₁ it_pl →
        pl.projOperandsAllNonMoving = true →
        ∀ (env_exec : SymExecEnv sc.ctx) (Φ : SymExecEnv sc.ctx → IProp GF),
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Φ ⊢@{IProp GF}
            |={⊤}=> ∃ env₁ : SymExecEnv sc.ctx,
              ⌜SymEnvValsAgreeOn Ω env_exec env₁ ∧
                it_pl env_exec = pure env₁ ∧
                (∀ σ, σ < s₀ → env₁.vals.sym σ = env_exec.vals.sym σ) ∧
                (∀ σ, s₁ ≤ σ → env₁.vals.sym σ = env_exec.vals.sym σ) ∧
                (∀ env' : SymExecEnv sc.ctx,
                  SymEnvValsAgreeOn Ω env₁ env' →
                  (∀ σ, s₀ ≤ σ → σ < s₁ → env'.vals.sym σ = env₁.vals.sym σ) →
                  it_pl env' = pure env')⌝ ∗
              Φ env₁ := by
      intro s₀ s₁ Ω Ω₁ pl sp it_pl hs₀ hp hnm env_exec Φ
      dsimp only [EvalPlaceExprAtRange] at hp
      induction hp generalizing env_exec Φ with
      | «local» | global =>
        rw [wpWith_pure]; iintro >Hφ; imodintro
        iexists env_exec; isplitr; · ipureintro; exact ⟨SymEnvValsAgreeOn_refl _ _, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
        iexact Hφ
      | deref _ _ _ _ _ ihp | field _ _ _ _ _ _ _ ihp | ptrMetadata _ _ _ _ _ ihp =>
        simp only [MiniRust.LLBC.Reg.Place.projOperandsAllNonMoving] at hnm
        exact ihp hs₀ hnm env_exec Φ
      | index hbase hidx hidxNat ihp =>
        rename_i s_b s₁' Ω_0 Ω_b Ω_2 base offsetOp fromEnd ty_p sp_b it_b v_i idx? it_i
        simp only [MiniRust.LLBC.Reg.Place.projOperandsAllNonMoving, Bool.and_eq_true] at hnm
        have hbase' : EvalPlaceExprAtRange krate sc.ctx sc.sglobSig sc.opaqueAdts (n + 1) s₀ s_b Ω_0 base sp_b Ω_b it_b := hbase
        have hle_b : s₀ ≤ s_b := EvalPlaceExprAtRange_le (n + 1) hbase'
        have hle_i : s_b ≤ s₁' := EvalOperandAtRange_le hidx
        have hΩ_eq : Ω_0 = Ω_b := ((ers_evalPlaceAndOperandAtRange_nonMoving_state_eq (n + 1)).1 hbase' hnm.1).symm
        subst hΩ_eq
        iintro Hwp; irevert Hwp; dsimp only; rw [wpWith_bind_eq]; iintro Hwp
        imod (ihp hs₀ hnm.1 env_exec _) $$ Hwp with ⟨%env₁, %⟨hagr1, hit1, hlt1, hge1, hpur1⟩, Hwp₁⟩
        irevert Hwp₁; rw [wpWith_bind_eq]; iintro Hwp₁
        imod (ih.2 (Nat.le_trans hs₀ hle_b) hidx hnm.2 env₁ _) $$ Hwp₁ with
          ⟨%env₂, %a₂, %⟨hagr2, hit2, hlt2, hge2, hpur2⟩, Hwp₂⟩
        irevert Hwp₂; rw [wpWith_pure]; iintro >Hφ; imodintro
        iexists env₂
        isplitr
        · ipureintro
          refine ⟨SymEnvValsAgreeOn_trans_sub hagr1 hagr2 (fun _ h => h) (fun _ h => h), ?_, ?_, ?_, ?_⟩
          · rw [hit1, ers_rep_pure_bind, hit2, ers_rep_pure_bind]
          · intro σ hlt; exact (hlt2 σ (Nat.lt_of_lt_of_le hlt hle_b)).trans (hlt1 σ hlt)
          · intro σ hge; exact (hge2 σ hge).trans (hge1 σ (Nat.le_trans hle_i hge))
          · intro env' hagr' hwin'
            have hagr'_1 : SymEnvValsAgreeOn Ω_0 env₁ env' :=
              SymEnvValsAgreeOn_trans_sub hagr2 hagr' (fun _ h => h) (fun _ h => h)
            have hpur1' : it_b env' = pure env' := hpur1 env' hagr'_1 (fun σ h1 h2 => by
              have hwin_eq := hwin' σ h1 (Nat.lt_of_lt_of_le h2 hle_i)
              exact hwin_eq.trans (hlt2 σ h2))
            have hpur2' : it_i env' = pure (env', a₂) := hpur2 env' hagr' (fun σ h1 h2 =>
              hwin' σ (Nat.le_trans hle_b h1) h2)
            rw [hpur1', ers_rep_pure_bind, hpur2', ers_rep_pure_bind]
        iexact Hφ
      | subslice hbase hfr hto hfNat htNat ihp =>
        rename_i s_b s_f s₁' Ω_0 Ω_b Ω_f Ω_3 base fOp tOp fromEnd ty_p sp_b it_b v_f v_t f? t? it_f it_t
        simp only [MiniRust.LLBC.Reg.Place.projOperandsAllNonMoving, Bool.and_eq_true] at hnm
        have hbase' : EvalPlaceExprAtRange krate sc.ctx sc.sglobSig sc.opaqueAdts (n + 1) s₀ s_b Ω_0 base sp_b Ω_b it_b := hbase
        have hle_b : s₀ ≤ s_b := EvalPlaceExprAtRange_le (n + 1) hbase'
        have hle_f : s_b ≤ s_f := EvalOperandAtRange_le hfr
        have hle_t : s_f ≤ s₁' := EvalOperandAtRange_le hto
        have hΩ_b : Ω_0 = Ω_b := ((ers_evalPlaceAndOperandAtRange_nonMoving_state_eq (n + 1)).1 hbase' hnm.1.1).symm
        have hΩ_f : Ω_0 = Ω_f := hΩ_b.trans ((ers_evalPlaceAndOperandAtRange_nonMoving_state_eq n).2 hfr hnm.1.2).symm
        subst hΩ_b hΩ_f
        iintro Hwp; irevert Hwp; dsimp only; rw [wpWith_bind_eq]; iintro Hwp
        imod (ihp hs₀ hnm.1.1 env_exec _) $$ Hwp with ⟨%env₁, %⟨hagr1, hit1, hlt1, hge1, hpur1⟩, Hwp₁⟩
        irevert Hwp₁; rw [wpWith_bind_eq]; iintro Hwp₁
        imod (ih.2 (Nat.le_trans hs₀ hle_b) hfr hnm.1.2 env₁ _) $$ Hwp₁ with
          ⟨%env₂, %a₂, %⟨hagr2, hit2, hlt2, hge2, hpur2⟩, Hwp₂⟩
        irevert Hwp₂; rw [wpWith_bind_eq]; iintro Hwp₂
        imod (ih.2 (Nat.le_trans hs₀ (Nat.le_trans hle_b hle_f)) hto hnm.2 env₂ _) $$ Hwp₂ with
          ⟨%env₃, %a₃, %⟨hagr3, hit3, hlt3, hge3, hpur3⟩, Hwp₃⟩
        irevert Hwp₃; rw [wpWith_pure]; iintro >Hφ; imodintro
        iexists env₃
        isplitr
        · ipureintro
          refine ⟨SymEnvValsAgreeOn_trans_sub hagr1
              (SymEnvValsAgreeOn_trans_sub hagr2 hagr3 (fun _ h => h) (fun _ h => h))
              (fun _ h => h) (fun _ h => h), ?_, ?_, ?_, ?_⟩
          · rw [hit1, ers_rep_pure_bind, hit2, ers_rep_pure_bind, hit3, ers_rep_pure_bind]
          · intro σ hlt
            exact (hlt3 σ (Nat.lt_of_lt_of_le hlt (Nat.le_trans hle_b hle_f))).trans
              ((hlt2 σ (Nat.lt_of_lt_of_le hlt hle_b)).trans (hlt1 σ hlt))
          · intro σ hge
            exact (hge3 σ hge).trans
              ((hge2 σ (Nat.le_trans hle_t hge)).trans (hge1 σ (Nat.le_trans hle_f (Nat.le_trans hle_t hge))))
          · intro env' hagr' hwin'
            have hagr'_2 : SymEnvValsAgreeOn Ω_0 env₂ env' :=
              SymEnvValsAgreeOn_trans_sub hagr3 hagr' (fun _ h => h) (fun _ h => h)
            have hagr'_1 : SymEnvValsAgreeOn Ω_0 env₁ env' :=
              SymEnvValsAgreeOn_trans_sub hagr2 hagr'_2 (fun _ h => h) (fun _ h => h)
            have hpur1' : it_b env' = pure env' := hpur1 env' hagr'_1 (fun σ h1 h2 =>
              (hwin' σ h1 (Nat.lt_of_lt_of_le h2 (Nat.le_trans hle_f hle_t))).trans
                ((hlt3 σ (Nat.lt_of_lt_of_le h2 hle_f)).trans (hlt2 σ h2)))
            have hpur2' : it_f env' = pure (env', a₂) := hpur2 env' hagr'_2 (fun σ h1 h2 =>
              (hwin' σ (Nat.le_trans hle_b h1) (Nat.lt_of_lt_of_le h2 hle_t)).trans (hlt3 σ h2))
            have hpur3' : it_t env' = pure (env', a₃) := hpur3 env' hagr' (fun σ h1 h2 =>
              hwin' σ (Nat.le_trans hle_b (Nat.le_trans hle_f h1)) h2)
            rw [hpur1', ers_rep_pure_bind, hpur2', ers_rep_pure_bind, hpur3', ers_rep_pure_bind]
        iexact Hφ
    refine ⟨hpl, fun {s₀ s₁ Ω Ω₁ op v τ it_op} hs₀ hop hnm env_exec Φ => ?_⟩
    dsimp only [EvalOperandAtRange] at hop
    cases hop with
    | move => simp [MiniRust.LLBC.Reg.Operand.isNonMoving] at hnm
    | constBool | constUInt | constSInt | constChar | constFn | constUnit | constRefGlobal | constStr =>
      rw [wpWith_pure]; iintro >Hφ; imodintro
      iexists env_exec, _; isplitr; · ipureintro; exact ⟨SymEnvValsAgreeOn_refl _ _, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
      iexact Hφ
    | copyStatic hexpr hbounds hres ht hsglob htyPl hcopyTy hfr hb =>
      rename_i s_pl _ _ _ _ _ entry σ_new
      simp only [MiniRust.LLBC.Reg.Operand.isNonMoving] at hnm
      have hle_pl : s₀ ≤ s_pl := EvalPlaceExprAtRange_le (n + 1) hexpr
      have hΩ_eq : Ω = Ω₁ := ((ers_evalPlaceAndOperandAtRange_nonMoving_state_eq (n + 1)).1 hexpr hnm).symm
      subst hΩ_eq
      iintro Hwp; irevert Hwp; dsimp only; rw [wpWith_bind_eq]; iintro Hwp
      imod (hpl hs₀ hexpr hnm env_exec _) $$ Hwp with ⟨%env₁, %⟨hagr1, hit1, hlt1, hge1, hpur1⟩, Hwp₁⟩
      irevert Hwp₁; rw [wpWith_pure]; iintro >Hφ; imodintro
      have hagr_tot : SymEnvValsAgreeOn Ω env_exec (env₁.insertVal σ_new entry.symTy entry.layer1) :=
        SymEnvValsAgreeOn_trans_sub hagr1
          ⟨fun σ hσ τ' => by
              have hne : σ ≠ σ_new := fun he => (SymState.SymFresh_iff_not_mem_allSyms Ω σ_new).mp hfr (he ▸ hσ)
              simp [SymExecEnv.insertVal, SymValEnv.insert, hne],
           fun _ _ _ => rfl, rfl⟩
          (fun _ h => h) (fun _ h => h)
      iexists (env₁.insertVal σ_new entry.symTy entry.layer1), entry.layer1
      isplitr
      · ipureintro
        refine ⟨hagr_tot, ?_, ?_, ?_, ?_⟩
        · rw [hit1, ers_rep_pure_bind]
        · intro σ hlt
          have hne : σ ≠ σ_new := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (Nat.le_trans hle_pl hb.1))
          exact (by simp [SymExecEnv.insertVal, SymValEnv.insert, hne] :
            (env₁.insertVal σ_new entry.symTy entry.layer1).vals.sym σ = env₁.vals.sym σ).trans (hlt1 σ hlt)
        · intro σ hge
          have hne : σ ≠ σ_new := Nat.ne_of_gt (Nat.lt_of_lt_of_le hb.2 hge)
          exact (by simp [SymExecEnv.insertVal, SymValEnv.insert, hne] :
            (env₁.insertVal σ_new entry.symTy entry.layer1).vals.sym σ = env₁.vals.sym σ).trans
            (hge1 σ (Nat.le_trans (Nat.le_trans hb.1 (Nat.le_of_lt hb.2)) hge))
        · intro env' hagr' hwin'
          have hagr'_1 : SymEnvValsAgreeOn Ω env₁ env' :=
            SymEnvValsAgreeOn_trans_sub
              (⟨fun σ hσ τ' => by
                  have hne : σ ≠ σ_new := fun he => (SymState.SymFresh_iff_not_mem_allSyms Ω σ_new).mp hfr (he ▸ hσ)
                  simp [SymExecEnv.insertVal, SymValEnv.insert, hne],
               fun _ _ _ => rfl, rfl⟩ :
                SymEnvValsAgreeOn Ω env₁ (env₁.insertVal σ_new entry.symTy entry.layer1))
              hagr' (fun _ h => h) (fun _ h => h)
          have hpur1' := hpur1 env' hagr'_1 (fun σ h1 h2 => by
            have hne : σ ≠ σ_new := Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 hb.1)
            exact (hwin' σ h1 (Nat.lt_of_lt_of_le h2 (Nat.le_trans hb.1 (Nat.le_of_lt hb.2)))).trans (by
              simp [SymExecEnv.insertVal, SymValEnv.insert, hne]))
          have hσ_eq : env'.vals.sym σ_new = (env₁.insertVal σ_new entry.symTy entry.layer1).vals.sym σ_new :=
            hwin' σ_new (Nat.le_trans hle_pl hb.1) hb.2
          have hins_eq : env'.insertVal σ_new entry.symTy entry.layer1 = env' := by
            cases env'; simp only [SymExecEnv.insertVal, SymExecEnv.mk.injEq]
            refine ⟨?_, trivial, trivial, trivial⟩; cases ‹SymValEnv sc.ctx›; simp only [SymValEnv.insert, SymValEnv.mk.injEq]
            refine ⟨?_, trivial⟩; funext σ' τ'
            by_cases he : σ' = σ_new
            · subst he; split
              · next hp =>
                have h2 := congrFun hσ_eq τ'
                simp only [SymExecEnv.insertVal, SymValEnv.insert] at h2
                split at h2
                · exact h2.symm
                · next hn => exact False.elim (hn ⟨trivial, hp.2⟩)
              · rfl
            · simp [he]
          rw [hpur1', ers_rep_pure_bind, hins_eq]
      iexact Hφ
    | copyDynStatic hexpr hbounds hres hstat hnotGlob htyPl hcopyTy hfr hb =>
      rename_i s_pl pl sp it_pl ℓ σ_new
      simp only [MiniRust.LLBC.Reg.Operand.isNonMoving] at hnm
      have hle_pl : s₀ ≤ s_pl := EvalPlaceExprAtRange_le (n + 1) hexpr
      have hΩ_eq : Ω = Ω₁ := ((ers_evalPlaceAndOperandAtRange_nonMoving_state_eq (n + 1)).1 hexpr hnm).symm
      subst hΩ_eq
      iintro Hwp; irevert Hwp; dsimp only; rw [wpWith_bind_eq]; iintro Hwp
      imod (hpl hs₀ hexpr hnm env_exec _) $$ Hwp with ⟨%env₁, %⟨hagr1, hit1, hlt1, hge1, hpur1⟩, Hwp₁⟩
      cases hst : env₁.vals.stat ℓ τ with
      | none =>
        irevert Hwp₁; iintro Hc
        imod wpWith_ub_elim_of_noUb (sc.MSpecs ci.γt) TermPost hNoUb "missing dynStatic loan val" _ $$ Hc with %hf
        exact False.elim hf
      | some a_d =>
        irevert Hwp₁; rw [wpWith_pure]; iintro >Hφ; imodintro
        have hmem_l : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr
          (Or.inr (Or.inr (Or.inl (Option.isSome_iff_exists.mpr ⟨τ, hstat⟩))))
        have hagr_tot : SymEnvValsAgreeOn Ω env_exec (env₁.insertVal σ_new τ a_d) :=
          SymEnvValsAgreeOn_trans_sub hagr1
            ⟨fun σ hσ τ' => by
                have hne : σ ≠ σ_new := fun he => (SymState.SymFresh_iff_not_mem_allSyms Ω σ_new).mp hfr (he ▸ hσ)
                simp [SymExecEnv.insertVal, SymValEnv.insert, hne],
             fun _ _ _ => rfl, rfl⟩
            (fun _ h => h) (fun _ h => h)
        iexists (env₁.insertVal σ_new τ a_d), a_d
        isplitr
        · ipureintro
          refine ⟨hagr_tot, ?_, ?_, ?_, ?_⟩
          · rw [hit1, ers_rep_pure_bind, hst]
          · intro σ hlt
            have hne : σ ≠ σ_new := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (Nat.le_trans hle_pl hb.1))
            exact (by simp [SymExecEnv.insertVal, SymValEnv.insert, hne] :
              (env₁.insertVal σ_new τ a_d).vals.sym σ = env₁.vals.sym σ).trans (hlt1 σ hlt)
          · intro σ hge
            have hne : σ ≠ σ_new := Nat.ne_of_gt (Nat.lt_of_lt_of_le hb.2 hge)
            exact (by simp [SymExecEnv.insertVal, SymValEnv.insert, hne] :
              (env₁.insertVal σ_new τ a_d).vals.sym σ = env₁.vals.sym σ).trans
              (hge1 σ (Nat.le_trans (Nat.le_trans hb.1 (Nat.le_of_lt hb.2)) hge))
          · intro env' hagr' hwin'
            have hagr'_1 : SymEnvValsAgreeOn Ω env₁ env' :=
              SymEnvValsAgreeOn_trans_sub
                (⟨fun σ hσ τ' => by
                    have hne : σ ≠ σ_new := fun he => (SymState.SymFresh_iff_not_mem_allSyms Ω σ_new).mp hfr (he ▸ hσ)
                    simp [SymExecEnv.insertVal, SymValEnv.insert, hne],
                 fun _ _ _ => rfl, rfl⟩ :
                  SymEnvValsAgreeOn Ω env₁ (env₁.insertVal σ_new τ a_d))
                hagr' (fun _ h => h) (fun _ h => h)
            have hpur1' := hpur1 env' hagr'_1 (fun σ h1 h2 => by
              have hne : σ ≠ σ_new := Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 hb.1)
              exact (hwin' σ h1 (Nat.lt_of_lt_of_le h2 (Nat.le_trans hb.1 (Nat.le_of_lt hb.2)))).trans (by
                simp [SymExecEnv.insertVal, SymValEnv.insert, hne]))
            have hst' : env'.vals.stat ℓ τ = some a_d := (hagr'_1.2.1 ℓ hmem_l τ).trans hst
            have hσ_eq : env'.vals.sym σ_new = (env₁.insertVal σ_new τ a_d).vals.sym σ_new :=
              hwin' σ_new (Nat.le_trans hle_pl hb.1) hb.2
            have hins_eq : env'.insertVal σ_new τ a_d = env' := by
              cases env'; simp only [SymExecEnv.insertVal, SymExecEnv.mk.injEq]
              refine ⟨?_, trivial, trivial, trivial⟩; cases ‹SymValEnv sc.ctx›; simp only [SymValEnv.insert, SymValEnv.mk.injEq]
              refine ⟨?_, trivial⟩; funext σ' τ'
              by_cases he : σ' = σ_new
              · subst he; split
                · next hp =>
                  have h2 := congrFun hσ_eq τ'
                  simp only [SymExecEnv.insertVal, SymValEnv.insert] at h2
                  split at h2
                  · exact h2.symm
                  · next hn => exact False.elim (hn ⟨trivial, hp.2⟩)
                · rfl
              · simp [he]
            rw [hpur1', ers_rep_pure_bind, hst']; dsimp only; rw [hins_eq]
        iexact Hφ
    | copy valOf hexpr hbounds hres hread htyPl hnoL hnoMut hnoBot hcopyTy hrefresh hval =>
      rename_i s_pl pl sp it_pl t v_src ns_op u_op
      simp only [MiniRust.LLBC.Reg.Operand.isNonMoving] at hnm
      have hle_pl : s₀ ≤ s_pl := EvalPlaceExprAtRange_le (n + 1) hexpr
      have hb_ref := hrefresh.bounds
      have hΩ_eq : Ω = Ω₁ := ((ers_evalPlaceAndOperandAtRange_nonMoving_state_eq (n + 1)).1 hexpr hnm).symm
      subst hΩ_eq
      iintro Hwp; irevert Hwp; dsimp only; rw [wpWith_bind_eq]; iintro Hwp
      imod (hpl hs₀ hexpr hnm env_exec _) $$ Hwp with ⟨%env₁, %⟨hagr1, hit1, hlt1, hge1, hpur1⟩, Hwp₁⟩
      cases hvo : valOf env₁ with
      | none =>
        irevert Hwp₁; iintro Hc
        imod wpWith_ub_elim_of_noUb (sc.MSpecs ci.γt) TermPost hNoUb "missing sym val" _ $$ Hc with %hf
        exact False.elim hf
      | some a_op =>
        irevert Hwp₁; rw [wpWith_pure]; iintro >Hφ; imodintro
        have hagr_u : SymEnvValsAgreeOn Ω env₁ (env₁.withVals u_op) :=
          ⟨fun σ hσ τ' => by
              have hlt_s := Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms Ω σ hσ) (Nat.le_trans hs₀ hle_pl)
              have hnm_op : σ ∉ ns_op := fun hm => Nat.not_lt_of_ge (hb_ref.2 σ hm).1 hlt_s
              exact ers_refreshCopyValRange_preserves_ne.1 hrefresh env₁.vals σ τ' hnm_op,
           fun ℓ _ _ => by simp [SymExecEnv.withVals, ers_refreshCopyValRange_stat_eq.1 hrefresh], rfl⟩
        have hagr_tot : SymEnvValsAgreeOn Ω env_exec (env₁.withVals u_op) :=
          SymEnvValsAgreeOn_trans_sub hagr1 hagr_u (fun _ h => h) (fun _ h => h)
        iexists (env₁.withVals u_op), a_op
        isplitr
        · ipureintro
          refine ⟨hagr_tot, ?_, ?_, ?_, ?_⟩
          · rw [hit1, ers_rep_pure_bind, hvo]
          · intro σ hlt
            have hnm_op : σ ∉ ns_op := fun hm => Nat.not_lt_of_ge (hb_ref.2 σ hm).1 (Nat.lt_of_lt_of_le hlt hle_pl)
            exact funext fun τ' => Eq.trans (ers_refreshCopyValRange_preserves_ne.1 hrefresh env₁.vals σ τ' hnm_op) (congrFun (hlt1 σ hlt) τ')
          · intro σ hge
            have hnm_op : σ ∉ ns_op := fun hm => Nat.not_lt_of_ge hge (hb_ref.2 σ hm).2
            exact funext fun τ' => Eq.trans (ers_refreshCopyValRange_preserves_ne.1 hrefresh env₁.vals σ τ' hnm_op)
              (congrFun (hge1 σ (Nat.le_trans hb_ref.1 hge)) τ')
          · intro env' hagr' hwin'
            have hagr'_1 : SymEnvValsAgreeOn Ω env₁ env' :=
              SymEnvValsAgreeOn_trans_sub hagr_u hagr' (fun _ h => h) (fun _ h => h)
            have hpur1' := hpur1 env' hagr'_1 (fun σ h1 h2 => by
              have hnm_op : σ ∉ ns_op := fun hm => Nat.not_lt_of_ge (hb_ref.2 σ hm).1 h2
              exact funext fun τ' => Eq.trans (congrFun (hwin' σ h1 (Nat.lt_of_lt_of_le h2 hb_ref.1)) τ')
                (ers_refreshCopyValRange_preserves_ne.1 hrefresh env₁.vals σ τ' hnm_op))
            have hev_a₁ : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env₁.vals v_src τ a_op :=
              (hval env₁ a_op).mp hvo
            have hsub_v := ers_readTargetVal_syms_sub_allSyms hread
            have hev_a' : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env'.vals v_src τ a_op :=
              ers_evalSymVal_congr_env hagr'_1.1 hagr'_1.2.1 hsub_v hev_a₁
            have hvo' : valOf env' = some a_op := (hval env' a_op).mpr hev_a'
            have hidem : env'.withVals u_op = env' := by
              cases env'; simp only [SymExecEnv.withVals, SymExecEnv.mk.injEq]; refine ⟨?_, trivial, trivial, trivial⟩
              exact ers_refreshCopyValRange_withVals_idem.1 hrefresh
                (fun σ hc => SymState.freshSym_gt_allSyms Ω σ (hsub_v σ hc))
                (Nat.le_trans hs₀ hle_pl) env₁.vals ‹SymValEnv sc.ctx›
                (fun σ hc τ' => hagr'_1.1 σ (hsub_v σ hc) τ')
                (fun σ hm τ' => congrFun (hwin' σ (Nat.le_trans hle_pl (hb_ref.2 σ hm).1) (hb_ref.2 σ hm).2) τ')
            rw [hpur1', ers_rep_pure_bind, hvo', hidem]
        iexact Hφ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_symVal_containsSym_refresh_lt
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {s_next : SymId} :
    (∀ {s_a s_b : SymId} {a b : SymVal} {ns : List SymId} {u : SymValEnv ctx → SymValEnv ctx},
      RefreshCopyValRange krate ctx Ω s_a s_b a b ns u → s_b ≤ s_next →
      (∀ σ, a.containsSym σ = true → σ < s_next) →
      ∀ σ, b.containsSym σ = true → σ < s_next) ∧
    (∀ {s_a s_b : SymId} {as' bs' : List SymVal} {ns : List SymId} {u : SymValEnv ctx → SymValEnv ctx},
      RefreshCopyValListRange krate ctx Ω s_a s_b as' bs' ns u → s_b ≤ s_next →
      (∀ a ∈ as', ∀ σ, a.containsSym σ = true → σ < s_next) →
      ∀ b ∈ bs', ∀ σ, b.containsSym σ = true → σ < s_next) := by
  refine ers_refreshCopyValRange_recBoth
    (motive_1 := fun s_a s_b a b _ _ _ =>
      s_b ≤ s_next → (∀ σ, a.containsSym σ = true → σ < s_next) →
      ∀ σ, b.containsSym σ = true → σ < s_next)
    (motive_2 := fun s_a s_b as' bs' _ _ _ =>
      s_b ≤ s_next → (∀ a ∈ as', ∀ σ, a.containsSym σ = true → σ < s_next) →
      ∀ b ∈ bs', ∀ σ, b.containsSym σ = true → σ < s_next)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ hlt σ hc; exact hlt σ hc
  · intro _ _ _ _ _ _ hbd hsb _ σ hc
    simp only [SymVal.containsSym, beq_iff_eq] at hc; subst hc
    exact Nat.lt_of_lt_of_le hbd.2 hsb
  · intro _ _ _ _ _ _ _ ih hsb hlt σ hc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨b, hb_m, hbc⟩
    refine ih hsb (fun a ha σ' hc' => hlt σ' ?_) b hb_m σ hbc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨a, ha, hc'⟩
  · intro _ _ _ _ _ _ _ _ _ _ ih hsb hlt σ hc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨b, hb_m, hbc⟩
    refine ih hsb (fun a ha σ' hc' => hlt σ' ?_) b hb_m σ hbc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨a, ha, hc'⟩
  · intro _ _ _ _ _ _ _ _ ih hsb hlt σ hc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨b, hb_m, hbc⟩
    refine ih hsb (fun a ha σ' hc' => hlt σ' ?_) b hb_m σ hbc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨a, ha, hc'⟩
  · intro _ _ _ _ _ b hm; cases hm
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hr2 ih1 ih2 hsb hlt b hm σ hc
    have b2 := hr2.bounds
    rcases List.mem_cons.mp hm with rfl | htl
    · exact ih1 (Nat.le_trans b2.1 hsb) (hlt _ (.head _)) σ hc
    · exact ih2 hsb (fun a ha => hlt a (.tail _ ha)) b htl σ hc

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_hasExactSymBinding_sym_eq {σ σ₀ : SymId} {τ τ₀ : SymTy}
    (h : SymVal.hasExactSymBinding σ τ (.sym σ₀ τ₀) = true) : σ = σ₀ ∧ τ = τ₀ := by
  simp [SymVal.hasExactSymBinding] at h; exact h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_hasExactSymBinding_imp_containsSym {σ : SymId} {τ : SymTy} :
    ∀ v : SymVal, v.hasExactSymBinding σ τ = true → v.containsSym σ = true
  | .sym σ' τ', h => by
    simp [SymVal.hasExactSymBinding] at h; simp [SymVal.containsSym, h.1]
  | .symB σ' τ', h => by
    simp [SymVal.hasExactSymBinding] at h; simp [SymVal.containsSym, h.1]
  | .borrowMut _ inner, h | .loanShr _ inner, h | .box inner, h => by
    simpa [SymVal.containsSym] using ers_hasExactSymBinding_imp_containsSym inner
      (by simpa [SymVal.hasExactSymBinding] using h)
  | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
    simp only [SymVal.hasExactSymBinding, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hfb⟩
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨f, hf, ers_hasExactSymBinding_imp_containsSym f hfb⟩
  | .bool _, h | .int _ _, h | .char _, h | .fnDef _, h | .boxDerefPtr _ _, h
  | .bot _, h | .ignored _, h | .loanMut _ _, h | .borrowShr _ _, h
  | .borrowRes _ _, h | .borrowFake _, h => by simp [SymVal.hasExactSymBinding] at h

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_bigSepL2_snoc {α β : Type} (Ψ : α → β → IProp GF) :
    ∀ (xs : List α) (ys : List β) (x : α) (y : β),
      ([∗list] a; b ∈ xs; ys, Ψ a b) -∗ Ψ x y -∗
      ([∗list] a; b ∈ xs ++ [x]; ys ++ [y], Ψ a b)
  | [], [], x, y => by
    iintro Hnil Hxy; simp only [List.nil_append]
    iapply BigSepL2.bigSepL2_cons.mpr
    isplitl [Hxy]
    · iexact Hxy
    · iexact Hnil
  | [], _ :: _, _, _ => by iintro H _; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
  | _ :: _, [], _, _ => by iintro H _; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
  | _ :: xs, _ :: ys, x, y => by
    iintro H Hxy
    icases BigSepL2.bigSepL2_cons.mp $$ H with ⟨Hab, Hrest⟩
    ihave Htl := ers_bigSepL2_snoc Ψ xs ys x y $$ Hrest Hxy
    simp only [List.cons_append]
    iapply BigSepL2.bigSepL2_cons.mpr
    isplitl [Hab]
    · iexact Hab
    · iexact Htl

private theorem ers_repeatCopy_step_pl_pure
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T))
    {s₀ s_pl : SymId} {Ω : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_pl Ω pl sp Ω it_pl)
    (env_pl : SymExecEnv sc.ctx)
    (hit_pl : it_pl env_exec = pure env_pl) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (CharonSimInv sc ci TermPost extPin fr Ω env_pl extHook) := by
  iintro Hsim'
  ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
  have hwp_p : ⊢@{IProp GF}
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) (fun e => iprop(⌜e = env_pl⌝)) := by
    rw [hit_pl, wpWith_pure]; imodintro; ipureintro; rfl
  ihave Hwp_p := hwp_p
  ihave Hupd := evalPlace_pending_itree_lupd hwf hstab [] fr env_exec hs₀ hexpr
    (fun e => iprop(⌜e = env_pl⌝)) $$ HsimP Hwp_p
  iapply LUpd_mono ctx.κ ci.γt ci.γf $$ [] Hupd
  iintro ⟨%env_pl', %_, %heq_pl, HsimP'⟩
  subst heq_pl
  iapply (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_pl' extHook).mp
  iexact HsimP'

private theorem ers_repeatCopy_const_loop
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {Ω : SymState} (env_exec : SymExecEnv sc.ctx)
    {op : MiniRust.LLBC.Reg.Operand} {v : SymVal} {τ : SymTy}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ)}
    {a_c : sc.ctx.carrier τ}
    (hit_c : it_op = fun env => pure (env, a_c))
    (hc : ∀ s_a s_b, s_a ≤ s_b →
      EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s_a s_b Ω op v τ Ω it_op)
    (hnb_v : boxDerefPtrPlacesInVal v = [])
    (hop_ast : fdOperandAstWf krate fd sc.ctx.aliasFuel op = true) :
    ∀ (k : Nat) (ms : List ValueExpr) (pending : List (PendingEntry T))
      (env_cur : SymExecEnv sc.ctx) (Φ_cur : List MrValue → IProp GF),
      ms.length = k →
      (∀ m ∈ ms, ∃ e, OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase e ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv e m) →
      pending.map Prod.fst = List.replicate pending.length v →
      pending.map (fun e => e.2.1) = List.replicate pending.length τ →
      SymEnvValsAgreeOn Ω env_exec env_cur →
      env_cur.vals.stat = env_exec.vals.stat →
      env_cur.backs = env_exec.backs →
      env_cur.innerOrigin = env_exec.innerOrigin →
      env_cur.usedOrigins = env_exec.usedOrigins →
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_cur extHook -∗
      ([∗list] mv; ty_mr ∈ pending.map (fun e => e.2.2.1); pending.map (fun e => e.2.2.2),
        val_valid T pc.env mv ty_mr) -∗
      (∀ (env_fin : SymExecEnv sc.ctx) (triples_sfx : List (PendingEntry T)),
        let triples := pending ++ triples_sfx
        iprop(⌜triples.map Prod.fst = List.replicate (pending.length + k) v ∧
          triples.map (fun e => e.2.1) = List.replicate (pending.length + k) τ ∧
          triples.length = pending.length + k ∧
          SymEnvValsAgreeOn Ω env_fin env_exec ∧
          env_exec.vals.stat = env_fin.vals.stat ∧
          env_exec.backs = env_fin.backs ∧
          env_exec.innerOrigin = env_fin.innerOrigin ∧
          env_exec.usedOrigins = env_fin.usedOrigins⌝ -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω triples env_fin extHook -∗
        ([∗list] mv; ty_mr ∈ triples.map (fun e => e.2.2.1); triples.map (fun e => e.2.2.2),
          val_valid T pc.env mv ty_mr) -∗
        Φ_cur (triples_sfx.map (fun e => e.2.2.1)))) -∗
      LValListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th ms Φ_cur := by
  intro k ms
  induction ms generalizing k with
  | nil =>
    intro pending env_cur Φ_cur hlen _ hm1 hm2 hagr hst hb hi hu
    cases hlen
    iintro HsimP HvvL Hdone
    iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (Φ := fun mvs => iprop(⌜mvs = []⌝)))
      $$ [HsimP HvvL Hdone] []
    · iintro %_vals %heq_nil; subst heq_nil
      ihave Hdone' := Hdone $$ %env_cur %(@List.nil (PendingEntry T))
      irevert Hdone'; simp only [List.append_nil, List.map_nil]; iintro Hdone'
      iapply Hdone' $$ [] HsimP HvvL
      ipureintro
      exact ⟨hm1, hm2, rfl,
        ⟨fun σ hσ τ' => (hagr.1 σ hσ τ').symm, fun ℓ hℓ τ' => (hagr.2.1 ℓ hℓ τ').symm, hagr.2.2.symm⟩,
        hst.symm, hb.symm, hi.symm, hu.symm⟩
    · iapply LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid th; itrivial
  | cons m ms ih =>
    intro pending env_cur Φ_cur hlen hms hm1 hm2 hagr hst hb hi hu
    cases k with
    | zero => cases hlen
    | succ k' =>
      have hlen' : ms.length = k' := by simpa using hlen
      obtain ⟨e, hop_l, hvi_m⟩ := hms m (.head _)
      have h_fr_p : (pushPendingAnons Ω (pending.map Prod.fst)).freshSym ≤
          (pushPendingAnons Ω (pending.map Prod.fst)).freshSym := Nat.le_refl _
      have hop_cur := hc _ _ (Nat.le_refl (pushPendingAnons Ω (pending.map Prod.fst)).freshSym)
      iintro HsimP HvvL Hdone
      irevert HsimP HvvL Hdone
      refine ers_rep_pack3 (LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
        _root_.MiniRust.Iris.NoErrPost ci.tid (F₂ := ci.entryMask) th m ms Φ_cur _ ?_)
      iintro ⟨HsimP, HvvL, Hdone⟩
      iapply evalOperandRange_pending_sound hwf hstab pending fr th hth env_cur h_fr_p
        hop_cur hop_ast hop_l hvi_m _ (fun p => iprop(⌜p = (env_cur, a_c)⌝))
        (hpend_box := Or.inl (fun w hw => by rw [hm1] at hw; rcases List.mem_replicate.mp hw with ⟨_, rfl⟩; exact hnb_v))
        $$ [HsimP] [] [HvvL Hdone]
      · iexact HsimP
      · rw [hit_c, wpWith_pure]; imodintro; ipureintro; rfl
      · iintro %env_1 %a_1 %mv_1 %ty_1 %⟨hagr1, _, _⟩ %heq_1 Hsim_1 #Hvv_1
        cases heq_1
        have hagr_1' : SymEnvValsAgreeOn Ω env_exec env_cur :=
          SymEnvValsAgreeOn_trans_sub hagr
            (SymEnvValsAgreeOn_mono_state hagr1
              (fun _ h => (pushPendingAnons_allSyms_allLoans_sub_base Ω _).1 _ h)
              (fun _ h => (pushPendingAnons_allSyms_allLoans_sub_base Ω _).2 _ h))
            (fun _ h => h) (fun _ h => h)
        have hm1' : (pending ++ [(v, τ, mv_1, ty_1)]).map Prod.fst =
            List.replicate (pending ++ [(v, τ, mv_1, ty_1)]).length v := by
          simp [List.map_append, hm1, ers_replicate_append_singleton]
        have hm2' : (pending ++ [(v, τ, mv_1, ty_1)]).map (fun e => e.2.1) =
            List.replicate (pending ++ [(v, τ, mv_1, ty_1)]).length τ := by
          simp [List.map_append, hm2, ers_replicate_append_singleton]
        ihave Hvv_app := ers_bigSepL2_snoc (fun mv ty => val_valid T pc.env mv ty)
          (pending.map (fun e => e.2.2.1)) (pending.map (fun e => e.2.2.2)) mv_1 ty_1 $$ HvvL Hvv_1
        have hmap1 : (pending ++ [(v, τ, mv_1, ty_1)]).map (fun e => e.2.2.1) =
            pending.map (fun e => e.2.2.1) ++ [mv_1] := by simp
        have hmap2 : (pending ++ [(v, τ, mv_1, ty_1)]).map (fun e => e.2.2.2) =
            pending.map (fun e => e.2.2.2) ++ [ty_1] := by simp
        irevert Hvv_app; rw [← hmap1, ← hmap2]; iintro Hvv_app
        iapply ih k' (pending ++ [(v, τ, mv_1, ty_1)]) env_cur (fun mvs => Φ_cur (mv_1 :: mvs))
          hlen' (fun m_x hm_x => hms m_x (.tail _ hm_x))
          hm1' hm2' hagr_1' hst hb hi hu $$ Hsim_1 Hvv_app
        iintro %env_fin %triples_sfx %⟨hp1, hp2, hp3, hpf1, hpf2, hpf3, hpf4, hpf5⟩ Hsim_fin Hvv_fin
        ihave Hdone' := Hdone $$ %env_fin %((v, τ, mv_1, ty_1) :: triples_sfx)
        irevert Hdone' Hsim_fin Hvv_fin
        simp only [List.append_assoc, List.singleton_append, List.map_cons]
        iintro Hdone' Hsim_fin Hvv_fin
        iapply Hdone' $$ [] Hsim_fin Hvv_fin
        ipureintro
        simp only [List.append_assoc, List.singleton_append] at hp1 hp2 hp3 ⊢
        exact ⟨by simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1] using hp1,
          by simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1] using hp2,
          by simpa [Nat.add_assoc, Nat.add_comm 1] using hp3, hpf1, hpf2, hpf3, hpf4, hpf5⟩

private theorem ers_repeatCopy_copyStatic_loop
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_pl s_op s₁ : SymId} {Ω : SymState} {m_depth : Nat}
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {t : SymReadTarget} {gid : GlobalDeclId}
    {entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd sc.ctx} {σ_op : SymId}
    (_hs₀ : Ω.freshSym ≤ s₀) (hs_op_le : Ω.freshSym ≤ s_op)
    (hexpr : EvalPlaceExprAtRange krate sc.ctx sc.sglobSig sc.opaqueAdts (m_depth + 1) s₀ s_pl Ω pl sp Ω it_pl)
    (hbounds : PlaceBoundsOk Ω sp) (hres : ResolvePlaceRead Ω sp t)
    (ht : (t = .staticLoan entry.loanId entry.symTy [] ∧ Ω.getStaticLoan? entry.loanId = some entry.symTy) ∨
      t = .global gid [])
    (hsglob : sc.sglobSig gid = some entry)
    (htyPl : ∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ entry.symTy.eqUpToRegions ty_pl = true)
    (hcopyTy : entry.symTy.isCopyable krate sc.opaqueAdts sc.ctx = true)
    (hfr : Ω.SymFresh σ_op) (hb : s_pl ≤ σ_op ∧ σ_op < s_op)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (env_pl : SymExecEnv sc.ctx)
    (hpur1 : ∀ env', SymEnvValsAgreeOn Ω env_pl env' →
      (∀ σ, s₀ ≤ σ → σ < s_pl → env'.vals.sym σ = env_pl.vals.sym σ) → it_pl env' = pure env') :
    ∀ (k : Nat) (ms : List ValueExpr) (s_cur : SymId)
      (vs_done vs_rem : List SymVal) (ns_rem : List SymId)
      (upd_done upd_rem : SymValEnv sc.ctx → SymValEnv sc.ctx)
      (pending : List (PendingEntry T)) (env_cur : SymExecEnv sc.ctx)
      (Φ_cur : List MrValue → IProp GF),
      s_op ≤ s_cur →
      ms.length = k →
      (∀ m ∈ ms, ∃ e, OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Copy pl.erase) e ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv e m) →
      RefreshCopyValListRange krate sc.ctx Ω s_cur s₁ (List.replicate k (.sym σ_op entry.symTy))
        vs_rem ns_rem upd_rem →
      (pushPendingAnons Ω vs_done).freshSym ≤ s_cur →
      pending.map Prod.fst = vs_done →
      pending.map (fun e => e.2.1) = List.replicate pending.length entry.symTy →
      pending.length = vs_done.length →
      (∀ w ∈ vs_done, ∃ σ_w, w = .sym σ_w entry.symTy ∧ s_op ≤ σ_w ∧ σ_w < s_cur) →
      (∀ (Γ : SymValEnv sc.ctx) τ', (upd_done Γ) σ_op τ' = Γ σ_op τ') →
      (∀ (Γ : SymValEnv sc.ctx) σ, σ ∈ Ω.allSyms → ∀ τ', (upd_done Γ) σ τ' = Γ σ τ') →
      (∀ (Γ : SymValEnv sc.ctx), (upd_done Γ).stat = Γ.stat) →
      SymEnvValsAgreeOn Ω env_pl env_cur →
      (∀ σ, s₀ ≤ σ → σ < s_pl → env_cur.vals.sym σ = env_pl.vals.sym σ) →
      (∀ σ τ', (∃ w ∈ vs_done, w.hasExactSymBinding σ τ' = true) →
        env_cur.vals.sym σ τ' = ((env_pl.insertVal σ_op entry.symTy entry.layer1).withVals upd_done).vals.sym σ τ') →
      env_cur.vals.stat = env_pl.vals.stat →
      env_cur.backs = env_pl.backs →
      env_cur.innerOrigin = env_pl.innerOrigin →
      env_cur.usedOrigins = env_pl.usedOrigins →
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_cur extHook -∗
      ([∗list] mv; ty_mr ∈ pending.map (fun e => e.2.2.1); pending.map (fun e => e.2.2.2),
        val_valid T pc.env mv ty_mr) -∗
      (∀ (env_fin : SymExecEnv sc.ctx) (triples_sfx : List (PendingEntry T)),
        let triples := pending ++ triples_sfx
        let env_base := env_pl.insertVal σ_op entry.symTy entry.layer1
        let env_out := env_base.withVals (upd_rem ∘ upd_done)
        iprop(⌜triples.map Prod.fst = vs_done ++ vs_rem ∧
          triples.map (fun e => e.2.1) = List.replicate (pending.length + k) entry.symTy ∧
          triples.length = pending.length + k ∧
          SymEnvValsAgreeOn Ω env_fin env_out ∧
          (∀ σ τ', (∃ w ∈ vs_done ++ vs_rem, w.hasExactSymBinding σ τ' = true) →
            env_out.vals.sym σ τ' = env_fin.vals.sym σ τ') ∧
          (∀ w ∈ vs_done ++ vs_rem, ∃ σ_w, w = .sym σ_w entry.symTy) ∧
          env_out.vals.stat = env_fin.vals.stat ∧
          env_out.backs = env_fin.backs ∧
          env_out.innerOrigin = env_fin.innerOrigin ∧
          env_out.usedOrigins = env_fin.usedOrigins⌝ -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω triples env_fin extHook -∗
        ([∗list] mv; ty_mr ∈ triples.map (fun e => e.2.2.1); triples.map (fun e => e.2.2.2),
          val_valid T pc.env mv ty_mr) -∗
        Φ_cur (triples_sfx.map (fun e => e.2.2.1)))) -∗
      LValListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th ms Φ_cur := by
  intro k ms
  induction ms generalizing k with
  | nil =>
    intro s_cur vs_done vs_rem ns_rem upd_done upd_rem pending env_cur Φ_cur
      _ hlen _ hr _ hm1 hm2 _ hbound _ hupd_all hupd_stat hagr _ hexact hst hb_c hi hu
    cases hlen; cases hr with | nil =>
    iintro HsimP HvvL Hdone
    iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (Φ := fun mvs => iprop(⌜mvs = []⌝)))
      $$ [HsimP HvvL Hdone] []
    · iintro %_vals %heq_nil; subst heq_nil
      ihave Hdone' := Hdone $$ %env_cur %(@List.nil (PendingEntry T))
      irevert Hdone'; simp only [List.append_nil, List.map_nil, Function.id_comp]; iintro Hdone'
      iapply Hdone' $$ [] HsimP HvvL
      ipureintro
      have hagr_tot : SymEnvValsAgreeOn Ω env_cur ((env_pl.insertVal σ_op entry.symTy entry.layer1).withVals upd_done) :=
        SymEnvValsAgreeOn_trans_sub
          ⟨fun σ hσ τ' => (hagr.1 σ hσ τ').symm, fun ℓ hℓ τ' => (hagr.2.1 ℓ hℓ τ').symm, hagr.2.2.symm⟩
          ⟨fun σ hσ τ' => by
              have hne : σ ≠ σ_op := fun he => (SymState.SymFresh_iff_not_mem_allSyms Ω σ_op).mp hfr (he ▸ hσ)
              have h1 : (upd_done (env_pl.insertVal σ_op entry.symTy entry.layer1).vals).sym σ τ' =
                  (env_pl.insertVal σ_op entry.symTy entry.layer1).vals.sym σ τ' :=
                hupd_all _ σ hσ τ'
              rw [SymExecEnv.withVals, h1]
              simp [SymExecEnv.insertVal, SymValEnv.insert, hne],
           fun ℓ _ _ => by simp [SymExecEnv.withVals, hupd_stat, SymExecEnv.insertVal], rfl⟩
          (fun _ h => h) (fun _ h => h)
      refine ⟨hm1, hm2, rfl, hagr_tot, fun σ τ' hex => ?_,
        fun w hw => let ⟨σ_w, he, _⟩ := hbound w hw; ⟨σ_w, he⟩,
        by simp only [SymExecEnv.withVals, hupd_stat, SymExecEnv.insertVal]; exact hst.symm,
        hb_c.symm, hi.symm, hu.symm⟩
      exact (hexact σ τ' hex).symm
    · iapply LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid th; itrivial
  | cons m ms ih =>
    intro s_cur vs_done vs_rem ns_rem upd_done upd_rem pending env_cur Φ_cur
      hle_op hlen hms hr hfr_done hm1 hm2 hlen_p hbound hupd_op hupd_all hupd_stat hagr hwin hexact hst hb_c hi hu
    cases k with
    | zero => cases hlen
    | succ k' =>
      have hlen' : ms.length = k' := by simpa using hlen
      cases hr with
      | cons hr_i hr_r =>
        rename_i s_m v_i vs_r ns_i ns_r u_i u_r
        cases hr_i with
        | leafPlain _ hl => simp at hl
        | sym hfr_i hb_i =>
          rename_i σ_i
          have hfr_p : (pushPendingAnons Ω (pending.map Prod.fst)).SymFresh σ_i := by
            rw [hm1]; exact symFresh_of_freshSym_le (Nat.le_trans hfr_done hb_i.1)
          have hfresh_pl : ∀ σ, s₀ ≤ σ → σ < s_pl → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false := by
            intro σ h1 h2 w hw; rw [hm1] at hw
            obtain ⟨σ_w, rfl, hlo, _⟩ := hbound w hw
            simp only [SymVal.containsSym, beq_eq_false_iff_ne]
            exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 (Nat.le_trans hb.1 (Nat.le_trans (Nat.le_of_lt hb.2) hlo)))
          obtain ⟨e, hop_l, hvi_m⟩ := hms m (.head _)
          have hit_cur_pl : it_pl env_cur = pure env_cur := hpur1 env_cur hagr hwin
          iintro HsimP HvvL Hdone
          irevert HsimP HvvL Hdone
          refine ers_rep_pack3 (LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
            _root_.MiniRust.Iris.NoErrPost ci.tid (F₂ := ci.entryMask) th m ms Φ_cur _ ?_)
          iintro ⟨HsimP, HvvL, Hdone⟩
          iapply evalOperand_copyStatic_pending_sound hwf hstab pending fr th hth env_cur
            ⟨m_depth + 1, hexpr⟩ hfresh_pl hbounds hres ht hsglob htyPl hcopyTy hfr_p hpl_ast hop_l hvi_m
            _ (fun p => iprop(⌜p = (env_cur.insertVal σ_i entry.symTy entry.layer1, entry.layer1)⌝))
            $$ [HsimP] [] [HvvL Hdone]
          · iexact HsimP
          · rw [hit_cur_pl, ers_rep_pure_bind, wpWith_pure]; imodintro; ipureintro; rfl
          · iintro %env_1 %a_1 %mv_1 %ty_1 %⟨_, _, _⟩ %heq_1 Hsim_1 #Hvv_1
            cases heq_1
            have hne_i_pl : ∀ σ, s₀ ≤ σ → σ < s_pl → σ ≠ σ_i := fun σ _ h2 =>
              Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 (Nat.le_trans hb.1 (Nat.le_trans (Nat.le_of_lt hb.2) (Nat.le_trans hle_op hb_i.1))))
            have hagr_1 : SymEnvValsAgreeOn Ω env_pl (env_cur.insertVal σ_i entry.symTy entry.layer1) :=
              SymEnvValsAgreeOn_trans_sub hagr
                ⟨fun σ hσ τ' => by
                    have hne : σ ≠ σ_i := fun he => (SymState.SymFresh_iff_not_mem_allSyms Ω σ_i).mp hfr_i (he ▸ hσ)
                    simp [SymExecEnv.insertVal, SymValEnv.insert, hne],
                 fun _ _ _ => rfl, rfl⟩
                (fun _ h => h) (fun _ h => h)
            have hwin_1 : ∀ σ, s₀ ≤ σ → σ < s_pl →
                (env_cur.insertVal σ_i entry.symTy entry.layer1).vals.sym σ = env_pl.vals.sym σ := by
              intro σ h1 h2; have hne := hne_i_pl σ h1 h2
              exact (by simp [SymExecEnv.insertVal, SymValEnv.insert, hne] :
                (env_cur.insertVal σ_i entry.symTy entry.layer1).vals.sym σ = env_cur.vals.sym σ).trans
                (hwin σ h1 h2)
            have hfr_done' : (pushPendingAnons Ω (vs_done ++ [SymVal.sym σ_i entry.symTy])).freshSym ≤ s_m := by
              rw [pushPendingAnons_append, pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon]
              refine freshSym_le_of_all_lt (Nat.le_trans (freshSym_pos Ω) (Nat.le_trans hs_op_le (Nat.le_trans hle_op (Nat.le_trans hb_i.1 (Nat.le_of_lt hb_i.2))))) ?_
              intro σ hσ; rw [mem_allSyms_iff_containsSym] at hσ
              rcases hσ with ⟨x, w, hx, hwc⟩ | ⟨u, w, hu, hwc⟩ | ⟨A, hA, hAc⟩
              · rw [SymState.getLocal?_setAnon] at hx
                exact Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inl ⟨x, w, hx, hwc⟩)))
                  (Nat.le_trans hfr_done (Nat.le_trans hb_i.1 (Nat.le_of_lt hb_i.2)))
              · by_cases hu_eq : u = (pushPendingAnons Ω vs_done).freshAnon
                · subst hu_eq; rw [SymState.getAnon?_setAnon_self] at hu; cases hu
                  simp only [SymVal.containsSym, beq_iff_eq] at hwc; subst hwc; exact hb_i.2
                · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hu_eq)] at hu
                  exact Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inr (Or.inl ⟨u, w, hu, hwc⟩))))
                    (Nat.le_trans hfr_done (Nat.le_trans hb_i.1 (Nat.le_of_lt hb_i.2)))
              · rw [SymState.setAnon_abs] at hA
                exact Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inr (Or.inr ⟨A, hA, hAc⟩))))
                  (Nat.le_trans hfr_done (Nat.le_trans hb_i.1 (Nat.le_of_lt hb_i.2)))
            have hexact_1 : ∀ σ τ', (∃ w ∈ vs_done ++ [SymVal.sym σ_i entry.symTy], w.hasExactSymBinding σ τ' = true) →
                (env_cur.insertVal σ_i entry.symTy entry.layer1).vals.sym σ τ' =
                  ((env_pl.insertVal σ_op entry.symTy entry.layer1).withVals
                    ((fun Γ => Γ.aliasSymTyped σ_op entry.symTy σ_i) ∘ upd_done)).vals.sym σ τ' := by
              intro σ τ' ⟨w, hw, hbw⟩
              rcases List.mem_append.mp hw with hw_d | hw_n
              · obtain ⟨σ_w, rfl, hlo, hhi⟩ := hbound w hw_d
                obtain ⟨rfl, rfl⟩ := ers_hasExactSymBinding_sym_eq hbw
                have hne_wi : σ ≠ σ_i := Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi hb_i.1)
                have heq_prev := hexact σ entry.symTy ⟨.sym σ entry.symTy, hw_d, by simp [SymVal.hasExactSymBinding]⟩
                have h_ins_ne : (env_cur.insertVal σ_i entry.symTy entry.layer1).vals.sym σ entry.symTy =
                    env_cur.vals.sym σ entry.symTy := by simp [SymExecEnv.insertVal, SymValEnv.insert, hne_wi]
                rw [h_ins_ne, heq_prev]
                simp only [SymExecEnv.withVals, Function.comp_def]
                rw [ers_aliasSymTyped_eq_if]
                simp only [beq_false_of_ne hne_wi, Bool.false_eq_true, ↓reduceIte]
              · simp only [List.mem_singleton] at hw_n; subst hw_n
                obtain ⟨rfl, rfl⟩ := ers_hasExactSymBinding_sym_eq hbw
                simp only [SymExecEnv.insertVal, SymValEnv.insert, SymExecEnv.withVals, Function.comp_def]
                rw [ers_aliasSymTyped_eq_if]
                simp only [beq_self_eq_true, ↓reduceIte, ersAliasTyMatch, SymTy.eqUpToErasedRegions, Bool.true_or]
                rw [hupd_op]
                dsimp only [SymExecEnv.insertVal, SymValEnv.insert]
                split
                · split
                  · rfl
                  · exact False.elim (by simp_all)
                · exact False.elim (by simp_all)
            have hupd_op_1 : ∀ (Γ : SymValEnv sc.ctx) τ',
                ((fun Γ => Γ.aliasSymTyped σ_op entry.symTy σ_i) ∘ upd_done) Γ σ_op τ' = Γ σ_op τ' := by
              intro Γ τ'
              have hne_oi : σ_op ≠ σ_i := Nat.ne_of_lt (Nat.lt_of_lt_of_le hb.2 (Nat.le_trans hle_op hb_i.1))
              simp only [Function.comp_def]
              rw [ers_aliasSymTyped_eq_if]
              simp only [beq_false_of_ne hne_oi, ↓reduceIte, Bool.false_eq_true]
              exact hupd_op Γ τ'
            have hupd_all_1 : ∀ (Γ : SymValEnv sc.ctx) σ, σ ∈ Ω.allSyms → ∀ τ',
                ((fun Γ => Γ.aliasSymTyped σ_op entry.symTy σ_i) ∘ upd_done) Γ σ τ' = Γ σ τ' := by
              intro Γ σ hσ τ'
              have hne : σ ≠ σ_i := fun he => (SymState.SymFresh_iff_not_mem_allSyms Ω σ_i).mp hfr_i (he ▸ hσ)
              simp only [Function.comp_def]
              rw [ers_aliasSymTyped_eq_if]
              simp only [beq_false_of_ne hne, ↓reduceIte, Bool.false_eq_true]
              exact hupd_all Γ σ hσ τ'
            have hupd_stat_1 : ∀ (Γ : SymValEnv sc.ctx),
                (((fun Γ : SymValEnv sc.ctx => Γ.aliasSymTyped σ_op entry.symTy σ_i) ∘ upd_done) Γ).stat = Γ.stat :=
              fun Γ => hupd_stat Γ
            have hbound_1 : ∀ w ∈ vs_done ++ [SymVal.sym σ_i entry.symTy],
                ∃ σ_w, w = SymVal.sym σ_w entry.symTy ∧ s_op ≤ σ_w ∧ σ_w < s_m := by
              intro w hw; rcases List.mem_append.mp hw with hw1 | hw2
              · obtain ⟨σ_w, rfl, hlo, hhi⟩ := hbound w hw1
                exact ⟨σ_w, rfl, hlo, Nat.lt_of_lt_of_le hhi (Nat.le_trans hb_i.1 (Nat.le_of_lt hb_i.2))⟩
              · simp only [List.mem_singleton] at hw2; subst hw2
                exact ⟨σ_i, rfl, Nat.le_trans hle_op hb_i.1, hb_i.2⟩
            have hm1' : (pending ++ [(SymVal.sym σ_i entry.symTy, entry.symTy, mv_1, ty_1)]).map Prod.fst =
                vs_done ++ [SymVal.sym σ_i entry.symTy] := by simp [List.map_append, hm1]
            have hm2' : (pending ++ [(SymVal.sym σ_i entry.symTy, entry.symTy, mv_1, ty_1)]).map (fun e => e.2.1) =
                List.replicate (pending ++ [(SymVal.sym σ_i entry.symTy, entry.symTy, mv_1, ty_1)]).length entry.symTy := by
              simp [List.map_append, hm2, ers_replicate_append_singleton]
            ihave Hvv_app := ers_bigSepL2_snoc (fun mv ty => val_valid T pc.env mv ty)
              (pending.map (fun e => e.2.2.1)) (pending.map (fun e => e.2.2.2)) mv_1 ty_1 $$ HvvL Hvv_1
            have hmap1 : (pending ++ [(SymVal.sym σ_i entry.symTy, entry.symTy, mv_1, ty_1)]).map (fun e => e.2.2.1) =
                pending.map (fun e => e.2.2.1) ++ [mv_1] := by simp
            have hmap2 : (pending ++ [(SymVal.sym σ_i entry.symTy, entry.symTy, mv_1, ty_1)]).map (fun e => e.2.2.2) =
                pending.map (fun e => e.2.2.2) ++ [ty_1] := by simp
            irevert Hvv_app; rw [← hmap1, ← hmap2]; iintro Hvv_app
            iapply ih k' s_m (vs_done ++ [SymVal.sym σ_i entry.symTy]) vs_r ns_r
              ((fun Γ => Γ.aliasSymTyped σ_op entry.symTy σ_i) ∘ upd_done) u_r
              (pending ++ [(SymVal.sym σ_i entry.symTy, entry.symTy, mv_1, ty_1)])
              (env_cur.insertVal σ_i entry.symTy entry.layer1)
              (fun mvs => Φ_cur (mv_1 :: mvs))
              (Nat.le_trans hle_op (Nat.le_trans hb_i.1 (Nat.le_of_lt hb_i.2)))
              hlen' (fun m_x hm_x => hms m_x (.tail _ hm_x)) hr_r hfr_done' hm1' hm2'
              (by simp [hlen_p]) hbound_1 hupd_op_1 hupd_all_1 hupd_stat_1 hagr_1 hwin_1 hexact_1 hst hb_c hi hu $$ Hsim_1 Hvv_app
            iintro %env_fin %triples_sfx %⟨hp1, hp2, hp3, hpf1, hpf2, hpf2b, hpf3, hpf4, hpf5, hpf6⟩ Hsim_fin Hvv_fin
            ihave Hdone' := Hdone $$ %env_fin %((SymVal.sym σ_i entry.symTy, entry.symTy, mv_1, ty_1) :: triples_sfx)
            have hcomp_upd : ((u_r ∘ (fun Γ => Γ.aliasSymTyped σ_op entry.symTy σ_i)) ∘ upd_done) =
                (u_r ∘ (fun Γ => Γ.aliasSymTyped σ_op entry.symTy σ_i) ∘ upd_done) := rfl
            irevert Hdone' Hsim_fin Hvv_fin
            simp only [List.append_assoc, List.singleton_append, List.map_cons]
            rw [hcomp_upd]
            iintro Hdone' Hsim_fin Hvv_fin
            iapply Hdone' $$ [] Hsim_fin Hvv_fin
            ipureintro
            simp only [List.append_assoc, List.singleton_append] at hp1 hp2 hp3 hpf2 hpf2b ⊢
            refine ⟨by simpa [List.append_assoc] using hp1,
              by simpa [Nat.add_assoc, Nat.add_comm 1] using hp2,
              by simpa [Nat.add_assoc, Nat.add_comm 1] using hp3,
              hpf1, fun σ τ' ⟨w, hw, hbw⟩ => hpf2 σ τ' ⟨w, by simpa [List.append_assoc] using hw, hbw⟩,
              by simpa [List.append_assoc] using hpf2b, hpf3, hpf4, hpf5, hpf6⟩

private theorem ers_repeatCopy_copyDynStatic_loop
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_pl s_op s₁ : SymId} {Ω : SymState} {m_depth : Nat}
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {ℓ : LLBC.Loan} {τ : SymTy} {σ_op : SymId}
    (_hs₀ : Ω.freshSym ≤ s₀) (hs_op_le : Ω.freshSym ≤ s_op)
    (hexpr : EvalPlaceExprAtRange krate sc.ctx sc.sglobSig sc.opaqueAdts (m_depth + 1) s₀ s_pl Ω pl sp Ω it_pl)
    (hbounds : PlaceBoundsOk Ω sp) (hres : ResolvePlaceRead Ω sp (.staticLoan ℓ τ []))
    (hstat : Ω.getStaticLoan? ℓ = some τ)
    (hnotGlob : ∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ)
    (htyPl : ∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ τ.eqUpToRegions ty_pl = true)
    (hcopyTy : τ.isCopyable krate sc.opaqueAdts sc.ctx = true)
    (hfr : Ω.SymFresh σ_op) (hb : s_pl ≤ σ_op ∧ σ_op < s_op)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (env_pl : SymExecEnv sc.ctx) (a_d : sc.ctx.carrier τ)
    (hst : env_pl.vals.stat ℓ τ = some a_d)
    (hpur1 : ∀ env', SymEnvValsAgreeOn Ω env_pl env' →
      (∀ σ, s₀ ≤ σ → σ < s_pl → env'.vals.sym σ = env_pl.vals.sym σ) → it_pl env' = pure env') :
    ∀ (k : Nat) (ms : List ValueExpr) (s_cur : SymId)
      (vs_done vs_rem : List SymVal) (ns_rem : List SymId)
      (upd_done upd_rem : SymValEnv sc.ctx → SymValEnv sc.ctx)
      (pending : List (PendingEntry T)) (env_cur : SymExecEnv sc.ctx)
      (Φ_cur : List MrValue → IProp GF),
      s_op ≤ s_cur →
      ms.length = k →
      (∀ m ∈ ms, ∃ e, OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Copy pl.erase) e ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv e m) →
      RefreshCopyValListRange krate sc.ctx Ω s_cur s₁ (List.replicate k (.sym σ_op τ))
        vs_rem ns_rem upd_rem →
      (pushPendingAnons Ω vs_done).freshSym ≤ s_cur →
      pending.map Prod.fst = vs_done →
      pending.map (fun e => e.2.1) = List.replicate pending.length τ →
      pending.length = vs_done.length →
      (∀ w ∈ vs_done, ∃ σ_w, w = .sym σ_w τ ∧ s_op ≤ σ_w ∧ σ_w < s_cur) →
      (∀ (Γ : SymValEnv sc.ctx) τ', (upd_done Γ) σ_op τ' = Γ σ_op τ') →
      (∀ (Γ : SymValEnv sc.ctx) σ, σ ∈ Ω.allSyms → ∀ τ', (upd_done Γ) σ τ' = Γ σ τ') →
      (∀ (Γ : SymValEnv sc.ctx), (upd_done Γ).stat = Γ.stat) →
      SymEnvValsAgreeOn Ω env_pl env_cur →
      (∀ σ, s₀ ≤ σ → σ < s_pl → env_cur.vals.sym σ = env_pl.vals.sym σ) →
      (∀ σ τ', (∃ w ∈ vs_done, w.hasExactSymBinding σ τ' = true) →
        env_cur.vals.sym σ τ' = ((env_pl.insertVal σ_op τ a_d).withVals upd_done).vals.sym σ τ') →
      env_cur.vals.stat = env_pl.vals.stat →
      env_cur.backs = env_pl.backs →
      env_cur.innerOrigin = env_pl.innerOrigin →
      env_cur.usedOrigins = env_pl.usedOrigins →
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_cur extHook -∗
      ([∗list] mv; ty_mr ∈ pending.map (fun e => e.2.2.1); pending.map (fun e => e.2.2.2),
        val_valid T pc.env mv ty_mr) -∗
      (∀ (env_fin : SymExecEnv sc.ctx) (triples_sfx : List (PendingEntry T)),
        let triples := pending ++ triples_sfx
        let env_base := env_pl.insertVal σ_op τ a_d
        let env_out := env_base.withVals (upd_rem ∘ upd_done)
        iprop(⌜triples.map Prod.fst = vs_done ++ vs_rem ∧
          triples.map (fun e => e.2.1) = List.replicate (pending.length + k) τ ∧
          triples.length = pending.length + k ∧
          SymEnvValsAgreeOn Ω env_fin env_out ∧
          (∀ σ τ', (∃ w ∈ vs_done ++ vs_rem, w.hasExactSymBinding σ τ' = true) →
            env_out.vals.sym σ τ' = env_fin.vals.sym σ τ') ∧
          (∀ w ∈ vs_done ++ vs_rem, ∃ σ_w, w = .sym σ_w τ) ∧
          env_out.vals.stat = env_fin.vals.stat ∧
          env_out.backs = env_fin.backs ∧
          env_out.innerOrigin = env_fin.innerOrigin ∧
          env_out.usedOrigins = env_fin.usedOrigins⌝ -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω triples env_fin extHook -∗
        ([∗list] mv; ty_mr ∈ triples.map (fun e => e.2.2.1); triples.map (fun e => e.2.2.2),
          val_valid T pc.env mv ty_mr) -∗
        Φ_cur (triples_sfx.map (fun e => e.2.2.1)))) -∗
      LValListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th ms Φ_cur := by
  intro k ms
  induction ms generalizing k with
  | nil =>
    intro s_cur vs_done vs_rem ns_rem upd_done upd_rem pending env_cur Φ_cur
      _ hlen _ hr _ hm1 hm2 _ hbound _ hupd_all hupd_stat hagr _ hexact hst_c hb_c hi hu
    cases hlen; cases hr with | nil =>
    iintro HsimP HvvL Hdone
    iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (Φ := fun mvs => iprop(⌜mvs = []⌝)))
      $$ [HsimP HvvL Hdone] []
    · iintro %_vals %heq_nil; subst heq_nil
      ihave Hdone' := Hdone $$ %env_cur %(@List.nil (PendingEntry T))
      irevert Hdone'; simp only [List.append_nil, List.map_nil, Function.id_comp]; iintro Hdone'
      iapply Hdone' $$ [] HsimP HvvL
      ipureintro
      have hagr_tot : SymEnvValsAgreeOn Ω env_cur ((env_pl.insertVal σ_op τ a_d).withVals upd_done) :=
        SymEnvValsAgreeOn_trans_sub
          ⟨fun σ hσ τ' => (hagr.1 σ hσ τ').symm, fun ℓ hℓ τ' => (hagr.2.1 ℓ hℓ τ').symm, hagr.2.2.symm⟩
          ⟨fun σ hσ τ' => by
              have hne : σ ≠ σ_op := fun he => (SymState.SymFresh_iff_not_mem_allSyms Ω σ_op).mp hfr (he ▸ hσ)
              have h1 : (upd_done (env_pl.insertVal σ_op τ a_d).vals).sym σ τ' =
                  (env_pl.insertVal σ_op τ a_d).vals.sym σ τ' :=
                hupd_all _ σ hσ τ'
              rw [SymExecEnv.withVals, h1]
              simp [SymExecEnv.insertVal, SymValEnv.insert, hne],
           fun ℓ _ _ => by simp [SymExecEnv.withVals, hupd_stat, SymExecEnv.insertVal], rfl⟩
          (fun _ h => h) (fun _ h => h)
      refine ⟨hm1, hm2, rfl, hagr_tot, fun σ τ' hex => ?_,
        fun w hw => let ⟨σ_w, he, _⟩ := hbound w hw; ⟨σ_w, he⟩,
        by simp only [SymExecEnv.withVals, hupd_stat, SymExecEnv.insertVal]; exact hst_c.symm,
        hb_c.symm, hi.symm, hu.symm⟩
      exact (hexact σ τ' hex).symm
    · iapply LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid th; itrivial
  | cons m ms ih =>
    intro s_cur vs_done vs_rem ns_rem upd_done upd_rem pending env_cur Φ_cur
      hle_op hlen hms hr hfr_done hm1 hm2 hlen_p hbound hupd_op hupd_all hupd_stat hagr hwin hexact hst_c hb_c hi hu
    cases k with
    | zero => cases hlen
    | succ k' =>
      have hlen' : ms.length = k' := by simpa using hlen
      cases hr with
      | cons hr_i hr_r =>
        rename_i s_m v_i vs_r ns_i ns_r u_i u_r
        cases hr_i with
        | leafPlain _ hl => simp at hl
        | sym hfr_i hb_i =>
          rename_i σ_i
          have hfr_p : (pushPendingAnons Ω (pending.map Prod.fst)).SymFresh σ_i := by
            rw [hm1]; exact symFresh_of_freshSym_le (Nat.le_trans hfr_done hb_i.1)
          have hfresh_pl : ∀ σ, s₀ ≤ σ → σ < s_pl → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false := by
            intro σ h1 h2 w hw; rw [hm1] at hw
            obtain ⟨σ_w, rfl, hlo, _⟩ := hbound w hw
            simp only [SymVal.containsSym, beq_eq_false_iff_ne]
            exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 (Nat.le_trans hb.1 (Nat.le_trans (Nat.le_of_lt hb.2) hlo)))
          obtain ⟨e, hop_l, hvi_m⟩ := hms m (.head _)
          have hit_cur_pl : it_pl env_cur = pure env_cur := hpur1 env_cur hagr hwin
          have hst_cur : env_cur.vals.stat ℓ τ = some a_d := by rw [hst_c]; exact hst
          iintro HsimP HvvL Hdone
          irevert HsimP HvvL Hdone
          refine ers_rep_pack3 (LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
            _root_.MiniRust.Iris.NoErrPost ci.tid (F₂ := ci.entryMask) th m ms Φ_cur _ ?_)
          iintro ⟨HsimP, HvvL, Hdone⟩
          iapply evalOperand_copyDynStatic_pending_sound hwf hstab pending fr th hth env_cur
            ⟨m_depth + 1, hexpr⟩ hfresh_pl hbounds hres hstat hnotGlob htyPl hcopyTy hfr_p hpl_ast hop_l hvi_m
            _ (fun p => iprop(⌜p = (env_cur.insertVal σ_i τ a_d, a_d)⌝))
            $$ [HsimP] [] [HvvL Hdone]
          · iexact HsimP
          · rw [hit_cur_pl, ers_rep_pure_bind, hst_cur, wpWith_pure]; imodintro; ipureintro; rfl
          · iintro %env_1 %a_1 %mv_1 %ty_1 %⟨_, _, _⟩ %heq_1 Hsim_1 #Hvv_1
            cases heq_1
            have hne_i_pl : ∀ σ, s₀ ≤ σ → σ < s_pl → σ ≠ σ_i := fun σ _ h2 =>
              Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 (Nat.le_trans hb.1 (Nat.le_trans (Nat.le_of_lt hb.2) (Nat.le_trans hle_op hb_i.1))))
            have hagr_1 : SymEnvValsAgreeOn Ω env_pl (env_cur.insertVal σ_i τ a_d) :=
              SymEnvValsAgreeOn_trans_sub hagr
                ⟨fun σ hσ τ' => by
                    have hne : σ ≠ σ_i := fun he => (SymState.SymFresh_iff_not_mem_allSyms Ω σ_i).mp hfr_i (he ▸ hσ)
                    simp [SymExecEnv.insertVal, SymValEnv.insert, hne],
                 fun _ _ _ => rfl, rfl⟩
                (fun _ h => h) (fun _ h => h)
            have hwin_1 : ∀ σ, s₀ ≤ σ → σ < s_pl →
                (env_cur.insertVal σ_i τ a_d).vals.sym σ = env_pl.vals.sym σ := by
              intro σ h1 h2; have hne := hne_i_pl σ h1 h2
              exact (by simp [SymExecEnv.insertVal, SymValEnv.insert, hne] :
                (env_cur.insertVal σ_i τ a_d).vals.sym σ = env_cur.vals.sym σ).trans
                (hwin σ h1 h2)
            have hfr_done' : (pushPendingAnons Ω (vs_done ++ [SymVal.sym σ_i τ])).freshSym ≤ s_m := by
              rw [pushPendingAnons_append, pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon]
              refine freshSym_le_of_all_lt (Nat.le_trans (freshSym_pos Ω) (Nat.le_trans hs_op_le (Nat.le_trans hle_op (Nat.le_trans hb_i.1 (Nat.le_of_lt hb_i.2))))) ?_
              intro σ hσ; rw [mem_allSyms_iff_containsSym] at hσ
              rcases hσ with ⟨x, w, hx, hwc⟩ | ⟨u, w, hu, hwc⟩ | ⟨A, hA, hAc⟩
              · rw [SymState.getLocal?_setAnon] at hx
                exact Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inl ⟨x, w, hx, hwc⟩)))
                  (Nat.le_trans hfr_done (Nat.le_trans hb_i.1 (Nat.le_of_lt hb_i.2)))
              · by_cases hu_eq : u = (pushPendingAnons Ω vs_done).freshAnon
                · subst hu_eq; rw [SymState.getAnon?_setAnon_self] at hu; cases hu
                  simp only [SymVal.containsSym, beq_iff_eq] at hwc; subst hwc; exact hb_i.2
                · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hu_eq)] at hu
                  exact Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inr (Or.inl ⟨u, w, hu, hwc⟩))))
                    (Nat.le_trans hfr_done (Nat.le_trans hb_i.1 (Nat.le_of_lt hb_i.2)))
              · rw [SymState.setAnon_abs] at hA
                exact Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inr (Or.inr ⟨A, hA, hAc⟩))))
                  (Nat.le_trans hfr_done (Nat.le_trans hb_i.1 (Nat.le_of_lt hb_i.2)))
            have hexact_1 : ∀ σ τ', (∃ w ∈ vs_done ++ [SymVal.sym σ_i τ], w.hasExactSymBinding σ τ' = true) →
                (env_cur.insertVal σ_i τ a_d).vals.sym σ τ' =
                  ((env_pl.insertVal σ_op τ a_d).withVals
                    ((fun Γ => Γ.aliasSymTyped σ_op τ σ_i) ∘ upd_done)).vals.sym σ τ' := by
              intro σ τ' ⟨w, hw, hbw⟩
              rcases List.mem_append.mp hw with hw_d | hw_n
              · obtain ⟨σ_w, rfl, hlo, hhi⟩ := hbound w hw_d
                obtain ⟨rfl, hτ_eq⟩ := ers_hasExactSymBinding_sym_eq hbw
                subst τ'
                have hne_wi : σ ≠ σ_i := Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi hb_i.1)
                have heq_prev := hexact σ τ ⟨.sym σ τ, hw_d, by simp [SymVal.hasExactSymBinding]⟩
                have h_ins_ne : (env_cur.insertVal σ_i τ a_d).vals.sym σ τ =
                    env_cur.vals.sym σ τ := by simp [SymExecEnv.insertVal, SymValEnv.insert, hne_wi]
                rw [h_ins_ne, heq_prev]
                simp only [SymExecEnv.withVals, Function.comp_def]
                rw [ers_aliasSymTyped_eq_if]
                simp only [beq_false_of_ne hne_wi, Bool.false_eq_true, ↓reduceIte]
              · simp only [List.mem_singleton] at hw_n; subst hw_n
                obtain ⟨rfl, hτ_eq⟩ := ers_hasExactSymBinding_sym_eq hbw
                subst τ'
                simp only [SymExecEnv.insertVal, SymValEnv.insert, SymExecEnv.withVals, Function.comp_def]
                rw [ers_aliasSymTyped_eq_if]
                simp only [beq_self_eq_true, ↓reduceIte, ersAliasTyMatch, SymTy.eqUpToErasedRegions, Bool.true_or]
                rw [hupd_op]
                dsimp only [SymExecEnv.insertVal, SymValEnv.insert]
                split
                · split
                  · rfl
                  · exact False.elim (by simp_all)
                · exact False.elim (by simp_all)
            have hupd_op_1 : ∀ (Γ : SymValEnv sc.ctx) τ',
                ((fun Γ => Γ.aliasSymTyped σ_op τ σ_i) ∘ upd_done) Γ σ_op τ' = Γ σ_op τ' := by
              intro Γ τ'
              have hne_oi : σ_op ≠ σ_i := Nat.ne_of_lt (Nat.lt_of_lt_of_le hb.2 (Nat.le_trans hle_op hb_i.1))
              simp only [Function.comp_def]
              rw [ers_aliasSymTyped_eq_if]
              simp only [beq_false_of_ne hne_oi, ↓reduceIte, Bool.false_eq_true]
              exact hupd_op Γ τ'
            have hupd_all_1 : ∀ (Γ : SymValEnv sc.ctx) σ, σ ∈ Ω.allSyms → ∀ τ',
                ((fun Γ => Γ.aliasSymTyped σ_op τ σ_i) ∘ upd_done) Γ σ τ' = Γ σ τ' := by
              intro Γ σ hσ τ'
              have hne : σ ≠ σ_i := fun he => (SymState.SymFresh_iff_not_mem_allSyms Ω σ_i).mp hfr_i (he ▸ hσ)
              simp only [Function.comp_def]
              rw [ers_aliasSymTyped_eq_if]
              simp only [beq_false_of_ne hne, ↓reduceIte, Bool.false_eq_true]
              exact hupd_all Γ σ hσ τ'
            have hupd_stat_1 : ∀ (Γ : SymValEnv sc.ctx),
                (((fun Γ : SymValEnv sc.ctx => Γ.aliasSymTyped σ_op τ σ_i) ∘ upd_done) Γ).stat = Γ.stat :=
              fun Γ => hupd_stat Γ
            have hbound_1 : ∀ w ∈ vs_done ++ [SymVal.sym σ_i τ],
                ∃ σ_w, w = SymVal.sym σ_w τ ∧ s_op ≤ σ_w ∧ σ_w < s_m := by
              intro w hw; rcases List.mem_append.mp hw with hw1 | hw2
              · obtain ⟨σ_w, rfl, hlo, hhi⟩ := hbound w hw1
                exact ⟨σ_w, rfl, hlo, Nat.lt_of_lt_of_le hhi (Nat.le_trans hb_i.1 (Nat.le_of_lt hb_i.2))⟩
              · simp only [List.mem_singleton] at hw2; subst hw2
                exact ⟨σ_i, rfl, Nat.le_trans hle_op hb_i.1, hb_i.2⟩
            have hm1' : (pending ++ [(SymVal.sym σ_i τ, τ, mv_1, ty_1)]).map Prod.fst =
                vs_done ++ [SymVal.sym σ_i τ] := by simp [List.map_append, hm1]
            have hm2' : (pending ++ [(SymVal.sym σ_i τ, τ, mv_1, ty_1)]).map (fun e => e.2.1) =
                List.replicate (pending ++ [(SymVal.sym σ_i τ, τ, mv_1, ty_1)]).length τ := by
              simp [List.map_append, hm2, ers_replicate_append_singleton]
            ihave Hvv_app := ers_bigSepL2_snoc (fun mv ty => val_valid T pc.env mv ty)
              (pending.map (fun e => e.2.2.1)) (pending.map (fun e => e.2.2.2)) mv_1 ty_1 $$ HvvL Hvv_1
            have hmap1 : (pending ++ [(SymVal.sym σ_i τ, τ, mv_1, ty_1)]).map (fun e => e.2.2.1) =
                pending.map (fun e => e.2.2.1) ++ [mv_1] := by simp
            have hmap2 : (pending ++ [(SymVal.sym σ_i τ, τ, mv_1, ty_1)]).map (fun e => e.2.2.2) =
                pending.map (fun e => e.2.2.2) ++ [ty_1] := by simp
            irevert Hvv_app; rw [← hmap1, ← hmap2]; iintro Hvv_app
            iapply ih k' s_m (vs_done ++ [SymVal.sym σ_i τ]) vs_r ns_r
              ((fun Γ => Γ.aliasSymTyped σ_op τ σ_i) ∘ upd_done) u_r
              (pending ++ [(SymVal.sym σ_i τ, τ, mv_1, ty_1)])
              (env_cur.insertVal σ_i τ a_d)
              (fun mvs => Φ_cur (mv_1 :: mvs))
              (Nat.le_trans hle_op (Nat.le_trans hb_i.1 (Nat.le_of_lt hb_i.2)))
              hlen' (fun m_x hm_x => hms m_x (.tail _ hm_x)) hr_r hfr_done' hm1' hm2'
              (by simp [hlen_p]) hbound_1 hupd_op_1 hupd_all_1 hupd_stat_1 hagr_1 hwin_1 hexact_1 hst_c hb_c hi hu $$ Hsim_1 Hvv_app
            iintro %env_fin %triples_sfx %⟨hp1, hp2, hp3, hpf1, hpf2, hpf2b, hpf3, hpf4, hpf5, hpf6⟩ Hsim_fin Hvv_fin
            ihave Hdone' := Hdone $$ %env_fin %((SymVal.sym σ_i τ, τ, mv_1, ty_1) :: triples_sfx)
            have hcomp_upd : ((u_r ∘ (fun Γ => Γ.aliasSymTyped σ_op τ σ_i)) ∘ upd_done) =
                (u_r ∘ (fun Γ => Γ.aliasSymTyped σ_op τ σ_i) ∘ upd_done) := rfl
            irevert Hdone' Hsim_fin Hvv_fin
            simp only [List.append_assoc, List.singleton_append, List.map_cons]
            rw [hcomp_upd]
            iintro Hdone' Hsim_fin Hvv_fin
            iapply Hdone' $$ [] Hsim_fin Hvv_fin
            ipureintro
            simp only [List.append_assoc, List.singleton_append] at hp1 hp2 hp3 hpf2 hpf2b ⊢
            refine ⟨by simpa [List.append_assoc] using hp1,
              by simpa [Nat.add_assoc, Nat.add_comm 1] using hp2,
              by simpa [Nat.add_assoc, Nat.add_comm 1] using hp3,
              hpf1, fun σ τ' ⟨w, hw, hbw⟩ => hpf2 σ τ' ⟨w, by simpa [List.append_assoc] using hw, hbw⟩,
              by simpa [List.append_assoc] using hpf2b, hpf3, hpf4, hpf5, hpf6⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_containsSym_mem_refresh_ns
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} :
    (∀ {sa sb : SymId} {a b : SymVal} {ns' : List SymId} {u' : SymValEnv ctx → SymValEnv ctx},
      RefreshCopyValRange krate ctx Ω sa sb a b ns' u' →
      ∀ σ, b.containsSym σ = true → σ ∈ ns') ∧
    (∀ {sa sb : SymId} {xs ys : List SymVal} {ns' : List SymId} {u' : SymValEnv ctx → SymValEnv ctx},
      RefreshCopyValListRange krate ctx Ω sa sb xs ys ns' u' →
      ∀ b ∈ ys, ∀ σ, b.containsSym σ = true → σ ∈ ns') := by
  refine ers_refreshCopyValRange_recBoth
    (motive_1 := fun _ _ _ b ns' _ _ => ∀ σ, b.containsSym σ = true → σ ∈ ns')
    (motive_2 := fun _ _ _ ys ns' _ _ => ∀ b ∈ ys, ∀ σ, b.containsSym σ = true → σ ∈ ns')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ v _ hl σ hc
    have hleaf : ∀ (w : SymVal),
        (match w with
         | .bool _ | .int _ _ | .char _ | .fnDef _ | .borrowShr _ _ | .borrowFake _ => true
         | _ => false) = true → ∀ σ', w.containsSym σ' = false := by
      intro w hw σ'; cases w <;> simp [SymVal.containsSym] at hw ⊢
    rw [hleaf v hl σ] at hc; cases hc
  · intro _ _ _ _ _ _ _ σ hc; simp [SymVal.containsSym] at hc; subst hc; exact .head _
  · intro _ _ _ _ _ _ _ ih σ hc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨b, hb_m, hbc⟩; exact ih b hb_m σ hbc
  · intro _ _ _ _ _ _ _ _ _ _ ih σ hc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨b, hb_m, hbc⟩; exact ih b hb_m σ hbc
  · intro _ _ _ _ _ _ _ _ ih σ hc
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hc
    rcases hc with ⟨b, hb_m, hbc⟩; exact ih b hb_m σ hbc
  · intro _ _ _ b hm; cases hm
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 b hm σ hc
    rcases List.mem_cons.mp hm with rfl | htl
    · exact List.mem_append_left _ (ih1 σ hc)
    · exact List.mem_append_right _ (ih2 b htl σ hc)

private theorem ers_repeatCopy_copy_loop
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_pl s_op s₁ : SymId} {Ω : SymState} {m_depth : Nat}
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {t : SymReadTarget} {v_src v : SymVal} {τ : SymTy} {ns_op : List SymId}
    {u_op : SymValEnv sc.ctx → SymValEnv sc.ctx}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier τ))
    (hs₀ : Ω.freshSym ≤ s₀) (hs_op_le : Ω.freshSym ≤ s_op) (hle_pl : s₀ ≤ s_pl)
    (hexpr : EvalPlaceExprAtRange krate sc.ctx sc.sglobSig sc.opaqueAdts (m_depth + 1) s₀ s_pl Ω pl sp Ω it_pl)
    (hbounds : PlaceBoundsOk Ω sp) (hres : ResolvePlaceRead Ω sp t)
    (hread : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω t v_src τ)
    (htyPl : ∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ τ.eqUpToRegions ty_pl = true)
    (hnoL : v_src.hasLoans = false) (hnoMut : v_src.hasMutOrResBorrows = false)
    (hnoBot : v_src.hasNoBot = true) (hcopyTy : τ.isCopyable krate sc.opaqueAdts sc.ctx = true)
    (hrefresh : RefreshCopyValRange krate sc.ctx Ω s_pl s_op v_src v ns_op u_op)
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_src τ a)
    (hsub_v : ∀ σ, v_src.containsSym σ = true → σ ∈ Ω.allSyms)
    (hΩ_v : ∀ σ, v_src.containsSym σ = true → σ < Ω.freshSym)
    (hb_op : s_pl ≤ s_op ∧ ∀ σ ∈ ns_op, s_pl ≤ σ ∧ σ < s_op)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (env_pl : SymExecEnv sc.ctx) (a_op : sc.ctx.carrier τ)
    (hev_a : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_pl.vals v_src τ a_op)
    (hpur1 : ∀ env', SymEnvValsAgreeOn Ω env_pl env' →
      (∀ σ, s₀ ≤ σ → σ < s_pl → env'.vals.sym σ = env_pl.vals.sym σ) → it_pl env' = pure env') :
    let env_base := env_pl.withVals u_op
    ∀ (k : Nat) (ms : List ValueExpr) (s_cur : SymId)
      (vs_done vs_rem : List SymVal) (ns_rem : List SymId)
      (upd_done upd_rem : SymValEnv sc.ctx → SymValEnv sc.ctx)
      (pending : List (PendingEntry T)) (Φ_cur : List MrValue → IProp GF),
      s_op ≤ s_cur →
      ms.length = k →
      (∀ m ∈ ms, ∃ e, OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Copy pl.erase) e ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv e m) →
      RefreshCopyValListRange krate sc.ctx Ω s_cur s₁ (List.replicate k v) vs_rem ns_rem upd_rem →
      (pushPendingAnons Ω vs_done).freshSym ≤ s_cur →
      pending.map Prod.fst = vs_done →
      pending.map (fun e => e.2.1) = List.replicate pending.length τ →
      pending.length = vs_done.length →
      (∀ w ∈ vs_done, ∀ σ, w.containsSym σ = true → σ < Ω.freshSym ∨ (s_op ≤ σ ∧ σ < s_cur)) →
      (∀ σ ∈ ns_op, ∀ τ', (upd_done env_base.vals) σ τ' = env_base.vals σ τ') →
      (∀ σ, v_src.containsSym σ = true → ∀ τ', (upd_done env_base.vals) σ τ' = env_pl.vals σ τ') →
      (∀ σ, s₀ ≤ σ → σ < s_pl → (upd_done env_base.vals).sym σ = env_pl.vals.sym σ) →
      SymEnvValsAgreeOn Ω env_pl (env_base.withVals upd_done) →
      CharonSimInvPending sc ci TermPost extPin fr Ω pending (env_base.withVals upd_done) extHook -∗
      ([∗list] mv; ty_mr ∈ pending.map (fun e => e.2.2.1); pending.map (fun e => e.2.2.2),
        val_valid T pc.env mv ty_mr) -∗
      (∀ (triples_sfx : List (PendingEntry T)),
        let triples := pending ++ triples_sfx
        let env_out := env_base.withVals (upd_rem ∘ upd_done)
        iprop(⌜triples.map Prod.fst = vs_done ++ vs_rem ∧
          triples.map (fun e => e.2.1) = List.replicate (pending.length + k) τ ∧
          triples.length = pending.length + k⌝ -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω triples env_out extHook -∗
        ([∗list] mv; ty_mr ∈ triples.map (fun e => e.2.2.1); triples.map (fun e => e.2.2.2),
          val_valid T pc.env mv ty_mr) -∗
        Φ_cur (triples_sfx.map (fun e => e.2.2.1)))) -∗
      LValListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th ms Φ_cur := by
  intro env_base k ms
  induction ms generalizing k with
  | nil =>
    intro s_cur vs_done vs_rem ns_rem upd_done upd_rem pending Φ_cur
      _ hlen _ hr _ hm1 hm2 _ _ _ _ _ _
    cases hlen; cases hr with | nil =>
    iintro HsimP HvvL Hdone
    iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (Φ := fun mvs => iprop(⌜mvs = []⌝)))
      $$ [HsimP HvvL Hdone] []
    · iintro %_vals %heq_nil; subst heq_nil
      ihave Hdone' := Hdone $$ %(@List.nil (PendingEntry T))
      irevert Hdone'; simp only [List.append_nil, Function.id_comp, List.map_nil]; iintro Hdone'
      iapply Hdone' $$ [] HsimP HvvL
      ipureintro; exact ⟨hm1, hm2, rfl⟩
    · iapply LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid th; itrivial
  | cons m ms ih =>
    intro s_cur vs_done vs_rem ns_rem upd_done upd_rem pending Φ_cur
      hle_op hlen hms hr hfr_done hm1 hm2 hlen_p hbound hns_d hsrc_d hwin_d hagr_d
    cases k with
    | zero => cases hlen
    | succ k' =>
      have hlen' : ms.length = k' := by simpa using hlen
      cases hr with
      | cons hr_i hr_r =>
        rename_i s_m v_i vs_r ns_i ns_r u_i u_r
        have hb_i := hr_i.bounds
        obtain ⟨ns_c, u_c, hr_c, heq_c⟩ := ers_refreshCopyVal_compose_ex
          (Nat.le_trans hs₀ hle_pl) hle_op hΩ_v hrefresh hr_i
        have hu_c_eq : u_c (env_base.withVals upd_done).vals = u_i (env_base.withVals upd_done).vals :=
          (heq_c env_pl.vals (upd_done env_base.vals) hns_d hsrc_d).symm
        have hfresh_pl : ∀ σ, s₀ ≤ σ → σ < s_pl → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false := by
          intro σ h1 h2 w hw; rw [hm1] at hw
          cases hwc : w.containsSym σ
          · rfl
          · exfalso
            rcases hbound w hw σ hwc with hlt | ⟨hlo, _⟩
            · exact Nat.not_lt_of_ge (Nat.le_trans hs₀ h1) hlt
            · exact Nat.not_lt_of_ge hlo (Nat.lt_of_lt_of_le h2 hrefresh.le)
        have hfresh_pend : ∀ σ ∈ symsInVal v_i, ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false := by
          intro σ hσ w hw; rw [hm1] at hw
          rw [mem_symsInVal_iff] at hσ
          have hbd_σ := hr_c.bounds.2 σ (ers_containsSym_mem_refresh_ns.1 hr_c σ hσ)
          cases hwc : w.containsSym σ
          · rfl
          · exfalso
            rcases hbound w hw σ hwc with hlt | ⟨_, hhi⟩
            · exact Nat.not_lt_of_ge (Nat.le_trans hs_op_le (Nat.le_trans hle_op hbd_σ.1)) hlt
            · exact Nat.not_lt_of_ge hbd_σ.1 hhi
        have hit_cur_pl : it_pl (env_base.withVals upd_done) = pure (env_base.withVals upd_done) :=
          hpur1 (env_base.withVals upd_done) hagr_d (fun σ h1 h2 => hwin_d σ h1 h2)
        have hev_cur : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω
            (env_base.withVals upd_done).vals v_src τ a_op :=
          ers_evalSymVal_congr_env hagr_d.1 hagr_d.2.1 hsub_v hev_a
        have hvo_cur : valOf (env_base.withVals upd_done) = some a_op :=
          (hval (env_base.withVals upd_done) a_op).mpr hev_cur
        obtain ⟨e, hop_l, hvi_m⟩ := hms m (.head _)
        iintro HsimP HvvL Hdone
        irevert HsimP HvvL Hdone
        refine ers_rep_pack3 (LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
          _root_.MiniRust.Iris.NoErrPost ci.tid (F₂ := ci.entryMask) th m ms Φ_cur _ ?_)
        iintro ⟨HsimP, HvvL, Hdone⟩
        iapply evalOperand_copy_pending_sound hwf hstab pending fr th hth (env_base.withVals upd_done) valOf
          ⟨m_depth + 1, hexpr⟩ hfresh_pl hbounds hres hread htyPl hnoL hnoMut hnoBot hcopyTy
          ⟨s_cur, s_m, Nat.le_trans hs_op_le hle_op, hr_c⟩
          hfresh_pend hval hpl_ast hop_l hvi_m _
          (fun p => iprop(⌜p = ((env_base.withVals upd_done).withVals u_c, a_op)⌝))
          $$ [HsimP] [] [HvvL Hdone]
        · iexact HsimP
        · rw [hit_cur_pl, ers_rep_pure_bind, hvo_cur, wpWith_pure]; imodintro; ipureintro; rfl
        · iintro %env_1 %a_1 %mv_1 %ty_1 %⟨_, _, _⟩ %heq_1 Hsim_1 #Hvv_1
          cases heq_1
          have henv_step_eq : (env_base.withVals upd_done).withVals u_c =
              env_base.withVals (u_i ∘ upd_done) := by
            simp only [SymExecEnv.withVals, Function.comp_def]
            exact congrArg (fun v_new => (⟨v_new, env_base.backs, env_base.innerOrigin, env_base.usedOrigins⟩ : SymExecEnv sc.ctx)) hu_c_eq
          irevert Hsim_1; rw [henv_step_eq]; iintro Hsim_1
          have hfr_done' : (pushPendingAnons Ω (vs_done ++ [v_i])).freshSym ≤ s_m := by
            rw [pushPendingAnons_append, pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon]
            refine freshSym_le_of_all_lt
              (Nat.le_trans (freshSym_pos Ω) (Nat.le_trans hs_op_le (Nat.le_trans hle_op hb_i.1))) ?_
            intro σ hσ; rw [mem_allSyms_iff_containsSym] at hσ
            rcases hσ with ⟨x, w, hx, hwc⟩ | ⟨u, w, hu, hwc⟩ | ⟨A, hA, hAc⟩
            · rw [SymState.getLocal?_setAnon] at hx
              exact Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inl ⟨x, w, hx, hwc⟩)))
                (Nat.le_trans hfr_done hb_i.1)
            · by_cases hu_eq : u = (pushPendingAnons Ω vs_done).freshAnon
              · subst hu_eq; rw [SymState.getAnon?_setAnon_self] at hu; cases hu
                exact (hr_c.bounds.2 σ (ers_containsSym_mem_refresh_ns.1 hr_c σ hwc)).2
              · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hu_eq)] at hu
                exact Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inr (Or.inl ⟨u, w, hu, hwc⟩))))
                  (Nat.le_trans hfr_done hb_i.1)
            · rw [SymState.setAnon_abs] at hA
              exact Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms _ σ ((mem_allSyms_iff_containsSym _ σ).mpr (Or.inr (Or.inr ⟨A, hA, hAc⟩))))
                (Nat.le_trans hfr_done hb_i.1)
          have hbound_1 : ∀ w ∈ vs_done ++ [v_i],
              ∀ σ, w.containsSym σ = true → σ < Ω.freshSym ∨ (s_op ≤ σ ∧ σ < s_m) := by
            intro w hw σ hwc; rcases List.mem_append.mp hw with hw1 | hw2
            · rcases hbound w hw1 σ hwc with hlt | ⟨hlo, hhi⟩
              · exact Or.inl hlt
              · exact Or.inr ⟨hlo, Nat.lt_of_lt_of_le hhi hb_i.1⟩
            · simp only [List.mem_singleton] at hw2; subst hw2
              have hbd := hr_c.bounds.2 σ (ers_containsSym_mem_refresh_ns.1 hr_c σ hwc)
              exact Or.inr ⟨Nat.le_trans hle_op hbd.1, hbd.2⟩
          have hns_1 : ∀ σ ∈ ns_op, ∀ τ', ((u_i ∘ upd_done) env_base.vals) σ τ' = env_base.vals σ τ' := by
            intro σ hm τ'
            have hnm_i : σ ∉ ns_i := fun hmi =>
              Nat.not_lt_of_ge (hb_i.2 σ hmi).1 (Nat.lt_of_lt_of_le (hb_op.2 σ hm).2 hle_op)
            exact (ers_refreshCopyValRange_preserves_ne.1 hr_i _ σ τ' hnm_i).trans (hns_d σ hm τ')
          have hsrc_1 : ∀ σ, v_src.containsSym σ = true →
              ∀ τ', ((u_i ∘ upd_done) env_base.vals) σ τ' = env_pl.vals σ τ' := by
            intro σ hc τ'
            have hlt_s := Nat.lt_of_lt_of_le (hΩ_v σ hc) (Nat.le_trans hs_op_le hle_op)
            have hnm_i : σ ∉ ns_i := fun hmi => Nat.not_lt_of_ge (hb_i.2 σ hmi).1 hlt_s
            exact (ers_refreshCopyValRange_preserves_ne.1 hr_i _ σ τ' hnm_i).trans (hsrc_d σ hc τ')
          have hwin_1 : ∀ σ, s₀ ≤ σ → σ < s_pl →
              ((u_i ∘ upd_done) env_base.vals).sym σ = env_pl.vals.sym σ := by
            intro σ h1 h2; funext τ'
            have hnm_i : σ ∉ ns_i := fun hmi =>
              Nat.not_lt_of_ge (hb_i.2 σ hmi).1 (Nat.lt_of_lt_of_le h2 (Nat.le_trans hrefresh.le hle_op))
            exact (ers_refreshCopyValRange_preserves_ne.1 hr_i _ σ τ' hnm_i).trans (congrFun (hwin_d σ h1 h2) τ')
          have hagr_1 : SymEnvValsAgreeOn Ω env_pl (env_base.withVals (u_i ∘ upd_done)) := by
            refine SymEnvValsAgreeOn_trans_sub hagr_d ?_ (fun _ h => h) (fun _ h => h)
            refine ⟨fun σ hσ τ' => ?_, fun ℓ _ _ => by simp [SymExecEnv.withVals, ers_refreshCopyValRange_stat_eq.1 hr_i], rfl⟩
            have hlt_s := Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms Ω σ hσ) (Nat.le_trans hs_op_le hle_op)
            have hnm_i : σ ∉ ns_i := fun hmi => Nat.not_lt_of_ge (hb_i.2 σ hmi).1 hlt_s
            exact ers_refreshCopyValRange_preserves_ne.1 hr_i _ σ τ' hnm_i
          have hm1' : (pending ++ [(v_i, τ, mv_1, ty_1)]).map Prod.fst = vs_done ++ [v_i] := by
            simp [List.map_append, hm1]
          have hm2' : (pending ++ [(v_i, τ, mv_1, ty_1)]).map (fun e => e.2.1) =
              List.replicate (pending ++ [(v_i, τ, mv_1, ty_1)]).length τ := by
            simp [List.map_append, hm2, ers_replicate_append_singleton]
          ihave Hvv_app := ers_bigSepL2_snoc (fun mv ty => val_valid T pc.env mv ty)
            (pending.map (fun e => e.2.2.1)) (pending.map (fun e => e.2.2.2)) mv_1 ty_1 $$ HvvL Hvv_1
          have hmap1 : (pending ++ [(v_i, τ, mv_1, ty_1)]).map (fun e => e.2.2.1) =
              pending.map (fun e => e.2.2.1) ++ [mv_1] := by simp
          have hmap2 : (pending ++ [(v_i, τ, mv_1, ty_1)]).map (fun e => e.2.2.2) =
              pending.map (fun e => e.2.2.2) ++ [ty_1] := by simp
          irevert Hvv_app; rw [← hmap1, ← hmap2]; iintro Hvv_app
          iapply ih k' s_m (vs_done ++ [v_i]) vs_r ns_r (u_i ∘ upd_done) u_r
            (pending ++ [(v_i, τ, mv_1, ty_1)])
            (fun mvs => Φ_cur (mv_1 :: mvs))
            (Nat.le_trans hle_op hb_i.1) hlen' (fun m_x hm_x => hms m_x (.tail _ hm_x))
            hr_r hfr_done' hm1' hm2' (by simp [hlen_p]) hbound_1 hns_1 hsrc_1 hwin_1 hagr_1
            $$ Hsim_1 Hvv_app
          iintro %triples_sfx %⟨hp1, hp2, hp3⟩ Hsim_fin Hvv_fin
          ihave Hdone' := Hdone $$ %((v_i, τ, mv_1, ty_1) :: triples_sfx)
          have hcomp_upd : ((u_r ∘ u_i) ∘ upd_done) = (u_r ∘ u_i ∘ upd_done) := rfl
          irevert Hdone' Hsim_fin Hvv_fin
          simp only [List.append_assoc, List.singleton_append, List.map_cons]
          rw [hcomp_upd]
          iintro Hdone' Hsim_fin Hvv_fin
          iapply Hdone' $$ [] Hsim_fin Hvv_fin
          ipureintro
          simp only [List.append_assoc, List.singleton_append] at hp1 hp2 hp3 ⊢
          exact ⟨by simpa [List.append_assoc] using hp1,
            by simpa [Nat.add_assoc, Nat.add_comm 1] using hp2,
            by simpa [Nat.add_assoc, Nat.add_comm 1] using hp3⟩

theorem ers_evalOperandRange_repeatCopy_list
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_op s₁ : SymId} {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {op : MiniRust.LLBC.Reg.Operand} {v : SymVal} {τ : SymTy} {n : Nat}
    {vs : List SymVal} {newSyms : List SymId} {upd : SymValEnv sc.ctx → SymValEnv sc.ctx}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hop : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_op Ω op v τ Ω' it_op)
    (hnm : op.isNonMoving = true)
    (hop_ast : fdOperandAstWf krate fd sc.ctx.aliasFuel op = true)
    (href : RefreshCopyValListRange krate sc.ctx Ω' s_op s₁ (List.replicate n v) vs newSyms upd)
    (mElems : List ValueExpr) (hlen_m : mElems.length = n)
    (hElems : ∀ m ∈ mElems, ∃ e,
      OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase e ∧
      ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv e m)
    (Φ_list : List MrValue → IProp GF)
    (Φ_op : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_op env_exec) Φ_op -∗
      (∀ (env_base : SymExecEnv sc.ctx) (a_base : sc.ctx.carrier τ) (env_fin : SymExecEnv sc.ctx)
         (triples : List (PendingEntry T)),
        let env_out := env_base.withVals upd
        iprop(⌜SymEnvValsAgreeSymOn Ω' env_exec env_out ∧
          (pushPendingAnons Ω' vs).freshSym ≤ s₁ ∧
          triples.map Prod.fst = vs ∧
          triples.map (fun e => e.2.1) = List.replicate n τ ∧
          triples.length = n ∧
          SymEnvValsAgreeOn Ω' env_fin env_out ∧
          (∀ σ τ', (∃ w ∈ vs, w.hasExactSymBinding σ τ' = true) →
            env_out.vals.sym σ τ' = env_fin.vals.sym σ τ') ∧
          (env_out = env_fin ∨
            (∀ w ∈ vs, (∀ σ, w.containsSymB σ = false) ∧
              ((∀ σ, w.containsSym σ = false) ∨ ∃ σ, w = .sym σ τ))) ∧
          env_out.vals.stat = env_fin.vals.stat ∧
          env_out.backs = env_fin.backs ∧
          env_out.innerOrigin = env_fin.innerOrigin ∧
          env_out.usedOrigins = env_fin.usedOrigins⌝ -∗
        Φ_op (env_base, a_base) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' triples env_fin extHook -∗
        ([∗list] mv; ty_mr ∈ triples.map (fun e => e.2.2.1); triples.map (fun e => e.2.2.2),
          val_valid T pc.env mv ty_mr) -∗
        Φ_list (triples.map (fun e => e.2.2.1)))) -∗
      LValListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mElems Φ_list := by
  have hΩ_eq := (ers_evalOperandRange_nonMoving_state_eq hop hnm).symm
  subst hΩ_eq
  have hs_op_le : Ω.freshSym ≤ s_op := Nat.le_trans hs₀ (EvalOperandRange.le hop)
  have hs_vs_le : (pushPendingAnons Ω vs).freshSym ≤ s₁ := by
    have hv_lt : ∀ σ', v.containsSym σ' = true → σ' < s₁ := fun σ' hc' => by
      have hs_le := evalOperandRange_freshSym_le (vs := []) hs₀ hop
      rw [List.nil_append] at hs_le
      have hlt_op := Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms (pushPendingAnons Ω [v]) σ'
        ((mem_allSyms_iff_containsSym _ σ').mpr
          (Or.inr (Or.inl ⟨Ω.freshAnon, v, SymState.getAnon?_setAnon_self Ω _ v, hc'⟩)))) hs_le
      exact Nat.lt_of_lt_of_le hlt_op href.le
    refine freshSym_le_of_all_lt
      (Nat.le_trans (freshSym_pos Ω) (Nat.le_trans hs_op_le href.le)) ?_
    intro σ hσ; rw [mem_allSyms_iff_containsSym] at hσ
    rcases hσ with ⟨x, w, hx, hwc⟩ | ⟨u, w, hu, hwc⟩ | ⟨A, hA, hAc⟩
    · rw [pushPendingAnons_getLocal?] at hx
      exact Nat.lt_of_lt_of_le
        (SymState.freshSym_gt_allSyms Ω σ ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inl ⟨x, w, hx, hwc⟩)))
        (Nat.le_trans hs_op_le href.le)
    · rcases (pushPendingAnons_exists_anon_iff Ω vs w).mp ⟨u, hu⟩ with ⟨u₀, hu₀⟩ | hw_m
      · exact Nat.lt_of_lt_of_le
          (SymState.freshSym_gt_allSyms Ω σ ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inl ⟨u₀, w, hu₀, hwc⟩))))
          (Nat.le_trans hs_op_le href.le)
      · exact ers_symVal_containsSym_refresh_lt.2 href (Nat.le_refl _)
          (fun a ha => (List.mem_replicate.mp ha).2 ▸ hv_lt) w hw_m σ hwc
    · rw [pushPendingAnons_abs] at hA
      exact Nat.lt_of_lt_of_le
        (SymState.freshSym_gt_allSyms Ω σ ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inr ⟨A, hA, hAc⟩))))
        (Nat.le_trans hs_op_le href.le)
  have constLoop :
      ∀ {a_c : sc.ctx.carrier τ}
        (hit_c : it_op = fun env => pure (env, a_c))
        (hc : ∀ s_a s_b, s_a ≤ s_b →
          EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s_a s_b Ω op v τ Ω it_op)
        (hplain : ∀ s_a s_b v' ns' u', RefreshCopyValRange krate sc.ctx Ω s_a s_b v v' ns' u' →
          v' = v ∧ u' = id)
        (hno_s : ∀ σ, v.containsSym σ = true → False)
        (hno_sb : ∀ σ, v.containsSymB σ = false)
        (hnb_v : boxDerefPtrPlacesInVal v = []),
        ⊢@{IProp GF} CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_op env_exec) Φ_op -∗
        (∀ (env_base : SymExecEnv sc.ctx) (a_base : sc.ctx.carrier τ) (env_fin : SymExecEnv sc.ctx)
           (triples : List (PendingEntry T)),
          let env_out := env_base.withVals upd
          iprop(⌜SymEnvValsAgreeSymOn Ω env_exec env_out ∧
            (pushPendingAnons Ω vs).freshSym ≤ s₁ ∧
            triples.map Prod.fst = vs ∧
            triples.map (fun e => e.2.1) = List.replicate n τ ∧
            triples.length = n ∧
            SymEnvValsAgreeOn Ω env_fin env_out ∧
            (∀ σ τ', (∃ w ∈ vs, w.hasExactSymBinding σ τ' = true) →
              env_out.vals.sym σ τ' = env_fin.vals.sym σ τ') ∧
            (env_out = env_fin ∨
              (∀ w ∈ vs, (∀ σ, w.containsSymB σ = false) ∧
                ((∀ σ, w.containsSym σ = false) ∨ ∃ σ, w = .sym σ τ))) ∧
            env_out.vals.stat = env_fin.vals.stat ∧
            env_out.backs = env_fin.backs ∧
            env_out.innerOrigin = env_fin.innerOrigin ∧
            env_out.usedOrigins = env_fin.usedOrigins⌝ -∗
          Φ_op (env_base, a_base) -∗
          CharonSimInvPending sc ci TermPost extPin fr Ω triples env_fin extHook -∗
          ([∗list] mv; ty_mr ∈ triples.map (fun e => e.2.2.1); triples.map (fun e => e.2.2.2),
            val_valid T pc.env mv ty_mr) -∗
          Φ_list (triples.map (fun e => e.2.2.1)))) -∗
        LValListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask th mElems Φ_list := by
      intro a_c hit_c hc hplain hno_s hno_sb hnb_v
      have href_pure : ∀ k s_a s_b vs' ns' u',
          RefreshCopyValListRange krate sc.ctx Ω s_a s_b (List.replicate k v) vs' ns' u' →
          vs' = List.replicate k v ∧ u' = id := by
        intro k; induction k with
        | zero => intro _ _ _ _ _ hr; cases hr; exact ⟨rfl, rfl⟩
        | succ k ih =>
          intro s_a s_b _ _ _ hr; cases hr with
          | cons hr1 hr2 =>
            obtain ⟨rfl, hu1⟩ := hplain _ _ _ _ _ hr1
            obtain ⟨hvs2, hu2⟩ := ih _ _ _ _ _ hr2
            rw [hvs2, hu1, hu2]; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := href_pure n s_op s₁ vs newSyms upd href
      iintro Hsim Hwp Hk
      irevert Hwp; rw [hit_c, wpWith_pure]; iintro Hwp
      iapply LValListWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      imod Hwp with Hφ; imodintro
      ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim
      iapply ers_repeatCopy_const_loop hwf hstab fr th hth env_exec hit_c hc hnb_v hop_ast
        n mElems [] env_exec Φ_list hlen_m hElems rfl rfl (SymEnvValsAgreeOn_refl _ _)
        rfl rfl rfl rfl $$ HsimP [] [Hφ Hk]
      · change (⊢ iprop([∗list] mv; ty_mr ∈ []; [], val_valid T pc.env mv ty_mr))
        iapply BigSepL2.bigSepL2_nil.mpr; itrivial
      · iintro %env_fin %triples_sfx %⟨hp1, hp2, hp3, hpf1, hpf2, hpf3, hpf4, hpf5⟩ Hsim_fin Hvv_fin
        irevert Hsim_fin Hvv_fin; simp only [List.nil_append]; iintro Hsim_fin Hvv_fin
        iapply Hk $$ %env_exec %a_c %env_fin %triples_sfx [] Hφ Hsim_fin Hvv_fin
        ipureintro
        refine ⟨SymEnvValsAgreeSymOn_refl _ _, hs_vs_le, by simpa using hp1, by simpa using hp2, by simpa using hp3,
          hpf1, fun σ τ' ⟨w, hw, hb⟩ => ?_,
          Or.inr fun w hw => ?_, hpf2, hpf3, hpf4, hpf5⟩
        · rcases List.mem_replicate.mp hw with ⟨_, rfl⟩
          exact False.elim (hno_s σ (ers_hasExactSymBinding_imp_containsSym _ hb))
        · rcases List.mem_replicate.mp hw with ⟨_, rfl⟩
          exact ⟨hno_sb, Or.inl fun σ => Bool.eq_false_iff.mpr (hno_s σ)⟩
  obtain ⟨n_op, hn_op⟩ := hop
  cases n_op with
  | zero =>
    dsimp only [EvalOperandAtRange] at hn_op
    cases hn_op with
    | constBool _ b llbcTy hty =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constBool hle b llbcTy hty⟩)
        (fun _ _ _ _ _ hr => by cases hr with | leafPlain => exact ⟨rfl, rfl⟩)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | constUInt _ uty iv llbcTy u h_u =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constUInt hle uty iv llbcTy u h_u⟩)
        (fun _ _ _ _ _ hr => by cases hr with | leafPlain => exact ⟨rfl, rfl⟩)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | constSInt _ ity iv llbcTy i h_i =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constSInt hle ity iv llbcTy i h_i⟩)
        (fun _ _ _ _ _ hr => by cases hr with | leafPlain => exact ⟨rfl, rfl⟩)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | constChar _ c llbcTy hty =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constChar hle c llbcTy hty⟩)
        (fun _ _ _ _ _ hr => by cases hr with | leafPlain => exact ⟨rfl, rfl⟩)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | constFn _ fp llbcTy rs heq =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constFn hle fp llbcTy rs heq⟩)
        (fun _ _ _ _ _ hr => by cases hr with | leafPlain => exact ⟨rfl, rfl⟩)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | constUnit _ llbcTy =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constUnit hle llbcTy⟩)
        (fun _ _ _ _ _ hr => by cases hr with | tuple hl => cases hl; exact ⟨rfl, rfl⟩ | leafPlain _ hl => simp at hl)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | constRefGlobal _ gid gs llbcTy entry hsglob hstat =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constRefGlobal hle gid gs llbcTy entry hsglob hstat⟩)
        (fun _ _ _ _ _ hr => by cases hr with | leafPlain => exact ⟨rfl, rfl⟩)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | constStr _ s llbcTy ℓ hsglob hloan hty hstat hbytes =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constStr hle s llbcTy ℓ hsglob hloan hty hstat hbytes⟩)
        (fun _ _ _ _ _ hr => by cases hr with | leafPlain => exact ⟨rfl, rfl⟩)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | copy | copyStatic | copyDynStatic | move => exact False.elim ‹False›
  | succ m_depth =>
    dsimp only [EvalOperandAtRange] at hn_op
    cases hn_op with
    | move => simp [MiniRust.LLBC.Reg.Operand.isNonMoving] at hnm
    | constBool _ b llbcTy hty =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constBool hle b llbcTy hty⟩)
        (fun _ _ _ _ _ hr => by cases hr with | leafPlain => exact ⟨rfl, rfl⟩)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | constUInt _ uty iv llbcTy u h_u =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constUInt hle uty iv llbcTy u h_u⟩)
        (fun _ _ _ _ _ hr => by cases hr with | leafPlain => exact ⟨rfl, rfl⟩)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | constSInt _ ity iv llbcTy i h_i =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constSInt hle ity iv llbcTy i h_i⟩)
        (fun _ _ _ _ _ hr => by cases hr with | leafPlain => exact ⟨rfl, rfl⟩)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | constChar _ c llbcTy hty =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constChar hle c llbcTy hty⟩)
        (fun _ _ _ _ _ hr => by cases hr with | leafPlain => exact ⟨rfl, rfl⟩)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | constFn _ fp llbcTy rs heq =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constFn hle fp llbcTy rs heq⟩)
        (fun _ _ _ _ _ hr => by cases hr with | leafPlain => exact ⟨rfl, rfl⟩)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | constUnit _ llbcTy =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constUnit hle llbcTy⟩)
        (fun _ _ _ _ _ hr => by cases hr with | tuple hl => cases hl; exact ⟨rfl, rfl⟩ | leafPlain _ hl => simp at hl)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | constRefGlobal _ gid gs llbcTy entry hsglob hstat =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constRefGlobal hle gid gs llbcTy entry hsglob hstat⟩)
        (fun _ _ _ _ _ hr => by cases hr with | leafPlain => exact ⟨rfl, rfl⟩)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | constStr _ s llbcTy ℓ hsglob hloan hty hstat hbytes =>
      exact constLoop rfl (fun _ _ hle => ⟨0, .constStr hle s llbcTy ℓ hsglob hloan hty hstat hbytes⟩)
        (fun _ _ _ _ _ hr => by cases hr with | leafPlain => exact ⟨rfl, rfl⟩)
        (fun _ hc => by simp [SymVal.containsSym] at hc) (fun _ => by simp [SymVal.containsSymB]) (by simp [boxDerefPtrPlacesInVal])
    | copyStatic hexpr hbounds hres ht hsglob htyPl hcopyTy hfr hb =>
      rename_i s_pl pl sp it_pl t gid entry σ_op
      have hle_pl : s₀ ≤ s_pl := EvalPlaceExprAtRange_le (m_depth + 1) hexpr
      iintro Hsim Hwp Hk
      icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
      irevert Hwp; dsimp only; rw [wpWith_bind_eq]; iintro Hwp
      iapply LValListWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      imod (ers_evalPlaceAndOperandAtRange_nonMoving_pure hNoUb (m_depth + 1)).1 hs₀ hexpr
        (by simpa [MiniRust.LLBC.Reg.Operand.isNonMoving] using hnm) env_exec _ $$ Hwp with
        ⟨%env_pl, %⟨hagr1, hit1, hlt1, hge1, hpur1⟩, Hwp₁⟩
      irevert Hwp₁; rw [wpWith_pure]; iintro >Hφ; imodintro
      ihave Hsim_pl_upd := ers_repeatCopy_step_pl_pure hwf hstab fr env_exec hs₀ ⟨m_depth + 1, hexpr⟩ env_pl hit1 $$ Hsim
      iapply LValListWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid $$ Hsim_pl_upd
      iintro Hsim_pl
      ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_pl extHook).mpr $$ Hsim_pl
      iapply ers_repeatCopy_copyStatic_loop hwf hstab fr th hth hs₀ hs_op_le hexpr hbounds hres ht hsglob
        htyPl hcopyTy hfr hb hop_ast env_pl hpur1 n mElems s_op [] vs newSyms id upd [] env_pl Φ_list
        (Nat.le_refl _) hlen_m hElems href hs_op_le rfl rfl rfl (fun _ hm => by cases hm) (fun _ _ => rfl)
        (fun _ _ _ _ => rfl) (fun _ => rfl) (SymEnvValsAgreeOn_refl _ _) (fun _ _ _ => rfl)
        (fun _ _ ⟨_, hw, _⟩ => by cases hw) rfl rfl rfl rfl $$ HsimP [] [Hφ Hk]
      · change (⊢ iprop([∗list] mv; ty_mr ∈ []; [], val_valid T pc.env mv ty_mr))
        iapply BigSepL2.bigSepL2_nil.mpr; itrivial
      · iintro %env_fin %triples_sfx %⟨hp1, hp2, hp3, hpf1, hpf2, hpf2b, hpf3, hpf4, hpf5, hpf6⟩ Hsim_fin Hvv_fin
        have hagr_tot : SymEnvValsAgreeSymOn Ω env_exec
            ((env_pl.insertVal σ_op entry.symTy entry.layer1).withVals upd) := by
          intro σ hσ τ'
          have hlt_s := Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms Ω σ hσ) hs₀
          have hnm_u : σ ∉ newSyms := fun hm =>
            Nat.not_lt_of_ge (href.bounds.2 σ hm).1
              (Nat.lt_of_lt_of_le hlt_s (Nat.le_trans (EvalPlaceExprAtRange_le (m_depth + 1) hexpr) (Nat.le_trans hb.1 (Nat.le_of_lt hb.2))))
          have hne_op : σ ≠ σ_op := fun he => (SymState.SymFresh_iff_not_mem_allSyms Ω σ_op).mp hfr (he ▸ hσ)
          rw [show ((env_pl.insertVal σ_op entry.symTy entry.layer1).withVals upd).vals.sym σ τ' =
              (env_pl.insertVal σ_op entry.symTy entry.layer1).vals.sym σ τ' from
              ers_refreshCopyValRange_preserves_ne.2 href _ σ τ' hnm_u]
          simp only [SymExecEnv.insertVal, SymValEnv.insert, hne_op, _root_.false_and]
          exact hagr1.1 σ hσ τ'
        irevert Hsim_fin Hvv_fin; simp only [List.nil_append]; iintro Hsim_fin Hvv_fin
        iapply Hk $$ %(env_pl.insertVal σ_op entry.symTy entry.layer1) %entry.layer1 %env_fin %triples_sfx
          [] Hφ Hsim_fin Hvv_fin
        ipureintro
        exact ⟨hagr_tot, hs_vs_le, by simpa using hp1, by simpa using hp2, by simpa using hp3,
          hpf1, by simpa using hpf2, Or.inr (fun w hw => let ⟨σ_w, he⟩ := hpf2b w (by simpa using hw);
            ⟨fun _ => by subst he; simp [SymVal.containsSymB], Or.inr ⟨σ_w, he⟩⟩), hpf3, hpf4, hpf5, hpf6⟩
    | copyDynStatic hexpr hbounds hres hstat hnotGlob htyPl hcopyTy hfr hb =>
      rename_i s_pl pl sp it_pl ℓ σ_op
      have hle_pl : s₀ ≤ s_pl := EvalPlaceExprAtRange_le (m_depth + 1) hexpr
      iintro Hsim Hwp Hk
      icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
      irevert Hwp; dsimp only; rw [wpWith_bind_eq]; iintro Hwp
      iapply LValListWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      imod (ers_evalPlaceAndOperandAtRange_nonMoving_pure hNoUb (m_depth + 1)).1 hs₀ hexpr
        (by simpa [MiniRust.LLBC.Reg.Operand.isNonMoving] using hnm) env_exec _ $$ Hwp with
        ⟨%env_pl, %⟨hagr1, hit1, hlt1, hge1, hpur1⟩, Hwp₁⟩
      cases hst : env_pl.vals.stat ℓ τ with
      | none =>
        irevert Hwp₁; iintro Hc
        imod wpWith_ub_elim_of_noUb (sc.MSpecs ci.γt) TermPost hNoUb "missing dynStatic loan val" _ $$ Hc with %hf
        exact False.elim hf
      | some a_d =>
        irevert Hwp₁; rw [wpWith_pure]; iintro >Hφ; imodintro
        ihave Hsim_pl_upd := ers_repeatCopy_step_pl_pure hwf hstab fr env_exec hs₀ ⟨m_depth + 1, hexpr⟩ env_pl hit1 $$ Hsim
        iapply LValListWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid $$ Hsim_pl_upd
        iintro Hsim_pl
        ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_pl extHook).mpr $$ Hsim_pl
        iapply ers_repeatCopy_copyDynStatic_loop hwf hstab fr th hth hs₀ hs_op_le hexpr hbounds hres hstat
          hnotGlob htyPl hcopyTy hfr hb hop_ast env_pl a_d hst hpur1 n mElems s_op [] vs newSyms id upd [] env_pl Φ_list
          (Nat.le_refl _) hlen_m hElems href hs_op_le rfl rfl rfl (fun _ hm => by cases hm) (fun _ _ => rfl)
          (fun _ _ _ _ => rfl) (fun _ => rfl) (SymEnvValsAgreeOn_refl _ _) (fun _ _ _ => rfl)
          (fun _ _ ⟨_, hw, _⟩ => by cases hw) rfl rfl rfl rfl $$ HsimP [] [Hφ Hk]
        · change (⊢ iprop([∗list] mv; ty_mr ∈ []; [], val_valid T pc.env mv ty_mr))
          iapply BigSepL2.bigSepL2_nil.mpr; itrivial
        · iintro %env_fin %triples_sfx %⟨hp1, hp2, hp3, hpf1, hpf2, hpf2b, hpf3, hpf4, hpf5, hpf6⟩ Hsim_fin Hvv_fin
          have hagr_tot : SymEnvValsAgreeSymOn Ω env_exec
              ((env_pl.insertVal σ_op τ a_d).withVals upd) := by
            intro σ hσ τ'
            have hlt_s := Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms Ω σ hσ) hs₀
            have hnm_u : σ ∉ newSyms := fun hm =>
              Nat.not_lt_of_ge (href.bounds.2 σ hm).1
                (Nat.lt_of_lt_of_le hlt_s (Nat.le_trans (EvalPlaceExprAtRange_le (m_depth + 1) hexpr) (Nat.le_trans hb.1 (Nat.le_of_lt hb.2))))
            have hne_op : σ ≠ σ_op := fun he => (SymState.SymFresh_iff_not_mem_allSyms Ω σ_op).mp hfr (he ▸ hσ)
            rw [show ((env_pl.insertVal σ_op τ a_d).withVals upd).vals.sym σ τ' =
                (env_pl.insertVal σ_op τ a_d).vals.sym σ τ' from
                ers_refreshCopyValRange_preserves_ne.2 href _ σ τ' hnm_u]
            simp only [SymExecEnv.insertVal, SymValEnv.insert, hne_op, _root_.false_and]
            exact hagr1.1 σ hσ τ'
          irevert Hsim_fin Hvv_fin; simp only [List.nil_append]; iintro Hsim_fin Hvv_fin
          iapply Hk $$ %(env_pl.insertVal σ_op τ a_d) %a_d %env_fin %triples_sfx
            [] Hφ Hsim_fin Hvv_fin
          ipureintro
          exact ⟨hagr_tot, hs_vs_le, by simpa using hp1, by simpa using hp2, by simpa using hp3,
            hpf1, by simpa using hpf2, Or.inr (fun w hw => let ⟨σ_w, he⟩ := hpf2b w (by simpa using hw);
              ⟨fun _ => by subst he; simp [SymVal.containsSymB], Or.inr ⟨σ_w, he⟩⟩), hpf3, hpf4, hpf5, hpf6⟩
    | copy valOf hexpr hbounds hres hread htyPl hnoL hnoMut hnoBot hcopyTy hrefresh hval =>
      rename_i s_pl pl sp it_pl t v_src ns_op u_op
      have hle_pl : s₀ ≤ s_pl := EvalPlaceExprAtRange_le (m_depth + 1) hexpr
      have hb_op := hrefresh.bounds
      have hsub_v := ers_readTargetVal_syms_sub_allSyms hread
      have hΩ_v : ∀ σ, v_src.containsSym σ = true → σ < Ω.freshSym :=
        fun σ hc => SymState.freshSym_gt_allSyms Ω σ (hsub_v σ hc)
      iintro Hsim Hwp Hk
      icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
      irevert Hwp; dsimp only; rw [wpWith_bind_eq]; iintro Hwp
      iapply LValListWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      imod (ers_evalPlaceAndOperandAtRange_nonMoving_pure hNoUb (m_depth + 1)).1 hs₀ hexpr
        (by simpa [MiniRust.LLBC.Reg.Operand.isNonMoving] using hnm) env_exec _ $$ Hwp with
        ⟨%env_pl, %⟨hagr1, hit1, hlt1, hge1, hpur1⟩, Hwp₁⟩
      cases hvo : valOf env_pl with
      | none =>
        irevert Hwp₁; iintro Hc
        imod wpWith_ub_elim_of_noUb (sc.MSpecs ci.γt) TermPost hNoUb "missing sym val" _ $$ Hc with %hf
        exact False.elim hf
      | some a_op =>
        irevert Hwp₁; rw [wpWith_pure]; iintro >Hφ; imodintro
        ihave Hsim_pl_upd := ers_repeatCopy_step_pl_pure hwf hstab fr env_exec hs₀ ⟨m_depth + 1, hexpr⟩ env_pl hit1 $$ Hsim
        iapply LValListWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid $$ Hsim_pl_upd
        iintro Hsim_pl
        have hupd_base_lupd : CharonSimInv sc ci TermPost extPin fr Ω env_pl extHook -∗
            LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
              (CharonSimInv sc ci TermPost extPin fr Ω (env_pl.withVals u_op) extHook) := by
          iintro Hspl
          ihave HsplP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_pl extHook).mpr $$ Hspl
          unfold CharonSimInvPending CharonStateInterpPending
          icases HsplP with ⟨%_, ⟨%wit, Hbody, Hpend⟩, Hpool, Hext⟩
          iapply LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask _
          icases hwf.withVals_refreshCopy_keepAnons_p2 ci.γt ci.γf fr Ω (List.map Prod.fst []) env_pl wit extHook
            ⟨s_pl, s_op, Nat.le_trans hs₀ hle_pl, hrefresh⟩
            (fun _ _ w hw => by simp at hw) $$ Hbody with
            ⟨%wit₁, %⟨hpres, _⟩, Hbody₁⟩
          imodintro
          iapply (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω (env_pl.withVals u_op) extHook).mp
          unfold CharonSimInvPending CharonStateInterpPending
          isplitr; · ipureintro; exact hNoUb
          isplitr [Hpool Hext]
          · iexists wit₁; isplitl [Hbody₁]; · iexact Hbody₁
            iapply (PendingRuntimeMatch_mono_wit ci TermPost [] rfl hpres); iexact Hpend
          · iframe Hpool Hext
        ihave Hsim_b_upd := hupd_base_lupd $$ Hsim_pl
        iapply LValListWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          $$ Hsim_b_upd
        iintro Hsim_base
        let env_base := env_pl.withVals u_op
        have hev_a : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_pl.vals v_src τ a_op :=
          (hval env_pl a_op).mp hvo
        have hns₀ : ∀ σ ∈ ns_op, ∀ τ', env_base.vals σ τ' = env_base.vals σ τ' := fun _ _ _ => rfl
        have hsrc₀ : ∀ σ, v_src.containsSym σ = true → ∀ τ', env_base.vals σ τ' = env_pl.vals σ τ' := by
          intro σ hc τ'
          have hlt_s := Nat.lt_of_lt_of_le (hΩ_v σ hc) (Nat.le_trans hs₀ hle_pl)
          have hnm_op : σ ∉ ns_op := fun hmo => Nat.not_lt_of_ge (hb_op.2 σ hmo).1 hlt_s
          exact ers_refreshCopyValRange_preserves_ne.1 hrefresh env_pl.vals σ τ' hnm_op
        have hwin₀ : ∀ σ, s₀ ≤ σ → σ < s_pl → env_base.vals.sym σ = env_pl.vals.sym σ := by
          intro σ _ h2; funext τ'
          have hnm_op : σ ∉ ns_op := fun hmo => Nat.not_lt_of_ge (hb_op.2 σ hmo).1 h2
          exact ers_refreshCopyValRange_preserves_ne.1 hrefresh env_pl.vals σ τ' hnm_op
        have hagr₀ : SymEnvValsAgreeOn Ω env_pl env_base :=
          ⟨fun σ hσ τ' => by
              have hlt_s := Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms Ω σ hσ) (Nat.le_trans hs₀ hle_pl)
              have hnm_op : σ ∉ ns_op := fun hmo => Nat.not_lt_of_ge (hb_op.2 σ hmo).1 hlt_s
              exact ers_refreshCopyValRange_preserves_ne.1 hrefresh env_pl.vals σ τ' hnm_op,
           fun ℓ _ _ => by simp [env_base, SymExecEnv.withVals, ers_refreshCopyValRange_stat_eq.1 hrefresh], rfl⟩
        have hid_base : env_base.withVals id = env_base := by cases env_base; rfl
        ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_base extHook).mpr $$ Hsim_base
        irevert HsimP; rw [← hid_base]; iintro HsimP
        iapply (ers_repeatCopy_copy_loop (TermPost := TermPost) (extPin := extPin)
          hwf hstab fr th hth valOf hs₀ hs_op_le hle_pl hexpr hbounds hres hread
          htyPl hnoL hnoMut hnoBot hcopyTy hrefresh hval hsub_v hΩ_v hb_op hop_ast env_pl a_op hev_a hpur1
          n mElems s_op [] vs newSyms id upd [] Φ_list (Nat.le_refl _) hlen_m hElems href
          hs_op_le rfl rfl rfl (fun _ hm => by cases hm) hns₀ hsrc₀ hwin₀
          (by rw [hid_base]; exact hagr₀)) $$ HsimP [] [Hφ Hk]
        · change (⊢ iprop([∗list] mv; ty_mr ∈ []; [], val_valid T pc.env mv ty_mr))
          iapply BigSepL2.bigSepL2_nil.mpr; itrivial
        · iintro %triples_sfx %⟨hp1, hp2, hp3⟩ Hsim_fin Hvv_fin
          have hagr_fin : SymEnvValsAgreeOn Ω (env_base.withVals upd) (env_base.withVals upd) :=
            SymEnvValsAgreeOn_refl _ _
          have hagr_tot : SymEnvValsAgreeSymOn Ω env_exec (env_base.withVals upd) := by
            intro σ hσ τ'
            have hlt_s := Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms Ω σ hσ) hs₀
            have hnm_u : σ ∉ newSyms := fun hmu =>
              Nat.not_lt_of_ge (href.bounds.2 σ hmu).1 (Nat.lt_of_lt_of_le hlt_s (Nat.le_trans hle_pl hrefresh.le))
            have hnm_op : σ ∉ ns_op := fun hmo =>
              Nat.not_lt_of_ge (hb_op.2 σ hmo).1 (Nat.lt_of_lt_of_le hlt_s hle_pl)
            dsimp only [SymExecEnv.withVals]
            rw [ers_refreshCopyValRange_preserves_ne.2 href env_base.vals σ τ' hnm_u]
            dsimp only [env_base, SymExecEnv.withVals]
            rw [ers_refreshCopyValRange_preserves_ne.1 hrefresh env_pl.vals σ τ' hnm_op]
            exact hagr1.1 σ hσ τ'
          irevert Hsim_fin Hvv_fin; simp only [List.nil_append, Function.comp_id]; iintro Hsim_fin Hvv_fin
          iapply Hk $$ %env_base %a_op %(env_base.withVals upd) %triples_sfx [] Hφ Hsim_fin Hvv_fin
          ipureintro
          exact ⟨hagr_tot, hs_vs_le, by simpa using hp1, by simpa using hp2, by simpa using hp3,
            hagr_fin, fun _ _ _ => rfl, Or.inl rfl, rfl, rfl, rfl, rfl⟩

end RepeatCopyHelpers

end Aeneas.IrisWP
