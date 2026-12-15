/-
  Phase-2 `substLoan` (`CharonStateInterp_substLoan` with 0-Step Ghost Loan Evacuation) &
  `substSymB` Helper Library (`Aeneas.IrisWP.OwnStateSubstAndDagCore`, Milestone `M47` Part 2 / Barrier `B3a`).

  Imports `OwnStateLedger` (`OwnStateLedger_p2_stage.lean`) alongside `OwnStateDagCombinators`
  (`OwnStateDagCombinators_p2_stage.lean`), keeping every module cleanly `≤ 3,450` LoC with
  `0` `sorry`s, `0` banned tokens, 9-field `CharonExtPinHook`, raw-`Ω` `ExtRootLoanMapInj`,
  `InterpAbsShrDagEager`, 7-field `CharonWireCoherent`, `AnonMutPayloads`, `OwnAnonPolyVals`,
  `LocalShrSidecar`, `AbsShrSidecar`, and `[P2-1]` `ectx'.edgeRes`/`consumers`.
-/
import Proofs.Aeneas.IrisWP.OwnStateLedger
import Proofs.Aeneas.IrisWP.OwnStateDagCombinators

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

section ZeroUnfoldSubstAndSplit

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem os_rat_perm_sum_eq : ∀ {xs ys : List Rat}, xs.Perm ys → xs.sum = ys.sum
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [os_rat_perm_sum_eq h]
  | _, _, .swap _ _ _ => by simp only [List.sum_cons]; grind
  | _, _, .trans h1 h2 => (os_rat_perm_sum_eq h1).trans (os_rat_perm_sum_eq h2)

/-! #### 2.5a `substLoan` (`StateRelStepWithEnv.substLoan`) -/

private theorem os_val_substLoan_containsLoan_rev (ℓ_new ℓ_old ℓ' : LLBC.Loan) :
    ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).containsLoan ℓ' = true →
      ∃ ℓ₀, v.containsLoan ℓ₀ = true ∧ ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
  intro v; induction v using SymVal.ind with
  | loanMut ℓ₀ _ | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    intro h; exact ⟨ℓ₀, by simp [SymVal.containsLoan],
      by simpa [SymVal.substLoan, SymVal.containsLoan] using h.symm⟩
  | borrowMut ℓ₀ inner ih =>
    intro h; simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with heq | hs
    · exact ⟨ℓ₀, by simp [SymVal.containsLoan], by simpa using heq⟩
    · obtain ⟨ℓ₁, h1, he⟩ := ih hs; exact ⟨ℓ₁, by simp [SymVal.containsLoan, h1], he⟩
  | loanShr ℓ₀ snap ih =>
    intro h; simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with heq | hs
    · exact ⟨ℓ₀, by simp [SymVal.containsLoan], by simpa using heq⟩
    · obtain ⟨ℓ₁, h1, he⟩ := ih hs; exact ⟨ℓ₁, by simp [SymVal.containsLoan, h1], he⟩
  | box _ ih =>
    intro h; obtain ⟨ℓ₀, h0, he⟩ := ih (by simpa [SymVal.substLoan, SymVal.containsLoan] using h)
    exact ⟨ℓ₀, by simpa [SymVal.containsLoan] using h0, he⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsLoan,
      List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
    rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩; obtain ⟨ℓ₀, h0, he⟩ := ih f hf hc
    exact ⟨ℓ₀, by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h0⟩, he⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro h; simp [SymVal.substLoan, SymVal.containsLoan] at h

private theorem os_val_substLoan_containsBorrowMut_rev (ℓ_new ℓ_old ℓ' : LLBC.Loan) :
    ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ' = true →
      ∃ ℓ₀, v.containsBorrowMut ℓ₀ = true ∧ ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
  intro v; induction v using SymVal.ind with
  | borrowMut ℓ₀ inner ih =>
    intro h; simp only [SymVal.substLoan, SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with heq | hs
    · exact ⟨ℓ₀, by simp [SymVal.containsBorrowMut], by simpa using heq⟩
    · obtain ⟨ℓ₁, h1, he⟩ := ih hs; exact ⟨ℓ₁, by simp [SymVal.containsBorrowMut, h1], he⟩
  | box _ ih | loanShr _ _ ih =>
    intro h; obtain ⟨ℓ₀, h0, he⟩ := ih (by simpa [SymVal.substLoan, SymVal.containsBorrowMut] using h)
    exact ⟨ℓ₀, by simpa [SymVal.containsBorrowMut] using h0, he⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsBorrowMut,
      List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
    rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩; obtain ⟨ℓ₀, h0, he⟩ := ih f hf hc
    exact ⟨ℓ₀, by simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h0⟩, he⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    intro h; simp [SymVal.substLoan, SymVal.containsBorrowMut] at h

private theorem os_val_hasLoanMutAt_substLoan_rev (ℓ_new ℓ_old ℓ' : LLBC.Loan) (ty : SymTy) :
    ∀ {v : SymVal}, SymValHasLoanMutAt ℓ' ty (v.substLoan ℓ_new ℓ_old) →
      ∃ ℓ₀, SymValHasLoanMutAt ℓ₀ ty v ∧ ℓ' = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
  intro v h; induction v using SymVal.ind with
  | loanMut ℓ₀ ty₀ =>
    simp only [SymVal.substLoan] at h; cases h; exact ⟨ℓ₀, .loanMut, rfl⟩
  | borrowMut _ inner ih =>
    simp only [SymVal.substLoan] at h; cases h with | borrowMut h' =>
      obtain ⟨ℓ₀, h0, he⟩ := ih h'; exact ⟨ℓ₀, .borrowMut h0, he⟩
  | loanShr _ snap ih =>
    simp only [SymVal.substLoan] at h; cases h with | loanShr h' =>
      obtain ⟨ℓ₀, h0, he⟩ := ih h'; exact ⟨ℓ₀, .loanShr h0, he⟩
  | box inner ih =>
    simp only [SymVal.substLoan] at h; cases h with | box h' =>
      obtain ⟨ℓ₀, h0, he⟩ := ih h'; exact ⟨ℓ₀, .box h0, he⟩
  | tuple fs ih =>
    simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | tuple hm h' =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
      obtain ⟨ℓ₀, h0, he⟩ := ih f hf h'; exact ⟨ℓ₀, .tuple hf h0, he⟩
  | variant _ _ _ fs ih =>
    simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | variant hm h' =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
      obtain ⟨ℓ₀, h0, he⟩ := ih f hf h'; exact ⟨ℓ₀, .variant hf h0, he⟩
  | array _ fs ih =>
    simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | array hm h' =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
      obtain ⟨ℓ₀, h0, he⟩ := ih f hf h'; exact ⟨ℓ₀, .array hf h0, he⟩
  | slice _ fs ih =>
    simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with | slice hm h' =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩
      obtain ⟨ℓ₀, h0, he⟩ := ih f hf h'; exact ⟨ℓ₀, .slice hf h0, he⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp only [SymVal.substLoan] at h; cases h

private theorem os_hasLoanMutAt_val_containsLoan {ℓ : LLBC.Loan} {ty : SymTy} :
    ∀ {v : SymVal}, SymValHasLoanMutAt ℓ ty v → v.containsLoan ℓ = true
  | _, .loanMut => by simp [SymVal.containsLoan]
  | _, .borrowMut h => by simp [SymVal.containsLoan, os_hasLoanMutAt_val_containsLoan h]
  | _, .loanShr h => by simp [SymVal.containsLoan, os_hasLoanMutAt_val_containsLoan h]
  | _, .box h => by simp [SymVal.containsLoan, os_hasLoanMutAt_val_containsLoan h]
  | _, .tuple hm h | _, .variant hm h | _, .array hm h | _, .slice hm h => by
    simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, os_hasLoanMutAt_val_containsLoan h⟩

private theorem os_substLoan_containsSymTy_rev (ℓ_new ℓ_old : LLBC.Loan) (σ : SymId) (τ₀ : SymTy) :
    ∀ v : SymVal, SymValContainsSymTy σ τ₀ (v.substLoan ℓ_new ℓ_old) → SymValContainsSymTy σ τ₀ v
  | .sym _ _, h => by simpa [SymVal.substLoan] using h
  | .box _, h => by
    simp only [SymVal.substLoan] at h; cases h with | box h' => exact .box (os_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ _ h')
  | .borrowMut _ _, h => by
    simp only [SymVal.substLoan] at h; cases h with | borrowMut h' => exact .borrowMut (os_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ _ h')
  | .loanShr _ _, h => by
    simp only [SymVal.substLoan] at h; cases h with | loanShr h' => exact .loanShr (os_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ _ h')
  | .tuple fs, h => by
    simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with
    | tuple hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .tuple hf (os_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ f h')
  | .variant _ _ _ fs, h => by
    simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with
    | variant hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .variant hf (os_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ f h')
  | .array _ fs, h => by
    simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with
    | array hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .array hf (os_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ f h')
  | .slice _ fs, h => by
    simp only [SymVal.substLoan, osib_map_attach_substLoan] at h; cases h with
    | slice hm h' => rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .slice hf (os_substLoan_containsSymTy_rev ℓ_new ℓ_old σ τ₀ f h')
  | .bool _, h | .int _ _, h | .char _, h | .fnDef _, h | .boxDerefPtr _ _, h | .bot _, h
  | .loanMut _ _, h | .borrowShr _ _, h | .borrowRes _ _, h | .borrowFake _, h | .symB _ _, h | .ignored _, h => by
    simp only [SymVal.substLoan] at h; cases h

theorem os_map_attach_substSymB (σ_new σ_old : SymId) (fs : List SymVal) :
    (fs.attach.map fun x => x.val.substSymB σ_new σ_old) = fs.map (SymVal.substSymB σ_new σ_old) := by
  induction fs with | nil => rfl | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (x.substSymB σ_new σ_old :: ·) ih

private theorem os_ty?_tuple_step (f : SymVal) (fs : List SymVal) :
    (SymVal.tuple (f :: fs)).ty? =
      Option.bind f.ty? (fun t => match (SymVal.tuple fs).ty? with
        | some (.tuple ts) => some (.tuple (t :: ts)) | _ => none) := by
  have h_opt : ∀ (t : SymTy) (o : Option (List SymTy)),
      Option.map SymTy.tuple (do let ts ← o; Pure.pure (t :: ts)) =
        match Option.map SymTy.tuple o with | some (.tuple ts) => some (.tuple (t :: ts)) | _ => none :=
    fun t o => by cases o <;> rfl
  conv => lhs; rw [SymVal.ty?.eq_def]; dsimp only; arg 2; whnf
  cases hf : f.ty? with
  | none => dsimp only; rw [hf]; rfl
  | some t =>
    dsimp only; rw [hf]; dsimp only
    conv => rhs; rw [Option.bind_some, SymVal.ty?.eq_def]; dsimp only
    exact h_opt t _

private theorem os_ty?_subst_tuple (g : SymVal → SymVal) :
    ∀ fs : List SymVal, (∀ f ∈ fs, (g f).ty? = f.ty?) →
      (SymVal.tuple (fs.map g)).ty? = (SymVal.tuple fs).ty?
  | [], _ => rfl
  | f :: fs, hf => by
    simp only [List.map_cons, os_ty?_tuple_step, hf f (.head _),
      os_ty?_subst_tuple g fs (fun z hz => hf z (.tail _ hz))]

private theorem os_ty?_substLoan (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).ty? = v.ty? := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | variant _ _ _ _ | array _ _ | slice _ _
  | boxDerefPtr _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    rw [SymVal.substLoan.eq_def]; all_goals try simp [SymVal.ty?]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rw [SymVal.substLoan.eq_def, SymVal.ty?.eq_def, SymVal.ty?.eq_def]; simp [ih]
  | tuple fs ih =>
    rw [SymVal.substLoan.eq_def]; simp only [osib_map_attach_substLoan]
    exact os_ty?_subst_tuple _ fs ih

private theorem os_ty?_substSymB (σ_new σ_old : SymId) :
    ∀ v : SymVal, (v.substSymB σ_new σ_old).ty? = v.ty? := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | variant _ _ _ _ | array _ _ | slice _ _
  | boxDerefPtr _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    rw [SymVal.substSymB.eq_def]; all_goals try simp [SymVal.ty?]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rw [SymVal.substSymB.eq_def, SymVal.ty?.eq_def, SymVal.ty?.eq_def]; simp [ih]
  | tuple fs ih =>
    rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]
    exact os_ty?_subst_tuple _ fs ih

private theorem os_absBorrowMutPointeeTy?_eq_ty? {v : SymVal} (h : ∀ t, v ≠ .ignored t) :
    v.absBorrowMutPointeeTy? = v.ty? := by
  cases v with | ignored t => exact absurd rfl (h t) | _ => rfl

theorem os_absBorrowMutPointeeTy?_substLoan (ℓ_new ℓ_old : LLBC.Loan) (v : SymVal) :
    (v.substLoan ℓ_new ℓ_old).absBorrowMutPointeeTy? = v.absBorrowMutPointeeTy? := by
  by_cases hig : ∃ t, v = .ignored t
  · obtain ⟨t, rfl⟩ := hig; rw [SymVal.substLoan.eq_def]
  · have hne2 : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
    have hne1 : ∀ t, v.substLoan ℓ_new ℓ_old ≠ .ignored t := fun t h => by
      cases v <;> simp [SymVal.substLoan] at h
      exact hne2 t (by subst h; rfl)
    rw [os_absBorrowMutPointeeTy?_eq_ty? hne1, os_absBorrowMutPointeeTy?_eq_ty? hne2, os_ty?_substLoan]

theorem os_absBorrowMutPointeeTy?_substSymB (σ_new σ_old : SymId) (v : SymVal) :
    (v.substSymB σ_new σ_old).absBorrowMutPointeeTy? = v.absBorrowMutPointeeTy? := by
  by_cases hig : ∃ t, v = .ignored t
  · obtain ⟨t, rfl⟩ := hig; rw [SymVal.substSymB.eq_def]
  · have hne2 : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
    have hne1 : ∀ t, v.substSymB σ_new σ_old ≠ .ignored t := fun t h => by
      cases v <;> simp [SymVal.substSymB] at h
      exact hne2 t (by subst h; rfl)
    rw [os_absBorrowMutPointeeTy?_eq_ty? hne1, os_absBorrowMutPointeeTy?_eq_ty? hne2, os_ty?_substSymB]

private theorem os_shrReqsLookup_substLoan
    (ℓ_new ℓ_old : LLBC.Loan) (rs : List (LLBC.Loan × Qp))
    (hno_new : ∀ p ∈ rs, p.1 ≠ ℓ_new) (e_root : LLBC.Loan) (hne : e_root ≠ ℓ_new) :
    shrReqsLookup (rs.map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q))
      (if e_root == ℓ_old then ℓ_new else e_root) = shrReqsLookup rs e_root := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨ℓ, q⟩
    have hp_ne := hno_new (ℓ, q) (.head _)
    have hit : ((if ℓ == ℓ_old then ℓ_new else ℓ) == (if e_root == ℓ_old then ℓ_new else e_root)) = (ℓ == e_root) := by
      by_cases h1 : ℓ = ℓ_old <;> by_cases h2 : e_root = ℓ_old
      · subst h1 h2; simp
      · simp [h1, beq_false_of_ne h2, beq_false_of_ne (Ne.symm h2), beq_false_of_ne hne.symm]
      · simp [beq_false_of_ne h1, h2, beq_false_of_ne hp_ne]
      · simp [beq_false_of_ne h1, beq_false_of_ne h2]
    simp only [shrReqsLookup, List.map_cons, List.find?_cons]
    rw [hit]
    cases hℓe : (ℓ == e_root)
    · dsimp only; exact ih (fun x hx => hno_new x (.tail _ hx))
    · rfl

private theorem os_extRootLoanMapInj_substLoan {ext : ExtSigEnv} {Ω : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    (hinj : ExtRootLoanMapInj ext Ω sglob L) (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hnotStat : Ω.getStaticLoan? ℓ_old = none)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hnot_ext : ℓ_new ∉ ext.mutLoans) :
    ExtRootLoanMapInj ext (Ω.substLoan ℓ_new ℓ_old) sglob L' := by
  let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
  have hL_ren : ∀ ℓ₀, ℓ₀ ≠ ℓ_new → L' (ren ℓ₀) = L ℓ₀ := fun ℓ₀ hne₀ =>
    osib_substLoan_loan_eq hL_new hL_ne hne₀
  have hbm_rev : ∀ ℓ', (Ω.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ' → ℓ' ∈ ext.mutLoans →
      ExtMutInState ext Ω ℓ' ∧ ℓ' ≠ ℓ_new ∧ ℓ' ≠ ℓ_old := fun ℓ' hcb hmut => by
    have hne_n : ℓ' ≠ ℓ_new := fun heq => hnot_ext (heq ▸ hmut)
    have hcb₀ : ∃ ℓ₀, Ω.containsBorrowMut ℓ₀ ∧ ℓ' = ren ℓ₀ := by
      rcases hcb with ⟨x, v', hx, hc⟩ | ⟨u, v', hu, hc⟩ | ⟨A', hA', hAc⟩
      · simp only [SymState.substLoan_getLocal?, Option.map_eq_some_iff] at hx
        rcases hx with ⟨s, hs, heq⟩; cases s with | dead _ => cases heq | live v =>
          simp only [LocalSlot.substLoan, LocalSlot.live.injEq] at heq; subst heq
          obtain ⟨ℓ₀, h0, rfl⟩ := os_val_substLoan_containsBorrowMut_rev ℓ_new ℓ_old ℓ' v hc
          exact ⟨ℓ₀, Or.inl ⟨x, v, hs, h0⟩, rfl⟩
      · simp only [SymState.substLoan_getAnon?, Option.map_eq_some_iff] at hu
        rcases hu with ⟨v, hv, rfl⟩
        obtain ⟨ℓ₀, h0, rfl⟩ := os_val_substLoan_containsBorrowMut_rev ℓ_new ℓ_old ℓ' v hc
        exact ⟨ℓ₀, Or.inr (Or.inl ⟨u, v, hv, h0⟩), rfl⟩
      · simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
        simp only [RegionAbs.containsBorrowMut, RegionAbs.substLoan, List.mem_map, List.any_eq_true] at hAc
        rcases hAc with ⟨e', ⟨e, he, rfl⟩, hce⟩
        cases e with
        | borrowMut ℓ₀ v =>
          simp only [AbsProjEntry.substLoan, AbsProjEntry.containsBorrowMut, Bool.or_eq_true] at hce
          rcases hce with heq | hv
          · exact ⟨ℓ₀, Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsBorrowMut]⟩⟩), beq_iff_eq.mp heq⟩
          · obtain ⟨ℓ₁, h1, rfl⟩ := os_val_substLoan_containsBorrowMut_rev ℓ_new ℓ_old ℓ' v hv
            exact ⟨ℓ₁, Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsBorrowMut, h1]⟩⟩), rfl⟩
        | loanShr ℓ₀ sn =>
          simp only [AbsProjEntry.substLoan, AbsProjEntry.containsBorrowMut] at hce
          obtain ⟨ℓ₁, h1, rfl⟩ := os_val_substLoan_containsBorrowMut_rev ℓ_new ℓ_old ℓ' sn hce
          exact ⟨ℓ₁, Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsBorrowMut, h1]⟩⟩), rfl⟩
        | _ => simp [AbsProjEntry.substLoan, AbsProjEntry.containsBorrowMut] at hce
    obtain ⟨ℓ₀, h0, heq⟩ := hcb₀
    have hne_o : ℓ₀ ≠ ℓ_old := fun h => by
      simp only [ren, h, beq_self_eq_true, ↓reduceIte] at heq; exact hne_n heq
    have heq' : ℓ' = ℓ₀ := by simp only [ren, beq_false_of_ne hne_o, Bool.false_eq_true, ↓reduceIte] at heq; exact heq
    subst heq'
    exact ⟨⟨hmut, h0⟩, hne_n, hne_o⟩
  have hns_lift : ∀ ℓ', (SymHoleHostedLoanShr (Ω.substLoan ℓ_new ℓ_old) ℓ' ∨
        SymHoleHostedLoanMut (Ω.substLoan ℓ_new ℓ_old) ℓ' ∨ ExtMutInState ext (Ω.substLoan ℓ_new ℓ_old) ℓ') →
      ∃ ℓ₀, (SymHoleHostedLoanShr Ω ℓ₀ ∨ SymHoleHostedLoanMut Ω ℓ₀ ∨ ExtMutInState ext Ω ℓ₀) ∧
        ℓ' = ren ℓ₀ ∧ L' (ren ℓ₀) = L ℓ₀ := fun ℓ' hns => by
    rcases hns with ⟨h', sn', hr'⟩ | ⟨h', ty', hr'⟩ | ⟨hmut, hcb⟩
    · obtain ⟨h, v, hr, _, hw⟩ := osib_hole_read?_substLoan_rev hr'
      cases v <;> simp only [SymVal.substLoan] at hw <;> try contradiction
      rename_i ℓ₀ sn₀; injection hw with hℓ _; subst hℓ
      have hfr := osib_hole_read?_fresh hfresh hr
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
      exact ⟨ℓ₀, Or.inl ⟨h, sn₀, hr⟩, rfl, hL_ren ℓ₀ hfr.1.symm⟩
    · obtain ⟨h, v, hr, _, hw⟩ := osib_hole_read?_substLoan_rev hr'
      cases v <;> simp only [SymVal.substLoan] at hw <;> try contradiction
      rename_i ℓ₀ ty₀; injection hw with hℓ _; subst hℓ
      have hfr := osib_hole_read?_fresh hfresh hr
      simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hfr
      exact ⟨ℓ₀, Or.inr (Or.inl ⟨h, ty₀, hr⟩), rfl, hL_ren ℓ₀ hfr.symm⟩
    · obtain ⟨hex, hne_n, hne_o⟩ := hbm_rev ℓ' hcb hmut
      exact ⟨ℓ', Or.inr (Or.inr hex), by simp [ren, hne_o], hL_ren ℓ' hne_n⟩
  have hroot_lift : ∀ ℓ', IsExtPhysicalRootLoan ext (Ω.substLoan ℓ_new ℓ_old) sglob ℓ' →
      ∃ ℓ₀, IsExtPhysicalRootLoan ext Ω sglob ℓ₀ ∧ ℓ' = ren ℓ₀ ∧ L' (ren ℓ₀) = L ℓ₀ := fun ℓ' hr => by
    rcases hr with h1 | h2 | h3 | h4
    · obtain ⟨ℓ₀, hns₀, h1, h2⟩ := hns_lift ℓ' (Or.inl h1)
      exact ⟨ℓ₀, hns₀.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)), h1, h2⟩
    · rw [SymState.substLoan_getStaticLoan?] at h2
      have hne_n : ℓ' ≠ ℓ_new := fun heq => hfresh (heq ▸ Or.inr (Or.inr (Or.inl h2)))
      have hne_o : ℓ' ≠ ℓ_old := fun heq => by
        obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp h2; rw [heq, hnotStat] at hty; cases hty
      exact ⟨ℓ', Or.inr (Or.inl h2), by simp [ren, hne_o], hL_ren ℓ' hne_n⟩
    · obtain ⟨ℓ₀, hns₀, h1, h2⟩ := hns_lift ℓ' (Or.inr (Or.inl h3))
      exact ⟨ℓ₀, hns₀.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)), h1, h2⟩
    · obtain ⟨ℓ₀, hns₀, h1, h2⟩ := hns_lift ℓ' (Or.inr (Or.inr h4))
      exact ⟨ℓ₀, hns₀.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)), h1, h2⟩
  refine
    { staticId := fun e he ty h => by
        rw [SymState.substLoan_getStaticLoan?] at h
        have hne : e.staticLoan ≠ ℓ_new := fun heq => hfresh (heq ▸ Or.inr (Or.inr (Or.inl (by simp [h]))))
        rw [hL_ne e.staticLoan hne]; exact hinj.staticId e he ty h
      rootInj := fun ℓ₁' ℓ₂' h1 h2 heq => by
        obtain ⟨ℓ₁, hr1, rfl, hL1⟩ := hroot_lift ℓ₁' h1
        obtain ⟨ℓ₂, hr2, rfl, hL2⟩ := hroot_lift ℓ₂' h2
        rw [hL1, hL2] at heq; rw [hinj.rootInj ℓ₁ ℓ₂ hr1 hr2 heq]
      nonStaticDisj := fun ℓ' hns e he => by
        obtain ⟨ℓ₀, hns₀, rfl, hL0⟩ := hns_lift ℓ' hns
        rw [hL0]; exact hinj.nonStaticDisj ℓ₀ hns₀ e he
      symAbsPhysDisj := fun ℓ₁' ℓ₂' h1 h2 => by
        obtain ⟨h', sn', hr'⟩ := h1
        obtain ⟨h, v, hr, _, hw⟩ := osib_hole_read?_substLoan_rev hr'
        cases v <;> simp only [SymVal.substLoan] at hw <;> try contradiction
        rename_i ℓ₁ sn₁; injection hw with hℓ₁ _; subst hℓ₁
        have hfr₁ := osib_hole_read?_fresh hfresh hr
        simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr₁
        obtain ⟨A', hA', sn', hs'⟩ := h2
        simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
        simp only [RegionAbs.substLoan, List.mem_map] at hs'; rcases hs' with ⟨e, he, heq⟩
        cases e with
        | loanShr ℓ₂ sn₂ =>
          simp only [AbsProjEntry.substLoan, AbsProjEntry.loanShr.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          have hfr₂ : ℓ₂ ≠ ℓ_new := fun h => by
            subst h; exact hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
          rw [hL_ren ℓ₁ hfr₁.1.symm, hL_ren ℓ₂ hfr₂]
          exact hinj.symAbsPhysDisj ℓ₁ ℓ₂ ⟨h, sn₁, hr⟩ ⟨A, hA, sn₂, he⟩
        | _ => simp [AbsProjEntry.substLoan] at heq }

private theorem os_substLoan_preserves_val_props (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ v : SymVal,
      boxDerefPtrPlacesInVal (v.substLoan ℓ_new ℓ_old) = boxDerefPtrPlacesInVal v ∧
      SymValHasMutBorrow (v.substLoan ℓ_new ℓ_old) = SymValHasMutBorrow v ∧
      (v.substLoan ℓ_new ℓ_old).hasBorrows = v.hasBorrows ∧
      (v.substLoan ℓ_new ℓ_old).absBorrowMutPointeeTy? = v.absBorrowMutPointeeTy? := by
  intro v; induction v using SymVal.ind with
  | borrowMut _ _ ih =>
    simp [SymVal.substLoan, boxDerefPtrPlacesInVal, SymValHasMutBorrow, SymVal.hasBorrows,
      SymVal.absBorrowMutPointeeTy?, ih.1]
  | loanShr _ _ ih | box _ ih =>
    simp [SymVal.substLoan, boxDerefPtrPlacesInVal, SymValHasMutBorrow, SymVal.hasBorrows,
      SymVal.absBorrowMutPointeeTy?, ih.1, ih.2.1, ih.2.2.1]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hmap := osib_map_attach_substLoan ℓ_new ℓ_old fs
    refine ⟨?_, ?_, ?_, by simp [SymVal.substLoan, SymVal.absBorrowMutPointeeTy?]⟩
    · simp only [SymVal.substLoan, hmap, boxDerefPtrPlacesInVal]
      have hfl : ∀ xs : List SymVal, (xs.attach.flatMap fun p => boxDerefPtrPlacesInVal p.1) = xs.flatMap boxDerefPtrPlacesInVal := by
        intro xs; induction xs with | nil => rfl | cons x xs ihx => simp [List.attach_cons, List.flatMap_cons, List.flatMap_map, ihx]
      rw [hfl, hfl, List.flatMap_map]; refine List.flatMap_congr fun f hf => (ih f hf).1
    · rw [SymVal.substLoan, SymValHasMutBorrow.eq_def, SymValHasMutBorrow.eq_def]; dsimp only; rw [hmap]
      apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).2.1 ▸ hc⟩, fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.1.symm ▸ hc⟩⟩
    · simp only [SymVal.substLoan, hmap, SymVal.hasBorrows]
      apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
      exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf).2.2.1 ▸ hc⟩, fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2.2.1.symm ▸ hc⟩⟩
  | _ => simp [SymVal.substLoan, boxDerefPtrPlacesInVal, SymValHasMutBorrow, SymVal.hasBorrows, SymVal.absBorrowMutPointeeTy?]

private theorem os_symValCtxLLBC?_substLoan (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ (C : SymValCtx) (v : LLBCVal), symValCtxLLBC? (C.substLoan ℓ_new ℓ_old) v = symValCtxLLBC? C v
  | .hole, _ => rfl
  | .tuple pre C _, .tuple vs => by simp [SymValCtx.substLoan, symValCtxLLBC?, os_symValCtxLLBC?_substLoan ℓ_new ℓ_old C]
  | .variant _ _ disc pre C _, .variant disc' vs => by
    dsimp only [SymValCtx.substLoan, symValCtxLLBC?]; rw [List.length_map]
    cases disc == disc' <;> simp [os_symValCtxLLBC?_substLoan ℓ_new ℓ_old C]
  | .array _ pre C _, .array vs => by simp [SymValCtx.substLoan, symValCtxLLBC?, os_symValCtxLLBC?_substLoan ℓ_new ℓ_old C]
  | .slice _ pre C _, .slice vs => by simp [SymValCtx.substLoan, symValCtxLLBC?, os_symValCtxLLBC?_substLoan ℓ_new ℓ_old C]
  | .box C, .box _ inner => os_symValCtxLLBC?_substLoan ℓ_new ℓ_old C inner
  | .borrowMut _ C, .borrowMut _ inner => os_symValCtxLLBC?_substLoan ℓ_new ℓ_old C inner
  | .loanShr _ C, .loanShr _ inner => os_symValCtxLLBC?_substLoan ℓ_new ℓ_old C inner
  | .tuple _ _ _, v => by cases v <;> first | rfl | contradiction
  | .variant _ _ _ _ _ _, v => by cases v <;> first | rfl | contradiction
  | .array _ _ _ _, v => by cases v <;> first | rfl | contradiction
  | .slice _ _ _ _, v => by cases v <;> first | rfl | contradiction
  | .box _, v => by cases v <;> first | rfl | contradiction
  | .borrowMut _ _, v => by cases v <;> first | rfl | contradiction
  | .loanShr _ _, v => by cases v <;> first | rfl | contradiction

private theorem os_holeLLBCVal?_substLoan (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (ℓ_new ℓ_old : LLBC.Loan) (h : SymHole) :
    holeLLBCVal? llbcLoc llbcAnon (osib_holeSubstLoan ℓ_new ℓ_old h) = holeLLBCVal? llbcLoc llbcAnon h := by
  cases h <;> exact os_symValCtxLLBC?_substLoan ℓ_new ℓ_old _ _

private theorem os_localLedger_substLoan_full {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (ℓ_new ℓ_old : LLBC.Loan) (hfresh : Ω.LoanFresh ℓ_new)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false)
    (hfr_in : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.inner.containsLoanShr ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false)
    (hfr_ledger_sb : ∀ e ∈ ledger.entries, ∀ σ entry, e.snap.containsSymB σ = true →
      Γ_symB.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false) :
    ∃ ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
        (Ω.substLoan ℓ_new ℓ_old)
        (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
        (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms,
      ledger'.entries.map (·.snap) = ledger.entries.map (fun e => e.snap.substLoan ℓ_new ℓ_old) ∧
      (ledger.inv ⊢@{IProp GF} ledger'.inv) ∧
      (∀ e' ∈ ledger'.entries, ∃ e ∈ ledger.entries,
        e'.ℓ_root = (if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root) ∧
        e'.ℓ_phys = e.ℓ_phys ∧ e'.place = e.place ∧ e'.τ_snap = e.τ_snap ∧ e'.polyTy = e.polyTy ∧
        e'.snap = e.snap.substLoan ℓ_new ℓ_old ∧ e'.F_snap = e.F_snap.renameLoan ℓ_new ℓ_old ∧
        e'.pin = e.pin ∧ e'.q_ret = e.q_ret ∧ (∀ v, e'.ownSnapRel v = e.ownSnapRel v)) := by
  have hfr_ledger : ∀ e ∈ ledger.entries, e.snap.containsLoan ℓ_new = false := fun e _ => by
    obtain ⟨h, hr⟩ := e.hosted
    have hfr := osib_hole_read?_fresh hfresh hr
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr; exact hfr.2
  have hphys_eq := os_stateShrFracSumPhys_substLoan env.krate S.ownsSnapFn
    (L := L) (L' := L') (Γ_symB := Γ_symB) (Ω := Ω) (F_loc := F_loc) (F_anon := F_anon)
    (F_abs := F_abs) (complSyms := complSyms) ℓ_new ℓ_old hfresh hL_new hL_ne hfr_sb hfr_in
  have hshadow_tr := os_rootShrShadowed_substLoan env.krate S.ownsSnapFn
    (L := L) (L' := L') (Γ_symB := Γ_symB) (Ω := Ω) (F_loc := F_loc) (F_anon := F_anon)
    (F_abs := F_abs) (complSyms := complSyms) ℓ_new ℓ_old hfresh hL_new hL_ne hfr_sb hfr_in
  let tr : ∀ e ∈ ledger.entries, LocalShrLoanLedgerEntry T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
      (Ω.substLoan ℓ_new ℓ_old)
      (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
      (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms := fun e he =>
    have hne_root : e.ℓ_root ≠ ℓ_new := fun h0 => by
      subst h0; obtain ⟨_, hr⟩ := e.hosted; have hfr := osib_hole_read?_fresh hfresh hr; simp [SymVal.containsLoan] at hfr
    { ℓ_root := if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root, snap := e.snap.substLoan ℓ_new ℓ_old
      τ_snap := e.τ_snap, polyTy := e.polyTy, place := e.place, ℓ_phys := e.ℓ_phys
      pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap.renameLoan ℓ_new ℓ_old, ownSnapRel := e.ownSnapRel
      hosted := by
        obtain ⟨h, hr⟩ := e.hosted
        exact ⟨osib_holeSubstLoan ℓ_new ℓ_old h, by simpa [SymVal.substLoan] using osib_hole_read?_substLoan Ω ℓ_new ℓ_old h (.loanShr e.ℓ_root e.snap) hr⟩
      hL := (osib_substLoan_loan_eq hL_new hL_ne hne_root).trans e.hL
      hS := e.hS
      hsnap_noLoans := ovsSubstLoanHasLoans ℓ_new ℓ_old e.snap e.hsnap_noLoans
      hsnap_noBdp := (os_substLoan_preserves_val_props ℓ_new ℓ_old e.snap).1.trans e.hsnap_noBdp
      howns_noBor := fun hown => (os_substLoan_preserves_val_props ℓ_new ℓ_old e.snap).2.2.1.trans (e.howns_noBor hown)
      hsum := by rw [hphys_eq e.ℓ_phys]; exact e.hsum
      hshadow := hshadow_tr e.ℓ_root e.ℓ_phys hne_root e.hL e.hshadow
      unshareWand := e.unshareWand
      ownSnapToFrac := fun v' =>
        (e.ownSnapToFrac v').trans
          (OwnValLoanFrac_substLoan_rename_symB env (L := L) (L' := L') Γ Γ_symB S γt
            e.F_snap e.snap e.τ_snap v' ℓ_new ℓ_old hL_new hL_ne (hfr_ledger e he) (hfr_ledger_sb e he)).2 }
  let entries' := ledger.entries.attach.map fun p => tr p.1 p.2
  have hnodup' : (entries'.map (·.ℓ_root)).Nodup := by
    have hmap : entries'.map (·.ℓ_root) = (ledger.entries.map (·.ℓ_root)).map fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ := by
      dsimp only [entries']; rw [List.map_map, List.map_map]
      suffices h : ∀ (l : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms))
          (hl : ∀ e ∈ l, LocalShrLoanLedgerEntry T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
            (Ω.substLoan ℓ_new ℓ_old) (fun y => (F_loc y).renameLoan ℓ_new ℓ_old)
            (fun u => (F_anon u).renameLoan ℓ_new ℓ_old) (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms)
          (hrt : ∀ e (he : e ∈ l), (hl e he).ℓ_root = if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root),
          (l.attach.map fun p => (hl p.1 p.2).ℓ_root) = l.map fun x => if x.ℓ_root == ℓ_old then ℓ_new else x.ℓ_root from
        h ledger.entries tr (fun _ _ => rfl)
      intro l; induction l with | nil => intro _ _; rfl | cons e es ih =>
        intro hl hrt; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hrt e (.head _)]
        exact congrArg _ (ih (fun x hx => hl x (.tail _ hx)) (fun x hx => hrt x (.tail _ hx)))
    have hnodup_map : ∀ {α β : Type _} {f : α → β} {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup := by
      intro α β f l hl hinj; induction l with | nil => simp | cons x xs ih =>
        rw [List.nodup_cons] at hl; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hl.2 fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb)⟩
        rcases List.mem_map.mp hm with ⟨y, hy, heq⟩; exact hl.1 ((hinj y (.tail _ hy) x (.head _) heq) ▸ hy)
    rw [hmap]; refine hnodup_map ledger.nodupRoot fun a ha b hb heq => ?_
    obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp ha; obtain ⟨eb, heb, rfl⟩ := List.mem_map.mp hb
    have hnea : ea.ℓ_root ≠ ℓ_new := fun h => by subst h; obtain ⟨_, hr⟩ := ea.hosted; have := osib_hole_read?_fresh hfresh hr; simp [SymVal.containsLoan] at this
    have hneb : eb.ℓ_root ≠ ℓ_new := fun h => by subst h; obtain ⟨_, hr⟩ := eb.hosted; have := osib_hole_read?_fresh hfresh hr; simp [SymVal.containsLoan] at this
    by_cases h1 : ea.ℓ_root = ℓ_old <;> by_cases h2 : eb.ℓ_root = ℓ_old
    · exact h1.trans h2.symm
    · simp [h1, h2] at heq; exact absurd heq.symm hneb
    · simp [h1, h2] at heq; exact absurd heq hnea
    · simpa [h1, h2] using heq
  let ledger' : LocalShrLoanLedger T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
      (Ω.substLoan ℓ_new ℓ_old)
      (fun y => (F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (F_anon u).renameLoan ℓ_new ℓ_old)
      (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms :=
    { entries := entries', nodupRoot := hnodup'
      covers := fun ℓ' ⟨h', snap', hr'⟩ => by
        obtain ⟨h, v, hr, _, hw⟩ := osib_hole_read?_substLoan_rev hr'; cases v <;> simp only [SymVal.substLoan] at hw <;> try contradiction
        rename_i ℓ₀ snap₀
        obtain ⟨e, he, hroot⟩ := ledger.covers ℓ₀ ⟨h, snap₀, hr⟩
        exact ⟨tr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, by dsimp only [tr]; rw [hroot]; exact (SymVal.loanShr.inj hw).1.symm⟩ }
  have hsnaps' : ledger'.entries.map (·.snap) = ledger.entries.map (fun e => e.snap.substLoan ℓ_new ℓ_old) := by
    dsimp only [ledger', entries']; rw [List.map_map]
    suffices haux_sn : ∀ (l : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms))
        (hl : ∀ e ∈ l, LocalShrLoanLedgerEntry T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
          (Ω.substLoan ℓ_new ℓ_old) (fun y => (F_loc y).renameLoan ℓ_new ℓ_old)
          (fun u => (F_anon u).renameLoan ℓ_new ℓ_old) (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms)
        (hsn : ∀ e (he : e ∈ l), (hl e he).snap = e.snap.substLoan ℓ_new ℓ_old),
        (l.attach.map fun p => (hl p.1 p.2).snap) = l.map fun x => x.snap.substLoan ℓ_new ℓ_old from
      haux_sn ledger.entries tr (fun _ _ => rfl)
    intro l; induction l with | nil => intro _ _; rfl | cons e es ih =>
      intro hl hsn; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hsn e (.head _)]
      exact congrArg _ (ih (fun x hx => hl x (.tail _ hx)) (fun x hx => hsn x (.tail _ hx)))
  have hinv' : ledger.inv ⊢@{IProp GF} ledger'.inv := by
    unfold LocalShrLoanLedger.inv; dsimp only [ledger', entries']
    suffices aux_inv : ∀ (l : List (LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms))
        (hl : ∀ e ∈ l, LocalShrLoanLedgerEntry T GF Eff pc env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
          (Ω.substLoan ℓ_new ℓ_old) (fun y => (F_loc y).renameLoan ℓ_new ℓ_old)
          (fun u => (F_anon u).renameLoan ℓ_new ℓ_old) (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) complSyms)
        (hrt : ∀ e (he : e ∈ l), (hl e he).retTok = e.retTok),
        ([∗list] e ∈ l, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ l.attach.map fun p => hl p.1 p.2, e.retTok) from
      aux_inv ledger.entries tr (fun _ _ => rfl)
    intro l hl hrt; induction l with | nil => exact .rfl | cons e es ih =>
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; iintro H
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨He, Hes⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [He]
      · rw [hrt e (.head _)]; iexact He
      · iapply (ih (fun x hx => hl x (.tail _ hx)) (fun x hx => hrt x (.tail _ hx))); iexact Hes
  refine ⟨ledger', hsnaps', hinv', fun e' he' => ?_⟩
  simp only [ledger', entries', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at he'
  rcases he' with ⟨e, he, rfl⟩
  exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem os_interpAbsShrDagEager_substLoan
    {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh_symB : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      InterpAbsShrDagEager env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
        (fun aid => (shrReqs aid).map fun p => (if p.1 == ℓ_old then ℓ_new else p.1, p.2))
        (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old))
        (Ω.substLoan ℓ_new ℓ_old) := by
  let shrReqs' : AbsId → List (LLBC.Loan × Qp) :=
    fun aid => (shrReqs aid).map fun p => (if p.1 == ℓ_old then ℓ_new else p.1, p.2)
  let F_abs' : AbsId → List AbsEntryFrac :=
    fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
  unfold InterpAbsShrDagEager
  iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩
  have hfr_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsLoan ℓ_new = false := fun A hA e he =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
  have hmem_ne : ∀ A ∈ Ω.abs, ∀ p ∈ shrReqs A.id, p.1 ≠ ℓ_new := fun A hA p hp heq => by
    obtain ⟨snap, hsn⟩ := hmem A hA p hp
    have hc := hfr_abs A hA (.loanShr p.1 snap) hsn
    simp [AbsProjEntry.containsLoan, heq] at hc
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · have hmap_eq :
          (((Ω.substLoan ℓ_new ℓ_old).abs.flatMap fun A => shrReqs' A.id).map Prod.fst) =
            ((Ω.abs.flatMap fun A => shrReqs A.id).map Prod.fst).map
              (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) := by
        simp only [SymState.substLoan, List.flatMap_map, RegionAbs.substLoan]
        clear hnd hmem hfr hfr_abs hmem_ne
        induction Ω.abs with
        | nil => rfl
        | cons A As ih =>
          simp only [List.flatMap_cons, List.map_append, shrReqs', List.map_map, Function.comp_def] at ih ⊢
          rw [ih]
      rw [hmap_eq]
      have hinj : ∀ a ∈ (Ω.abs.flatMap fun A => shrReqs A.id).map Prod.fst,
          ∀ b ∈ (Ω.abs.flatMap fun A => shrReqs A.id).map Prod.fst,
          (if a == ℓ_old then ℓ_new else a) = (if b == ℓ_old then ℓ_new else b) → a = b := by
        intro a ha b hb heq
        rw [List.mem_map] at ha hb
        rcases ha with ⟨pa, hpa, rfl⟩; rcases hb with ⟨pb, hpb, rfl⟩
        rw [List.mem_flatMap] at hpa hpb
        rcases hpa with ⟨Aa, hAa, hpaA⟩; rcases hpb with ⟨Ab, hAb, hpbA⟩
        have ha_ne := hmem_ne Aa hAa pa hpaA
        have hb_ne := hmem_ne Ab hAb pb hpbA
        by_cases h1 : pa.1 = ℓ_old <;> by_cases h2 : pb.1 = ℓ_old
        · exact h1.trans h2.symm
        · simp [h1, h2] at heq; exact absurd heq.symm hb_ne
        · simp [h1, h2] at heq; exact absurd heq ha_ne
        · simpa [h1, h2] using heq
      clear hmap_eq
      have nodup_map_on : ∀ (l : List LLBC.Loan), l.Nodup →
          (∀ a ∈ l, ∀ b ∈ l, (if a == ℓ_old then ℓ_new else a) = (if b == ℓ_old then ℓ_new else b) → a = b) →
          (l.map fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ).Nodup := by
        intro l hl hi; induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hl; rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hl.2 fun a ha b hb => hi a (.tail _ ha) b (.tail _ hb)⟩
          rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
          exact hl.1 ((hi y (.tail _ hy) x (.head _) heq) ▸ hy)
      exact nodup_map_on _ hnd hinj
    · intro B hB p' hp'
      simp only [SymState.substLoan, List.mem_map] at hB; rcases hB with ⟨A, hA, rfl⟩
      dsimp only [shrReqs', RegionAbs.substLoan] at hp'
      rw [List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
      obtain ⟨snap, hsn⟩ := hmem A hA p hp
      exact ⟨snap.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨.loanShr p.1 snap, hsn, rfl⟩⟩
    · intro bid hfb
      have hfb₀ : Ω.AbsIdFresh bid := fun ⟨A, hA, hid⟩ =>
        hfb ⟨A.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨A, hA, rfl⟩, hid⟩
      dsimp only [shrReqs']; simp only [hfr bid hfb₀, List.map_nil]
  · simp only [SymState.substLoan]; rw [BigSepL.bigSepL_map]
    suffices hmono : ∀ {k : Nat} {A : RegionAbs}, Ω.abs[k]? = some A →
        OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs A.id) A (F_abs A.id) ⊢@{IProp GF}
          OwnAbsShrEntryEager env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
            (shrReqs' (A.substLoan ℓ_new ℓ_old).id) (A.substLoan ℓ_new ℓ_old)
            (F_abs' (A.substLoan ℓ_new ℓ_old).id) by
      iapply (BigSepL.bigSepL_mono hmono) $$ Hlist
    intro _ A hm
    have hA := List.mem_of_getElem? hm
    have hent : ∀ e ∈ A.entries, ∀ f,
        InterpAbsEntryF env L Γ Γ_symB S γt e f ⊢@{IProp GF}
          InterpAbsEntryF env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt
            (e.substLoan ℓ_new ℓ_old) (f.substLoan ℓ_new ℓ_old) := fun e he f => by
      have he_fr := hfr_abs A hA e he
      cases e with
      | borrowShr ℓ _ =>
        simp only [AbsProjEntry.containsLoan, beq_eq_false_iff_ne] at he_fr
        unfold InterpAbsEntryF; dsimp only [AbsProjEntry.substLoan]
        rw [osib_substLoan_loan_eq hL_new hL_ne he_fr.symm]
        cases S.get? (L ℓ) <;> cases f <;> (dsimp only [AbsEntryFrac.substLoan]; exact .rfl)
      | loanMut _ _ | projLoans _ _ _ | symProj _ _ _ _ =>
        dsimp only [AbsProjEntry.substLoan, InterpAbsEntryF, InterpAbsEntry]
        cases f <;> first | (dsimp only [AbsEntryFrac.substLoan]; exact .rfl) | (iintro ⟨%h, _⟩; cases h)
      | borrowMut ℓ val =>
        dsimp only [AbsProjEntry.substLoan]
        by_cases hig : ∃ t, val = .ignored t
        · obtain ⟨t, rfl⟩ := hig
          simp only [SymVal.substLoan, InterpAbsEntryF]
          cases f <;> first | (dsimp only [AbsEntryFrac.substLoan]; exact .rfl) | (iintro %h; cases h)
        · have hne_ig : ∀ t, val ≠ .ignored t := fun t h => hig ⟨t, h⟩
          have hne_sub : ∀ t, val.substLoan ℓ_new ℓ_old ≠ .ignored t := fun t heq => by
            rw [ovs_substLoan_eq_ignored_iff] at heq; exact hne_ig t heq
          have hrwL (val' : SymVal) (hne' : ∀ t, val' ≠ .ignored t)
              (L'' : LLBC.Loan → LLBC.Loan) (ΓB'' : SymBValEnv) (f' : AbsEntryFrac) (ℓ' : LLBC.Loan) :
              InterpAbsEntryF env L'' Γ ΓB'' S γt (.borrowMut ℓ' val') f' =
                match f' with
                | .sub F_in => iprop(∃ (τ_v : SymTy) (v_llbc : LLBCVal),
                    OwnValLoanFrac env L'' Γ ΓB'' S γt F_in val' τ_v v_llbc)
                | _ => iprop(⌜False⌝) := by
            cases val' <;> try rfl
            exact absurd rfl (hne' _)
          rw [hrwL (val.substLoan ℓ_new ℓ_old) hne_sub L' (Γ_symB.substLoan ℓ_new ℓ_old) (f.substLoan ℓ_new ℓ_old),
              hrwL val hne_ig L Γ_symB f]
          simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he_fr
          have hfr_sb : ∀ σ entry, val.containsSymB σ = true →
              Γ_symB.get? σ = some entry →
              entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false :=
            fun σ entry hs => hfresh_symB A hA (.borrowMut ℓ val) he σ entry (by simpa [ovsAbsEntryContainsSymB] using hs)
          cases f with
          | sub F_in =>
            dsimp only [AbsEntryFrac.substLoan]
            iintro ⟨%τ_v, %v_llbc, H⟩; iexists τ_v, v_llbc
            iapply (OwnValLoanFrac_substLoan_rename_symB env Γ Γ_symB S γt F_in val τ_v v_llbc ℓ_new ℓ_old
              hL_new hL_ne he_fr.2 hfr_sb).mpr
            iexact H
          | none | parked | shr _ => exact .rfl
      | loanShr ℓ snap =>
        dsimp only [AbsProjEntry.substLoan, InterpAbsEntryF]
        simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he_fr
        have hL_eq := osib_substLoan_loan_eq hL_new hL_ne he_fr.1.symm
        have hfr_sb : ∀ σ entry, snap.containsSymB σ = true →
            Γ_symB.get? σ = some entry →
            entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false :=
          fun σ entry hs => hfresh_symB A hA (.loanShr ℓ snap) he σ entry (by simpa [ovsAbsEntryContainsSymB] using hs)
        rw [hL_eq]
        cases S.get? (L ℓ) with
        | none =>
          cases f with
          | sub F_in =>
            dsimp only [AbsEntryFrac.substLoan]
            iintro ⟨%τ_s, %u_s, H⟩; iexists τ_s, u_s
            iapply (OwnValLoanFrac_substLoan_rename_symB env Γ Γ_symB S γt F_in snap τ_s u_s ℓ_new ℓ_old
              hL_new hL_ne he_fr.2 hfr_sb).mpr; iexact H
          | none | parked | shr _ => exact .rfl
        | some pin =>
          cases hos : pin.ownsSnap with
          | true =>
            simp only [hos, ↓reduceIte]
            cases f <;> first | (dsimp only [AbsEntryFrac.substLoan]; exact .rfl) | (iintro %h; cases h)
          | false =>
            simp only [hos, Bool.false_eq_true, ↓reduceIte]
            cases f with
            | sub F_in =>
              dsimp only [AbsEntryFrac.substLoan]
              iintro ⟨%τ_s, H⟩; iexists τ_s
              iapply (OwnValLoanFrac_substLoan_rename_symB env Γ Γ_symB S γt F_in snap τ_s pin.valLlbc
                ℓ_new ℓ_old hL_new hL_ne he_fr.2 hfr_sb).mpr; iexact H
            | none | parked | shr _ => dsimp only [AbsEntryFrac.substLoan]; exact .rfl
      | projBorrows σ ty R =>
        dsimp only [AbsProjEntry.substLoan, InterpAbsEntryF]
        cases f with
        | parked | shr _ | sub _ => iintro ⟨%h, _⟩; cases h
        | none =>
          dsimp only [AbsEntryFrac.substLoan, InterpAbsEntry]
          rw [SymBValEnv.get?_substLoan]
          cases hget : Γ_symB.get? σ with
          | none => exact .rfl
          | some entry =>
            dsimp only [Option.map_some]
            have hfr_e := hfresh_symB A hA (.projBorrows σ ty R) he σ entry (by simp [ovsAbsEntryContainsSymB]) hget
            rw [symBInnerTokBag_substLoan env.krate S γt R entry ℓ_new ℓ_old hL_new hL_ne
              (Bool.eq_false_iff.mpr fun hc => by
                have hl := SymBInnerSnap.containsLoan_of_containsBorrowShrRes hc
                rw [hfr_e.2] at hl; cases hl)]
            dsimp only [SymBValEntry.substLoan]
            rw [typedValShrTokBag_substLoan env.krate S γt R entry.fracMap ℓ_new ℓ_old hL_new hL_ne
              entry.valSym entry.origTy (Bool.eq_false_iff.mpr fun hc => by
                have hl := SymVal.containsLoan_of_containsBorrowShrRes hc
                rw [hfr_e.1] at hl; cases hl)]
    have hfilter : ∀ (pred : AbsProjEntry → Bool)
        (_hpred : ∀ e : AbsProjEntry, pred (e.substLoan ℓ_new ℓ_old) = pred e),
        ([∗list] p ∈ (A.entries.zip (F_abs A.id)).filter (fun p => pred p.1),
          InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
        ([∗list] p ∈ ((A.substLoan ℓ_new ℓ_old).entries.zip (F_abs' (A.substLoan ℓ_new ℓ_old).id)).filter (fun p => pred p.1),
          InterpAbsEntryF env L' Γ (Γ_symB.substLoan ℓ_new ℓ_old) S γt p.1 p.2) := fun pred hpred => by
      dsimp only [F_abs', RegionAbs.substLoan]
      have hz : ((A.entries.map (AbsProjEntry.substLoan ℓ_new ℓ_old)).zip ((F_abs A.id).map (AbsEntryFrac.substLoan ℓ_new ℓ_old))).filter
          (fun p => pred p.1) =
          ((A.entries.zip (F_abs A.id)).filter (fun p => pred p.1)).map
            (fun p => (p.1.substLoan ℓ_new ℓ_old, p.2.substLoan ℓ_new ℓ_old)) := by
        suffices haux : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
            ((es.map (AbsProjEntry.substLoan ℓ_new ℓ_old)).zip (fs.map (AbsEntryFrac.substLoan ℓ_new ℓ_old))).filter
              (fun p => pred p.1) =
            ((es.zip fs).filter (fun p => pred p.1)).map
              (fun p => (p.1.substLoan ℓ_new ℓ_old, p.2.substLoan ℓ_new ℓ_old)) from
          haux A.entries (F_abs A.id)
        intro es; induction es with
        | nil => intro _; simp
        | cons e es ih => intro fs; cases fs with | nil => simp | cons f fs =>
          simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, hpred e]
          cases pred e <;> simp [ih]
      rw [hz, BigSepL.bigSepL_map]
      apply BigSepL.bigSepL_mono; intro _ ⟨e, f⟩ hm'
      exact hent e (List.of_mem_zip (List.mem_filter.mp (List.mem_of_getElem? hm')).1).1 f
    have hreq : ∀ reqs : List (LLBC.Loan × Qp),
        (∀ p ∈ reqs, p.1 ≠ ℓ_new) →
        InterpAbsLoanShrIn S L' γt (reqs.map fun p => (if p.1 == ℓ_old then ℓ_new else p.1, p.2)) ⊣⊢@{IProp GF}
          InterpAbsLoanShrIn S L γt reqs := fun reqs hne_r => by
      induction reqs with
      | nil => simp only [List.map_nil]; exact .rfl
      | cons p reqs ih =>
        simp only [List.map_cons]
        refine (InterpAbsLoanShrIn_cons S L' γt _ _).trans ?_
        refine .trans ?_ (InterpAbsLoanShrIn_cons S L γt p reqs).symm
        rw [osib_substLoan_loan_eq hL_new hL_ne (hne_r p (.head _))]
        exact BI.sep_congr .rfl (ih fun q hq => hne_r q (.tail _ hq))
    have hsub_is : ∀ e : AbsProjEntry, (e.substLoan ℓ_new ℓ_old).isLoanShr = e.isLoanShr := fun e => by cases e <;> rfl
    have hsub_not_is : ∀ e : AbsProjEntry, (!(e.substLoan ℓ_new ℓ_old).isLoanShr) = (!e.isLoanShr) := fun e => by cases e <;> rfl
    unfold OwnAbsShrEntryEager
    cases hreq_id : shrReqs A.id with
    | nil =>
      have hr' : shrReqs' (A.substLoan ℓ_new ℓ_old).id = [] := by
        dsimp only [shrReqs']; rw [RegionAbs.substLoan_id, hreq_id]; rfl
      rw [hr']; dsimp only
      iintro ⟨%hl, Hl, Hnl⟩
      isplitr; · ipureintro; simp only [F_abs', RegionAbs.substLoan, List.length_map, hl]
      isplitl [Hl]; · iapply (hfilter (fun e => e.isLoanShr) hsub_is); iexact Hl
      iapply (hfilter (fun e => !e.isLoanShr) hsub_not_is); iexact Hnl
    | cons p reqs =>
      rcases p with ⟨ℓ_p, q_p⟩
      have hreq_eq := hreq ((ℓ_p, q_p) :: reqs) (fun q hq => hmem_ne A hA q (hreq_id ▸ hq))
      dsimp only [List.map] at hreq_eq
      have hr' : shrReqs' (A.substLoan ℓ_new ℓ_old).id =
          (if ℓ_p == ℓ_old then ℓ_new else ℓ_p, q_p) ::
            reqs.map fun p => (if p.1 == ℓ_old then ℓ_new else p.1, p.2) := by
        dsimp only [shrReqs']; rw [RegionAbs.substLoan_id, hreq_id]; rfl
      rw [hr']; dsimp only
      iintro ⟨%hl, Hl, Hw⟩
      isplitr; · ipureintro; simp only [F_abs', RegionAbs.substLoan, List.length_map, hl]
      isplitl [Hl]; · iapply (hfilter (fun e => e.isLoanShr) hsub_is); iexact Hl
      iintro Hpool Hreqs
      ihave Hreqs0 := hreq_eq.1 $$ Hreqs
      imod Hw $$ Hpool Hreqs0 with ⟨Hpool', Hents⟩
      imodintro; isplitl [Hpool']; · iexact Hpool'
      iapply (hfilter (fun e => !e.isLoanShr) hsub_not_is); iexact Hents

private theorem os_callShrWandsBag_substLoan_addr {S : ShrLoanPin T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} (bag : CallShrWandsBag T GF Eff pc S L γt) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr : (∀ w ∈ bag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_new) ∧
        (∀ p ∈ w.retCollected, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_new)) ∧
      (∀ r ∈ bag.relays, r.ℓ_root ≠ ℓ_new))
    (hret : ∀ w ∈ bag.wands, ∀ p ∈ w.retCollected, (S.get? (L p.1)).isSome = true)
    (hpark : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true) :
    ∃ bag' : CallShrWandsBag T GF Eff pc S L' γt,
      (bag.inv ⊢@{IProp GF} bag'.inv) ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.retCollected, (S.get? (L' p.1)).isSome = true) ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.parkedIn, (S.get? (L' p.ℓ_in)).isSome = true) ∧
      (∀ Γ_symB Γ_symB_free, CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag →
        CallShrWandsBag.symBFreeCoherent (Γ_symB.substLoan ℓ_new ℓ_old) (Γ_symB_free.substLoan ℓ_new ℓ_old) bag') ∧
      (∀ Ω F_abs F_abs_free, Ω.LoanFresh ℓ_new →
        CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag →
        CallShrWandsBag.fAbsFreeCoherent (Ω.substLoan ℓ_new ℓ_old)
          (fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old))
          (fun aid => (F_abs_free aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) bag') ∧
      (∀ s' ∈ bag'.subpins, ∃ s ∈ bag.subpins, s'.e_half = s.e_half.substLoan ℓ_new ℓ_old) ∧
      (∀ ℓ_r, ℓ_r ≠ ℓ_new → bag'.cancelledFracSym (if ℓ_r == ℓ_old then ℓ_new else ℓ_r) = bag.cancelledFracSym ℓ_r) ∧
      bag'.addrPins = bag.addrPins ∧
      (∀ r ∈ bag.relays, ∃ r' ∈ bag'.relays, r'.ℓ_phys = r.ℓ_phys ∧ r'.q_tot = r.q_tot ∧ r'.pin = r.pin) := by
  let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
  let trW : ∀ w ∈ bag.wands, CallShrRegionWand T GF Eff pc S L' γt := fun w hw =>
    { ownerAid := w.ownerAid, retLoans := w.retLoans.map fun p => (ren p.1, p.2)
      retCollected := w.retCollected.map fun p => (ren p.1, p.2)
      parkedIn := w.parkedIn.map fun p => { p with ℓ_in := ren p.ℓ_in }
      held := w.held, inTokensProp := w.inTokensProp
      wand := by
        iintro Hh Hp Hreqs; ihave H1 := w.wand $$ Hh; ihave H2 := H1 $$ Hp
        iapply H2; iapply (os_interpAbsLoanShrIn_substLoan γt ℓ_new ℓ_old hL_new hL_ne w.retLoans (hfr.1 w hw).1).1; iexact Hreqs
      hinTokens := w.hinTokens.trans (by
        have hmap : ((w.parkedIn.map fun p => { p with ℓ_in := ren p.ℓ_in }).map fun p => (p.ℓ_in, p.q_in)) =
            (w.parkedIn.map fun p => (p.ℓ_in, p.q_in)).map fun p => (ren p.1, p.2) := by
          simp only [List.map_map]; rfl
        rw [hmap]; exact (os_interpAbsLoanShrIn_substLoan γt ℓ_new ℓ_old hL_new hL_ne _ fun q hq => by
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact (hfr.1 w hw).2.2 p hp).2) }
  let trS : SubpinShrParkEntry T GF Eff pc S γt → SubpinShrParkEntry T GF Eff pc S γt := fun s =>
    { s with e_full := s.e_full.substLoan ℓ_new ℓ_old, e_half := s.e_half.substLoan ℓ_new ℓ_old }
  let trR : ∀ r ∈ bag.relays, CallRelayLedgerEntry T GF Eff pc S L' γt := fun r hr =>
    { ℓ_root := ren r.ℓ_root, ℓ_phys := r.ℓ_phys, pin := r.pin, q_ret := r.q_ret, q_tot := r.q_tot
      hL := (osib_substLoan_loan_eq hL_new hL_ne (hfr.2 r hr)).trans r.hL, hS := r.hS }
  let bag' : CallShrWandsBag T GF Eff pc S L' γt :=
    { wands := bag.wands.attach.map fun p => trW p.1 p.2
      subpins := bag.subpins.map trS, relays := bag.relays.attach.map fun p => trR p.1 p.2
      addrPins := bag.addrPins }
  have hcanc_eq : ∀ ℓ_r, ℓ_r ≠ ℓ_new → bag'.cancelledFracSym (ren ℓ_r) = bag.cancelledFracSym ℓ_r := fun ℓ_r hne_r =>
    CallShrWandsBag.cancelledFracSym_substLoan bag bag' ℓ_new ℓ_old ℓ_r (by
      dsimp only [bag']; rw [List.map_map]
      suffices h : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
          (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
          (∀ w hw, (tw w hw).parkedIn = w.parkedIn.map fun p => { p with ℓ_in := ren p.ℓ_in }) →
          (ws.attach.map fun p => (tw p.1 p.2).parkedIn) = ws.map fun w => w.parkedIn.map fun p => { p with ℓ_in := ren p.ℓ_in } from
        h bag.wands trW fun _ _ => rfl
      intro ws; induction ws with | nil => intro _ _; rfl | cons w ws ih =>
        intro tw hp; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hp w (.head _)]
        exact congrArg _ (ih (fun z hz => tw z (.tail _ hz)) (fun z hz => hp z (.tail _ hz))))
      (fun w hw => (hfr.1 w hw).2.2) hne_r
  have hpark_frac_eq : ∀ aid idx, bag'.parkedActiveFracAt aid idx = bag.parkedActiveFracAt aid idx :=
    os_bag_parkedActiveFracAt_congr bag' bag (by
      dsimp only [bag']; rw [List.map_map]
      suffices h : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
          (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
          (∀ w hw, (tw w hw).parkedIn = w.parkedIn.map fun p => { p with ℓ_in := ren p.ℓ_in }) →
          (ws.attach.map fun p => (tw p.1 p.2).parkedIn.map fun q => (q.isCancelled, q.aid, q.idx, q.q_in)) =
            ws.map fun w => w.parkedIn.map fun q => (q.isCancelled, q.aid, q.idx, q.q_in) from
        h bag.wands trW fun _ _ => rfl
      intro ws; induction ws with
      | nil => intro _ _; rfl
      | cons w ws ih =>
        intro tw hp; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hp w (.head _)]
        exact congrArg _ (ih (fun z hz => tw z (.tail _ hz)) (fun z hz => hp z (.tail _ hz))))
  refine ⟨bag', ?_, ?_, ?_, ?_, ?_, ?_, hcanc_eq, rfl,
    fun r hr => ⟨trR r hr, List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩, rfl, rfl, rfl⟩⟩
  · unfold CallShrWandsBag.inv; dsimp only [bag']
    refine BI.sep_mono ?_ (BI.sep_mono ?_ .rfl)
    · rw [BigSepL.bigSepL_map]
      suffices haux : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
          (hfr_ws : ∀ w ∈ ws, ∀ p ∈ w.retCollected, p.1 ≠ ℓ_new)
          (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
          (∀ w hw, (tw w hw).held = w.held ∧ (tw w hw).retCollected = w.retCollected.map fun p => (ren p.1, p.2)) →
          ([∗list] w ∈ ws, w.inv) ⊢@{IProp GF} ([∗list] p ∈ ws.attach, (tw p.1 p.2).inv) from
        haux bag.wands (fun w hw => (hfr.1 w hw).2.1) trW (fun _ _ => ⟨rfl, rfl⟩)
      intro ws; induction ws with | nil => intro _ _ _; exact .rfl | cons w ws ih =>
        intro hfr_ws tw htw; simp only [List.attach_cons]; iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hw, Hws⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hw]
        · unfold CallShrRegionWand.inv; rw [(htw w (.head _)).1, (htw w (.head _)).2]
          iapply (BI.sep_mono .rfl (os_interpAbsLoanShrIn_substLoan γt ℓ_new ℓ_old hL_new hL_ne w.retCollected (hfr_ws w (.head _))).2) $$ Hw
        · rw [BigSepL.bigSepL_map]
          iapply (ih (fun z hz => hfr_ws z (.tail _ hz)) (fun z hz => tw z (.tail _ hz)) (fun z hz => htw z (.tail _ hz)))
          iexact Hws
    · rw [BigSepL.bigSepL_map]
      suffices haux : ∀ (rs : List (CallRelayLedgerEntry T GF Eff pc S L γt))
          (tr : ∀ r ∈ rs, CallRelayLedgerEntry T GF Eff pc S L' γt),
          (∀ r hr, (tr r hr).retTok = r.retTok) →
          ([∗list] r ∈ rs, r.retTok) ⊢@{IProp GF} ([∗list] p ∈ rs.attach, (tr p.1 p.2).retTok) from
        haux bag.relays trR fun _ _ => rfl
      intro rs; induction rs with | nil => intro _ _; exact .rfl | cons r rs ih =>
        intro tr htr; simp only [List.attach_cons]; iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hr, Hrs⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hr]; · rw [htr r (.head _)]; iexact Hr
        · rw [BigSepL.bigSepL_map]; iapply (ih (fun z hz => tr z (.tail _ hz)) (fun z hz => htr z (.tail _ hz))); iexact Hrs
  · intro w' hw' p hp; simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; dsimp only [trW] at hp; rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    rw [osib_substLoan_loan_eq hL_new hL_ne ((hfr.1 w hw).2.1 p₀ hp₀)]; exact hret w hw p₀ hp₀
  · intro w' hw' p hp; simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; dsimp only [trW] at hp; rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    rw [osib_substLoan_loan_eq hL_new hL_ne ((hfr.1 w hw).2.2 p₀ hp₀)]; exact hpark w hw p₀ hp₀
  · intro Γ_symB Γ_symB_free ⟨hsub, hnd, hsym⟩
    refine ⟨by simp [bag', hsub], by dsimp only [bag', trS]; rw [List.map_map]; exact hnd, fun σ => ⟨fun hno => ?_, fun s' hs' heq => ?_⟩⟩
    · simp only [SymBValEnv.get?_substLoan, (hsym σ).1 fun s hs => hno (trS s) (List.mem_map_of_mem hs)]
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
      have ⟨h1, h2⟩ := (hsym σ).2 s hs heq; simp [trS, SymBValEnv.get?_substLoan, h1, h2]
  · intro Ω F_abs F_abs_free hfresh ⟨hpk, ⟨hndr, hrrel⟩, hf, hwl⟩
    have hnd_r' : (bag'.relays.map (·.ℓ_root)).Nodup := by
      have hmap : bag'.relays.map (·.ℓ_root) = (bag.relays.map (·.ℓ_root)).map ren := by
        dsimp only [bag']; rw [List.map_map, List.map_map]
        suffices h : ∀ (rs : List (CallRelayLedgerEntry T GF Eff pc S L γt))
            (tr : ∀ r ∈ rs, CallRelayLedgerEntry T GF Eff pc S L' γt),
            (∀ r hr, (tr r hr).ℓ_root = ren r.ℓ_root) →
            (rs.attach.map fun p => (tr p.1 p.2).ℓ_root) = rs.map fun r => ren r.ℓ_root from
          h bag.relays trR fun _ _ => rfl
        intro rs; induction rs with | nil => intro _ _; rfl | cons r rs ih =>
          intro tr hr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hr r (.head _)]
          exact congrArg _ (ih (fun z hz => tr z (.tail _ hz)) (fun z hz => hr z (.tail _ hz)))
      rw [hmap]; exact os_nodup_ren_loan hndr ℓ_new ℓ_old fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; exact hfr.2 r hr
    have hren_inj : ∀ {a b : LLBC.Loan}, a ≠ ℓ_new → b ≠ ℓ_new → ren a = ren b → a = b := fun {a b} ha hb heq => by
      by_cases ca : a = ℓ_old <;> by_cases cb : b = ℓ_old <;> simp_all [ren, Ne.symm]
    have hwl' : CallShrWandsBag.WandListWf (Ω.substLoan ℓ_new ℓ_old) bag'.wands bag'.relays := by
      have haux : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt)) (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S L' γt),
          (∀ w hw, (tw w hw).ownerAid = w.ownerAid ∧ (tw w hw).retLoans = (w.retLoans.map fun p => (ren p.1, p.2)) ∧
            (tw w hw).retCollected = (w.retCollected.map fun p => (ren p.1, p.2)) ∧
            (tw w hw).parkedIn = w.parkedIn.map fun p => { p with ℓ_in := ren p.ℓ_in }) →
          (∀ w ∈ ws, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.retCollected, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_new)) →
          CallShrWandsBag.WandListWf Ω ws bag.relays →
          CallShrWandsBag.WandListWf (Ω.substLoan ℓ_new ℓ_old) (ws.attach.map fun p => tw p.1 p.2) bag'.relays := by
        intro ws; induction ws with | nil => intro _ _ _ _; trivial | cons w ws ih =>
          intro tw htw hfrw hw_w
          obtain ⟨ho, hrl, hrc, hpk_w⟩ := htw w (.head _)
          have hfw := hfrw w (.head _)
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
          refine ⟨⟨by
                rw [hrl]
                have h1 : ((w.retLoans.map fun p => (ren p.1, p.2)).map Prod.fst) = (w.retLoans.map Prod.fst).map ren := by
                  simp [List.map_map]
                rw [h1]
                exact os_nodup_ren_loan hw_w.1.1 ℓ_new ℓ_old fun ℓ hℓ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hℓ; exact hfw.1 p hp,
              fun p' hp' => by
                rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
                obtain ⟨h1, pin, hpin, hsc⟩ := hw_w.1.2 p hp
                exact ⟨h1, pin, (osib_substLoan_loan_eq hL_new hL_ne (hfw.1 p hp)).symm ▸ hpin, hsc⟩⟩,
            fun p' hp' w' hw' q' hq' => by
              rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
              rw [List.mem_map] at hw'; rcases hw' with ⟨⟨u, hu⟩, _, rfl⟩
              rw [(htw u (.tail _ hu)).2.1, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
              exact fun he => hw_w.2.1 p hp u hu q hq (hren_inj ((hfrw u (.tail _ hu)).1 q hq) (hfw.1 p hp) he),
            fun p' hp' => by
              rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
              refine ⟨fun q' hq' => by
                  rw [hpk_w, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
                  exact fun he => (hw_w.2.2.1 p hp).1 q hq (hren_inj (hfw.2.2 q hq) (hfw.1 p hp) he),
                fun u' hu' q' hq' => by
                  rw [List.mem_map] at hu'; rcases hu' with ⟨⟨u, hu⟩, _, rfl⟩
                  rw [(htw u (.tail _ hu)).2.2.2, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
                  exact fun he => (hw_w.2.2.1 p hp).2 u hu q hq (hren_inj ((hfrw u (.tail _ hu)).2.2 q hq) (hfw.1 p hp) he)⟩,
            fun q' hq' hnc => by rw [hpk_w, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩; rw [ho]; exact hw_w.2.2.2.1 q hq hnc,
            fun q' hq' hqc => by
              rw [hpk_w, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
              obtain ⟨hsrc, hown⟩ := hw_w.2.2.2.2.1 q hq hqc
              refine ⟨hsrc.elim (fun ⟨A, hA, hid, sn, hsn⟩ => Or.inl ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA,
                  hid.trans ho.symm, sn.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨.loanShr q.ℓ_in sn, hsn, rfl⟩⟩)
                  (fun ⟨r, hr, h1⟩ => Or.inr ⟨trR r hr, by simp [bag', List.mem_map]; exact ⟨r, hr, rfl⟩, by simp [trR, h1]⟩),
                fun u' hu' pr' hpr' hnc_pr he => by
                  rw [List.mem_map] at hu'; rcases hu' with ⟨⟨u, hu⟩, _, rfl⟩
                  rw [(htw u (.tail _ hu)).2.1, List.mem_map] at hpr'; rcases hpr' with ⟨pr, hpr, rfl⟩
                  have hnc : pr ∉ u.retCollected := fun hm => hnc_pr (by rw [(htw u (.tail _ hu)).2.2.1]; exact List.mem_map_of_mem hm)
                  exact (htw u (.tail _ hu)).1.trans ((hown u hu pr hpr hnc (hren_inj ((hfrw u (.tail _ hu)).1 pr hpr) (hfw.2.2 q hq) he)).trans ho.symm)⟩,
            by
              rw [hrc]
              have h1 : ((w.retCollected.map fun p => (ren p.1, p.2)).map Prod.fst) = (w.retCollected.map Prod.fst).map ren := by
                simp [List.map_map]
              rw [h1]
              exact os_nodup_ren_loan hw_w.2.2.2.2.2.1 ℓ_new ℓ_old fun ℓ hℓ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hℓ; exact hfw.2.1 p hp,
            fun c' hc' => by rw [hrc, List.mem_map] at hc'; rcases hc' with ⟨c, hc, rfl⟩; rw [hrl]; exact List.mem_map_of_mem (hw_w.2.2.2.2.2.2.1 c hc),
            fun p' hp' hnc => by
              rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
              have hpn : p ∉ w.retCollected := fun hm => hnc (by rw [hrc]; exact List.mem_map_of_mem hm)
              rcases hw_w.2.2.2.2.2.2.2.1 p hp hpn with ⟨A, hA, hid, sn, hsn⟩ | ⟨r, hr, h1, h2⟩
              · exact Or.inl ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, hid.trans ho.symm,
                  sn.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨.loanShr p.1 sn, hsn, rfl⟩⟩
              · exact Or.inr ⟨trR r hr, by simp [bag', List.mem_map]; exact ⟨r, hr, rfl⟩, by simp [trR, h1], h2⟩,
            ih (fun z hz => tw z (.tail _ hz)) (fun z hz => htw z (.tail _ hz)) (fun z hz => hfrw z (.tail _ hz)) hw_w.2.2.2.2.2.2.2.2⟩
      exact haux bag.wands trW (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) hfr.1 hwl
    refine ⟨fun w' hw' p' hp' hnc => ?_, ⟨hnd_r', fun r' hr' => ?_⟩, fun A' hA' => ?_, hwl'⟩
    · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
      rcases hw' with ⟨w, hw, rfl⟩; dsimp only [trW] at hp'; rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
      obtain ⟨A, hA, hid, ty, he⟩ := hpk w hw p hp hnc
      exact ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, hid, ty, by
        dsimp only [RegionAbs.substLoan]; rw [List.getElem?_map, he]; rfl⟩
    · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hr'
      rcases hr' with ⟨r, hr, rfl⟩; obtain ⟨hnc, hsm⟩ := hrrel r hr
      exact ⟨fun hc => hnc (os_substLoan_containsLoan_ren_rev hfresh (hfr.2 r hr) hc),
        by dsimp only [trR]; rw [hcanc_eq r.ℓ_root (hfr.2 r hr)]; exact hsm⟩
    · simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      obtain ⟨hnp, hl1, hl2, hloop⟩ := hf A hA
      have hnp' : ∀ f ∈ (F_abs A.id).map (AbsEntryFrac.substLoan ℓ_new ℓ_old), f ≠ .parked := by
        intro f hf; rcases List.mem_map.mp hf with ⟨f₀, hf₀, rfl⟩
        cases f₀ <;> simp only [AbsEntryFrac.substLoan, ne_eq, reduceCtorEq, not_false_eq_true]
        exact fun _ => hnp .parked hf₀ rfl
      refine ⟨hnp', by simpa [RegionAbs.substLoan] using hl1, by simpa [RegionAbs.substLoan] using hl2, fun idx e' he' => ?_⟩
      dsimp only [RegionAbs.substLoan] at he'; rw [Option.mem_def, List.getElem?_map, Option.map_eq_some_iff] at he'
      rcases he' with ⟨e, he, rfl⟩; have h0 := hloop idx e (Option.mem_def.mpr he)
      cases e with
      | borrowShr ℓ_in ty =>
        dsimp only [AbsProjEntry.substLoan]
        refine ⟨fun w' hw' p' hp' hnc ha hi => ?_, ?_⟩
        · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
          rcases hw' with ⟨w, hw, rfl⟩; dsimp only [trW] at hp'; rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
          rw [h0.1 w hw p hp hnc ha hi]
        · dsimp only [RegionAbs.substLoan]; rw [hpark_frac_eq A.id idx]
          rcases h0.2 with ⟨hz, heq⟩ | ⟨hpos, q_tot, hfa, hdisj⟩
          · exact Or.inl ⟨hz, by simp only [List.getElem?_map, heq]⟩
          · refine Or.inr ⟨hpos, q_tot, by simp only [List.getElem?_map, hfa]; rfl, ?_⟩
            rcases hdisj with ⟨hpk, hqv⟩ | ⟨q_free, hff, hqv⟩
            · exact Or.inl ⟨by simp only [List.getElem?_map, hpk]; rfl, hqv⟩
            · exact Or.inr ⟨q_free, by simp only [List.getElem?_map, hff]; rfl, hqv⟩
      | loanMut _ _ | borrowMut _ _ | loanShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
        dsimp only [AbsProjEntry.substLoan, RegionAbs.substLoan] at h0 ⊢; simp only [List.getElem?_map, h0]
  · intro s' hs'; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'; exact ⟨s, hs, rfl⟩

omit [LLBCBaseGS GF] in
private theorem os_wireCoherent_substLoan {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {innerOrigin innerOrigin' : LLBC.Loan → LLBC.Loan}
    {ectx ectx' : EdgeResCtx ctx GF} {ℓ_new ℓ_old : LLBC.Loan}
    {sw_tot : LLBC.Loan → LLBC.Loan}
    (hwire : CharonWireCoherent Ω innerOrigin ectx)
    (hinj_sw : Function.Injective sw_tot)
    (hio_sw : ∀ x ∈ Ω.allLoans, sw_tot (innerOrigin x) = innerOrigin' (if x == ℓ_old then ℓ_new else x))
    (hect_eq : ∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
      ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
      ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
      ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw_tot o, r, τ))) :
    CharonWireCoherent (Ω.substLoan ℓ_new ℓ_old) innerOrigin' ectx' := by
  let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
  have hmem_abs : ∀ B ∈ (Ω.substLoan ℓ_new ℓ_old).abs, ∃ A ∈ Ω.abs, B = A.substLoan ℓ_new ℓ_old := by
    intro B hB; simp only [SymState.substLoan, List.mem_map] at hB; rcases hB with ⟨A, hA, rfl⟩; exact ⟨A, hA, rfl⟩
  have hloan_orig : ∀ {A : RegionAbs}, A ∈ Ω.abs → ∀ {ℓ : LLBC.Loan}, A.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun {A} hA {ℓ} hl =>
    (mem_allLoans_iff_containsLoan Ω _).mpr (Or.inr (Or.inr (Or.inr ⟨_, hA, hl⟩)))
  have hio_abs_eq : ∀ {A : RegionAbs}, A ∈ Ω.abs → ∀ {ℓ : LLBC.Loan}, A.containsLoan ℓ = true →
      innerOrigin' (ren ℓ) = sw_tot (innerOrigin ℓ) := fun {A} hA {ℓ} hl =>
    (hio_sw _ (hloan_orig hA hl)).symm
  have hreg_eq : ∀ A : RegionAbs, (A.substLoan ℓ_new ℓ_old).regions = A.regions := fun A => by simp [RegionAbs.substLoan]
  have hpar_eq : ∀ A : RegionAbs, (A.substLoan ℓ_new ℓ_old).parents = A.parents := fun A => by simp [RegionAbs.substLoan]
  have hcan_eq : ∀ A : RegionAbs, (A.substLoan ℓ_new ℓ_old).canEnd = A.canEnd := fun A => by simp [RegionAbs.substLoan]
  have hid_eq : ∀ A : RegionAbs, (A.substLoan ℓ_new ℓ_old).id = A.id := fun A => by simp [RegionAbs.substLoan]
  have hbm_rev : ∀ {A : RegionAbs}, A ∈ Ω.abs → ∀ {ℓ' v'}, AbsProjEntry.borrowMut ℓ' v' ∈ (A.substLoan ℓ_new ℓ_old).entries →
      ∃ ℓ₀ v₀, AbsProjEntry.borrowMut ℓ₀ v₀ ∈ A.entries ∧ ℓ' = ren ℓ₀ ∧ v' = v₀.substLoan ℓ_new ℓ_old := by
    intro A _ ℓ' v' hm; simp only [RegionAbs.substLoan, List.mem_map] at hm
    rcases hm with ⟨e, he, heq⟩; cases e with
    | borrowMut ℓ₀ v₀ => simp only [AbsProjEntry.substLoan, AbsProjEntry.borrowMut.injEq] at heq; exact ⟨ℓ₀, v₀, he, heq.1.symm, heq.2.symm⟩
    | _ => simp [AbsProjEntry.substLoan] at heq
  have hlm_rev : ∀ {A : RegionAbs}, A ∈ Ω.abs → ∀ {ℓ' ty'}, AbsProjEntry.loanMut ℓ' ty' ∈ (A.substLoan ℓ_new ℓ_old).entries →
      ∃ ℓ₀, AbsProjEntry.loanMut ℓ₀ ty' ∈ A.entries ∧ ℓ' = ren ℓ₀ := by
    intro A _ ℓ' ty' hm; simp only [RegionAbs.substLoan, List.mem_map] at hm
    rcases hm with ⟨e, he, heq⟩; cases e with
    | loanMut ℓ₀ ty₀ => simp only [AbsProjEntry.substLoan, AbsProjEntry.loanMut.injEq] at heq; exact ⟨ℓ₀, heq.2 ▸ he, heq.1.symm⟩
    | _ => simp [AbsProjEntry.substLoan] at heq
  have habm_ty : ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).absBorrowMutPointeeTy? = v.absBorrowMutPointeeTy? :=
    os_absBorrowMutPointeeTy?_substLoan ℓ_new ℓ_old
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC ⟨o, r, τ⟩ hx
    obtain ⟨A, hA, rfl⟩ := hmem_abs C hC
    rw [hid_eq, (hect_eq A.id).2.2.1, List.mem_map] at hx
    rcases hx with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩; cases heq
    obtain ⟨P, hP, hp_par, hp_out⟩ := hwire.outerPipeIn_backed A hA (o₀, r, τ) hm₀
    exact ⟨P.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hP, by simpa [hpar_eq] using hp_par,
      by rw [hid_eq, (hect_eq P.id).2.2.2]; exact List.mem_map.mpr ⟨(o₀, r, τ), hp_out, rfl⟩⟩
  · intro C hC o r τ hx
    obtain ⟨A, hA, rfl⟩ := hmem_abs C hC
    rw [hid_eq, (hect_eq A.id).1, List.mem_map] at hx
    rcases hx with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩; cases heq
    obtain ⟨hr_mem, hr_ne, hdisj⟩ := hwire.innerIn_backed A hA o₀ r τ hm₀
    refine ⟨by simpa [hreg_eq] using hr_mem, hr_ne, ?_⟩
    rcases hdisj with ⟨P, hP, hp_par, ℓ₀, v₀, ty₀, he_p, hpt, htb, rfl, hgb⟩ |
        ⟨M, hM, hm_par, hm_can⟩
    · have hℓ₀ : P.containsLoan ℓ₀ = true := List.any_eq_true.mpr ⟨_, he_p, by simp [AbsProjEntry.containsLoan]⟩
      exact Or.inl ⟨P.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hP, by simpa [hid_eq, hpar_eq] using hp_par,
        ren ℓ₀, v₀.substLoan ℓ_new ℓ_old, ty₀,
        List.mem_map.mpr ⟨.borrowMut ℓ₀ v₀, he_p, rfl⟩, by rw [habm_ty]; exact hpt, htb,
        hio_abs_eq hP hℓ₀, hgb⟩
    · exact Or.inr ⟨M.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hM, by simpa [hid_eq, hpar_eq] using hm_par,
        by simpa [hcan_eq] using hm_can⟩
  · intro P' hP' o r τ hx
    obtain ⟨P, hP, rfl⟩ := hmem_abs P' hP'
    rw [hid_eq, (hect_eq P.id).2.1, List.mem_map] at hx
    rcases hx with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩; cases heq
    obtain ⟨hr_mem, hr_ne, hdisj⟩ := hwire.innerOut_backed P hP o₀ r τ hm₀
    refine ⟨by simpa [hreg_eq] using hr_mem, hr_ne, ?_⟩
    rcases hdisj with ⟨A_loan, hAl, hal_par, ℓ₀, ty_in, hm_al, htb, rfl, hgb⟩ |
        ⟨M, hM, hm_par, hm_can⟩
    · have hℓ₀ : A_loan.containsLoan ℓ₀ = true := List.any_eq_true.mpr ⟨_, hm_al, by simp [AbsProjEntry.containsLoan]⟩
      exact Or.inl ⟨A_loan.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hAl,
        by simpa [hid_eq, hpar_eq] using hal_par, ren ℓ₀, ty_in,
        List.mem_map.mpr ⟨.loanMut ℓ₀ ty_in, hm_al, rfl⟩, htb, hio_abs_eq hAl hℓ₀, hgb⟩
    · exact Or.inr ⟨M.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hM, by simpa [hid_eq, hpar_eq] using hm_par,
        by simpa [hcan_eq] using hm_can⟩
  · intro A₁' hA₁' ℓ₁' ty₁ hm1' A₂' hA₂' ℓ₂' ty₂ hm2' heq_io r τ₁ τ₂ hg1 hg2
    obtain ⟨A₁, hA₁, rfl⟩ := hmem_abs A₁' hA₁'
    obtain ⟨A₂, hA₂, rfl⟩ := hmem_abs A₂' hA₂'
    obtain ⟨ℓ₁, hm1, rfl⟩ := hlm_rev hA₁ hm1'
    obtain ⟨ℓ₂, hm2, rfl⟩ := hlm_rev hA₂ hm2'
    have hℓ₁ : A₁.containsLoan ℓ₁ = true := List.any_eq_true.mpr ⟨_, hm1, by simp [AbsProjEntry.containsLoan]⟩
    have hℓ₂ : A₂.containsLoan ℓ₂ = true := List.any_eq_true.mpr ⟨_, hm2, by simp [AbsProjEntry.containsLoan]⟩
    rw [hio_abs_eq hA₁ hℓ₁, hio_abs_eq hA₂ hℓ₂] at heq_io
    exact hwire.loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ hm1 A₂ hA₂ ℓ₂ ty₂ hm2 (hinj_sw heq_io) r τ₁ τ₂ hg1 hg2
  · intro A' hA' hcan ℓ₁' v₁' ty₁ hm1' hpt1 htb1 ℓ₂' v₂' ty₂ hm2' hpt2 htb2 hne'
    obtain ⟨A, hA, rfl⟩ := hmem_abs A' hA'
    obtain ⟨ℓ₁, v₁, hm1, rfl, rfl⟩ := hbm_rev hA hm1'
    obtain ⟨ℓ₂, v₂, hm2, rfl, rfl⟩ := hbm_rev hA hm2'
    rw [habm_ty] at hpt1 hpt2
    have hne : ℓ₁ ≠ ℓ₂ := fun heq => hne' (by simp [ren, heq])
    have hℓ₁ : A.containsLoan ℓ₁ = true := List.any_eq_true.mpr ⟨_, hm1, by simp [AbsProjEntry.containsLoan]⟩
    have hℓ₂ : A.containsLoan ℓ₂ = true := List.any_eq_true.mpr ⟨_, hm2, by simp [AbsProjEntry.containsLoan]⟩
    rw [hio_abs_eq hA hℓ₁, hio_abs_eq hA hℓ₂]
    exact fun heq => hwire.borrowMut_origin_inj A hA (by simpa [hcan_eq] using hcan)
      ℓ₁ v₁ ty₁ hm1 hpt1 htb1 ℓ₂ v₂ ty₂ hm2 hpt2 htb2 hne (hinj_sw heq)
  · intro A_outer' hAo' ℓ' ty_in hm' htb r τ hr_ne hreg hgb ⟨P₀', hPo', hpar0, hreg0⟩
    obtain ⟨A_outer, hAo, rfl⟩ := hmem_abs A_outer' hAo'
    obtain ⟨ℓ₀, hm₀, rfl⟩ := hlm_rev hAo hm'
    obtain ⟨P₀, hP₀, rfl⟩ := hmem_abs P₀' hPo'
    obtain ⟨P_t, hPt, hp_par, hp_reg, hp_out, hp_uniq⟩ := hwire.innerOut_unsplit_complete_exact
      A_outer hAo ℓ₀ ty_in hm₀ htb r τ hr_ne hreg hgb
      ⟨P₀, hP₀, by simpa [hid_eq, hpar_eq] using hpar0, by simpa [hreg_eq] using hreg0⟩
    have hℓ₀ : A_outer.containsLoan ℓ₀ = true := List.any_eq_true.mpr ⟨_, hm₀, by simp [AbsProjEntry.containsLoan]⟩
    refine ⟨P_t.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hPt,
      by simpa [hid_eq, hpar_eq] using hp_par, by simpa [hreg_eq] using hp_reg, ?_, ?_⟩
    · rw [hid_eq, (hect_eq P_t.id).2.1, hio_abs_eq hAo hℓ₀]
      exact List.mem_map.mpr ⟨(innerOrigin ℓ₀, r, τ), hp_out, rfl⟩
    · intro τ₀ hm₀'
      rw [hid_eq, (hect_eq P_t.id).2.1, hio_abs_eq hAo hℓ₀, List.mem_map] at hm₀'
      rcases hm₀' with ⟨⟨o₀, r₀, τ₀'⟩, hmem₀, heq⟩
      obtain ⟨hinj_o, rfl, rfl⟩ := Prod.mk.inj heq
      exact hp_uniq τ₀ (hinj_sw hinj_o ▸ hmem₀)
  · intro P' hP' hcan ℓ' v₀' ty₀ hm' hpt htb r τ hr_ne hreg hgb ⟨C₀', hCo', hpar0, hreg0⟩
    obtain ⟨P, hP, rfl⟩ := hmem_abs P' hP'
    obtain ⟨ℓ₀, v₀, hm₀, rfl, rfl⟩ := hbm_rev hP hm'
    rw [habm_ty] at hpt
    obtain ⟨C₀, hC₀, rfl⟩ := hmem_abs C₀' hCo'
    obtain ⟨C_t, hCt, hc_par, hc_reg, hc_in, hc_uniq⟩ := hwire.innerIn_unreleased_complete_exact
      P hP (by simpa [hcan_eq] using hcan) ℓ₀ v₀ ty₀ hm₀ hpt htb r τ hr_ne hreg hgb
      ⟨C₀, hC₀, by simpa [hid_eq, hpar_eq] using hpar0, by simpa [hreg_eq] using hreg0⟩
    have hℓ₀ : P.containsLoan ℓ₀ = true := List.any_eq_true.mpr ⟨_, hm₀, by simp [AbsProjEntry.containsLoan]⟩
    refine ⟨C_t.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hCt,
      by simpa [hid_eq, hpar_eq] using hc_par, by simpa [hreg_eq] using hc_reg, ?_, ?_⟩
    · rw [hid_eq, (hect_eq C_t.id).1, hio_abs_eq hP hℓ₀]
      exact List.mem_map.mpr ⟨(innerOrigin ℓ₀, r, τ), hc_in, rfl⟩
    · intro τ₀ hm₀'
      rw [hid_eq, (hect_eq C_t.id).1, hio_abs_eq hP hℓ₀, List.mem_map] at hm₀'
      rcases hm₀' with ⟨⟨o₀, r₀, τ₀'⟩, hmem₀, heq⟩
      obtain ⟨hinj_o, rfl, rfl⟩ := Prod.mk.inj heq
      exact hc_uniq τ₀ (hinj_sw hinj_o ▸ hmem₀)

private theorem os_allShrRefLoansPinned_substLoan
    {Ω : SymState} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {L L' : LLBC.Loan → LLBC.Loan} {complSyms : List SymId}
    {snaps snaps' : List SymVal} {ℓ_new ℓ_old : LLBC.Loan}
    (hpin_all : AllShrRefLoansPinned Ω Γ_symB S L snaps complSyms)
    (hfresh : Ω.LoanFresh ℓ_new)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr_shr_res : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false)
    (hfr_in_sr : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ complSyms) → Γ_symB.get? σ = some e →
      e.inner.containsLoanShr ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false)
    (hfr_abs_e : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsLoan ℓ_new = false)
    (hsn_led : snaps' = snaps.map (fun s => s.substLoan ℓ_new ℓ_old))
    (hfr_snaps : ∀ s ∈ snaps, s.containsLoan ℓ_new = false) :
    AllShrRefLoansPinned (Ω.substLoan ℓ_new ℓ_old) (Γ_symB.substLoan ℓ_new ℓ_old) S L' snaps' complSyms := by
  let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
  have hL_ren : ∀ ℓ₀, ℓ₀ ≠ ℓ_new → L' (ren ℓ₀) = L ℓ₀ := fun ℓ₀ hne₀ =>
    osib_substLoan_loan_eq hL_new hL_ne hne₀
  refine ⟨fun x v' hx ℓ' hlr => ?_, fun u v' hu ℓ' hlr => ?_, fun A' hA' e' he' ℓ' hlr => ?_, fun σ e' hc hg => ?_, fun sn' hsn' ℓ' hlr => ?_⟩
  · simp only [SymState.substLoan_getLocal?, Option.map_eq_some_iff] at hx
    rcases hx with ⟨s, hs, heq⟩; cases s with | dead _ => cases heq | live v =>
      simp only [LocalSlot.substLoan, LocalSlot.live.injEq] at heq; subst heq
      rcases hlr with hl | hr
      · obtain ⟨ℓ₀, h0, rfl⟩ := osib_substLoan_containsLoanShr ℓ_new ℓ_old ℓ' v hl
        have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; exact hfresh (Or.inl ⟨x, v, hs, SymVal.containsLoan_of_containsLoanShr h0⟩)
        rw [hL_ren ℓ₀ hne₀]; exact hpin_all.1 x v hs ℓ₀ (Or.inl h0)
      · obtain ⟨ℓ₀, h0, rfl⟩ := osib_substLoan_containsBorrowShrRes ℓ_new ℓ_old ℓ' v hr
        have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; exact hfresh (Or.inl ⟨x, v, hs, SymVal.containsLoan_of_containsBorrowShrRes h0⟩)
        rw [hL_ren ℓ₀ hne₀]; exact hpin_all.1 x v hs ℓ₀ (Or.inr h0)
  · simp only [SymState.substLoan_getAnon?, Option.map_eq_some_iff] at hu
    rcases hu with ⟨v, hv, rfl⟩
    rcases hlr with hl | hr
    · obtain ⟨ℓ₀, h0, rfl⟩ := osib_substLoan_containsLoanShr ℓ_new ℓ_old ℓ' v hl
      have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; exact hfresh (Or.inr (Or.inl ⟨u, v, hv, SymVal.containsLoan_of_containsLoanShr h0⟩))
      rw [hL_ren ℓ₀ hne₀]; exact hpin_all.2.1 u v hv ℓ₀ (Or.inl h0)
    · obtain ⟨ℓ₀, h0, rfl⟩ := osib_substLoan_containsBorrowShrRes ℓ_new ℓ_old ℓ' v hr
      have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; exact hfresh (Or.inr (Or.inl ⟨u, v, hv, SymVal.containsLoan_of_containsBorrowShrRes h0⟩))
      rw [hL_ren ℓ₀ hne₀]; exact hpin_all.2.1 u v hv ℓ₀ (Or.inr h0)
  · simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
    simp only [RegionAbs.substLoan, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
    have hfr_e : e.containsLoan ℓ_new = false := hfr_abs_e A hA e he
    cases e with
    | loanShr ℓ₀ sn =>
      dsimp only [AbsProjEntry.substLoan] at hlr
      rcases hlr with hl | hr
      · simp only [AbsProjEntry.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hl
        rcases hl with rfl | hl'
        · have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; simp [AbsProjEntry.containsLoan] at hfr_e
          rw [show (if ℓ₀ = ℓ_old then ℓ_new else ℓ₀) = ren ℓ₀ from by simp [ren], hL_ren ℓ₀ hne₀]
          exact hpin_all.2.2.1 A hA (.loanShr ℓ₀ sn) he ℓ₀ (Or.inl (by simp [AbsProjEntry.containsLoanShr]))
        · obtain ⟨ℓ₁, h1, rfl⟩ := osib_substLoan_containsLoanShr ℓ_new ℓ_old ℓ' sn hl'
          have hne₁ : ℓ₁ ≠ ℓ_new := fun h => by subst h; have hc := SymVal.containsLoan_of_containsLoanShr h1; simp [AbsProjEntry.containsLoan, hc] at hfr_e
          rw [hL_ren ℓ₁ hne₁]; exact hpin_all.2.2.1 A hA (.loanShr ℓ₀ sn) he ℓ₁ (Or.inl (by simp [AbsProjEntry.containsLoanShr, h1]))
      · simp only [AbsProjEntry.containsBorrowShrRes] at hr
        obtain ⟨ℓ₁, h1, rfl⟩ := osib_substLoan_containsBorrowShrRes ℓ_new ℓ_old ℓ' sn hr
        have hne₁ : ℓ₁ ≠ ℓ_new := fun h => by subst h; have hc := SymVal.containsLoan_of_containsBorrowShrRes h1; simp [AbsProjEntry.containsLoan, hc] at hfr_e
        rw [hL_ren ℓ₁ hne₁]; exact hpin_all.2.2.1 A hA (.loanShr ℓ₀ sn) he ℓ₁ (Or.inr (by simpa [AbsProjEntry.containsBorrowShrRes] using h1))
    | borrowShr ℓ₀ ty =>
      dsimp only [AbsProjEntry.substLoan] at hlr
      rcases hlr with hl | hr
      · simp [AbsProjEntry.containsLoanShr] at hl
      · simp only [AbsProjEntry.containsBorrowShrRes, beq_iff_eq] at hr; subst hr
        have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; simp [AbsProjEntry.containsLoan] at hfr_e
        rw [show (if ℓ₀ = ℓ_old then ℓ_new else ℓ₀) = ren ℓ₀ from by simp [ren], hL_ren ℓ₀ hne₀]
        exact hpin_all.2.2.1 A hA (.borrowShr ℓ₀ ty) he ℓ₀ (Or.inr (by simp [AbsProjEntry.containsBorrowShrRes]))
    | borrowMut ℓ₀ v =>
      dsimp only [AbsProjEntry.substLoan] at hlr
      rcases hlr with hl | hr
      · simp only [AbsProjEntry.containsLoanShr] at hl
        obtain ⟨ℓ₁, h1, rfl⟩ := osib_substLoan_containsLoanShr ℓ_new ℓ_old ℓ' v hl
        have hne₁ : ℓ₁ ≠ ℓ_new := fun h => by subst h; have hc := SymVal.containsLoan_of_containsLoanShr h1; simp [AbsProjEntry.containsLoan, hc] at hfr_e
        rw [hL_ren ℓ₁ hne₁]; exact hpin_all.2.2.1 A hA (.borrowMut ℓ₀ v) he ℓ₁ (Or.inl (by simpa [AbsProjEntry.containsLoanShr] using h1))
      · simp only [AbsProjEntry.containsBorrowShrRes] at hr
        obtain ⟨ℓ₁, h1, rfl⟩ := osib_substLoan_containsBorrowShrRes ℓ_new ℓ_old ℓ' v hr
        have hne₁ : ℓ₁ ≠ ℓ_new := fun h => by subst h; have hc := SymVal.containsLoan_of_containsBorrowShrRes h1; simp [AbsProjEntry.containsLoan, hc] at hfr_e
        rw [hL_ren ℓ₁ hne₁]; exact hpin_all.2.2.1 A hA (.borrowMut ℓ₀ v) he ℓ₁ (Or.inr (by simpa [AbsProjEntry.containsBorrowShrRes] using h1))
    | _ => rcases hlr with hl₁ | hr₁ <;> simp [AbsProjEntry.substLoan, AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes] at *
  · have hσΩ : Ω.containsSymB σ ∨ σ ∈ complSyms := hc.imp_left fun h => by
      rcases h with ⟨x, v', hx, hs⟩ | ⟨u, v', hu, hs⟩ | ⟨A', hA', hc'⟩
      · simp only [SymState.substLoan_getLocal?, Option.map_eq_some_iff] at hx
        rcases hx with ⟨s, hxs, heq⟩; cases s with | dead _ => cases heq | live v =>
          simp only [LocalSlot.substLoan, LocalSlot.live.injEq] at heq; subst heq
          exact Or.inl ⟨x, v, hxs, by rwa [← osib_substLoan_containsSymB_iff ℓ_new ℓ_old σ]⟩
      · simp only [SymState.substLoan_getAnon?, Option.map_eq_some_iff] at hu
        rcases hu with ⟨v, huv, rfl⟩
        exact Or.inr (Or.inl ⟨u, v, huv, by rwa [← osib_substLoan_containsSymB_iff ℓ_new ℓ_old σ]⟩)
      · simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
        simp only [RegionAbs.containsSymB, RegionAbs.substLoan, List.mem_map, List.any_eq_true] at hc'
        rcases hc' with ⟨e', ⟨e, he, rfl⟩, hce⟩
        refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
        cases e with
        | borrowMut _ v | loanShr _ v =>
          simpa [AbsProjEntry.substLoan, AbsProjEntry.containsSymB, osib_substLoan_containsSymB_iff] using hce
        | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
          simpa [AbsProjEntry.substLoan, AbsProjEntry.containsSymB] using hce
        | _ => simp [AbsProjEntry.substLoan, AbsProjEntry.containsSymB] at hce
    rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg
    rcases hg with ⟨e, hg₀, rfl⟩
    have hpin_e := hpin_all.2.2.2.1 σ e hσΩ hg₀
    have hne_sb : e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false :=
      hfr_shr_res σ e hσΩ hg₀
    refine ⟨fun ℓ' hb => ?_, fun ℓ' hlr => ?_⟩
    · dsimp only [SymBValEntry.substLoan] at hb
      obtain ⟨ℓ₀, h0, rfl⟩ := osib_substLoan_containsBorrowShrRes ℓ_new ℓ_old ℓ' e.valSym hb
      have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; rw [hne_sb.2] at h0; cases h0
      rw [hL_ren ℓ₀ hne₀]; exact hpin_e.1 ℓ₀ h0
    · dsimp only [SymBValEntry.substLoan] at hlr
      have hne_in := hfr_in_sr σ e hσΩ hg₀
      rcases hlr with hl | hr
      · rw [os_evac_inner_containsLoanShr_false] at hl; cases hl
      · obtain ⟨ℓ₀, h0, rfl⟩ := os_evac_inner_substLoan_containsBorrowShrRes_rev ℓ_new ℓ_old ℓ' e.inner hr
        have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; rw [hne_in.2] at h0; cases h0
        rw [hL_ren ℓ₀ hne₀]; exact hpin_e.2 ℓ₀ (Or.inr h0)
  · rw [hsn_led, List.mem_map] at hsn'
    rcases hsn' with ⟨sn, hsn, rfl⟩
    have hne_l : sn.containsLoan ℓ_new = false := hfr_snaps sn hsn
    rcases hlr with hl | hr
    · obtain ⟨ℓ₀, h0, rfl⟩ := osib_substLoan_containsLoanShr ℓ_new ℓ_old ℓ' sn hl
      have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; have hc := SymVal.containsLoan_of_containsLoanShr h0; rw [hne_l] at hc; cases hc
      rw [hL_ren ℓ₀ hne₀]; exact hpin_all.2.2.2.2 sn hsn ℓ₀ (Or.inl h0)
    · obtain ⟨ℓ₀, h0, rfl⟩ := osib_substLoan_containsBorrowShrRes ℓ_new ℓ_old ℓ' sn hr
      have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; have hc := SymVal.containsLoan_of_containsBorrowShrRes h0; rw [hne_l] at hc; cases hc
      rw [hL_ren ℓ₀ hne₀]; exact hpin_all.2.2.2.2 sn hsn ℓ₀ (Or.inr h0)

omit [LLBCBaseGS GF] in
private theorem os_unsizeReadyInv_substLoan {ctx : PolyTyCtx Eff krate fd}
    {slotRes slotRes' : SlotResMap ctx GF} {L L' : LLBC.Loan → LLBC.Loan}
    {U : LLBC.Loan → Option Nat} {Ω : SymState} {ℓ_new ℓ_old : LLBC.Loan}
    (huns : UnsizeReadyInv ctx slotRes L U Ω)
    (hfresh : Ω.LoanFresh ℓ_new) (hnotStat : Ω.getStaticLoan? ℓ_old = none)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hsr_loan : ∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan (if ℓ == ℓ_old then ℓ_new else ℓ)) = slotRes (.loan ℓ)) :
    UnsizeReadyInv ctx slotRes' L' U (Ω.substLoan ℓ_new ℓ_old) := by
  let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
  have hL_ren : ∀ ℓ₀, ℓ₀ ≠ ℓ_new → L' (ren ℓ₀) = L ℓ₀ := fun ℓ₀ hne₀ =>
    osib_substLoan_loan_eq hL_new hL_ne hne₀
  have hall_rev : ∀ ℓ', ℓ' ∈ (Ω.substLoan ℓ_new ℓ_old).allLoans →
      ∃ ℓ₀ ∈ Ω.allLoans, ℓ' = ren ℓ₀ ∧ slotRes' (.loan (ren ℓ₀)) = slotRes (.loan ℓ₀) ∧ L' (ren ℓ₀) = L ℓ₀ := by
    intro ℓ' hℓ'
    rw [mem_allLoans_iff_containsLoan] at hℓ'
    rcases hℓ' with ⟨x, v', hx, hc⟩ | ⟨u, v', hu, hc⟩ | hst | ⟨A', hA', hc⟩
    · simp only [SymState.substLoan_getLocal?, Option.map_eq_some_iff] at hx
      rcases hx with ⟨s, hs, heq⟩; cases s with | dead _ => cases heq | live v =>
        simp only [LocalSlot.substLoan, LocalSlot.live.injEq] at heq; subst heq
        obtain ⟨ℓ₀, h0, rfl⟩ := os_val_substLoan_containsLoan_rev ℓ_new ℓ_old ℓ' v hc
        have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; exact hfresh (Or.inl ⟨x, v, hs, h0⟩)
        have hm₀ : ℓ₀ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ₀).mpr (Or.inl ⟨x, v, hs, h0⟩)
        exact ⟨ℓ₀, hm₀, rfl, hsr_loan ℓ₀ hne₀, hL_ren ℓ₀ hne₀⟩
    · simp only [SymState.substLoan_getAnon?, Option.map_eq_some_iff] at hu
      rcases hu with ⟨v, hv, rfl⟩
      obtain ⟨ℓ₀, h0, rfl⟩ := os_val_substLoan_containsLoan_rev ℓ_new ℓ_old ℓ' v hc
      have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; exact hfresh (Or.inr (Or.inl ⟨u, v, hv, h0⟩))
      have hm₀ : ℓ₀ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ₀).mpr (Or.inr (Or.inl ⟨u, v, hv, h0⟩))
      exact ⟨ℓ₀, hm₀, rfl, hsr_loan ℓ₀ hne₀, hL_ren ℓ₀ hne₀⟩
    · simp only [SymState.substLoan_getStaticLoan?] at hst
      have hne' : ℓ' ≠ ℓ_new := fun h => by subst h; exact hfresh (Or.inr (Or.inr (Or.inl hst)))
      have hne_o : ℓ' ≠ ℓ_old := fun h => by
        subst h; rw [Option.isSome_iff_exists] at hst; obtain ⟨t, ht⟩ := hst; rw [hnotStat] at ht; cases ht
      have hren' : ren ℓ' = ℓ' := by simp [ren, hne_o]
      have hm₀ : ℓ' ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ').mpr (Or.inr (Or.inr (Or.inl hst)))
      exact ⟨ℓ', hm₀, hren'.symm, hsr_loan ℓ' hne', (by rw [hren']; exact hL_ne ℓ' hne')⟩
    · simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      simp only [RegionAbs.containsLoan, RegionAbs.substLoan, List.mem_map, List.any_eq_true] at hc
      rcases hc with ⟨e', ⟨e, he, rfl⟩, hce⟩
      have hce_rev : ∃ ℓ₀, e.containsLoan ℓ₀ = true ∧ ℓ' = ren ℓ₀ := by
        cases e with
        | loanMut ℓ₀ _ | borrowShr ℓ₀ _ => exact ⟨ℓ₀, by simp [AbsProjEntry.containsLoan], by simpa [ren, AbsProjEntry.substLoan, AbsProjEntry.containsLoan] using hce.symm⟩
        | borrowMut ℓ₀ v =>
          simp only [AbsProjEntry.substLoan, AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq] at hce
          rcases hce with heq | hv
          · exact ⟨ℓ₀, by simp [AbsProjEntry.containsLoan], by simpa [ren] using heq⟩
          · obtain ⟨ℓ₁, h1, he1⟩ := os_val_substLoan_containsLoan_rev ℓ_new ℓ_old ℓ' v hv
            exact ⟨ℓ₁, by simp [AbsProjEntry.containsLoan, h1], he1⟩
        | loanShr ℓ₀ sn =>
          simp only [AbsProjEntry.substLoan, AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq] at hce
          rcases hce with heq | hv
          · exact ⟨ℓ₀, by simp [AbsProjEntry.containsLoan], by simpa [ren] using heq⟩
          · obtain ⟨ℓ₁, h1, he1⟩ := os_val_substLoan_containsLoan_rev ℓ_new ℓ_old ℓ' sn hv
            exact ⟨ℓ₁, by simp [AbsProjEntry.containsLoan, h1], he1⟩
        | _ => simp [AbsProjEntry.substLoan, AbsProjEntry.containsLoan] at hce
      obtain ⟨ℓ₀, h0, rfl⟩ := hce_rev
      have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by
        subst h; exact hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, h0⟩⟩)))
      have hm₀ : ℓ₀ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ₀).mpr
        (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, h0⟩⟩)))
      exact ⟨ℓ₀, hm₀, rfl, hsr_loan ℓ₀ hne₀, hL_ren ℓ₀ hne₀⟩
  have hmut_rev : ∀ ℓ' ty', hasLoanMutAt (Ω.substLoan ℓ_new ℓ_old) ℓ' ty' →
      ∃ ℓ₀, hasLoanMutAt Ω ℓ₀ ty' ∧ ℓ' = ren ℓ₀ ∧ L' (ren ℓ₀) = L ℓ₀ := by
    intro ℓ' ty' hm
    rcases hm with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | ⟨A', hA', e', he', hsub⟩
    · simp only [SymState.substLoan_getLocal?, Option.map_eq_some_iff] at hx
      rcases hx with ⟨s, hs, heq⟩; cases s with | dead _ => cases heq | live v =>
        simp only [LocalSlot.substLoan, LocalSlot.live.injEq] at heq; subst heq
        obtain ⟨ℓ₀, h0, rfl⟩ := os_val_hasLoanMutAt_substLoan_rev ℓ_new ℓ_old ℓ' ty' hv'
        have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by
          subst h; exact hfresh (Or.inl ⟨x, v, hs, os_hasLoanMutAt_val_containsLoan h0⟩)
        exact ⟨ℓ₀, Or.inl ⟨x, v, hs, h0⟩, rfl, hL_ren ℓ₀ hne₀⟩
    · simp only [SymState.substLoan_getAnon?, Option.map_eq_some_iff] at hu
      rcases hu with ⟨v, hv, rfl⟩
      obtain ⟨ℓ₀, h0, rfl⟩ := os_val_hasLoanMutAt_substLoan_rev ℓ_new ℓ_old ℓ' ty' hv'
      have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by
        subst h; exact hfresh (Or.inr (Or.inl ⟨u, v, hv, os_hasLoanMutAt_val_containsLoan h0⟩))
      exact ⟨ℓ₀, Or.inr (Or.inl ⟨u, v, hv, h0⟩), rfl, hL_ren ℓ₀ hne₀⟩
    · simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      simp only [RegionAbs.substLoan, List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
      have hsub_rev : ∃ ℓ₀, (e = .loanMut ℓ₀ ty' ∨ (∃ ℓ₀' v₀, e = .borrowMut ℓ₀' v₀ ∧ SymValHasLoanMutAt ℓ₀ ty' v₀) ∨
          (∃ ℓ₀' v₀, e = .loanShr ℓ₀' v₀ ∧ SymValHasLoanMutAt ℓ₀ ty' v₀)) ∧ ℓ' = ren ℓ₀ := by
        cases e with
        | loanMut ℓ₀ ty₀ =>
          rcases hsub with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
          · simp only [AbsProjEntry.substLoan] at h; cases h; exact ⟨ℓ₀, Or.inl rfl, rfl⟩
          · cases h
          · cases h
        | borrowMut ℓ₀ v₀ =>
          rcases hsub with h | ⟨_, _, h, hm0⟩ | ⟨_, _, h, _⟩
          · cases h
          · simp only [AbsProjEntry.substLoan] at h; cases h
            obtain ⟨ℓ₁, h1, rfl⟩ := os_val_hasLoanMutAt_substLoan_rev ℓ_new ℓ_old ℓ' ty' hm0
            exact ⟨ℓ₁, Or.inr (Or.inl ⟨ℓ₀, v₀, rfl, h1⟩), rfl⟩
          · cases h
        | loanShr ℓ₀ v₀ =>
          rcases hsub with h | ⟨_, _, h, _⟩ | ⟨_, _, h, hm0⟩
          · cases h
          · cases h
          · simp only [AbsProjEntry.substLoan] at h; cases h
            obtain ⟨ℓ₁, h1, rfl⟩ := os_val_hasLoanMutAt_substLoan_rev ℓ_new ℓ_old ℓ' ty' hm0
            exact ⟨ℓ₁, Or.inr (Or.inr ⟨ℓ₀, v₀, rfl, h1⟩), rfl⟩
        | _ => rcases hsub with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
      obtain ⟨ℓ₀, h0, rfl⟩ := hsub_rev
      have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by
        subst h; apply hfresh; refine Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩))
        rcases h0 with rfl | ⟨_, _, rfl, hm0⟩ | ⟨_, _, rfl, hm0⟩
        · simp [AbsProjEntry.containsLoan]
        · simp [AbsProjEntry.containsLoan, os_hasLoanMutAt_val_containsLoan hm0]
        · simp [AbsProjEntry.containsLoan, os_hasLoanMutAt_val_containsLoan hm0]
      exact ⟨ℓ₀, Or.inr (Or.inr ⟨A, hA, e, he, h0⟩), rfl, hL_ren ℓ₀ hne₀⟩
  refine ⟨fun ℓ' e₁ e₂ len hact hU heq her hnb a₁ a₂ hlen hcast => ?_,
    fun ℓ_arr' e_arr len_arr hm_arr hU A' hA' => ?_,
    fun ℓ' e_arr len_arr n hm' hU => ?_,
    fun ℓ₁' ℓ₂' e₁ e₂ len₁ len₂ hm1 hm2 heqL => ?_⟩
  · let ⟨hact_m, ℓ_arr', e_arr, len_arr, hm_arr, heqL⟩ := hact
    obtain ⟨ℓ₀, hm₀, rfl, hsr0, hL0⟩ := hall_rev ℓ' hact_m
    obtain ⟨ℓ_arr₀, hm_arr₀, rfl, hL_arr⟩ := hmut_rev ℓ_arr' (.array e_arr len_arr) hm_arr
    rw [hsr0]; exact huns.1 ℓ₀ e₁ e₂ len ⟨hm₀, ℓ_arr₀, e_arr, len_arr, hm_arr₀, hL0.symm.trans (heqL.trans hL_arr)⟩ (hL0 ▸ hU) heq her hnb a₁ a₂ hlen hcast
  · obtain ⟨ℓ₀, hm₀, rfl, hL0⟩ := hmut_rev ℓ_arr' (.array e_arr len_arr) hm_arr
    simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
    refine ⟨fun ℓ' ty e_sl hm_e hsl => ?_, fun ℓ' v' τ e_sl hm_e hpt hsl => ?_⟩
    · simp only [RegionAbs.substLoan, List.mem_map] at hm_e; rcases hm_e with ⟨e, he, heq⟩
      cases e with
      | loanMut ℓ₁ ty₁ =>
        simp only [AbsProjEntry.substLoan, AbsProjEntry.loanMut.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        have hne₁ : ℓ₁ ≠ ℓ_new := fun h => by subst h; exact hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
        rw [hL_ren ℓ₁ hne₁, hL0]; exact (huns.2.1 ℓ₀ e_arr len_arr hm₀ (hL0 ▸ hU) A hA).1 ℓ₁ ty₁ e_sl he hsl
      | _ => simp [AbsProjEntry.substLoan] at heq
    · simp only [RegionAbs.substLoan, List.mem_map] at hm_e; rcases hm_e with ⟨e, he, heq⟩
      cases e with
      | borrowMut ℓ₁ v₁ =>
        simp only [AbsProjEntry.substLoan, AbsProjEntry.borrowMut.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        have hne₁ : ℓ₁ ≠ ℓ_new := fun h => by subst h; exact hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
        rw [os_absBorrowMutPointeeTy?_substLoan] at hpt
        rw [hL_ren ℓ₁ hne₁, hL0]; exact (huns.2.1 ℓ₀ e_arr len_arr hm₀ (hL0 ▸ hU) A hA).2 ℓ₁ v₁ τ e_sl he hpt hsl
      | _ => simp [AbsProjEntry.substLoan] at heq
  · obtain ⟨ℓ₀, hm₀, rfl, hL0⟩ := hmut_rev ℓ' (.array e_arr len_arr) hm'
    exact huns.2.2.1 ℓ₀ e_arr len_arr n hm₀ (hL0 ▸ hU)
  · obtain ⟨ℓ₀₁, hm01, rfl, hL01⟩ := hmut_rev ℓ₁' (.array e₁ len₁) hm1
    obtain ⟨ℓ₀₂, hm02, rfl, hL02⟩ := hmut_rev ℓ₂' (.array e₂ len₂) hm2
    exact huns.2.2.2 ℓ₀₁ ℓ₀₂ e₁ e₂ len₁ len₂ hm01 hm02 (hL01.symm.trans (heqL.trans hL02))

private theorem os_symBLeafCoherent_substLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {vals_symB : SymValEnv sc.ctx} {env_exec env' : SymExecEnv sc.ctx}
    {ℓ_new ℓ_old : LLBC.Loan}
    (hsbLeaf : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω Γ Γ_symB vals_symB env_exec)
    (hren_vals : env'.vals = env_exec.vals) :
    SymBLeafCoherent sc.env sc.ctx sc.bridge (Ω.substLoan ℓ_new ℓ_old)
      Γ (Γ_symB.substLoan ℓ_new ℓ_old) vals_symB env' := by
  have hall_sub : ∀ s ∈ (Ω.substLoan ℓ_new ℓ_old).allSyms, s ∈ Ω.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs ⊢
    rcases hs with ⟨x, v', hx, hc⟩ | ⟨u, v', hu, hc⟩ | ⟨A', hA', hAc⟩
    · simp only [SymState.substLoan_getLocal?, Option.map_eq_some_iff] at hx
      rcases hx with ⟨sl, hsl, heq⟩; cases sl with | dead _ => cases heq | live v =>
        simp only [LocalSlot.substLoan, LocalSlot.live.injEq] at heq; subst heq
        exact Or.inl ⟨x, v, hsl, by rwa [← osib_substLoan_containsSym_iff ℓ_new ℓ_old s]⟩
    · simp only [SymState.substLoan_getAnon?, Option.map_eq_some_iff] at hu
      rcases hu with ⟨v, hv, rfl⟩
      exact Or.inr (Or.inl ⟨u, v, hv, by rwa [← osib_substLoan_containsSym_iff ℓ_new ℓ_old s]⟩)
    · simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      simp only [RegionAbs.containsSym, RegionAbs.substLoan, List.mem_map, List.any_eq_true] at hAc
      rcases hAc with ⟨e', ⟨e, he, rfl⟩, hce⟩
      refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
      cases e with
      | borrowMut _ v | loanShr _ v => simpa [AbsProjEntry.substLoan, AbsProjEntry.containsSym, osib_substLoan_containsSym_iff] using hce
      | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => simpa [AbsProjEntry.substLoan, AbsProjEntry.containsSym] using hce
      | _ => simp [AbsProjEntry.substLoan, AbsProjEntry.containsSym] at hce
  refine ⟨fun s hs τ => by rw [hren_vals]; exact hsbLeaf.1 s (hall_sub s hs) τ,
    fun ℓ ty hst => by rw [SymState.substLoan_getStaticLoan?] at hst; rw [hren_vals]; exact hsbLeaf.2.1 ℓ ty hst,
    fun σ e' hc' hg' => ?_⟩
  have hc : Ω.containsSymB σ := by
    rcases hc' with ⟨x, v', hx, hs⟩ | ⟨u, v', hu, hs⟩ | ⟨A', hA', hAc⟩
    · simp only [SymState.substLoan_getLocal?, Option.map_eq_some_iff] at hx
      rcases hx with ⟨sl, hsl, heq⟩; cases sl with | dead _ => cases heq | live v =>
        simp only [LocalSlot.substLoan, LocalSlot.live.injEq] at heq; subst heq
        exact Or.inl ⟨x, v, hsl, by rwa [← osib_substLoan_containsSymB_iff ℓ_new ℓ_old σ]⟩
    · simp only [SymState.substLoan_getAnon?, Option.map_eq_some_iff] at hu
      rcases hu with ⟨v, hv, rfl⟩
      exact Or.inr (Or.inl ⟨u, v, hv, by rwa [← osib_substLoan_containsSymB_iff ℓ_new ℓ_old σ]⟩)
    · simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      simp only [RegionAbs.containsSymB, RegionAbs.substLoan, List.mem_map, List.any_eq_true] at hAc
      rcases hAc with ⟨e', ⟨e, he, rfl⟩, hce⟩
      refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
      cases e with
      | borrowMut _ v | loanShr _ v => simpa [AbsProjEntry.substLoan, AbsProjEntry.containsSymB, osib_substLoan_containsSymB_iff] using hce
      | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => simpa [AbsProjEntry.substLoan, AbsProjEntry.containsSymB] using hce
      | _ => simp [AbsProjEntry.substLoan, AbsProjEntry.containsSymB] at hce
  rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg'
  rcases hg' with ⟨e, hg, rfl⟩
  have h0 := hsbLeaf.2.2 σ e hc hg
  refine ⟨fun s τ₀ hs => h0.1 s τ₀ (os_substLoan_containsSymTy_rev ℓ_new ℓ_old s τ₀ e.valSym hs),
    fun s τ₀ hs => h0.2 s τ₀ (os_evac_inner_substLoan_ContainsPlainSymTy_rev ℓ_new ℓ_old s τ₀ e.inner hs)⟩

/-- Full-state `substLoan ℓ_new ℓ_old` preservation (`StateRelStepWithEnv.substLoan`) over
    Phase-2 `CharonStateInterpBody`, preserving 9-field `{extPin}`, raw-`Ω` `ExtRootLoanMapInj`,
    `InterpAbsShrDagEager`, 7-field `CharonWireCoherent`, `AnonMutPayloads`, `OwnAnonPolyVals`,
    `LocalShrSidecar`, `AbsShrSidecar`, `LoanPlaceBounds`, `DynStaticShrLoanReserve`, and
    `[P2-1]` `ectx'.edgeRes = ectx.edgeRes ∧ ectx'.consumers = ectx.consumers`, with `habs_upd`,
    `hno_res_new`, and `hfr_led` discharged internally. -/
theorem CharonStateInterpBody_substLoan_withExtPin_rel
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (ℓ_new ℓ_old : LLBC.Loan) (L' : LLBC.Loan → LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hnotStat : Ω.getStaticLoan? ℓ_old = none)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substLoan ℓ_new ℓ_old))
    (hL_new : L' ℓ_new = wit.L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = wit.L ℓ)
    (hnot_ext : ℓ_new ∉ sc.ext.mutLoans)
    (hptr_ne : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new)
    (hfr_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false)
    (hfr_in : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      e.inner.containsLoan ℓ_new = false)
    (hfr_led_sb : ∀ e ∈ wit.ledger.entries, ∀ σ entry, e.snap.containsSymB σ = true →
      wit.Γ_symB.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false)
    (hfr_locSide : ∀ s ∈ wit.localShrSide.entries, s.ℓ_root ≠ ℓ_new)
    (hfr_absSide : ∀ s ∈ wit.absShrSide.entries, s.ℓ_root ≠ ℓ_new ∧ s.snap.containsLoan ℓ_new = false ∧
      ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
        entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false)
    (hfr_sbf : ∀ σ e, wit.Γ_symB_free.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false)
    (hfr_bag : (∀ w ∈ wit.callShrBag.wands,
        (∀ p ∈ w.retLoans, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.retCollected, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_new)) ∧
      (∀ r ∈ wit.callShrBag.relays, r.ℓ_root ≠ ℓ_new))
    (hfr_srw : ∀ w, wit.slotResWit = some w → ∀ ℓ ty_mr pt, w.loanResKind ℓ ≠ .nestedShell ℓ_new ty_mr pt)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin :
      let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
      let F_abs' : AbsId → List AbsEntryFrac := fun aid => (wit.F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun aid => (wit.shrReqs aid).map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q)
      ∀ (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF),
        (∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan (ren ℓ)) = wit.slotRes (.loan ℓ)) →
        (∀ σ r, slotRes' (.proj σ r) = wit.slotRes (.proj σ r)) →
        ectx'.edgeRes = wit.ectx.edgeRes → ectx'.consumers = wit.ectx.consumers →
        extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin (Ω.substLoan ℓ_new ℓ_old) L' wit.S slotRes' wit.U wit.edges ectx' F_abs' shrReqs' wit.extShrRetired) :
    let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
    let env' := env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old
    let F_abs' : AbsId → List AbsEntryFrac := fun aid => (wit.F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
    let F_abs_free' : AbsId → List AbsEntryFrac := fun aid => (wit.F_abs_free aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (Ω.substLoan ℓ_new ℓ_old) env',
        ⌜wit'.L = L' ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB.substLoan ℓ_new ℓ_old ∧
          wit'.vals_symB = wit.vals_symB ∧ wit'.S = wit.S ∧ wit'.U = wit.U ∧
          wit'.loanTy? = wit.loanTy? ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.edges = wit.edges ∧ wit'.F_abs = F_abs' ∧ wit'.extShrRetired = wit.extShrRetired ∧
          wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
          wit'.extShrLoans = wit.extShrLoans ∧
          wit'.Γ_symB_free = wit.Γ_symB_free.substLoan ℓ_new ℓ_old ∧ wit'.F_abs_free = F_abs_free' ∧
          wit'.ectx.edgeRes = wit.ectx.edgeRes ∧ wit'.ectx.consumers = wit.ectx.consumers ∧
          ∃ sw_tot : LLBC.Loan → LLBC.Loan,
            Function.Injective sw_tot ∧
            (∀ ℓ, ℓ ≠ ℓ_new → wit'.slotRes (.loan (ren ℓ)) = wit.slotRes (.loan ℓ)) ∧
            (∀ σ r, wit'.slotRes (.proj σ r) = wit.slotRes (.proj σ r)) ∧
            (∀ o r, wit'.slotRes (.loanInner (sw_tot o) r) = wit.slotRes (.loanInner o r) ∧
              wit'.slotRes (.outerToPipe (sw_tot o) r) = wit.slotRes (.outerToPipe o r)) ∧
            (∀ x ∈ Ω.allLoans, sw_tot (env_exec.innerOrigin x) = env'.innerOrigin (ren x)) ∧
            (∀ id, wit'.ectx.innerIn id = (wit.ectx.innerIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
              wit'.ectx.innerOut id = (wit.ectx.innerOut id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
              wit'.ectx.outerPipeIn id = (wit.ectx.outerPipeIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
              wit'.ectx.outerPipeOut id = (wit.ectx.outerPipeOut id).map (fun (o, r, τ) => (sw_tot o, r, τ))) ∧
            (∀ w : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes,
              wit.slotResWit = some w →
              (∀ ℓ ty_mr pt, w.loanResKind ℓ ≠ .nestedShell ℓ_new ty_mr pt) →
              ∃ w' : CharonSlotResWit sc.env sc.ctx sc.bridge wit'.L γt wit'.slotRes,
                wit'.slotResWit = some w' ∧
                (∀ ℓ, ℓ ≠ ℓ_new → w'.loanOrig? (ren ℓ) = w.loanOrig? ℓ) ∧
                (∀ σ r, w'.placePin (.proj σ r) = w.placePin (.proj σ r) ∧
                  w'.wireOrig? (.proj σ r) = w.wireOrig? (.proj σ r) ∧
                  w'.wireOuterLoanOf (.proj σ r) = w.wireOuterLoanOf (.proj σ r)) ∧
                (∀ o r, w'.placePin (.loanInner (sw_tot o) r) = w.placePin (.loanInner o r) ∧
                  w'.wireOrig? (.loanInner (sw_tot o) r) = w.wireOrig? (.loanInner o r) ∧
                  w'.wireOuterLoanOf (.loanInner (sw_tot o) r) = w.wireOuterLoanOf (.loanInner o r)) ∧
                (∀ ℓ, ℓ ≠ ℓ_new → w'.loanResKind (ren ℓ) = (w.loanResKind ℓ).mapLoan ren))⌝ ∗
        CharonStateInterpBody sc γt γf fr (Ω.substLoan ℓ_new ℓ_old) env' wit' extPin := by
  intro ren env' F_abs'_spec F_abs_free'_spec
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBFree, hfAbsFree, hp6, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hfr_shr_res : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false := fun σ e hP hg =>
    let hl := hfr_sb σ e hP hg
    ⟨Bool.eq_false_iff.mpr (fun h => by have := SymVal.containsLoan_of_containsLoanShr h; rw [hl] at this; cases this),
     Bool.eq_false_iff.mpr (fun h => by have := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hl] at this; cases this)⟩
  have hfr_in_sr : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      e.inner.containsLoanShr ℓ_new = false ∧ e.inner.containsBorrowShrRes ℓ_new = false := fun σ e hP hg =>
    let hl := hfr_in σ e hP hg
    ⟨Bool.eq_false_iff.mpr (fun h => by have := SymBInnerSnap.containsLoan_of_containsLoanShr h; rw [hl] at this; cases this),
     Bool.eq_false_iff.mpr (fun h => by have := SymBInnerSnap.containsLoan_of_containsBorrowShrRes h; rw [hl] at this; cases this)⟩
  have hloc_fr : ∀ x s, Ω.getLocal? x = some s → s.containsLoan ℓ_new = false := fun x s hx => by
    cases s with | dead _ => rfl | live v => exact Bool.eq_false_iff.mpr fun hc => hfresh (Or.inl ⟨x, v, hx, hc⟩)
  have hloc_fr_sb : ∀ x v, Ω.getLocal? x = some (.live v) → ∀ σ e, v.containsSymB σ = true →
      wit.Γ_symB.get? σ = some e → e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false :=
    fun x v hx σ e hv hg =>
      ⟨hfr_sb σ e (Or.inl (Or.inl ⟨x, v, hx, hv⟩)) hg, hfr_in σ e (Or.inl (Or.inl ⟨x, v, hx, hv⟩)) hg⟩
  have han_fr : ∀ u v, Ω.getAnon? u = some v → v.containsLoan ℓ_new = false := fun u v hu =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
  have han_fr_sb : ∀ u v, Ω.getAnon? u = some v → ∀ σ e, v.containsSymB σ = true →
      wit.Γ_symB.get? σ = some e → e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false :=
    fun u v hu σ e hv hg =>
      ⟨hfr_sb σ e (Or.inl (Or.inr (Or.inl ⟨u, v, hu, hv⟩))) hg, hfr_in σ e (Or.inl (Or.inr (Or.inl ⟨u, v, hu, hv⟩))) hg⟩
  have ⟨hext_new, hext_old⟩ := os_extShrLoans_none_of_substLoan hwf wit.extShrLoansSub hfresh hwf'
  have hcoh_pre := SymEnvCoherence_substLoan hcoh ℓ_new ℓ_old
    hwf.partialWF.uniqueLoanDefs hfresh hL_new hL_ne hnotStat
    (fun σ e hΩ hg => ⟨hfr_shr_res σ e (Or.inl hΩ) hg, hfr_in_sr σ e (Or.inl hΩ) hg⟩) hext_new hext_old
  have hren_vals : (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old).vals = env_exec.vals := by
    dsimp only [SymExecEnv.renameLoanKey]; split; · rfl
    split; · rfl
    dsimp only [SymExecEnv.mintFreshLoan]; split <;> rfl
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      (Ω.substLoan ℓ_new ℓ_old) wit.Γ (wit.Γ_symB.substLoan ℓ_new ℓ_old) wit.S L'
      (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old) wit.vals_symB wit.extShrLoans :=
    { staticSigValid := hcoh_pre.staticSigValid, staticLoansWf := hcoh_pre.staticLoansWf
      symCoherent := fun σ τ' hc => by simpa only [hren_vals] using hcoh_pre.symCoherent σ τ' hc
      symBCoherent := fun σ τ' hc => by simpa only [hren_vals] using hcoh_pre.symBCoherent σ τ' hc
      symBPlainSymCoherent := hcoh_pre.symBPlainSymCoherent
      symBInnerCoherent := hcoh_pre.symBInnerCoherent
      pinCoherent := fun ℓ_r sn H a w u hr hp => by simpa only [hren_vals] using hcoh_pre.pinCoherent ℓ_r sn H a w u hr hp
      sglobCoherent := hcoh_pre.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
        simpa only [hren_vals] using hcoh_pre.shrLoanSnapEval ℓ ty_b τ hc heq hcar
      resLoanSnapEval := fun ℓ ty_b τ hc heq hcar => by
        simpa only [hren_vals] using hcoh_pre.resLoanSnapEval ℓ ty_b τ hc heq hcar }
  have hinj' : ExtRootLoanMapInj sc.ext (Ω.substLoan ℓ_new ℓ_old) sc.sglob L' :=
    os_extRootLoanMapInj_substLoan hinj ℓ_new ℓ_old hfresh hnotStat hL_new hL_ne hnot_ext
  obtain ⟨ledger', hsn_led, hLed, hled_entries⟩ := os_localLedger_substLoan_full wit.ledger ℓ_new ℓ_old hfresh
    hL_new hL_ne hfr_shr_res hfr_in_sr hfr_led_sb
  have hcv_eq : ∀ ℓ ty,
      ((Ω.substLoan ℓ_new ℓ_old).crateStaticView sc.sglobSig).getStaticLoan? ℓ = some ty ↔
      (Ω.crateStaticView sc.sglobSig).getStaticLoan? ℓ = some ty := fun ℓ ty => by
    simp only [crateStaticView_getStaticLoan?_eq_some_iff, SymState.substLoan_getStaticLoan?]
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S L' γt
      ((Ω.substLoan ℓ_new ℓ_old).crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries
      nodupLoans := wit.statRes.nodupLoans
      staticL := fun x hx => by
        have hne : x.1.1 ≠ ℓ_new := fun heq => by
          have hv := ((crateStaticView_getStaticLoan?_eq_some_iff sc.sglobSig Ω x.1.1 x.1.2).mp (wit.statRes.inView x hx)).1
          exact hfresh (heq ▸ Or.inr (Or.inr (Or.inl (by simp [hv]))))
        exact (hL_ne x.1.1 hne).trans (wit.statRes.staticL x hx)
      inView := fun x hx => (hcv_eq x.1.1 x.1.2).mpr (wit.statRes.inView x hx)
      covers := fun ℓ symTy hs => wit.statRes.covers ℓ symTy ((hcv_eq ℓ symTy).mp hs) }
  have hos_bigSepL_filter : ∀ {α : Type _} (p : α → Bool) (Φ : α → IProp GF) (xs : List α),
      ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs.filter p, Φ x) := by
    intro α p Φ xs; induction xs with
    | nil => exact .rfl
    | cons x xs ih =>
      rw [List.filter_cons]; iintro H
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hx, Hxs⟩
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte]; iapply ih; iexact Hxs
      · simp only [↓reduceIte]; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Hx]; · iexact Hx
        · iapply ih; iexact Hxs
  let dynFiltered : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig wit.S wit.L γt env_exec.vals
      (Ω.substLoan ℓ_new ℓ_old) :=
    { entries := wit.dynStatRes.entries.filter (fun x => x.1.1 != ℓ_new)
      nodupLoans := wit.dynStatRes.nodupLoans.sublist (List.filter_sublist.map _)
      covers := fun ℓ symTy hst hng => by
        rw [SymState.substLoan_getStaticLoan?] at hst
        have hne_n : ℓ ≠ ℓ_new := fun heq => hfresh (heq ▸ Or.inr (Or.inr (Or.inl (by simp [hst]))))
        obtain ⟨x, hx, hxp⟩ := wit.dynStatRes.covers ℓ symTy hst hng
        exact ⟨x, List.mem_filter.mpr ⟨hx, bne_iff_ne.mpr (by rw [hxp]; exact hne_n)⟩, hxp⟩
      statUniq := wit.dynStatRes.statUniq }
  obtain ⟨dynStatRes', hDyn_f⟩ := dynFiltered.transport_congr
    (L₂ := L') (vals₂ := env'.vals) (Ω₂ := Ω.substLoan ℓ_new ℓ_old)
    (fun _ _ h _ => h)
    (fun p _ hm => hL_ne p.1 (bne_iff_ne.mp (List.mem_filter.mp hm).2))
    (fun p e hm => by
      have hne_n : p.1 ≠ ℓ_new := bne_iff_ne.mp (List.mem_filter.mp hm).2
      rw [hL_ne p.1 hne_n]; exact e.hpin)
    (fun _ e _ => by dsimp only [env']; rw [hren_vals]; exact e.hstat)
    (by dsimp only [env']; rw [hren_vals]; exact wit.dynStatRes.statUniq)
  have hDyn : wit.dynStatRes.inv ⊢@{IProp GF} dynStatRes'.inv :=
    (hos_bigSepL_filter (fun x => x.1.1 != ℓ_new) (fun x => x.2.resTok) wit.dynStatRes.entries).trans hDyn_f
  have hdag_step :
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF) (sw_tot : LLBC.Loan → LLBC.Loan)
        (slotResWit' : Option (CharonSlotResWit sc.env sc.ctx sc.bridge L' γt slotRes')),
        ⌜Function.Injective sw_tot ∧
         (∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan (ren ℓ)) = wit.slotRes (.loan ℓ)) ∧
         (∀ σ r, slotRes' (.proj σ r) = wit.slotRes (.proj σ r)) ∧
         (∀ o r, slotRes' (.loanInner (sw_tot o) r) = wit.slotRes (.loanInner o r) ∧
           slotRes' (.outerToPipe (sw_tot o) r) = wit.slotRes (.outerToPipe o r)) ∧
         (∀ x ∈ Ω.allLoans, sw_tot (env_exec.innerOrigin x) = env'.innerOrigin (ren x)) ∧
         (∀ id, ectx'.innerIn id = (wit.ectx.innerIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
           ectx'.innerOut id = (wit.ectx.innerOut id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
           ectx'.outerPipeIn id = (wit.ectx.outerPipeIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
           ectx'.outerPipeOut id = (wit.ectx.outerPipeOut id).map (fun (o, r, τ) => (sw_tot o, r, τ))) ∧
         ectx'.edgeRes = wit.ectx.edgeRes ∧ ectx'.consumers = wit.ectx.consumers ∧
         (∀ w : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes,
           wit.slotResWit = some w →
           (∀ ℓ ty_mr pt, w.loanResKind ℓ ≠ .nestedShell ℓ_new ty_mr pt) →
           ∃ w' : CharonSlotResWit sc.env sc.ctx sc.bridge L' γt slotRes',
             slotResWit' = some w' ∧
             (∀ ℓ, ℓ ≠ ℓ_new → w'.loanOrig? (ren ℓ) = w.loanOrig? ℓ) ∧
             (∀ σ r, w'.placePin (.proj σ r) = w.placePin (.proj σ r) ∧
               w'.wireOrig? (.proj σ r) = w.wireOrig? (.proj σ r) ∧
               w'.wireOuterLoanOf (.proj σ r) = w.wireOuterLoanOf (.proj σ r)) ∧
             (∀ o r, w'.placePin (.loanInner (sw_tot o) r) = w.placePin (.loanInner o r) ∧
               w'.wireOrig? (.loanInner (sw_tot o) r) = w.wireOrig? (.loanInner o r) ∧
               w'.wireOuterLoanOf (.loanInner (sw_tot o) r) = w.wireOuterLoanOf (.loanInner o r)) ∧
             (∀ ℓ, ℓ ≠ ℓ_new → w'.loanResKind (ren ℓ) = (w.loanResKind ℓ).mapLoan ren))⌝ ∗
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L' wit.Γ wit.Γ_symB wit.S γt
          slotRes' wit.U ectx' wit.edges wit.F_abs (Ω.substLoan ℓ_new ℓ_old) env' := by
    classical
    by_cases h_wit : ∃ (w : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes),
        wit.slotResWit = some w ∧ (∀ ℓ ty_mr pt, w.loanResKind ℓ ≠ .nestedShell ℓ_new ty_mr pt)
    · rcases h_wit with ⟨w, hw_eq, hno_sh⟩
      refine (InterpAbsDag_renameLoanKey_wit w Ω.allLoans ℓ_new ℓ_old hfresh hL_new hL_ne hnotStat hno_sh).trans ?_
      iintro ⟨%slotRes', %ectx', %sw_tot, %⟨hinj_sw, hsr_loan, hsr_proj, hsr_wire, hio_sw, hect_eq, ⟨w', hw'_post⟩, hedge_eq, hcons_eq⟩, Hdag'⟩
      iexists slotRes', ectx', sw_tot, some w'
      isplitr
      · ipureintro
        refine ⟨hinj_sw, hsr_loan, hsr_proj, hsr_wire, hio_sw, hect_eq, hedge_eq, hcons_eq, fun w₀ hw₀ _ => ?_⟩
        cases hw_eq.symm.trans hw₀; exact ⟨w', rfl, hw'_post⟩
      · iexact Hdag'
    · refine (InterpAbsDag_renameLoanKey Ω.allLoans ℓ_new ℓ_old hfresh hL_new hL_ne hnotStat).trans ?_
      iintro ⟨%slotRes', %ectx', %sw_tot, %⟨hinj_sw, hsr_loan, hsr_proj, _, hsr_wire, hio_sw, hect_eq, hedge_eq, hcons_eq⟩, Hdag'⟩
      iexists slotRes', ectx', sw_tot, none
      isplitr
      · ipureintro
        exact ⟨hinj_sw, fun ℓ hne => hsr_loan ℓ (Or.inl hne), hsr_proj, hsr_wire, hio_sw, hect_eq,
          hedge_eq, hcons_eq, fun w₀ hw₀ hno₀ => False.elim (h_wit ⟨w₀, hw₀, hno₀⟩)⟩
      · iexact Hdag'
  icases hdag_step $$ Hdag with
    ⟨%slotRes', %ectx', %sw_tot, %slotResWit', %⟨hinj_sw, hsr_loan, hsr_proj, hsr_wire, hio_sw, hect_eq, hedge_eq, hcons_eq, hsrw_pres⟩, Hdag'⟩
  irevert Hdag'; unfold InterpAbsDag; iintro ⟨%⟨hwc', hwe', hEnv', hcoh_d', hmut_d', hsr_d', hfr_d', hio_d', hwu_d', hru_d'⟩, HdagL'⟩
  have Hdag0' : ([∗list] A ∈ (Ω.substLoan ℓ_new ℓ_old).abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs L' wit.Γ wit.Γ_symB wit.S γt
        slotRes' wit.U ectx' (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old) wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L' wit.Γ wit.Γ_symB wit.S γt slotRes' wit.U ectx' wit.edges
        wit.F_abs (Ω.substLoan ℓ_new ℓ_old) (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old) := by
    iintro Hl; unfold InterpAbsDag; isplitr
    · ipureintro; exact ⟨hwc', hwe', hEnv', hcoh_d', hmut_d', hsr_d', hfr_d', hio_d', hwu_d', hru_d'⟩
    · iexact Hl
  ihave Hdag0'' := Hdag0' $$ HdagL'
  let F_loc' : LocalId → BorShrFracMap := fun y => (wit.F_loc y).renameLoan ℓ_new ℓ_old
  let F_anon' : LLBC.Unnamed → BorShrFracMap := fun u => (wit.F_anon u).renameLoan ℓ_new ℓ_old
  let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun aid => (wit.shrReqs aid).map fun p => (if p.1 == ℓ_old then ℓ_new else p.1, p.2)
  ihave Hdag_ctx := InterpAbsDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB (wit.Γ_symB.substLoan ℓ_new ℓ_old) wit.S wit.S
    (fun _ _ => rfl) hsr_d' $$ Hdag0''
  ihave Hdag_fin := InterpAbsDag_congr_F_len (F_abs₁ := wit.F_abs) (F_abs₂ := F_abs'_spec)
    (fun _ _ => (List.length_map _).symm) $$ Hdag_ctx
  have hshr_mem : InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω ⊢@{IProp GF}
      ⌜∀ A ∈ Ω.abs, ∀ p ∈ wit.shrReqs A.id, ∃ snap, .loanShr p.1 snap ∈ A.entries⌝ ∗
      InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω := by
    unfold InterpAbsShrDagEager; iintro ⟨%⟨h1, h2, h3⟩, Hl⟩; isplitr; · ipureintro; exact h2
    isplitr; · ipureintro; exact ⟨h1, h2, h3⟩
    iexact Hl
  icases hshr_mem $$ HshrDag with ⟨%hshr_cov, HshrDag⟩
  have hfr_sbf_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      wit.Γ_symB_free.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false :=
    fun _ _ _ _ σ entry _ hg => hfr_sbf σ entry hg
  ihave HshrDag' := os_interpAbsShrDagEager_substLoan ℓ_new ℓ_old hfresh hL_new hL_ne hfr_sbf_abs $$ HshrDag
  obtain ⟨bag', hBagTrans, hbag'_ret, hbag'_park, hbag_sb, hbag_fa, hbag_sub, hbag_canc, hbag_addr, hbag_rel⟩ :=
    os_callShrWandsBag_substLoan_addr wit.callShrBag ℓ_new ℓ_old hL_new hL_ne hfr_bag
      wit.callShrBagRetPinned wit.callShrBagParkedPinned
  have hsub_pin' : ∀ s' ∈ bag'.subpins,
      (∀ ℓ', s'.e_half.valSym.containsBorrowShrRes ℓ' = true → (wit.S.get? (L' ℓ')).isSome = true) ∧
      (∀ ℓ', (s'.e_half.inner.containsLoanShr ℓ' = true ∨ s'.e_half.inner.containsBorrowShrRes ℓ' = true) →
        (wit.S.get? (L' ℓ')).isSome = true) := by
    intro s' hs'
    obtain ⟨s, hs, he_half⟩ := hbag_sub s' hs'
    have hg := (hsymBFree.2.2 s.σ).2 s hs rfl
    have hfg := hfr_sbf s.σ s.e_half hg.2
    have hpin_s := wit.callShrSubpinsPinned s hs
    refine ⟨fun ℓ' hb => ?_, fun ℓ' hlr => ?_⟩
    · rw [he_half] at hb; dsimp only [SymBValEntry.substLoan] at hb
      obtain ⟨ℓ₀, h0, rfl⟩ := os_evac_substLoan_containsBorrowShrRes_rev ℓ_new ℓ_old ℓ' s.e_half.valSym hb
      have hne₀ : ℓ₀ ≠ ℓ_new := fun heq => by
        subst heq; have hc0 := SymVal.containsLoan_of_containsBorrowShrRes h0; rw [hfg.1] at hc0; cases hc0
      rw [osib_substLoan_loan_eq hL_new hL_ne hne₀]; exact hpin_s.1 ℓ₀ h0
    · rw [he_half] at hlr; dsimp only [SymBValEntry.substLoan] at hlr
      rcases hlr with h | h
      · rw [os_evac_inner_containsLoanShr_false] at h; cases h
      · obtain ⟨ℓ₀, h0', rfl⟩ := os_evac_inner_substLoan_containsBorrowShrRes_rev ℓ_new ℓ_old ℓ' s.e_half.inner h
        have hne₀ : ℓ₀ ≠ ℓ_new := fun heq => by
          subst heq; have hc0 := SymBInnerSnap.containsLoan_of_containsBorrowShrRes h0'
          rw [hfg.2] at hc0; cases hc0
        rw [osib_substLoan_loan_eq hL_new hL_ne hne₀]; exact hpin_s.2 ℓ₀ (Or.inr h0')
  have hfr_abs_e : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsLoan ℓ_new = false := fun A hA e he =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
  have hshr_ne : ∀ A ∈ Ω.abs, ∀ p ∈ wit.shrReqs A.id, p.1 ≠ ℓ_new := fun A hA p hp heq => by
    obtain ⟨sn, hsn⟩ := hshr_cov A hA p hp
    have := hfr_abs_e A hA _ hsn; simp [AbsProjEntry.containsLoan, heq] at this
  obtain ⟨absLedger', hAbsLed, habs_entries⟩ := AbsShrLoanLedger_substLoan_full wit.absLedger ℓ_new ℓ_old hfresh
    hL_new hL_ne hfr_shr_res hfr_in_sr hshr_ne fun e _ => by
      have hne_root : e.ℓ_root ≠ ℓ_new := fun h0 => by
        subst h0; obtain ⟨A, hA, _, sn, hs⟩ := e.hosted
        have := hfr_abs_e A hA (.loanShr e.ℓ_root sn) hs; simp [AbsProjEntry.containsLoan] at this
      exact hbag_canc e.ℓ_root hne_root
  let inv_sw : LLBC.Loan → LLBC.Loan :=
    open Classical in fun o => if h : ∃ o₀, sw_tot o₀ = o then Classical.choose h else 0
  let placePin' : BackSlotKey → List MrPlace := fun k => match k with
    | .loanInner o r => wit.placePin (.loanInner (inv_sw o) r)
    | _ => wit.placePin k
  have hpin_eq : ∀ o r, placePin' (.loanInner (sw_tot o) r) = wit.placePin (.loanInner o r) := fun o r => by
    dsimp only [placePin', inv_sw]
    split
    · rename_i hex; exact congrArg (fun x => wit.placePin (.loanInner x r)) (hinj_sw (Classical.choose_spec hex))
    · rename_i hne; exact False.elim (hne ⟨o, rfl⟩)
  let localShrSide' := wit.localShrSide.retargetRoot ℓ_new ℓ_old hfr_locSide
  let L₀_tr : ∀ s ∈ wit.absShrSide.entries, LLBC.Loan → LLBC.Loan := fun s _ ℓ =>
    if ℓ == ℓ_new then s.L₀ ℓ_old else s.L₀ ℓ
  let absShrSide' := wit.absShrSide.retargetRoot ℓ_new ℓ_old L₀_tr (fun _ _ => by simp [L₀_tr])
    (fun _ _ ℓ hne => by simp [L₀_tr, hne])
    (fun s hs => (hfr_absSide s hs).1)
    (fun s hs => (hfr_absSide s hs).2.1)
    (fun s hs => (hfr_absSide s hs).2.2)
  let ectx_fin : EdgeResCtx sc.ctx GF :=
    { ectx' with
      spWireActiveAids := wit.ectx.spWireActiveAids
      spWireCellInv := fun o r => wit.ectx.spWireCellInv (inv_sw o) r }
  have hinv_sw : ∀ o, inv_sw (sw_tot o) = o := fun o => by
    dsimp only [inv_sw]; split
    · rename_i hex; exact hinj_sw (Classical.choose_spec hex)
    · rename_i hne; exact False.elim (hne ⟨o, rfl⟩)
  let wit' : CharonStateWit sc γt (Ω.substLoan ℓ_new ℓ_old) env' :=
    { L := L', Γ := wit.Γ, Γ_symB := wit.Γ_symB.substLoan ℓ_new ℓ_old, vals_symB := wit.vals_symB
      S := wit.S, anonTy? := wit.anonTy?, anonApp? := wit.anonApp?
      F_loc := F_loc', F_anon := F_anon', F_abs := F_abs'_spec
      complSyms := wit.complSyms, llbcLoc := wit.llbcLoc, llbcAnon := wit.llbcAnon
      slotRes := slotRes', U := wit.U, ectx := ectx_fin, edges := wit.edges
      shrReqs := shrReqs', shrReqsNil := fun aid => by dsimp only [shrReqs']; rw [wit.shrReqsNil aid]; rfl
      loanTy? := wit.loanTy?, ledger := ledger'
      absLedger := absLedger', statRes := statRes', dynStatRes := dynStatRes'
      extShrRetired := wit.extShrRetired, localShrSide := localShrSide', absShrSide := absShrSide'
      placePin := placePin', slotResWit := slotResWit'
      Γ_symB_free := wit.Γ_symB_free.substLoan ℓ_new ℓ_old
      F_abs_free := F_abs_free'_spec
      callShrBag := bag'
      callShrBagRetPinned := hbag'_ret
      callShrBagParkedPinned := hbag'_park
      callShrSubpinsPinned := hsub_pin'
      extShrLoans := wit.extShrLoans
      extShrLoansSub := wit.extShrLoansSub
      opaqueSymBBag := wit.opaqueSymBBag }
  have hwire' : CharonWireCoherent (Ω.substLoan ℓ_new ℓ_old) env'.innerOrigin ectx_fin :=
    os_wireCoherent_substLoan hwire hinj_sw hio_sw hect_eq
  have hpin_all' : AllShrRefLoansPinned (Ω.substLoan ℓ_new ℓ_old) (wit.Γ_symB.substLoan ℓ_new ℓ_old)
      wit.S L' (ledger'.entries.map (·.snap)) wit.complSyms :=
    os_allShrRefLoansPinned_substLoan hpin_all hfresh hL_new hL_ne hfr_shr_res hfr_in_sr hfr_abs_e
      (by rw [hsn_led, List.map_map]; rfl)
      fun _ hsn => by
        rcases List.mem_map.mp hsn with ⟨e_led, _, rfl⟩
        obtain ⟨_, hr⟩ := e_led.hosted
        have hfr := osib_hole_read?_fresh hfresh hr
        simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr; exact hfr.2
  have huns' : UnsizeReadyInv sc.ctx slotRes' L' wit.U (Ω.substLoan ℓ_new ℓ_old) :=
    os_unsizeReadyInv_substLoan huns hfresh hnotStat hL_new hL_ne hsr_loan
  have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge (Ω.substLoan ℓ_new ℓ_old)
      wit.Γ (wit.Γ_symB.substLoan ℓ_new ℓ_old) wit.vals_symB env' :=
    os_symBLeafCoherent_substLoan sc hsbLeaf hren_vals
  have hqret' : ∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true := fun e' he' => by
    obtain ⟨e, he, _, _, _, _, _, _, _, _, hq, _⟩ := hled_entries e' he'
    exact hq ▸ hqret e he
  have hlocSide' : localShrSide'.Covers ledger' (some bag'.addrPins) := by
    rw [hbag_addr]
    exact LocalShrSidecar.Covers.retargetRoot hlocSide ℓ_new ℓ_old hfr_locSide fun e' he' => by
      obtain ⟨e, he, h1, h2, h3, h4, _, h5, h6, h7, _, h8⟩ := hled_entries e' he'
      exact ⟨e, he, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have habsSide' : absShrSide'.Covers (absLedger'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some bag'.addrPins) := by
    rw [hbag_addr]
    refine AbsShrSidecar.Covers.retargetRoot habsSide ℓ_new ℓ_old L₀_tr
      (fun _ _ => by simp [L₀_tr]) (fun _ _ ℓ hne => by simp [L₀_tr, hne])
      (fun s hs => (hfr_absSide s hs).1) (fun s hs => (hfr_absSide s hs).2.1) (fun s hs => (hfr_absSide s hs).2.2)
      fun p' hp' => ?_
    simp only [List.mem_map] at hp'; rcases hp' with ⟨e', he', rfl⟩
    obtain ⟨e, he, h1, h2, h3, h4⟩ := habs_entries e' he'
    exact ⟨(e.aid, e.ℓ_root, e.ℓ_phys, e.pin), List.mem_map_of_mem he, h1, h2, h3, h4⟩
  have hextPin' : extPin (Ω.substLoan ℓ_new ℓ_old) L' wit.S slotRes' wit.U wit.edges ectx_fin F_abs'_spec shrReqs' wit.extShrRetired := by
    have h0 := hExtPin slotRes' ectx_fin hsr_loan hsr_proj hedge_eq hcons_eq hextPin
    have hsr_eq : (fun aid => (wit.shrReqs aid).map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q)) = shrReqs' :=
      funext fun _ => List.map_congr_left fun ⟨_, _⟩ _ => rfl
    simpa only [hsr_eq] using h0
  have hp6' : CharonPass6Coh sc γt (Ω.substLoan ℓ_new ℓ_old) env' wit' :=
    { slotResWitSome := by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hp6.slotResWitSome
        obtain ⟨w', hsw', _⟩ := hsrw_pres w hw (hfr_srw w hw)
        simp [wit', hsw']
      ledgerPolyCompat := fun e' he' => by
        obtain ⟨e, he, _, _, _, hτ, hpty, _⟩ := hled_entries e' he'
        rw [hτ, hpty]; exact hp6.ledgerPolyCompat e he
      absShrAligned := fun A' hA' ℓ' snap' hsn' s' hs' hsr' => by
        simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
        simp only [RegionAbs.substLoan, List.mem_map] at hsn'; rcases hsn' with ⟨e_a, he_a, heq_a⟩
        cases e_a <;> simp only [AbsProjEntry.substLoan] at heq_a <;> try contradiction
        rename_i ℓ₀ snap₀; obtain ⟨rfl, rfl⟩ := AbsProjEntry.loanShr.inj heq_a
        have hfr_e0 := hfr_abs_e A hA (.loanShr ℓ₀ snap₀) he_a
        simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr_e0
        dsimp only [wit', absShrSide', AbsShrSidecar.retargetRoot] at hs'
        rw [List.mem_map] at hs'; rcases hs' with ⟨⟨s₀, hs₀⟩, _, rfl⟩
        dsimp only [AbsShrSidecarEntry.substLoan] at hsr' ⊢
        have hs₀_ne : s₀.ℓ_root ≠ ℓ_new := (hfr_absSide s₀ hs₀).1
        have hroot_eq : s₀.ℓ_root = ℓ₀ := by
          by_cases c1 : s₀.ℓ_root = ℓ_old <;> by_cases c2 : ℓ₀ = ℓ_old
          · exact c1.trans c2.symm
          · simp [c1, c2] at hsr'; exact absurd hsr' hfr_e0.1
          · simp [c1, c2] at hsr'; exact absurd hsr'.symm hs₀_ne
          · simpa [c1, c2] using hsr'
        obtain ⟨h1, hno_sb, htop⟩ := hp6.absShrAligned A hA ℓ₀ snap₀ he_a s₀ hs₀ hroot_eq
        have hvp := os_substLoan_preserves_val_props ℓ_new ℓ_old snap₀
        refine ⟨congrArg (SymVal.substLoan ℓ_new ℓ_old) h1, ovsSubstLoanHasNoSymB ℓ_new ℓ_old snap₀ hno_sb, fun ht => ?_⟩
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := htop ht
        refine ⟨ovsSubstLoanHasLoans ℓ_new ℓ_old snap₀ c1, hvp.2.1.trans c2, fun hown => hvp.2.2.1.trans (c3 hown),
          fun ℓ₁ hl₁ => ?_, fun σ hσ => c5 σ ((osib_substLoan_containsSym_iff ℓ_new ℓ_old σ snap₀).mp hσ),
          fun σ hσ => ?_, fun ℓ₁ hlr₁ => ?_⟩
        · obtain ⟨ℓ₂, hl₂, rfl⟩ := os_val_substLoan_containsLoan_rev ℓ_new ℓ_old ℓ₁ snap₀ hl₁
          have hne₂ : ℓ₂ ≠ ℓ_new := fun h => by subst h; rw [hfr_e0.2] at hl₂; cases hl₂
          dsimp only [wit', L₀_tr]
          by_cases ho₂ : ℓ₂ = ℓ_old
          · subst ho₂; simp [hL_new, c4 _ hl₂]
          · simp only [beq_false_of_ne ho₂, beq_false_of_ne hne₂, Bool.false_eq_true, ↓reduceIte]
            exact (hL_ne ℓ₂ hne₂).trans (c4 ℓ₂ hl₂)
        · exfalso
          have hno' := ovsSubstLoanHasNoSymB ℓ_new ℓ_old snap₀ hno_sb
          have hcs : ∀ v : SymVal, v.hasNoSymB = true → v.containsSymB σ = false := by
            intro v; induction v using SymVal.ind with
            | symB _ _ => intro h; simp [SymVal.hasNoSymB] at h
            | borrowMut _ _ ih | loanShr _ _ ih | box _ ih => intro h; exact ih (by simpa [SymVal.hasNoSymB] using h)
            | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
              intro h; rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
              rw [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _
              exact Bool.not_eq_true _ ▸ ih f hf (by cases hb : f.hasNoSymB with | true => rfl | false => exfalso; exact h ⟨f, hf⟩ (List.mem_attach _ _) (by simp [hb]))
            | _ => intro _; simp [SymVal.containsSymB]
          rw [hcs _ hno'] at hσ; cases hσ
        · have hl₁ := hlr₁.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
          obtain ⟨ℓ₂, hl₂, rfl⟩ := os_val_substLoan_containsLoan_rev ℓ_new ℓ_old ℓ₁ snap₀ hl₁
          have hne₂ : ℓ₂ ≠ ℓ_new := fun h => by subst h; rw [hfr_e0.2] at hl₂; cases hl₂
          have hlr₂ : snap₀.containsLoanShr ℓ₂ = true ∨ snap₀.containsBorrowShrRes ℓ₂ = true := by
            rcases hlr₁ with hs₁ | hb₁
            · obtain ⟨ℓ₃, hs₃, heq₃⟩ := osib_substLoan_containsLoanShr_rev ℓ_new ℓ_old _ snap₀ hs₁
              have hne₃ : ℓ₃ ≠ ℓ_new := fun h => by subst h; have := SymVal.containsLoan_of_containsLoanShr hs₃; rw [hfr_e0.2] at this; cases this
              have h32 : ℓ₃ = ℓ₂ := by
                by_cases a : ℓ₃ = ℓ_old <;> by_cases b : ℓ₂ = ℓ_old
                · exact a.trans b.symm
                · simp [a, b] at heq₃; exact absurd heq₃.symm hne₂
                · simp [a, b] at heq₃; exact absurd heq₃ hne₃
                · simpa [a, b] using heq₃.symm
              exact Or.inl (h32 ▸ hs₃)
            · obtain ⟨ℓ₃, hb₃, heq₃⟩ := os_evac_substLoan_containsBorrowShrRes_rev ℓ_new ℓ_old _ snap₀ hb₁
              have hne₃ : ℓ₃ ≠ ℓ_new := fun h => by subst h; have := SymVal.containsLoan_of_containsBorrowShrRes hb₃; rw [hfr_e0.2] at this; cases this
              have h32 : ℓ₃ = ℓ₂ := by
                by_cases a : ℓ₃ = ℓ_old <;> by_cases b : ℓ₂ = ℓ_old
                · exact a.trans b.symm
                · simp [a, b] at heq₃; exact absurd heq₃.symm hne₂
                · simp [a, b] at heq₃; exact absurd heq₃ hne₃
                · simpa [a, b] using heq₃.symm
              exact Or.inr (h32 ▸ hb₃)
          dsimp only [wit', L₀_tr]
          by_cases ho₂ : ℓ₂ = ℓ_old
          · subst ho₂; simp only [beq_self_eq_true, ↓reduceIte]; rw [hL_new]; exact c7 _ hlr₂
          · simp only [beq_false_of_ne ho₂, beq_false_of_ne hne₂, Bool.false_eq_true, ↓reduceIte]
            rw [hL_ne ℓ₂ hne₂]; exact c7 ℓ₂ hlr₂
      endableFlatMut := fun A' hA' hcan' ℓ' v' ty hm' hpt' hnb hne => by
        simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
        dsimp only [RegionAbs.substLoan] at hcan' hm'
        rw [List.mem_map] at hm'; rcases hm' with ⟨e_a, he_a, heq_a⟩
        cases e_a <;> simp only [AbsProjEntry.substLoan] at heq_a <;> try contradiction
        rename_i ℓ₀ v₀; obtain ⟨rfl, rfl⟩ := AbsProjEntry.borrowMut.inj heq_a
        rw [(os_substLoan_preserves_val_props ℓ_new ℓ_old v₀).2.2.2] at hpt'
        exact hp6.endableFlatMut A hA hcan' ℓ₀ v₀ ty he_a hpt' hnb hne
      opaqueBagCoh := ⟨hp6.opaqueBagCoh.1, fun e he => by
        obtain ⟨hid, ⟨h₀, hr₀⟩, hall₀⟩ := hp6.opaqueBagCoh.2 e he
        refine ⟨hid, ⟨osib_holeSubstLoan ℓ_new ℓ_old h₀,
            by simpa [SymVal.substLoan] using osib_hole_read?_substLoan Ω ℓ_new ℓ_old h₀ _ hr₀⟩,
          fun h' τ' hr' => ?_⟩
        obtain ⟨h₁, w₁, hr₁, rfl, hw₁⟩ := osib_hole_read?_substLoan_rev hr'
        cases w₁ <;> simp only [SymVal.substLoan] at hw₁ <;> try contradiction
        obtain ⟨rfl, rfl⟩ := SymVal.symB.inj hw₁.symm
        obtain ⟨hτ, hllbc⟩ := hall₀ h₁ τ' hr₁
        exact ⟨hτ, (os_holeLLBCVal?_substLoan wit.llbcLoc wit.llbcAnon ℓ_new ℓ_old h₁).trans hllbc⟩⟩ }
  iexists wit'
  isplitr
  · ipureintro; refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, hedge_eq, hcons_eq, sw_tot, hinj_sw, hsr_loan, hsr_proj, hsr_wire, hio_sw, hect_eq, hsrw_pres⟩
  isplitr; · ipureintro; exact hwf'
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns', hsbLeaf', hqret', hlocSide', habsSide',
    hbag_sb wit.Γ_symB wit.Γ_symB_free hsymBFree, hbag_fa Ω wit.F_abs wit.F_abs_free hfresh hfAbsFree,
    hp6', hextPin'⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]
  · dsimp only [wit']
    iapply (OwnLocalSlots_substLoan sc.env wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
      sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ℓ_new ℓ_old hL_new hL_ne hptr_ne hloc_fr hloc_fr_sb).mpr
    iexact Hloc
  isplitl [Han]
  · dsimp only [wit']
    iapply (OwnAnonSlots_substLoan sc.env wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon
      wit.llbcAnon Ω ℓ_new ℓ_old hL_new hL_ne han_fr han_fr_sb).mpr
    iexact Han
  isplitl [Hpoly]
  · dsimp only [wit']
    iapply (OwnAnonPolyVals_substLoan sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ℓ_new ℓ_old).mpr
    iexact Hpoly
  isplitl [HanonMut]
  · dsimp only [wit']
    iapply (AnonMutPayloads_substLoan sc.env sc.ctx sc.bridge γt wit.U sc.opaqueAdts sc.sglobSig
      wit.anonTy? ℓ_new ℓ_old sw_tot hwf.partialWF.uniqueLoanDefs hfresh hcoh.staticSigValid hnotStat
      hL_new hL_ne hsr_loan hren_vals hio_sw hpin_eq wit.anonApp? wit.llbcAnon)
    iexact HanonMut
  isplitr; · dsimp only [wit']; iapply BoxDerefPtrCoherence_substLoan; iexact Hbdp
  isplitl [Hdag_fin]
  · dsimp only [wit', env']
    irevert Hdag_fin; unfold InterpAbsDag; iintro ⟨%hp_d, Hl_d⟩
    isplitr
    · ipureintro; exact hp_d
    · have hdag_eq :
          ([∗list] A ∈ (Ω.substLoan ℓ_new ℓ_old).abs,
            OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs L' wit.Γ
              (wit.Γ_symB.substLoan ℓ_new ℓ_old) wit.S γt slotRes' wit.U ectx'
              (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old) wit.edges A (F_abs'_spec A.id)) ⊢@{IProp GF}
          ([∗list] A ∈ (Ω.substLoan ℓ_new ℓ_old).abs,
            OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs L' wit.Γ
              (wit.Γ_symB.substLoan ℓ_new ℓ_old) wit.S γt slotRes' wit.U ectx_fin
              (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old) wit.edges A (F_abs'_spec A.id)) := by
        apply BigSepL.bigSepL_mono; intro _ A _
        unfold OwnAbsDagEntry InterpAbsDagWand EdgeResCtx.inWiresOf EdgeResCtx.outWiresOf
        exact .rfl
      iapply hdag_eq; iexact Hl_d
  isplitl [HshrDag']; · dsimp only [wit']; iexact HshrDag'
  isplitl [Hbag]; · dsimp only [wit']; iapply hBagTrans; iexact Hbag
  isplitl [Hled]; · dsimp only [wit']; iapply hLed; iexact Hled
  isplitl [HabsLed]; · dsimp only [wit']; iapply hAbsLed; iexact HabsLed
  isplitl [Hstat]; · unfold StaticShrLoanReserve.inv; dsimp only [wit', statRes']; iexact Hstat
  isplitl [Hdyn]; · dsimp only [wit']; iapply hDyn; iexact Hdyn
  isplitl [Hcomp]
  · dsimp only [wit']
    iapply (ComplSymsTokBag_substLoan sc.env.krate wit.Γ_symB wit.S γt wit.complSyms ℓ_new ℓ_old
      hL_new hL_ne (fun σ hσ e hg => ⟨(hfr_shr_res σ e (Or.inr hσ) hg).2, (hfr_in_sr σ e (Or.inr hσ) hg).2⟩)).mpr
    iexact Hcomp
  have hsp_eq : wit.ectx.spWireInv ⊢@{IProp GF} ectx_fin.spWireInv := by
    unfold EdgeResCtx.spWireInv; dsimp only [ectx_fin]
    apply BigSepL.bigSepL_mono; intro _ aid _
    rw [(hect_eq aid).2.1, BigSepL.bigSepL_map]
    apply BigSepL.bigSepL_mono; intro _ ⟨o, r, _⟩ _
    dsimp only; rw [hinv_sw o]
  dsimp only [wit']
  isplitr; { iexact Hlb }
  iapply (CharonExtRetInv_congr (fun r hr _ => hbag_rel r hr) hsp_eq); iexact Hret

theorem CharonStateInterpBody_substLoan_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (ℓ_new ℓ_old : LLBC.Loan) (L' : LLBC.Loan → LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hnotStat : Ω.getStaticLoan? ℓ_old = none)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substLoan ℓ_new ℓ_old))
    (hL_new : L' ℓ_new = wit.L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = wit.L ℓ)
    (hnot_ext : ℓ_new ∉ sc.ext.mutLoans)
    (hptr_ne : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new)
    (hfr_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false)
    (hfr_in : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      e.inner.containsLoan ℓ_new = false)
    (hfr_led_sb : ∀ e ∈ wit.ledger.entries, ∀ σ entry, e.snap.containsSymB σ = true →
      wit.Γ_symB.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false)
    (hfr_locSide : ∀ s ∈ wit.localShrSide.entries, s.ℓ_root ≠ ℓ_new)
    (hfr_absSide : ∀ s ∈ wit.absShrSide.entries, s.ℓ_root ≠ ℓ_new ∧ s.snap.containsLoan ℓ_new = false ∧
      ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
        entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false)
    (hfr_sbf : ∀ σ e, wit.Γ_symB_free.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false)
    (hfr_bag : (∀ w ∈ wit.callShrBag.wands,
        (∀ p ∈ w.retLoans, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.retCollected, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_new)) ∧
      (∀ r ∈ wit.callShrBag.relays, r.ℓ_root ≠ ℓ_new))
    (hfr_srw : ∀ w, wit.slotResWit = some w → ∀ ℓ ty_mr pt, w.loanResKind ℓ ≠ .nestedShell ℓ_new ty_mr pt)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin :
      let F_abs' : AbsId → List AbsEntryFrac := fun aid => (wit.F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun aid => (wit.shrReqs aid).map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q)
      ∀ (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF),
        extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin (Ω.substLoan ℓ_new ℓ_old) L' wit.S slotRes' wit.U wit.edges ectx' F_abs' shrReqs' wit.extShrRetired) :
    let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
    let env' := env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old
    let F_abs' : AbsId → List AbsEntryFrac := fun aid => (wit.F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
    let F_abs_free' : AbsId → List AbsEntryFrac := fun aid => (wit.F_abs_free aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (Ω.substLoan ℓ_new ℓ_old) env',
        ⌜wit'.L = L' ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB.substLoan ℓ_new ℓ_old ∧
          wit'.vals_symB = wit.vals_symB ∧ wit'.S = wit.S ∧ wit'.U = wit.U ∧
          wit'.loanTy? = wit.loanTy? ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.edges = wit.edges ∧ wit'.F_abs = F_abs' ∧ wit'.extShrRetired = wit.extShrRetired ∧
          wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
          wit'.extShrLoans = wit.extShrLoans ∧
          wit'.Γ_symB_free = wit.Γ_symB_free.substLoan ℓ_new ℓ_old ∧ wit'.F_abs_free = F_abs_free' ∧
          wit'.ectx.edgeRes = wit.ectx.edgeRes ∧ wit'.ectx.consumers = wit.ectx.consumers ∧
          ∃ sw_tot : LLBC.Loan → LLBC.Loan,
            Function.Injective sw_tot ∧
            (∀ ℓ, ℓ ≠ ℓ_new → wit'.slotRes (.loan (ren ℓ)) = wit.slotRes (.loan ℓ)) ∧
            (∀ σ r, wit'.slotRes (.proj σ r) = wit.slotRes (.proj σ r)) ∧
            (∀ o r, wit'.slotRes (.loanInner (sw_tot o) r) = wit.slotRes (.loanInner o r) ∧
              wit'.slotRes (.outerToPipe (sw_tot o) r) = wit.slotRes (.outerToPipe o r)) ∧
            (∀ x ∈ Ω.allLoans, sw_tot (env_exec.innerOrigin x) = env'.innerOrigin (ren x)) ∧
            (∀ id, wit'.ectx.innerIn id = (wit.ectx.innerIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
              wit'.ectx.innerOut id = (wit.ectx.innerOut id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
              wit'.ectx.outerPipeIn id = (wit.ectx.outerPipeIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
              wit'.ectx.outerPipeOut id = (wit.ectx.outerPipeOut id).map (fun (o, r, τ) => (sw_tot o, r, τ))) ∧
            (∀ w : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes,
              wit.slotResWit = some w →
              (∀ ℓ ty_mr pt, w.loanResKind ℓ ≠ .nestedShell ℓ_new ty_mr pt) →
              ∃ w' : CharonSlotResWit sc.env sc.ctx sc.bridge wit'.L γt wit'.slotRes,
                wit'.slotResWit = some w' ∧
                (∀ ℓ, ℓ ≠ ℓ_new → w'.loanOrig? (ren ℓ) = w.loanOrig? ℓ) ∧
                (∀ σ r, w'.placePin (.proj σ r) = w.placePin (.proj σ r) ∧
                  w'.wireOrig? (.proj σ r) = w.wireOrig? (.proj σ r) ∧
                  w'.wireOuterLoanOf (.proj σ r) = w.wireOuterLoanOf (.proj σ r)) ∧
                (∀ o r, w'.placePin (.loanInner (sw_tot o) r) = w.placePin (.loanInner o r) ∧
                  w'.wireOrig? (.loanInner (sw_tot o) r) = w.wireOrig? (.loanInner o r) ∧
                  w'.wireOuterLoanOf (.loanInner (sw_tot o) r) = w.wireOuterLoanOf (.loanInner o r)) ∧
                (∀ ℓ, ℓ ≠ ℓ_new → w'.loanResKind (ren ℓ) = (w.loanResKind ℓ).mapLoan ren))⌝ ∗
        CharonStateInterpBody sc γt γf fr (Ω.substLoan ℓ_new ℓ_old) env' wit' extPin :=
  CharonStateInterpBody_substLoan_withExtPin_rel sc γt γf fr Ω env_exec wit ℓ_new ℓ_old L'
    hfresh hnotStat hwf' hL_new hL_ne hnot_ext hptr_ne hfr_sb hfr_in hfr_led_sb hfr_locSide hfr_absSide
    hfr_sbf hfr_bag hfr_srw extPin (fun sr ec _ _ _ _ => hExtPin sr ec)

theorem CharonStateInterpBody_substLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    (ℓ_new ℓ_old : LLBC.Loan) (L' : LLBC.Loan → LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hnotStat : Ω.getStaticLoan? ℓ_old = none)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substLoan ℓ_new ℓ_old))
    (hL_new : L' ℓ_new = wit.L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = wit.L ℓ)
    (hnot_ext : ℓ_new ∉ sc.ext.mutLoans)
    (hptr_ne : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new)
    (hfr_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false)
    (hfr_in : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      e.inner.containsLoan ℓ_new = false)
    (hfr_led_sb : ∀ e ∈ wit.ledger.entries, ∀ σ entry, e.snap.containsSymB σ = true →
      wit.Γ_symB.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false)
    (hfr_locSide : ∀ s ∈ wit.localShrSide.entries, s.ℓ_root ≠ ℓ_new)
    (hfr_absSide : ∀ s ∈ wit.absShrSide.entries, s.ℓ_root ≠ ℓ_new ∧ s.snap.containsLoan ℓ_new = false ∧
      ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
        entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false)
    (hfr_sbf : ∀ σ e, wit.Γ_symB_free.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false)
    (hfr_bag : (∀ w ∈ wit.callShrBag.wands,
        (∀ p ∈ w.retLoans, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.retCollected, p.1 ≠ ℓ_new) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_new)) ∧
      (∀ r ∈ wit.callShrBag.relays, r.ℓ_root ≠ ℓ_new))
    (hfr_srw : ∀ w, wit.slotResWit = some w → ∀ ℓ ty_mr pt, w.loanResKind ℓ ≠ .nestedShell ℓ_new ty_mr pt) :
    let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
    let env' := env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old
    let F_abs' : AbsId → List AbsEntryFrac := fun aid => (wit.F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
    let F_abs_free' : AbsId → List AbsEntryFrac := fun aid => (wit.F_abs_free aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (Ω.substLoan ℓ_new ℓ_old) env',
        ⌜wit'.L = L' ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB.substLoan ℓ_new ℓ_old ∧
          wit'.vals_symB = wit.vals_symB ∧ wit'.S = wit.S ∧ wit'.U = wit.U ∧
          wit'.loanTy? = wit.loanTy? ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = wit.anonApp? ∧
          wit'.edges = wit.edges ∧ wit'.F_abs = F_abs' ∧ wit'.extShrRetired = wit.extShrRetired ∧
          wit'.llbcLoc = wit.llbcLoc ∧ wit'.llbcAnon = wit.llbcAnon ∧
          wit'.extShrLoans = wit.extShrLoans ∧
          wit'.Γ_symB_free = wit.Γ_symB_free.substLoan ℓ_new ℓ_old ∧ wit'.F_abs_free = F_abs_free' ∧
          wit'.ectx.edgeRes = wit.ectx.edgeRes ∧ wit'.ectx.consumers = wit.ectx.consumers ∧
          ∃ sw_tot : LLBC.Loan → LLBC.Loan,
            Function.Injective sw_tot ∧
            (∀ ℓ, ℓ ≠ ℓ_new → wit'.slotRes (.loan (ren ℓ)) = wit.slotRes (.loan ℓ)) ∧
            (∀ σ r, wit'.slotRes (.proj σ r) = wit.slotRes (.proj σ r)) ∧
            (∀ o r, wit'.slotRes (.loanInner (sw_tot o) r) = wit.slotRes (.loanInner o r) ∧
              wit'.slotRes (.outerToPipe (sw_tot o) r) = wit.slotRes (.outerToPipe o r)) ∧
            (∀ x ∈ Ω.allLoans, sw_tot (env_exec.innerOrigin x) = env'.innerOrigin (ren x)) ∧
            (∀ id, wit'.ectx.innerIn id = (wit.ectx.innerIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
              wit'.ectx.innerOut id = (wit.ectx.innerOut id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
              wit'.ectx.outerPipeIn id = (wit.ectx.outerPipeIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
              wit'.ectx.outerPipeOut id = (wit.ectx.outerPipeOut id).map (fun (o, r, τ) => (sw_tot o, r, τ))) ∧
            (∀ w : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes,
              wit.slotResWit = some w →
              (∀ ℓ ty_mr pt, w.loanResKind ℓ ≠ .nestedShell ℓ_new ty_mr pt) →
              ∃ w' : CharonSlotResWit sc.env sc.ctx sc.bridge wit'.L γt wit'.slotRes,
                wit'.slotResWit = some w' ∧
                (∀ ℓ, ℓ ≠ ℓ_new → w'.loanOrig? (ren ℓ) = w.loanOrig? ℓ) ∧
                (∀ σ r, w'.placePin (.proj σ r) = w.placePin (.proj σ r) ∧
                  w'.wireOrig? (.proj σ r) = w.wireOrig? (.proj σ r) ∧
                  w'.wireOuterLoanOf (.proj σ r) = w.wireOuterLoanOf (.proj σ r)) ∧
                (∀ o r, w'.placePin (.loanInner (sw_tot o) r) = w.placePin (.loanInner o r) ∧
                  w'.wireOrig? (.loanInner (sw_tot o) r) = w.wireOrig? (.loanInner o r) ∧
                  w'.wireOuterLoanOf (.loanInner (sw_tot o) r) = w.wireOuterLoanOf (.loanInner o r)) ∧
                (∀ ℓ, ℓ ≠ ℓ_new → w'.loanResKind (ren ℓ) = (w.loanResKind ℓ).mapLoan ren))⌝ ∗
        CharonStateInterpBody sc γt γf fr (Ω.substLoan ℓ_new ℓ_old) env' wit' :=
  CharonStateInterpBody_substLoan_withExtPin sc γt γf fr Ω env_exec wit ℓ_new ℓ_old L'
    hfresh hnotStat hwf' hL_new hL_ne hnot_ext hptr_ne hfr_sb hfr_in hfr_led_sb hfr_locSide hfr_absSide
    hfr_sbf hfr_bag hfr_srw (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ h => h)

/-- Sealed `substLoan` with 0-step ghost loan evacuation (`[66423a45 P1-A2]`): requires ZERO
    `wit`-internal freshness premises (`hfr_sb`, `hfr_in`, `hfr_led`, `hfr_led_sb`, `hno_res_new`,
    `habs_upd`, `hfr_locSide`, `hfr_absSide`), returning `CharonStateInterpBody` with `extPin`. -/
theorem CharonStateInterp_substLoan_body_withExtPin_rel
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hnotStat : Ω.getStaticLoan? ℓ_old = none)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substLoan ℓ_new ℓ_old))
    (hnot_ext : ℓ_new ∉ sc.ext.mutLoans)
    (hptr_ne : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin_evac : ∀ (wit : CharonStateWit sc γt Ω env_exec) (L' : LLBC.Loan → LLBC.Loan),
      (∀ ℓ, (ℓ ∈ Ω.allLoans ∨ ℓ ∈ sc.ext.mutLoans ++ sc.ext.shrLoans ∨
          (∃ x ∈ wit.extShrRetired, ℓ = x.1 ∨ ℓ = x.2.1)) → L' ℓ = wit.L ℓ) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω L' wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)
    (hExtPin_subst : ∀ (wit₀ : CharonStateWit sc γt Ω env_exec)
        (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF),
      let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
      let L' : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_new then wit₀.L ℓ_old else wit₀.L ℓ
      let F_abs' : AbsId → List AbsEntryFrac := fun aid => (wit₀.F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun aid => (wit₀.shrReqs aid).map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q)
      (∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan (ren ℓ)) = wit₀.slotRes (.loan ℓ)) →
      (∀ σ r, slotRes' (.proj σ r) = wit₀.slotRes (.proj σ r)) →
      ectx'.edgeRes = wit₀.ectx.edgeRes → ectx'.consumers = wit₀.ectx.consumers →
      extPin Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      extPin (Ω.substLoan ℓ_new ℓ_old) L' wit₀.S slotRes' wit₀.U wit₀.edges ectx' F_abs' shrReqs' wit₀.extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (Ω.substLoan ℓ_new ℓ_old) (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old),
        CharonStateInterpBody sc γt γf fr (Ω.substLoan ℓ_new ℓ_old)
          (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old) wit' extPin := by
  refine CharonStateInterp_elim fun wit => ?_
  refine (CharonStateInterpBody_evacuateFreshLoan_withExtPin sc γt γf fr Ω env_exec wit hfresh
    extPin (hExtPin_evac wit)).trans ?_
  iintro ⟨%wit₀, %⟨_, _, _, hfr_sb0, hfr_led0, hfr_loc0, hfr_abs0, hfr_sbf0, hfr_bagW0, hfr_bagR0,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr_srw0⟩, Hbody₀⟩
  let L'' : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_new then wit₀.L ℓ_old else wit₀.L ℓ
  icases (CharonStateInterpBody_substLoan_withExtPin_rel sc γt γf fr Ω env_exec wit₀ ℓ_new ℓ_old L''
    hfresh hnotStat hwf' (by simp [L'']) (fun ℓ hne => by simp [L'', hne])
    hnot_ext hptr_ne
    (fun σ e _ hg => (hfr_sb0 σ e hg).1)
    (fun σ e _ hg => (hfr_sb0 σ e hg).2)
    (fun _ _ σ entry _ hg => hfr_sb0 σ entry hg)
    hfr_loc0 hfr_abs0 hfr_sbf0 ⟨hfr_bagW0, hfr_bagR0⟩ hfr_srw0 extPin (hExtPin_subst wit₀)) $$ Hbody₀ with
    ⟨%wit', %_, Hbody'⟩
  iexists wit'; iexact Hbody'

theorem CharonStateInterp_substLoan_body_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hnotStat : Ω.getStaticLoan? ℓ_old = none)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substLoan ℓ_new ℓ_old))
    (hnot_ext : ℓ_new ∉ sc.ext.mutLoans)
    (hptr_ne : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin_evac : ∀ (wit : CharonStateWit sc γt Ω env_exec) (L' : LLBC.Loan → LLBC.Loan),
      (∀ ℓ, (ℓ ∈ Ω.allLoans ∨ ℓ ∈ sc.ext.mutLoans ++ sc.ext.shrLoans ∨
          (∃ x ∈ wit.extShrRetired, ℓ = x.1 ∨ ℓ = x.2.1)) → L' ℓ = wit.L ℓ) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω L' wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)
    (hExtPin_subst : ∀ (wit₀ : CharonStateWit sc γt Ω env_exec)
        (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF),
      let L' : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_new then wit₀.L ℓ_old else wit₀.L ℓ
      let F_abs' : AbsId → List AbsEntryFrac := fun aid => (wit₀.F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun aid => (wit₀.shrReqs aid).map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q)
      extPin Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      extPin (Ω.substLoan ℓ_new ℓ_old) L' wit₀.S slotRes' wit₀.U wit₀.edges ectx' F_abs' shrReqs' wit₀.extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (Ω.substLoan ℓ_new ℓ_old) (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old),
        CharonStateInterpBody sc γt γf fr (Ω.substLoan ℓ_new ℓ_old)
          (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old) wit' extPin :=
  CharonStateInterp_substLoan_body_withExtPin_rel sc γt γf fr Ω env_exec ℓ_new ℓ_old
    hfresh hnotStat hwf' hnot_ext hptr_ne extPin hExtPin_evac (fun wit₀ sr ec _ _ _ _ => hExtPin_subst wit₀ sr ec)

theorem CharonStateInterp_substLoan_withExtPin_rel
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hnotStat : Ω.getStaticLoan? ℓ_old = none)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substLoan ℓ_new ℓ_old))
    (hnot_ext : ℓ_new ∉ sc.ext.mutLoans)
    (hptr_ne : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin_evac : ∀ (wit : CharonStateWit sc γt Ω env_exec) (L' : LLBC.Loan → LLBC.Loan),
      (∀ ℓ, (ℓ ∈ Ω.allLoans ∨ ℓ ∈ sc.ext.mutLoans ++ sc.ext.shrLoans ∨
          (∃ x ∈ wit.extShrRetired, ℓ = x.1 ∨ ℓ = x.2.1)) → L' ℓ = wit.L ℓ) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω L' wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)
    (hExtPin_subst : ∀ (wit₀ : CharonStateWit sc γt Ω env_exec)
        (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF),
      let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
      let L' : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_new then wit₀.L ℓ_old else wit₀.L ℓ
      let F_abs' : AbsId → List AbsEntryFrac := fun aid => (wit₀.F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun aid => (wit₀.shrReqs aid).map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q)
      (∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan (ren ℓ)) = wit₀.slotRes (.loan ℓ)) →
      (∀ σ r, slotRes' (.proj σ r) = wit₀.slotRes (.proj σ r)) →
      ectx'.edgeRes = wit₀.ectx.edgeRes → ectx'.consumers = wit₀.ectx.consumers →
      extPin Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      extPin (Ω.substLoan ℓ_new ℓ_old) L' wit₀.S slotRes' wit₀.U wit₀.edges ectx' F_abs' shrReqs' wit₀.extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr (Ω.substLoan ℓ_new ℓ_old)
        (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old) extPin := by
  refine (CharonStateInterp_substLoan_body_withExtPin_rel sc γt γf fr Ω env_exec ℓ_new ℓ_old
    hfresh hnotStat hwf' hnot_ext hptr_ne extPin hExtPin_evac hExtPin_subst).trans ?_
  iintro ⟨%wit', Hb⟩; iapply (CharonStateInterp_intro wit'); iexact Hb

theorem CharonStateInterp_substLoan_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hnotStat : Ω.getStaticLoan? ℓ_old = none)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substLoan ℓ_new ℓ_old))
    (hnot_ext : ℓ_new ∉ sc.ext.mutLoans)
    (hptr_ne : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin_evac : ∀ (wit : CharonStateWit sc γt Ω env_exec) (L' : LLBC.Loan → LLBC.Loan),
      (∀ ℓ, (ℓ ∈ Ω.allLoans ∨ ℓ ∈ sc.ext.mutLoans ++ sc.ext.shrLoans ∨
          (∃ x ∈ wit.extShrRetired, ℓ = x.1 ∨ ℓ = x.2.1)) → L' ℓ = wit.L ℓ) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω L' wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)
    (hExtPin_subst : ∀ (wit₀ : CharonStateWit sc γt Ω env_exec)
        (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF),
      let L' : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_new then wit₀.L ℓ_old else wit₀.L ℓ
      let F_abs' : AbsId → List AbsEntryFrac := fun aid => (wit₀.F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun aid => (wit₀.shrReqs aid).map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q)
      extPin Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      extPin (Ω.substLoan ℓ_new ℓ_old) L' wit₀.S slotRes' wit₀.U wit₀.edges ectx' F_abs' shrReqs' wit₀.extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr (Ω.substLoan ℓ_new ℓ_old)
        (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old) extPin :=
  CharonStateInterp_substLoan_withExtPin_rel sc γt γf fr Ω env_exec ℓ_new ℓ_old
    hfresh hnotStat hwf' hnot_ext hptr_ne extPin hExtPin_evac (fun wit₀ sr ec _ _ _ _ => hExtPin_subst wit₀ sr ec)

theorem CharonStateInterp_substLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hnotStat : Ω.getStaticLoan? ℓ_old = none)
    (hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substLoan ℓ_new ℓ_old))
    (hnot_ext : ℓ_new ∉ sc.ext.mutLoans)
    (hptr_ne : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr (Ω.substLoan ℓ_new ℓ_old)
        (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old) :=
  CharonStateInterp_substLoan_withExtPin sc γt γf fr Ω env_exec ℓ_new ℓ_old
    hfresh hnotStat hwf' hnot_ext hptr_ne
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ h => h) (fun _ _ _ h => h)

/-! #### 2.5b `substSymB` Helper Library (`StateRelStepWithEnv.substSymB`) -/

theorem os_substSymB_containsPlainSym_iff (σ_new σ_old σ : SymId) :
    ∀ v : SymVal, (v.substSymB σ_new σ_old).containsPlainSym σ = v.containsPlainSym σ := by
  intro v; induction v using SymVal.ind with
  | sym s _ => simp [SymVal.substSymB, SymVal.containsPlainSym]
  | symB s _ => simp only [SymVal.substSymB]; split <;> simp [SymVal.containsPlainSym]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [SymVal.substSymB, SymVal.containsPlainSym] using ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.substSymB, os_map_attach_substSymB, SymVal.containsPlainSym]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, hc⟩; exact ⟨f, hf, (ih f hf) ▸ hc⟩
    · rintro ⟨f, hf, hc⟩; exact ⟨f.substSymB σ_new σ_old, ⟨f, hf, rfl⟩, (ih f hf).symm ▸ hc⟩
  | _ => simp [SymVal.substSymB, SymVal.containsPlainSym]

theorem os_substSymB_eq_self (σ_new σ_old : SymId) :
    ∀ v : SymVal, v.containsSymB σ_old = false → v.substSymB σ_new σ_old = v := by
  intro v; induction v using SymVal.ind with
  | symB _ _ =>
    intro h; rw [SymVal.substSymB.eq_def]
    simp only [SymVal.containsSymB, beq_eq_false_iff_ne] at h
    simp [beq_false_of_ne h.symm]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; simpa [SymVal.substSymB, SymVal.containsSymB] using ih (by simpa [SymVal.containsSymB] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; rw [SymVal.containsSymB, List.any_eq_false] at h
    rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]
    have hm := List.map_congr_left fun f hf => ih f hf (Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) ht)
    rw [List.map_id'] at hm; exact congrArg _ hm
  | _ => intro _; simp [SymVal.substSymB]

theorem os_containsSymB_false_of_hasNoSymB :
    ∀ (v : SymVal), v.hasNoSymB = true → ∀ σ, v.containsSymB σ = false
  | .symB _ _, h, _ => by simp [SymVal.hasNoSymB] at h
  | .borrowMut _ inner, h, σ | .loanShr _ inner, h, σ | .box inner, h, σ => by
    simpa [SymVal.containsSymB] using os_containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .tuple fs, h, σ | .variant _ _ _ fs, h, σ | .array _ fs, h, σ | .slice _ fs, h, σ => by
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
    simp only [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _
    have hno : f.hasNoSymB = true := by
      cases hb : f.hasNoSymB with | true => rfl | false => have := h ⟨f, hf⟩ (List.mem_attach _ _); simp [hb] at this
    rw [os_containsSymB_false_of_hasNoSymB f hno σ]; decide
  | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _ | .boxDerefPtr _ _, _, _ | .bot _, _, _
  | .loanMut _ _, _, _ | .borrowShr _ _, _, _ | .borrowRes _ _, _, _ | .borrowFake _, _, _ | .sym _ _, _, _ | .ignored _, _, _ => by
    simp [SymVal.containsSymB]
termination_by v => sizeOf v

theorem os_symB_get?_erase_self (Γ : SymBValEnv) (σ : SymId) : (Γ.erase σ).get? σ = none := by
  simp [SymBValEnv.get?, SymBValEnv.erase]

theorem os_symB_get?_erase_ne (Γ : SymBValEnv) {σ σ' : SymId} (hne : σ' ≠ σ) :
    (Γ.erase σ).get? σ' = Γ.get? σ' := by
  simp only [SymBValEnv.get?, SymBValEnv.erase, Std.ExtTreeMap.getElem?_erase]
  split
  · rename_i h; exact absurd (Std.LawfulEqCmp.eq_of_compare h) (Ne.symm hne)
  · rfl

theorem os_containsSymB_list_false {σ : SymId} {fs : List SymVal}
    (h : (fs.attach.any fun f => f.val.containsSymB σ) = false) :
    ∀ f ∈ fs, f.containsSymB σ = false := by
  rw [List.any_eq_false] at h
  intro f hf; exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

theorem os_substSymB_slice_match_iff (σ_new σ_old : SymId) (v : SymVal) (N : Nat) :
    (match v.substSymB σ_new σ_old with
      | .slice _ es => es.length = N | _ => True) ↔
      (match v with
      | .slice _ es => es.length = N | _ => True) := by
  cases v <;> simp [SymVal.substSymB]

theorem os_stripPatterns_substSymB (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB' : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v : SymVal) (v_llbc : LLBCVal) (σ_new σ_old : SymId) (τ : SymTy)
    (hnot₁ : ∀ t ℓ σ snap, v.substSymB σ_new σ_old ≠ .bot t ∧
      v.substSymB σ_new σ_old ≠ .loanMut ℓ t ∧ v.substSymB σ_new σ_old ≠ .ignored t ∧
      v.substSymB σ_new σ_old ≠ .sym σ t ∧ v.substSymB σ_new σ_old ≠ .symB σ t ∧
      v.substSymB σ_new σ_old ≠ .loanShr ℓ snap)
    (hnot₂ : ∀ t ℓ σ snap, v ≠ .bot t ∧ v ≠ .loanMut ℓ t ∧ v ≠ .ignored t ∧
      v ≠ .sym σ t ∧ v ≠ .symB σ t ∧ v ≠ .loanShr ℓ snap)
    (hcore : OwnValLoanFrac env L Γ Γ_symB' S γt F (v.substSymB σ_new σ_old) (ovsStripPatterns τ) v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v (ovsStripPatterns τ) v_llbc) :
    OwnValLoanFrac env L Γ Γ_symB' S γt F (v.substSymB σ_new σ_old) τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc :=
  (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB' S γt F _ v_llbc hnot₁ τ).trans
    (hcore.trans (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F v v_llbc hnot₂ τ).symm)

mutual
  theorem os_ownValLoanFrac_substSymB (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (σ_new σ_old : SymId)
      (hΓ' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = Γ_symB.get? s) :
      ∀ (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        v_sym.containsSymB σ_new = false →
        OwnValLoanFrac env L Γ Γ_symB' S γt F (v_sym.substSymB σ_new σ_old) τ v_llbc ⊣⊢@{IProp GF}
          OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc
    | F, .bool _, τ, v_llbc, _ | F, .int _ _, τ, v_llbc, _ | F, .char _, τ, v_llbc, _
    | F, .fnDef _, τ, v_llbc, _ | F, .boxDerefPtr _ _, τ, v_llbc, _ | F, .bot _, τ, v_llbc, _
    | F, .loanMut _ _, τ, v_llbc, _ | F, .borrowShr _ _, τ, v_llbc, _ | F, .borrowRes _ _, τ, v_llbc, _
    | F, .borrowFake _, τ, v_llbc, _ | F, .sym _ _, τ, v_llbc, _ | F, .ignored _, τ, v_llbc, _ => by
      simp only [SymVal.substSymB]
      exact OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ hs => by simp [SymVal.containsSymB] at hs)
        (fun _ _ hs _ => by simp [SymVal.containsSymB] at hs) (fun _ _ => rfl) (fun _ _ => rfl)
    | F, .symB σ τ_b, τ, v_llbc, hfr => by
      simp only [SymVal.containsSymB, beq_eq_false_iff_ne] at hfr
      rw [SymVal.substSymB.eq_def]
      refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB' S γt F (if σ == σ_old then σ_new else σ) τ_b τ v_llbc).trans ?_
      refine .trans ?_ (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ τ_b τ v_llbc).symm
      rw [hΓ' σ hfr.symm]
      isplit <;> iintro ⟨%e, %hg, H, Hin⟩ <;> iexists e <;> (isplitr; { ipureintro; exact hg })
      · isplitl [H]
        · iapply (ownValLoanFracCore_congr_ctx env γt false (fun _ _ => rfl) (fun _ _ => rfl)
            (fun σ' hs' => False.elim (by rw [os_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
            (fun σ' _ hs' _ => False.elim (by rw [os_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
            (fun _ _ => rfl) (fun _ _ => rfl)).1
          iexact H
        · iapply (OwnSymBInner_congr_ctx env γt e.inner e.valSym e.origTy
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).1
          iexact Hin
      · isplitl [H]
        · iapply (ownValLoanFracCore_congr_ctx env γt false (fun _ _ => rfl) (fun _ _ => rfl)
            (fun σ' hs' => False.elim (by rw [os_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
            (fun σ' _ hs' _ => False.elim (by rw [os_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
            (fun _ _ => rfl) (fun _ _ => rfl)).2
          iexact H
        · iapply (OwnSymBInner_congr_ctx env γt e.inner e.valSym e.origTy
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).2
          iexact Hin
    | F, .box inner, τ, v_llbc, hfr => by
      refine os_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.box inner) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by simp [SymVal.substSymB])
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        cases v_llbc with
        | box p_heap inner_v =>
          refine (OwnValLoanFrac_box_iff env L Γ Γ_symB' S γt F (inner.substSymB σ_new σ_old) innerTy p_heap inner_v).trans ?_
          refine .trans ?_ (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).symm
          exact os_ownValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ'
            F.atInner inner innerTy inner_v (by simpa [SymVal.containsSymB] using hfr)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .borrowMut ℓ inner, τ, v_llbc, hfr => by
      refine os_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.borrowMut ℓ inner) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by simp [SymVal.substSymB])
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        cases k with
        | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
        | Mut =>
          have ih := fun v_in => os_ownValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
            hΓ' F.atInner inner innerTy v_in (by simpa [SymVal.containsSymB] using hfr)
          cases huns : isUnsizedTarget env innerTy with
          | false =>
            refine (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB' S γt F ℓ
              (inner.substSymB σ_new σ_old) ρ innerTy v_llbc huns).trans ?_
            refine .trans ?_ (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc huns).symm
            isplit <;> iintro ⟨%v_in, %hv, H⟩ <;> iexists v_in <;> (isplitr; { ipureintro; exact hv })
            · iapply (ih v_in).mp; iexact H
            · iapply (ih v_in).mpr; iexact H
          | true =>
            cases hsem : env.resolveSem? innerTy with
            | none =>
              unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
              simp only [huns, ↓reduceIte, hsem]; exact .rfl
            | some I =>
              have hunsized : I.resolvedTy.pointee.layout.isSized = false := by
                simpa [isUnsizedTarget, hsem] using huns
              refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB' S γt F ℓ
                (inner.substSymB σ_new σ_old) ρ innerTy v_llbc hsem hunsized).trans ?_
              refine .trans ?_ (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc hsem hunsized).symm
              isplit <;> iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hrec⟩ <;>
                iexists ℓ_w, p', v_in <;> (isplitr; { ipureintro; exact hv }) <;> (isplitr; { iexact Ha })
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %hmeta, %hw, %hal, %hlen, %harrTy⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off; isplitr; · iexact Ht
                    isplitr; · iexact Hpm
                    ipureintro; exact ⟨hmeta, hw, hal, (os_substSymB_slice_match_iff σ_new σ_old inner N).mp hlen, harrTy⟩
                isplitl [Hpl]; · iexact Hpl
                iapply (ih v_in).mp; iexact Hrec
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %hmeta, %hw, %hal, %hlen, %harrTy⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off; isplitr; · iexact Ht
                    isplitr; · iexact Hpm
                    ipureintro; exact ⟨hmeta, hw, hal, (os_substSymB_slice_match_iff σ_new σ_old inner N).mpr hlen, harrTy⟩
                isplitl [Hpl]; · iexact Hpl
                iapply (ih v_in).mpr; iexact Hrec
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .loanShr ℓ snap, τ, v_llbc, hfr => by
      rw [SymVal.substSymB.eq_def]
      cases hp : S.get? (L ℓ) with
      | none =>
        refine (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB' S γt F ℓ (snap.substSymB σ_new σ_old) τ v_llbc hp).trans ?_
        refine .trans ?_ (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp).symm
        have ih := fun u_s => os_ownValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ' F.atInner snap τ u_s (by simpa [SymVal.containsSymB] using hfr)
        isplit <;> iintro ⟨%u_s, %hv, H⟩ <;> iexists u_s <;> (isplitr; { ipureintro; exact hv })
        · iapply (ih u_s).mp; iexact H
        · iapply (ih u_s).mpr; iexact H
      | some e =>
        cases hos : e.ownsSnap with
        | true =>
          exact (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB' S γt F ℓ (snap.substSymB σ_new σ_old) τ v_llbc hp hos).trans
            (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm
        | false =>
          refine (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB' S γt F ℓ (snap.substSymB σ_new σ_old) τ v_llbc hp hos).trans ?_
          refine .trans ?_ (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm
          exact BI.sep_congr .rfl (os_ownValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
            hΓ' F.atInner snap τ e.valLlbc (by simpa [SymVal.containsSymB] using hfr))
    | F, .tuple fs, τ, v_llbc, hfr => by
      rw [SymVal.containsSymB] at hfr; have hm := os_containsSymB_list_false hfr
      refine os_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.tuple fs) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp)
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | tuple τs =>
        cases v_llbc with
        | tuple vs =>
          refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB' S γt F (fs.map (SymVal.substSymB σ_new σ_old)) τs vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (os_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 fs τs vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          cases hst : structFieldSymTys? env.krate id rs ts cs trs with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [hst]; exact .rfl
          | some fTys =>
            refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB' S γt F (fs.map (SymVal.substSymB σ_new σ_old)) id rs ts cs trs vs hst).trans ?_
            refine .trans ?_ (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).symm
            simp only [List.length_map]
            exact BI.sep_congr .rfl (os_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 fs fTys vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .variant tyId vid disc fs, τ, v_llbc, hfr => by
      rw [SymVal.containsSymB] at hfr; have hm := os_containsSymB_list_false hfr
      refine os_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.variant tyId vid disc fs) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp)
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          by_cases h1 : tyId = tyId'
          · by_cases h2 : disc = d'
            · subst h1 h2
              cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hen]; exact .rfl
              | some vTys =>
                refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB' S γt F tyId vid disc (fs.map (SymVal.substSymB σ_new σ_old)) rs ts cs trs vs hen).trans ?_
                refine .trans ?_ (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs hen).symm
                simp only [List.length_map]
                exact BI.sep_congr .rfl (os_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 fs vTys vs hm)
            · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_false_of_ne h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact .rfl
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_false_of_ne h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact .rfl
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .array elemTy es, τ, v_llbc, hfr => by
      rw [SymVal.containsSymB] at hfr; have hm := os_containsSymB_list_false hfr
      refine os_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.array elemTy es) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp)
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_array_iff env L Γ Γ_symB' S γt F elemTy elemTy' (es.map (SymVal.substSymB σ_new σ_old)) len vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (os_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 es (List.replicate es.length elemTy') vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .slice elemTy es, τ, v_llbc, hfr => by
      rw [SymVal.containsSymB] at hfr; have hm := os_containsSymB_list_false hfr
      refine os_stripPatterns_substSymB env L Γ Γ_symB Γ_symB' S γt F (.slice elemTy es) v_llbc σ_new σ_old τ
        (fun _ _ _ _ => by rw [SymVal.substSymB.eq_def]; simp)
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) ?_
      rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | slice elemTy' =>
        cases v_llbc with
        | slice vs =>
          refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB' S γt F elemTy elemTy' (es.map (SymVal.substSymB σ_new σ_old)) vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (os_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 es (List.replicate es.length elemTy') vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB' S γt F elemTy elemTy' (es.map (SymVal.substSymB σ_new σ_old)) len vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm
          simp only [List.length_map]
          exact BI.sep_congr .rfl (os_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ' F 0 es (List.replicate es.length elemTy') vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  termination_by _ v_sym _ _ => (sizeOf v_sym, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem os_ownValLoanFracList_substSymB (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (σ_new σ_old : SymId)
      (hΓ' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = Γ_symB.get? s) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.containsSymB σ_new = false) →
        OwnValLoanFracList env L Γ Γ_symB' S γt F k (fs.map (SymVal.substSymB σ_new σ_old)) τs vs ⊣⊢@{IProp GF}
          OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs
    | _, _, [], [], [], _ => by
      simp only [List.map_nil]
      unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
    | F, k, [], [], _ :: _, _ | F, k, [], _ :: _, _, _
    | F, k, _ :: _, [], _, _ | F, k, _ :: _, _ :: _, [], _ =>
      (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB' S γt F k _ _ _ (by simp)).trans
        (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k _ _ _ (by simp)).symm
    | F, k, f :: fs', t :: ts, v :: vs', hfr => by
      simp only [List.map_cons]
      refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB' S γt F k
        (f.substSymB σ_new σ_old) (fs'.map (SymVal.substSymB σ_new σ_old)) t ts v vs').trans ?_
      refine .trans ?_ (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs' t ts v vs').symm
      exact BI.sep_congr
        (os_ownValLoanFrac_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ'
          (F.atIdx k) f t v (hfr f (.head _)))
        (os_ownValLoanFracList_substSymB env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ'
          F (k + 1) fs' ts vs' (fun g hg => hfr g (.tail _ hg)))
  termination_by _ _ fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem os_valSymBShrFracSum_substSymB (ownsSnap : LLBC.Loan → Bool)
    (Γ_symB Γ_symB' : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (σ_new σ_old : SymId)
    (hΓ' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = Γ_symB.get? s) :
    ∀ v : SymVal, v.containsSymB σ_new = false →
      valSymBShrFracSum ownsSnap Γ_symB' L ℓ_phys (v.substSymB σ_new σ_old) =
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v := by
  intro v; induction v using SymVal.ind with
  | symB σ _ =>
    intro hfr
    have hne : σ ≠ σ_new := by intro h; subst h; simp [SymVal.containsSymB] at hfr
    rw [SymVal.substSymB.eq_def, valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only; rw [hΓ' σ hne]
  | loanShr _ snap ih =>
    intro hfr
    rw [SymVal.substSymB.eq_def, valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    split
    · rfl
    · exact ih (by simpa [SymVal.containsSymB] using hfr)
  | box _ ih | borrowMut _ _ ih =>
    intro hfr
    rw [SymVal.substSymB.eq_def, valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    exact ih (by simpa [SymVal.containsSymB] using hfr)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro hfr
    rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    have hm : ∀ f ∈ fs, f.containsSymB σ_new = false := fun f hf => by
      rw [SymVal.containsSymB, List.any_eq_false] at hfr; exact Bool.eq_false_iff.mpr fun h => hfr ⟨f, hf⟩ (List.mem_attach _ _) h
    suffices ∀ gs : List SymVal, (∀ g ∈ gs, valSymBShrFracSum ownsSnap Γ_symB' L ℓ_phys (g.substSymB σ_new σ_old) =
          valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys g) →
        valSymBShrFracSumList ownsSnap Γ_symB' L ℓ_phys (gs.map (SymVal.substSymB σ_new σ_old)) =
          valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys gs from
      this fs fun g hg => ih g hg (hm g hg)
    intro gs hgs; induction gs with | nil => simp [valSymBShrFracSumList.eq_def] | cons g gs ihg =>
      rw [List.map_cons, valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only
      rw [hgs g (.head _), ihg fun z hz => hgs z (.tail _ hz)]
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    intro _; rw [SymVal.substSymB.eq_def]; dsimp only; rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]

theorem os_valShrFracSum_substSymB (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (F : BorShrFracMap) (ℓ_phys : LLBC.Loan)
    (σ_new σ_old : SymId) :
    ∀ v : SymVal, valShrFracSum ownsSnap L F ℓ_phys (v.substSymB σ_new σ_old) = valShrFracSum ownsSnap L F ℓ_phys v := by
  intro v; induction v using SymVal.ind generalizing F with
  | loanShr _ snap ih =>
    rw [SymVal.substSymB.eq_def, valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    split
    · rfl
    · exact ih F.atInner
  | box _ ih | borrowMut _ _ ih =>
    rw [SymVal.substSymB.eq_def, valShrFracSum.eq_def, valShrFracSum.eq_def]
    exact ih F.atInner
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    suffices ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ F', valShrFracSum ownsSnap L F' ℓ_phys (g.substSymB σ_new σ_old) = valShrFracSum ownsSnap L F' ℓ_phys g) →
        valShrFracSumList ownsSnap L F ℓ_phys k (gs.map (SymVal.substSymB σ_new σ_old)) = valShrFracSumList ownsSnap L F ℓ_phys k gs from
      this 0 fs ih
    intro k gs hgs; induction gs generalizing k with | nil => simp [valShrFracSumList.eq_def] | cons g gs ihg =>
      rw [List.map_cons, valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
      rw [hgs g (.head _) (F.atIdx k), ihg (k + 1) fun z hz => hgs z (.tail _ hz)]
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp only [SymVal.substSymB]
    all_goals try rw [valShrFracSum.eq_def, valShrFracSum.eq_def]

theorem os_valResFracSum_substSymB (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (F : BorShrFracMap) (ℓ_phys : LLBC.Loan)
    (σ_new σ_old : SymId) :
    ∀ v : SymVal, valResFracSum ownsSnap L F ℓ_phys (v.substSymB σ_new σ_old) = valResFracSum ownsSnap L F ℓ_phys v := by
  intro v; induction v using SymVal.ind generalizing F with
  | loanShr _ snap ih =>
    rw [SymVal.substSymB.eq_def, valResFracSum.eq_def, valResFracSum.eq_def]; dsimp only
    split
    · rfl
    · exact ih F.atInner
  | box _ ih | borrowMut _ _ ih =>
    rw [SymVal.substSymB.eq_def, valResFracSum.eq_def, valResFracSum.eq_def]
    exact ih F.atInner
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.substSymB.eq_def]; simp only [os_map_attach_substSymB]
    rw [valResFracSum.eq_def, valResFracSum.eq_def]
    suffices ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ F', valResFracSum ownsSnap L F' ℓ_phys (g.substSymB σ_new σ_old) = valResFracSum ownsSnap L F' ℓ_phys g) →
        valResFracSumList ownsSnap L F ℓ_phys k (gs.map (SymVal.substSymB σ_new σ_old)) = valResFracSumList ownsSnap L F ℓ_phys k gs from
      this 0 fs ih
    intro k gs hgs; induction gs generalizing k with | nil => simp [valResFracSumList.eq_def] | cons g gs ihg =>
      rw [List.map_cons, valResFracSumList.eq_def, valResFracSumList.eq_def]; dsimp only
      rw [hgs g (.head _) (F.atIdx k), ihg (k + 1) fun z hz => hgs z (.tail _ hz)]
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp only [SymVal.substSymB]
    all_goals try rw [valResFracSum.eq_def, valResFracSum.eq_def]

private theorem os_absEntryFracVal_borrowMut_eq (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (ℓ : LLBC.Loan) (v : SymVal) (F_in : BorShrFracMap) (h : ∀ t, v ≠ .ignored t) :
    absEntryFracVal ownsSnap L ℓ_phys (.borrowMut ℓ v) (.sub F_in) = valShrFracSum ownsSnap L F_in ℓ_phys v := by
  cases v with | ignored t => exact absurd rfl (h t) | _ => rfl

private theorem os_absEntrySymBShrFracVal_borrowMut_eq (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (ℓ : LLBC.Loan) (v : SymVal) (F_in : BorShrFracMap)
    (h : ∀ t, v ≠ .ignored t) :
    absEntrySymBShrFracVal ownsSnap Γ_symB L ℓ_phys (.borrowMut ℓ v) (.sub F_in) =
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v := by
  cases v with | ignored t => exact absurd rfl (h t) | _ => rfl

private theorem os_absEntryResFracVal_borrowMut_eq (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (ℓ : LLBC.Loan) (v : SymVal) (F_in : BorShrFracMap) (h : ∀ t, v ≠ .ignored t) :
    absEntryResFracVal ownsSnap L ℓ_phys (.borrowMut ℓ v) (.sub F_in) = valResFracSum ownsSnap L F_in ℓ_phys v := by
  cases v with | ignored t => exact absurd rfl (h t) | _ => rfl

theorem os_absEntries_substSymB (ownsSnap : LLBC.Loan → Bool) (krate : Crate)
    (Γ_symB Γ_symB' : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (σ_new σ_old : SymId)
    (hΓ' : ∀ s, s ≠ σ_new → Γ_symB'.get? (if s == σ_old then σ_new else s) = Γ_symB.get? s)
    (es : List AbsProjEntry) (fs : List AbsEntryFrac)
    (hfr : ∀ e ∈ es, ∀ s, ovsAbsEntryContainsSymB e s = true → s ≠ σ_new) :
    absEntriesShrFracSum ownsSnap L (es.map (AbsProjEntry.substSymB σ_new σ_old)) fs ℓ_phys =
      absEntriesShrFracSum ownsSnap L es fs ℓ_phys ∧
    absProjBorrowsShrFracSum krate Γ_symB' L ℓ_phys (es.map (AbsProjEntry.substSymB σ_new σ_old)) =
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es ∧
    absEntriesSymBShrFracSum ownsSnap Γ_symB' L (es.map (AbsProjEntry.substSymB σ_new σ_old)) fs ℓ_phys =
      absEntriesSymBShrFracSum ownsSnap Γ_symB L es fs ℓ_phys ∧
    absEntriesResFracSum ownsSnap L (es.map (AbsProjEntry.substSymB σ_new σ_old)) fs ℓ_phys =
      absEntriesResFracSum ownsSnap L es fs ℓ_phys := by
  have hpb : absProjBorrowsShrFracSum krate Γ_symB' L ℓ_phys (es.map (AbsProjEntry.substSymB σ_new σ_old)) =
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es := by
    unfold absProjBorrowsShrFracSum; rw [List.map_map]; congr 1
    apply List.map_congr_left; intro e he; dsimp only [Function.comp_def]
    cases e with
    | projBorrows s τ R => dsimp only [AbsProjEntry.substSymB]; rw [hΓ' s (hfr _ he s (by simp [ovsAbsEntryContainsSymB]))]
    | _ => rfl
  have h1 : absEntriesShrFracSum ownsSnap L (es.map (AbsProjEntry.substSymB σ_new σ_old)) fs ℓ_phys =
      absEntriesShrFracSum ownsSnap L es fs ℓ_phys := by
    clear hpb
    induction es generalizing fs with
    | nil => cases fs <;> simp [absEntriesShrFracSum]
    | cons e es ih =>
      cases fs with | nil => simp [absEntriesShrFracSum] | cons f fs =>
        simp only [List.map_cons, absEntriesShrFracSum_cons]
        rw [ih fs (fun g hg => hfr g (.tail _ hg))]
        congr 1; cases e with
        | borrowMut ℓ_b v =>
          cases f with
          | none | parked | shr _ => cases v <;> rfl
          | sub F_in =>
            by_cases hig : ∃ t, v = .ignored t
            · obtain ⟨t, rfl⟩ := hig; dsimp only [AbsProjEntry.substSymB]
              rw [os_substSymB_eq_self σ_new σ_old (.ignored t) (by simp [SymVal.containsSymB])]; try rfl
            · have hne2 : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
              have hne1 : ∀ t, v.substSymB σ_new σ_old ≠ .ignored t := fun t h => by
                cases v <;> simp [SymVal.substSymB] at h
                exact hne2 t (by subst h; rfl)
              dsimp only [AbsProjEntry.substSymB]
              rw [os_absEntryFracVal_borrowMut_eq ownsSnap L ℓ_phys ℓ_b (v.substSymB σ_new σ_old) F_in hne1,
                os_absEntryFracVal_borrowMut_eq ownsSnap L ℓ_phys ℓ_b v F_in hne2]
              exact os_valShrFracSum_substSymB ownsSnap L F_in ℓ_phys σ_new σ_old v
        | loanShr _ snap =>
          cases f with | none | parked | shr _ => rfl | sub F_in =>
            dsimp only [AbsProjEntry.substSymB, absEntryFracVal]; split
            · rfl
            · exact os_valShrFracSum_substSymB ownsSnap L F_in ℓ_phys σ_new σ_old snap
        | _ => cases f <;> rfl
  have h3 : absEntriesSymBShrFracSum ownsSnap Γ_symB' L (es.map (AbsProjEntry.substSymB σ_new σ_old)) fs ℓ_phys =
      absEntriesSymBShrFracSum ownsSnap Γ_symB L es fs ℓ_phys := by
    clear hpb h1
    induction es generalizing fs with
    | nil => cases fs <;> simp [absEntriesSymBShrFracSum]
    | cons e es ih =>
      cases fs with | nil => simp [absEntriesSymBShrFracSum] | cons f fs =>
        have he := hfr e (.head _)
        simp only [List.map_cons, absEntriesSymBShrFracSum_cons]
        rw [ih fs (fun g hg => hfr g (.tail _ hg))]
        congr 1; cases e with
        | borrowMut ℓ_b v =>
          cases f with
          | none | parked | shr _ => cases v <;> rfl
          | sub F_in =>
            by_cases hig : ∃ t, v = .ignored t
            · obtain ⟨t, rfl⟩ := hig; dsimp only [AbsProjEntry.substSymB]
              rw [os_substSymB_eq_self σ_new σ_old (.ignored t) (by simp [SymVal.containsSymB])]; try rfl
            · have hne2 : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
              have hne1 : ∀ t, v.substSymB σ_new σ_old ≠ .ignored t := fun t h => by
                cases v <;> simp [SymVal.substSymB] at h
                exact hne2 t (by subst h; rfl)
              dsimp only [AbsProjEntry.substSymB]
              rw [os_absEntrySymBShrFracVal_borrowMut_eq ownsSnap Γ_symB' L ℓ_phys ℓ_b (v.substSymB σ_new σ_old) F_in hne1,
                os_absEntrySymBShrFracVal_borrowMut_eq ownsSnap Γ_symB L ℓ_phys ℓ_b v F_in hne2]
              exact os_valSymBShrFracSum_substSymB ownsSnap Γ_symB Γ_symB' L ℓ_phys σ_new σ_old hΓ' v
                (Bool.eq_false_iff.mpr fun h => he σ_new (by simpa [ovsAbsEntryContainsSymB] using h) rfl)
        | loanShr _ snap =>
          cases f with | none | parked | shr _ => rfl | sub _ =>
            dsimp only [AbsProjEntry.substSymB, absEntrySymBShrFracVal]; split
            · rfl
            · exact os_valSymBShrFracSum_substSymB ownsSnap Γ_symB Γ_symB' L ℓ_phys σ_new σ_old hΓ' snap
                (Bool.eq_false_iff.mpr fun h => he σ_new (by simpa [ovsAbsEntryContainsSymB] using h) rfl)
        | _ => cases f <;> rfl
  have h4 : absEntriesResFracSum ownsSnap L (es.map (AbsProjEntry.substSymB σ_new σ_old)) fs ℓ_phys =
      absEntriesResFracSum ownsSnap L es fs ℓ_phys := by
    clear hpb h1 h3
    induction es generalizing fs with
    | nil => cases fs <;> simp [absEntriesResFracSum]
    | cons e es ih =>
      cases fs with | nil => simp [absEntriesResFracSum] | cons f fs =>
        simp only [List.map_cons, absEntriesResFracSum_cons]
        rw [ih fs (fun g hg => hfr g (.tail _ hg))]
        congr 1; cases e with
        | borrowMut ℓ_b v =>
          cases f with
          | none | parked | shr _ => cases v <;> rfl
          | sub F_in =>
            by_cases hig : ∃ t, v = .ignored t
            · obtain ⟨t, rfl⟩ := hig; dsimp only [AbsProjEntry.substSymB]
              rw [os_substSymB_eq_self σ_new σ_old (.ignored t) (by simp [SymVal.containsSymB])]; try rfl
            · have hne2 : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
              have hne1 : ∀ t, v.substSymB σ_new σ_old ≠ .ignored t := fun t h => by
                cases v <;> simp [SymVal.substSymB] at h
                exact hne2 t (by subst h; rfl)
              dsimp only [AbsProjEntry.substSymB]
              rw [os_absEntryResFracVal_borrowMut_eq ownsSnap L ℓ_phys ℓ_b (v.substSymB σ_new σ_old) F_in hne1,
                os_absEntryResFracVal_borrowMut_eq ownsSnap L ℓ_phys ℓ_b v F_in hne2]
              exact os_valResFracSum_substSymB ownsSnap L F_in ℓ_phys σ_new σ_old v
        | loanShr _ snap =>
          cases f with | none | parked | shr _ => rfl | sub F_in =>
            dsimp only [AbsProjEntry.substSymB, absEntryResFracVal]; split
            · rfl
            · exact os_valResFracSum_substSymB ownsSnap L F_in ℓ_phys σ_new σ_old snap
        | _ => cases f <;> rfl
  exact ⟨h1, hpb, h3, h4⟩

theorem os_substSymB_containsLoan (σ_new σ_old : SymId) (ℓ : LLBC.Loan) :
    ∀ v : SymVal, v.containsLoan ℓ = true → (v.substSymB σ_new σ_old).containsLoan ℓ = true := by
  intro v; induction v using SymVal.ind with
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => simp [SymVal.substSymB]
  | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; simp only [SymVal.substSymB, SymVal.containsLoan, Bool.or_eq_true] at h ⊢; exact h.imp id ih
  | box _ ih => intro h; simp only [SymVal.containsLoan] at h; simpa [SymVal.substSymB, SymVal.containsLoan] using ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    simp only [SymVal.substSymB, os_map_attach_substSymB, SymVal.containsLoan,
      List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
    exact ⟨_, ⟨f, hf, rfl⟩, ih f hf hcf⟩
  | _ => intro h; simp [SymVal.containsLoan] at h

theorem os_substSymB_containsSym (σ_new σ_old : SymId) (σ : SymId) :
    ∀ v : SymVal, v.containsSym σ = true →
      σ = σ_old ∨ (v.substSymB σ_new σ_old).containsSym σ = true := by
  intro v; induction v using SymVal.ind with
  | sym _ _ => intro h; right; simpa [SymVal.substSymB, SymVal.containsSym] using h
  | symB σ' _ =>
    intro h; simp only [SymVal.containsSym, beq_iff_eq] at h; subst h
    by_cases ho : σ = σ_old
    · exact Or.inl ho
    · right; simp [SymVal.substSymB, SymVal.containsSym, beq_false_of_ne ho]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; simp only [SymVal.containsSym] at h
    exact (ih h).imp id fun h' => by simpa [SymVal.substSymB, SymVal.containsSym] using h'
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h; simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hcf⟩
    refine (ih f hf hcf).imp id fun h' => ?_
    simp only [SymVal.substSymB, os_map_attach_substSymB, SymVal.containsSym,
      List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
    exact ⟨_, ⟨f, hf, rfl⟩, h'⟩
  | _ => intro h; simp [SymVal.containsSym] at h

theorem os_substSymB_containsLoanShr_res (σ_new σ_old : SymId) (ℓ : LLBC.Loan) :
    ∀ v : SymVal,
      (v.containsLoanShr ℓ = true → (v.substSymB σ_new σ_old).containsLoanShr ℓ = true) ∧
      (v.containsBorrowShrRes ℓ = true → (v.substSymB σ_new σ_old).containsBorrowShrRes ℓ = true) := by
  intro v; induction v using SymVal.ind with
  | borrowShr _ _ | borrowRes _ _ => simp [SymVal.substSymB]
  | loanShr _ _ ih =>
    exact ⟨fun h => by simp only [SymVal.substSymB, SymVal.containsLoanShr, Bool.or_eq_true] at h ⊢; exact h.imp id ih.1,
           fun h => by simp only [SymVal.containsBorrowShrRes] at h; simpa [SymVal.substSymB, SymVal.containsBorrowShrRes] using ih.2 h⟩
  | box _ ih | borrowMut _ _ ih =>
    exact ⟨fun h => by simp only [SymVal.containsLoanShr] at h; simpa [SymVal.substSymB, SymVal.containsLoanShr] using ih.1 h,
           fun h => by simp only [SymVal.containsBorrowShrRes] at h; simpa [SymVal.substSymB, SymVal.containsBorrowShrRes] using ih.2 h⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    constructor <;> intro h <;>
    (simp only [SymVal.containsLoanShr, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at h;
     rcases h with ⟨f, hf, hcf⟩;
     simp only [SymVal.substSymB, os_map_attach_substSymB, SymVal.containsLoanShr, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map];
     first | exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf).1 hcf⟩ | exact ⟨_, ⟨f, hf, rfl⟩, (ih f hf).2 hcf⟩)
  | _ => simp [SymVal.containsLoanShr, SymVal.containsBorrowShrRes]

theorem os_symValCtx_extract?_substSymB_rev (σ_new σ_old : SymId) :
    ∀ (C' : SymValCtx) (v w' : SymVal),
      C'.extract? (v.substSymB σ_new σ_old) = some w' →
      ∃ (C : SymValCtx) (w : SymVal), C.extract? v = some w ∧ w' = w.substSymB σ_new σ_old := by
  have hmatch : ∀ {pre' post' : List SymVal} {fs : List SymVal} {mid' : SymVal},
      fs.map (SymVal.substSymB σ_new σ_old) = pre' ++ mid' :: post' →
      ∃ pre mid post, fs = pre ++ mid :: post ∧ pre.length = pre'.length ∧ mid' = mid.substSymB σ_new σ_old := by
    intro pre' post' fs mid' hm
    have hlen : fs.length = pre'.length + 1 + post'.length := by have hc := congrArg List.length hm; simp at hc; omega
    obtain ⟨pre, mid, post, rfl, hpre, _⟩ := ovs_list_split_append hlen
    simp only [List.map_append, List.map_cons] at hm
    obtain ⟨_, hmid, _⟩ := append_cons_inj_of_length_eq (by simp [hpre]) hm; exact ⟨pre, mid, post, rfl, hpre, hmid.symm⟩
  intro C'; induction C' with
  | hole => intro v w' h; simp only [SymValCtx.extract?_hole, Option.some.injEq] at h; exact ⟨.hole, v, rfl, h.symm⟩
  | box C' ih =>
    intro v w' h; cases v <;> simp only [SymVal.substSymB, SymValCtx.extract?] at h <;> try contradiction
    obtain ⟨C, w, hex, rfl⟩ := ih _ w' h; exact ⟨.box C, w, hex, rfl⟩
  | borrowMut ℓ' C' ih =>
    intro v w' h; cases v <;> simp only [SymVal.substSymB, SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    rename_i ℓ _ heq; obtain ⟨C, w, hex, rfl⟩ := ih _ w' h
    exact ⟨.borrowMut ℓ C, w, by simp [SymValCtx.extract?, hex], rfl⟩
  | loanShr ℓ' C' ih =>
    intro v w' h; cases v <;> simp only [SymVal.substSymB, SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    rename_i ℓ _ heq; obtain ⟨C, w, hex, rfl⟩ := ih _ w' h
    exact ⟨.loanShr ℓ C, w, by simp [SymValCtx.extract?, hex], rfl⟩
  | tuple pre' C' post' ih =>
    intro v w' h; cases v <;> simp only [SymVal.substSymB, os_map_attach_substSymB, SymValCtx.extract?, Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h <;> try contradiction
    rcases h with ⟨mid', hm, hex'⟩; obtain ⟨pre, mid, post, rfl, _, rfl⟩ := hmatch hm
    obtain ⟨C, w, hex, rfl⟩ := ih mid w' hex'; exact ⟨.tuple pre C post, w, by simp [SymValCtx.extract?, hex], rfl⟩
  | variant tyId vid disc pre' C' post' ih =>
    intro v w' h; cases v <;> simp only [SymVal.substSymB, os_map_attach_substSymB, SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ _ _ _ hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid', hm, hex'⟩; obtain ⟨pre, mid, post, rfl, _, rfl⟩ := hmatch hm
    obtain ⟨C, w, hex, rfl⟩ := ih mid w' hex'; exact ⟨.variant tyId vid disc pre C post, w, by simp [SymValCtx.extract?, hex], rfl⟩
  | array et' pre' C' post' ih =>
    intro v w' h; cases v <;> simp only [SymVal.substSymB, os_map_attach_substSymB, SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ _ heq; simp only [beq_iff_eq] at heq; subst heq
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid', hm, hex'⟩; obtain ⟨pre, mid, post, rfl, _, rfl⟩ := hmatch hm
    obtain ⟨C, w, hex, rfl⟩ := ih mid w' hex'; exact ⟨.array et' pre C post, w, by simp [SymValCtx.extract?, hex], rfl⟩
  | slice et' pre' C' post' ih =>
    intro v w' h; cases v <;> simp only [SymVal.substSymB, os_map_attach_substSymB, SymValCtx.extract?] at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ _ heq; simp only [beq_iff_eq] at heq; subst heq
    simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at h
    rcases h with ⟨mid', hm, hex'⟩; obtain ⟨pre, mid, post, rfl, _, rfl⟩ := hmatch hm
    obtain ⟨C, w, hex, rfl⟩ := ih mid w' hex'; exact ⟨.slice et' pre C post, w, by simp [SymValCtx.extract?, hex], rfl⟩

end ZeroUnfoldSubstAndSplit

end Aeneas.IrisWP


