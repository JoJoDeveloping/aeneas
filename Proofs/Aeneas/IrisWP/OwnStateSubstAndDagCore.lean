/-
  Substitutions (`substLoan`, `substSymB`) & DAG Forwarders (`aliasInnerLoan`, `mintFreshLoan`,
  `absPerm`, `splitPendingMutBorrow*`) (`Aeneas.IrisWP.OwnStateSubstAndDag`, Milestone `M47` Part 2 / Barrier `B3a`).

  Imports `OwnStateLedger` alongside `OwnStateDagCombinators` & `OwnStateDagSplitPending`
  (zero dependency on `OwnStateDagCompose` / `OwnStateDagEnd`), keeping every `.lean` file cleanly
  `≤ 2,800` LoC with `0` banned tokens and full `CharonWireCoherent` + `GAP-3` preservation.
-/
import Proofs.Aeneas.IrisWP.OwnStateLedger
import Proofs.Aeneas.IrisWP.OwnStateDagCombinators

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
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

theorem os_uniqueLoanDefs_crateStaticView (sglob : StaticGlobalEnv T GF Eff pc) {Ω : SymState}
    (h : Ω.UniqueLoanDefs) : (Ω.crateStaticView sglob).UniqueLoanDefs := by
  rw [SymState.uniqueLoanDefs_iff_atMostOneLoanDef] at h ⊢
  intro ℓ; have h0 := h ℓ
  dsimp only [SymState.AtMostOneLoanDef] at h0 ⊢
  rw [SymState.count_allLoanDefs_eq] at h0 ⊢
  simp only [crateStaticView_locals, crateStaticView_anons, crateStaticView_abs, crateStaticView_getStaticLoan?]
  by_cases hsg : sglob.entries.any (fun e => e.staticLoan == ℓ) = true <;> simp [hsg] <;> omega

theorem os_loanFresh_crateStaticView (sglob : StaticGlobalEnv T GF Eff pc) {Ω : SymState}
    {ℓ : LLBC.Loan} (h : Ω.LoanFresh ℓ) : (Ω.crateStaticView sglob).LoanFresh ℓ := by
  rw [SymState.LoanFresh_iff_not_mem_allLoans] at h ⊢
  intro hm; apply h; rw [mem_allLoans_iff_containsLoan] at hm ⊢
  rcases hm with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · rw [crateStaticView_getStaticLoan?] at h3
    by_cases hsg : sglob.entries.any (fun e => e.staticLoan == ℓ) = true
    · simp only [hsg, ↓reduceIte] at h3; exact Or.inr (Or.inr (Or.inl h3))
    · simp [hsg] at h3
  · exact Or.inr (Or.inr (Or.inr h4))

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

/-- Full-state `substLoan ℓ_new ℓ_old` preservation (`StateRelStepWithEnv.substLoan`):
    combines `InterpAbsDag_renameLoanKey`, `InterpAbsShrDag_substLoan`, `InterpAbsDag_congr_F_len`,
    `SymEnvCoherence_substLoan`, `RootLoanMapInj_substLoan`, `LocalShrLoanLedger_substLoan`,
    `StaticShrLoanReserve_substLoan`, `BoxDerefPtrCoherence_substLoan`, `OwnLocalSlots_substLoan`,
    `OwnAnonSlots_substLoan`, `ComplSymsTokBag_substLoan`, and `LoanPlaceBounds` (`rfl`). -/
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
    (hno_old_ext : ℓ_old ∈ sc.ext.mutLoans → ¬ SymHoleHostedLoanShr Ω ℓ_old ∧ ¬ SymHoleHostedLoanMut Ω ℓ_old)
    (hptr_ne : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new)
    (hfr_sb : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_new = false)
    (hfr_in : ∀ σ e v_in F_in, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      e.innerSnap? = some (v_in, F_in) → v_in.containsLoan ℓ_new = false)
    (hfr_led : ∀ e ∈ wit.ledger.entries, e.snap.containsLoan ℓ_new = false)
    (hfr_led_sb : ∀ e ∈ wit.ledger.entries, ∀ σ entry, e.snap.containsSymB σ = true →
      wit.Γ_symB.get? σ = some entry → entry.valSym.containsLoan ℓ_new = false)
    (hno_res_new : ∀ x ∈ wit.statRes.entries, x.1.1 ≠ ℓ_new)
    (habs_upd : ∀ e ∈ wit.absLedger.entries,
      (stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate (Ω.substLoan ℓ_new ℓ_old) (wit.Γ_symB.substLoan ℓ_new ℓ_old) L'
          (fun y => (wit.F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (wit.F_anon u).renameLoan ℓ_new ℓ_old)
          (fun aid => (wit.F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) e.ℓ_phys wit.complSyms =
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs e.ℓ_phys wit.complSyms) ∧
      RootShrShadowed sc.env.krate wit.S.ownsSnapFn (Ω.substLoan ℓ_new ℓ_old) (wit.Γ_symB.substLoan ℓ_new ℓ_old) L'
        (fun y => (wit.F_loc y).renameLoan ℓ_new ℓ_old) (fun u => (wit.F_anon u).renameLoan ℓ_new ℓ_old)
        (fun aid => (wit.F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old))
        (if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root) e.ℓ_phys wit.complSyms) :
    let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
    let env' := env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old
    let F_abs' : AbsId → List AbsEntryFrac := fun aid => (wit.F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit ⊢@{IProp GF}
      ∃ wit' : CharonStateWit sc γt (Ω.substLoan ℓ_new ℓ_old) env',
        ⌜wit'.L = L' ∧ wit'.Γ = wit.Γ ∧ wit'.Γ_symB = wit.Γ_symB.substLoan ℓ_new ℓ_old ∧
          wit'.S = wit.S ∧ wit'.U = wit.U ∧ wit'.loanTy? = wit.loanTy? ∧
          wit'.edges = wit.edges ∧ wit'.F_abs = F_abs' ∧ wit'.extShrRetired = wit.extShrRetired ∧
          ∃ sw_tot : LLBC.Loan → LLBC.Loan,
            Function.Injective sw_tot ∧
            (∀ ℓ, ℓ ≠ ℓ_new → wit'.slotRes (.loan (ren ℓ)) = wit.slotRes (.loan ℓ)) ∧
            (∀ σ r, wit'.slotRes (.proj σ r) = wit.slotRes (.proj σ r)) ∧
            (∀ p c i, wit'.slotRes (.edge p c i) = wit.slotRes (.edge p c i)) ∧
            (∀ o r, wit'.slotRes (.loanInner (sw_tot o) r) = wit.slotRes (.loanInner o r) ∧
              wit'.slotRes (.outerToPipe (sw_tot o) r) = wit.slotRes (.outerToPipe o r)) ∧
            (∀ x ∈ Ω.allLoans, sw_tot (env_exec.innerOrigin x) = env'.innerOrigin (ren x)) ∧
            (∀ id, wit'.ectx.innerIn id = (wit.ectx.innerIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
              wit'.ectx.innerOut id = (wit.ectx.innerOut id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
              wit'.ectx.outerPipeIn id = (wit.ectx.outerPipeIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
              wit'.ectx.outerPipeOut id = (wit.ectx.outerPipeOut id).map (fun (o, r, τ) => (sw_tot o, r, τ)))⌝ ∗
        CharonStateInterpBody sc γt γf fr (Ω.substLoan ℓ_new ℓ_old) env' wit' := by
  intro ren env' F_abs'_spec
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns⟩, #Hsglob, Hloc, Han, #Hbdp, Hdag, HshrDag, Hled, HabsLed, Hstat, Hcomp, #Hlb, Hret⟩
  have hfr_shr_res : ∀ σ e, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_new = false ∧ e.valSym.containsBorrowShrRes ℓ_new = false := fun σ e hP hg =>
    let hl := hfr_sb σ e hP hg
    ⟨Bool.eq_false_iff.mpr (fun h => by have := SymVal.containsLoan_of_containsLoanShr h; rw [hl] at this; cases this),
     Bool.eq_false_iff.mpr (fun h => by have := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hl] at this; cases this)⟩
  have hfr_in_sr : ∀ σ e v_in F_in, (Ω.containsSymB σ ∨ σ ∈ wit.complSyms) → wit.Γ_symB.get? σ = some e →
      e.innerSnap? = some (v_in, F_in) →
      v_in.containsLoanShr ℓ_new = false ∧ v_in.containsBorrowShrRes ℓ_new = false := fun σ e v F hP hg hsn =>
    let hl := hfr_in σ e v F hP hg hsn
    ⟨Bool.eq_false_iff.mpr (fun h => by have := SymVal.containsLoan_of_containsLoanShr h; rw [hl] at this; cases this),
     Bool.eq_false_iff.mpr (fun h => by have := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hl] at this; cases this)⟩
  have hloc_fr : ∀ x s, Ω.getLocal? x = some s → s.containsLoan ℓ_new = false := fun x s hx => by
    cases s with | dead _ => rfl | live v => exact Bool.eq_false_iff.mpr fun hc => hfresh (Or.inl ⟨x, v, hx, hc⟩)
  have hloc_fr_sb : ∀ x v, Ω.getLocal? x = some (.live v) → ∀ σ e, v.containsSymB σ = true →
      wit.Γ_symB.get? σ = some e → e.valSym.containsLoan ℓ_new = false := fun x v hx σ e hv =>
    hfr_sb σ e (Or.inl (Or.inl ⟨x, v, hx, hv⟩))
  have han_fr : ∀ u v, Ω.getAnon? u = some v → v.containsLoan ℓ_new = false := fun u v hu =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
  have han_fr_sb : ∀ u v, Ω.getAnon? u = some v → ∀ σ e, v.containsSymB σ = true →
      wit.Γ_symB.get? σ = some e → e.valSym.containsLoan ℓ_new = false := fun u v hu σ e hv =>
    hfr_sb σ e (Or.inl (Or.inr (Or.inl ⟨u, v, hu, hv⟩)))
  have hfresh_cv : (Ω.crateStaticView sc.sglob).LoanFresh ℓ_new := os_loanFresh_crateStaticView sc.sglob hfresh
  have hnotStat_cv : (Ω.crateStaticView sc.sglob).getStaticLoan? ℓ_old = none := by
    simp [crateStaticView_getStaticLoan?, hnotStat]
  have hcoh_pre := SymEnvCoherence_substLoan hcoh ℓ_new ℓ_old
    (os_uniqueLoanDefs_crateStaticView sc.sglob hwf.partialWF.uniqueLoanDefs)
    hfresh_cv hL_new hL_ne hnotStat_cv
    (fun σ e v hor hv hg => hfr_shr_res σ e (Or.inl (hor.elim (fun ⟨x, hx⟩ => Or.inl ⟨x, v, hx, hv⟩)
      (fun ⟨u, hu⟩ => Or.inr (Or.inl ⟨u, v, hu, hv⟩)))) hg)
  have hren_vals : (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old).vals = env_exec.vals := by
    dsimp only [SymExecEnv.renameLoanKey]; split; · rfl
    split; · rfl
    dsimp only [SymExecEnv.mintFreshLoan]; split <;> rfl
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      ((Ω.substLoan ℓ_new ℓ_old).crateStaticView sc.sglob) wit.Γ (wit.Γ_symB.substLoan ℓ_new ℓ_old) wit.S L'
      (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old) := by
    rw [crateStaticView_substLoan]
    exact
      { staticSigValid := hcoh_pre.staticSigValid, staticLoansWf := hcoh_pre.staticLoansWf
        symCoherent := fun σ τ' hc => by simpa only [hren_vals] using hcoh_pre.symCoherent σ τ' hc
        symBCoherent := fun σ τ' hc => by simpa only [hren_vals] using hcoh_pre.symBCoherent σ τ' hc
        pinCoherent := fun ℓ_r sn H a w u hr hp => by simpa only [hren_vals] using hcoh_pre.pinCoherent ℓ_r sn H a w u hr hp
        sglobCoherent := hcoh_pre.sglobCoherent
        shrLoanSnapEval := fun ℓ τ' hc => by simpa only [hren_vals] using hcoh_pre.shrLoanSnapEval ℓ τ' hc
        resLoanSnapEval := fun ℓ τ' hc => by simpa only [hren_vals] using hcoh_pre.resLoanSnapEval ℓ τ' hc }
  have hinj' : RootLoanMapInj sc.ext ((Ω.substLoan ℓ_new ℓ_old).crateStaticView sc.sglob) sc.sglob L' := by
    rw [crateStaticView_substLoan]
    exact RootLoanMapInj_substLoan hinj ℓ_new ℓ_old hL_new hL_ne hfresh_cv hnot_ext
      (fun h => hno_old_ext (h.resolve_left (by simp [hnotStat_cv])))
  obtain ⟨ledger', hsn_led, hLed⟩ := LocalShrLoanLedger_substLoan_with_snaps wit.ledger ℓ_new ℓ_old hfresh hL_new hL_ne
    hfr_shr_res hfr_in_sr hfr_led hfr_led_sb
  obtain ⟨statRes', hStat⟩ := StaticShrLoanReserve_substLoan wit.statRes ℓ_new ℓ_old hL_ne hno_res_new
  icases InterpAbsDag_renameLoanKey Ω.allLoans ℓ_new ℓ_old hfresh hL_new hL_ne hnotStat $$ Hdag with
    ⟨%slotRes', %ectx', %sw_tot, %⟨hinj_sw, hsr_loan, hsr_proj, hsr_edge, hsr_wire, hio_sw, hect_eq⟩, Hdag'⟩
  irevert Hdag'; unfold InterpAbsDag; iintro ⟨%⟨hwc', hwe', hEnv', hcoh_d', hmut_d', hsr_d', hfr_d', hio_d', hwu_d', hru_d'⟩, HdagL'⟩
  have Hdag0' : ([∗list] A ∈ (Ω.substLoan ℓ_new ℓ_old).abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs L' wit.Γ wit.Γ_symB wit.S γt
        slotRes' wit.U ectx' (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old) wit.edges A (wit.F_abs A.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L' wit.Γ wit.Γ_symB wit.S γt slotRes' wit.U ectx' wit.edges
        wit.F_abs (Ω.substLoan ℓ_new ℓ_old) (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old) := by
    iintro Hl; unfold InterpAbsDag; isplitr; · ipureintro; exact ⟨hwc', hwe', hEnv', hcoh_d', hmut_d', hsr_d', hfr_d', hio_d', hwu_d', hru_d'⟩
    · iexact Hl
  ihave Hdag0'' := Hdag0' $$ HdagL'
  let F_loc' : LocalId → BorShrFracMap := fun y => (wit.F_loc y).renameLoan ℓ_new ℓ_old
  let F_anon' : LLBC.Unnamed → BorShrFracMap := fun u => (wit.F_anon u).renameLoan ℓ_new ℓ_old
  let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun aid => (wit.shrReqs aid).map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q)
  have hfr_abs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      wit.Γ_symB.get? σ = some entry → entry.valSym.containsLoan ℓ_new = false :=
    fun A hA e he σ entry hs => hfr_sb σ entry
      (Or.inl (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, by
        cases e <;> simp [ovsAbsEntryContainsSymB, AbsProjEntry.containsSymB] at hs ⊢ <;> exact hs⟩⟩)))
  have hfr_abs_in : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ entry v_in F_in, ovsAbsEntryContainsSymB e σ = true →
      wit.Γ_symB.get? σ = some entry → entry.innerSnap? = some (v_in, F_in) → v_in.containsLoan ℓ_new = false :=
    fun A hA e he σ entry v_in F_in hs => hfr_in σ entry v_in F_in
      (Or.inl (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, by
        cases e <;> simp [ovsAbsEntryContainsSymB, AbsProjEntry.containsSymB] at hs ⊢ <;> exact hs⟩⟩)))
  ihave Hdag_ctx := InterpAbsDag_congr_ctx wit.Γ wit.Γ wit.Γ_symB (wit.Γ_symB.substLoan ℓ_new ℓ_old) wit.S wit.S
    (fun _ _ => rfl) hsr_d' $$ Hdag0''
  ihave Hdag_fin := InterpAbsDag_congr_F_len (F_abs₁ := wit.F_abs) (F_abs₂ := F_abs'_spec)
    (fun _ _ => (List.length_map _).symm) $$ Hdag_ctx
  have hshr_mem : InterpAbsShrDag sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.shrReqs wit.F_abs Ω ⊢@{IProp GF}
      ⌜∀ A ∈ Ω.abs, ∀ p ∈ wit.shrReqs A.id, ∃ snap, .loanShr p.1 snap ∈ A.entries⌝ ∗
      InterpAbsShrDag sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.shrReqs wit.F_abs Ω := by
    unfold InterpAbsShrDag; iintro ⟨%⟨h1, h2, h3⟩, Hl⟩; isplitr; · ipureintro; exact h2
    isplitr; · ipureintro; exact ⟨h1, h2, h3⟩
    iexact Hl
  icases hshr_mem $$ HshrDag with ⟨%hshr_cov, HshrDag⟩
  ihave HshrDag' := InterpAbsShrDag_substLoan ℓ_new ℓ_old hfresh hL_new hL_ne hfr_abs hfr_abs_in $$ HshrDag
  have hfr_abs_e : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsLoan ℓ_new = false := fun A hA e he =>
    Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
  let trAbs : ∀ e ∈ wit.absLedger.entries,
      AbsShrLoanLedgerEntry T GF Eff pc sc.env L' (wit.Γ_symB.substLoan ℓ_new ℓ_old) wit.S γt
        (Ω.substLoan ℓ_new ℓ_old) F_loc' F_anon' F_abs'_spec shrReqs' wit.complSyms := fun e he =>
    have hne_root : e.ℓ_root ≠ ℓ_new := fun h0 => by
      subst h0; obtain ⟨A, hA, _, snap, hs⟩ := e.hosted
      have := hfr_abs_e A hA (.loanShr e.ℓ_root snap) hs; simp [AbsProjEntry.containsLoan] at this
    have hhost' : ∃ A' ∈ (Ω.substLoan ℓ_new ℓ_old).abs, A'.id = e.aid ∧
        ∃ snap : SymVal, .loanShr (if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root) snap ∈ A'.entries := by
      obtain ⟨A, hA, hid, snap, hs⟩ := e.hosted
      exact ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, hid, snap.substLoan ℓ_new ℓ_old,
        List.mem_map.mpr ⟨.loanShr e.ℓ_root snap, hs, rfl⟩⟩
    { aid := e.aid, ℓ_root := if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root
      ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, q_tot := e.q_tot, hosted := hhost'
      hL := (osib_substLoan_loan_eq hL_new hL_ne hne_root).trans e.hL, hS := e.hS
      hq_tot := ⟨fun A' hA' hid hc => by
          simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩; exact e.hq_tot.1 A hA hid hc,
        fun A' hA' hid hc => by
          simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
          have hno : ∀ p ∈ wit.shrReqs e.aid, p.1 ≠ ℓ_new := fun p hp => by
            obtain ⟨sn, hsn⟩ := hshr_cov A hA p (hid ▸ hp)
            have := hfr_abs_e A hA _ hsn; simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this; exact this.1.symm
          rw [os_shrReqsLookup_substLoan ℓ_new ℓ_old (wit.shrReqs e.aid) hno e.ℓ_root hne_root]; exact e.hq_tot.2 A hA hid hc⟩
      hsum := by rw [(habs_upd e he).1]; exact e.hsum
      hshadow := (habs_upd e he).2 }
  let absEntries' := wit.absLedger.entries.attach.map fun p => trAbs p.1 p.2
  have hndAbs' : (absEntries'.map (·.ℓ_root)).Nodup := by
    have hmap : absEntries'.map (·.ℓ_root) = (wit.absLedger.entries.map (·.ℓ_root)).map fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ := by
      dsimp only [absEntries']; rw [List.map_map, List.map_map]
      suffices h : ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms))
          (tx : ∀ e ∈ xs, AbsShrLoanLedgerEntry T GF Eff pc sc.env L' (wit.Γ_symB.substLoan ℓ_new ℓ_old) wit.S γt
            (Ω.substLoan ℓ_new ℓ_old) F_loc' F_anon' F_abs'_spec shrReqs' wit.complSyms),
          (∀ e he, (tx e he).ℓ_root = if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root) →
          (xs.attach.map fun p => (tx p.1 p.2).ℓ_root) = xs.map fun e => if e.ℓ_root == ℓ_old then ℓ_new else e.ℓ_root from
        h wit.absLedger.entries trAbs (fun _ _ => rfl)
      intro xs; induction xs with | nil => intro _ _; rfl | cons e es ih =>
        intro tx hrt; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hrt e (.head _)]
        exact congrArg _ (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hrt x (.tail _ hx)))
    have hnd_fn : ∀ {α : Type _} {f : α → α} {xs : List α}, xs.Nodup →
        (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) → (xs.map f).Nodup := by
      intro α f xs hnd hinj; induction xs with | nil => simp | cons x xs ih =>
        rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb)⟩
        rcases List.mem_map.mp hm with ⟨y, hy, heq⟩; exact hnd.1 ((hinj y (.tail _ hy) x (.head _) heq) ▸ hy)
    rw [hmap]; refine hnd_fn wit.absLedger.nodupRoot fun a ha b hb heq => ?_
    obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp ha; obtain ⟨eb, heb, rfl⟩ := List.mem_map.mp hb
    have hnea : ea.ℓ_root ≠ ℓ_new := fun h => by
      subst h; obtain ⟨A, hA, _, sn, hs⟩ := ea.hosted; have := hfr_abs_e A hA _ hs; simp [AbsProjEntry.containsLoan] at this
    have hneb : eb.ℓ_root ≠ ℓ_new := fun h => by
      subst h; obtain ⟨A, hA, _, sn, hs⟩ := eb.hosted; have := hfr_abs_e A hA _ hs; simp [AbsProjEntry.containsLoan] at this
    by_cases h1 : ea.ℓ_root = ℓ_old <;> by_cases h2 : eb.ℓ_root = ℓ_old
    · exact h1.trans h2.symm
    · simp [h1, h2] at heq; exact absurd heq.symm hneb
    · simp [h1, h2] at heq; exact absurd heq hnea
    · simpa [h1, h2] using heq
  let absLedger' : AbsShrLoanLedger T GF Eff pc sc.env L' (wit.Γ_symB.substLoan ℓ_new ℓ_old) wit.S γt
      (Ω.substLoan ℓ_new ℓ_old) F_loc' F_anon' F_abs'_spec shrReqs' wit.complSyms :=
    { entries := absEntries', nodupRoot := hndAbs'
      covers := fun ℓ' ⟨A', hA', snap', hs'⟩ => by
        simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
        simp only [RegionAbs.substLoan, List.mem_map] at hs'; rcases hs' with ⟨e₀, he₀, heq⟩
        cases e₀ with
        | loanShr ℓ₀ snap₀ =>
          simp only [AbsProjEntry.substLoan, AbsProjEntry.loanShr.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          obtain ⟨e, he, hroot⟩ := wit.absLedger.covers ℓ₀ ⟨A, hA, snap₀, he₀⟩
          exact ⟨trAbs e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, by dsimp only [trAbs]; rw [hroot]⟩
        | _ => simp [AbsProjEntry.substLoan] at heq }
  have hAbsLed : wit.absLedger.inv ⊢@{IProp GF} absLedger'.inv := by
    unfold AbsShrLoanLedger.inv; dsimp only [absLedger', absEntries']
    suffices h : ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms))
        (tx : ∀ e ∈ xs, AbsShrLoanLedgerEntry T GF Eff pc sc.env L' (wit.Γ_symB.substLoan ℓ_new ℓ_old) wit.S γt
          (Ω.substLoan ℓ_new ℓ_old) F_loc' F_anon' F_abs'_spec shrReqs' wit.complSyms),
        (∀ e he, (tx e he).retTok = e.retTok) →
        ([∗list] e ∈ xs, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ (xs.attach.map fun p => tx p.1 p.2), e.retTok) from
      h wit.absLedger.entries trAbs (fun _ _ => rfl)
    intro xs; induction xs with | nil => intro _ _; exact .rfl | cons e es ih =>
      intro tx hrt; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
      iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨He, Hes⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [He]; · rw [hrt e (.head _)]; iexact He
      · iapply (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hrt x (.tail _ hx))); iexact Hes
  let wit' : CharonStateWit sc γt (Ω.substLoan ℓ_new ℓ_old) env' :=
    { L := L', Γ := wit.Γ, Γ_symB := wit.Γ_symB.substLoan ℓ_new ℓ_old, S := wit.S
      anonTy? := wit.anonTy?, F_loc := F_loc', F_anon := F_anon', F_abs := F_abs'_spec
      complSyms := wit.complSyms, llbcLoc := wit.llbcLoc, llbcAnon := wit.llbcAnon
      slotRes := slotRes', U := wit.U, ectx := ectx', edges := wit.edges
      shrReqs := shrReqs', loanTy? := wit.loanTy?, ledger := ledger'
      absLedger := absLedger', statRes := statRes', extShrRetired := wit.extShrRetired }
  have hwire' : CharonWireCoherent (Ω.substLoan ℓ_new ℓ_old) env'.innerOrigin ectx' := by
    have hmem_abs : ∀ B ∈ (Ω.substLoan ℓ_new ℓ_old).abs, ∃ A ∈ Ω.abs, B = A.substLoan ℓ_new ℓ_old := by
      intro B hB; simp only [SymState.substLoan, List.mem_map] at hB; rcases hB with ⟨A, hA, rfl⟩; exact ⟨A, hA, rfl⟩
    have hloan_orig : ∀ {A : RegionAbs}, A ∈ Ω.abs → ∀ {ℓ : LLBC.Loan}, A.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun {A} hA {ℓ} hl =>
      (mem_allLoans_iff_containsLoan Ω _).mpr (Or.inr (Or.inr (Or.inr ⟨_, hA, hl⟩)))
    have hio_abs_eq : ∀ {A : RegionAbs}, A ∈ Ω.abs → ∀ {ℓ : LLBC.Loan}, (A.containsLoan ℓ = true) →
        env'.innerOrigin (ren ℓ) = sw_tot (env_exec.innerOrigin ℓ) := fun {A} hA {ℓ} hl =>
      (hio_sw _ (hloan_orig hA hl)).symm
    have hreg_eq : ∀ A : RegionAbs, (A.substLoan ℓ_new ℓ_old).regions = A.regions := fun A => by
      simp [RegionAbs.substLoan]
    have hpar_eq : ∀ A : RegionAbs, (A.substLoan ℓ_new ℓ_old).parents = A.parents := fun A => by
      simp [RegionAbs.substLoan]
    have hcan_eq : ∀ A : RegionAbs, (A.substLoan ℓ_new ℓ_old).canEnd = A.canEnd := fun A => by
      simp [RegionAbs.substLoan]
    have hid_eq : ∀ A : RegionAbs, (A.substLoan ℓ_new ℓ_old).id = A.id := fun A => by
      simp [RegionAbs.substLoan]
    have hbm_rev : ∀ {A : RegionAbs}, A ∈ Ω.abs → ∀ {ℓ' v'}, AbsProjEntry.borrowMut ℓ' v' ∈ (A.substLoan ℓ_new ℓ_old).entries →
        ∃ ℓ₀ v₀, AbsProjEntry.borrowMut ℓ₀ v₀ ∈ A.entries ∧ ℓ' = ren ℓ₀ ∧ v' = v₀.substLoan ℓ_new ℓ_old := by
      intro A hA ℓ' v' hm; simp only [RegionAbs.substLoan, List.mem_map] at hm
      rcases hm with ⟨e, he, heq⟩; cases e with
      | borrowMut ℓ₀ v₀ =>
        simp only [AbsProjEntry.substLoan, AbsProjEntry.borrowMut.injEq] at heq
        exact ⟨ℓ₀, v₀, he, heq.1.symm, heq.2.symm⟩
      | _ => simp [AbsProjEntry.substLoan] at heq
    have hlm_rev : ∀ {A : RegionAbs}, A ∈ Ω.abs → ∀ {ℓ' ty'}, AbsProjEntry.loanMut ℓ' ty' ∈ (A.substLoan ℓ_new ℓ_old).entries →
        ∃ ℓ₀, AbsProjEntry.loanMut ℓ₀ ty' ∈ A.entries ∧ ℓ' = ren ℓ₀ := by
      intro A hA ℓ' ty' hm; simp only [RegionAbs.substLoan, List.mem_map] at hm
      rcases hm with ⟨e, he, heq⟩; cases e with
      | loanMut ℓ₀ ty₀ =>
        simp only [AbsProjEntry.substLoan, AbsProjEntry.loanMut.injEq] at heq
        exact ⟨ℓ₀, heq.2 ▸ he, heq.1.symm⟩
      | _ => simp [AbsProjEntry.substLoan] at heq
    have habm_ty : ∀ (v : SymVal), (v.substLoan ℓ_new ℓ_old).absBorrowMutPointeeTy? = v.absBorrowMutPointeeTy? :=
      os_absBorrowMutPointeeTy?_substLoan ℓ_new ℓ_old
    refine ⟨?_, ?_, ?_, ?_⟩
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
      rcases hdisj with ⟨P, hP, hp_par, ℓ₀, v₀, ty₀, he_p, hpt, htb, rfl, τ', hgb, hcmp⟩ |
          ⟨M, hM, hm_par, hm_rest⟩
      · have hℓ₀ : P.containsLoan ℓ₀ = true := List.any_eq_true.mpr ⟨_, he_p, by simp [AbsProjEntry.containsLoan]⟩
        exact Or.inl ⟨P.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hP, by simpa [hpar_eq] using hp_par,
          ren ℓ₀, v₀.substLoan ℓ_new ℓ_old, ty₀,
          List.mem_map.mpr ⟨.borrowMut ℓ₀ v₀, he_p, rfl⟩, by rw [habm_ty]; exact hpt, htb,
          hio_abs_eq hP hℓ₀, τ', hgb, hcmp⟩
      · refine Or.inr ⟨M.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hM, by simpa [hpar_eq] using hm_par, ?_⟩
        rcases hm_rest with hc | ⟨P_out, hPo, τ_out, hp_po, hio_po, hcmp⟩
        · exact Or.inl (by simpa [hcan_eq] using hc)
        · exact Or.inr ⟨P_out.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hPo, τ_out,
            by simpa [hid_eq, hpar_eq] using hp_po,
            by rw [hid_eq, (hect_eq P_out.id).2.1]; exact List.mem_map.mpr ⟨(o₀, r, τ_out), hio_po, rfl⟩, hcmp⟩
    · intro P' hP' o r τ hx
      obtain ⟨P, hP, rfl⟩ := hmem_abs P' hP'
      rw [hid_eq, (hect_eq P.id).2.1, List.mem_map] at hx
      rcases hx with ⟨⟨o₀, r₀, τ₀⟩, hm₀, heq⟩; cases heq
      obtain ⟨hr_mem, hr_ne, hdisj⟩ := hwire.innerOut_backed P hP o₀ r τ hm₀
      refine ⟨by simpa [hreg_eq] using hr_mem, hr_ne, ?_⟩
      rcases hdisj with ⟨A_loan, hAl, hal_par, ℓ₀, ty_in, hm_al, htb, rfl, τ', hgb, hcmp⟩ |
          ⟨M, hM, hm_par, hm_rest⟩
      · have hℓ₀ : A_loan.containsLoan ℓ₀ = true := List.any_eq_true.mpr ⟨_, hm_al, by simp [AbsProjEntry.containsLoan]⟩
        exact Or.inl ⟨A_loan.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hAl,
          by simpa [hid_eq, hpar_eq] using hal_par, ren ℓ₀, ty_in,
          List.mem_map.mpr ⟨.loanMut ℓ₀ ty_in, hm_al, rfl⟩, htb, hio_abs_eq hAl hℓ₀, τ', hgb, hcmp⟩
      · refine Or.inr ⟨M.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hM, by simpa [hpar_eq] using hm_par, ?_⟩
        rcases hm_rest with hc | ⟨C_in, hCi, τ_in, hp_ci, hii_ci, hcmp⟩
        · exact Or.inl (by simpa [hcan_eq] using hc)
        · exact Or.inr ⟨C_in.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hCi, τ_in,
            by simpa [hid_eq, hpar_eq] using hp_ci,
            by rw [hid_eq, (hect_eq C_in.id).1]; exact List.mem_map.mpr ⟨(o₀, r, τ_in), hii_ci, rfl⟩, hcmp⟩
    · intro A₁' hA₁' ℓ₁' ty₁ hm1' A₂' hA₂' ℓ₂' ty₂ hm2' heq_io r τ₁ τ₂ hg1 hg2
      obtain ⟨A₁, hA₁, rfl⟩ := hmem_abs A₁' hA₁'
      obtain ⟨A₂, hA₂, rfl⟩ := hmem_abs A₂' hA₂'
      obtain ⟨ℓ₁, hm1, rfl⟩ := hlm_rev hA₁ hm1'
      obtain ⟨ℓ₂, hm2, rfl⟩ := hlm_rev hA₂ hm2'
      have hℓ₁ : A₁.containsLoan ℓ₁ = true := List.any_eq_true.mpr ⟨_, hm1, by simp [AbsProjEntry.containsLoan]⟩
      have hℓ₂ : A₂.containsLoan ℓ₂ = true := List.any_eq_true.mpr ⟨_, hm2, by simp [AbsProjEntry.containsLoan]⟩
      rw [hio_abs_eq hA₁ hℓ₁, hio_abs_eq hA₂ hℓ₂] at heq_io
      exact hwire.loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ hm1 A₂ hA₂ ℓ₂ ty₂ hm2 (hinj_sw heq_io) r τ₁ τ₂ hg1 hg2
  have hpin_all' : AllShrRefLoansPinned (Ω.substLoan ℓ_new ℓ_old) (wit.Γ_symB.substLoan ℓ_new ℓ_old)
      wit.S L' (ledger'.entries.map (·.snap)) wit.complSyms := by
    have hL_ren : ∀ ℓ₀, ℓ₀ ≠ ℓ_new → L' (ren ℓ₀) = wit.L ℓ₀ := fun ℓ₀ hne₀ =>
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
    · have hσΩ : Ω.containsSymB σ ∨ σ ∈ wit.complSyms := hc.imp_left fun h => by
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
      refine ⟨fun ℓ' hb => ?_, fun v_in' F_in' ℓ' hsn hlr => ?_⟩
      · dsimp only [SymBValEntry.substLoan] at hb
        obtain ⟨ℓ₀, h0, rfl⟩ := osib_substLoan_containsBorrowShrRes ℓ_new ℓ_old ℓ' e.valSym hb
        have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; rw [hne_sb.2] at h0; cases h0
        rw [hL_ren ℓ₀ hne₀]; exact hpin_e.1 ℓ₀ h0
      · dsimp only [SymBValEntry.substLoan, SymBValEntry.innerSnap?] at hsn
        cases hsn₀ : e.innerSnap? with | none => rw [hsn₀] at hsn; cases hsn | some p =>
          rw [hsn₀] at hsn; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsn
          rcases hsn with ⟨rfl, _⟩
          have hne_in := hfr_in_sr σ e p.1 p.2 hσΩ hg₀ hsn₀
          rcases hlr with hl | hr
          · obtain ⟨ℓ₀, h0, rfl⟩ := osib_substLoan_containsLoanShr ℓ_new ℓ_old ℓ' p.1 hl
            have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; rw [hne_in.1] at h0; cases h0
            rw [hL_ren ℓ₀ hne₀]; exact hpin_e.2 p.1 p.2 ℓ₀ hsn₀ (Or.inl h0)
          · obtain ⟨ℓ₀, h0, rfl⟩ := osib_substLoan_containsBorrowShrRes ℓ_new ℓ_old ℓ' p.1 hr
            have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; rw [hne_in.2] at h0; cases h0
            rw [hL_ren ℓ₀ hne₀]; exact hpin_e.2 p.1 p.2 ℓ₀ hsn₀ (Or.inr h0)
    · rw [hsn_led, List.mem_map] at hsn'
      rcases hsn' with ⟨e_led, he_led, rfl⟩
      have hne_l := hfr_led e_led he_led
      rcases hlr with hl | hr
      · obtain ⟨ℓ₀, h0, rfl⟩ := osib_substLoan_containsLoanShr ℓ_new ℓ_old ℓ' e_led.snap hl
        have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; have hc := SymVal.containsLoan_of_containsLoanShr h0; rw [hne_l] at hc; cases hc
        rw [hL_ren ℓ₀ hne₀]; exact hpin_all.2.2.2.2 e_led.snap (List.mem_map_of_mem he_led) ℓ₀ (Or.inl h0)
      · obtain ⟨ℓ₀, h0, rfl⟩ := osib_substLoan_containsBorrowShrRes ℓ_new ℓ_old ℓ' e_led.snap hr
        have hne₀ : ℓ₀ ≠ ℓ_new := fun h => by subst h; have hc := SymVal.containsLoan_of_containsBorrowShrRes h0; rw [hne_l] at hc; cases hc
        rw [hL_ren ℓ₀ hne₀]; exact hpin_all.2.2.2.2 e_led.snap (List.mem_map_of_mem he_led) ℓ₀ (Or.inr h0)
  have huns' : UnsizeReadyInv sc.ctx slotRes' L' wit.U (Ω.substLoan ℓ_new ℓ_old) := by
    have hL_ren : ∀ ℓ₀, ℓ₀ ≠ ℓ_new → L' (ren ℓ₀) = wit.L ℓ₀ := fun ℓ₀ hne₀ =>
      osib_substLoan_loan_eq hL_new hL_ne hne₀
    have hall_rev : ∀ ℓ', ℓ' ∈ (Ω.substLoan ℓ_new ℓ_old).allLoans →
        ∃ ℓ₀ ∈ Ω.allLoans, ℓ' = ren ℓ₀ ∧ slotRes' (.loan (ren ℓ₀)) = wit.slotRes (.loan ℓ₀) ∧ L' (ren ℓ₀) = wit.L ℓ₀ := by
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
        have hne' : ℓ' ≠ ℓ_new := fun h => by
          subst h; exact hfresh (Or.inr (Or.inr (Or.inl hst)))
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
        ∃ ℓ₀, hasLoanMutAt Ω ℓ₀ ty' ∧ ℓ' = ren ℓ₀ ∧ L' (ren ℓ₀) = wit.L ℓ₀ := by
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
    refine ⟨fun ℓ' e₁ e₂ len hact hU heq her a₁ a₂ hlen hcast => ?_,
      fun ℓ_arr' e_arr len_arr hm_arr hU A' hA' => ?_,
      fun ℓ' e_arr len_arr n hm' hU => ?_,
      fun ℓ₁' ℓ₂' e₁ e₂ len₁ len₂ hm1 hm2 heqL => ?_⟩
    · let ⟨hact_m, ℓ_arr', e_arr, len_arr, hm_arr, heqL⟩ := hact
      obtain ⟨ℓ₀, hm₀, rfl, hsr0, hL0⟩ := hall_rev ℓ' hact_m
      obtain ⟨ℓ_arr₀, hm_arr₀, rfl, hL_arr⟩ := hmut_rev ℓ_arr' (.array e_arr len_arr) hm_arr
      rw [hsr0]; exact huns.1 ℓ₀ e₁ e₂ len ⟨hm₀, ℓ_arr₀, e_arr, len_arr, hm_arr₀, hL0.symm.trans (heqL.trans hL_arr)⟩ (hL0 ▸ hU) heq her a₁ a₂ hlen hcast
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
  iexists wit'
  isplitr
  · ipureintro; refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sw_tot, hinj_sw, hsr_loan, hsr_proj, hsr_edge, hsr_wire, hio_sw, hect_eq⟩
  isplitr; · ipureintro; exact hwf'
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns'⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]
  · iapply (OwnLocalSlots_substLoan sc.env wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
      sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ℓ_new ℓ_old hL_new hL_ne hptr_ne hloc_fr hloc_fr_sb).mpr
    iexact Hloc
  isplitl [Han]
  · iapply (OwnAnonSlots_substLoan sc.env wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon
      wit.llbcAnon Ω ℓ_new ℓ_old hL_new hL_ne han_fr han_fr_sb).mpr
    iexact Han
  isplitr; · iapply BoxDerefPtrCoherence_substLoan; iexact Hbdp
  isplitl [Hdag_fin]
  · dsimp only [wit', env']
    irevert Hdag_fin; unfold InterpAbsDag; iintro ⟨%hp_d, Hl_d⟩
    isplitr; · ipureintro; exact hp_d
    · iexact Hl_d
  isplitl [HshrDag']; · dsimp only [wit']; iexact HshrDag'
  isplitl [Hled]; · dsimp only [wit']; iapply hLed; iexact Hled
  isplitl [HabsLed]; · dsimp only [wit']; iapply hAbsLed; iexact HabsLed
  isplitl [Hstat]
  · dsimp only [wit']
    ihave Hst' := hStat $$ Hstat
    irevert Hst'; unfold StaticShrLoanReserve.inv; iintro Hst'
    iexact Hst'
  isplitl [Hcomp]
  · iapply (ComplSymsTokBag_substLoan sc.env.krate wit.Γ_symB wit.S γt wit.complSyms ℓ_new ℓ_old
      hL_new hL_ne (fun σ hσ e => hfr_shr_res σ e (Or.inr hσ))
      (fun σ hσ e v F => hfr_in_sr σ e v F (Or.inr hσ))).mpr
    iexact Hcomp
  iframe Hlb Hret

/-! #### 2.5b `substSymB` (`StateRelStepWithEnv.substSymB`) -/

private theorem os_substSymB_eq_self (σ_new σ_old : SymId) :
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

private theorem os_containsSymB_false_of_hasNoSymB :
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

private theorem os_containsSymB_list_false {σ : SymId} {fs : List SymVal}
    (h : (fs.attach.any fun f => f.val.containsSymB σ) = false) :
    ∀ f ∈ fs, f.containsSymB σ = false := by
  rw [List.any_eq_false] at h
  intro f hf; exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

private theorem os_substSymB_slice_match_iff (σ_new σ_old : SymId) (v : SymVal) (N : Nat) :
    (match v.substSymB σ_new σ_old with
      | .slice _ es => es.length = N | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False) ↔
      (match v with
      | .slice _ es => es.length = N | .sym _ _ | .symB _ _ | .ignored _ => True | _ => False) := by
  cases v <;> simp [SymVal.substSymB]

private theorem os_stripPatterns_substSymB (env : HiTypeEnv T GF Eff pc)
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
      isplit <;> iintro ⟨%e, %hg, H⟩ <;> iexists e <;> (isplitr; · { ipureintro; exact hg })
      · iapply (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl)
          (fun σ' hs' => False.elim (by rw [os_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
          (fun σ' _ hs' _ => False.elim (by rw [os_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
          (fun _ _ => rfl) (fun _ _ => rfl)).1
        iexact H
      · iapply (OwnValLoanFrac_congr_ctx env γt (fun _ _ => rfl) (fun _ _ => rfl)
          (fun σ' hs' => False.elim (by rw [os_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
          (fun σ' _ hs' _ => False.elim (by rw [os_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'] at hs'; cases hs'))
          (fun _ _ => rfl) (fun _ _ => rfl)).2
        iexact H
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
            isplit <;> iintro ⟨%v_in, %hv, H⟩ <;> iexists v_in <;> (isplitr; · { ipureintro; exact hv })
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
                iexists ℓ_w, p', v_in <;> (isplitr; · { ipureintro; exact hv }) <;> (isplitr; · iexact Ha)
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
        isplit <;> iintro ⟨%u_s, %hv, H⟩ <;> iexists u_s <;> (isplitr; · { ipureintro; exact hv })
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
    split; · rfl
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
    split; · rfl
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
    split; · rfl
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
          | none | shr _ => cases v <;> rfl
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
          cases f with | none | shr _ => rfl | sub F_in =>
            dsimp only [AbsProjEntry.substSymB, absEntryFracVal]; split; · rfl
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
          | none | shr _ => cases v <;> rfl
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
          cases f with | none | shr _ => rfl | sub _ =>
            dsimp only [AbsProjEntry.substSymB, absEntrySymBShrFracVal]; split; · rfl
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
          | none | shr _ => cases v <;> rfl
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
          cases f with | none | shr _ => rfl | sub F_in =>
            dsimp only [AbsProjEntry.substSymB, absEntryResFracVal]; split; · rfl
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
