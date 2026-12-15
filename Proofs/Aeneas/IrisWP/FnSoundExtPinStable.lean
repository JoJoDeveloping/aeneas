/-
  Wave-3C Phase-2 Concrete `CharonExtPinHook` Step-Stability Module
  (`Aeneas.IrisWP.FnSoundExtPinStable`, Milestone `M64` Companion / Phase 2).

  Discharges all concrete `charonExtPinHook` stability obligations across `SymEval`,
  `EvalRval` (`unsizeArrayMut`), `Reorg` (`M48..M52`), and all 25 `StateRel` rules (`M53..M56`)
  with **zero** unproved assumption bundles and **zero** banned tokens:
  - **Section 0 (`PureStepLemmas`)**: Pure list/zip-splice helpers and entry-shape invariants for
    `valToAbsEntries?`, `ToAbs`, `splitPendingByTy{,Dag}`, `splitProj*Entry?`, `MergeAbs`,
    `ReleaseAbsEntriesSyms`, and `SymLoanTarget.replaceWithVal?`.
  - **Section 1 (`ExtPinStepHelpers`)**: `CharonExtPinInvData` preservation theorems:
    `of_endShrLoanAbs`, `of_endMutLoanAbs`, `of_splitProj`, `of_expandSymB`,
    `of_expandAdt`, `of_splitPending`, `of_endAbs`, and `of_mergeAbs`.
  - **Section 2 (`ConcreteHookStability`)**: Top-level stability instances for `charonExtPinHook`:
    `charonExtPinHook_exprStable`, `charonExtPinHook_unsizeMutStable`,
    `charonExtPinHook_reorgStable`, `charonExtPinHook_endAbsStable`,
    `charonExtPinHook_joinStable`, `charonExtPinHook_stateRelStable`, and
    `charonExtPinHook_mergeStable`.
  - **Section 3 (`SanityCanaries`)**: Silent kernel sanity canaries.
-/
import Proofs.Aeneas.IrisWP.FnSoundInitAndFinalCore
import Proofs.Aeneas.IrisWP.EvalPlaceAndOpSoundCore
import Proofs.Aeneas.IrisWP.EvalRvalSoundCore
import Proofs.Aeneas.IrisWP.ReorgSoundEndAbsInst
import Proofs.Aeneas.IrisWP.StateRelSoundInst

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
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

/-! ## Section 0: Pure List, Zip-Splice, & Entry-Shape Helpers -/

section PureStepLemmas

private def IsExtTargetEntry (e : AbsProjEntry) : Prop :=
  (∃ ℓ τ, e = .borrowMut ℓ (.ignored τ)) ∨
  (∃ ℓ τ, e = .borrowShr ℓ τ) ∨
  (∃ σ τ R, e = .projBorrows σ τ R) ∨
  (∃ σ τ R b, e = .symProj σ τ R b)

private theorem feps_mem_set_pres {α : Type} :
    ∀ {xs : List α} {idx : Nat} {x' x : α},
      xs[idx]? ≠ some x → x ∈ xs → x ∈ xs.set idx x'
  | [], _, _, _, _, hm => by cases hm
  | _ :: _, 0, _, _, hne, hm => by
    simp only [List.getElem?_cons_zero] at hne
    rcases List.mem_cons.mp hm with rfl | htl
    · exact absurd rfl hne
    · exact List.mem_cons_of_mem _ htl
  | _ :: _, _ + 1, _, _, hne, hm => by
    simp only [List.getElem?_cons_succ] at hne
    rcases List.mem_cons.mp hm with rfl | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (feps_mem_set_pres hne htl)

private theorem feps_mem_of_mem_set {α : Type} :
    ∀ {xs : List α} {idx : Nat} {x' y : α},
      y ∈ xs.set idx x' → y = x' ∨ y ∈ xs
  | [], _, _, _, hm => Or.inr hm
  | _ :: _, 0, _, _, hm => by
    rcases List.mem_cons.mp hm with rfl | htl
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ htl)
  | x₀ :: _, _ + 1, _, _, hm => by
    rcases List.mem_cons.mp hm with rfl | htl
    · exact Or.inr List.mem_cons_self
    · exact (feps_mem_of_mem_set htl).imp id (List.mem_cons_of_mem x₀)

private theorem feps_mem_set_self {α : Type} :
    ∀ {xs : List α} {idx : Nat} {e₀ : α} (x' : α),
      xs[idx]? = some e₀ → x' ∈ xs.set idx x'
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, _, _ => List.mem_cons_self
  | _ :: _, _ + 1, _, x', h => by
    simp only [List.getElem?_cons_succ] at h
    exact List.mem_cons_of_mem _ (feps_mem_set_self x' h)

private theorem feps_zip_set_pres {α β : Type} :
    ∀ {xs : List α} {fs : List β} {idx : Nat} {x' x : α} {y : β},
      xs[idx]? ≠ some x → (x, y) ∈ xs.zip fs → (x, y) ∈ (xs.set idx x').zip fs
  | [], _, _, _, _, _, _, hz => by cases hz
  | _ :: _, [], _, _, _, _, _, hz => by cases hz
  | _ :: _, _ :: _, 0, _, _, _, hne, hz => by
    simp only [List.getElem?_cons_zero] at hne
    simp only [List.set_cons_zero, List.zip_cons_cons, List.mem_cons] at hz ⊢
    rcases hz with heq | htl
    · exact absurd (congrArg some (Prod.mk.inj heq).1.symm) hne
    · exact Or.inr htl
  | _ :: _, _ :: _, _ + 1, _, _, _, hne, hz => by
    simp only [List.getElem?_cons_succ] at hne
    simp only [List.set_cons_succ, List.zip_cons_cons, List.mem_cons] at hz ⊢
    exact hz.imp id (feps_zip_set_pres hne)

private theorem feps_mem_take_append_drop_of_ne {α : Type} :
    ∀ {xs : List α} {idx : Nat} {e₀ x : α} (es : List α),
      xs[idx]? = some e₀ → x ∈ xs → x ≠ e₀ →
      x ∈ xs.take idx ++ es ++ xs.drop (idx + 1)
  | [], _, _, _, _, hget, _, _ => by simp at hget
  | _ :: _, 0, _, _, _, hget, hm, hne => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
    rcases List.mem_cons.mp hm with rfl | htl
    · exact absurd rfl hne
    · simp [htl]
  | _ :: _, _ + 1, _, _, es, hget, hm, hne => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    rcases List.mem_cons.mp hm with rfl | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (feps_mem_take_append_drop_of_ne es hget htl hne)

private theorem feps_mem_of_mem_take_append_drop {α : Type} {xs es : List α} {idx : Nat} {y : α}
    (hm : y ∈ xs.take idx ++ es ++ xs.drop (idx + 1)) : y ∈ xs ∨ y ∈ es := by
  rcases List.mem_append.mp hm with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · exact Or.inl (List.mem_of_mem_take h1a)
    · exact Or.inr h1b
  · exact Or.inl (List.mem_of_mem_drop h2)

private theorem feps_zip_splice_pres {α β : Type} :
    ∀ (pre suf repl : List α) (e : α) (fs : List β) (f_fill : β) {x : α} {y : β},
      x ≠ e →
      (x, y) ∈ (pre ++ [e] ++ suf).zip fs →
      (x, y) ∈ (pre ++ repl ++ suf).zip
        (fs.take pre.length ++ List.replicate repl.length f_fill ++ fs.drop (pre.length + 1))
  | [], _, _, _, [], _, _, _, _, hz => by simp at hz
  | [], suf, repl, _, _ :: fs, f_fill, _, _, hne, hz => by
    simp only [List.nil_append, List.singleton_append, List.zip_cons_cons, List.mem_cons] at hz
    rcases hz with heq | htl
    · exact absurd (Prod.mk.inj heq).1 hne
    · simp only [List.length_nil, List.take_zero, List.nil_append, Nat.zero_add,
        List.drop_succ_cons, List.drop_zero]
      rw [List.zip_append (by simp)]
      exact List.mem_append_right _ htl
  | _ :: _, _, _, _, [], _, _, _, _, hz => by simp at hz
  | _ :: pre, suf, repl, e, _ :: fs, f_fill, _, _, hne, hz => by
    simp only [List.cons_append, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
      List.zip_cons_cons, List.mem_cons] at hz ⊢
    exact hz.imp id (feps_zip_splice_pres pre suf repl e fs f_fill hne)

private theorem feps_zip_expandProjEntriesF_pres
    (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac) {e : AbsProjEntry} {f : AbsEntryFrac},
      pred e = false → (e, f) ∈ es.zip fs →
      (e, f) ∈ (es.flatMap fun x => if pred x then rep x else [x]).zip
        (expandProjEntriesF pred rep es fs)
  | [], _, _, _, _, hz => by cases hz
  | _ :: _, [], _, _, _, hz => by cases hz
  | e₀ :: es, f₀ :: fs, e, f, hpe, hz => by
    simp only [List.zip_cons_cons, List.mem_cons] at hz
    simp only [List.flatMap_cons, expandProjEntriesF]
    have hlen : (if pred e₀ then rep e₀ else [e₀]).length =
        (if pred e₀ then (rep e₀).map (fun _ => AbsEntryFrac.none) else [f₀]).length := by
      cases pred e₀ <;> simp
    rw [List.zip_append hlen]
    rcases hz with heq | htl
    · cases heq; simp [hpe]
    · exact List.mem_append_right _ (feps_zip_expandProjEntriesF_pres pred rep es fs hpe htl)

mutual
  private theorem feps_valToAbsEntries_no_projLoan :
      ∀ (v : SymVal) {es : List AbsProjEntry},
        valToAbsEntries? v = some es →
        ∀ e ∈ es, ∀ σ ty R, e ≠ .projLoans σ ty R ∧ ∀ b, e ≠ .symProj σ ty R b
    | .bool _, _, h | .int _ _, _, h | .char _, _, h | .fnDef _, _, h | .boxDerefPtr _ _, _, h
    | .bot _, _, h | .sym _ _, _, h | .ignored _, _, h | .borrowFake _, _, h => by
      rw [valToAbsEntries?] at h; simp only [Option.some.injEq] at h; subst h; intro _ hm; cases hm
    | .loanMut _ _, _, h | .borrowMut _ _, _, h | .loanShr _ _, _, h | .borrowShr _ _, _, h => by
      rw [valToAbsEntries?] at h; simp only [Option.some.injEq] at h; subst h
      intro e hm _ _ _; simp only [List.mem_singleton] at hm; subst hm; exact ⟨by simp, fun _ => by simp⟩
    | .symB _ _, _, h => by
      rw [valToAbsEntries?] at h
      split at h <;> simp only [Option.some.injEq] at h <;> subst h
      · intro _ hm; cases hm
      · intro e hm _ _ _; simp only [List.mem_singleton] at hm; subst hm; exact ⟨by simp, fun _ => by simp⟩
    | .box inner, _, h => by
      rw [valToAbsEntries?] at h; exact feps_valToAbsEntries_no_projLoan inner h
    | .tuple fs, _, h | .variant _ _ _ fs, _, h | .array _ fs, _, h | .slice _ fs, _, h => by
      rw [valToAbsEntries?] at h; exact feps_valListToAbsEntries_no_projLoan fs h
    | .borrowRes _ _, _, h => by rw [valToAbsEntries?] at h; cases h

  private theorem feps_valListToAbsEntries_no_projLoan :
      ∀ (vs : List SymVal) {es : List AbsProjEntry},
        valListToAbsEntries? vs = some es →
        ∀ e ∈ es, ∀ σ ty R, e ≠ .projLoans σ ty R ∧ ∀ b, e ≠ .symProj σ ty R b
    | [], _, h => by
      rw [valListToAbsEntries?] at h; simp only [Option.some.injEq] at h; subst h; intro _ hm; cases hm
    | x :: xs, _, h => by
      rw [valListToAbsEntries?] at h
      simp only [bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨ex, hx, exs, hxs, hret⟩
      cases hret
      intro e hm σ ty R
      rcases List.mem_append.mp hm with h1 | h2
      · exact feps_valToAbsEntries_no_projLoan x hx e h1 σ ty R
      · exact feps_valListToAbsEntries_no_projLoan xs hxs e h2 σ ty R
end

mutual
  private theorem feps_toAbs_no_projLoan {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {v : SymVal} {As : List RegionAbs},
        ToAbs krate opaqueAdts v As →
        ∀ A ∈ As, A.canEnd = true ∧
          ∀ e ∈ A.entries, ∀ σ ty R, e ≠ .projLoans σ ty R ∧ ∀ b, e ≠ .symProj σ ty R b
    | _, _, .empty _ | _, _, .borrowFake _ => fun _ hm => by cases hm
    | _, _, .container _ h => feps_toAbsList_no_projLoan h
    | _, _, .box h => feps_toAbs_no_projLoan h
    | _, _, .sharedBorrow _ _ _ _ _ | _, _, .sharedLoan _ _ _ _ _ _ | _, _, .mutLoan _ _ _ _ _ =>
      fun A hm => by
        simp only [List.mem_singleton] at hm; subst hm
        exact ⟨rfl, fun e he _ _ _ => by simp only [List.mem_singleton] at he; subst he; exact ⟨by simp, fun _ => by simp⟩⟩
    | _, _, .mutBorrow _ _ _ hinner _ _ _ =>
      let ih := feps_toAbs_no_projLoan hinner
      fun A hm => by
        simp only [List.mem_singleton] at hm; subst hm
        refine ⟨rfl, fun e he σ ty R => ?_⟩
        rcases List.mem_cons.mp he with rfl | htl
        · exact ⟨by simp, fun _ => by simp⟩
        · obtain ⟨B, hB, heB⟩ := List.mem_flatMap.mp htl
          exact (ih B hB).2 e heB σ ty R
    | _, _, .symB _ _ _ _ _ _ _ =>
      fun A hm => by
        simp only [List.mem_singleton] at hm; subst hm
        refine ⟨rfl, fun e he _ _ _ => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        exact ⟨by simp, fun _ => by simp⟩

  private theorem feps_toAbsList_no_projLoan {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {fs : List SymVal} {As : List RegionAbs},
        ToAbsList krate opaqueAdts fs As →
        ∀ A ∈ As, A.canEnd = true ∧
          ∀ e ∈ A.entries, ∀ σ ty R, e ≠ .projLoans σ ty R ∧ ∀ b, e ≠ .symProj σ ty R b
    | _, _, .nil => fun _ hm => by cases hm
    | _, _, .cons hd tl _ =>
      let ih1 := feps_toAbs_no_projLoan hd
      let ih2 := feps_toAbsList_no_projLoan tl
      fun A hm => (List.mem_append.mp hm).elim (ih1 A) (ih2 A)
end

private theorem feps_splitPendingByTy_no_projLoan (R : List RegionVar)
    (v : SymVal) (ty : SymTy) {e : AbsProjEntry}
    (hmem : e ∈ (splitPendingByTy R v ty).2) :
    ∀ σ τ R', e ≠ .projLoans σ τ R' ∧ ∀ b, e ≠ .symProj σ τ R' b := by
  cases v with
  | tuple vs =>
    cases ty with
    | tuple ts =>
      rw [splitPendingByTy] at hmem
      simp only [List.mem_flatten, List.mem_map] at hmem
      rcases hmem with ⟨es, ⟨⟨_, _⟩, ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, _, heq⟩, hmk⟩, hm⟩
      have hsub : (splitPendingByTy R vᵢ tᵢ).2 = es := (congrArg Prod.snd heq).trans hmk
      have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      exact feps_splitPendingByTy_no_projLoan R vᵢ tᵢ (hsub ▸ hm)
    | _ => simp [splitPendingByTy] at hmem
  | box w =>
    cases ty with
    | box ty' =>
      rw [splitPendingByTy] at hmem
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      exact feps_splitPendingByTy_no_projLoan R w ty' hmem
    | _ => simp [splitPendingByTy] at hmem
  | array elemTy vs =>
    cases ty with
    | array ty' _ =>
      rw [splitPendingByTy] at hmem
      simp only [List.mem_flatten, List.mem_map] at hmem
      rcases hmem with ⟨es, ⟨⟨_, _⟩, ⟨⟨vᵢ, hv⟩, _, heq⟩, hmk⟩, hm⟩
      have hsub : (splitPendingByTy R vᵢ ty').2 = es := (congrArg Prod.snd heq).trans hmk
      have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      exact feps_splitPendingByTy_no_projLoan R vᵢ ty' (hsub ▸ hm)
    | _ => simp [splitPendingByTy] at hmem
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      rw [splitPendingByTy] at hmem
      simp only [List.mem_flatten, List.mem_map] at hmem
      rcases hmem with ⟨es, ⟨⟨_, _⟩, ⟨⟨vᵢ, hv⟩, _, heq⟩, hmk⟩, hm⟩
      have hsub : (splitPendingByTy R vᵢ ty').2 = es := (congrArg Prod.snd heq).trans hmk
      have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      exact feps_splitPendingByTy_no_projLoan R vᵢ ty' (hsub ▸ hm)
    | _ => simp [splitPendingByTy] at hmem
  | borrowMut ℓ' w =>
    cases ty with
    | ref _ ty' k =>
      cases k with
      | Shared => simp [splitPendingByTy] at hmem
      | Mut =>
        simp only [splitPendingByTy] at hmem
        split at hmem
        · simp only [List.mem_singleton] at hmem; subst hmem; exact fun _ _ _ => ⟨by simp, fun _ => by simp⟩
        · have : sizeOf w < sizeOf (SymVal.borrowMut ℓ' w) := by simp_wf; omega
          exact feps_splitPendingByTy_no_projLoan R w ty' hmem
    | _ => simp [splitPendingByTy] at hmem
  | borrowShr _ _ =>
    cases ty with
    | ref _ _ k =>
      cases k with
      | Mut => simp [splitPendingByTy] at hmem
      | Shared =>
        rw [splitPendingByTy] at hmem
        split at hmem
        · simp only [List.mem_singleton] at hmem; subst hmem; exact fun _ _ _ => ⟨by simp, fun _ => by simp⟩
        · cases hmem
    | _ => simp [splitPendingByTy] at hmem
  | symB _ _ =>
    rw [splitPendingByTy] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem; exact fun _ _ _ => ⟨by simp, fun _ => by simp⟩
    · cases hmem
  | bool _ | int _ _ | char _ | fnDef _ | variant _ _ _ _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    simp [splitPendingByTy] at hmem
termination_by sizeOf v

private theorem feps_splitPendingByTyDag_no_projLoan (R : List RegionVar)
    (v : SymVal) (ty : SymTy) {e : AbsProjEntry}
    (hmem : e ∈ (splitPendingByTyDag R v ty).2) :
    ∀ σ τ R', e ≠ .projLoans σ τ R' ∧ ∀ b, e ≠ .symProj σ τ R' b := by
  cases v with
  | tuple vs =>
    cases ty with
    | tuple ts =>
      rw [splitPendingByTyDag] at hmem
      simp only [List.mem_flatten, List.mem_map] at hmem
      rcases hmem with ⟨es, ⟨⟨_, _⟩, ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, _, heq⟩, hmk⟩, hm⟩
      have hsub : (splitPendingByTyDag R vᵢ tᵢ).2 = es := (congrArg Prod.snd heq).trans hmk
      have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      exact feps_splitPendingByTyDag_no_projLoan R vᵢ tᵢ (hsub ▸ hm)
    | _ => simp [splitPendingByTyDag] at hmem
  | box w =>
    cases ty with
    | box ty' =>
      rw [splitPendingByTyDag] at hmem
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      exact feps_splitPendingByTyDag_no_projLoan R w ty' hmem
    | _ => simp [splitPendingByTyDag] at hmem
  | array elemTy vs =>
    cases ty with
    | array ty' _ =>
      rw [splitPendingByTyDag] at hmem
      simp only [List.mem_flatten, List.mem_map] at hmem
      rcases hmem with ⟨es, ⟨⟨_, _⟩, ⟨⟨vᵢ, hv⟩, _, heq⟩, hmk⟩, hm⟩
      have hsub : (splitPendingByTyDag R vᵢ ty').2 = es := (congrArg Prod.snd heq).trans hmk
      have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      exact feps_splitPendingByTyDag_no_projLoan R vᵢ ty' (hsub ▸ hm)
    | _ => simp [splitPendingByTyDag] at hmem
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      rw [splitPendingByTyDag] at hmem
      simp only [List.mem_flatten, List.mem_map] at hmem
      rcases hmem with ⟨es, ⟨⟨_, _⟩, ⟨⟨vᵢ, hv⟩, _, heq⟩, hmk⟩, hm⟩
      have hsub : (splitPendingByTyDag R vᵢ ty').2 = es := (congrArg Prod.snd heq).trans hmk
      have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      exact feps_splitPendingByTyDag_no_projLoan R vᵢ ty' (hsub ▸ hm)
    | _ => simp [splitPendingByTyDag] at hmem
  | borrowMut ℓ' w =>
    cases ty with
    | ref _ ty' k =>
      cases k with
      | Shared => simp [splitPendingByTyDag] at hmem
      | Mut =>
        rw [splitPendingByTyDag] at hmem; dsimp only at hmem
        have : sizeOf w < sizeOf (SymVal.borrowMut ℓ' w) := by simp_wf; omega
        split at hmem
        · rcases List.mem_append.mp hmem with hhd | htl
          · simp only [List.mem_singleton] at hhd; subst hhd; exact fun _ _ _ => ⟨by simp, fun _ => by simp⟩
          · exact feps_splitPendingByTyDag_no_projLoan R w ty' htl
        · exact feps_splitPendingByTyDag_no_projLoan R w ty' hmem
    | _ => simp [splitPendingByTyDag] at hmem
  | borrowShr _ _ =>
    cases ty with
    | ref _ _ k =>
      cases k with
      | Mut => simp [splitPendingByTyDag] at hmem
      | Shared =>
        rw [splitPendingByTyDag] at hmem
        split at hmem
        · simp only [List.mem_singleton] at hmem; subst hmem; exact fun _ _ _ => ⟨by simp, fun _ => by simp⟩
        · cases hmem
    | _ => simp [splitPendingByTyDag] at hmem
  | symB _ _ =>
    rw [splitPendingByTyDag] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem; exact fun _ _ _ => ⟨by simp, fun _ => by simp⟩
    · cases hmem
  | bool _ | int _ _ | char _ | fnDef _ | variant _ _ _ _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    simp [splitPendingByTyDag] at hmem
termination_by sizeOf v

private def fepsPlugEntry? (e₀ : AbsProjEntry) (v' : SymVal) : Option AbsProjEntry :=
  match e₀, v' with
  | .loanMut _ _, .loanMut ℓ' ty' => some (.loanMut ℓ' ty')
  | .borrowMut _ _, .borrowMut ℓ' val' => some (.borrowMut ℓ' val')
  | .loanShr _ _, .loanShr ℓ' snap' => some (.loanShr ℓ' snap')
  | .borrowShr _ _, .borrowShr ℓ' ty' => some (.borrowShr ℓ' ty')
  | _, _ => none

/-- Non-top-level `SymLoanTarget.replaceWithVal?` (`C ≠ .hole` on `.absHole`) preserves
    `staticLoans`, abstraction IDs, `canEnd`, `regions`, `.borrowShr` zip pairs, `.projBorrows`,
    `.symProj`, `.loanShr` loan IDs, and introduces no `.projLoans`/`.symProj`; when the read
    target value is not `.ignored _`, all `IsExtTargetEntry` entries are preserved. -/
private theorem feps_nonTopReplace_spec {Ω Ω₁ : SymState} {t : SymLoanTarget} {w : SymVal}
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hupd : t.replaceWithVal? Ω w = some Ω₁) :
    Ω₁.staticLoans = Ω.staticLoans ∧
    Ω₁.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id ∧
    (∀ B ∈ Ω.abs, ∃ B' ∈ Ω₁.abs,
      B'.id = B.id ∧ B'.canEnd = B.canEnd ∧ B'.regions = B.regions ∧
      (∀ (fs : List AbsEntryFrac) ℓ₀ τ₀ q₀,
        (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip fs → (.borrowShr ℓ₀ τ₀, q₀) ∈ B'.entries.zip fs) ∧
      (∀ ℓ sn, .loanShr ℓ sn ∈ B.entries → ∃ sn', .loanShr ℓ sn' ∈ B'.entries) ∧
      ((∃ v_rd, t.read? Ω = some v_rd ∧ ∀ τ', v_rd ≠ .ignored τ') →
        ∀ x ∈ B.entries, IsExtTargetEntry x → x ∈ B'.entries)) ∧
    (∀ B' ∈ Ω₁.abs, ∃ B ∈ Ω.abs,
      B'.id = B.id ∧ B'.canEnd = B.canEnd ∧
      (∀ e' ∈ B'.entries, ∀ σ ty R,
        (e' = .projLoans σ ty R ∨ ∃ b, e' = .symProj σ ty R b) → e' ∈ B.entries)) := by
  refine ⟨t.replaceWithVal?_staticLoans_eq hupd, ?_⟩
  cases t with
  | symHole h =>
    have habs : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd
    exact ⟨congrArg (List.map RegionAbs.id) habs,
      fun B hB => ⟨B, habs ▸ hB, rfl, rfl, rfl, fun _ _ _ _ hz => hz,
        fun ℓ sn hm => ⟨sn, hm⟩, fun _ _ hm _ => hm⟩,
      fun B' hB' => ⟨B', habs ▸ hB', rfl, rfl, fun _ hm _ _ _ _ => hm⟩⟩
  | absHole aid idx C =>
    have hCne : C ≠ .hole := hnonHole aid idx C rfl
    have hu_aid : Ω.UniqueAbsAt aid := huniq aid rfl
    dsimp only [SymLoanTarget.replaceWithVal?] at hupd
    cases hfa : Ω.findAbs? aid with
    | none => simp [hfa] at hupd
    | some A =>
      simp only [hfa] at hupd
      cases hget : A.entries[idx]? with
      | none => simp [hget] at hupd
      | some e₀ =>
        simp only [hget] at hupd
        cases hlv : e₀.loanVal? with
        | none => simp [hlv] at hupd
        | some v_root =>
          simp only [hlv] at hupd
          cases hex : (C.extract? v_root).isSome with
          | false => simp [hex] at hupd
          | true =>
            simp only [hex, ↓reduceIte] at hupd
            have ⟨e', he'?, hΩ₁⟩ : ∃ e' : AbsProjEntry,
                fepsPlugEntry? e₀ (C.plug w) = some e' ∧
                Ω₁ = Ω.updateAbsEntries aid (A.entries.set idx e') := by
              cases C <;> try exact absurd rfl hCne
              all_goals
                simp only [Option.map_eq_some_iff] at hupd
                rcases hupd with ⟨e', heq1, heq2⟩
                exact ⟨e', heq1, heq2.symm⟩
            subst hΩ₁
            have hnot_bs : ∀ ℓ₀ τ₀, A.entries[idx]? ≠ some (.borrowShr ℓ₀ τ₀) := fun ℓ₀ τ₀ hg => by
              have he0 : e₀ = .borrowShr ℓ₀ τ₀ := Option.some.inj (hget.symm.trans hg)
              subst he0; dsimp only [AbsProjEntry.loanVal?] at hlv; injection hlv with hr; subst hr
              cases C <;> simp [SymValCtx.extract?] at hex hCne
            have hnot_pb : ∀ σ τ R, A.entries[idx]? ≠ some (.projBorrows σ τ R) := fun _ _ _ hg => by
              have he0 := Option.some.inj (hget.symm.trans hg); subst he0; simp [AbsProjEntry.loanVal?] at hlv
            have hnot_sp : ∀ σ τ R b, A.entries[idx]? ≠ some (.symProj σ τ R b) := fun _ _ _ _ hg => by
              have he0 := Option.some.inj (hget.symm.trans hg); subst he0; simp [AbsProjEntry.loanVal?] at hlv
            have he'_not_proj : ∀ σ ty R, e' ≠ .projLoans σ ty R ∧ ∀ b, e' ≠ .symProj σ ty R b := by
              have he'' : fepsPlugEntry? e₀ (C.plug w) = some e' := he'?
              generalize C.plug w = v' at he''
              cases e₀ <;> cases v' <;> simp [fepsPlugEntry?] at he''
              all_goals (subst he''; exact fun _ _ _ => ⟨by simp, fun _ => by simp⟩)
            have hmap_id : (Ω.updateAbsEntries aid (A.entries.set idx e')).abs.map RegionAbs.id =
                Ω.abs.map RegionAbs.id := by
              dsimp only [SymState.updateAbsEntries]; rw [List.map_map]
              exact List.map_congr_left fun _ _ => by dsimp only [Function.comp_apply]; split <;> rfl
            refine ⟨hmap_id, fun B hB => ?_, fun B' hB' => ?_⟩
            · by_cases hid : B.id = aid
              · have hBA := fn_abs_eq_of_findAbs?_id hfa hu_aid hB hid; subst hBA
                refine ⟨{ B with entries := B.entries.set idx e' },
                  List.mem_map.mpr ⟨B, hB, by simp [hid]⟩, rfl, rfl, rfl,
                  fun fs ℓ₀ τ₀ q₀ hz => feps_zip_set_pres (hnot_bs ℓ₀ τ₀) hz,
                  fun ℓ sn hm => ?_, fun ⟨v_rd, hrd, hnig⟩ x hx hshape => ?_⟩
                · by_cases hsame : B.entries[idx]? = some (.loanShr ℓ sn)
                  · have he0 : e₀ = .loanShr ℓ sn := Option.some.inj (hget.symm.trans hsame)
                    subst he0; dsimp only [AbsProjEntry.loanVal?] at hlv; injection hlv with hr; subst hr
                    cases C with
                    | hole => exact absurd rfl hCne
                    | loanShr ℓ' C_in =>
                      simp only [SymValCtx.extract?] at hex
                      cases hbeq : (ℓ' == ℓ) with
                      | false => simp [hbeq] at hex
                      | true =>
                        have hℓeq : ℓ' = ℓ := beq_iff_eq.mp hbeq; subst hℓeq
                        dsimp only [fepsPlugEntry?, SymValCtx.plug] at he'?
                        injection he'? with he'_eq; subst he'_eq
                        exact ⟨C_in.plug w, feps_mem_set_self _ hget⟩
                    | _ => simp [SymValCtx.extract?] at hex
                  · exact ⟨sn, feps_mem_set_pres hsame hm⟩
                · rcases hshape with ⟨ℓ, τ, rfl⟩ | ⟨ℓ₀, τ₀, rfl⟩ | ⟨σ, τ, R, rfl⟩ | ⟨σ, τ, R, b, rfl⟩
                  · refine feps_mem_set_pres (fun hg => ?_) hx
                    have he0 : e₀ = .borrowMut ℓ (.ignored τ) := Option.some.inj (hget.symm.trans hg)
                    subst he0
                    simp only [SymLoanTarget.read?, hfa, hget, AbsProjEntry.loanVal?] at hrd
                    dsimp only [Option.bind] at hrd
                    cases C with
                    | hole => exact absurd rfl hCne
                    | borrowMut ℓ' C_in =>
                      dsimp only [SymValCtx.extract?] at hrd
                      by_cases hb : (ℓ' == ℓ) = true
                      · simp only [hb, ↓reduceIte] at hrd
                        cases C_in <;> simp [SymValCtx.extract?] at hrd
                        exact hnig τ hrd.symm
                      · simp [hb] at hrd
                    | _ => simp [SymValCtx.extract?] at hrd
                  · exact feps_mem_set_pres (hnot_bs ℓ₀ τ₀) hx
                  · exact feps_mem_set_pres (hnot_pb σ τ R) hx
                  · exact feps_mem_set_pres (hnot_sp σ τ R b) hx
              · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hid]⟩, rfl, rfl, rfl,
                  fun _ _ _ _ hz => hz, fun ℓ sn hm => ⟨sn, hm⟩, fun _ _ hm _ => hm⟩
            · simp only [SymState.updateAbsEntries, List.mem_map] at hB'
              rcases hB' with ⟨B, hB, rfl⟩
              by_cases hid : B.id = aid
              · have hBA := fn_abs_eq_of_findAbs?_id hfa hu_aid hB hid; subst hBA
                simp only [beq_iff_eq.mpr hid, ↓reduceIte]
                refine ⟨B, hB, rfl, rfl, fun x hx σ ty R hor => ?_⟩
                rcases feps_mem_of_mem_set hx with rfl | hxB
                · rcases hor with h1 | ⟨b, h2⟩
                  · exact absurd h1 (he'_not_proj σ ty R).1
                  · exact absurd h2 ((he'_not_proj σ ty R).2 b)
                · exact hxB
              · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte]
                exact ⟨B, hB, rfl, rfl, fun _ hm _ _ _ _ => hm⟩

private theorem feps_splitProjEntriesForTys_mem_of_countP {σ : SymId} {rs : List RegionVar}
    {tys : List SymTy} {ρ : RegionVar}
    (hall : rs.all (fun r => tys.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true)
    (hρ : ρ ∈ rs) :
    ∃ τ' R', ρ ∈ R' ∧ .projBorrows σ τ' R' ∈ splitProjEntriesForTys false σ rs tys := by
  have hc1 : (tys.countP (fun ty => ty.hasBorrows && ty.containsRegion ρ) == 1) = true :=
    List.all_eq_true.mp hall ρ hρ
  have hc_pos : 0 < tys.countP (fun ty => ty.hasBorrows && ty.containsRegion ρ) := by
    have := beq_iff_eq.mp hc1; omega
  obtain ⟨τ', hτ'_mem, hτ'_ok⟩ := List.countP_pos_iff.mp hc_pos
  obtain ⟨hbor, hcr⟩ := Bool.and_eq_true_iff.mp hτ'_ok
  let R' := rs.filter (τ'.containsRegion ·)
  have hρ_R' : ρ ∈ R' := List.mem_filter.mpr ⟨hρ, hcr⟩
  have hne : (!R'.isEmpty) = true := by
    cases hR : R' with
    | nil => rw [hR] at hρ_R'; cases hρ_R'
    | cons _ _ => rfl
  refine ⟨τ', R', hρ_R', List.mem_filterMap.mpr ⟨τ', hτ'_mem, ?_⟩⟩
  simp [R', hbor, hne]

private theorem feps_absInKeys_symProj_sharedRef_nil (σ : SymId) (ρ₀ : RegionVar)
    (inner₀ : SymTy) (R : List RegionVar) :
    absInKeysOfEntry (.symProj σ (.ref ρ₀ inner₀ .Shared) R true) = [] := by
  dsimp only [absInKeysOfEntry]
  refine List.filterMap_eq_nil_iff.mpr fun r _ => ?_
  rw [SymTy.giveBackSlotTy?]
  rfl

private theorem feps_plug_containsLoanMut {ℓ : LLBC.Loan} :
    ∀ (C : SymValCtx) {v : SymVal}, v.containsLoanMut ℓ = true → (C.plug v).containsLoanMut ℓ = true
  | .hole, _, hv => hv
  | .box C, _, hv | .borrowMut _ C, _, hv | .loanShr _ C, _, hv => by
    simpa [SymValCtx.plug, SymVal.containsLoanMut] using feps_plug_containsLoanMut C hv
  | .tuple pre C post, v, hv | .variant _ _ _ pre C post, v, hv
  | .array _ pre C post, v, hv | .slice _ pre C post, v, hv => by
    simp only [SymValCtx.plug, SymVal.containsLoanMut, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨C.plug v, by simp, feps_plug_containsLoanMut C hv⟩

private theorem feps_hole_read_containsLoanMut {Ω : SymState} {h : SymHole} {v : SymVal} {ℓ : LLBC.Loan}
    (hr : h.read? Ω = some v) (hv : v.containsLoanMut ℓ = true) : Ω.containsLoanMut ℓ := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr
    cases hx : Ω.getLocal? x <;> simp [hx] at hr
    rename_i sl; cases sl <;> simp at hr
    rw [SymValCtx.extract?_eq_some_iff] at hr
    exact Or.inl ⟨x, _, hx, hr ▸ feps_plug_containsLoanMut C hv⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hr
    cases hu : Ω.getAnon? u <;> simp [hu] at hr
    rw [SymValCtx.extract?_eq_some_iff] at hr
    exact Or.inr (Or.inl ⟨u, _, hu, hr ▸ feps_plug_containsLoanMut C hv⟩)

private theorem feps_expandSymRefShrInEntries_fwd {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy}
    {es : List AbsProjEntry} {e : AbsProjEntry} (he : e ∈ es)
    (hok : (∀ s τ R, e ≠ .projLoans s τ R ∧ e ≠ .symProj s τ R true) ∨
      ∃ s τ R, s ≠ σ ∧ e = .symProj s τ R true) :
    e ∈ expandSymRefShrInEntries σ σ_in ρ innerTy es := by
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  cases e with
  | projLoans s τ R =>
    rcases hok with h1 | ⟨_, _, _, _, h2⟩
    · exact absurd rfl (h1 s τ R).1
    · cases h2
  | symProj s τ R isL =>
    cases isL with
    | false => simp
    | true =>
      rcases hok with h1 | ⟨s', _, _, hne, h2⟩
      · exact absurd rfl (h1 s τ R).2
      · injection h2 with hs; subst hs; simp [beq_false_of_ne hne]
  | _ => simp

private theorem feps_expandSymRefShrInEntries_bwd {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy}
    {es : List AbsProjEntry} {e' : AbsProjEntry}
    (he' : e' ∈ expandSymRefShrInEntries σ σ_in ρ innerTy es) :
    ∀ s ty R,
      (e' = .projLoans s ty R ∨ ∃ b, e' = .symProj s ty R b) →
      s = σ_in ∨
      (∃ ty₀ R₀, .projLoans s ty₀ R₀ ∈ es) ∨
      (∃ b₀ ty₀ R₀, (∀ ty' R', e' ≠ .projLoans s ty' R') ∧
        .symProj s ty₀ R₀ b₀ ∈ es ∧ ∀ b, e' = .symProj s ty R b → b₀ = b) := by
  obtain ⟨e₀, he₀, hsub⟩ := List.mem_flatMap.mp he'
  intro s ty R hor
  cases e₀ with
  | projLoans s₀ ty₀ R₀ =>
    dsimp only at hsub
    by_cases hs : s₀ == σ
    · simp only [hs, ↓reduceIte] at hsub
      have hss : s₀ = σ := beq_iff_eq.mp hs; subst hss
      rcases List.mem_append.mp hsub with h_out | h_in
      · split at h_out <;> simp only [List.mem_singleton, List.not_mem_nil] at h_out
        subst h_out; rcases hor with h1 | ⟨_, h2⟩
        · injection h1 with h_eq; subst h_eq; exact Or.inr (Or.inl ⟨ty₀, R₀, he₀⟩)
        · cases h2
      · split at h_in <;> try cases h_in
        split at h_in <;> simp only [List.mem_singleton, List.not_mem_nil] at h_in
        subst h_in; rcases hor with h1 | ⟨_, h2⟩
        · injection h1 with h_eq; exact Or.inl h_eq.symm
        · cases h2
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hsub; subst hsub
      rcases hor with h1 | ⟨_, h2⟩
      · injection h1 with h_eq; subst h_eq; exact Or.inr (Or.inl ⟨ty₀, R₀, he₀⟩)
      · cases h2
  | symProj s₀ ty₀ R₀ isL =>
    cases isL with
    | false =>
      dsimp only at hsub; simp only [List.mem_singleton] at hsub; subst hsub
      rcases hor with h1 | ⟨b, h2⟩
      · cases h1
      · injection h2 with h_eq _ _ hb; subst h_eq
        exact Or.inr (Or.inr ⟨false, ty₀, R₀, (fun _ _ h => by cases h), he₀, fun _ h => by injection h⟩)
    | true =>
      dsimp only at hsub
      by_cases hs : s₀ == σ
      · simp only [hs, ↓reduceIte] at hsub
        have hss : s₀ = σ := beq_iff_eq.mp hs; subst hss
        rcases List.mem_append.mp hsub with h_out | h_in
        · split at h_out <;> simp only [List.mem_singleton, List.not_mem_nil] at h_out
          subst h_out; rcases hor with h1 | ⟨b, h2⟩
          · cases h1
          · injection h2 with h_eq; subst h_eq
            exact Or.inr (Or.inr ⟨true, ty₀, R₀, (fun _ _ h => by cases h), he₀, fun _ h => by injection h⟩)
        · split at h_in <;> try cases h_in
          split at h_in <;> simp only [List.mem_singleton, List.not_mem_nil] at h_in
          subst h_in; rcases hor with h1 | ⟨_, h2⟩
          · cases h1
          · injection h2 with h_eq; exact Or.inl h_eq.symm
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hsub; subst hsub
        rcases hor with h1 | ⟨b, h2⟩
        · cases h1
        · injection h2 with h_eq; subst h_eq
          exact Or.inr (Or.inr ⟨true, ty₀, R₀, (fun _ _ h => by cases h), he₀, fun _ h => by injection h⟩)
  | _ =>
    dsimp only at hsub; simp only [List.mem_singleton] at hsub; subst hsub
    rcases hor with h1 | ⟨_, h2⟩ <;> cases ‹_›

private theorem feps_mem_pre_suf_of_ne {α : Type} {xs pre suf : List α} {mid x : α}
    (hes : xs = pre ++ [mid] ++ suf) (hm : x ∈ xs) (hne : x ≠ mid) : x ∈ pre ++ suf := by
  rw [hes] at hm
  rcases List.mem_append.mp hm with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · exact List.mem_append_left _ h1a
    · simp only [List.mem_singleton] at h1b; exact absurd h1b hne
  · exact List.mem_append_right _ h2

private theorem feps_mem_of_mem_pre_suf {α : Type} {xs pre suf : List α} {mid x : α}
    (hes : xs = pre ++ [mid] ++ suf) (hm : x ∈ pre ++ suf) : x ∈ xs := by
  rw [hes]
  exact (List.mem_append.mp hm).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h))
    (List.mem_append_right _)

private theorem feps_mergeAbs_spec {X₁ X₂ M : RegionAbs} (hm : MergeAbs X₁ X₂ M) :
    M.canEnd = (X₁.canEnd && X₂.canEnd) ∧
    (∀ r, r ∈ M.regions ↔ r ∈ X₁.regions ∨ r ∈ X₂.regions) ∧
    (∀ ℓ τ, (∀ ty, .loanMut ℓ ty ∉ X₁.entries) →
      (.borrowMut ℓ (.ignored τ) ∈ X₁.entries ∨ .borrowMut ℓ (.ignored τ) ∈ X₂.entries) →
      .borrowMut ℓ (.ignored τ) ∈ M.entries) ∧
    (∀ ℓ τ, (∀ sn, .loanShr ℓ sn ∉ X₁.entries) →
      (.borrowShr ℓ τ ∈ X₁.entries ∨ .borrowShr ℓ τ ∈ X₂.entries) →
      .borrowShr ℓ τ ∈ M.entries) ∧
    (∀ σ τ R, (∀ τ₁ R₁, .projLoans σ τ₁ R₁ ∉ X₁.entries) →
      (.projBorrows σ τ R ∈ X₁.entries ∨ .projBorrows σ τ R ∈ X₂.entries) →
      .projBorrows σ τ R ∈ M.entries) ∧
    (∀ σ τ R b, (.symProj σ τ R b ∈ X₁.entries ∨ .symProj σ τ R b ∈ X₂.entries) →
      .symProj σ τ R b ∈ M.entries) ∧
    (∀ ℓ sn, (.loanShr ℓ sn ∈ X₁.entries ∨ .loanShr ℓ sn ∈ X₂.entries) →
      .loanShr ℓ sn ∈ M.entries) ∧
    (∀ e ∈ M.entries, e ∈ X₁.entries ∨ e ∈ X₂.entries) := by
  induction hm with
  | union A₁ A₂ newId _ _ _ =>
    exact ⟨rfl, fun r => by simp [List.mem_eraseDups, List.mem_append],
      fun _ _ _ h => List.mem_append.mpr h, fun _ _ _ h => List.mem_append.mpr h,
      fun _ _ _ _ h => List.mem_append.mpr h, fun _ _ _ _ h => List.mem_append.mpr h,
      fun _ _ h => List.mem_append.mpr h, fun _ h => List.mem_append.mp h⟩
  | @mutCancel A₁ A₂ M ℓ₀ ty₀ v₀ pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ _ _ ih =>
    obtain ⟨hc, hr, hbm, hbs, hpb, hsp, hls, hsub⟩ := ih
    refine ⟨hc, hr, fun ℓ τ hnl hor => ?_, fun ℓ τ hnl hor => ?_, fun σ τ R hnl hor => ?_,
      fun σ τ R b hor => hsp σ τ R b (hor.imp (fun h => feps_mem_pre_suf_of_ne hes₁ h (by simp))
        (fun h => feps_mem_pre_suf_of_ne hes₂ h (by simp))),
      fun ℓ sn hor => hls ℓ sn (hor.imp (fun h => feps_mem_pre_suf_of_ne hes₁ h (by simp))
        (fun h => feps_mem_pre_suf_of_ne hes₂ h (by simp))),
      fun e he => (hsub e he).imp (feps_mem_of_mem_pre_suf hes₁) (feps_mem_of_mem_pre_suf hes₂)⟩
    · have hne : ℓ ≠ ℓ₀ := fun h => hnl ty₀ (h ▸ hes₁ ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      exact hbm ℓ τ (fun ty hm => hnl ty (feps_mem_of_mem_pre_suf hes₁ hm))
        (hor.imp (fun h => feps_mem_pre_suf_of_ne hes₁ h (by simp))
          (fun h => feps_mem_pre_suf_of_ne hes₂ h (fun heq => hne (by injection heq))))
    · exact hbs ℓ τ (fun sn hm => hnl sn (feps_mem_of_mem_pre_suf hes₁ hm))
        (hor.imp (fun h => feps_mem_pre_suf_of_ne hes₁ h (by simp))
          (fun h => feps_mem_pre_suf_of_ne hes₂ h (by simp)))
    · exact hpb σ τ R (fun τ₁ R₁ hm => hnl τ₁ R₁ (feps_mem_of_mem_pre_suf hes₁ hm))
        (hor.imp (fun h => feps_mem_pre_suf_of_ne hes₁ h (by simp))
          (fun h => feps_mem_pre_suf_of_ne hes₂ h (by simp)))
  | @shrCancel A₁ A₂ M ℓ₀ snap₀ ty₀ pre₂ suf₂ hloan hes₂ _ ih =>
    obtain ⟨hc, hr, hbm, hbs, hpb, hsp, hls, hsub⟩ := ih
    refine ⟨hc, hr,
      fun ℓ τ hnl hor => hbm ℓ τ hnl (hor.imp id fun h => feps_mem_pre_suf_of_ne hes₂ h (by simp)),
      fun ℓ τ hnl hor => ?_,
      fun σ τ R hnl hor => hpb σ τ R hnl (hor.imp id fun h => feps_mem_pre_suf_of_ne hes₂ h (by simp)),
      fun σ τ R b hor => hsp σ τ R b (hor.imp id fun h => feps_mem_pre_suf_of_ne hes₂ h (by simp)),
      fun ℓ sn hor => hls ℓ sn (hor.imp id fun h => feps_mem_pre_suf_of_ne hes₂ h (by simp)),
      fun e he => (hsub e he).imp id (feps_mem_of_mem_pre_suf hes₂)⟩
    · have hne : ℓ ≠ ℓ₀ := fun h => hnl snap₀ (h ▸ hloan)
      exact hbs ℓ τ hnl (hor.imp id fun h => feps_mem_pre_suf_of_ne hes₂ h (fun heq => hne (by injection heq)))
  | @projCancel A₁ A₂ M σ₀ τ₁ τ₂ R₁ R₂ pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ _ _ ih =>
    obtain ⟨hc, hr, hbm, hbs, hpb, hsp, hls, hsub⟩ := ih
    refine ⟨hc, hr,
      fun ℓ τ hnl hor => hbm ℓ τ (fun ty hm => hnl ty (feps_mem_of_mem_pre_suf hes₁ hm))
        (hor.imp (fun h => feps_mem_pre_suf_of_ne hes₁ h (by simp))
          (fun h => feps_mem_pre_suf_of_ne hes₂ h (by simp))),
      fun ℓ τ hnl hor => hbs ℓ τ (fun sn hm => hnl sn (feps_mem_of_mem_pre_suf hes₁ hm))
        (hor.imp (fun h => feps_mem_pre_suf_of_ne hes₁ h (by simp))
          (fun h => feps_mem_pre_suf_of_ne hes₂ h (by simp))),
      fun σ τ R hnl hor => ?_,
      fun σ τ R b hor => hsp σ τ R b (hor.imp (fun h => feps_mem_pre_suf_of_ne hes₁ h (by simp))
        (fun h => feps_mem_pre_suf_of_ne hes₂ h (by simp))),
      fun ℓ sn hor => hls ℓ sn (hor.imp (fun h => feps_mem_pre_suf_of_ne hes₁ h (by simp))
        (fun h => feps_mem_pre_suf_of_ne hes₂ h (by simp))),
      fun e he => (hsub e he).imp (feps_mem_of_mem_pre_suf hes₁) (feps_mem_of_mem_pre_suf hes₂)⟩
    · have hne : σ ≠ σ₀ := fun h => hnl τ₁ R₁ (h ▸ hes₁ ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      exact hpb σ τ R (fun τ₁' R₁' hm => hnl τ₁' R₁' (feps_mem_of_mem_pre_suf hes₁ hm))
        (hor.imp (fun h => feps_mem_pre_suf_of_ne hes₁ h (by simp))
          (fun h => feps_mem_pre_suf_of_ne hes₂ h (fun heq => hne (by injection heq))))

end PureStepLemmas

/-! ## Section 1: `CharonExtPinInvData` Step-Preservation Helpers -/

namespace CharonExtPinInvData

section ExtPinStepHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
  {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
  {initRes : InitSymResult} {L₀ : LLBC.Loan → LLBC.Loan} {S₀ : ShrLoanPin T GF Eff pc}
  {slotRes₀ : SlotResMap sc.ctx GF} {initOutShrPhysLoans : List LLBC.Loan}

private theorem initExtEntryAlive_of_extTargetPres
    {Ω : SymState} {L S slotRes U edges ectx F_abs shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    {p : RegionVar × AbsId} (_hp : p ∈ initRes.mainAbsIds)
    {es es' : List AbsProjEntry} {e : AbsProjEntry} (he : e ∈ initRes.extEntries p.1)
    (halive : InitExtEntryAlive p.1 es e)
    (hpres : ∀ x ∈ es, IsExtTargetEntry x → x ∈ es') :
    InitExtEntryAlive p.1 es' e := by
  rcases halive with hm | ⟨σ, τ₀, τ', R', rfl, hsh, hρR, hm⟩
  · refine Or.inl (hpres e hm ?_)
    rcases hpin.extMainEntryShapes p.1 e he with ⟨ℓ, τ, rfl⟩ | ⟨ℓ, τ, rfl⟩ | ⟨σ, τ, rfl⟩
    · exact Or.inl ⟨ℓ, τ, rfl⟩
    · exact Or.inr (Or.inl ⟨ℓ, τ, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨σ, τ, [p.1], rfl⟩))
  · exact Or.inr ⟨σ, τ₀, τ', R', rfl, hsh, hρR, hpres _ hm (Or.inr (Or.inr (Or.inl ⟨σ, τ', R', rfl⟩)))⟩

private theorem extShrPin_eq_of_nonEndBor
    {Ω Ω' : SymState} {L : LLBC.Loan → LLBC.Loan} {S S' : ShrLoanPin T GF Eff pc}
    {slotRes U edges ectx F_abs shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    (hmain' : ∀ p ∈ initRes.mainAbsIds, ∃ A ∈ Ω'.abs,
      A.id = p.2 ∧ A.canEnd = false ∧ p.1 ∈ A.regions ∧
      (∀ e ∈ initRes.extEntries p.1, InitExtEntryAlive p.1 A.entries e))
    (hS_bor : ∀ ℓ_p, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_p ty ∈ B.entries) →
      S'.get? (L ℓ_p) = S.get? (L ℓ_p)) :
    ∀ ℓ ∈ sc.ext.shrLoans, S'.get? (L₀ ℓ) = S.get? (L₀ ℓ) := fun ℓ hℓ => by
  obtain ⟨p, hp, τ, he⟩ := hpin.extShrLoansInMain ℓ hℓ
  obtain ⟨B, hB, _, hcB, _, hsub⟩ := hmain' p hp
  have heB : .borrowShr ℓ τ ∈ B.entries := (hsub _ he).mem_of_ne_projBorrows (by simp)
  rw [← hpin.extShrL ℓ hℓ]
  exact hS_bor ℓ ⟨B, hB, hcB, τ, heB⟩

/-- Core borrow-reorg preservation helper shared by `endShrLoan`, `endShrBorHole`,
    `activateResBor`, `endMutLoanLocal`, and `endMutLoanAbs`. -/
private theorem of_borrowsCore
    {Ω Ω' : SymState}
    {L L' : LLBC.Loan → LLBC.Loan} {S S' : ShrLoanPin T GF Eff pc}
    {slotRes slotRes' : SlotResMap sc.ctx GF} {U U' : LLBC.Loan → Option Nat}
    {edges edges' : List (HandoffEdge sc.ctx GF)} {ectx ectx' : EdgeResCtx sc.ctx GF}
    {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)}
    {extRet extRet' : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    (hstat_eq : Ω'.staticLoans = Ω.staticLoans)
    (hmap_id : Ω'.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hfwd : ∀ B ∈ Ω.abs, ∃ B' ∈ Ω'.abs,
      B'.id = B.id ∧ B'.canEnd = B.canEnd ∧ B'.regions = B.regions ∧
      (∀ x ∈ B.entries, IsExtTargetEntry x → x ∈ B'.entries))
    (hbwd : ∀ B' ∈ Ω'.abs, ∃ B ∈ Ω.abs,
      B'.id = B.id ∧ B'.canEnd = B.canEnd ∧
      (∀ e' ∈ B'.entries, ∀ σ ty R,
        (e' = .projLoans σ ty R ∨ ∃ b, e' = .symProj σ ty R b) → e' ∈ B.entries))
    (hL : L' = L)
    (hS_bor : ∀ ℓ_p, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_p ty ∈ B.entries) →
      S'.get? (L ℓ_p) = S.get? (L ℓ_p))
    (hS_loan : ∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
      S'.get? (L ℓ_now) = S.get? (L ℓ_now))
    (hret_sub : ∀ r ∈ extRet, r ∈ extRet')
    (hS_ret' : ∀ r ∈ extRet', S'.get? r.2.1 = S.get? r.2.1 ∧
      (r ∉ extRet → S'.get? r.2.1 = some r.2.2.2))
    (hshr_step : ∀ ℓ_p, (∃ A₀ ∈ Ω.abs, A₀.canEnd = false ∧ ∃ sn, .loanShr ℓ_p sn ∈ A₀.entries) →
      (∃ A' ∈ Ω'.abs, A'.canEnd = false ∧ ∃ sn', .loanShr ℓ_p sn' ∈ A'.entries) ∨
      (∃ r ∈ extRet', r.2.1 = L ℓ_p ∧ (r.2.2.2.isScaledHi = true → r.2.2.1 = 1)) ∨
      (∃ pin, S.get? (L ℓ_p) = some pin ∧ pin.isCallRetHi = true))
    (hsr : slotRes' = slotRes)
    (hU : ∀ ℓ_p, U ℓ_p = none → U' ℓ_p = none)
    (hedges : edges' = edges) (hectx : ectx' = ectx)
    (hF : (Ω'.abs = Ω.abs ∧ F_abs' = F_abs) ∨
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
        ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)))
    (hreq : ∀ id p, p ∈ shrReqs' id → p ∈ shrReqs id) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet' := by
  subst hL hsr hedges hectx
  have hmain' : ∀ p ∈ initRes.mainAbsIds, ∃ A ∈ Ω'.abs,
      A.id = p.2 ∧ A.canEnd = false ∧ p.1 ∈ A.regions ∧
      (∀ e ∈ initRes.extEntries p.1, InitExtEntryAlive p.1 A.entries e) := fun p hp => by
    obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initMainAlive p hp
    obtain ⟨B', hB', hid', hc', hr', hpr⟩ := hfwd B hB
    exact ⟨B', hB', hid'.trans hid, hc'.trans hc, hr' ▸ hr,
      fun e he => hpin.initExtEntryAlive_of_extTargetPres hp he (hsub e he) hpr⟩
  have hpipe' : ∀ p ∈ initRes.pipeAbsIds, ∃ A ∈ Ω'.abs,
      A.id = p.2 ∧ A.canEnd = false ∧ p.1 ∈ A.regions ∧
      (∀ e ∈ initRes.extEntriesPipe p.1, absInKeysOfEntry e ≠ [] → e ∈ A.entries) := fun p hp => by
    obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initPipeAlive p hp
    obtain ⟨B', hB', hid', hc', hr', hpr⟩ := hfwd B hB
    refine ⟨B', hB', hid'.trans hid, hc'.trans hc, hr' ▸ hr, fun e he hne => ?_⟩
    obtain ⟨σ, τ, R, heq⟩ := hpin.extPipeEntryShapes p.1 e he
    exact hpr e (hsub e he hne) (Or.inr (Or.inr (Or.inr ⟨σ, τ, R, true, heq⟩)))
  have hnonEnd' : ∀ A' ∈ Ω'.abs, A'.canEnd = false → A'.id ∈ initResAbsIds initRes := fun A' hA' hc' => by
    obtain ⟨A, hA, hid, hc, _⟩ := hbwd A' hA'
    exact hid ▸ hpin.nonEndOnlyInit A hA (hc.symm.trans hc')
  exact hpin.step_core
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun ℓ ty hst => by simpa [SymState.getStaticLoan?, hstat_eq] using hpin.staticSub ℓ ty hst)
    (hpin.extShrPin_eq_of_nonEndBor hmain' hS_bor)
    (fun _ _ => rfl)
    (fun ρ hρ ℓ v τ e_sl he hpt hsl => hU (L₀ ℓ) (hpin.extMutUNone ρ hρ ℓ v τ e_sl he hpt hsl))
    (fun _ _ _ => rfl)
    hmain' hpipe' hnonEnd'
    (fun A' hA' hc' => by
      obtain ⟨A, hA, hid, hc, _⟩ := hbwd A' hA'
      exact (fn_uniqueAbsAt_of_map_id_eq hmap_id).mpr (hid ▸ hpin.nonEndAbsUnique A hA (hc.symm.trans hc')))
    hpin.noInitEdges (fun _ _ _ _ => .rfl)
    (fun r hr => by
      by_cases hmem : r ∈ extRet
      · exact (hS_ret' r hr).1.trans (hpin.extShrRetiredPin r hmem)
      · exact (hS_ret' r hr).2 hmem)
    (fun aid ha => List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
      have := hreq aid p hp; rw [hpin.initShrReqsEmpty aid ha] at this; cases this)
    (fun p hp ℓ₀ τ₀ he => by
      obtain ⟨B₀, hB₀, hid₀, hz₀⟩ := hpin.initExtShrFracOne p hp ℓ₀ τ₀ he
      rcases hF with ⟨habs_eq, hF_eq⟩ | hF_pres
      · exact ⟨B₀, habs_eq ▸ hB₀, hid₀, hF_eq ▸ hz₀⟩
      · have hi : B₀.id ∈ initResAbsIds initRes := hid₀ ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
        have hc₀ := hpin.canEnd_false_of_mem_initRes hB₀ hi
        obtain ⟨B', hB', hid', hc', _⟩ := hfwd B₀ hB₀
        exact ⟨B', hB', hid'.trans hid₀, hF_pres B' hB' B₀ hB₀ hid' (hc'.trans hc₀) ℓ₀ τ₀ (.shr 1) hz₀⟩)
    (fun ℓ_p hm => by
      rcases hpin.initOutShrAliveOrRetired ℓ_p hm with
        ⟨ℓ_now, snap₀, A₀, hA₀, hid₀, he₀, hLp, hSp, _⟩ | ⟨r, hr, hrp, hq1, hSp⟩
      · have hc₀ := hpin.canEnd_false_of_mem_initRes hA₀ hid₀
        rcases hshr_step ℓ_now ⟨A₀, hA₀, hc₀, snap₀, he₀⟩ with
          ⟨A', hA', hc', snap', he'⟩ | ⟨r, hr', hrp, hq1⟩ | ⟨pin, hSpin, hcr⟩
        · have hS_eq : S'.get? ℓ_p = S.get? ℓ_p := hLp ▸ hS_loan ℓ_now ⟨A', hA', hc', snap', he'⟩
          have hSome' : (S'.get? ℓ_p).isSome = true := by
            rw [hS_eq, hSp]
            cases hpin.initOutShrAliveOrRetired ℓ_p hm with
            | inl h1 => obtain ⟨_, _, _, _, _, _, _, hSp1, hs1⟩ := h1; rwa [← hSp1]
            | inr h2 => obtain ⟨r0, hr0, hrp0, _, hSp0⟩ := h2; rw [← hSp0, ← hrp0, hpin.extShrRetiredPin r0 hr0]; rfl
          exact Or.inl ⟨ℓ_now, snap', A', hA', hnonEnd' A' hA' hc', he', hLp, hS_eq.trans hSp, hSome'⟩
        · have hrp' : r.2.1 = ℓ_p := hrp.trans hLp
          have hS_eq : S'.get? ℓ_p = S.get? ℓ_p := hrp' ▸ (hS_ret' r hr').1
          exact Or.inr ⟨r, hr', hrp', hq1, hS_eq.trans hSp⟩
        · have hS₀ : S₀.get? ℓ_p = some pin := hSp.symm.trans (hLp ▸ hSpin)
          have hnc := hpin.initOutShrNotCallRet ℓ_p hm pin hS₀
          rw [hcr] at hnc; cases hnc
      · have hr' := hret_sub r hr
        have hS_eq : S'.get? ℓ_p = S.get? ℓ_p := hrp ▸ (hS_ret' r hr').1
        exact Or.inr ⟨r, hr', hrp, hq1, hS_eq.trans hSp⟩)
    (fun B' hB' e' he' σ ty R hor => by
      obtain ⟨B, hB, _, hc, hbe⟩ := hbwd B' hB'
      have heB := hbe e' he' σ ty R (hor.imp id fun ⟨b, _, h⟩ => ⟨b, h⟩)
      exact hpin.noExtProjLoans B hB e' heB σ ty R (hor.imp id fun ⟨b, hc', h⟩ => ⟨b, hc.symm.trans hc', h⟩))

/-- Preservation of `CharonExtPinInvData` across `ReorgOneWithEnv.endShrLoan`. -/
theorem of_endShrLoanAbs
    {Ω Ω' : SymState} {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    {L L' : LLBC.Loan → LLBC.Loan} {S S' : ShrLoanPin T GF Eff pc}
    {slotRes slotRes' : SlotResMap sc.ctx GF} {U U' : LLBC.Loan → Option Nat}
    {edges edges' : List (HandoffEdge sc.ctx GF)} {ectx ectx' : EdgeResCtx sc.ctx GF}
    {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)}
    {extRet extRet' : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    (hloan : h_loan.read? Ω = some (.loanShr ℓ snap))
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hupd : h_loan.replaceWithVal? Ω snap = some Ω')
    (hL : L' = L)
    (hS_bor : ∀ ℓ_p, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_p ty ∈ B.entries) →
      S'.get? (L ℓ_p) = S.get? (L ℓ_p))
    (hS_loan : ∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
      S'.get? (L ℓ_now) = S.get? (L ℓ_now))
    (hret_sub : ∀ r ∈ extRet, r ∈ extRet')
    (hS_ret' : ∀ r ∈ extRet', S'.get? r.2.1 = S.get? r.2.1 ∧
      (r ∉ extRet → S'.get? r.2.1 = some r.2.2.2))
    (hshr_step : ∀ ℓ_p, (∃ A₀ ∈ Ω.abs, A₀.canEnd = false ∧ ∃ sn, .loanShr ℓ_p sn ∈ A₀.entries) →
      (∃ A' ∈ Ω'.abs, A'.canEnd = false ∧ ∃ sn', .loanShr ℓ_p sn' ∈ A'.entries) ∨
      (∃ r ∈ extRet', r.2.1 = L ℓ_p ∧ (r.2.2.2.isScaledHi = true → r.2.2.1 = 1)) ∨
      (∃ pin, S.get? (L ℓ_p) = some pin ∧ pin.isCallRetHi = true))
    (hsr : slotRes' = slotRes)
    (hU : ∀ ℓ_p, U ℓ_p = none → U' ℓ_p = none)
    (hedges : edges' = edges) (hectx : ectx' = ectx)
    (hF : (Ω'.abs = Ω.abs ∧ F_abs' = F_abs) ∨
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
        ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)))
    (hreq : ∀ id p, p ∈ shrReqs' id → p ∈ shrReqs id) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet' := by
  by_cases htop : ∃ aid idx, h_loan = .absHole aid idx .hole
  · rcases htop with ⟨aid, idx, rfl⟩
    have hu_aid : Ω.UniqueAbsAt aid := huniqLoan aid rfl
    have hstat_eq := (SymLoanTarget.absHole aid idx .hole).replaceWithVal?_staticLoans_eq hupd
    simp only [SymLoanTarget.replaceWithVal?, SymLoanTarget.read?] at hupd hloan
    cases hfa : Ω.findAbs? aid with
    | none => simp [hfa] at hupd
    | some A =>
      simp only [hfa] at hupd hloan
      cases hget : A.entries[idx]? with
      | none => simp [hget] at hupd
      | some e₀ =>
        simp only [hget] at hupd hloan
        cases hlv : e₀.loanVal? with
        | none => simp [hlv] at hupd
        | some v_root =>
          rw [hlv] at hloan
          dsimp only [Option.bind, SymValCtx.extract?] at hloan
          injection hloan with hloan
          subst hloan
          have he0 : e₀ = .loanShr ℓ snap := by
            cases e₀ <;> simp [AbsProjEntry.loanVal?] at hlv; rcases hlv with ⟨rfl, rfl⟩; rfl
          subst he0
          simp only [hlv, SymValCtx.extract?, Option.isSome_some, ↓reduceIte, Option.map_eq_some_iff] at hupd
          rcases hupd with ⟨es, hes, hΩ'⟩; subst hΩ'
          have hes_np := feps_valToAbsEntries_no_projLoan snap hes
          exact hpin.of_borrowsCore hstat_eq
            (by dsimp only [SymState.updateAbsEntries]; rw [List.map_map]
                exact List.map_congr_left fun _ _ => by dsimp only [Function.comp_apply]; split <;> rfl)
            (fun B hB => by
              by_cases hid : B.id = aid
              · have hBA := fn_abs_eq_of_findAbs?_id hfa hu_aid hB hid; subst hBA
                exact ⟨{ B with entries := B.entries.take idx ++ es ++ B.entries.drop (idx + 1) },
                  List.mem_map.mpr ⟨B, hB, by simp [hid]⟩, rfl, rfl, rfl,
                  fun x hx hsh => feps_mem_take_append_drop_of_ne es hget hx
                    (by rcases hsh with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp)⟩
              · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hid]⟩, rfl, rfl, rfl, fun _ hx _ => hx⟩)
            (fun B' hB' => by
              simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
              by_cases hid : B.id = aid
              · have hBA := fn_abs_eq_of_findAbs?_id hfa hu_aid hB hid; subst hBA
                simp only [beq_iff_eq.mpr hid, ↓reduceIte]
                refine ⟨B, hB, rfl, rfl, fun e' he' σ ty R hor => ?_⟩
                rcases feps_mem_of_mem_take_append_drop he' with hB0 | hes0
                · exact hB0
                · rcases hor with h1 | ⟨b, h2⟩
                  · exact absurd h1 (hes_np e' hes0 σ ty R).1
                  · exact absurd h2 ((hes_np e' hes0 σ ty R).2 b)
              · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte]
                exact ⟨B, hB, rfl, rfl, fun _ hm _ _ _ _ => hm⟩)
            hL hS_bor hS_loan hret_sub hS_ret' hshr_step hsr hU hedges hectx hF hreq
  · have hnh : ∀ aid idx C, h_loan = .absHole aid idx C → C ≠ .hole := fun aid idx C heq hC =>
      htop ⟨aid, idx, hC ▸ heq⟩
    obtain ⟨hst, hmid, hfw, hbw⟩ := feps_nonTopReplace_spec huniqLoan hnh hupd
    exact hpin.of_borrowsCore hst hmid
      (fun B hB => let ⟨B', hB', hid, hc, hr, _, _, hbm⟩ := hfw B hB
        ⟨B', hB', hid, hc, hr, hbm ⟨.loanShr ℓ snap, hloan, fun _ h => by cases h⟩⟩)
      hbw hL hS_bor hS_loan hret_sub hS_ret' hshr_step hsr hU hedges hectx hF hreq

/-- Preservation of `CharonExtPinInvData` across `ReorgOneWithEnv.endMutLoanAbs`. -/
theorem of_endMutLoanAbs
    {Ω Ω₁ Ω' : SymState} {aid : AbsId} {idx : Nat} {C : SymValCtx}
    {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_out : SymVal}
    {L L' : LLBC.Loan → LLBC.Loan} {S S' : ShrLoanPin T GF Eff pc}
    {slotRes slotRes' : SlotResMap sc.ctx GF} {U U' : LLBC.Loan → Option Nat}
    {edges edges' : List (HandoffEdge sc.ctx GF)} {ectx ectx' : EdgeResCtx sc.ctx GF}
    {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)}
    {extRet extRet' : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    (hloan : (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanMut ℓ ty))
    (huniqLoan : Ω.UniqueAbsAt aid)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω₁ v_out = some Ω')
    (hL : L' = L)
    (hS_bor : ∀ ℓ_p, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_p ty ∈ B.entries) →
      S'.get? (L ℓ_p) = S.get? (L ℓ_p))
    (hS_loan : ∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
      S'.get? (L ℓ_now) = S.get? (L ℓ_now))
    (hret_sub : ∀ r ∈ extRet, r ∈ extRet')
    (hS_ret' : ∀ r ∈ extRet', S'.get? r.2.1 = S.get? r.2.1 ∧
      (r ∉ extRet → S'.get? r.2.1 = some r.2.2.2))
    (hshr_step : ∀ ℓ_p, (∃ A₀ ∈ Ω.abs, A₀.canEnd = false ∧ ∃ sn, .loanShr ℓ_p sn ∈ A₀.entries) →
      (∃ A' ∈ Ω'.abs, A'.canEnd = false ∧ ∃ sn', .loanShr ℓ_p sn' ∈ A'.entries) ∨
      (∃ r ∈ extRet', r.2.1 = L ℓ_p ∧ (r.2.2.2.isScaledHi = true → r.2.2.1 = 1)) ∨
      (∃ pin, S.get? (L ℓ_p) = some pin ∧ pin.isCallRetHi = true))
    (hsr : slotRes' = slotRes)
    (hU : ∀ ℓ_p, U ℓ_p = none → U' ℓ_p = none)
    (hedges : edges' = edges) (hectx : ectx' = ectx)
    (hF : (Ω'.abs = Ω.abs ∧ F_abs' = F_abs) ∨
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
        ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)))
    (hreq : ∀ id p, p ∈ shrReqs' id → p ∈ shrReqs id) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet' := by
  have habs₁ : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hupd₁
  have hstat₁ : Ω₁.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hupd₁
  have hstat_eq : Ω'.staticLoans = Ω.staticLoans :=
    ((SymLoanTarget.absHole aid idx C).replaceWithVal?_staticLoans_eq hupd₂).trans hstat₁
  have hloan₁ : (SymLoanTarget.absHole aid idx C).read? Ω₁ = some (.loanMut ℓ ty) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, habs₁] using hloan
  have huniq₁ : Ω₁.UniqueAbsAt aid :=
    (fn_uniqueAbsAt_of_map_id_eq (congrArg (List.map RegionAbs.id) habs₁)).mpr huniqLoan
  by_cases hChole : C = .hole
  · subst hChole
    simp only [SymLoanTarget.replaceWithVal?, SymLoanTarget.read?] at hupd₂ hloan₁
    cases hfa : Ω₁.findAbs? aid with
    | none => simp [hfa] at hupd₂
    | some A =>
      simp only [hfa] at hupd₂ hloan₁
      cases hget : A.entries[idx]? with
      | none => simp [hget] at hupd₂
      | some e₀ =>
        simp only [hget] at hupd₂ hloan₁
        cases hlv : e₀.loanVal? with
        | none => simp [hlv] at hupd₂
        | some v_root =>
          rw [hlv] at hloan₁
          dsimp only [Option.bind, SymValCtx.extract?] at hloan₁
          injection hloan₁ with hloan₁
          subst hloan₁
          have he0 : e₀ = .loanMut ℓ ty := by
            cases e₀ <;> simp [AbsProjEntry.loanVal?] at hlv; rcases hlv with ⟨rfl, rfl⟩; rfl
          subst he0
          simp only [hlv, SymValCtx.extract?, Option.isSome_some, ↓reduceIte, Option.map_eq_some_iff] at hupd₂
          rcases hupd₂ with ⟨es, hes, hΩ'⟩; subst hΩ'
          have hes_np := feps_valToAbsEntries_no_projLoan v_out hes
          exact hpin.of_borrowsCore hstat_eq
            (by dsimp only [SymState.updateAbsEntries]; rw [List.map_map, habs₁]
                exact List.map_congr_left fun _ _ => by dsimp only [Function.comp_apply]; split <;> rfl)
            (fun B hB => by
              have hB₁ : B ∈ Ω₁.abs := habs₁ ▸ hB
              by_cases hid : B.id = aid
              · have hBA := fn_abs_eq_of_findAbs?_id hfa huniq₁ hB₁ hid; subst hBA
                exact ⟨{ B with entries := B.entries.take idx ++ es ++ B.entries.drop (idx + 1) },
                  List.mem_map.mpr ⟨B, hB₁, by simp [hid]⟩, rfl, rfl, rfl,
                  fun x hx hsh => feps_mem_take_append_drop_of_ne es hget hx
                    (by rcases hsh with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp)⟩
              · exact ⟨B, List.mem_map.mpr ⟨B, hB₁, by simp [beq_false_of_ne hid]⟩, rfl, rfl, rfl, fun _ hx _ => hx⟩)
            (fun B' hB' => by
              simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB₁, rfl⟩
              have hB : B ∈ Ω.abs := habs₁ ▸ hB₁
              by_cases hid : B.id = aid
              · have hBA := fn_abs_eq_of_findAbs?_id hfa huniq₁ hB₁ hid; subst hBA
                simp only [beq_iff_eq.mpr hid, ↓reduceIte]
                refine ⟨B, hB, rfl, rfl, fun e' he' σ ty' R hor => ?_⟩
                rcases feps_mem_of_mem_take_append_drop he' with hB0 | hes0
                · exact hB0
                · rcases hor with h1 | ⟨b, h2⟩
                  · exact absurd h1 (hes_np e' hes0 σ ty' R).1
                  · exact absurd h2 ((hes_np e' hes0 σ ty' R).2 b)
              · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte]
                exact ⟨B, hB, rfl, rfl, fun _ hm _ _ _ _ => hm⟩)
            hL hS_bor hS_loan hret_sub hS_ret' hshr_step hsr hU hedges hectx hF hreq
  · obtain ⟨_, hmid₁, hfw₁, hbw₁⟩ := feps_nonTopReplace_spec
      (fun aid' ha => by simp only [SymLoanTarget.absId?, Option.some.injEq] at ha; subst ha; exact huniq₁)
      (fun _ _ C' heq => by injection heq with _ _ hC; subst hC; exact hChole)
      hupd₂
    exact hpin.of_borrowsCore hstat_eq (hmid₁.trans (congrArg (List.map RegionAbs.id) habs₁))
      (fun B hB => let ⟨B', hB', hid, hc, hr, _, _, hbm⟩ := hfw₁ B (habs₁ ▸ hB)
        ⟨B', hB', hid, hc, hr, hbm ⟨.loanMut ℓ ty, hloan₁, fun _ h => by cases h⟩⟩)
      (fun B' hB' => let ⟨B, hB₁, rest⟩ := hbw₁ B' hB'; ⟨B, habs₁ ▸ hB₁, rest⟩)
      hL hS_bor hS_loan hret_sub hS_ret' hshr_step hsr hU hedges hectx hF hreq

/-- Unified preservation of `CharonExtPinInvData` across `splitProjTuple`, `splitProjAdt`,
    and `splitProjRegions`. -/
theorem of_splitProj
    {Ω : SymState} {A : RegionAbs} {idx : Nat} {e : AbsProjEntry} {pre suf repl : List AbsProjEntry}
    {L S slotRes U edges ectx F_abs shrReqs extRet}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
    (hsplit :
      splitProjTupleEntry? e = some repl ∨
      splitProjAdtEntry? krate sc.opaqueAdts 16 e = some repl ∨
      ∃ R₁ R₂, splitProjRegionsEntry? R₁ R₂ e = some repl) :
    let Ω' := Ω.updateAbsEntries A.id (pre ++ repl ++ suf)
    let fs' := (F_abs A.id).take idx ++ List.replicate repl.length .none ++ (F_abs A.id).drop (idx + 1)
    let F_abs' := fun id => if id == A.id then fs' else F_abs id
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω' L S slotRes U edges ectx F_abs' shrReqs extRet := by
  intro Ω' fs' F_abs'
  have hnot_bs_ls_bm_sp : (∀ ℓ τ, e ≠ .borrowShr ℓ τ) ∧ (∀ ℓ sn, e ≠ .loanShr ℓ sn) ∧
      (∀ ℓ v, e ≠ .borrowMut ℓ v) ∧ (∀ σ τ R b, e ≠ .symProj σ τ R b) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ℓ τ rfl; rcases hsplit with hs | hs | ⟨_, _, hs⟩ <;>
        simp [splitProjTupleEntry?, splitProjAdtEntry?, splitProjRegionsEntry?] at hs
    · rintro ℓ sn rfl; rcases hsplit with hs | hs | ⟨_, _, hs⟩ <;>
        simp [splitProjTupleEntry?, splitProjAdtEntry?, splitProjRegionsEntry?] at hs
    · rintro ℓ v rfl; rcases hsplit with hs | hs | ⟨_, _, hs⟩ <;>
        simp [splitProjTupleEntry?, splitProjAdtEntry?, splitProjRegionsEntry?] at hs
    · rintro σ τ R b rfl; rcases hsplit with hs | hs | ⟨_, _, hs⟩ <;>
        simp [splitProjTupleEntry?, splitProjAdtEntry?, splitProjRegionsEntry?] at hs
  have hrepl_projLoan : ∀ e' ∈ repl, ∀ σ ty R,
      (e' = .projLoans σ ty R ∨ ∃ b, e' = .symProj σ ty R b) →
      ∃ ty₀ R₀, e = .projLoans σ ty₀ R₀ := fun e' he' σ ty R hor => by
    have hmem_entries : ∀ {isL : Bool} {σ₀ : SymId} {rs₀ : List RegionVar} {tys : List SymTy},
        e' ∈ splitProjEntriesForTys isL σ₀ rs₀ tys →
        isL = true ∧ σ = σ₀ := fun {isL σ₀ rs₀ tys} hm => by
      obtain ⟨tf, _, htf⟩ := List.mem_filterMap.mp hm
      by_cases hc : (tf.hasBorrows && !(rs₀.filter (tf.containsRegion ·)).isEmpty) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at htf
        cases isL
        · simp only [Bool.false_eq_true, ↓reduceIte] at htf; subst htf
          rcases hor with h1 | ⟨_, h2⟩ <;> cases ‹_›
        · simp only [↓reduceIte] at htf; subst htf
          rcases hor with h1 | ⟨_, h2⟩
          · injection h1 with hσ; exact ⟨rfl, hσ.symm⟩
          · cases h2
      · simp [hc] at htf
    rcases hsplit with hs | hs | ⟨R₁, R₂, hs⟩
    · cases e with
      | projLoans σ₀ ty₀ R₀ =>
        cases ty₀ <;> dsimp only [splitProjTupleEntry?] at hs <;> try cases hs
        rename_i elems
        by_cases hc : R₀.all (fun r => elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hs; subst hs
          exact ⟨_, _, by rw [(hmem_entries he').2]⟩
        · simp [hc] at hs
      | projBorrows σ₀ ty₀ R₀ =>
        cases ty₀ <;> dsimp only [splitProjTupleEntry?] at hs <;> try cases hs
        rename_i elems
        by_cases hc : R₀.all (fun r => elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hs; subst hs
          cases (hmem_entries he').1
        · simp [hc] at hs
      | _ => simp [splitProjTupleEntry?] at hs
    · cases e with
      | projLoans σ₀ ty₀ R₀ =>
        cases ty₀ <;> dsimp only [splitProjAdtEntry?] at hs <;> try cases hs
        rename_i id rsArgs tsArgs csArgs trsArgs
        simp only [Option.bind_eq_some_iff] at hs; rcases hs with ⟨fts, _, hs⟩
        by_cases hc : R₀.all (fun r => fts.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hs; subst hs
          exact ⟨_, _, by rw [(hmem_entries he').2]⟩
        · simp [hc] at hs
      | projBorrows σ₀ ty₀ R₀ =>
        cases ty₀ <;> dsimp only [splitProjAdtEntry?] at hs <;> try cases hs
        rename_i id rsArgs tsArgs csArgs trsArgs
        simp only [Option.bind_eq_some_iff] at hs; rcases hs with ⟨fts, _, hs⟩
        by_cases hc : R₀.all (fun r => fts.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hs; subst hs
          cases (hmem_entries he').1
        · simp [hc] at hs
      | _ => simp [splitProjAdtEntry?] at hs
    · cases e with
      | projLoans σ₀ ty₀ R₀ =>
        dsimp only [splitProjRegionsEntry?] at hs
        split at hs
        · cases hs
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he'
          rcases he' with rfl | rfl <;> (rcases hor with h1 | ⟨_, h2⟩; · { injection h1 with hσ; subst hσ; exact ⟨_, _, rfl⟩ }; · cases h2)
        · cases hs
      | projBorrows σ₀ ty₀ R₀ =>
        dsimp only [splitProjRegionsEntry?] at hs
        split at hs
        · cases hs
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he'
          rcases he' with rfl | rfl <;> rcases hor with h1 | ⟨_, h2⟩ <;> cases ‹_›
        · cases hs
      | _ => simp [splitProjRegionsEntry?] at hs
  have hmem_pres_ne : ∀ x ∈ A.entries, x ≠ e → x ∈ pre ++ repl ++ suf := fun x hx hne => by
    rw [hes] at hx
    rcases List.mem_append.mp hx with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact List.mem_append_left _ (List.mem_append_left _ h1a)
      · simp only [List.mem_singleton] at h1b; exact absurd h1b hne
    · exact List.mem_append_right _ h2
  have hpb_split : ∀ σ τ' R' ρ, ρ ∈ R' → e = .projBorrows σ τ' R' →
      ∃ τ'' R'', ((∃ elems, τ' = .tuple elems) ∨ (∃ id rs ts cs trs, τ' = .adt id rs ts cs trs) ∨ R' ≠ [ρ]) ∧
        ρ ∈ R'' ∧ .projBorrows σ τ'' R'' ∈ repl := fun σ τ' R' ρ hρ he_eq => by
    subst he_eq
    rcases hsplit with hs | hs | ⟨R₁, R₂, hs⟩
    · cases τ' <;> dsimp only [splitProjTupleEntry?] at hs <;> try cases hs
      rename_i elems
      by_cases hc : R'.all (fun r => elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hs
        obtain ⟨τ'', R'', hρ'', hm''⟩ := feps_splitProjEntriesForTys_mem_of_countP hc hρ
        exact ⟨τ'', R'', Or.inl ⟨elems, rfl⟩, hρ'', hs ▸ hm''⟩
      · simp [hc] at hs
    · cases τ' <;> dsimp only [splitProjAdtEntry?] at hs <;> try cases hs
      rename_i id rsArgs tsArgs csArgs trsArgs
      simp only [Option.bind_eq_some_iff] at hs; rcases hs with ⟨fts, _, hs⟩
      by_cases hc : R'.all (fun r => fts.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hs
        obtain ⟨τ'', R'', hρ'', hm''⟩ := feps_splitProjEntriesForTys_mem_of_countP hc hρ
        exact ⟨τ'', R'', Or.inr (Or.inl ⟨id, rsArgs, tsArgs, csArgs, trsArgs, rfl⟩), hρ'', hs ▸ hm''⟩
      · simp [hc] at hs
    · dsimp only [splitProjRegionsEntry?] at hs
      split at hs
      · cases hs
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        obtain ⟨⟨⟨⟨⟨⟨⟨hne1, hne2⟩, hsub1⟩, hsub2⟩, hdisj⟩, hcov⟩, _⟩, _⟩ := hcond
        have hne_sg : R' ≠ [ρ] := fun hR_eq => by
          subst hR_eq
          cases hR1 : R₁ with
          | nil => simp [hR1] at hne1
          | cons r₁ tl₁ =>
            cases hR2 : R₂ with
            | nil => simp [hR2] at hne2
            | cons r₂ tl₂ =>
              have hr1 : r₁ = ρ := by
                have := List.all_eq_true.mp hsub1 r₁ (by simp [hR1]); simpa using this
              have hr2 : r₂ = ρ := by
                have := List.all_eq_true.mp hsub2 r₂ (by simp [hR2]); simpa using this
              have hd1 := List.all_eq_true.mp hdisj r₁ (by simp [hR1])
              rw [hr1, hR2, ← hr2] at hd1; simp at hd1
        rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp hcov ρ hρ) with h1 | h2
        · exact ⟨τ', R₁, Or.inr (Or.inr hne_sg), List.mem_of_elem_eq_true h1, List.mem_cons_self⟩
        · exact ⟨τ', R₂, Or.inr (Or.inr hne_sg), List.mem_of_elem_eq_true h2, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · cases hs
  have hmap_id : Ω'.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id := by
    dsimp only [Ω', SymState.updateAbsEntries]; rw [List.map_map]
    exact List.map_congr_left fun _ _ => by dsimp only [Function.comp_apply]; split <;> rfl
  exact hpin.step_core (fun _ _ => rfl) (fun _ _ => rfl) hpin.staticSub
    (fun _ _ => rfl) (fun _ _ => rfl) hpin.extMutUNone (fun _ _ _ => rfl)
    (fun p hp => by
      obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initMainAlive p hp
      by_cases hBA : B.id = A.id
      · have hBeq := fn_abs_eq_of_findAbs?_id hA huniq hB hBA; subst hBeq
        refine ⟨{ B with entries := pre ++ repl ++ suf },
          List.mem_map.mpr ⟨B, hB, by simp⟩, hid, hc, hr, fun e₀ he₀ => ?_⟩
        rcases hsub e₀ he₀ with hm | ⟨σ, τ₀, τ', R', rfl, hsh, hρR, hm⟩
        · by_cases hee : e₀ = e
          · subst hee
            rcases hpin.extMainEntryShapes p.1 e₀ he₀ with ⟨ℓ, τ, h⟩ | ⟨ℓ, τ, h⟩ | ⟨σ, τ₀, rfl⟩
            · exact absurd h (hnot_bs_ls_bm_sp.2.2.1 ℓ (.ignored τ))
            · exact absurd h (hnot_bs_ls_bm_sp.1 ℓ τ)
            · obtain ⟨τ'', R'', hkind, hρ'', hm''⟩ := hpb_split σ τ₀ [p.1] p.1 List.mem_cons_self rfl
              have hsh' : (∃ elems, τ₀ = .tuple elems) ∨ ∃ id rs ts cs trs, τ₀ = .adt id rs ts cs trs :=
                hkind.elim Or.inl fun h2 => h2.elim Or.inr fun hne => absurd rfl hne
              exact Or.inr ⟨σ, τ₀, τ'', R'', rfl, hsh', hρ'',
                List.mem_append_left _ (List.mem_append_right _ hm'')⟩
          · exact Or.inl (hmem_pres_ne e₀ hm hee)
        · by_cases hee : AbsProjEntry.projBorrows σ τ' R' = e
          · obtain ⟨τ'', R'', _, hρ'', hm''⟩ := hpb_split σ τ' R' p.1 hρR hee.symm
            exact Or.inr ⟨σ, τ₀, τ'', R'', rfl, hsh, hρ'',
              List.mem_append_left _ (List.mem_append_right _ hm'')⟩
          · exact Or.inr ⟨σ, τ₀, τ', R', rfl, hsh, hρR, hmem_pres_ne _ hm hee⟩
      · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBA]⟩, hid, hc, hr, hsub⟩)
    (fun p hp => by
      obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initPipeAlive p hp
      by_cases hBA : B.id = A.id
      · have hBeq := fn_abs_eq_of_findAbs?_id hA huniq hB hBA; subst hBeq
        refine ⟨{ B with entries := pre ++ repl ++ suf },
          List.mem_map.mpr ⟨B, hB, by simp⟩, hid, hc, hr, fun e₀ he₀ hne => ?_⟩
        obtain ⟨σ, τ, R, heq⟩ := hpin.extPipeEntryShapes p.1 e₀ he₀
        exact hmem_pres_ne e₀ (hsub e₀ he₀ hne) (fun h => hnot_bs_ls_bm_sp.2.2.2 σ τ R true (h.symm.trans heq))
      · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBA]⟩, hid, hc, hr, hsub⟩)
    (fun B' hB' hc => by
      simp only [Ω', SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
      have hcB : B.canEnd = false := by split at hc <;> exact hc
      have hidB : (if B.id == A.id then { B with entries := pre ++ repl ++ suf } else B).id = B.id := by split <;> rfl
      rw [hidB]; exact hpin.nonEndOnlyInit B hB hcB)
    (fun B' hB' hc => by
      simp only [Ω', SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
      have hcB : B.canEnd = false := by split at hc <;> exact hc
      have hidB : (if B.id == A.id then { B with entries := pre ++ repl ++ suf } else B).id = B.id := by split <;> rfl
      rw [hidB]; exact (fn_uniqueAbsAt_of_map_id_eq hmap_id).mpr (hpin.nonEndAbsUnique B hB hcB))
    hpin.noInitEdges (fun _ _ _ _ => .rfl) hpin.extShrRetiredPin hpin.initShrReqsEmpty
    (fun p hp ℓ₀ τ₀ he₀ => by
      obtain ⟨B, hB, hid, hz⟩ := hpin.initExtShrFracOne p hp ℓ₀ τ₀ he₀
      by_cases hBA : B.id = A.id
      · have hBeq := fn_abs_eq_of_findAbs?_id hA huniq hB hBA; subst hBeq
        refine ⟨{ B with entries := pre ++ repl ++ suf },
          List.mem_map.mpr ⟨B, hB, by simp⟩, hid, ?_⟩
        dsimp only [F_abs', fs']; simp only [beq_self_eq_true, ↓reduceIte, ← hlen]
        rw [hes] at hz
        exact feps_zip_splice_pres pre suf repl e (F_abs B.id) .none
          (fun h => hnot_bs_ls_bm_sp.1 ℓ₀ τ₀ h.symm) hz
      · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBA]⟩, hid,
          by dsimp only [F_abs']; simp [beq_false_of_ne hBA, hz]⟩)
    (fun ℓ_p hm => (hpin.initOutShrAliveOrRetired ℓ_p hm).imp
      (fun ⟨ℓ_now, snap, B, hB, hid, heB, rest⟩ => by
        by_cases hBA : B.id = A.id
        · have hBeq := fn_abs_eq_of_findAbs?_id hA huniq hB hBA; subst hBeq
          exact ⟨ℓ_now, snap, { B with entries := pre ++ repl ++ suf },
            List.mem_map.mpr ⟨B, hB, by simp⟩, hid,
            hmem_pres_ne _ heB (fun h => hnot_bs_ls_bm_sp.2.1 ℓ_now snap h.symm), rest⟩
        · exact ⟨ℓ_now, snap, B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBA]⟩, hid, heB, rest⟩) id)
    (fun B' hB' e' he' σ ty R hor => by
      simp only [Ω', SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
      by_cases hid : B.id = A.id
      · have hBeq := fn_abs_eq_of_findAbs?_id hA huniq hB hid; subst hBeq
        simp only [beq_self_eq_true, ↓reduceIte] at he' hor
        rcases List.mem_append.mp he' with h1 | h2
        · rcases List.mem_append.mp h1 with h1a | h1b
          · exact hpin.noExtProjLoans B hB e' (hes ▸ List.mem_append_left _ (List.mem_append_left _ h1a)) σ ty R hor
          · obtain ⟨ty₀, R₀, he_pl⟩ := hrepl_projLoan e' h1b σ ty R (hor.imp id fun ⟨b, _, h⟩ => ⟨b, h⟩)
            exact hpin.noExtProjLoans B hB e (hes ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
              σ ty₀ R₀ (Or.inl he_pl)
        · exact hpin.noExtProjLoans B hB e' (hes ▸ List.mem_append_right _ h2) σ ty R hor
      · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at he' hor
        exact hpin.noExtProjLoans B hB e' he' σ ty R hor)


/-- Preservation of `CharonExtPinInvData` across `expandSymRefMut` and `expandSymRefShr`
    (`ReorgExtPinStable.expandRef`). -/
theorem of_expandSymB
    {Ω Ω' : SymState} {xf} (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisRef :
      (∃ h σ σ_in ρ innerTy ℓ aid Ω₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.expandSymRefMut (h := h) (σ := σ) (σ_in := σ_in)
            (ρ := ρ) (innerTy := innerTy) (ℓ := ℓ) (aid := aid) (Ω₁ := Ω₁)
            h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩) ∨
      (∃ t σ σ_in ρ innerTy ℓ aid Ω₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.expandSymRefShr (t := t) (σ := σ) (σ_in := σ_in)
            (ρ := ρ) (innerTy := innerTy) (ℓ := ℓ) (aid := aid) (Ω₁ := Ω₁)
            h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩))
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    {L L' : LLBC.Loan → LLBC.Loan} {S S' : ShrLoanPin T GF Eff pc}
    {slotRes slotRes' : SlotResMap sc.ctx GF} {U U' : LLBC.Loan → Option Nat}
    {edges edges' : List (HandoffEdge sc.ctx GF)} {ectx ectx' : EdgeResCtx sc.ctx GF}
    {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)}
    {extRet extRet' : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    (hL : ∀ ℓ₀, Ω.containsLoan ℓ₀ → L' ℓ₀ = L ℓ₀)
    (hS : ((match Ω'.abs.reverse with | A :: _ => !A.entries.any AbsProjEntry.isLoanShr | [] => false) = true → S' = S) ∧
      ∀ ℓ_s, (S.get? ℓ_s).isSome = true →
        (S.ownsSnapFn ℓ_s = true ∨
          (∀ ℓ_e, Ω.containsLoanShr ℓ_e = true → L ℓ_e ≠ ℓ_s) ∨
          (∃ B ∈ Ω.abs, B.canEnd = false ∧ ∃ ℓ_b ty, .borrowShr ℓ_b ty ∈ B.entries ∧ L ℓ_b = ℓ_s) ∨
          (∃ A ∈ Ω.abs, A.canEnd = false ∧ ∃ ℓ_now sn, .loanShr ℓ_now sn ∈ A.entries ∧ L ℓ_now = ℓ_s) ∨
          (∃ r ∈ extRet, r.2.1 = ℓ_s)) →
        S'.get? ℓ_s = S.get? ℓ_s)
    (hsr_loan : ∀ ℓ₀, slotRes' (.loan ℓ₀) = slotRes (.loan ℓ₀))
    (hsr_proj : ∀ (p : SymId × RegionVar),
      (∃ B ∈ Ω.abs, B.canEnd = false ∧ (.proj p.1 p.2) ∈ (absInKeys B ++ absOutKeys B).map Prod.fst) →
      slotRes' (.proj p.1 p.2) = slotRes (.proj p.1 p.2))
    (hU : ∀ ℓ_p, U ℓ_p = none → U' ℓ_p = none)
    (hedges : edges' = edges) (hectx_er : ectx'.edgeRes = ectx.edgeRes)
    (hF_shr : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
      ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
        (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id))
    (hreq : ∀ bid, bid ∈ Ω.abs.map RegionAbs.id → shrReqs' bid = shrReqs bid)
    (hret : extRet' = extRet) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet' := by
  subst edges' extRet'
  have hS_ext : ∀ ℓ_s, (S.get? ℓ_s).isSome = true →
      ((∃ ℓ₀ ∈ sc.ext.shrLoans, ℓ_s = L₀ ℓ₀) ∨ (∃ r ∈ extRet, ℓ_s = r.2.1) ∨ ℓ_s ∈ initOutShrPhysLoans) →
      S'.get? ℓ_s = S.get? ℓ_s := by
    intro ℓ_s hsome hor
    refine hS.2 ℓ_s hsome ?_
    rcases hor with ⟨ℓ₀, hm, rfl⟩ | ⟨r, hr, rfl⟩ | hm
    · obtain ⟨p, hp, τ, he⟩ := hpin.extShrLoansInMain ℓ₀ hm
      obtain ⟨B, hB, _, hcB, _, hsub⟩ := hpin.initMainAlive p hp
      exact Or.inr (Or.inr (Or.inl ⟨B, hB, hcB, ℓ₀, τ,
        (hsub _ he).mem_of_ne_projBorrows (by simp), hpin.extShrL ℓ₀ hm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩)))
    · rcases hpin.initOutShrAliveOrRetired ℓ_s hm with
        ⟨ℓ_now, snap, B, hA, hid, he, hLp, _, _⟩ | ⟨r, hr, hrp, _, _⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨B, hA, hpin.canEnd_false_of_mem_initRes hA hid, ℓ_now, snap, he, hLp⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, hrp⟩)))
  have hL_ext : ∀ ℓ₀, (ℓ₀ ∈ sc.ext.shrLoans ∨ ℓ₀ ∈ sc.ext.mutLoans ∨ ∃ A ∈ Ω.abs, A.containsLoan ℓ₀ = true) →
      L' ℓ₀ = L ℓ₀ := fun ℓ₀ hor => hL ℓ₀ (by
    rcases hor with hshr | hmut | ⟨A, hA, hcl⟩
    · obtain ⟨A, hA, _, hbs⟩ := hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ₀ hshr
      exact SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inr ⟨A, hA, hbs⟩))
    · by_cases hc : Ω.containsLoan ℓ₀
      · exact hc
      · exact absurd hmut (hwf.countingWF.mutCons.loanFresh_not_mem_extLoans hc)
    · exact Or.inr (Or.inr (Or.inr ⟨A, hA, hcl⟩)))
  have hreq_init : ∀ bid ∈ initResAbsIds initRes, shrReqs' bid = shrReqs bid := fun bid hbid => by
    obtain ⟨B₀, hB₀, hid₀, _⟩ := hpin.uniqueAbsAt_of_mem_initRes hbid
    exact hreq bid (List.mem_map.mpr ⟨B₀, hB₀, hid₀⟩)
  have hsr_proj_ext : ∀ p ∈ initResExtProjKeys initRes, ExtProjKeyFixed initRes p →
      slotRes' (.proj p.1 p.2) = slotRes (.proj p.1 p.2) :=
    fun p _ hf => hsr_proj p (hpin.active_of_extProjKeyFixed hf)
  rcases hisRef with
    ⟨h, σ, σ_in, ρ, innerTy, ℓ, aid, Ω₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, heq⟩ |
    ⟨t, σ, σ_in, ρ, innerTy, ℓ, aid, Ω₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, heq⟩
  · cases heq
    have habs₁ : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq h9
    have hstat₁ : Ω₁.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq h9
    have hS_eq : S' = S := hS.1 (by simp [SymState.pushAbs, AbsProjEntry.isLoanShr])
    have hmid : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
        Ω₁ L' S' slotRes' U' edges ectx' F_abs' shrReqs' extRet :=
      hpin.of_expr_step (congrArg (List.map RegionAbs.id) habs₁)
        (fun A hA hc => ⟨A, habs₁ ▸ hA, rfl, hc, rfl, fun _ hm _ => hm⟩)
        (fun p hp => let ⟨A, hA, rest⟩ := hpin.initPipeAlive p hp; ⟨A, habs₁ ▸ hA, rest⟩)
        (fun A' hA' => ⟨A', habs₁ ▸ hA', rfl, rfl, fun _ hm _ _ _ _ => Or.inl hm⟩)
        (fun ℓ₀ ty hst => ⟨by simpa [SymState.getStaticLoan?, hstat₁] using hst,
          hL ℓ₀ (Or.inr (Or.inr (Or.inl (Option.isSome_iff_exists.mpr ⟨ty, hst⟩))))⟩)
        hL_ext (fun ℓ_s _ => hS_eq ▸ rfl)
        (fun ℓ₀ _ => hsr_loan ℓ₀) hsr_proj_ext (fun _ _ => hU _) hectx_er
        (fun B' hB' B hB hid hc' => hF_shr B' (List.mem_append_left _ hB') B hB hid hc')
        hreq_init
    exact hmid.of_pushAbs
      (A := RegionAbs.mk aid [ρ] [] [.projBorrows σ (.ref ρ innerTy .Mut) [ρ], .loanMut ℓ innerTy] true)
      (fun ⟨X, hX, hidX⟩ => h8 ⟨X, habs₁ ▸ hX, hidX⟩) rfl
      (fun e he _ _ _ hor => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
        rcases he with rfl | rfl <;> rcases hor with h_a | ⟨_, h_b⟩ <;> cases ‹_›)
      (fun _ _ => rfl)
  · cases heq
    obtain ⟨hstat₁, hmid₁, hfw₁, hbw₁⟩ := feps_nonTopReplace_spec h2 h3 h10
    let Ω_pre : SymState :=
      { Ω₁ with abs := Ω₁.abs.map fun A =>
          { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
    have hmap_pre : Ω_pre.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id := by
      dsimp only [Ω_pre]; rw [List.map_map]
      have : (RegionAbs.id ∘ fun A : RegionAbs =>
          { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries }) = RegionAbs.id := rfl
      rw [this]; exact hmid₁
    have hnot_in : σ_in ∉ initResExtProjSyms initRes := hpin.not_mem_extProjSyms_of_fresh h8
    have hmid : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
        Ω_pre L' S' slotRes' U' edges ectx' F_abs' shrReqs' extRet :=
      hpin.step_core
        (fun ℓ₀ hm => hL_ext ℓ₀ (Or.inr (Or.inl hm)))
        (fun ℓ₀ hm => hL_ext ℓ₀ (Or.inl hm))
        (fun ℓ₀ ty hst => by
          obtain ⟨hg, hL₁⟩ := hpin.staticSub ℓ₀ ty hst
          have hL₂ := hL ℓ₀ (Or.inr (Or.inr (Or.inl (Option.isSome_iff_exists.mpr ⟨ty, hg⟩))))
          exact ⟨by simpa [Ω_pre, SymState.getStaticLoan?, hstat₁] using hg, hL₂.trans hL₁⟩)
        (fun ℓ₀ hm => hS_ext (L₀ ℓ₀) (hpin.extShrPin ℓ₀ hm).2 (Or.inl ⟨ℓ₀, hm, rfl⟩))
        (fun ℓ₀ _ => hsr_loan ℓ₀)
        (fun ρ₀ hρ₀ ℓ₀ v₀ τ₀ e_sl he₀ hpt hsl =>
          hU (L₀ ℓ₀) (hpin.extMutUNone ρ₀ hρ₀ ℓ₀ v₀ τ₀ e_sl he₀ hpt hsl))
        hsr_proj_ext
        (fun p hp => by
          obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initMainAlive p hp
          obtain ⟨B₁, hB₁, hid₁, hc₁, hr₁, _, _, hbm₁⟩ := hfw₁ B hB
          have hpres₁ := hbm₁ ⟨_, h1, fun _ h => by cases h⟩
          refine ⟨{ B₁ with entries := expandSymRefShrInEntries σ σ_in ρ innerTy B₁.entries },
            List.mem_map_of_mem hB₁, hid₁.trans hid, hc₁.trans hc, hr₁ ▸ hr, fun e he => ?_⟩
          rcases hsub e he with hm | ⟨s, τ₀, τ', R', rfl, hsh, hρR, hm⟩
          · rcases hpin.extMainEntryShapes p.1 e he with ⟨ℓ₀, τ₀, rfl⟩ | ⟨ℓ₀, τ₀, rfl⟩ | ⟨s, τ₀, rfl⟩
            · exact Or.inl (feps_expandSymRefShrInEntries_fwd (hpres₁ _ hm (Or.inl ⟨ℓ₀, τ₀, rfl⟩))
                (Or.inl fun _ _ _ => ⟨by simp, by simp⟩))
            · exact Or.inl (feps_expandSymRefShrInEntries_fwd (hpres₁ _ hm (Or.inr (Or.inl ⟨ℓ₀, τ₀, rfl⟩)))
                (Or.inl fun _ _ _ => ⟨by simp, by simp⟩))
            · exact Or.inl (feps_expandSymRefShrInEntries_fwd (hpres₁ _ hm (Or.inr (Or.inr (Or.inl ⟨s, τ₀, [p.1], rfl⟩))))
                (Or.inl fun _ _ _ => ⟨by simp, by simp⟩))
          · exact Or.inr ⟨s, τ₀, τ', R', rfl, hsh, hρR,
              feps_expandSymRefShrInEntries_fwd (hpres₁ _ hm (Or.inr (Or.inr (Or.inl ⟨s, τ', R', rfl⟩))))
                (Or.inl fun _ _ _ => ⟨by simp, by simp⟩)⟩)
        (fun p hp => by
          obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initPipeAlive p hp
          obtain ⟨B₁, hB₁, hid₁, hc₁, hr₁, _, _, hbm₁⟩ := hfw₁ B hB
          have hpres₁ := hbm₁ ⟨_, h1, fun _ h => by cases h⟩
          refine ⟨{ B₁ with entries := expandSymRefShrInEntries σ σ_in ρ innerTy B₁.entries },
            List.mem_map_of_mem hB₁, hid₁.trans hid, hc₁.trans hc, hr₁ ▸ hr, fun e he hne_k => ?_⟩
          obtain ⟨s, τ, R, rfl⟩ := hpin.extPipeEntryShapes p.1 e he
          have heB := hsub _ he hne_k
          have hne_s : s ≠ σ := fun hs => by
            subst hs
            obtain ⟨_, ρ₀, inner₀, hty⟩ := h6 B hB (.symProj s τ R true) heB rfl rfl
            simp only [AbsProjEntry.ty?, Option.some.injEq] at hty
            subst hty
            exact hne_k (feps_absInKeys_symProj_sharedRef_nil s ρ₀ inner₀ R)
          exact feps_expandSymRefShrInEntries_fwd
            (hpres₁ _ heB (Or.inr (Or.inr (Or.inr ⟨s, τ, R, true, rfl⟩))))
            (Or.inr ⟨s, τ, R, hne_s, rfl⟩))
        (fun B' hB' hc' => by
          simp only [Ω_pre, List.mem_map] at hB'; rcases hB' with ⟨B₁, hB₁, rfl⟩
          obtain ⟨B, hB, hid, hc, _⟩ := hbw₁ B₁ hB₁
          exact hid ▸ hpin.nonEndOnlyInit B hB (hc.symm.trans hc'))
        (fun B' hB' hc' => by
          simp only [Ω_pre, List.mem_map] at hB'; rcases hB' with ⟨B₁, hB₁, rfl⟩
          obtain ⟨B, hB, hid, hc, _⟩ := hbw₁ B₁ hB₁
          exact (fn_uniqueAbsAt_of_map_id_eq hmap_pre).mpr (hid ▸ hpin.nonEndAbsUnique B hB (hc.symm.trans hc')))
        hpin.noInitEdges (fun _ _ _ _ => by rw [hectx_er]; exact .rfl)
        (fun r hr => let h1' := hpin.extShrRetiredPin r hr
          (hS_ext r.2.1 (Option.isSome_iff_exists.mpr ⟨_, h1'⟩) (Or.inr (Or.inl ⟨r, hr, rfl⟩))).trans h1')
        (fun aid₀ ha => (hreq_init aid₀ ha).trans (hpin.initShrReqsEmpty aid₀ ha))
        (fun p hp ℓ₀ τ₀ he => by
          obtain ⟨B, hB, hid, hz⟩ := hpin.initExtShrFracOne p hp ℓ₀ τ₀ he
          have hi : B.id ∈ initResAbsIds initRes := hid ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
          have hcB := hpin.canEnd_false_of_mem_initRes hB hi
          obtain ⟨B₁, hB₁, hid₁, hc₁, _⟩ := hfw₁ B hB
          let B' : RegionAbs := { B₁ with entries := expandSymRefShrInEntries σ σ_in ρ innerTy B₁.entries }
          have hB' : B' ∈ Ω_pre.abs := List.mem_map_of_mem hB₁
          exact ⟨B', hB', hid₁.trans hid, hF_shr B' (List.mem_append_left _ hB') B hB hid₁ (hc₁.trans hcB) ℓ₀ τ₀ (.shr 1) hz⟩)
        (fun ℓ_p hm => by
          rcases hpin.initOutShrAliveOrRetired ℓ_p hm with
            ⟨ℓ_now, snap, B, hA, hid, he, hLp, hSp, hSome⟩ | ⟨r, hr, hrp, hq1, hSp⟩
          · obtain ⟨B₁, hB₁, hid₁, _, _, _, hls₁, _⟩ := hfw₁ B hA
            obtain ⟨snap', he₁⟩ := hls₁ ℓ_now snap he
            have hcl : Ω.containsLoan ℓ_now :=
              Or.inr (Or.inr (Or.inr ⟨B, hA, List.any_eq_true.mpr ⟨.loanShr ℓ_now snap, he, by simp [AbsProjEntry.containsLoan]⟩⟩))
            have hSeq := hS_ext ℓ_p hSome (Or.inr (Or.inr hm))
            exact Or.inl ⟨ℓ_now, snap', { B₁ with entries := expandSymRefShrInEntries σ σ_in ρ innerTy B₁.entries },
              List.mem_map_of_mem hB₁, hid₁.symm ▸ hid,
              feps_expandSymRefShrInEntries_fwd he₁ (Or.inl fun _ _ _ => ⟨by simp, by simp⟩),
              (hL ℓ_now hcl).trans hLp, hSeq.trans hSp, hSeq ▸ hSome⟩
          · have h1' := hpin.extShrRetiredPin r hr
            have hSeq := hS_ext ℓ_p (hrp ▸ Option.isSome_iff_exists.mpr ⟨_, h1'⟩) (Or.inr (Or.inr hm))
            exact Or.inr ⟨r, hr, hrp, hq1, hSeq.trans hSp⟩)
        (fun B' hB' e' he' s ty R hor => by
          simp only [Ω_pre, List.mem_map] at hB'; rcases hB' with ⟨B₁, hB₁, rfl⟩
          obtain ⟨B, hB, _, hc, hbe⟩ := hbw₁ B₁ hB₁
          rcases feps_expandSymRefShrInEntries_bwd he' s ty R (hor.imp id fun ⟨b, _, h⟩ => ⟨b, h⟩) with
            rfl | ⟨ty₀, R₀, hpl⟩ | ⟨b₀, ty₀, R₀, hnot_pl, hsp, _⟩
          · exact hnot_in
          · exact hpin.noExtProjLoans B hB _ (hbe _ hpl s ty₀ R₀ (Or.inl rfl)) s ty₀ R₀ (Or.inl rfl)
          · rcases hor with h_pl | ⟨b, hc', _⟩
            · exact absurd h_pl (hnot_pl ty R)
            · exact hpin.noExtProjLoans B hB _ (hbe _ hsp s ty₀ R₀ (Or.inr ⟨b₀, rfl⟩)) s ty₀ R₀
                (Or.inr ⟨b₀, hc.symm.trans hc', rfl⟩))
    exact hmid.of_pushAbs
      (A := RegionAbs.mk aid [ρ] [] [.projBorrows σ (.ref ρ innerTy .Shared) [ρ], .loanShr ℓ (SymVal.mkSym σ_in innerTy)] true)
      (fun ⟨X, hX, hidX⟩ => by
        have hmem_id : aid ∈ Ω_pre.abs.map RegionAbs.id := List.mem_map.mpr ⟨X, hX, hidX⟩
        rw [hmap_pre] at hmem_id
        obtain ⟨Y, hY, hidY⟩ := List.mem_map.mp hmem_id
        exact h9 ⟨Y, hY, hidY⟩)
      rfl
      (fun e he _ _ _ hor => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
        rcases he with rfl | rfl <;> rcases hor with h_a | ⟨_, h_b⟩ <;> cases ‹_›)
      (fun _ _ => rfl)

/-- Preservation of `CharonExtPinInvData` across all 6 `IsExpandAdtStep` rules
    (`ReorgExtPinStable.expandAdt`). -/
theorem of_expandAdt
    {Ω Ω' : SymState} {xf} (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisExpand : IsExpandAdtStep sc.ctx sc.sglobSig sc.opaqueAdts hstep)
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {slotRes slotRes' : SlotResMap sc.ctx GF} {U : LLBC.Loan → Option Nat}
    {edges : List (HandoffEdge sc.ctx GF)} {ectx : EdgeResCtx sc.ctx GF}
    {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {extRet : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    (hslot :
      slotRes' = slotRes ∨
      (∃ Ω₁ t σ σ' innerTy h1 h2 h3 h4 h5 h6,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.expandSymBBox (Ω₁ := Ω₁) (t := t) (σ := σ) (σ' := σ') (innerTy := innerTy) h1 h2 h3 h4 h5 h6⟩ ∧
        slotRes' = slotRes.precomp (boxSlotResKey σ σ')) ∨
      (∃ σs : List SymId, (∀ s ∈ σs, Ω.SymFresh s) ∧
        ∀ k τ a, (∀ s ∈ σs, ∀ r, k ≠ .proj s r) → slotRes' k τ a = slotRes k τ a))
    (hF_disj :
      (F_abs' = F_abs ∧
        ∃ (t : SymLoanTarget) (w : SymVal), (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) ∧
          (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
          t.replaceWithVal? Ω w = some Ω') ∨
      ∃ (Ω₁ : SymState) (pred : AbsProjEntry → Bool) (rep : AbsProjEntry → List AbsProjEntry),
        (∃ (t : SymLoanTarget) (w : SymVal), (∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) ∧
          (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
          t.replaceWithVal? Ω w = some Ω₁) ∧
        (∀ e, pred e = true → ∃ σ τ rs, e = .projLoans σ τ rs) ∧
        (∀ e, pred e = true → ∀ e' ∈ rep e, ∃ σ' τ rs, e' = .projLoans σ' τ rs ∧ Ω.SymFresh σ') ∧
        Ω'.abs = Ω₁.abs.map (fun A => { A with entries := A.entries.flatMap fun e => if pred e then rep e else [e] }) ∧
        F_abs' = fun aid => match Ω₁.findAbs? aid with | some A => expandProjEntriesF pred rep A.entries (F_abs aid) | none => F_abs aid) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω' L S slotRes' U edges ectx F_abs' shrReqs extRet := by
  have hsr_loan : ∀ ℓ ∈ sc.ext.mutLoans, slotRes' (.loan ℓ) = slotRes (.loan ℓ) := fun ℓ _ => by
    rcases hslot with hsr_eq | ⟨_, _, σ, σ', _, _, _, _, _, _, _, _, hsr_eq⟩ | ⟨σs, _, hpres⟩
    · rw [hsr_eq]
    · rw [hsr_eq]; rfl
    · funext τ a; exact hpres (.loan ℓ) τ a fun _ _ _ h => by cases h
  have hsr_proj : ∀ p ∈ initResExtProjKeys initRes, ExtProjKeyFixed initRes p →
      slotRes' (.proj p.1 p.2) = slotRes (.proj p.1 p.2) := fun ⟨s, r⟩ hp _ => by
    have hs_mem : s ∈ initResExtProjSyms initRes := initResExtProjKeys_fst_mem_syms hp
    rcases hslot with hsr_eq | ⟨_, _, σ, σ', _, _, _, _, hfr, _, _, _, hsr_eq⟩ | ⟨σs, hfrs, hpres⟩
    · rw [hsr_eq]
    · rw [hsr_eq]
      have hne : s ≠ σ' := fun h => hpin.not_mem_extProjSyms_of_fresh hfr (h ▸ hs_mem)
      funext τ a; change slotRes (boxSlotResKey σ σ' (.proj s r)) τ a = _
      simp [boxSlotResKey, beq_false_of_ne hne]
    · funext τ a; refine hpres (.proj s r) τ a fun s' hs' _ heq => ?_
      injection heq with hss
      exact hpin.not_mem_extProjSyms_of_fresh (hfrs s' hs') (hss ▸ hs_mem)
  have hshr_frac1 : ∀ p ∈ initRes.mainAbsIds, ∀ ℓ₀ τ₀, .borrowShr ℓ₀ τ₀ ∈ initRes.extEntries p.1 →
      ∃ A ∈ Ω'.abs, A.id = p.2 ∧ (.borrowShr ℓ₀ τ₀, .shr 1) ∈ A.entries.zip (F_abs' A.id) := fun p hp ℓ₀ τ₀ he => by
    obtain ⟨B₀, hB₀, hid₀, hz₀⟩ := hpin.initExtShrFracOne p hp ℓ₀ τ₀ he
    have hi : B₀.id ∈ initResAbsIds initRes := hid₀ ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
    have hc₀ := hpin.canEnd_false_of_mem_initRes hB₀ hi
    rcases hF_disj with ⟨hF_eq, t_d, w_d, hu_d, hnh_d, hupd_d⟩ |
      ⟨Ω₁_d, pred, rep, ⟨t_d, w_d, hu_d, hnh_d, hupd_d⟩, hpred, _, habs_d, hF_eq⟩
    · obtain ⟨_, _, hfw_d, _⟩ := feps_nonTopReplace_spec hu_d hnh_d hupd_d
      obtain ⟨B', hB', hid', _, _, hz', _, _⟩ := hfw_d B₀ hB₀
      exact ⟨B', hB', hid'.trans hid₀, by rw [hF_eq, hid']; exact hz' (F_abs B₀.id) ℓ₀ τ₀ (.shr 1) hz₀⟩
    · obtain ⟨_, hmid_d, hfw_d, _⟩ := feps_nonTopReplace_spec hu_d hnh_d hupd_d
      obtain ⟨B₁, hB₁, hid₁, hc₁, _, hz₁, _, _⟩ := hfw_d B₀ hB₀
      have huniq₁ : Ω₁_d.UniqueAbsAt B₁.id :=
        (fn_uniqueAbsAt_of_map_id_eq hmid_d).mpr (hid₁ ▸ hpin.nonEndAbsUnique B₀ hB₀ hc₀)
      have hsome : (Ω₁_d.findAbs? B₁.id).isSome = true := by
        dsimp only [SymState.findAbs?]; rw [List.find?_isSome]; exact ⟨B₁, hB₁, by simp⟩
      obtain ⟨A_f, hAf⟩ := Option.isSome_iff_exists.mp hsome
      have hEq_f : B₁ = A_f := fn_abs_eq_of_findAbs?_id hAf huniq₁ hB₁ rfl
      subst hEq_f
      have hpe : pred (.borrowShr ℓ₀ τ₀) = false := Bool.eq_false_iff.mpr fun h => by
        obtain ⟨_, _, _, hq⟩ := hpred _ h; cases hq
      refine ⟨{ B₁ with entries := B₁.entries.flatMap fun e => if pred e then rep e else [e] },
        habs_d ▸ List.mem_map_of_mem hB₁, hid₁.trans hid₀, ?_⟩
      rw [hF_eq]; dsimp only; rw [hAf, hid₁]
      exact feps_zip_expandProjEntriesF_pres pred rep B₁.entries (F_abs B₀.id) hpe
        (hz₁ (F_abs B₀.id) ℓ₀ τ₀ (.shr 1) hz₀)
  -- Unify all 6 `IsExpandAdtStep` constructors into `(Ω₁, expandEntries)` where `expandEntries`
  -- only touches `.projLoans` and only introduces `.projLoans` with `Ω.SymFresh`.
  have ⟨Ω₁, expF, ⟨t₀, w₀, v_rd, hu₀, hnh₀, hrd₀, hnig₀, hupd₀⟩, hexp_pres, hexp_bwd, hstat', habs'⟩ :
      ∃ (Ω₁ : SymState) (expF : List AbsProjEntry → List AbsProjEntry),
        (∃ (t₀ : SymLoanTarget) (w₀ v_rd : SymVal),
          (∀ aid, t₀.absId? = some aid → Ω.UniqueAbsAt aid) ∧
          (∀ aid idx C, t₀ = .absHole aid idx C → C ≠ .hole) ∧
          t₀.read? Ω = some v_rd ∧ (∀ τ', v_rd ≠ .ignored τ') ∧
          t₀.replaceWithVal? Ω w₀ = some Ω₁) ∧
        (∀ es x, x ∈ es → (∀ s τ R, x ≠ .projLoans s τ R) → x ∈ expF es) ∧
        (∀ es e', e' ∈ expF es → ∀ s ty R,
          (e' = .projLoans s ty R ∨ ∃ b, e' = .symProj s ty R b) →
          e' ∈ es ∨ Ω.SymFresh s) ∧
        Ω'.staticLoans = Ω₁.staticLoans ∧
        Ω'.abs = Ω₁.abs.map (fun A => { A with entries := expF A.entries }) := by
    rcases hisExpand with
      ⟨t, σ, elemTys, σs, h1, h2, h3, _, _, _, _, h8, heq⟩ |
      ⟨Ω₁, t, σ, elemTys, σs, h1, h2, h3, _, _, h6, _, h8, heq⟩ |
      ⟨t, σ, id, rs, ts, cs, trs, var?, fieldTys, σs, h1, h2, h3, _, _, _, _, _, h9, heq⟩ |
      ⟨Ω₁, t, σ, id, rs, ts, cs, trs, var?, fieldTys, σs, h1, h2, h3, _, _, _, h7, _, _, h10, heq⟩ |
      ⟨t, σ, σ', innerTy, h1, h2, h3, _, _, h6, heq⟩ |
      ⟨Ω₁, t, σ, σ', innerTy, h1, h2, h3, h4, _, h6, heq⟩
    · cases heq
      exact ⟨Ω', id, ⟨t, _, _, h2, h3, h1, (fun _ h => by cases h), h8⟩,
        (fun _ _ hx _ => hx), (fun _ _ hx _ _ _ _ => Or.inl hx), rfl, by simp⟩
    · cases heq
      refine ⟨Ω₁, expandSymTupleInEntries σ σs elemTys,
        ⟨t, _, _, h2, h3, h1, (fun _ h => by cases h), h8⟩,
        (fun (es : List AbsProjEntry) (x : AbsProjEntry) hx hnp => List.mem_flatMap.mpr ⟨x, hx, by
          cases x with | projLoans s t₀ r₀ => exact absurd rfl (hnp s t₀ r₀) | _ => simp⟩),
        (fun es e' he' s ty R hor => by
          obtain ⟨e₀, he₀, hsub⟩ := List.mem_flatMap.mp he'
          cases e₀ with
          | projLoans s₀ t₀ r₀ =>
            cases t₀ with
            | tuple ts' =>
              dsimp only at hsub
              by_cases hs : s₀ == σ
              · simp only [hs, ↓reduceIte] at hsub
                obtain ⟨⟨σᵢ, tᵢ⟩, hmz, hfm⟩ := List.mem_filterMap.mp hsub
                split at hfm <;> simp only [Option.some.injEq, reduceCtorEq] at hfm
                subst hfm
                rcases hor with h_a | ⟨_, h_b⟩
                · injection h_a with h_eq; subst h_eq
                  have hmem_σ : σᵢ ∈ σs := by
                    have := List.of_mem_zip hmz; exact this.1
                  exact Or.inr (h6 σᵢ hmem_σ)
                · cases h_b
              · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hsub
                subst hsub; exact Or.inl he₀
            | _ => simp only [List.mem_singleton] at hsub; subst hsub; exact Or.inl he₀
          | _ => simp only [List.mem_singleton] at hsub; subst hsub; exact Or.inl he₀),
        rfl, rfl⟩
    · cases heq
      exact ⟨Ω', _root_.id, ⟨t, _, _, h2, h3.1, h1, (fun _ h => by cases h), h9⟩,
        (fun _ _ hx _ => hx), (fun _ _ hx _ _ _ _ => Or.inl hx), rfl, by simp⟩
    · cases heq
      refine ⟨Ω₁, expandSymStructInEntries σ σs fieldTys,
        ⟨t, _, _, h2, h3.1, h1, (fun _ h => by cases h), h10⟩,
        (fun (es : List AbsProjEntry) (x : AbsProjEntry) hx hnp => List.mem_flatMap.mpr ⟨x, hx, by
          cases x with | projLoans s t₀ r₀ => exact absurd rfl (hnp s t₀ r₀) | _ => simp⟩),
        (fun es e' he' s ty R hor => by
          obtain ⟨e₀, he₀, hsub⟩ := List.mem_flatMap.mp he'
          cases e₀ with
          | projLoans s₀ t₀ r₀ =>
            cases t₀ with
            | adt _ _ _ _ _ =>
              dsimp only at hsub
              by_cases hs : s₀ == σ
              · simp only [hs, ↓reduceIte] at hsub
                obtain ⟨⟨σᵢ, tᵢ⟩, hmz, hfm⟩ := List.mem_filterMap.mp hsub
                split at hfm <;> simp only [Option.some.injEq, reduceCtorEq] at hfm
                subst hfm
                rcases hor with h_a | ⟨_, h_b⟩
                · injection h_a with h_eq; subst h_eq
                  exact Or.inr (h7 σᵢ (List.of_mem_zip hmz).1)
                · cases h_b
              · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hsub
                subst hsub; exact Or.inl he₀
            | _ => simp only [List.mem_singleton] at hsub; subst hsub; exact Or.inl he₀
          | _ => simp only [List.mem_singleton] at hsub; subst hsub; exact Or.inl he₀),
        rfl, rfl⟩
    · cases heq
      exact ⟨Ω', id, ⟨t, _, _, h2, h3, h1, (fun _ h => by cases h), h6⟩,
        (fun _ _ hx _ => hx), (fun _ _ hx _ _ _ _ => Or.inl hx), rfl, by simp⟩
    · cases heq
      refine ⟨Ω₁, expandSymBoxInEntries σ σ' innerTy,
        ⟨t, _, _, h2, h3, h1, (fun _ h => by cases h), h6⟩,
        (fun (es : List AbsProjEntry) (x : AbsProjEntry) hx hnp => List.mem_flatMap.mpr ⟨x, hx, by
          cases x with | projLoans s t₀ r₀ => exact absurd rfl (hnp s t₀ r₀) | _ => simp⟩),
        (fun es e' he' s ty R hor => by
          obtain ⟨e₀, he₀, hsub⟩ := List.mem_flatMap.mp he'
          cases e₀ with
          | projLoans s₀ t₀ r₀ =>
            cases t₀ with
            | box bt =>
              dsimp only at hsub
              by_cases hs : s₀ == σ
              · simp only [hs, ↓reduceIte] at hsub
                split at hsub <;> simp only [List.mem_singleton, List.not_mem_nil] at hsub
                subst hsub
                rcases hor with h_a | ⟨_, h_b⟩
                · injection h_a with h_eq; subst h_eq; exact Or.inr h4
                · cases h_b
              · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hsub
                subst hsub; exact Or.inl he₀
            | _ => simp only [List.mem_singleton] at hsub; subst hsub; exact Or.inl he₀
          | _ => simp only [List.mem_singleton] at hsub; subst hsub; exact Or.inl he₀),
        rfl, rfl⟩
  obtain ⟨hstat₁, hmid₁, hfw₁, hbw₁⟩ := feps_nonTopReplace_spec hu₀ hnh₀ hupd₀
  have hmap' : Ω'.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id := by
    rw [habs', List.map_map]
    have : (RegionAbs.id ∘ fun A : RegionAbs => { A with entries := expF A.entries }) = RegionAbs.id := rfl
    rw [this]; exact hmid₁
  exact hpin.step_core
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun ℓ ty hst => by simpa [SymState.getStaticLoan?, hstat', hstat₁] using hpin.staticSub ℓ ty hst)
    (fun _ _ => rfl) hsr_loan hpin.extMutUNone hsr_proj
    (fun p hp => by
      obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initMainAlive p hp
      obtain ⟨B₁, hB₁, hid₁, hc₁, hr₁, _, _, hbm₁⟩ := hfw₁ B hB
      have hpres₁ := hbm₁ ⟨v_rd, hrd₀, hnig₀⟩
      refine ⟨{ B₁ with entries := expF B₁.entries },
        habs' ▸ List.mem_map_of_mem hB₁, hid₁.trans hid, hc₁.trans hc, hr₁ ▸ hr, fun e he => ?_⟩
      refine hpin.initExtEntryAlive_of_extTargetPres hp he (hsub e he) fun x hx hsh =>
        hexp_pres B₁.entries x (hpres₁ x hx hsh) fun _ _ _ => ?_
      rcases hsh with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp)
    (fun p hp => by
      obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initPipeAlive p hp
      obtain ⟨B₁, hB₁, hid₁, hc₁, hr₁, _, _, hbm₁⟩ := hfw₁ B hB
      have hpres₁ := hbm₁ ⟨v_rd, hrd₀, hnig₀⟩
      refine ⟨{ B₁ with entries := expF B₁.entries },
        habs' ▸ List.mem_map_of_mem hB₁, hid₁.trans hid, hc₁.trans hc, hr₁ ▸ hr, fun e he hne => ?_⟩
      obtain ⟨s, τ, R, heq⟩ := hpin.extPipeEntryShapes p.1 e he
      exact hexp_pres B₁.entries e
        (hpres₁ e (hsub e he hne) (Or.inr (Or.inr (Or.inr ⟨s, τ, R, true, heq⟩))))
        (fun _ _ _ h => by cases heq.symm.trans h))
    (fun B' hB' hc' => by
      rw [habs', List.mem_map] at hB'; rcases hB' with ⟨B₁, hB₁, rfl⟩
      obtain ⟨B, hB, hid, hc, _⟩ := hbw₁ B₁ hB₁
      exact hid ▸ hpin.nonEndOnlyInit B hB (hc.symm.trans hc'))
    (fun B' hB' hc' => by
      rw [habs', List.mem_map] at hB'; rcases hB' with ⟨B₁, hB₁, rfl⟩
      obtain ⟨B, hB, hid, hc, _⟩ := hbw₁ B₁ hB₁
      exact (fn_uniqueAbsAt_of_map_id_eq hmap').mpr (hid ▸ hpin.nonEndAbsUnique B hB (hc.symm.trans hc')))
    hpin.noInitEdges (fun _ _ _ _ => .rfl) hpin.extShrRetiredPin hpin.initShrReqsEmpty hshr_frac1
    (fun ℓ_p hm => (hpin.initOutShrAliveOrRetired ℓ_p hm).imp
      (fun ⟨ℓ_now, snap, B, hB, hid, he, rest⟩ => by
        obtain ⟨B₁, hB₁, hid₁, _, _, _, hls₁, _⟩ := hfw₁ B hB
        obtain ⟨snap', he₁⟩ := hls₁ ℓ_now snap he
        exact ⟨ℓ_now, snap', { B₁ with entries := expF B₁.entries },
          habs' ▸ List.mem_map_of_mem hB₁, hid₁.symm ▸ hid,
          hexp_pres B₁.entries _ he₁ (fun _ _ _ => by simp), rest⟩) id)
    (fun B' hB' e' he' s ty R hor => by
      rw [habs', List.mem_map] at hB'; rcases hB' with ⟨B₁, hB₁, rfl⟩
      obtain ⟨B, hB, _, hc, hbe⟩ := hbw₁ B₁ hB₁
      rcases hexp_bwd B₁.entries e' he' s ty R (hor.imp id fun ⟨b, _, h⟩ => ⟨b, h⟩) with he₁ | hfr
      · exact hpin.noExtProjLoans B hB e'
          (hbe e' he₁ s ty R (hor.imp id fun ⟨b, _, h⟩ => ⟨b, h⟩)) s ty R
          (hor.imp id fun ⟨b, hc', h⟩ => ⟨b, hc.symm.trans hc', h⟩)
      · exact hpin.not_mem_extProjSyms_of_fresh hfr)

/-- Preservation of `CharonExtPinInvData` across `splitPendingMutBorrow` and
    `splitPendingMutBorrowMulti` (`ReorgExtPinStable.splitPending`). -/
theorem of_splitPending
    {Ω Ω' : SymState} {xf} (env_exec : SymExecEnv sc.ctx)
    (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisSplit :
      (∃ Ω₁ Ω₂ outerId pipeId idx h_bor ℓ ty_in v_inner R_reg A_pipe,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrow (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId) (pipeId := pipeId)
            (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (R_reg := R_reg) (A_pipe := A_pipe)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20⟩) ∨
      (∃ Ω₁ Ω₂ outerId idx h_bor ℓ ty_in v_inner targets,
        ∃ valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty_in),
        ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.splitPendingMutBorrowMulti (Ω₁ := Ω₁) (Ω₂ := Ω₂) (outerId := outerId)
            (idx := idx) (h_bor := h_bor) (ℓ := ℓ) (ty_in := ty_in) (v_inner := v_inner) (targets := targets)
            valOf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22⟩))
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {slotRes : SlotResMap sc.ctx GF} {U : LLBC.Loan → Option Nat}
    {edges : List (HandoffEdge sc.ctx GF)} {ectx ectx' : EdgeResCtx sc.ctx GF}
    {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {extRet : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    (hF_shr : ∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id →
      ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
        (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id))
    (hectx' : ∃ ℓ ts ty_in?, ectx' = dagSplitPending_ectx_removeInner ectx (env_exec.innerOrigin ℓ) ts ty_in?) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω' L S slotRes U edges ectx' F_abs' shrReqs extRet := by
  have her : ectx'.edgeRes = ectx.edgeRes := by rcases hectx' with ⟨_, _, _, rfl⟩; rfl
  -- Helper unpacking top-level `(SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ vo = some Ω₂`
  -- where `(SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in)` and `Ω₁.abs = Ω.abs`.
  have htop_step : ∀ {Ω₁ Ω₂ : SymState} {outerId : AbsId} {idx : Nat} {ℓ : LLBC.Loan} {ty_in : SymTy} {vo : SymVal},
      Ω₁.abs = Ω.abs → Ω₁.staticLoans = Ω.staticLoans →
      (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in) →
      Ω.UniqueAbsAt outerId →
      (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ vo = some Ω₂ →
      Ω₂.staticLoans = Ω.staticLoans ∧
      Ω₂.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id ∧
      (∀ B ∈ Ω.abs, ∃ B₂ ∈ Ω₂.abs,
        B₂.id = B.id ∧ B₂.canEnd = B.canEnd ∧ B₂.regions = B.regions ∧
        (∀ x ∈ B.entries, (∀ ℓ' τ', x ≠ .loanMut ℓ' τ') → x ∈ B₂.entries)) ∧
      (∀ B₂ ∈ Ω₂.abs, ∃ B ∈ Ω.abs,
        B₂.id = B.id ∧ B₂.canEnd = B.canEnd ∧
        (∀ e' ∈ B₂.entries, ∀ σ ty R,
          (e' = .projLoans σ ty R ∨ ∃ b, e' = .symProj σ ty R b) → e' ∈ B.entries)) := by
    intro Ω₁ Ω₂ outerId idx ℓ ty_in vo habs₁ hstat₁ hloan huniq hupd₂
    have hstat₂ : Ω₂.staticLoans = Ω.staticLoans :=
      ((SymLoanTarget.absHole outerId idx .hole).replaceWithVal?_staticLoans_eq hupd₂).trans hstat₁
    have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
      simpa [SymLoanTarget.read?, SymState.findAbs?, habs₁] using hloan
    have huniq₁ : Ω₁.UniqueAbsAt outerId :=
      (fn_uniqueAbsAt_of_map_id_eq (congrArg (List.map RegionAbs.id) habs₁)).mpr huniq
    simp only [SymLoanTarget.replaceWithVal?, SymLoanTarget.read?] at hupd₂ hloan₁
    cases hfa : Ω₁.findAbs? outerId with
    | none => simp [hfa] at hupd₂
    | some A =>
      simp only [hfa] at hupd₂ hloan₁
      cases hget : A.entries[idx]? with
      | none => simp [hget] at hupd₂
      | some e₀ =>
        simp only [hget] at hupd₂ hloan₁
        cases hlv : e₀.loanVal? with
        | none => simp [hlv] at hupd₂
        | some v_root =>
          rw [hlv] at hloan₁; dsimp only [Option.bind, SymValCtx.extract?] at hloan₁
          injection hloan₁ with hloan₁; subst hloan₁
          have he0 : e₀ = .loanMut ℓ ty_in := by
            cases e₀ <;> simp [AbsProjEntry.loanVal?] at hlv; rcases hlv with ⟨rfl, rfl⟩; rfl
          subst he0
          simp only [hlv, SymValCtx.extract?, Option.isSome_some, ↓reduceIte, Option.map_eq_some_iff] at hupd₂
          rcases hupd₂ with ⟨es, hes, rfl⟩
          have hes_np := feps_valToAbsEntries_no_projLoan vo hes
          refine ⟨hstat₂,
            (by dsimp only [SymState.updateAbsEntries]; rw [List.map_map, habs₁]
                exact List.map_congr_left fun _ _ => by dsimp only [Function.comp_apply]; split <;> rfl),
            (fun B hB => by
              have hB₁ : B ∈ Ω₁.abs := habs₁ ▸ hB
              by_cases hid : B.id = outerId
              · have hBA := fn_abs_eq_of_findAbs?_id hfa huniq₁ hB₁ hid; subst hBA
                exact ⟨{ B with entries := B.entries.take idx ++ es ++ B.entries.drop (idx + 1) },
                  List.mem_map.mpr ⟨B, hB₁, by simp [hid]⟩, rfl, rfl, rfl,
                  fun x hx hne => feps_mem_take_append_drop_of_ne es hget hx (hne ℓ ty_in)⟩
              · exact ⟨B, List.mem_map.mpr ⟨B, hB₁, by simp [beq_false_of_ne hid]⟩, rfl, rfl, rfl, fun _ hx _ => hx⟩),
            (fun B₂ hB₂ => by
              simp only [SymState.updateAbsEntries, List.mem_map] at hB₂; rcases hB₂ with ⟨B, hB₁, rfl⟩
              have hB : B ∈ Ω.abs := habs₁ ▸ hB₁
              by_cases hid : B.id = outerId
              · have hBA := fn_abs_eq_of_findAbs?_id hfa huniq₁ hB₁ hid; subst hBA
                simp only [beq_iff_eq.mpr hid, ↓reduceIte]
                refine ⟨B, hB, rfl, rfl, fun e' he' σ ty R hor => ?_⟩
                rcases feps_mem_of_mem_take_append_drop he' with hB0 | hes0
                · exact hB0
                · rcases hor with h_a | ⟨b, h_b⟩
                  · exact absurd h_a (hes_np e' hes0 σ ty R).1
                  · exact absurd h_b ((hes_np e' hes0 σ ty R).2 b)
              · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte]
                exact ⟨B, hB, rfl, rfl, fun _ hm _ _ _ _ => hm⟩)⟩
  rcases hisSplit with
    ⟨Ω₁, Ω₂, outerId, pipeId, idx, h_bor, ℓ, ty_in, v_inner, R_reg, A_pipe, valOf,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, heq⟩ |
    ⟨Ω₁, Ω₂, outerId, idx, h_bor, ℓ, ty_in, v_inner, targets, valOf,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, heq⟩
  · cases heq
    obtain ⟨hstat₂, hmid₂, hfw₂, hbw₂⟩ :=
      htop_step (SymHole.write?_abs_eq h10) (SymHole.write?_staticLoans_eq h10) h2 h3 h12
    have hmap' : (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)).abs.map RegionAbs.id =
        Ω.abs.map RegionAbs.id := by
      dsimp only [SymState.updateAbsEntries]; rw [List.map_map]
      exact (List.map_congr_left fun _ _ => by dsimp only [Function.comp_apply]; split <;> rfl).trans hmid₂
    have hfw' : ∀ B ∈ Ω.abs, ∃ B' ∈ (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)).abs,
        B'.id = B.id ∧ B'.canEnd = B.canEnd ∧ B'.regions = B.regions ∧
        (∀ x ∈ B.entries, (∀ ℓ' τ', x ≠ .loanMut ℓ' τ') → x ∈ B'.entries) := fun B hB => by
      obtain ⟨B₂, hB₂, hid₂, hc₂, hr₂, hsub₂⟩ := hfw₂ B hB
      by_cases hp : B₂.id = pipeId
      · have hEq := fn_abs_eq_of_findAbs?_id h13 h14 hB₂ hp; subst hEq
        exact ⟨{ B₂ with entries := B₂.entries ++ (splitPendingByTy R_reg v_inner ty_in).2 },
          List.mem_map.mpr ⟨B₂, hB₂, by simp [hp]⟩, hid₂, hc₂, hr₂,
          fun x hx hne => List.mem_append_left _ (hsub₂ x hx hne)⟩
      · exact ⟨B₂, List.mem_map.mpr ⟨B₂, hB₂, by simp [beq_false_of_ne hp]⟩, hid₂, hc₂, hr₂, hsub₂⟩
    have hbw' : ∀ B' ∈ (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)).abs,
        ∃ B ∈ Ω.abs, B'.id = B.id ∧ B'.canEnd = B.canEnd ∧
        (∀ e' ∈ B'.entries, ∀ σ ty R,
          (e' = .projLoans σ ty R ∨ ∃ b, e' = .symProj σ ty R b) → e' ∈ B.entries) := fun B' hB' => by
      simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B₂, hB₂, rfl⟩
      obtain ⟨B, hB, hid₂, hc₂, hsub₂⟩ := hbw₂ B₂ hB₂
      by_cases hp : B₂.id = pipeId
      · have hEq := fn_abs_eq_of_findAbs?_id h13 h14 hB₂ hp; subst hEq
        simp only [beq_iff_eq.mpr hp, ↓reduceIte]
        refine ⟨B, hB, hid₂, hc₂, fun e' he' σ ty R hor => ?_⟩
        rcases List.mem_append.mp he' with h_old | h_new
        · exact hsub₂ e' h_old σ ty R hor
        · have hnp := feps_splitPendingByTy_no_projLoan R_reg v_inner ty_in h_new σ ty R
          rcases hor with h_a | ⟨b, h_b⟩
          · exact absurd h_a hnp.1
          · exact absurd h_b (hnp.2 b)
      · simp only [beq_false_of_ne hp, Bool.false_eq_true, ↓reduceIte]
        exact ⟨B, hB, hid₂, hc₂, hsub₂⟩
    exact hpin.step_core (fun _ _ => rfl) (fun _ _ => rfl)
      (fun ℓ₀ ty hst => by simpa [SymState.updateAbsEntries, SymState.getStaticLoan?, hstat₂] using hpin.staticSub ℓ₀ ty hst)
      (fun _ _ => rfl) (fun _ _ => rfl) hpin.extMutUNone (fun _ _ _ => rfl)
      (fun p hp => by
        obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initMainAlive p hp
        obtain ⟨B', hB', hid', hc', hr', hpr⟩ := hfw' B hB
        exact ⟨B', hB', hid'.trans hid, hc'.trans hc, hr' ▸ hr,
          fun e he => hpin.initExtEntryAlive_of_extTargetPres hp he (hsub e he) fun x hx hsh =>
            hpr x hx (by rcases hsh with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp)⟩)
      (fun p hp => by
        obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initPipeAlive p hp
        obtain ⟨B', hB', hid', hc', hr', hpr⟩ := hfw' B hB
        refine ⟨B', hB', hid'.trans hid, hc'.trans hc, hr' ▸ hr, fun e he hne => ?_⟩
        obtain ⟨_, _, _, heq⟩ := hpin.extPipeEntryShapes p.1 e he
        exact hpr e (hsub e he hne) (fun _ _ h => by cases heq.symm.trans h))
      (fun B' hB' hc' => let ⟨B, hB, hid, hc, _⟩ := hbw' B' hB'; hid ▸ hpin.nonEndOnlyInit B hB (hc.symm.trans hc'))
      (fun B' hB' hc' => let ⟨B, hB, hid, hc, _⟩ := hbw' B' hB'
        (fn_uniqueAbsAt_of_map_id_eq hmap').mpr (hid ▸ hpin.nonEndAbsUnique B hB (hc.symm.trans hc')))
      hpin.noInitEdges (fun _ _ _ _ => by rw [her]; exact .rfl) hpin.extShrRetiredPin hpin.initShrReqsEmpty
      (fun p hp ℓ₀ τ₀ he => by
        obtain ⟨B₀, hB₀, hid₀, hz₀⟩ := hpin.initExtShrFracOne p hp ℓ₀ τ₀ he
        obtain ⟨B', hB', hid', _⟩ := hfw' B₀ hB₀
        exact ⟨B', hB', hid'.trans hid₀, hF_shr B' hB' B₀ hB₀ hid' ℓ₀ τ₀ (.shr 1) hz₀⟩)
      (fun ℓ_p hm => (hpin.initOutShrAliveOrRetired ℓ_p hm).imp
        (fun ⟨ℓ_now, snap, B, hB, hid, he, rest⟩ =>
          let ⟨B', hB', hid', _, _, hpr⟩ := hfw' B hB
          ⟨ℓ_now, snap, B', hB', hid'.symm ▸ hid, hpr _ he (fun _ _ => by simp), rest⟩) id)
      (fun B' hB' e' he' σ ty R hor => by
        obtain ⟨B, hB, _, hc, hbe⟩ := hbw' B' hB'
        exact hpin.noExtProjLoans B hB e' (hbe e' he' σ ty R (hor.imp id fun ⟨b, _, h⟩ => ⟨b, h⟩))
          σ ty R (hor.imp id fun ⟨b, hc', h⟩ => ⟨b, hc.symm.trans hc', h⟩))
  · cases heq
    obtain ⟨hstat₂, hmid₂, hfw₂, hbw₂⟩ :=
      htop_step (SymHole.write?_abs_eq h14) (SymHole.write?_staticLoans_eq h14) h6 h7 h16
    have hmap' : (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).abs.map RegionAbs.id =
        Ω.abs.map RegionAbs.id := by
      dsimp only [updateAbsListMultiSplit]; rw [List.map_map]
      exact (List.map_congr_left fun A _ => by
        dsimp only [Function.comp_apply]; cases targets.find? (fun t => t.pipeId == A.id) <;> rfl).trans hmid₂
    have hfw' : ∀ B ∈ Ω.abs, ∃ B' ∈ (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).abs,
        B'.id = B.id ∧ B'.canEnd = B.canEnd ∧ B'.regions = B.regions ∧
        (∀ x ∈ B.entries, (∀ ℓ' τ', x ≠ .loanMut ℓ' τ') → x ∈ B'.entries) := fun B hB => by
      obtain ⟨B₂, hB₂, hid₂, hc₂, hr₂, hsub₂⟩ := hfw₂ B hB
      refine ⟨match targets.find? (fun t => t.pipeId == B₂.id) with
        | some t => { B₂ with entries := B₂.entries ++ (splitPendingByTyDag t.R_reg v_inner ty_in).2 }
        | none => B₂,
        List.mem_map_of_mem hB₂, ?_, ?_, ?_, fun x hx hne => ?_⟩
      · cases targets.find? (fun t => t.pipeId == B₂.id) <;> exact hid₂
      · cases targets.find? (fun t => t.pipeId == B₂.id) <;> exact hc₂
      · cases targets.find? (fun t => t.pipeId == B₂.id) <;> exact hr₂
      · cases targets.find? (fun t => t.pipeId == B₂.id) with
        | none => exact hsub₂ x hx hne
        | some _ => exact List.mem_append_left _ (hsub₂ x hx hne)
    have hbw' : ∀ B' ∈ (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).abs,
        ∃ B ∈ Ω.abs, B'.id = B.id ∧ B'.canEnd = B.canEnd ∧
        (∀ e' ∈ B'.entries, ∀ σ ty R,
          (e' = .projLoans σ ty R ∨ ∃ b, e' = .symProj σ ty R b) → e' ∈ B.entries) := fun B' hB' => by
      simp only [updateAbsListMultiSplit, List.mem_map] at hB'; rcases hB' with ⟨B₂, hB₂, rfl⟩
      obtain ⟨B, hB, hid₂, hc₂, hsub₂⟩ := hbw₂ B₂ hB₂
      cases targets.find? (fun t => t.pipeId == B₂.id) with
      | none => exact ⟨B, hB, hid₂, hc₂, hsub₂⟩
      | some t =>
        refine ⟨B, hB, hid₂, hc₂, fun e' he' σ ty R hor => ?_⟩
        rcases List.mem_append.mp he' with h_old | h_new
        · exact hsub₂ e' h_old σ ty R hor
        · have hnp := feps_splitPendingByTyDag_no_projLoan t.R_reg v_inner ty_in h_new σ ty R
          rcases hor with h_a | ⟨b, h_b⟩
          · exact absurd h_a hnp.1
          · exact absurd h_b (hnp.2 b)
    exact hpin.step_core (fun _ _ => rfl) (fun _ _ => rfl)
      (fun ℓ₀ ty hst => by simpa [updateAbsListMultiSplit, SymState.getStaticLoan?, hstat₂] using hpin.staticSub ℓ₀ ty hst)
      (fun _ _ => rfl) (fun _ _ => rfl) hpin.extMutUNone (fun _ _ _ => rfl)
      (fun p hp => by
        obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initMainAlive p hp
        obtain ⟨B', hB', hid', hc', hr', hpr⟩ := hfw' B hB
        exact ⟨B', hB', hid'.trans hid, hc'.trans hc, hr' ▸ hr,
          fun e he => hpin.initExtEntryAlive_of_extTargetPres hp he (hsub e he) fun x hx hsh =>
            hpr x hx (by rcases hsh with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp)⟩)
      (fun p hp => by
        obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initPipeAlive p hp
        obtain ⟨B', hB', hid', hc', hr', hpr⟩ := hfw' B hB
        refine ⟨B', hB', hid'.trans hid, hc'.trans hc, hr' ▸ hr, fun e he hne => ?_⟩
        obtain ⟨_, _, _, heq⟩ := hpin.extPipeEntryShapes p.1 e he
        exact hpr e (hsub e he hne) (fun _ _ h => by cases heq.symm.trans h))
      (fun B' hB' hc' => let ⟨B, hB, hid, hc, _⟩ := hbw' B' hB'; hid ▸ hpin.nonEndOnlyInit B hB (hc.symm.trans hc'))
      (fun B' hB' hc' => let ⟨B, hB, hid, hc, _⟩ := hbw' B' hB'
        (fn_uniqueAbsAt_of_map_id_eq hmap').mpr (hid ▸ hpin.nonEndAbsUnique B hB (hc.symm.trans hc')))
      hpin.noInitEdges (fun _ _ _ _ => by rw [her]; exact .rfl) hpin.extShrRetiredPin hpin.initShrReqsEmpty
      (fun p hp ℓ₀ τ₀ he => by
        obtain ⟨B₀, hB₀, hid₀, hz₀⟩ := hpin.initExtShrFracOne p hp ℓ₀ τ₀ he
        obtain ⟨B', hB', hid', _⟩ := hfw' B₀ hB₀
        exact ⟨B', hB', hid'.trans hid₀, hF_shr B' hB' B₀ hB₀ hid' ℓ₀ τ₀ (.shr 1) hz₀⟩)
      (fun ℓ_p hm => (hpin.initOutShrAliveOrRetired ℓ_p hm).imp
        (fun ⟨ℓ_now, snap, B, hB, hid, he, rest⟩ =>
          let ⟨B', hB', hid', _, _, hpr⟩ := hfw' B hB
          ⟨ℓ_now, snap, B', hB', hid'.symm ▸ hid, hpr _ he (fun _ _ => by simp), rest⟩) id)
      (fun B' hB' e' he' σ ty R hor => by
        obtain ⟨B, hB, _, hc, hbe⟩ := hbw' B' hB'
        exact hpin.noExtProjLoans B hB e' (hbe e' he' σ ty R (hor.imp id fun ⟨b, _, h⟩ => ⟨b, h⟩))
          σ ty R (hor.imp id fun ⟨b, hc', h⟩ => ⟨b, hc.symm.trans hc', h⟩))


/-- Core relational release induction for `endAbsFlat` and `endAbsDag`. -/
private theorem feps_releaseAbsEntriesSyms_spec
    {allowNested : Bool} {aid : AbsId} {Ω_cur Ω_end : SymState}
    {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)} {stat₀ : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω_cur es outSyms projLinks Ω_end)
    (hes_no_ext : ∀ e ∈ es, ∀ σ ty R, e = .symProj σ ty R false → σ ∉ initResExtProjSyms initRes)
    (hstat_cur : Ω_cur.staticLoans = stat₀)
    (hnonEnd_cur : ∀ B ∈ Ω_cur.abs, B.canEnd = false → B.id ∈ initResAbsIds initRes)
    (huniq_cur : ∀ B ∈ Ω_cur.abs, B.canEnd = false → Ω_cur.UniqueAbsAt B.id)
    (hlive_cur : ∀ σ ∈ initResExtProjSyms initRes,
      ∃ B ∈ Ω_cur.abs, B.canEnd = false ∧ ∃ e ∈ B.entries, e.containsSym σ = true)
    (hnoProj_cur : ∀ B ∈ Ω_cur.abs, ∀ e ∈ B.entries, ∀ σ ty R,
      (e = .projLoans σ ty R ∨ ∃ b, B.canEnd = true ∧ e = .symProj σ ty R b) →
      σ ∉ initResExtProjSyms initRes) :
    Ω_end.staticLoans = stat₀ ∧
    (∀ os ∈ outSyms, os.2.1 ∉ initResExtProjSyms initRes) ∧
    (∀ B ∈ Ω_end.abs, B.canEnd = false → B.id ∈ initResAbsIds initRes) ∧
    (∀ B ∈ Ω_end.abs, B.canEnd = false → Ω_end.UniqueAbsAt B.id) ∧
    (∀ B ∈ Ω_end.abs, ∀ e ∈ B.entries, ∀ σ ty R,
      (e = .projLoans σ ty R ∨ ∃ b, B.canEnd = true ∧ e = .symProj σ ty R b) →
      σ ∉ initResExtProjSyms initRes) ∧
    (∀ B₀ ∈ Ω_cur.abs, ∃ B ∈ Ω_end.abs,
      B.id = B₀.id ∧ B.canEnd = B₀.canEnd ∧ B.regions = B₀.regions ∧
      ∀ x ∈ B₀.entries,
        ((∀ s τ R, x ≠ .projLoans s τ R ∧ x ≠ .symProj s τ R true) ∨
          ∃ s τ R, s ∈ initResExtProjSyms initRes ∧ x = .symProj s τ R true) →
        x ∈ B.entries) := by
  induction hrel with
  | nil Ω₀ =>
    exact ⟨hstat_cur, (fun _ h => by cases h), hnonEnd_cur, huniq_cur, hnoProj_cur,
      fun B₀ hB₀ => ⟨B₀, hB₀, rfl, rfl, rfl, fun _ hx _ => hx⟩⟩
  | borrowShr _ _ ih =>
    exact ih (fun e he => hes_no_ext e (.tail _ he)) hstat_cur hnonEnd_cur huniq_cur hlive_cur hnoProj_cur
  | @borrowMut Ω₀ Ω_e ℓ v' ty es_tl out_tl links_tl u σ _ _ _ _ hfreshSym _ _ _ ih =>
    have hnot_σ : σ ∉ initResExtProjSyms initRes := fun hm => by
      obtain ⟨B, hB, _, e, he, hcs⟩ := hlive_cur σ hm
      exact hfreshSym (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, hcs⟩⟩))
    let Ω_nx : SymState :=
      let Ω₁ := Ω₀.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))
      if ty.hasBorrows then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs } else Ω₁
    have hdep_fwd : ∀ B ∈ Ω₀.abs, ∃ B' ∈ Ω_nx.abs,
        B'.id = B.id ∧ B'.canEnd = B.canEnd ∧ B'.regions = B.regions ∧
        (∀ x ∈ B.entries, x ∈ B'.entries) ∧
        (∀ x' ∈ B'.entries, x' ∈ B.entries ∨ ∃ R_c, x' = .projLoans σ ty R_c) := fun B hB => by
      dsimp only [Ω_nx]
      by_cases hb : ty.hasBorrows = true
      · simp only [hb, ↓reduceIte, depositChildProjLoans]
        let f : RegionAbs → RegionAbs := fun A_c =>
          if A_c.parents.contains aid then
            let R_c := childProjRegs ty A_c
            if R_c.isEmpty then A_c else { A_c with entries := A_c.entries ++ [.projLoans σ ty R_c] }
          else A_c
        refine ⟨f B, List.mem_map_of_mem (f := f) hB, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [f]; split <;> first | rfl | (split <;> rfl)
        · dsimp only [f]; split <;> first | rfl | (split <;> rfl)
        · dsimp only [f]; split <;> first | rfl | (split <;> rfl)
        · intro x hx; dsimp only [f]; split
          · split
            · exact hx
            · exact List.mem_append_left _ hx
          · exact hx
        · intro x' hx'; dsimp only [f] at hx'; split at hx'
          · split at hx'
            · exact Or.inl hx'
            · rcases List.mem_append.mp hx' with h1 | h2
              · exact Or.inl h1
              · simp only [List.mem_singleton] at h2; exact Or.inr ⟨_, h2⟩
          · exact Or.inl hx'
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ⟨B, hB, rfl, rfl, rfl, (fun _ h => h), (fun _ h => Or.inl h)⟩
    have hdep_bwd : ∀ B' ∈ Ω_nx.abs, ∃ B ∈ Ω₀.abs,
        B'.id = B.id ∧ B'.canEnd = B.canEnd ∧
        (∀ x' ∈ B'.entries, x' ∈ B.entries ∨ ∃ R_c, x' = .projLoans σ ty R_c) := fun B' hB' => by
      dsimp only [Ω_nx] at hB'
      by_cases hb : ty.hasBorrows = true
      · simp only [hb, ↓reduceIte, depositChildProjLoans, List.mem_map] at hB'
        rcases hB' with ⟨B, hB, rfl⟩
        refine ⟨B, hB, ?_, ?_, ?_⟩
        · split <;> first | rfl | (split <;> rfl)
        · split <;> first | rfl | (split <;> rfl)
        · intro x' hx'; split at hx'
          · split at hx'
            · exact Or.inl hx'
            · rcases List.mem_append.mp hx' with h1 | h2
              · exact Or.inl h1
              · simp only [List.mem_singleton] at h2; exact Or.inr ⟨_, h2⟩
          · exact Or.inl hx'
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hB'
        exact ⟨B', hB', rfl, rfl, fun _ h => Or.inl h⟩
    have hmap_nx : Ω_nx.abs.map RegionAbs.id = Ω₀.abs.map RegionAbs.id := by
      dsimp only [Ω_nx]
      by_cases hb : ty.hasBorrows = true
      · simp only [hb, ↓reduceIte, depositChildProjLoans]; rw [List.map_map]
        exact List.map_congr_left fun A_c _ => by
          dsimp only [Function.comp_apply]; split <;> first | rfl | (split <;> rfl)
      · simp [hb]
    obtain ⟨hst_e, hout_e, hne_e, hun_e, hnp_e, hfw_e⟩ := ih
      (fun e he => hes_no_ext e (.tail _ he))
      (by dsimp only [Ω_nx]; split <;> simp [SymState.setAnon, hstat_cur])
      (fun B' hB' hc' => let ⟨B, hB, hid, hc, _⟩ := hdep_bwd B' hB'; hid ▸ hnonEnd_cur B hB (hc.symm.trans hc'))
      (fun B' hB' hc' => let ⟨B, hB, hid, hc, _⟩ := hdep_bwd B' hB'
        (fn_uniqueAbsAt_of_map_id_eq hmap_nx).mpr (hid ▸ huniq_cur B hB (hc.symm.trans hc')))
      (fun s hs => by
        obtain ⟨B, hB, hc, e, he, hcs⟩ := hlive_cur s hs
        obtain ⟨B', hB', _, hc', _, hsub, _⟩ := hdep_fwd B hB
        exact ⟨B', hB', hc'.trans hc, e, hsub e he, hcs⟩)
      (fun B' hB' e' he' s ty' R hor => by
        obtain ⟨B, hB, _, hc, hback⟩ := hdep_bwd B' hB'
        rcases hback e' he' with heB | ⟨R_c, rfl⟩
        · exact hnoProj_cur B hB e' heB s ty' R (hor.imp id fun ⟨b, hc', h⟩ => ⟨b, hc.symm.trans hc', h⟩)
        · rcases hor with h_a | ⟨_, _, h_b⟩
          · injection h_a with hs_eq; exact hs_eq ▸ hnot_σ
          · cases h_b)
    exact ⟨hst_e,
      (fun os hos => by rcases List.mem_cons.mp hos with rfl | htl; exact hnot_σ; exact hout_e os htl),
      hne_e, hun_e, hnp_e,
      (fun B₀ hB₀ => by
        obtain ⟨B₁, hB₁, hid₁, hc₁, hr₁, hsub₁, _⟩ := hdep_fwd B₀ hB₀
        obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hfw_e B₁ hB₁
        exact ⟨B, hB, hid.trans hid₁, hc.trans hc₁, hr.trans hr₁, fun x hx hok => hsub x (hsub₁ x hx) hok⟩)⟩
  | @projBorrows Ω₀ Ω_e σ ty ty' R R' es_tl out_tl links_tl ancId A_anc pre suf hanc huniq hentries _ _ _ _ ih =>
    have hnot_σ : σ ∉ initResExtProjSyms initRes :=
      hnoProj_cur A_anc (List.mem_of_find?_eq_some hanc) (.projLoans σ ty' R')
        (hentries ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) σ ty' R' (Or.inl rfl)
    have hmap_nx : (Ω₀.updateAbsEntries ancId (pre ++ suf)).abs.map RegionAbs.id = Ω₀.abs.map RegionAbs.id := by
      dsimp only [SymState.updateAbsEntries]; rw [List.map_map]
      exact List.map_congr_left fun _ _ => by dsimp only [Function.comp_apply]; split <;> rfl
    obtain ⟨hst_e, hout_e, hne_e, hun_e, hnp_e, hfw_e⟩ := ih
      (fun e he => hes_no_ext e (.tail _ he))
      hstat_cur
      (fun B' hB' hc' => by
        simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
        have hcB : B.canEnd = false := by split at hc' <;> exact hc'
        have hidB : (if B.id == ancId then { B with entries := pre ++ suf } else B).id = B.id := by split <;> rfl
        rw [hidB]; exact hnonEnd_cur B hB hcB)
      (fun B' hB' hc' => by
        simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
        have hcB : B.canEnd = false := by split at hc' <;> exact hc'
        have hidB : (if B.id == ancId then { B with entries := pre ++ suf } else B).id = B.id := by split <;> rfl
        rw [hidB]; exact (fn_uniqueAbsAt_of_map_id_eq hmap_nx).mpr (huniq_cur B hB hcB))
      (fun s hs => by
        obtain ⟨B, hB, hc, e, he, hcs⟩ := hlive_cur s hs
        by_cases hid : B.id = ancId
        · have hBA := fn_abs_eq_of_findAbs?_id hanc huniq hB hid; subst hBA
          have hne_e : e ≠ .projLoans σ ty' R' := fun heq => by
            subst heq; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs
            exact hnot_σ (hcs ▸ hs)
          exact ⟨{ B with entries := pre ++ suf }, List.mem_map.mpr ⟨B, hB, by simp [hid]⟩, hc,
            e, feps_mem_pre_suf_of_ne hentries he hne_e, hcs⟩
        · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hid]⟩, hc, e, he, hcs⟩)
      (fun B' hB' e' he' s ty₀ R₀ hor => by
        simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
        by_cases hid : B.id = ancId
        · have hBA := fn_abs_eq_of_findAbs?_id hanc huniq hB hid; subst hBA
          simp only [beq_iff_eq.mpr hid, ↓reduceIte] at he' hor
          exact hnoProj_cur B hB e' (feps_mem_of_mem_pre_suf hentries he') s ty₀ R₀ hor
        · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at he' hor
          exact hnoProj_cur B hB e' he' s ty₀ R₀ hor)
    exact ⟨hst_e, hout_e, hne_e, hun_e, hnp_e, fun B₀ hB₀ => by
      by_cases hid : B₀.id = ancId
      · have hBA := fn_abs_eq_of_findAbs?_id hanc huniq hB₀ hid; subst hBA
        obtain ⟨B, hB, hidB, hcB, hrB, hsub⟩ :=
          hfw_e { B₀ with entries := pre ++ suf } (List.mem_map.mpr ⟨B₀, hB₀, by simp [hid]⟩)
        refine ⟨B, hB, hidB, hcB, hrB, fun x hx hok => hsub x (feps_mem_pre_suf_of_ne hentries hx ?_) hok⟩
        rcases hok with h1 | ⟨_, _, _, _, h2⟩
        · exact (h1 σ ty' R').1
        · intro h; cases h2.symm.trans h
      · obtain ⟨B, hB, hidB, hcB, hrB, hsub⟩ :=
          hfw_e B₀ (List.mem_map.mpr ⟨B₀, hB₀, by simp [beq_false_of_ne hid]⟩)
        exact ⟨B, hB, hidB, hcB, hrB, hsub⟩⟩
  | @symProjBorrow Ω₀ Ω_e σ ty ty' R R' es_tl out_tl links_tl ancId A_anc pre suf hanc huniq hentries _ _ _ _ ih =>
    have hnot_σ : σ ∉ initResExtProjSyms initRes := hes_no_ext _ (.head _) σ ty R rfl
    have hmap_nx : (Ω₀.updateAbsEntries ancId (pre ++ suf)).abs.map RegionAbs.id = Ω₀.abs.map RegionAbs.id := by
      dsimp only [SymState.updateAbsEntries]; rw [List.map_map]
      exact List.map_congr_left fun _ _ => by dsimp only [Function.comp_apply]; split <;> rfl
    obtain ⟨hst_e, hout_e, hne_e, hun_e, hnp_e, hfw_e⟩ := ih
      (fun e he => hes_no_ext e (.tail _ he))
      hstat_cur
      (fun B' hB' hc' => by
        simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
        have hcB : B.canEnd = false := by split at hc' <;> exact hc'
        have hidB : (if B.id == ancId then { B with entries := pre ++ suf } else B).id = B.id := by split <;> rfl
        rw [hidB]; exact hnonEnd_cur B hB hcB)
      (fun B' hB' hc' => by
        simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
        have hcB : B.canEnd = false := by split at hc' <;> exact hc'
        have hidB : (if B.id == ancId then { B with entries := pre ++ suf } else B).id = B.id := by split <;> rfl
        rw [hidB]; exact (fn_uniqueAbsAt_of_map_id_eq hmap_nx).mpr (huniq_cur B hB hcB))
      (fun s hs => by
        obtain ⟨B, hB, hc, e, he, hcs⟩ := hlive_cur s hs
        by_cases hid : B.id = ancId
        · have hBA := fn_abs_eq_of_findAbs?_id hanc huniq hB hid; subst hBA
          have hne_e : e ≠ .symProj σ ty' R' true := fun heq => by
            subst heq; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs
            exact hnot_σ (hcs ▸ hs)
          exact ⟨{ B with entries := pre ++ suf }, List.mem_map.mpr ⟨B, hB, by simp [hid]⟩, hc,
            e, feps_mem_pre_suf_of_ne hentries he hne_e, hcs⟩
        · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hid]⟩, hc, e, he, hcs⟩)
      (fun B' hB' e' he' s ty₀ R₀ hor => by
        simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
        by_cases hid : B.id = ancId
        · have hBA := fn_abs_eq_of_findAbs?_id hanc huniq hB hid; subst hBA
          simp only [beq_iff_eq.mpr hid, ↓reduceIte] at he' hor
          exact hnoProj_cur B hB e' (feps_mem_of_mem_pre_suf hentries he') s ty₀ R₀ hor
        · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at he' hor
          exact hnoProj_cur B hB e' he' s ty₀ R₀ hor)
    exact ⟨hst_e, hout_e, hne_e, hun_e, hnp_e, fun B₀ hB₀ => by
      by_cases hid : B₀.id = ancId
      · have hBA := fn_abs_eq_of_findAbs?_id hanc huniq hB₀ hid; subst hBA
        obtain ⟨B, hB, hidB, hcB, hrB, hsub⟩ :=
          hfw_e { B₀ with entries := pre ++ suf } (List.mem_map.mpr ⟨B₀, hB₀, by simp [hid]⟩)
        refine ⟨B, hB, hidB, hcB, hrB, fun x hx hok => hsub x (feps_mem_pre_suf_of_ne hentries hx ?_) hok⟩
        rcases hok with h1 | ⟨s, _, _, hs_mem, h2⟩
        · exact (h1 σ ty' R').2
        · intro h; subst h; injection h2 with hs_eq; exact hnot_σ (hs_eq ▸ hs_mem)
      · obtain ⟨B, hB, hidB, hcB, hrB, hsub⟩ :=
          hfw_e B₀ (List.mem_map.mpr ⟨B₀, hB₀, by simp [beq_false_of_ne hid]⟩)
        exact ⟨B, hB, hidB, hcB, hrB, hsub⟩⟩

/-- Unified preservation of `CharonExtPinInvData` across `endAbsFlat` and `endAbsDag`. -/
theorem of_endAbs
    {allowNested : Bool} {Ω Ω_mid Ω_fin : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {slotRes slotRes' : SlotResMap sc.ctx GF} {U : LLBC.Loan → Option Nat}
    {edges edges' : List (HandoffEdge sc.ctx GF)} {ectx ectx' : EdgeResCtx sc.ctx GF}
    {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {extRet : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    (hA : Ω.findAbs? aid = some A) (hcanNow : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms allowNested aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hfin : Ω_fin = Ω_mid ∨ Ω_fin = Ω_mid.removeParentAll aid)
    (hsr : slotRes' = slotRes ∨ ∃ io, slotRes' = dagEnd_slotRes' slotRes io outSyms)
    (hedges : ∀ e ∈ edges', e ∈ edges)
    (hectx : ectx'.edgeRes = ectx.edgeRes)
    (hfilter_nonLoan : ∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
      (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
        (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω_fin L S slotRes' U edges' ectx' F_abs' shrReqs extRet := by
  have hcA : A.canEnd = true := by
    dsimp only [RegionAbs.canEndNow] at hcanNow
    exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcanNow).1).1
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hnot_init : aid ∉ initResAbsIds initRes :=
    os_findAbs?_id hA ▸ hpin.not_mem_initRes_of_canEnd_self hA_mem hcA
  have hmem_rm : ∀ {B : RegionAbs}, B ∈ Ω.abs → B.canEnd = false → B ∈ (Ω.removeAbs aid).abs := fun {B} hB hcB =>
    List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr fun heq => hnot_init (heq ▸ hpin.nonEndOnlyInit B hB hcB)⟩
  obtain ⟨hstat_m, hout_m, hne_m, hun_m, hnp_m, hfw_m⟩ := feps_releaseAbsEntriesSyms_spec hrel
    (fun e he σ ty R heq => hpin.noExtProjLoans A hA_mem e he σ ty R (Or.inr ⟨false, hcA, heq⟩))
    rfl
    (fun B hB hc => hpin.nonEndOnlyInit B (List.mem_filter.mp hB).1 hc)
    (fun B hB hc => fn_uniqueAbsAt_removeAbs (hpin.nonEndAbsUnique B (List.mem_filter.mp hB).1 hc))
    (fun σ hσ => let ⟨B, hB, hc, e, he, _, hcs⟩ := hpin.exists_live_extProjSym hσ; ⟨B, hmem_rm hB hc, hc, e, he, hcs⟩)
    (fun B hB => hpin.noExtProjLoans B (List.mem_filter.mp hB).1)
  have hfin_fwd : ∀ B ∈ Ω_mid.abs, ∃ B' ∈ Ω_fin.abs,
      B'.id = B.id ∧ B'.canEnd = B.canEnd ∧ B'.regions = B.regions ∧ B'.entries = B.entries := fun B hB => by
    rcases hfin with rfl | rfl
    · exact ⟨B, hB, rfl, rfl, rfl, rfl⟩
    · exact ⟨B.removeParent aid, List.mem_map_of_mem hB, rfl, rfl, rfl, rfl⟩
  have hfin_bwd : ∀ B' ∈ Ω_fin.abs, ∃ B ∈ Ω_mid.abs,
      B'.id = B.id ∧ B'.canEnd = B.canEnd ∧ B'.entries = B.entries := fun B' hB' => by
    rcases hfin with rfl | rfl
    · exact ⟨B', hB', rfl, rfl, rfl⟩
    · simp only [SymState.removeParentAll, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
      exact ⟨B, hB, rfl, rfl, rfl⟩
  have hfin_map : Ω_fin.abs.map RegionAbs.id = Ω_mid.abs.map RegionAbs.id := by
    rcases hfin with rfl | rfl
    · rfl
    · dsimp only [SymState.removeParentAll]; rw [List.map_map]; rfl
  have hfin_stat : Ω_fin.staticLoans = Ω.staticLoans := by
    rcases hfin with rfl | rfl <;> exact hstat_m
  exact hpin.step_core
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun ℓ ty hst => by simpa [SymState.getStaticLoan?, hfin_stat] using hpin.staticSub ℓ ty hst)
    (fun _ _ => rfl)
    (fun ℓ _ => by rcases hsr with rfl | ⟨_, rfl⟩ <;> rfl)
    hpin.extMutUNone
    (fun ⟨s, r⟩ hp _ => by
      rcases hsr with rfl | ⟨io, rfl⟩
      · rfl
      · have hs_mem : s ∈ initResExtProjSyms initRes := initResExtProjKeys_fst_mem_syms hp
        have hnone : outSyms.find? (fun os => os.2.2.hasBorrows && (os.2.1 == s)) = none :=
          List.find?_eq_none.mpr fun os hos hcond =>
            hout_m os hos ((beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hcond).2) ▸ hs_mem)
        funext τ a; dsimp only [dagEnd_slotRes']; rw [hnone])
    (fun p hp => by
      obtain ⟨B₀, hB₀, hid₀, hc₀, hr₀, hsub₀⟩ := hpin.initMainAlive p hp
      obtain ⟨B_m, hBm, hid_m, hc_m, hr_m, hsub_m⟩ := hfw_m B₀ (hmem_rm hB₀ hc₀)
      obtain ⟨B', hB', hid', hc', hr', hent'⟩ := hfin_fwd B_m hBm
      refine ⟨B', hB', hid'.trans (hid_m.trans hid₀), hc'.trans (hc_m.trans hc₀),
        (hr'.trans hr_m) ▸ hr₀, fun e he => ?_⟩
      rw [hent']
      rcases hsub₀ e he with hm | ⟨s, τ₀, τ', R', rfl, hsh, hρR, hm⟩
      · rcases hpin.extMainEntryShapes p.1 e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · exact Or.inl (hsub_m _ hm (Or.inl fun _ _ _ => ⟨by simp, by simp⟩))
        · exact Or.inl (hsub_m _ hm (Or.inl fun _ _ _ => ⟨by simp, by simp⟩))
        · exact Or.inl (hsub_m _ hm (Or.inl fun _ _ _ => ⟨by simp, by simp⟩))
      · exact Or.inr ⟨s, τ₀, τ', R', rfl, hsh, hρR,
          hsub_m _ hm (Or.inl fun _ _ _ => ⟨by simp, by simp⟩)⟩)
    (fun p hp => by
      obtain ⟨B₀, hB₀, hid₀, hc₀, hr₀, hsub₀⟩ := hpin.initPipeAlive p hp
      obtain ⟨B_m, hBm, hid_m, hc_m, hr_m, hsub_m⟩ := hfw_m B₀ (hmem_rm hB₀ hc₀)
      obtain ⟨B', hB', hid', hc', hr', hent'⟩ := hfin_fwd B_m hBm
      refine ⟨B', hB', hid'.trans (hid_m.trans hid₀), hc'.trans (hc_m.trans hc₀),
        (hr'.trans hr_m) ▸ hr₀, fun e he hne_k => ?_⟩
      rw [hent']
      obtain ⟨s, τ, R, rfl⟩ := hpin.extPipeEntryShapes p.1 e he
      have hs_mem : s ∈ initResExtProjSyms initRes :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_filterMap.mpr ⟨_, he, rfl⟩⟩)
      exact hsub_m _ (hsub₀ _ he hne_k) (Or.inr ⟨s, τ, R, hs_mem, rfl⟩))
    (fun B' hB' hc' => let ⟨B, hB, hid, hc, _⟩ := hfin_bwd B' hB'; hid ▸ hne_m B hB (hc.symm.trans hc'))
    (fun B' hB' hc' => let ⟨B, hB, hid, hc, _⟩ := hfin_bwd B' hB'
      (fn_uniqueAbsAt_of_map_id_eq hfin_map).mpr (hid ▸ hun_m B hB (hc.symm.trans hc')))
    (fun e he => hpin.noInitEdges e (hedges e he))
    (fun _ _ _ _ => by rw [hectx]; exact .rfl)
    hpin.extShrRetiredPin hpin.initShrReqsEmpty
    (fun p hp ℓ₀ τ₀ he => by
      obtain ⟨B₀, hB₀, hid₀, hz₀⟩ := hpin.initExtShrFracOne p hp ℓ₀ τ₀ he
      have hi : B₀.id ∈ initResAbsIds initRes := hid₀ ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
      have hc₀ := hpin.canEnd_false_of_mem_initRes hB₀ hi
      have hB₀_rm := hmem_rm hB₀ hc₀
      obtain ⟨B_m, hBm, hid_m, _⟩ := hfw_m B₀ hB₀_rm
      obtain ⟨B', hB', hid', _⟩ := hfin_fwd B_m hBm
      have hflt : (.borrowShr ℓ₀ τ₀, AbsEntryFrac.shr 1) ∈
          (B'.entries.zip (F_abs' B'.id)).filter (fun (e, _) => !e.isActiveLoan) := by
        rw [hfilter_nonLoan B' hB' B₀ hB₀_rm (hid'.trans hid_m)]
        exact List.mem_filter.mpr ⟨hz₀, rfl⟩
      exact ⟨B', hB', (hid'.trans hid_m).trans hid₀, (List.mem_filter.mp hflt).1⟩)
    (fun ℓ_p hm => (hpin.initOutShrAliveOrRetired ℓ_p hm).imp
      (fun ⟨ℓ_now, snap, B₀, hB₀, hid₀, he₀, rest⟩ => by
        have hc₀ := hpin.canEnd_false_of_mem_initRes hB₀ hid₀
        obtain ⟨B_m, hBm, hid_m, _, _, hsub_m⟩ := hfw_m B₀ (hmem_rm hB₀ hc₀)
        obtain ⟨B', hB', hid', _, _, hent'⟩ := hfin_fwd B_m hBm
        exact ⟨ℓ_now, snap, B', hB', (hid'.trans hid_m).symm ▸ hid₀,
          hent' ▸ hsub_m _ he₀ (Or.inl fun _ _ _ => ⟨by simp, by simp⟩), rest⟩) id)
    (fun B' hB' e' he' s ty R hor => by
      obtain ⟨B, hB, _, hc, hent⟩ := hfin_bwd B' hB'
      exact hnp_m B hB e' (hent ▸ he') s ty R (hor.imp id fun ⟨b, hc', h⟩ => ⟨b, hc.symm.trans hc', h⟩))


/-- Unified preservation of `CharonExtPinInvData` across `mergeAbs` and `mergeParentChild`. -/
theorem of_mergeAbs
    {Ω : SymState} {X₁ A₁ A₂ A_merged : RegionAbs}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {slotRes : SlotResMap sc.ctx GF} {U : LLBC.Loan → Option Nat}
    {edges : List (HandoffEdge sc.ctx GF)} {ectx : EdgeResCtx sc.ctx GF}
    {F_abs : AbsId → List AbsEntryFrac} {fs_m : List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {extRet : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hX₁ : X₁.id = A₁.id ∧ X₁.canEnd = A₁.canEnd ∧ X₁.regions = A₁.regions ∧
      X₁.entries = A₁.entries ∧ (∀ q ∈ X₁.parents, q ∈ A₁.parents))
    (hmerge : MergeAbs X₁ A₂ A_merged)
    (hcans : ((!A₁.canEnd) && (!A₂.canEnd)) = false)
    (h1_nc : !A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents)
    (h2_nc : !A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hedges_wf : HandoffEdgesWF Ω edges)
    (hectx_wf : EdgeResCtxWF Ω ectx)
    (hreq0 : ∀ id, shrReqs id = [])
    (hF_shr : ∀ ℓ₀ τ₀ q₀,
      ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₁.entries.zip (F_abs A₁.id) ∨
       ((.borrowShr ℓ₀ τ₀, q₀) ∈ A₂.entries.zip (F_abs A₂.id) ∧ ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries)) →
      (.borrowShr ℓ₀ τ₀, q₀) ∈ A_merged.entries.zip
        ((fun id => if id == A_merged.id then fs_m else F_abs id) A_merged.id)) :
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
      A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun id =>
      if id == A_merged.id then shrReqs A₁.id ++ shrReqs A₂.id
      else if (id == A₁.id) || (id == A₂.id) then [] else shrReqs id
    let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == A_merged.id then fs_m else F_abs id
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω' L S slotRes U (dagCompose_edges A₁.id A₂.id A_merged.id edges)
      (dagCompose_ectx ectx X₁ A₂ A_merged.id) F_abs' shrReqs' extRet := by
  intro Ω' shrReqs' F_abs'
  obtain ⟨hX₁_id, hX₁_can, hX₁_reg, hX₁_ent, hX₁_par⟩ := hX₁
  obtain ⟨hm_can, hm_reg, hm_bm, hm_bs, hm_pb, hm_sp, hm_ls, hm_sub⟩ := feps_mergeAbs_spec hmerge
  have hA₁_mem : A₁ ∈ Ω.abs := List.mem_of_find?_eq_some hA₁
  have hA₂_mem : A₂ ∈ Ω.abs := List.mem_of_find?_eq_some hA₂
  let Ω_rem := ((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
    A_merged.id A₂.id).dedupParentsAll
  let rwP : RegionAbs → RegionAbs := fun B =>
    { ((B.rewriteParent A_merged.id A₁.id).rewriteParent A_merged.id A₂.id) with
      parents := ((B.rewriteParent A_merged.id A₁.id).rewriteParent A_merged.id A₂.id).parents.eraseDups }
  have hrem_abs : Ω_rem.abs = ((Ω.abs.filter (·.id != A₁.id)).filter (·.id != A₂.id)).map rwP := by
    dsimp only [Ω_rem, SymState.removeAbs, SymState.rewriteParentAll, SymState.dedupParentsAll, rwP]
    rw [List.map_map, List.map_map]; rfl
  have hrwP_fields : ∀ B : RegionAbs, (rwP B).id = B.id ∧ (rwP B).canEnd = B.canEnd ∧
      (rwP B).regions = B.regions ∧ (rwP B).entries = B.entries := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have hnd' : (Ω'.abs.map RegionAbs.id).Nodup := by
    dsimp only [Ω', SymState.pushAbs]
    rw [List.map_append, List.map_singleton, hrem_abs, List.map_map]
    have hid_comp : (RegionAbs.id ∘ rwP) = RegionAbs.id := rfl
    rw [hid_comp]
    have hnd_flt : (((Ω.abs.filter (·.id != A₁.id)).filter (·.id != A₂.id)).map RegionAbs.id).Nodup :=
      hectx_wf.1.sublist (List.Sublist.map _ (List.filter_sublist.trans List.filter_sublist))
    refine List.nodup_append.mpr ⟨hnd_flt, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx y hy heq => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy; subst heq
    obtain ⟨B, hB, hidB⟩ := List.mem_map.mp hx
    exact hfresh ⟨B, hB, hidB⟩
  have hno_ext_mut₁ : ∀ ℓ ∈ sc.ext.mutLoans, ∀ ty, .loanMut ℓ ty ∉ X₁.entries := fun ℓ hm ty hmem => by
    rw [hX₁_ent] at hmem
    exact hwf.countingWF.mutCons.extDisjMut ℓ hm (Or.inr (Or.inr ⟨A₁, hA₁_mem,
      List.any_eq_true.mpr ⟨.loanMut ℓ ty, hmem, by simp [AbsProjEntry.containsLoanMut]⟩⟩))
  have hno_ext_shr₁ : ∀ ℓ ∈ sc.ext.shrLoans, ∀ sn, .loanShr ℓ sn ∉ X₁.entries := fun ℓ hm sn hmem => by
    rw [hX₁_ent] at hmem
    exact hwf.countingWF.shrBacked.extShrDisjShr ℓ hm (Or.inr (Or.inr (Or.inr ⟨A₁, hA₁_mem,
      List.any_eq_true.mpr ⟨.loanShr ℓ sn, hmem, by simp [AbsProjEntry.containsLoanShr]⟩⟩)))
  have hno_ext_pl₁ : ∀ σ ∈ initResExtProjSyms initRes, ∀ τ₁ R₁, .projLoans σ τ₁ R₁ ∉ X₁.entries :=
    fun σ hσ τ₁ R₁ hmem => by
      rw [hX₁_ent] at hmem
      exact hpin.noExtProjLoans A₁ hA₁_mem _ hmem σ τ₁ R₁ (Or.inl rfl) hσ
  have hm_init_cases :
      (A₁.canEnd = true ∧ A₂.canEnd = true ∧ A_merged.canEnd = true ∧
        A₁.id ∉ initResAbsIds initRes ∧ A₂.id ∉ initResAbsIds initRes ∧ A_merged.id ∉ initResAbsIds initRes) ∨
      (A₁.canEnd = false ∧ A₂.canEnd = true ∧ A_merged.canEnd = false ∧
        A_merged.id = A₁.id ∧ A₂.id ∉ initResAbsIds initRes ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents) ∨
      (A₁.canEnd = true ∧ A₂.canEnd = false ∧ A_merged.canEnd = false ∧
        A_merged.id = A₂.id ∧ A₁.id ∉ initResAbsIds initRes ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents) := by
    cases hc1 : A₁.canEnd <;> cases hc2 : A₂.canEnd
    · simp [hc1, hc2] at hcans
    · obtain ⟨hid_m, hp₂, hnw₂⟩ := h1_nc (by simp [hc1])
      exact Or.inr (Or.inl ⟨rfl, rfl, by simp [hm_can, hX₁_can, hc1, hc2], hid_m,
        hpin.not_mem_initRes_of_canEnd_self hA₂_mem hc2, hp₂, hnw₂⟩)
    · obtain ⟨hid_m, hp₁, hnw₁⟩ := h2_nc (by simp [hc2])
      exact Or.inr (Or.inr ⟨rfl, rfl, by simp [hm_can, hX₁_can, hc1, hc2], hid_m,
        hpin.not_mem_initRes_of_canEnd_self hA₁_mem hc1, hp₁, hnw₁⟩)
    · have hni1 := hpin.not_mem_initRes_of_canEnd_self hA₁_mem hc1
      have hni2 := hpin.not_mem_initRes_of_canEnd_self hA₂_mem hc2
      have hnim : A_merged.id ∉ initResAbsIds initRes := fun hm => by
        obtain ⟨B₀, hB₀, hid₀, hc₀, _⟩ := hpin.uniqueAbsAt_of_mem_initRes hm
        have hne1 : B₀.id ≠ A₁.id := fun h => hni1 (h ▸ hid₀ ▸ hm)
        have hne2 : B₀.id ≠ A₂.id := fun h => hni2 (h ▸ hid₀ ▸ hm)
        exact hfresh ⟨B₀, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB₀, bne_iff_ne.mpr hne1⟩, bne_iff_ne.mpr hne2⟩, hid₀⟩
      exact Or.inl ⟨rfl, rfl, by simp [hm_can, hX₁_can, hc1, hc2], hni1, hni2, hnim⟩
  have hmain_entry_to_merged : ∀ {ρ : RegionVar} (hρ_ord : ρ ∈ initRes.info.outlivesDagOrder)
      {e : AbsProjEntry} (he : e ∈ initRes.extEntries ρ),
      (InitExtEntryAlive ρ A₁.entries e ∨ InitExtEntryAlive ρ A₂.entries e) →
      InitExtEntryAlive ρ A_merged.entries e := fun {ρ} hρ_ord {e} he hor => by
    rcases hor with ha | ha
    · rcases ha with hm | ⟨σ, τ₀, τ', R', rfl, hsh, hρR, hm⟩
      · rcases hpin.extMainEntryShapes ρ e he with ⟨ℓ, τ, rfl⟩ | ⟨ℓ, τ, rfl⟩ | ⟨σ, τ, rfl⟩
        · exact Or.inl (hm_bm ℓ τ (hno_ext_mut₁ ℓ (hpin.extMutLoansMem ρ hρ_ord ℓ (.ignored τ) he))
            (Or.inl (hX₁_ent ▸ hm)))
        · exact Or.inl (hm_bs ℓ τ (hno_ext_shr₁ ℓ (hpin.extShrLoansMem ρ hρ_ord ℓ τ he))
            (Or.inl (hX₁_ent ▸ hm)))
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hpin.mainKeysEq ▸ hρ_ord)
          have hσ : σ ∈ initResExtProjSyms initRes :=
            List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_filterMap.mpr ⟨_, he, rfl⟩⟩)
          exact Or.inl (hm_pb σ τ [p.1] (hno_ext_pl₁ σ hσ) (Or.inl (hX₁_ent ▸ hm)))
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hpin.mainKeysEq ▸ hρ_ord)
        have hσ : σ ∈ initResExtProjSyms initRes :=
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_filterMap.mpr ⟨_, he, rfl⟩⟩)
        exact Or.inr ⟨σ, τ₀, τ', R', rfl, hsh, hρR, hm_pb σ τ' R' (hno_ext_pl₁ σ hσ) (Or.inl (hX₁_ent ▸ hm))⟩
    · rcases ha with hm | ⟨σ, τ₀, τ', R', rfl, hsh, hρR, hm⟩
      · rcases hpin.extMainEntryShapes ρ e he with ⟨ℓ, τ, rfl⟩ | ⟨ℓ, τ, rfl⟩ | ⟨σ, τ, rfl⟩
        · exact Or.inl (hm_bm ℓ τ (hno_ext_mut₁ ℓ (hpin.extMutLoansMem ρ hρ_ord ℓ (.ignored τ) he)) (Or.inr hm))
        · exact Or.inl (hm_bs ℓ τ (hno_ext_shr₁ ℓ (hpin.extShrLoansMem ρ hρ_ord ℓ τ he)) (Or.inr hm))
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hpin.mainKeysEq ▸ hρ_ord)
          have hσ : σ ∈ initResExtProjSyms initRes :=
            List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_filterMap.mpr ⟨_, he, rfl⟩⟩)
          exact Or.inl (hm_pb σ τ [p.1] (hno_ext_pl₁ σ hσ) (Or.inr hm))
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hpin.mainKeysEq ▸ hρ_ord)
        have hσ : σ ∈ initResExtProjSyms initRes :=
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_filterMap.mpr ⟨_, he, rfl⟩⟩)
        exact Or.inr ⟨σ, τ₀, τ', R', rfl, hsh, hρR, hm_pb σ τ' R' (hno_ext_pl₁ σ hσ) (Or.inr hm)⟩
  exact hpin.step_core
    (fun _ _ => rfl) (fun _ _ => rfl) hpin.staticSub
    (fun _ _ => rfl) (fun _ _ => rfl) hpin.extMutUNone (fun _ _ _ => rfl)
    (fun p hp => by
      have hp_ord : p.1 ∈ initRes.info.outlivesDagOrder := hpin.mainKeysEq ▸ List.mem_map_of_mem hp
      obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initMainAlive p hp
      by_cases h1 : B.id = A₁.id
      · have hEq := fn_abs_eq_of_findAbs?_id hA₁ huniq₁ hB h1; subst hEq
        obtain ⟨hid_m, _, _⟩ := h1_nc (by simp [hc])
        exact ⟨A_merged, List.mem_append_right _ List.mem_cons_self, hid_m.trans hid,
          by simp [hm_can, hX₁_can, hc],
          (hm_reg p.1).mpr (Or.inl (hX₁_reg ▸ hr)),
          fun e he => hmain_entry_to_merged hp_ord he (Or.inl (hsub e he))⟩
      · by_cases h2 : B.id = A₂.id
        · have hEq := fn_abs_eq_of_findAbs?_id hA₂ huniq₂ hB h2; subst hEq
          obtain ⟨hid_m, _, _⟩ := h2_nc (by simp [hc])
          exact ⟨A_merged, List.mem_append_right _ List.mem_cons_self, hid_m.trans hid,
            by rw [hm_can, hc, Bool.and_false],
            (hm_reg p.1).mpr (Or.inr hr),
            fun e he => hmain_entry_to_merged hp_ord he (Or.inr (hsub e he))⟩
        · have hB_flt : B ∈ (Ω.abs.filter (·.id != A₁.id)).filter (·.id != A₂.id) :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr h1⟩, bne_iff_ne.mpr h2⟩
          exact ⟨rwP B, List.mem_append_left _ (hrem_abs ▸ List.mem_map_of_mem hB_flt), hid, hc, hr, hsub⟩)
    (fun p hp => by
      obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initPipeAlive p hp
      by_cases h1 : B.id = A₁.id
      · have hEq := fn_abs_eq_of_findAbs?_id hA₁ huniq₁ hB h1; subst hEq
        obtain ⟨hid_m, _, _⟩ := h1_nc (by simp [hc])
        refine ⟨A_merged, List.mem_append_right _ List.mem_cons_self, hid_m.trans hid,
          by simp [hm_can, hX₁_can, hc], (hm_reg p.1).mpr (Or.inl (hX₁_reg ▸ hr)), fun e he hne => ?_⟩
        obtain ⟨σ, τ, R, rfl⟩ := hpin.extPipeEntryShapes p.1 e he
        exact hm_sp σ τ R true (Or.inl (hX₁_ent ▸ hsub _ he hne))
      · by_cases h2 : B.id = A₂.id
        · have hEq := fn_abs_eq_of_findAbs?_id hA₂ huniq₂ hB h2; subst hEq
          obtain ⟨hid_m, _, _⟩ := h2_nc (by simp [hc])
          refine ⟨A_merged, List.mem_append_right _ List.mem_cons_self, hid_m.trans hid,
            by rw [hm_can, hc, Bool.and_false], (hm_reg p.1).mpr (Or.inr hr), fun e he hne => ?_⟩
          obtain ⟨σ, τ, R, rfl⟩ := hpin.extPipeEntryShapes p.1 e he
          exact hm_sp σ τ R true (Or.inr (hsub _ he hne))
        · have hB_flt : B ∈ (Ω.abs.filter (·.id != A₁.id)).filter (·.id != A₂.id) :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr h1⟩, bne_iff_ne.mpr h2⟩
          exact ⟨rwP B, List.mem_append_left _ (hrem_abs ▸ List.mem_map_of_mem hB_flt), hid, hc, hr, hsub⟩)
    (fun B' hB' hc' => by
      rcases List.mem_append.mp hB' with h_rem | h_m
      · rw [hrem_abs, List.mem_map] at h_rem; rcases h_rem with ⟨B, hBf, rfl⟩
        exact hpin.nonEndOnlyInit B (List.mem_filter.mp (List.mem_filter.mp hBf).1).1 hc'
      · simp only [List.mem_singleton] at h_m; subst h_m
        rcases hm_init_cases with ⟨_, _, hcm, _⟩ | ⟨hc1, _, _, hid_m, _⟩ | ⟨_, hc2, _, hid_m, _⟩
        · rw [hcm] at hc'; cases hc'
        · exact hid_m ▸ hpin.nonEndOnlyInit A₁ hA₁_mem hc1
        · exact hid_m ▸ hpin.nonEndOnlyInit A₂ hA₂_mem hc2)
    (fun B' _ _ => fn_uniqueAbsAt_of_nodup hnd' B'.id)
    (fun e' he' => by
      obtain ⟨e, he, hrem_e⟩ := List.mem_filterMap.mp he'
      have ⟨hni_p, hni_c⟩ := hpin.noInitEdges e he
      obtain ⟨_, _, ⟨C, hC, hidC, hpC⟩⟩ := hedges_wf e he
      rcases hm_init_cases with ⟨_, _, _, _, _, hnim⟩ | ⟨_, _, _, hid_m, _, hp₂, hnw₂⟩ | ⟨_, _, _, hid_m, _, hp₁, hnw₁⟩
      · dsimp only [dagCompose_remapEdge] at hrem_e
        split at hrem_e; · cases hrem_e
        split at hrem_e; · injection hrem_e with h_eq; subst h_eq; exact ⟨hnim, hni_c⟩
        split at hrem_e; · injection hrem_e with h_eq; subst h_eq; exact ⟨hni_p, hnim⟩
        split at hrem_e; · injection hrem_e with h_eq; subst h_eq; exact ⟨hni_p, hnim⟩
        injection hrem_e with h_eq; subst h_eq; exact ⟨hni_p, hni_c⟩
      · have haim : A₁.id ∈ initResAbsIds initRes := hpin.nonEndOnlyInit A₁ hA₁_mem ‹A₁.canEnd = false›
        have hne_p1 : e.prodId ≠ A₁.id := fun h => hni_p (h ▸ haim)
        have hne_c1 : e.consId ≠ A₁.id := fun h => hni_c (h ▸ haim)
        have hne_p2 : e.prodId ≠ A₂.id := fun h => hnw₂ C hC (h ▸ hpC)
        have hne_c2 : e.consId ≠ A₂.id := fun h => by
          have hCA₂ := fn_abs_eq_of_findAbs?_id hA₂ huniq₂ hC (hidC.trans h)
          rw [hCA₂, hp₂] at hpC; cases hpC
        dsimp only [dagCompose_remapEdge] at hrem_e
        simp only [beq_false_of_ne hne_p1, beq_false_of_ne hne_c1, beq_false_of_ne hne_p2, beq_false_of_ne hne_c2,
          Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrem_e
        subst hrem_e; exact ⟨hni_p, hni_c⟩
      · have haim : A₂.id ∈ initResAbsIds initRes := hpin.nonEndOnlyInit A₂ hA₂_mem ‹A₂.canEnd = false›
        have hne_p2 : e.prodId ≠ A₂.id := fun h => hni_p (h ▸ haim)
        have hne_c2 : e.consId ≠ A₂.id := fun h => hni_c (h ▸ haim)
        have hne_p1 : e.prodId ≠ A₁.id := fun h => hnw₁ C hC (h ▸ hpC)
        have hne_c1 : e.consId ≠ A₁.id := fun h => by
          have hCA₁ := fn_abs_eq_of_findAbs?_id hA₁ huniq₁ hC (hidC.trans h)
          rw [hCA₁, hp₁] at hpC; cases hpC
        dsimp only [dagCompose_remapEdge] at hrem_e
        simp only [beq_false_of_ne hne_p1, beq_false_of_ne hne_c1, beq_false_of_ne hne_p2, beq_false_of_ne hne_c2,
          Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrem_e
        subst hrem_e; exact ⟨hni_p, hni_c⟩)
    (fun p c m h_init => by
      have hsep_emp : ∀ {P Q : IProp GF}, (P ⊣⊢@{IProp GF} iprop(emp)) → (Q ⊣⊢@{IProp GF} iprop(emp)) →
          (iprop(P ∗ Q) ⊣⊢@{IProp GF} iprop(emp)) :=
        fun hP hQ => (BI.sep_congr hP hQ).trans (BI.emp_sep (PROP := IProp GF))
      have hite_emp : ∀ (b : Bool) {P : IProp GF}, (b = true → (P ⊣⊢@{IProp GF} iprop(emp))) →
          ((if b then P else iprop(emp)) ⊣⊢@{IProp GF} iprop(emp)) := fun b {_} hP => by
        cases b
        · exact .rfl
        · exact hP rfl
      refine .trans ?_ (hpin.noInitEdgeRes p c m h_init).symm
      dsimp only [dagCompose_ectx]
      by_cases hp_m : p == A_merged.id
      · simp only [hp_m, ↓reduceIte]
        have hp_eq : p = A_merged.id := beq_iff_eq.mp hp_m
        refine hsep_emp (hite_emp _ fun hc_in => ?_) (hite_emp _ fun hc_in => ?_)
        · rcases h_init with hp_i | hc_i
          · rcases hm_init_cases with ⟨_, _, _, _, _, hnim⟩ | ⟨hc1, _, _, _, _⟩ | ⟨_, _, _, _, _, _, hnw₁⟩
            · exact absurd (hp_eq ▸ hp_i) hnim
            · exact hpin.noInitEdgeRes X₁.id c _ (Or.inl (hX₁_id ▸ hpin.nonEndOnlyInit A₁ hA₁_mem hc1))
            · exfalso
              have hcm := ((hectx_wf.2.2.1 A₁ hA₁_mem).2 c).mp (hX₁_id ▸ List.contains_iff_mem.mp hc_in)
              rcases hcm with ⟨C, hC, _, hpC⟩; exact hnw₁ C hC hpC
          · exact hpin.noInitEdgeRes X₁.id c _ (Or.inr hc_i)
        · rcases h_init with hp_i | hc_i
          · rcases hm_init_cases with ⟨_, _, _, _, _, hnim⟩ | ⟨_, _, _, _, _, _, hnw₂⟩ | ⟨_, hc2, _, _, _⟩
            · exact absurd (hp_eq ▸ hp_i) hnim
            · exfalso
              have hcm := ((hectx_wf.2.2.1 A₂ hA₂_mem).2 c).mp (List.contains_iff_mem.mp hc_in)
              rcases hcm with ⟨C, hC, _, hpC⟩; exact hnw₂ C hC hpC
            · exact hpin.noInitEdgeRes A₂.id c _ (Or.inl (hpin.nonEndOnlyInit A₂ hA₂_mem hc2))
          · exact hpin.noInitEdgeRes A₂.id c _ (Or.inr hc_i)
      · simp only [hp_m, Bool.false_eq_true, ↓reduceIte]
        by_cases hc_m : c == A_merged.id
        · simp only [hc_m, ↓reduceIte]
          have hc_eq : c = A_merged.id := beq_iff_eq.mp hc_m
          refine hsep_emp (hite_emp _ fun hp_in => ?_) (hite_emp _ fun hp_in => ?_)
          · rcases h_init with hp_i | hc_i
            · exact hpin.noInitEdgeRes p X₁.id _ (Or.inl hp_i)
            · rcases hm_init_cases with ⟨_, _, _, _, _, hnim⟩ | ⟨hc1, _, _, _, _⟩ | ⟨_, _, _, _, _, hp₁, _⟩
              · exact absurd (hc_eq ▸ hc_i) hnim
              · exact hpin.noInitEdgeRes p X₁.id _ (Or.inr (hX₁_id ▸ hpin.nonEndOnlyInit A₁ hA₁_mem hc1))
              · exfalso
                have := hX₁_par p (List.contains_iff_mem.mp hp_in)
                rw [hp₁] at this; cases this
          · rcases h_init with hp_i | hc_i
            · exact hpin.noInitEdgeRes p A₂.id _ (Or.inl hp_i)
            · rcases hm_init_cases with ⟨_, _, _, _, _, hnim⟩ | ⟨_, _, _, _, _, hp₂, _⟩ | ⟨_, hc2, _, _, _⟩
              · exact absurd (hc_eq ▸ hc_i) hnim
              · rw [hp₂] at hp_in; cases hp_in
              · exact hpin.noInitEdgeRes p A₂.id _ (Or.inr (hpin.nonEndOnlyInit A₂ hA₂_mem hc2))
        · simp only [hc_m, Bool.false_eq_true, ↓reduceIte]
          exact hpin.noInitEdgeRes p c m h_init)
    hpin.extShrRetiredPin
    (fun aid _ => by
      dsimp only [shrReqs']; split <;> first | simp [hreq0] | (split <;> simp [hreq0]))
    (fun p hp ℓ₀ τ₀ he => by
      have hp_ord : p.1 ∈ initRes.info.outlivesDagOrder := hpin.mainKeysEq ▸ List.mem_map_of_mem hp
      have hℓ₀ : ℓ₀ ∈ sc.ext.shrLoans := hpin.extShrLoansMem p.1 hp_ord ℓ₀ τ₀ he
      have hno_ls₁ : ∀ sn, .loanShr ℓ₀ sn ∉ A₁.entries := fun sn hm =>
        hwf.countingWF.shrBacked.extShrDisjShr ℓ₀ hℓ₀ (Or.inr (Or.inr (Or.inr ⟨A₁, hA₁_mem,
          List.any_eq_true.mpr ⟨.loanShr ℓ₀ sn, hm, by simp [AbsProjEntry.containsLoanShr]⟩⟩)))
      obtain ⟨B₀, hB₀, hid₀, hz₀⟩ := hpin.initExtShrFracOne p hp ℓ₀ τ₀ he
      have hi : B₀.id ∈ initResAbsIds initRes := hid₀ ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
      have hc₀ := hpin.canEnd_false_of_mem_initRes hB₀ hi
      by_cases h1 : B₀.id = A₁.id
      · have hEq := fn_abs_eq_of_findAbs?_id hA₁ huniq₁ hB₀ h1; subst hEq
        obtain ⟨hid_m, _, _⟩ := h1_nc (by simp [hc₀])
        exact ⟨A_merged, List.mem_append_right _ List.mem_cons_self, hid_m.trans hid₀,
          hF_shr ℓ₀ τ₀ (.shr 1) (Or.inl hz₀)⟩
      · by_cases h2 : B₀.id = A₂.id
        · have hEq := fn_abs_eq_of_findAbs?_id hA₂ huniq₂ hB₀ h2; subst hEq
          obtain ⟨hid_m, _, _⟩ := h2_nc (by simp [hc₀])
          exact ⟨A_merged, List.mem_append_right _ List.mem_cons_self, hid_m.trans hid₀,
            hF_shr ℓ₀ τ₀ (.shr 1) (Or.inr ⟨hz₀, hno_ls₁⟩)⟩
        · have hB_flt : B₀ ∈ (Ω.abs.filter (·.id != A₁.id)).filter (·.id != A₂.id) :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB₀, bne_iff_ne.mpr h1⟩, bne_iff_ne.mpr h2⟩
          have hne_m : B₀.id ≠ A_merged.id := fun h => hfresh ⟨B₀, hB_flt, h⟩
          exact ⟨rwP B₀, List.mem_append_left _ (hrem_abs ▸ List.mem_map_of_mem hB_flt), hid₀,
            by dsimp only [F_abs', rwP]; simp [beq_false_of_ne hne_m, hz₀]⟩)
    (fun ℓ_p hm => (hpin.initOutShrAliveOrRetired ℓ_p hm).imp
      (fun ⟨ℓ_now, snap, B₀, hB₀, hid₀, he₀, rest⟩ => by
        have hc₀ := hpin.canEnd_false_of_mem_initRes hB₀ hid₀
        by_cases h1 : B₀.id = A₁.id
        · have hEq := fn_abs_eq_of_findAbs?_id hA₁ huniq₁ hB₀ h1; subst hEq
          obtain ⟨hid_m, _, _⟩ := h1_nc (by simp [hc₀])
          exact ⟨ℓ_now, snap, A_merged, List.mem_append_right _ List.mem_cons_self, hid_m ▸ hid₀,
            hm_ls ℓ_now snap (Or.inl (hX₁_ent ▸ he₀)), rest⟩
        · by_cases h2 : B₀.id = A₂.id
          · have hEq := fn_abs_eq_of_findAbs?_id hA₂ huniq₂ hB₀ h2; subst hEq
            obtain ⟨hid_m, _, _⟩ := h2_nc (by simp [hc₀])
            exact ⟨ℓ_now, snap, A_merged, List.mem_append_right _ List.mem_cons_self, hid_m ▸ hid₀,
              hm_ls ℓ_now snap (Or.inr he₀), rest⟩
          · have hB_flt : B₀ ∈ (Ω.abs.filter (·.id != A₁.id)).filter (·.id != A₂.id) :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB₀, bne_iff_ne.mpr h1⟩, bne_iff_ne.mpr h2⟩
            exact ⟨ℓ_now, snap, rwP B₀, List.mem_append_left _ (hrem_abs ▸ List.mem_map_of_mem hB_flt), hid₀, he₀, rest⟩) id)
    (fun B' hB' e' he' σ ty R hor => by
      rcases List.mem_append.mp hB' with h_rem | h_m
      · rw [hrem_abs, List.mem_map] at h_rem; rcases h_rem with ⟨B, hBf, rfl⟩
        exact hpin.noExtProjLoans B (List.mem_filter.mp (List.mem_filter.mp hBf).1).1 e' he' σ ty R hor
      · simp only [List.mem_singleton] at h_m; subst h_m
        rcases hm_sub e' he' with he₁ | he₂
        · exact hpin.noExtProjLoans A₁ hA₁_mem e' (hX₁_ent ▸ he₁) σ ty R
            (hor.imp id fun ⟨b, hcm, h⟩ => ⟨b, by rw [hm_can, hX₁_can] at hcm; exact ((Bool.and_eq_true _ _).mp hcm).1, h⟩)
        · exact hpin.noExtProjLoans A₂ hA₂_mem e' he₂ σ ty R
            (hor.imp id fun ⟨b, hcm, h⟩ => ⟨b, by rw [hm_can] at hcm; exact ((Bool.and_eq_true _ _).mp hcm).2, h⟩))

/-- Shared helper for `freshMutLoanAbs_ok`, `reborrowMutBorAbs_ok`, and `reborrowMutLoanAbs_ok`. -/
private theorem of_freshOrReborrowMutAbs
    {Ω Ω₁ : SymState} {ℓ_new : LLBC.Loan} {A_new : RegionAbs}
    {L L' : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {slotRes slotRes' : SlotResMap sc.ctx GF} {U U' : LLBC.Loan → Option Nat}
    {edges : List (HandoffEdge sc.ctx GF)} {ectx ectx' : EdgeResCtx sc.ctx GF}
    {F_abs : AbsId → List AbsEntryFrac} {f_new : List AbsEntryFrac}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {extRet : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    (hpin : CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      Ω L S slotRes U edges ectx F_abs shrReqs extRet)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (habs₁ : Ω₁.abs = Ω.abs) (hstat₁ : Ω₁.staticLoans = Ω.staticLoans)
    (hfreshLoan : Ω.LoanFresh ℓ_new) (hfreshAbs : Ω.AbsIdFresh A_new.id)
    (hcan : A_new.canEnd = true)
    (hno_pl : ∀ e ∈ A_new.entries, ∀ σ ty R, e ≠ .projLoans σ ty R ∧ ∀ b, e ≠ .symProj σ ty R b)
    (hL : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hsr_loan : ∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan ℓ) = slotRes (.loan ℓ))
    (hsr_proj : ∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r))
    (hU : ∀ ℓ ∈ Ω.allLoans, U' (L' ℓ) = U (L ℓ))
    (hectx : ectx'.edgeRes = ectx.edgeRes) :
    CharonExtPinInvData sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
      (Ω₁.pushAbs A_new) L' S slotRes' U' edges ectx'
      (fun id => if id == A_new.id then f_new else F_abs id) shrReqs extRet := by
  have hnot_mut : ℓ_new ∉ sc.ext.mutLoans := hwf.countingWF.mutCons.loanFresh_not_mem_extLoans hfreshLoan
  have hnot_shr : ℓ_new ∉ sc.ext.shrLoans := fun hm => by
    obtain ⟨B, hB, _, hbs⟩ := hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ_new hm
    exact hfreshLoan (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inr ⟨B, hB, hbs⟩)))
  exact hpin.of_pushAbsList (As := [A_new]) habs₁
    (fun ℓ ty hst => ⟨by simpa [SymState.getStaticLoan?, hstat₁] using hst,
      hL ℓ fun h => hfreshLoan (Or.inr (Or.inr (Or.inl (Option.isSome_iff_exists.mpr ⟨ty, h ▸ hst⟩))))⟩)
    (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨hfreshAbs, hcan⟩)
    (fun B hB e he σ ty R hor => by
      simp only [List.mem_singleton] at hB; subst hB
      rcases hor with h1 | ⟨b, h2⟩
      · exact absurd h1 (hno_pl e he σ ty R).1
      · exact absurd h2 ((hno_pl e he σ ty R).2 b))
    (fun ℓ hor => hL ℓ fun h => by
      subst h
      rcases hor with hs | hm | ⟨B, hB, hcl⟩
      · exact hnot_shr hs
      · exact hnot_mut hm
      · exact hfreshLoan (Or.inr (Or.inr (Or.inr ⟨B, hB, hcl⟩))))
    (fun _ _ => rfl)
    (fun ℓ hm => hsr_loan ℓ fun h => hnot_mut (h ▸ hm))
    (fun p _ _ => hsr_proj p.1 p.2)
    (fun ℓ hm hu0 => by
      have hmem : ℓ ∈ Ω.allLoans := by
        by_cases ha : ℓ ∈ Ω.allLoans
        · exact ha
        · exact absurd hm (hwf.countingWF.mutCons.loanFresh_not_mem_extLoans
            (mt (mem_allLoans_iff_containsLoan Ω ℓ).mpr ha))
      have hne : ℓ ≠ ℓ_new := fun h => hnot_mut (h ▸ hm)
      rw [← hpin.extMutL ℓ hm, ← hL ℓ hne, hU ℓ hmem, hpin.extMutL ℓ hm, hu0])
    hectx
    (fun id hid => by
      have hne : id ≠ A_new.id := fun h => hpin.not_mem_initRes_of_fresh hfreshAbs (h ▸ hid)
      simp [beq_false_of_ne hne])
    (fun _ _ => rfl)

end ExtPinStepHelpers

end CharonExtPinInvData

/-! ## Section 2: Concrete `charonExtPinHook` Step-Stability Instances -/

section ConcreteHookInstances

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Concrete `CharonExtPinExprStable` for `charonExtPinHook`. -/
theorem charonExtPinHook_exprStable
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult) (L₀ : LLBC.Loan → LLBC.Loan)
    (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF)
    (initOutShrPhysLoans : List LLBC.Loan) :
    CharonExtPinExprStable sc
      (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) := by
  intro Ω₁ Ω₂ L₁ L₂ S₁ S₂ sr₁ sr₂ U₁ U₂ edges ectx₁ ectx₂ F_abs shrReqs extRet
    habs hstat hL hS hsr_loan hsr_proj _hsr_edge hU hedRes _hcons hpin
  exact hpin.of_expr_step
    (congrArg (List.map RegionAbs.id) habs)
    (fun A hA hc => ⟨A, habs ▸ hA, rfl, hc, rfl, fun _ hm _ => hm⟩)
    (fun p hp => let ⟨A, hA, rest⟩ := hpin.initPipeAlive p hp; ⟨A, habs ▸ hA, rest⟩)
    (fun A' hA' => ⟨A', habs ▸ hA', rfl, rfl, fun _ hm _ _ _ _ => Or.inl hm⟩)
    hstat hL
    (fun ℓp hsome => by
      obtain ⟨pin, hpin₁⟩ := Option.isSome_iff_exists.mp hsome
      exact (hS ℓp pin hpin₁).trans hpin₁.symm)
    (fun ℓ hm => hsr_loan ℓ (Or.inl hm))
    (fun p _ _ => hsr_proj p.1 p.2)
    (fun ℓ hm hU₁ => (hpin.extMutL ℓ hm ▸ hU (L₁ ℓ) ⟨ℓ, Or.inr hm, rfl⟩).trans hU₁)
    hedRes
    (fun B' hB' B hB hid hc' _ _ _ hz => by
      have hEq := fn_abs_eq_of_uniqueAbsAt (hpin.nonEndAbsUnique B' (habs ▸ hB') hc')
        (habs ▸ hB') rfl hB hid.symm
      exact hEq ▸ hz)
    (fun _ _ => rfl)

/-- Concrete `CharonExtPinUnsizeMutStable` for `charonExtPinHook`. -/
theorem charonExtPinHook_unsizeMutStable
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult) (L₀ : LLBC.Loan → LLBC.Loan)
    (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF)
    (initOutShrPhysLoans : List LLBC.Loan) :
    CharonExtPinUnsizeMutStable sc
      (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ habs hstat _ huns harr hpin =>
    hpin.of_registerUnsizedLoan habs hstat huns harr

/-- Concrete `ReorgExtPinStable` for `charonExtPinHook` across all 6 `Reorg` categories. -/
theorem charonExtPinHook_reorgStable
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult) (L₀ : LLBC.Loan → LLBC.Loan)
    (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF)
    (initOutShrPhysLoans : List LLBC.Loan) :
    ReorgExtPinStable sc
      (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) where
  borrows hstep hisBorrow _ L S slotRes U edges ectx F_abs shrReqs extRet
      L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'
      hL hS_bor hS_loan hret_sub hS_ret' hshr_step hsr hU hedges hectx hF hreq hpin := by
    rcases hisBorrow with
      ⟨h_loan, ℓ, snap, h1, _, _, h4, h5, heq⟩ |
      ⟨h_bor, v, v_bot, _, _, _, h4, heq⟩ |
      ⟨Ω₁, Ω₂, Ω₃, h_loan, h_bor, ℓ, ty_bor, ty_loan, v, v_bor, _, _, _, _, _, _, _, _, _, h9, h10, heq⟩ |
      ⟨Ω₁, h_loan, h_bor, ℓ, ty, v_in, v_out, h1, _, _, _, _, _, _, h8, _, h10, heq⟩ |
      ⟨Ω₁, aid, idx, C, h_bor, ℓ, ty, v_in, v_out, valOf, h1, _, _, _, _, h6, _, _, h9, _, h11, _, heq⟩
    · cases heq
      exact hpin.of_endShrLoanAbs h1 h4 h5 hL hS_bor hS_loan hret_sub hS_ret' hshr_step hsr hU hedges hectx hF hreq
    · cases heq
      have habs : _ = _ := SymHole.write?_abs_eq h4
      exact hpin.of_borrowsCore (SymHole.write?_staticLoans_eq h4)
        (congrArg (List.map RegionAbs.id) habs)
        (fun B hB => ⟨B, habs ▸ hB, rfl, rfl, rfl, fun _ hx _ => hx⟩)
        (fun B' hB' => ⟨B', habs ▸ hB', rfl, rfl, fun _ hm _ _ _ _ => hm⟩)
        hL hS_bor hS_loan hret_sub hS_ret' hshr_step hsr hU hedges hectx hF hreq
    · cases heq
      have habs : _ = _ := (SymHole.write?_abs_eq h10).trans (SymHole.write?_abs_eq h9)
      have hstat : _ = _ := (SymHole.write?_staticLoans_eq h10).trans (SymHole.write?_staticLoans_eq h9)
      exact hpin.of_borrowsCore hstat (congrArg (List.map RegionAbs.id) habs)
        (fun B hB => ⟨B, habs ▸ hB, rfl, rfl, rfl, fun _ hx _ => hx⟩)
        (fun B' hB' => ⟨B', habs ▸ hB', rfl, rfl, fun _ hm _ _ _ _ => hm⟩)
        hL hS_bor hS_loan hret_sub hS_ret' hshr_step hsr hU hedges hectx hF hreq
    · cases heq
      cases h_loan with
      | absHole _ _ _ => simp [SymLoanTarget.absId?] at h1
      | symHole h_l =>
        have habs : _ = _ := (SymHole.write?_abs_eq h10).trans (SymHole.write?_abs_eq h8)
        have hstat : _ = _ := (SymHole.write?_staticLoans_eq h10).trans (SymHole.write?_staticLoans_eq h8)
        exact hpin.of_borrowsCore hstat (congrArg (List.map RegionAbs.id) habs)
          (fun B hB => ⟨B, habs ▸ hB, rfl, rfl, rfl, fun _ hx _ => hx⟩)
          (fun B' hB' => ⟨B', habs ▸ hB', rfl, rfl, fun _ hm _ _ _ _ => hm⟩)
          hL hS_bor hS_loan hret_sub hS_ret' hshr_step hsr hU hedges hectx hF hreq
    · cases heq
      exact hpin.of_endMutLoanAbs h1 h6 h9 h11 hL hS_bor hS_loan hret_sub hS_ret' hshr_step hsr hU hedges hectx hF hreq
  expandRef hstep hisRef hwf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hL hS hsr_l hsr_p hU hedges hectx_er _ hF hreq hret hpin :=
    hpin.of_expandSymB hstep hisRef hwf hL hS hsr_l hsr_p hU hedges hectx_er hF hreq hret
  splitPending env_exec hstep hisSplit _ _ _ _ _ _ _ _ _ _ _ _ hF hectx' hpin :=
    hpin.of_splitPending env_exec hstep hisSplit hF hectx'
  expandAdt hstep hisExpand _ _ _ _ _ _ _ _ _ _ _ hslot hF_disj hpin :=
    hpin.of_expandAdt hstep hisExpand hslot hF_disj
  endAbsFlat := fun _ hA _ hcan _ hrel _ _ _ _ _ _ _ _ _ _ _ _ hflt _ _ hpin =>
    hpin.of_endAbs hA hcan hrel (Or.inl rfl) (Or.inl rfl) (fun _ h => h) rfl hflt
  endAbsDag := fun env_exec _ _ _ _ _ _ _ hA _ hcan hrel _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsr hedges hectx _ hflt _ _ hpin =>
    hpin.of_endAbs hA hcan hrel (Or.inr rfl) (Or.inr ⟨env_exec.innerOrigin, hsr⟩)
      (fun e he => (List.mem_filter.mp (hedges ▸ he)).1) (by rw [hectx]; rfl) hflt

/-- Concrete `EndAbsExtPinStable` for `charonExtPinHook`. -/
theorem charonExtPinHook_endAbsStable
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult) (L₀ : LLBC.Loan → LLBC.Loan)
    (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF)
    (initOutShrPhysLoans : List LLBC.Loan)
    (hendable : ∀ Ω L S slotRes U edges ectx F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans
        Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndableFlatMutResolvable sc Ω) :
    EndAbsExtPinStable sc
      (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) :=
  EndAbsExtPinStable.of_reorgExtPinStable sc
    (charonExtPinHook_reorgStable sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans)
    hendable

/-- Concrete `StateRelJoinExtPinStable` for `charonExtPinHook` across all 6 `M56` rules. -/
theorem charonExtPinHook_joinStable
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult) (L₀ : LLBC.Loan → LLBC.Loan)
    (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF)
    (initOutShrPhysLoans : List LLBC.Loan) :
    StateRelJoinExtPinStable sc
      (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) where
  eraseAnon_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpin :=
    hpin.of_loc_anon_update rfl (fun _ _ h => h) (fun _ _ => rfl)
  weakenToBot_ok _ _ _ _ _ _ _ _ _ hwrite _ _ _ _ _ _ _ _ _ hpin :=
    hpin.of_loc_anon_update (SymHole.write?_abs_eq hwrite)
      (fun _ _ h => by simpa [SymState.getStaticLoan?, SymHole.write?_staticLoans_eq hwrite] using h)
      (fun _ _ => rfl)
  moveToAnon_ok := fun Ω Ω₁ _ v u _ _ _ _ _ hwrite _ _ _ _ _ _ _ _ _ hpin => by
    have habs : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hwrite
    exact hpin.of_loc_anon_update (Ω₂ := Ω₁.setAnon u v) habs
      (fun _ _ h => by simpa [SymState.setAnon, SymState.getStaticLoan?, SymHole.write?_staticLoans_eq hwrite] using h)
      (fun _ _ => rfl)
  substSymB_ok _ _ _ _ hfresh hvalid _ _ _ _ _ _ _ _ _ hpin :=
    hpin.of_substSymB hfresh hvalid
  substLoan_evac _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL hpin :=
    hpin.of_substLoan_evac hL
  substLoan_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwf hfresh hvalid hnotStat hsr_l hsr_p her _ hpin :=
    hpin.of_substLoan hwf hfresh hvalid hnotStat hsr_l hsr_p her

/-- Concrete `StateRelExtPinStable` for `charonExtPinHook` across all 25 `M53..M56` rules. -/
theorem charonExtPinHook_stateRelStable
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult) (L₀ : LLBC.Loan → LLBC.Loan)
    (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF)
    (initOutShrPhysLoans : List LLBC.Loan) :
    StateRelExtPinStable sc
      (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) where
  valToSym_ok _ _ _ _ _ _ _ _ _ _ _ _ hwrite _ _ _ _ _ _ _ _ _ hpin :=
    hpin.of_loc_anon_update (SymHole.write?_abs_eq hwrite)
      (fun _ _ h => by simpa [SymState.getStaticLoan?, SymHole.write?_staticLoans_eq hwrite] using h)
      (fun _ _ => rfl)
  valToSymB_ok _ _ _ _ σ ty aid _ As _ _ _ _ _ _ _ _ _ _ _ _ hfreshSym hfreshAbs htoAbs hwrite
      _ _ _ _ _ _ _ _ _ _ _ _ hsr hpin :=
    hpin.of_pushAbsList (As := [{ id := aid, regions := _, entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }])
      (SymHole.write?_abs_eq hwrite)
      (fun _ _ h => ⟨by simpa [SymState.getStaticLoan?, SymHole.write?_staticLoans_eq hwrite] using h, rfl⟩)
      (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact ⟨hfreshAbs, rfl⟩)
      (fun B hB e he s τ R hor => by
        simp only [List.mem_singleton] at hB; subst hB
        rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨A₀, hA₀, he₀⟩ := List.mem_flatMap.mp h1
          have hnp := (feps_toAbs_no_projLoan htoAbs A₀ hA₀).2 e he₀ s τ R
          rcases hor with ha | ⟨b, hb⟩
          · exact absurd ha hnp.1
          · exact absurd hb (hnp.2 b)
        · obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp h2
          rcases hor with ha | ⟨_, hb⟩
          · injection ha with hs_eq; exact hs_eq ▸ hpin.not_mem_extProjSyms_of_fresh hfreshSym
          · cases hb)
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun ℓ _ => hsr (.loan ℓ) fun _ h => by cases h)
      (fun ⟨s, r⟩ hp _ => hsr (.proj s r) fun r' h => by
        injection h with hs_eq
        exact hpin.not_mem_extProjSyms_of_fresh hfreshSym (hs_eq ▸ initResExtProjKeys_fst_mem_syms hp))
      (fun _ _ h => h) rfl
      (fun id hid => by
        have hne : id ≠ aid := fun h => hpin.not_mem_initRes_of_fresh hfreshAbs (h ▸ hid)
        simp [beq_false_of_ne hne])
      (fun _ _ => rfl)
  anonToAbs_ok Ω u v _ As hwf hlook _ htoAbs hfresh _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hsr_l hsr_p hU her hF _ hpin :=
    hpin.of_pushAbsList rfl (fun _ _ h => ⟨h, rfl⟩)
      (fun A hA => ⟨hfresh A hA, (feps_toAbs_no_projLoan htoAbs A hA).1⟩)
      (fun A hA e he s τ R hor => by
        have hnp := (feps_toAbs_no_projLoan htoAbs A hA).2 e he s τ R
        rcases hor with ha | ⟨b, hb⟩
        · exact absurd ha hnp.1
        · exact absurd hb (hnp.2 b))
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun ℓ hm => hsr_l ℓ (Bool.eq_false_iff.mpr fun hv =>
        hwf.countingWF.mutCons.extDisjMut ℓ hm (Or.inr (Or.inl ⟨u, v, hlook, hv⟩))))
      (fun p _ _ => hsr_p p.1 p.2)
      (fun ℓ hm hu0 => by rw [← hpin.extMutL ℓ hm, hU ℓ hm, hpin.extMutL ℓ hm, hu0])
      her
      (fun id hid => hF id fun A hA hEq => hpin.not_mem_initRes_of_fresh (hfresh A hA) (hEq ▸ hid))
      (fun _ _ => rfl)
  borToAbs_ok Ω _ h v _ _ As hwf hread _ _ _ _ _ _ htoAbs hfresh hwrite _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hsr_l hsr_p hU her hF _ hpin :=
    hpin.of_pushAbsList (SymHole.write?_abs_eq hwrite)
      (fun _ _ hst => ⟨by simpa [SymState.getStaticLoan?, SymHole.write?_staticLoans_eq hwrite] using hst, rfl⟩)
      (fun A hA => ⟨hfresh A hA, (feps_toAbs_no_projLoan htoAbs A hA).1⟩)
      (fun A hA e he s τ R hor => by
        have hnp := (feps_toAbs_no_projLoan htoAbs A hA).2 e he s τ R
        rcases hor with ha | ⟨b, hb⟩
        · exact absurd ha hnp.1
        · exact absurd hb (hnp.2 b))
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun ℓ hm => hsr_l ℓ (Bool.eq_false_iff.mpr fun hv =>
        hwf.countingWF.mutCons.extDisjMut ℓ hm (feps_hole_read_containsLoanMut hread hv)))
      (fun p _ _ => hsr_p p.1 p.2)
      (fun ℓ hm hu0 => by rw [← hpin.extMutL ℓ hm, hU ℓ hm, hpin.extMutL ℓ hm, hu0])
      her
      (fun id hid => hF id fun A hA hEq => hpin.not_mem_initRes_of_fresh (hfresh A hA) (hEq ▸ hid))
      (fun _ _ => rfl)
  pushEmptyAbs_ok _ aid _ hfresh _ _ _ _ _ _ _ _ _ _ hpin :=
    hpin.of_pushAbs hfresh rfl (fun _ h => by cases h)
      (fun id hid => by
        have hne : id ≠ aid := fun h => hpin.not_mem_initRes_of_fresh hfresh (h ▸ hid)
        simp [beq_false_of_ne hne])
  absPerm_ok _ A _ hA huniq hperm _ _ _ _ _ _ _ _ _ _ _ hF_perm hpin :=
    hpin.of_absPerm hA huniq hperm (fun id hne => by simp [beq_false_of_ne hne]) (by simpa using hF_perm)
  absEndDupSharedBorrow_ok Ω Ω' aid idx hst hwf L S slotRes U edges ectx F_abs shrReqs extRet fs' hF_pres hpin := by
    generalize hst_eq : StateRelStep.absEndDupSharedBorrow aid idx = st at hst
    cases hst with
    | @absEndDupSharedBorrow A _ ℓ ty₁ ty₂ pre suf hA huniq hes _ hloan =>
      injection hst_eq with haid hidx; subst haid hidx
      let es' := pre ++ [AbsProjEntry.borrowShr ℓ ty₁] ++ suf
      have hfind' : ((Ω.updateAbsEntries A.id es').findAbs? A.id).map (·.entries) = some es' := by
        dsimp only [SymState.findAbs?, SymState.updateAbsEntries]
        have haux : ∀ (xs : List RegionAbs),
            (xs.map fun B => if B.id == A.id then { B with entries := es' } else B).find? (·.id == A.id) =
            (xs.find? (·.id == A.id)).map fun B => { B with entries := es' } := by
          intro xs; induction xs with
          | nil => rfl
          | cons B xs ih =>
            rw [List.map_cons, List.find?_cons, List.find?_cons]
            by_cases hb : B.id = A.id
            · simp only [beq_iff_eq.mpr hb, ↓reduceIte, Option.map]
            · simp only [beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte]; exact ih
        rw [haux]; dsimp only [SymState.findAbs?] at hA; rw [hA]; rfl
      have hsub_ent : ∀ x ∈ A.entries, x ≠ .borrowShr ℓ ty₂ → x ∈ es' := fun x hx hne => by
        rw [hes] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_append.mp h1 with h1a | h1b
          · exact List.mem_append_left _ (List.mem_append_left _ h1a)
          · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h1b
            rcases h1b with rfl | rfl
            · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
            · exact absurd rfl hne
        · exact List.mem_append_right _ h2
      have hmap_id : (Ω.updateAbsEntries A.id es').abs.map RegionAbs.id = Ω.abs.map RegionAbs.id := by
        dsimp only [SymState.updateAbsEntries]; rw [List.map_map]
        exact List.map_congr_left fun _ _ => by dsimp only [Function.comp_apply]; split <;> rfl
      exact hpin.step_core (fun _ _ => rfl) (fun _ _ => rfl) hpin.staticSub
        (fun _ _ => rfl) (fun _ _ => rfl) hpin.extMutUNone (fun _ _ _ => rfl)
        (fun p hp => by
          have hp_ord : p.1 ∈ initRes.info.outlivesDagOrder := hpin.mainKeysEq ▸ List.mem_map_of_mem hp
          obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initMainAlive p hp
          by_cases hBA : B.id = A.id
          · have hBeq := fn_abs_eq_of_findAbs?_id hA huniq hB hBA; subst hBeq
            refine ⟨{ B with entries := es' }, List.mem_map.mpr ⟨B, hB, by simp only [beq_self_eq_true, ↓reduceIte]; rfl⟩, hid, hc, hr, fun e he => ?_⟩
            rcases hsub e he with hm | ⟨s, τ₀, τ', R', rfl, hsh, hρR, hm⟩
            · rcases hpin.extMainEntryShapes p.1 e he with ⟨_, _, rfl⟩ | ⟨ℓ₀, τ₀, rfl⟩ | ⟨_, _, rfl⟩
              · exact Or.inl (hsub_ent _ hm (by simp))
              · have hne : ℓ₀ ≠ ℓ := fun h =>
                  hwf.countingWF.shrBacked.extShrDisjShr ℓ₀ (hpin.extShrLoansMem p.1 hp_ord ℓ₀ τ₀ he) (h ▸ hloan)
                exact Or.inl (hsub_ent _ hm fun h => by injection h with hq; exact hne hq)
              · exact Or.inl (hsub_ent _ hm (by simp))
            · exact Or.inr ⟨s, τ₀, τ', R', rfl, hsh, hρR, hsub_ent _ hm (by simp)⟩
          · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBA]⟩, hid, hc, hr, hsub⟩)
        (fun p hp => by
          obtain ⟨B, hB, hid, hc, hr, hsub⟩ := hpin.initPipeAlive p hp
          by_cases hBA : B.id = A.id
          · have hBeq := fn_abs_eq_of_findAbs?_id hA huniq hB hBA; subst hBeq
            refine ⟨{ B with entries := es' }, List.mem_map.mpr ⟨B, hB, by simp only [beq_self_eq_true, ↓reduceIte]; rfl⟩, hid, hc, hr, fun e he hne => ?_⟩
            obtain ⟨_, _, _, heq⟩ := hpin.extPipeEntryShapes p.1 e he
            exact hsub_ent e (hsub e he hne) (fun h => by cases heq.symm.trans h)
          · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBA]⟩, hid, hc, hr, hsub⟩)
        (fun B' hB' hc' => by
          simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
          have hcB : B.canEnd = false := by split at hc' <;> exact hc'
          have hidB : (if B.id == A.id then { B with entries := es' } else B).id = B.id := by split <;> rfl
          rw [hidB]; exact hpin.nonEndOnlyInit B hB hcB)
        (fun B' hB' hc' => by
          simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
          have hcB : B.canEnd = false := by split at hc' <;> exact hc'
          have hidB : (if B.id == A.id then { B with entries := es' } else B).id = B.id := by split <;> rfl
          rw [hidB]; exact (fn_uniqueAbsAt_of_map_id_eq hmap_id).mpr (hpin.nonEndAbsUnique B hB hcB))
        hpin.noInitEdges (fun _ _ _ _ => .rfl) hpin.extShrRetiredPin hpin.initShrReqsEmpty
        (fun p hp ℓ₀ τ₀ he => by
          have hp_ord : p.1 ∈ initRes.info.outlivesDagOrder := hpin.mainKeysEq ▸ List.mem_map_of_mem hp
          have hnot_ls : ¬ Ω.containsLoanShr ℓ₀ :=
            hwf.countingWF.shrBacked.extShrDisjShr ℓ₀ (hpin.extShrLoansMem p.1 hp_ord ℓ₀ τ₀ he)
          obtain ⟨B, hB, hid, hz⟩ := hpin.initExtShrFracOne p hp ℓ₀ τ₀ he
          by_cases hBA : B.id = A.id
          · have hBeq := fn_abs_eq_of_findAbs?_id hA huniq hB hBA; subst hBeq
            have hz' := hF_pres ℓ₀ τ₀ 1 (by simpa [hA] using hz) hnot_ls
            rw [hfind'] at hz'; dsimp only [Option.getD] at hz'
            exact ⟨{ B with entries := es' }, List.mem_map.mpr ⟨B, hB, by simp only [beq_self_eq_true, ↓reduceIte]; rfl⟩, hid, by simpa using hz'⟩
          · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBA]⟩, hid,
              by simp [beq_false_of_ne hBA, hz]⟩)
        (fun ℓ_p hm => (hpin.initOutShrAliveOrRetired ℓ_p hm).imp
          (fun ⟨ℓ_now, snap, B, hB, hid, heB, rest⟩ => by
            by_cases hBA : B.id = A.id
            · have hBeq := fn_abs_eq_of_findAbs?_id hA huniq hB hBA; subst hBeq
              exact ⟨ℓ_now, snap, { B with entries := es' }, List.mem_map.mpr ⟨B, hB, by simp only [beq_self_eq_true, ↓reduceIte]; rfl⟩, hid,
                hsub_ent _ heB (by simp), rest⟩
            · exact ⟨ℓ_now, snap, B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hBA]⟩, hid, heB, rest⟩) id)
        (fun B' hB' e' he' σ ty R hor => by
          simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
          by_cases hid : B.id = A.id
          · have hBeq := fn_abs_eq_of_findAbs?_id hA huniq hB hid; subst hBeq
            simp only [beq_self_eq_true, ↓reduceIte] at he' hor
            have heB : e' ∈ B.entries := by
              rw [hes]
              rcases List.mem_append.mp he' with h1 | h2
              · rcases List.mem_append.mp h1 with h1a | h1b
                · exact List.mem_append_left _ (List.mem_append_left _ h1a)
                · simp only [List.mem_singleton] at h1b; subst h1b
                  exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
              · exact List.mem_append_right _ h2
            exact hpin.noExtProjLoans B hB e' heB σ ty R hor
          · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at he' hor
            exact hpin.noExtProjLoans B hB e' he' σ ty R hor)
    | _ => cases hst_eq
  absEndSharedLoanDrop_ok {γt_w Ω Ω' env_exec aid} wit {A ℓ snap pre suf} F_abs' extRet'
      hwf _ hA hes hΩ' hF' hret_sub hret_pin hex_drop hpin := by
    have haid_eq : A.id = aid := os_findAbs?_id hA
    subst haid_eq hΩ' hF'
    have huniq : Ω.UniqueAbsAt A.id := fn_uniqueAbsAt_of_nodup hwf.partialWF.allUniqueAbs A.id
    refine hpin.of_borrowsCore rfl
      (by dsimp only [SymState.updateAbsEntries]; rw [List.map_map]
          exact List.map_congr_left fun _ _ => by dsimp only [Function.comp_apply]; split <;> rfl)
      (fun B hB => by
        by_cases hid : B.id = A.id
        · have hBA := fn_abs_eq_of_findAbs?_id hA huniq hB hid; subst hBA
          exact ⟨{ B with entries := pre ++ suf }, List.mem_map.mpr ⟨B, hB, by simp⟩, rfl, rfl, rfl,
            fun x hx hsh => feps_mem_pre_suf_of_ne hes hx
              (by rcases hsh with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp)⟩
        · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [beq_false_of_ne hid]⟩, rfl, rfl, rfl, fun _ hx _ => hx⟩)
      (fun B' hB' => by
        simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B, hB, rfl⟩
        by_cases hid : B.id = A.id
        · have hBA := fn_abs_eq_of_findAbs?_id hA huniq hB hid; subst hBA
          simp only [beq_self_eq_true, ↓reduceIte]
          exact ⟨B, hB, rfl, rfl, fun e' he' _ _ _ _ => feps_mem_of_mem_pre_suf hes he'⟩
        · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte]
          exact ⟨B, hB, rfl, rfl, fun _ hm _ _ _ _ => hm⟩)
      rfl (fun _ _ => rfl) (fun _ _ => rfl) hret_sub
      (fun r hr => ⟨rfl, fun hnot => (hret_pin r hr).resolve_left hnot⟩)
      (fun ℓ_p ⟨A₀, hA₀, hc₀, sn₀, he₀⟩ => by
        by_cases hsame : ℓ_p = ℓ
        · subst hsame
          obtain ⟨q_tot, pin, hSpin, hsc, hdisj⟩ := hex_drop
          rcases hdisj with hmem_ret | hcr
          · exact Or.inr (Or.inl ⟨(ℓ_p, wit.L ℓ_p, q_tot, pin), hmem_ret, rfl, hsc⟩)
          · exact Or.inr (Or.inr ⟨pin, hSpin, hcr⟩)
        · by_cases hid : A₀.id = A.id
          · have hBA := fn_abs_eq_of_findAbs?_id hA huniq hA₀ hid; subst hBA
            exact Or.inl ⟨{ A₀ with entries := pre ++ suf }, List.mem_map.mpr ⟨A₀, hA₀, by simp⟩, hc₀, sn₀,
              feps_mem_pre_suf_of_ne hes he₀ fun h => by injection h with hq; exact hsame hq⟩
          · exact Or.inl ⟨A₀, List.mem_map.mpr ⟨A₀, hA₀, by simp [beq_false_of_ne hid]⟩, hc₀, sn₀, he₀⟩)
      rfl (fun _ h => h) rfl rfl
      (Or.inr fun B' hB' B₀ hB₀ hid _ ℓ₀ τ₀ q₀ hz => by
        simp only [SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨B₁, hB₁, rfl⟩
        by_cases hBA : B₁.id = A.id
        · have hEq₁ := fn_abs_eq_of_findAbs?_id hA huniq hB₁ hBA; subst hEq₁
          simp only [beq_self_eq_true, ↓reduceIte] at hid ⊢
          have hEq₀ := fn_abs_eq_of_findAbs?_id hA huniq hB₀ hid.symm; subst hEq₀
          have hz' := feps_zip_splice_pres pre suf [] (.loanShr ℓ snap) (wit.F_abs B₀.id) .none
            (x := .borrowShr ℓ₀ τ₀) (y := q₀) (by simp) (hes ▸ hz)
          simpa using hz'
        · simp only [beq_false_of_ne hBA, Bool.false_eq_true, ↓reduceIte] at hid ⊢
          have huniq₀ := fn_uniqueAbsAt_of_nodup hwf.partialWF.allUniqueAbs B₁.id
          have hEq := fn_abs_eq_of_uniqueAbsAt huniq₀ hB₁ rfl hB₀ hid.symm
          subst hEq; exact hz)
      (fun _ _ h => h)
  clearAbs_ok _ _ hA _ _ _ hcan _ _ _ _ _ _ _ _ _ _ _ hpin :=
    hpin.of_clearAbs hA hcan rfl (fun _ _ => rfl) (fun _ _ => rfl)
  mergeAbs_ok Ω A₁ A₂ A_merged hA₁ hA₂ hst hcans h1_nc h2_nc
      _ _ _ _ _ _ _ _ _ _ hwf hedges_wf hectx_wf hreq0 _ _ hF_shr hpin := by
    generalize hst_eq : StateRelStep.mergeAbs A₁.id A₂.id A_merged.id = st at hst
    generalize hΩ'_eq : (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
      A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged) = Ω_tgt at hst
    cases hst with
    | @mergeAbs A₁' A₂' A_m' hA₁' hA₂' _ huniq₁' huniq₂' _ hfresh' hmerge' _ _ _ _ =>
      injection hst_eq with hid1 hid2 hidm
      have hEq1 : A₁' = A₁ := Option.some.inj ((hid1 ▸ hA₁').symm.trans hA₁)
      have hEq2 : A₂' = A₂ := Option.some.inj ((hid2 ▸ hA₂').symm.trans hA₂)
      subst hEq1 hEq2
      have hEqm : A_m' = A_merged := by
        have habs_eq := congrArg SymState.abs hΩ'_eq
        dsimp only [SymState.pushAbs] at habs_eq
        rw [← hidm] at habs_eq
        have hsing := List.append_cancel_left habs_eq
        injection hsing with h; exact h.symm
      subst hEqm
      exact hpin.of_mergeAbs hA₁ hA₂ huniq₁' huniq₂' hfresh' ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩
        hmerge' hcans h1_nc h2_nc hwf hedges_wf hectx_wf hreq0 hF_shr
    | _ => cases hst_eq
  mergeParentChild_ok Ω A₁ A₂ A_merged hA₁ hA₂ hst hcans h1_nc h2_nc
      _ _ _ _ _ _ _ _ _ _ hwf hedges_wf hectx_wf hreq0 _ _ hF_shr hpin := by
    generalize hst_eq : StateRelStep.mergeParentChild A₁.id A₂.id A_merged.id = st at hst
    generalize hΩ'_eq : (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
      A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged) = Ω_tgt at hst
    cases hst with
    | @mergeParentChild A₁' A₂' A_m' hA₁' hA₂' _ _ _ huniq₁' huniq₂' _ _ hfresh' hmerge' _ _ _ _ =>
      injection hst_eq with hid1 hid2 hidm
      have hEq1 : A₁' = A₁ := Option.some.inj ((hid1 ▸ hA₁').symm.trans hA₁)
      have hEq2 : A₂' = A₂ := Option.some.inj ((hid2 ▸ hA₂').symm.trans hA₂)
      subst hEq1 hEq2
      have hEqm : A_m' = A_merged := by
        have habs_eq := congrArg SymState.abs hΩ'_eq
        dsimp only [SymState.pushAbs] at habs_eq
        rw [← hidm] at habs_eq
        have hsing := List.append_cancel_left habs_eq
        injection hsing with h; exact h.symm
      subst hEqm
      exact hpin.of_mergeAbs hA₁ hA₂ huniq₁' huniq₂' hfresh'
        ⟨rfl, rfl, rfl, rfl, fun _ h => (List.mem_filter.mp h).1⟩
        hmerge' hcans h1_nc h2_nc hwf hedges_wf hectx_wf hreq0 hF_shr
    | _ => cases hst_eq
  freshSharedBorrow_ok Ω Ω' h ℓ u ty _ hst _ _ _ _ _ _ _ _ _ hpin := by
    generalize hst_eq : StateRelStep.freshSharedBorrow h ℓ u ty = st at hst
    cases hst with
    | freshSharedBorrow _ _ _ =>
      exact hpin.of_loc_anon_update rfl (fun _ _ h => h) (fun _ _ => rfl)
    | _ => cases hst_eq
  splitProjTuple_ok _ _ _ _ _ _ _ _ hA huniq hes hlen hs _ _ _ _ _ _ _ _ _ hpin :=
    hpin.of_splitProj hA huniq hes hlen (Or.inl hs)
  splitProjRegions_ok _ _ _ _ _ _ _ _ _ _ hA huniq hes hlen hs _ _ _ _ _ _ _ _ _ hpin :=
    hpin.of_splitProj hA huniq hes hlen (Or.inr (Or.inr ⟨_, _, hs⟩))
  freshSharedLoan_ok Ω Ω' _ _ ℓ_new hwf _ _ _ _ hfresh hwrite _ _ _ _ _ _ _ _ _ _ _ hL hS hpin := by
    have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hwrite
    have hstat : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hwrite
    have hnot_mut : ℓ_new ∉ sc.ext.mutLoans := hwf.countingWF.mutCons.loanFresh_not_mem_extLoans hfresh
    have hnot_shr : ℓ_new ∉ sc.ext.shrLoans := fun hm => by
      obtain ⟨B, hB, _, hbs⟩ := hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ_new hm
      exact hfresh (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inr ⟨B, hB, hbs⟩)))
    exact hpin.of_expr_step (congrArg (List.map RegionAbs.id) habs)
      (fun A hA hc => ⟨A, habs ▸ hA, rfl, hc, rfl, fun _ hm _ => hm⟩)
      (fun p hp => let ⟨A, hA, rest⟩ := hpin.initPipeAlive p hp; ⟨A, habs ▸ hA, rest⟩)
      (fun A' hA' => ⟨A', habs ▸ hA', rfl, rfl, fun _ hm _ _ _ _ => Or.inl hm⟩)
      (fun ℓ ty hst => ⟨by simpa [SymState.getStaticLoan?, hstat] using hst,
        hL ℓ fun h => hfresh (Or.inr (Or.inr (Or.inl (Option.isSome_iff_exists.mpr ⟨ty, h ▸ hst⟩))))⟩)
      (fun ℓ hor => hL ℓ fun h => by
        subst h
        rcases hor with hs | hm | ⟨B, hB, hcl⟩
        · exact hnot_shr hs
        · exact hnot_mut hm
        · exact hfresh (Or.inr (Or.inr (Or.inr ⟨B, hB, hcl⟩))))
      hS (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ h => h) rfl
      (fun B' hB' B hB hid hc' _ _ _ hz => by
        have hEq := fn_abs_eq_of_uniqueAbsAt (hpin.nonEndAbsUnique B' (habs ▸ hB') hc')
          (habs ▸ hB') rfl hB hid.symm
        exact hEq ▸ hz)
      (fun _ _ => rfl)
  splitProjAdt_ok _ _ _ _ _ _ _ _ hA huniq hes hlen hs _ _ _ _ _ _ _ _ _ hpin :=
    hpin.of_splitProj hA huniq hes hlen (Or.inr (Or.inl hs))
  freshMutLoanAbs_ok _ _ _ _ _ _ _ _ hwf _ _ _ _ _ _ hfreshL hfreshA hwrite
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL hsr_l hsr_p hU her hpin :=
    hpin.of_freshOrReborrowMutAbs hwf (SymHole.write?_abs_eq hwrite)
      (SymHole.write?_staticLoans_eq hwrite) hfreshL hfreshA rfl
      (fun e he _ _ _ => by simp only [List.mem_singleton] at he; subst he; exact ⟨by simp, fun _ => by simp⟩)
      hL hsr_l hsr_p hU her
  reborrowMutBorAbs_ok _ _ _ _ _ _ _ _ _ hwf _ _ _ _ _ _ hfreshL hfreshA hwrite _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL hsr_l hsr_p hU her hpin :=
    hpin.of_freshOrReborrowMutAbs hwf (SymHole.write?_abs_eq hwrite)
      (SymHole.write?_staticLoans_eq hwrite) hfreshL hfreshA rfl
      (fun e he _ _ _ => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
        rcases he with rfl | rfl <;> exact ⟨by simp, fun _ => by simp⟩)
      hL hsr_l hsr_p hU her
  reborrowMutLoanAbs_ok _ _ _ _ _ _ _ _ hwf _ _ _ _ _ hfreshL hfreshA hwrite
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL hsr_l hsr_p hU her hpin :=
    hpin.of_freshOrReborrowMutAbs hwf (SymHole.write?_abs_eq hwrite)
      (SymHole.write?_staticLoans_eq hwrite) hfreshL hfreshA rfl
      (fun e he _ _ _ => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he
        rcases he with rfl | rfl <;> exact ⟨by simp, fun _ => by simp⟩)
      hL hsr_l hsr_p hU her
  join := charonExtPinHook_joinStable sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans

/-- Concrete `StateRelMergeExtPinStable` for `charonExtPinHook`. -/
theorem charonExtPinHook_mergeStable
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult) (L₀ : LLBC.Loan → LLBC.Loan)
    (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF)
    (initOutShrPhysLoans : List LLBC.Loan) :
    StateRelMergeExtPinStable sc
      (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) :=
  (charonExtPinHook_stateRelStable sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans).toMerge

end ConcreteHookInstances

/-! ## Section 3: Silent Kernel Sanity Canaries -/

section SanityCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult) (L₀ : LLBC.Loan → LLBC.Loan)
    (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF)
    (initOutShrPhysLoans : List LLBC.Loan) :
    CharonExtPinExprStable sc (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) ∧
    CharonExtPinUnsizeMutStable sc (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) ∧
    ReorgExtPinStable sc (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) ∧
    StateRelJoinExtPinStable sc (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) ∧
    StateRelExtPinStable sc (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) ∧
    StateRelMergeExtPinStable sc (charonExtPinHook sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans) :=
  ⟨charonExtPinHook_exprStable sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans,
   charonExtPinHook_unsizeMutStable sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans,
   charonExtPinHook_reorgStable sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans,
   charonExtPinHook_joinStable sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans,
   charonExtPinHook_stateRelStable sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans,
   charonExtPinHook_mergeStable sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans⟩

end SanityCanaries

end Aeneas.IrisWP
