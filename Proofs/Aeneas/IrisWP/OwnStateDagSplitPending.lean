/-
  Single-Wand DAG Pending Mutable-Borrow Splitting Soundness
  (`Aeneas.IrisWP.OwnStateDagSplitPending`, Hybrid Approach C Seam 2).

  Companion module layered cleanly on `OwnStateDagCore` (`0` edits to `OwnStateDagCore`/
  `OwnStateDagEnd` and `0` name collisions with `OwnStateDagCombinators`/`OwnStateDagCompose`/
  `OwnStateDagEnd`):
  - **Section 1**: Pure `splitPendingRelayAtSlot`, `splitPendingPostMap`, `absInKeysOfEntry`,
      `dagSplitPending_wireKeys`, `dagSplitPending_ectx_removeInner`, and `SymState`/
      `updateAbsListMultiSplit` algebra.
  - **Section 2**: Private `OwnAbsDagEntry` splitting combinators
      (`dagSplitPending_partialApplyKey_replace` and `dagSplitPending_postMap_pipe`) plus the
      unified `targets.foldl` lifting engine (`dagSplitPending_fold_targets`).
  - **Section 3**: Public theorems `InterpAbsDag_splitPendingMutBorrow` and
      `InterpAbsDag_splitPendingMutBorrowMulti`.
  - **Section 4**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.OwnStateDagCore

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

/-! ## Section 1: Pure `splitPendingRelayAtSlot`, `splitPendingPostMap`, & `EdgeResCtx` Algebra -/

section DagSplitPendingPure

variable {GF : BundledGFunctors} {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}

/-- Give-back wire keys `(BackSlotKey.loanInner ℓ_orig r, τ_s)` consumed by
    `splitPendingPostMap` on a target pipe abstraction. -/
def dagSplitPending_wireKeys (ℓ_orig : LLBC.Loan) (regs : List RegionVar) (ty_in : SymTy) :
    List (BackSlotKey × SymTy) :=
  regs.filterMap fun r => (ty_in.giveBackSlotTy? [r]).map fun τ_s => (.loanInner ℓ_orig r, τ_s)

/-- Remove resolved `(ℓ_orig, r, τ)` (`r ∈ t.R_reg`, and when `ty_in? = some ty`,
    `(ty.giveBackSlotTy? [r]).isSome = true`) from `ectx.innerOut t.pipeId`
    for every `t ∈ targets`. -/
def dagSplitPending_ectx_removeInner {ctx : PolyTyCtx Eff krate fd}
    (ectx : EdgeResCtx ctx GF) (ℓ_orig : LLBC.Loan) (targets : List SplitPendingTarget)
    (ty_in? : Option SymTy := none) :
    EdgeResCtx ctx GF :=
  { ectx with
    innerOut := fun aid =>
      match targets.find? (fun t => t.pipeId == aid) with
      | some t => (ectx.innerOut aid).filter (fun p =>
          !(p.1 == ℓ_orig && t.R_reg.contains p.2.1 &&
            match ty_in? with | some ty => (ty.giveBackSlotTy? [p.2.1]).isSome | none => true))
      | none => ectx.innerOut aid }

theorem dagSplitPending_ectx_removeInner_scoped {ctx : PolyTyCtx Eff krate fd}
    {ectx : EdgeResCtx ctx GF} (ℓ_orig : LLBC.Loan) (targets : List SplitPendingTarget)
    (ty_in? : Option SymTy := none)
    (h : EdgeResScoped ectx) :
    EdgeResScoped (dagSplitPending_ectx_removeInner ectx ℓ_orig targets ty_in?) := h

private theorem dagSplitPending_erase_none_outside {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (k x : BackSlotKey) (hne : x ≠ k) :
    (m.erase k) x = m x := by
  simp [SlotValMap.erase, beq_false_of_ne hne]

private theorem dagSplitPending_erase_self {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (k : BackSlotKey) :
    (m.erase k) k = none := by
  simp [SlotValMap.erase]

private theorem dagSplitPending_slotMapUnion_insert_left {ctx : PolyTyCtx Eff krate fd}
    (m₁ m₂ : SlotValMap ctx) (k : BackSlotKey) (τ : SymTy) (a : ctx.carrier τ) :
    ((m₁.insert k τ a).union m₂) k = some ⟨τ, a⟩ := by
  simp [SlotValMap.union, SlotValMap.insert]

private theorem dagSplitPending_slotMapUnion_empty_left {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) : (SlotValMap.empty ctx).union m = m := by
  funext k; simp [SlotValMap.union, SlotValMap.empty]

private theorem dagSplitPending_slotMapUnion_insert_ne {ctx : PolyTyCtx Eff krate fd}
    (m₁ m₂ : SlotValMap ctx) {k k' : BackSlotKey} (hne : k' ≠ k) (τ : SymTy) (a : ctx.carrier τ) :
    ((m₁.insert k τ a).union m₂) k' = (m₁.union m₂) k' := by
  simp [SlotValMap.union, SlotValMap.insert, beq_false_of_ne hne]

private theorem dagSplitPending_mem_attach_zip {α β : Type} (xs : List α) (ys : List β) (q : α × β)
    (hq : q ∈ xs.zip ys) : ∃ hv : q.1 ∈ xs, (⟨q.1, hv⟩, q.2) ∈ xs.attach.zip ys := by
  induction xs generalizing ys with
  | nil => simp at hq
  | cons a xs ih =>
    cases ys with
    | nil => simp at hq
    | cons b ys =>
      rcases List.mem_cons.mp hq with rfl | htl
      · exact ⟨.head _, by simp [List.zip_cons_cons]⟩
      · obtain ⟨hv', hz⟩ := ih ys htl
        exact ⟨.tail _ hv', by
          simp only [List.attach_cons, List.zip_cons_cons, List.mem_cons, List.zip_map_left, List.mem_map]
          exact Or.inr ⟨_, hz, rfl⟩⟩

private theorem dagSplitPending_foldl_nonSpecial {ctx : PolyTyCtx Eff krate fd} {α : Type}
    (ps : List α) (step : α → SlotValMap ctx → SlotValMap ctx)
    (k : BackSlotKey) (hs : ∀ x m, step x m k = m k) :
    ∀ (m0 : SlotValMap ctx), (ps.foldl (fun mAcc x => step x mAcc) m0) k = m0 k := by
  induction ps with
  | nil => intro _; rfl
  | cons x ps ih => intro m0; simp only [List.foldl_cons]; rw [ih, hs]

private theorem dagSplitPending_foldl_erase_inner {ctx : PolyTyCtx Eff krate fd} (ℓ_orig : LLBC.Loan)
    (k : BackSlotKey) : ∀ (rs : List RegionVar) (m0 : SlotValMap ctx),
    (∀ r ∈ rs, k ≠ .loanInner ℓ_orig r) →
    (rs.foldl (fun acc r => acc.erase (.loanInner ℓ_orig r)) m0) k = m0 k
  | [], _, _ => rfl
  | r :: rs, m0, hrs => by
    simp only [List.foldl_cons]
    rw [dagSplitPending_foldl_erase_inner ℓ_orig k rs _ (fun r' hr' => hrs r' (.tail _ hr'))]
    exact dagSplitPending_erase_none_outside m0 (.loanInner ℓ_orig r) k (hrs r (.head _))

private theorem dagSplitPending_foldl_erase_mem_none {ctx : PolyTyCtx Eff krate fd}
    (ℓ_orig : LLBC.Loan) (r : RegionVar) :
    ∀ (rs : List RegionVar) (m0 : SlotValMap ctx),
      r ∈ rs →
      (rs.foldl (fun acc r' => acc.erase (.loanInner ℓ_orig r')) m0) (.loanInner ℓ_orig r) = none
  | [], _, hr => by cases hr
  | r' :: rs, m0, hr => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | htl
    · by_cases hmem : r ∈ rs
      · exact dagSplitPending_foldl_erase_mem_none ℓ_orig r rs _ hmem
      · rw [dagSplitPending_foldl_erase_inner ℓ_orig (.loanInner ℓ_orig r) rs _
          (fun r₀ hr₀ heq => hmem (by cases heq; exact hr₀))]
        exact dagSplitPending_erase_self m0 (.loanInner ℓ_orig r)
    · exact dagSplitPending_foldl_erase_mem_none ℓ_orig r rs _ htl

/-- Structural check ensuring `splitPendingRelayAtSlot` never falls through to `.pattern`
    on compound `SymVal`s. -/
private def dagSplitPending_noPatternSplit : SymVal → SymTy → Bool
  | .sym _ _, _ | .loanMut _ _, _ | .symB _ _, _ => true
  | .borrowMut _ w, .ref _ ty' .Mut => dagSplitPending_noPatternSplit w ty'
  | .box w, .box ty' => dagSplitPending_noPatternSplit w ty'
  | .tuple vs, .tuple ts =>
    (vs.length == ts.length) &&
    (vs.attach.zip ts).all fun (⟨vᵢ, hv⟩, tᵢ) =>
      have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      dagSplitPending_noPatternSplit vᵢ tᵢ
  | .array elemTy vs, .array ty' _ =>
    vs.attach.all fun ⟨vᵢ, hv⟩ =>
      have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      dagSplitPending_noPatternSplit vᵢ ty'
  | .slice elemTy vs, .slice ty' =>
    vs.attach.all fun ⟨vᵢ, hv⟩ =>
      have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      dagSplitPending_noPatternSplit vᵢ ty'
  | _, .pattern _ _ => false
  | _, _ => true
termination_by v _ => sizeOf v

private theorem dagSplitPending_noPatternSplit_of_splitOK (isDag : Bool) (R : List RegionVar)
    (v : SymVal) (ty : SymTy)
    (h : (if isDag then splitPendingArgOKDag R v ty else splitPendingArgOK R v ty) = true) :
    dagSplitPending_noPatternSplit v ty = true := by
  induction v using SymVal.ind generalizing ty with
  | sym _ _ | loanMut _ _ | symB _ _ => simp [dagSplitPending_noPatternSplit]
  | borrowMut _ w ih =>
    cases ty with
    | ref _ ty' kind =>
      cases kind with
      | Shared => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      | Mut =>
        cases isDag
        · simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, Bool.and_eq_true] at h
          rw [dagSplitPending_noPatternSplit]; exact ih ty' (by simp [h.2])
        · simp only [↓reduceIte, splitPendingArgOKDag, Bool.and_eq_true] at h
          rw [dagSplitPending_noPatternSplit]; exact ih ty' (by simp [h.2])
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | box w ih =>
    cases ty with
    | box ty' =>
      rw [dagSplitPending_noPatternSplit]
      exact ih ty' (by cases isDag <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h)
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple vs ih =>
    cases ty with
    | tuple ts =>
      rw [dagSplitPending_noPatternSplit]; simp only [Bool.and_eq_true, List.all_eq_true]
      cases isDag
      · simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at h
        exact ⟨h.1, fun ⟨⟨vᵢ, hv⟩, tᵢ⟩ hm => ih vᵢ hv tᵢ (by simp [h.2 _ hm])⟩
      · simp only [↓reduceIte, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h
        exact ⟨h.1, fun ⟨⟨vᵢ, hv⟩, tᵢ⟩ hm => ih vᵢ hv tᵢ (by simp [h.2 _ hm])⟩
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | array elemTy vs ih =>
    cases ty with
    | array ty' len =>
      rw [dagSplitPending_noPatternSplit]; simp only [List.all_eq_true]; intro ⟨vᵢ, hv⟩ hm
      cases isDag
      · simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at h
        exact ih vᵢ hv ty' (by simp [h.2 _ hm])
      · simp only [↓reduceIte, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h
        exact ih vᵢ hv ty' (by simp [h.2 _ hm])
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | slice elemTy vs ih =>
    cases ty with
    | slice ty' =>
      rw [dagSplitPending_noPatternSplit]; simp only [List.all_eq_true]; intro ⟨vᵢ, hv⟩ hm
      cases isDag
      · simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, List.all_eq_true] at h
        exact ih vᵢ hv ty' (by simp [h _ hm])
      · simp only [↓reduceIte, splitPendingArgOKDag, List.all_eq_true] at h
        exact ih vᵢ hv ty' (by simp [h _ hm])
    | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | variant _ _ _ _ | ignored _ =>
    cases ty <;> try simp [dagSplitPending_noPatternSplit]
    cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h

private theorem dagSplitPending_relayAtSlot_sym_loanMut (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) :
    ∀ (fuel : Nat) (v : SymVal) (ty slotTy : SymTy) (a_slot : ctx.carrier slotTy) (acc : SlotValMap ctx),
      ((∃ σ τ, v = .sym σ τ) ∨ (∃ ℓ τ, v = .loanMut ℓ τ)) →
      splitPendingRelayAtSlot ctx r fuel v ty slotTy a_slot acc = acc
  | 0, _, _, _, _, acc, _ => rfl
  | fuel' + 1, v, ty, slotTy, a_slot, acc, hv => by
    rcases hv with ⟨σ, τ, rfl⟩ | ⟨ℓ, τ, rfl⟩
    · cases ty with
      | pattern base _ => exact dagSplitPending_relayAtSlot_sym_loanMut ctx r fuel' (.sym σ τ) base slotTy a_slot acc (Or.inl ⟨σ, τ, rfl⟩)
      | _ => rfl
    · cases ty with
      | pattern base _ => exact dagSplitPending_relayAtSlot_sym_loanMut ctx r fuel' (.loanMut ℓ τ) base slotTy a_slot acc (Or.inr ⟨ℓ, τ, rfl⟩)
      | _ => rfl

private theorem dagSplitPending_relayAtSlot_nonSpecial (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) :
    ∀ (fuel : Nat) (v : SymVal) (ty slotTy : SymTy) (a_slot : ctx.carrier slotTy)
      (acc : SlotValMap ctx) (k : BackSlotKey),
      ((∀ ℓ, k ≠ .loan ℓ) ∧ (∀ σ r', k ≠ .proj σ r')) →
      splitPendingRelayAtSlot ctx r fuel v ty slotTy a_slot acc k = acc k
  | 0, _, _, _, _, acc, _, _ => rfl
  | fuel' + 1, v, ty, slotTy, a_slot, acc, k, hk => by
    cases v with
    | borrowMut ℓ_in w =>
      cases ty with
      | ref ρ' ty' kind =>
        cases kind with
        | Shared => rfl
        | Mut =>
          dsimp only [splitPendingRelayAtSlot]
          split
          · split
            · simp [SlotValMap.insert, beq_false_of_ne (hk.1 ℓ_in)]
            · rfl
          · exact dagSplitPending_relayAtSlot_nonSpecial ctx r fuel' w ty' slotTy a_slot acc k hk
      | pattern base _ => exact dagSplitPending_relayAtSlot_nonSpecial ctx r fuel' _ base slotTy a_slot acc k hk
      | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl
    | symB σ_in _ =>
      dsimp only [splitPendingRelayAtSlot]
      split
      · simp [SlotValMap.insert, beq_false_of_ne (hk.2 σ_in r)]
      · rfl
    | box w =>
      cases ty with
      | box ty' => exact dagSplitPending_relayAtSlot_nonSpecial ctx r fuel' w ty' slotTy a_slot acc k hk
      | pattern base _ => exact dagSplitPending_relayAtSlot_nonSpecial ctx r fuel' (.box w) base slotTy a_slot acc k hk
      | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl
    | tuple vs =>
      cases ty with
      | tuple ts =>
        dsimp only [splitPendingRelayAtSlot]
        cases takeSlotArgForTuple? ctx r ts slotTy a_slot with
        | none => rfl
        | some slotVals =>
          exact dagSplitPending_foldl_nonSpecial
            (((vs.zip ts).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome)).zip slotVals)
            (fun p mAcc => splitPendingRelayAtSlot ctx r fuel' p.1.1 p.1.2 p.2.1 p.2.2 mAcc)
            k (fun p m => dagSplitPending_relayAtSlot_nonSpecial ctx r fuel' _ _ _ _ m k hk) acc
      | pattern base _ => exact dagSplitPending_relayAtSlot_nonSpecial ctx r fuel' (.tuple vs) base slotTy a_slot acc k hk
      | scalar _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl
    | array elemTy vs =>
      cases ty with
      | array ty' len =>
        cases slotTy with
        | array t_s len' =>
          dsimp only [splitPendingRelayAtSlot]
          exact dagSplitPending_foldl_nonSpecial (vs.zip (cast (ctx.carrier_array t_s len') a_slot))
            (fun p mAcc => splitPendingRelayAtSlot ctx r fuel' p.1 ty' t_s p.2 mAcc)
            k (fun p m => dagSplitPending_relayAtSlot_nonSpecial ctx r fuel' _ _ _ _ m k hk) acc
        | scalar _ | tuple _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
        | rawPtr _ _ | pattern _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl
      | pattern base _ => exact dagSplitPending_relayAtSlot_nonSpecial ctx r fuel' (.array elemTy vs) base slotTy a_slot acc k hk
      | scalar _ | tuple _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl
    | slice elemTy vs =>
      cases ty with
      | slice ty' =>
        cases slotTy with
        | slice t_s =>
          dsimp only [splitPendingRelayAtSlot]
          exact dagSplitPending_foldl_nonSpecial (vs.zip (cast (ctx.carrier_slice t_s) a_slot))
            (fun p mAcc => splitPendingRelayAtSlot ctx r fuel' p.1 ty' t_s p.2 mAcc)
            k (fun p m => dagSplitPending_relayAtSlot_nonSpecial ctx r fuel' _ _ _ _ m k hk) acc
        | scalar _ | tuple _ | array _ _ | adt _ _ _ _ _ | box _ | ref _ _ _
        | rawPtr _ _ | pattern _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl
      | pattern base _ => exact dagSplitPending_relayAtSlot_nonSpecial ctx r fuel' (.slice elemTy vs) base slotTy a_slot acc k hk
      | scalar _ | tuple _ | array _ _ | adt _ _ _ _ _ | box _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
    | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | variant _ _ _ _ | ignored _ =>
      cases ty with
      | pattern base _ => exact dagSplitPending_relayAtSlot_nonSpecial ctx r fuel' _ base slotTy a_slot acc k hk
      | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl

private theorem dagSplitPending_giveBackSlotTy?_none_of_hasBorrows_false (r : RegionVar)
    (ty : SymTy) (hb : ty.hasBorrows = false) : ty.giveBackSlotTy? [r] = none := by
  cases ty with
  | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never | traitType _ _ =>
    simp [SymTy.giveBackSlotTy?]
  | ref _ _ kind =>
    cases kind with
    | Shared => simp [SymTy.giveBackSlotTy?]
    | Mut => simp [SymTy.hasBorrows] at hb
  | box inner =>
    have h1 : inner.hasBorrows = false := by simpa [SymTy.hasBorrows] using hb
    simpa [SymTy.giveBackSlotTy?] using dagSplitPending_giveBackSlotTy?_none_of_hasBorrows_false r inner h1
  | pattern inner _ =>
    have h1 : inner.hasBorrows = false := by simpa [SymTy.hasBorrows] using hb
    simpa [SymTy.giveBackSlotTy?] using dagSplitPending_giveBackSlotTy?_none_of_hasBorrows_false r inner h1
  | array elem _ =>
    have h1 : elem.hasBorrows = false := by simpa [SymTy.hasBorrows] using hb
    simp [SymTy.giveBackSlotTy?, dagSplitPending_giveBackSlotTy?_none_of_hasBorrows_false r elem h1]
  | slice elem =>
    have h1 : elem.hasBorrows = false := by simpa [SymTy.hasBorrows] using hb
    simp [SymTy.giveBackSlotTy?, dagSplitPending_giveBackSlotTy?_none_of_hasBorrows_false r elem h1]
  | tuple elems =>
    rw [SymTy.giveBackSlotTy?]
    have hem : (elems.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ⟨e, he⟩ _
      have hb' : e.hasBorrows = false := by
        simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb
        exact hb ⟨e, he⟩
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact dagSplitPending_giveBackSlotTy?_none_of_hasBorrows_false r e hb'
    rw [hem]; rfl
  | adt id rs ts cs trs =>
    rw [SymTy.giveBackSlotTy?]
    simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff,
      List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb
    obtain ⟨⟨hrs, hts⟩, _⟩ := hb
    have hts' : (ts.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      exact dagSplitPending_giveBackSlotTy?_none_of_hasBorrows_false r e (hts ⟨e, he⟩)
    simp [hrs, hts']
termination_by sizeOf ty

private theorem dagSplitPending_relayAtSlot_seqFold (ctx : PolyTyCtx Eff krate fd)
    (_R : List RegionVar) (fuel' : Nat) (ty' t_s : SymTy) (vs : List SymVal)
    (ps : List (SymVal × ctx.carrier t_s)) (m0 : SlotValMap ctx) (k : BackSlotKey) (r : RegionVar)
    (outFn : SymVal → SymTy → List AbsProjEntry)
    (hnp' : ∀ vᵢ ∈ vs, dagSplitPending_noPatternSplit vᵢ ty' = true)
    (hps : ∀ p ∈ ps, p.1 ∈ vs)
    (hrec : ∀ vᵢ aᵢ acc, vᵢ ∈ vs → dagSplitPending_noPatternSplit vᵢ ty' = true →
      splitPendingRelayAtSlot ctx r fuel' vᵢ ty' t_s aᵢ acc k ≠ acc k →
      k ∈ ((outFn vᵢ ty').flatMap absOutKeysOfEntry).map Prod.fst)
    (hdiff : (ps.foldl (fun mAcc (vᵢ, aᵢ) =>
      splitPendingRelayAtSlot ctx r fuel' vᵢ ty' t_s aᵢ mAcc) m0) k ≠ m0 k) :
    ∃ vᵢ ∈ vs,
      k ∈ ((outFn vᵢ ty').flatMap absOutKeysOfEntry).map Prod.fst := by
  induction ps generalizing m0 with
  | nil => exact absurd rfl hdiff
  | cons p ps ih =>
    simp only [List.foldl_cons] at hdiff
    let m1 := splitPendingRelayAtSlot ctx r fuel' p.1 ty' t_s p.2 m0
    by_cases hm1 : m1 k = m0 k
    · exact ih m1 (fun x hx => hps x (.tail _ hx)) (hm1 ▸ hdiff)
    · have hv : p.1 ∈ vs := hps p (.head _)
      exact ⟨p.1, hv, hrec p.1 p.2 m0 hv (hnp' p.1 hv) hm1⟩

private theorem dagSplitPending_relayAtSlot_changed (ctx : PolyTyCtx Eff krate fd)
    (isDag : Bool) (R : List RegionVar) (r : RegionVar) (hr : r ∈ R) :
    ∀ (fuel : Nat) (v : SymVal) (ty slotTy : SymTy) (a_slot : ctx.carrier slotTy)
      (acc : SlotValMap ctx) (k : BackSlotKey),
      (ty.giveBackSlotTy? [r]).isSome = true →
      dagSplitPending_noPatternSplit v ty = true →
      (isDag = false → splitPendingArgOK R v ty = true) →
      splitPendingRelayAtSlot ctx r fuel v ty slotTy a_slot acc k ≠ acc k →
      k ∈ (((if isDag then splitPendingByTyDag R v ty else splitPendingByTy R v ty).2.flatMap
        absOutKeysOfEntry).map Prod.fst)
  | 0, _, _, _, _, _, _, _, _, _, hne => absurd rfl hne
  | fuel' + 1, v, ty, slotTy, a_slot, acc, k, hgb, hnp, hflat, hne => by
    cases v with
    | sym _ _ =>
      exact absurd (dagSplitPending_relayAtSlot_sym_loanMut ctx r (fuel' + 1) _ ty slotTy a_slot acc
        (Or.inl ⟨_, _, rfl⟩)) (fun h => hne (congrFun h k))
    | loanMut _ _ =>
      exact absurd (dagSplitPending_relayAtSlot_sym_loanMut ctx r (fuel' + 1) _ ty slotTy a_slot acc
        (Or.inr ⟨_, _, rfl⟩)) (fun h => hne (congrFun h k))
    | symB σ_in ty_s =>
      dsimp only [splitPendingRelayAtSlot] at hne
      split at hne
      · rename_i hcon
        by_cases heq : k = .proj σ_in r
        · subst heq
          have hmem_r : r ∈ R.filter ty.containsRegion := List.mem_filter.mpr ⟨hr, hcon⟩
          have hca : ty.containsAnyRegion R = true := List.any_eq_true.mpr ⟨r, hr, hcon⟩
          obtain ⟨τ_s, hτ⟩ := Option.isSome_iff_exists.mp hgb
          have hmem_key : .proj σ_in r ∈
              (absOutKeysOfEntry (.projBorrows σ_in ty (R.filter ty.containsRegion))).map Prod.fst := by
            simp only [absOutKeysOfEntry, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff]
            exact ⟨(.proj σ_in r, τ_s), ⟨r, hmem_r, τ_s, hτ, rfl⟩, rfl⟩
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true]
          · rw [splitPendingByTy]
            simp only [hca, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            exact hmem_key
          · rw [splitPendingByTyDag]
            simp only [hca, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            exact hmem_key
        · exact absurd (by simp [SlotValMap.insert, beq_false_of_ne heq]) hne
      · exact absurd rfl hne
    | borrowMut ℓ_in w =>
      cases ty with
      | ref ρ' ty' kind =>
        cases kind with
        | Shared => simp [splitPendingRelayAtSlot] at hne
        | Mut =>
          dsimp only [splitPendingRelayAtSlot] at hne
          split at hne
          · rename_i hρ; have hρeq : ρ' = r := beq_iff_eq.mp hρ; subst hρeq
            split at hne
            · by_cases heq : k = .loan ℓ_in
              · subst heq
                cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true]
                · rw [splitPendingByTy]
                  simp only [List.contains_iff_mem.mpr hr, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
                    List.append_nil, absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?, Option.toList_some,
                    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
                · rw [splitPendingByTyDag]
                  simp only [List.contains_iff_mem.mpr hr, ↓reduceIte]
                  exact List.mem_map.mpr ⟨(BackSlotKey.loan ℓ_in, ty'), List.mem_flatMap.mpr
                    ⟨AbsProjEntry.borrowMut ℓ_in (.ignored ty'), List.mem_append_left _ (.head _),
                      by simp [absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?]⟩, rfl⟩
              · exact absurd (by simp [SlotValMap.insert, beq_false_of_ne heq]) hne
            · exact absurd rfl hne
          · rename_i hρ_ne
            have hgb' : (ty'.giveBackSlotTy? [r]).isSome = true := by
              have hne_c : ρ' ≠ r := fun heq => hρ_ne (beq_iff_eq.mpr heq)
              rw [SymTy.giveBackSlotTy?] at hgb
              simpa [List.contains_cons, List.contains_nil, beq_iff_eq, hne_c] using hgb
            have hnp' : dagSplitPending_noPatternSplit w ty' = true := by
              simpa [dagSplitPending_noPatternSplit] using hnp
            have hflat' : isDag = false → splitPendingArgOK R w ty' = true := fun his => by
              have hok := hflat his
              simp only [splitPendingArgOK, Bool.and_eq_true] at hok
              exact hok.2
            have ih := dagSplitPending_relayAtSlot_changed ctx isDag R r hr fuel' w ty' slotTy a_slot acc k
              hgb' hnp' hflat' hne
            cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true] at ih ⊢
            · have hok := hflat rfl
              simp only [splitPendingArgOK, Bool.and_eq_true, Bool.not_eq_true'] at hok
              rw [splitPendingByTy]; dsimp only
              split
              · have hnone := dagSplitPending_giveBackSlotTy?_none_of_hasBorrows_false r ty' hok.1.2
                rw [hnone] at hgb'; cases hgb'
              · exact ih
            · rw [splitPendingByTyDag]; dsimp only
              split
              · simp only [List.flatMap_append, List.map_append, List.mem_append]
                exact Or.inr ih
              · exact ih
      | pattern _ _ => simp [dagSplitPending_noPatternSplit] at hnp
      | _ => simp [splitPendingRelayAtSlot] at hne
    | box w =>
      cases ty with
      | box ty' =>
        dsimp only [splitPendingRelayAtSlot] at hne
        have hgb' : (ty'.giveBackSlotTy? [r]).isSome = true := by simpa [SymTy.giveBackSlotTy?] using hgb
        have hnp' : dagSplitPending_noPatternSplit w ty' = true := by simpa [dagSplitPending_noPatternSplit] using hnp
        have hflat' : isDag = false → splitPendingArgOK R w ty' = true := fun his => by
          simpa [splitPendingArgOK] using hflat his
        have ih := dagSplitPending_relayAtSlot_changed ctx isDag R r hr fuel' w ty' slotTy a_slot acc k
          hgb' hnp' hflat' hne
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true] at ih ⊢
        · rw [splitPendingByTy]; exact ih
        · rw [splitPendingByTyDag]; exact ih
      | pattern _ _ => simp [dagSplitPending_noPatternSplit] at hnp
      | _ => simp [splitPendingRelayAtSlot] at hne
    | tuple vs =>
      cases ty with
      | tuple ts =>
        dsimp only [splitPendingRelayAtSlot] at hne
        cases htake : takeSlotArgForTuple? ctx r ts slotTy a_slot with
        | none => rw [htake] at hne; exact absurd rfl hne
        | some slotVals =>
          rw [htake] at hne; dsimp only at hne
          have hnp' : vs.length = ts.length ∧
              ∀ (vᵢ : SymVal) (hv : vᵢ ∈ vs) (tᵢ : SymTy),
                (⟨vᵢ, hv⟩, tᵢ) ∈ vs.attach.zip ts → dagSplitPending_noPatternSplit vᵢ tᵢ = true := by
            rw [dagSplitPending_noPatternSplit] at hnp
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hnp
            exact ⟨hnp.1, fun vᵢ hv tᵢ hm => hnp.2 (⟨vᵢ, hv⟩, tᵢ) hm⟩
          have hflat' : isDag = false → ∀ (vᵢ : SymVal) (hv : vᵢ ∈ vs) (tᵢ : SymTy),
              (⟨vᵢ, hv⟩, tᵢ) ∈ vs.attach.zip ts → splitPendingArgOK R vᵢ tᵢ = true := fun his vᵢ hv tᵢ hm => by
            have hok := hflat his
            simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at hok
            exact hok.2 (⟨vᵢ, hv⟩, tᵢ) hm
          let activePairs := (vs.zip ts).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome)
          have hfold : ∀ (ps : List ((SymVal × SymTy) × (Σ τ : SymTy, ctx.carrier τ)))
              (m0 : SlotValMap ctx),
              (∀ p ∈ ps, ∃ hv : p.1.1 ∈ vs, (⟨p.1.1, hv⟩, p.1.2) ∈ vs.attach.zip ts ∧
                (p.1.2.giveBackSlotTy? [r]).isSome = true) →
              (ps.foldl (fun mAcc ((vᵢ, tᵢ), ⟨sTy, aᵢ⟩) =>
                splitPendingRelayAtSlot ctx r fuel' vᵢ tᵢ sTy aᵢ mAcc) m0) k ≠ m0 k →
              ∃ p ∈ ps,
                k ∈ (((if isDag then splitPendingByTyDag R p.1.1 p.1.2 else splitPendingByTy R p.1.1 p.1.2).2.flatMap
                  absOutKeysOfEntry).map Prod.fst) := by
            intro ps m0 hps hdiff
            induction ps generalizing m0 with
            | nil => exact absurd rfl hdiff
            | cons p ps ih =>
              simp only [List.foldl_cons] at hdiff
              let m1 := splitPendingRelayAtSlot ctx r fuel' p.1.1 p.1.2 p.2.1 p.2.2 m0
              by_cases hm1 : m1 k = m0 k
              · obtain ⟨q, hq, hq_mem⟩ := ih m1 (fun x hx => hps x (.tail _ hx)) (hm1 ▸ hdiff)
                exact ⟨q, .tail _ hq, hq_mem⟩
              · obtain ⟨hv, hzip, hgb_p⟩ := hps p (.head _)
                exact ⟨p, .head _, dagSplitPending_relayAtSlot_changed ctx isDag R r hr fuel' p.1.1 p.1.2
                  p.2.1 p.2.2 m0 k hgb_p (hnp'.2 p.1.1 hv p.1.2 hzip)
                  (fun his => hflat' his p.1.1 hv p.1.2 hzip) hm1⟩
          have hps : ∀ p ∈ activePairs.zip slotVals, ∃ hv : p.1.1 ∈ vs,
              (⟨p.1.1, hv⟩, p.1.2) ∈ vs.attach.zip ts ∧ (p.1.2.giveBackSlotTy? [r]).isSome = true := fun p hp =>
            let hf := List.mem_filter.mp (List.of_mem_zip hp).1
            let ⟨hv, hz⟩ := dagSplitPending_mem_attach_zip vs ts p.1 hf.1
            ⟨hv, hz, hf.2⟩
          obtain ⟨⟨⟨vᵢ, tᵢ⟩, ⟨sTy, aᵢ⟩⟩, hp_mem, hm2⟩ := hfold (activePairs.zip slotVals) acc hps hne
          obtain ⟨hv, hzip, _⟩ := hps _ hp_mem
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true] at hm2 ⊢
          · rw [splitPendingByTy]
            simp only [List.mem_map, List.mem_flatMap] at hm2 ⊢
            rcases hm2 with ⟨q2, ⟨e2, he2, hq2⟩, hk2⟩
            exact ⟨q2, ⟨e2, List.mem_flatten.mpr ⟨_, List.mem_map.mpr
              ⟨_, List.mem_map.mpr ⟨(⟨vᵢ, hv⟩, tᵢ), hzip, rfl⟩, rfl⟩, he2⟩, hq2⟩, hk2⟩
          · rw [splitPendingByTyDag]
            simp only [List.mem_map, List.mem_flatMap] at hm2 ⊢
            rcases hm2 with ⟨q2, ⟨e2, he2, hq2⟩, hk2⟩
            exact ⟨q2, ⟨e2, List.mem_flatten.mpr ⟨_, List.mem_map.mpr
              ⟨_, List.mem_map.mpr ⟨(⟨vᵢ, hv⟩, tᵢ), hzip, rfl⟩, rfl⟩, he2⟩, hq2⟩, hk2⟩
      | pattern _ _ => simp [dagSplitPending_noPatternSplit] at hnp
      | _ => simp [splitPendingRelayAtSlot] at hne
    | array elemTy vs =>
      cases ty with
      | array ty' len =>
        cases slotTy with
        | array t_s len' =>
          dsimp only [splitPendingRelayAtSlot] at hne
          have hgb' : (ty'.giveBackSlotTy? [r]).isSome = true := by simpa [SymTy.giveBackSlotTy?] using hgb
          have hnp' : ∀ vᵢ ∈ vs, dagSplitPending_noPatternSplit vᵢ ty' = true := fun vᵢ hv => by
            rw [dagSplitPending_noPatternSplit] at hnp; exact List.all_eq_true.mp hnp ⟨vᵢ, hv⟩ (List.mem_attach _ _)
          have hflat' : isDag = false → ∀ vᵢ ∈ vs, splitPendingArgOK R vᵢ ty' = true := fun his vᵢ hv => by
            have hok := hflat his
            simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at hok
            exact hok.2 ⟨vᵢ, hv⟩ (List.mem_attach _ _)
          obtain ⟨vᵢ, hv, hm2⟩ := dagSplitPending_relayAtSlot_seqFold ctx R fuel' ty' t_s vs
            (vs.zip (cast (ctx.carrier_array t_s len') a_slot)) acc k r
            (fun vᵢ tᵢ => (if isDag then splitPendingByTyDag R vᵢ tᵢ else splitPendingByTy R vᵢ tᵢ).2)
            hnp' (fun p hp => (List.of_mem_zip hp).1)
            (fun vᵢ aᵢ m0 hv_mem hnv h =>
              dagSplitPending_relayAtSlot_changed ctx isDag R r hr fuel' vᵢ ty' t_s aᵢ m0 k hgb' hnv
                (fun his => hflat' his vᵢ hv_mem) h) hne
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true] at hm2 ⊢
          · rw [splitPendingByTy]
            simp only [List.mem_map, List.mem_flatMap] at hm2 ⊢
            rcases hm2 with ⟨q2, ⟨e2, he2, hq2⟩, hk2⟩
            exact ⟨q2, ⟨e2, List.mem_flatten.mpr ⟨_, List.mem_map.mpr
              ⟨_, List.mem_map.mpr ⟨⟨vᵢ, hv⟩, List.mem_attach _ _, rfl⟩, rfl⟩, he2⟩, hq2⟩, hk2⟩
          · rw [splitPendingByTyDag]
            simp only [List.mem_map, List.mem_flatMap] at hm2 ⊢
            rcases hm2 with ⟨q2, ⟨e2, he2, hq2⟩, hk2⟩
            exact ⟨q2, ⟨e2, List.mem_flatten.mpr ⟨_, List.mem_map.mpr
              ⟨_, List.mem_map.mpr ⟨⟨vᵢ, hv⟩, List.mem_attach _ _, rfl⟩, rfl⟩, he2⟩, hq2⟩, hk2⟩
        | _ => simp [splitPendingRelayAtSlot] at hne
      | pattern _ _ => simp [dagSplitPending_noPatternSplit] at hnp
      | _ => simp [splitPendingRelayAtSlot] at hne
    | slice elemTy vs =>
      cases ty with
      | slice ty' =>
        cases slotTy with
        | slice t_s =>
          dsimp only [splitPendingRelayAtSlot] at hne
          have hgb' : (ty'.giveBackSlotTy? [r]).isSome = true := by simpa [SymTy.giveBackSlotTy?] using hgb
          have hnp' : ∀ vᵢ ∈ vs, dagSplitPending_noPatternSplit vᵢ ty' = true := fun vᵢ hv => by
            rw [dagSplitPending_noPatternSplit] at hnp; exact List.all_eq_true.mp hnp ⟨vᵢ, hv⟩ (List.mem_attach _ _)
          have hflat' : isDag = false → ∀ vᵢ ∈ vs, splitPendingArgOK R vᵢ ty' = true := fun his vᵢ hv => by
            have hok := hflat his
            simp only [splitPendingArgOK, List.all_eq_true] at hok
            exact hok ⟨vᵢ, hv⟩ (List.mem_attach _ _)
          obtain ⟨vᵢ, hv, hm2⟩ := dagSplitPending_relayAtSlot_seqFold ctx R fuel' ty' t_s vs
            (vs.zip (cast (ctx.carrier_slice t_s) a_slot)) acc k r
            (fun vᵢ tᵢ => (if isDag then splitPendingByTyDag R vᵢ tᵢ else splitPendingByTy R vᵢ tᵢ).2)
            hnp' (fun p hp => (List.of_mem_zip hp).1)
            (fun vᵢ aᵢ m0 hv_mem hnv h =>
              dagSplitPending_relayAtSlot_changed ctx isDag R r hr fuel' vᵢ ty' t_s aᵢ m0 k hgb' hnv
                (fun his => hflat' his vᵢ hv_mem) h) hne
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true] at hm2 ⊢
          · rw [splitPendingByTy]
            simp only [List.mem_map, List.mem_flatMap] at hm2 ⊢
            rcases hm2 with ⟨q2, ⟨e2, he2, hq2⟩, hk2⟩
            exact ⟨q2, ⟨e2, List.mem_flatten.mpr ⟨_, List.mem_map.mpr
              ⟨_, List.mem_map.mpr ⟨⟨vᵢ, hv⟩, List.mem_attach _ _, rfl⟩, rfl⟩, he2⟩, hq2⟩, hk2⟩
          · rw [splitPendingByTyDag]
            simp only [List.mem_map, List.mem_flatMap] at hm2 ⊢
            rcases hm2 with ⟨q2, ⟨e2, he2, hq2⟩, hk2⟩
            exact ⟨q2, ⟨e2, List.mem_flatten.mpr ⟨_, List.mem_map.mpr
              ⟨_, List.mem_map.mpr ⟨⟨vᵢ, hv⟩, List.mem_attach _ _, rfl⟩, rfl⟩, he2⟩, hq2⟩, hk2⟩
        | _ => simp [splitPendingRelayAtSlot] at hne
      | pattern _ _ => simp [dagSplitPending_noPatternSplit] at hnp
      | _ => simp [splitPendingRelayAtSlot] at hne
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | variant _ _ _ _ | ignored _ =>
      cases ty with
      | pattern _ _ => simp [dagSplitPending_noPatternSplit] at hnp
      | _ => simp [splitPendingRelayAtSlot] at hne
termination_by fuel _ _ _ _ _ _ _ _ => fuel

/-- `splitPendingPostMap` preserves every non-`.loan`/`.proj`/uncleaned `.loanInner` key. -/
theorem dagSplitPending_splitPendingPostMap_preserves_nonSpecial (ctx : PolyTyCtx Eff krate fd)
    (ℓ_orig : LLBC.Loan) (regs : List RegionVar) (v_inner : SymVal) (ty_in : SymTy)
    (m_out : SlotValMap ctx) (k : BackSlotKey)
    (hk : (∀ ℓ, k ≠ .loan ℓ) ∧ (∀ σ r, k ≠ .proj σ r) ∧ (∀ r ∈ regs, k ≠ .loanInner ℓ_orig r)) :
    splitPendingPostMap ctx ℓ_orig regs v_inner ty_in m_out k = m_out k := by
  dsimp only [splitPendingPostMap]
  refine (dagSplitPending_foldl_nonSpecial regs (fun r acc => match ty_in.giveBackSlotTy? [r] with
    | some slotTy => match m_out.getTyped? (.loanInner ℓ_orig r) slotTy with
      | some a_slot =>
        splitPendingRelayAtSlot ctx r (symValFuelSize v_inner + symTyFuelSize ty_in + 1)
          v_inner ty_in slotTy a_slot acc
      | none => acc
    | none => acc) k (fun r m0 => by
      cases hgb : ty_in.giveBackSlotTy? [r] with
      | none => rfl
      | some slotTy =>
        dsimp only
        cases hm : m_out.getTyped? (.loanInner ℓ_orig r) slotTy with
        | none => rfl
        | some a_slot =>
          dsimp only
          exact dagSplitPending_relayAtSlot_nonSpecial ctx r
            (symValFuelSize v_inner + symTyFuelSize ty_in + 1) v_inner ty_in slotTy a_slot m0 k ⟨hk.1, hk.2.1⟩)
    _).trans (dagSplitPending_foldl_erase_inner ℓ_orig k _ m_out
      (fun r hr => hk.2.2 r (List.mem_filter.mp hr).1))

theorem dagSplitPending_splitPendingPostMap_preserves_edge (ctx : PolyTyCtx Eff krate fd)
    (ℓ_orig : LLBC.Loan) (regs : List RegionVar) (v_inner : SymVal) (ty_in : SymTy)
    (m_out : SlotValMap ctx) (p c : AbsId) (idx : Nat) :
    splitPendingPostMap ctx ℓ_orig regs v_inner ty_in m_out (.edge p c idx) = m_out (.edge p c idx) :=
  dagSplitPending_splitPendingPostMap_preserves_nonSpecial ctx ℓ_orig regs v_inner ty_in m_out (.edge p c idx)
    ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

theorem dagSplitPending_splitPendingPostMap_preserves_outerToPipe (ctx : PolyTyCtx Eff krate fd)
    (ℓ_orig : LLBC.Loan) (regs : List RegionVar) (v_inner : SymVal) (ty_in : SymTy)
    (m_out : SlotValMap ctx) (ℓ : LLBC.Loan) (r : RegionVar) :
    splitPendingPostMap ctx ℓ_orig regs v_inner ty_in m_out (.outerToPipe ℓ r) =
      m_out (.outerToPipe ℓ r) :=
  dagSplitPending_splitPendingPostMap_preserves_nonSpecial ctx ℓ_orig regs v_inner ty_in m_out (.outerToPipe ℓ r)
    ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

theorem dagSplitPending_splitPendingPostMap_erased_inner (ctx : PolyTyCtx Eff krate fd)
    (ℓ_orig : LLBC.Loan) (regs : List RegionVar) (v_inner : SymVal) (ty_in : SymTy)
    (m_out : SlotValMap ctx) {r : RegionVar} (hr : r ∈ regs)
    (hgb : (ty_in.giveBackSlotTy? [r]).isSome = true) :
    splitPendingPostMap ctx ℓ_orig regs v_inner ty_in m_out (.loanInner ℓ_orig r) = none := by
  dsimp only [splitPendingPostMap]
  have hkeep := dagSplitPending_foldl_nonSpecial regs (fun r' acc => match ty_in.giveBackSlotTy? [r'] with
    | some slotTy => match m_out.getTyped? (.loanInner ℓ_orig r') slotTy with
      | some a_slot =>
        splitPendingRelayAtSlot ctx r' (symValFuelSize v_inner + symTyFuelSize ty_in + 1)
          v_inner ty_in slotTy a_slot acc
      | none => acc
    | none => acc) (.loanInner ℓ_orig r) (fun r' m0 => by
      cases hgb' : ty_in.giveBackSlotTy? [r'] with
      | none => rfl
      | some slotTy =>
        dsimp only
        cases hm : m_out.getTyped? (.loanInner ℓ_orig r') slotTy with
        | none => rfl
        | some a_slot =>
          dsimp only
          exact dagSplitPending_relayAtSlot_nonSpecial ctx r'
            (symValFuelSize v_inner + symTyFuelSize ty_in + 1) v_inner ty_in slotTy a_slot m0
            (.loanInner ℓ_orig r) ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩)
    ((regs.filter (fun r' => (ty_in.giveBackSlotTy? [r']).isSome)).foldl
      (fun acc r' => acc.erase (.loanInner ℓ_orig r')) m_out)
  exact hkeep.trans (dagSplitPending_foldl_erase_mem_none ℓ_orig r _ m_out
    (List.mem_filter.mpr ⟨hr, hgb⟩))

private theorem dagSplitPending_splitPendingPostMap_preserves_of_not_mem (ctx : PolyTyCtx Eff krate fd)
    (isDag : Bool) (ℓ_orig : LLBC.Loan) (regs : List RegionVar) (v_inner : SymVal) (ty_in : SymTy)
    (m_out : SlotValMap ctx) (k : BackSlotKey)
    (hnp : dagSplitPending_noPatternSplit v_inner ty_in = true)
    (hflat : isDag = false → splitPendingArgOK regs v_inner ty_in = true)
    (hnot_inner : ∀ r ∈ regs, (ty_in.giveBackSlotTy? [r]).isSome = true → k ≠ .loanInner ℓ_orig r)
    (hnot_flat : k ∉ (((if isDag then splitPendingByTyDag regs v_inner ty_in else splitPendingByTy regs v_inner ty_in).2.flatMap
      absOutKeysOfEntry).map Prod.fst)) :
    splitPendingPostMap ctx ℓ_orig regs v_inner ty_in m_out k = m_out k := by
  dsimp only [splitPendingPostMap]
  have h2 : ∀ (rs : List RegionVar) (m0 : SlotValMap ctx), (∀ r ∈ rs, r ∈ regs) →
      (rs.foldl (fun acc r => match ty_in.giveBackSlotTy? [r] with
        | some slotTy => match m_out.getTyped? (.loanInner ℓ_orig r) slotTy with
          | some a_slot =>
            splitPendingRelayAtSlot ctx r (symValFuelSize v_inner + symTyFuelSize ty_in + 1)
              v_inner ty_in slotTy a_slot acc
          | none => acc
        | none => acc) m0) k = m0 k := by
    intro rs m0 hrs; induction rs generalizing m0 with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.foldl_cons]; rw [ih _ (fun r' hr' => hrs r' (.tail _ hr'))]
      cases hgb : ty_in.giveBackSlotTy? [r] with
      | none => simp
      | some slotTy =>
        cases hm : m_out.getTyped? (.loanInner ℓ_orig r) slotTy with
        | none => simp [hm]
        | some a_slot =>
          simp only [hm]; apply Classical.byContradiction; intro hne
          have hch := dagSplitPending_relayAtSlot_changed ctx isDag regs r (hrs r (.head _))
            (symValFuelSize v_inner + symTyFuelSize ty_in + 1) v_inner ty_in slotTy a_slot m0 k
            (by simp [hgb]) hnp hflat hne
          exact hnot_flat hch
  exact (h2 regs _ (fun _ h => h)).trans (dagSplitPending_foldl_erase_inner ℓ_orig k _ m_out
    fun r hr => let hf := List.mem_filter.mp hr; hnot_inner r hf.1 hf.2)

theorem dagSplitPending_byTy_pipeEntries_absInKeys_nil (R : List RegionVar)
    (v : SymVal) (ty : SymTy) :
    ∀ e ∈ (splitPendingByTy R v ty).2, absInKeysOfEntry e = [] := by
  induction v using SymVal.ind generalizing ty with
  | tuple vs ih =>
    intro e he
    cases ty with
    | tuple ts =>
      rw [splitPendingByTy] at he
      simp only [List.mem_flatten, List.mem_map] at he
      rcases he with ⟨es, ⟨p, ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, _, rfl⟩, rfl⟩, hes⟩
      exact ih vᵢ hv tᵢ e hes
    | _ => simp [splitPendingByTy] at he
  | box w ih =>
    intro e he
    cases ty with
    | box ty' =>
      rw [splitPendingByTy] at he
      exact ih ty' e he
    | _ => simp [splitPendingByTy] at he
  | array elemTy vs ih =>
    intro e he
    cases ty with
    | array ty' len =>
      rw [splitPendingByTy] at he
      simp only [List.mem_flatten, List.mem_map] at he
      rcases he with ⟨es, ⟨p, ⟨⟨vᵢ, hv⟩, _, rfl⟩, rfl⟩, hes⟩
      exact ih vᵢ hv ty' e hes
    | _ => simp [splitPendingByTy] at he
  | slice elemTy vs ih =>
    intro e he
    cases ty with
    | slice ty' =>
      rw [splitPendingByTy] at he
      simp only [List.mem_flatten, List.mem_map] at he
      rcases he with ⟨es, ⟨p, ⟨⟨vᵢ, hv⟩, _, rfl⟩, rfl⟩, hes⟩
      exact ih vᵢ hv ty' e hes
    | _ => simp [splitPendingByTy] at he
  | borrowMut ℓ w ih =>
    intro e he
    cases ty with
    | ref ρ' ty' kind =>
      cases kind with
      | Shared => simp [splitPendingByTy] at he
      | Mut =>
        rw [splitPendingByTy] at he; dsimp only at he
        split at he
        · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he; subst he; rfl
        · exact ih ty' e he
    | _ => simp [splitPendingByTy] at he
  | borrowShr ℓ ty_v =>
    intro e he
    cases ty with
    | ref ρ' ty' kind =>
      cases kind with
      | Mut => simp [splitPendingByTy] at he
      | Shared =>
        rw [splitPendingByTy] at he
        split at he
        · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he; subst he; rfl
        · cases he
    | _ => simp [splitPendingByTy] at he
  | symB σ _ =>
    intro e he
    rw [splitPendingByTy] at he
    split at he
    · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he; subst he; rfl
    · cases he
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | variant _ _ _ _ | ignored _ =>
    intro e he; simp [splitPendingByTy] at he

theorem dagSplitPending_byTyDag_pipeEntries_absInKeys_nil (R : List RegionVar)
    (v : SymVal) (ty : SymTy) :
    ∀ e ∈ (splitPendingByTyDag R v ty).2, absInKeysOfEntry e = [] := by
  induction v using SymVal.ind generalizing ty with
  | tuple vs ih =>
    intro e he
    cases ty with
    | tuple ts =>
      rw [splitPendingByTyDag] at he
      simp only [List.mem_flatten, List.mem_map] at he
      rcases he with ⟨es, ⟨p, ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, _, rfl⟩, rfl⟩, hes⟩
      exact ih vᵢ hv tᵢ e hes
    | _ => simp [splitPendingByTyDag] at he
  | box w ih =>
    intro e he
    cases ty with
    | box ty' =>
      rw [splitPendingByTyDag] at he
      exact ih ty' e he
    | _ => simp [splitPendingByTyDag] at he
  | array elemTy vs ih =>
    intro e he
    cases ty with
    | array ty' len =>
      rw [splitPendingByTyDag] at he
      simp only [List.mem_flatten, List.mem_map] at he
      rcases he with ⟨es, ⟨p, ⟨⟨vᵢ, hv⟩, _, rfl⟩, rfl⟩, hes⟩
      exact ih vᵢ hv ty' e hes
    | _ => simp [splitPendingByTyDag] at he
  | slice elemTy vs ih =>
    intro e he
    cases ty with
    | slice ty' =>
      rw [splitPendingByTyDag] at he
      simp only [List.mem_flatten, List.mem_map] at he
      rcases he with ⟨es, ⟨p, ⟨⟨vᵢ, hv⟩, _, rfl⟩, rfl⟩, hes⟩
      exact ih vᵢ hv ty' e hes
    | _ => simp [splitPendingByTyDag] at he
  | borrowMut ℓ w ih =>
    intro e he
    cases ty with
    | ref ρ' ty' kind =>
      cases kind with
      | Shared => simp [splitPendingByTyDag] at he
      | Mut =>
        rw [splitPendingByTyDag] at he; dsimp only at he
        split at he
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at he
          rcases he with rfl | hw
          · rfl
          · exact ih ty' e hw
        · exact ih ty' e he
    | _ => simp [splitPendingByTyDag] at he
  | borrowShr ℓ ty_v =>
    intro e he
    cases ty with
    | ref ρ' ty' kind =>
      cases kind with
      | Mut => simp [splitPendingByTyDag] at he
      | Shared =>
        rw [splitPendingByTyDag] at he
        split at he
        · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he; subst he; rfl
        · cases he
    | _ => simp [splitPendingByTyDag] at he
  | symB σ _ =>
    intro e he
    rw [splitPendingByTyDag] at he
    split at he
    · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he; subst he; rfl
    · cases he
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | variant _ _ _ _ | ignored _ =>
    intro e he; simp [splitPendingByTyDag] at he

private theorem dagSplitPending_outerMapAux_nonProj (ctx : PolyTyCtx Eff krate fd) (R : List RegionVar) :
    ∀ (fuel : Nat) (v : SymVal) (ty : SymTy) (a : ctx.carrier ty)
      (acc : SlotValMap ctx) (k : BackSlotKey),
      (∀ σ r, k ≠ .proj σ r) →
      splitPendingOuterMapAux ctx R fuel v ty a acc k = acc k
  | 0, _, _, _, acc, _, _ => rfl
  | fuel' + 1, v, ty, a, acc, k, hk => by
    cases v with
    | symB σ ty_s =>
      cases ty with
      | pattern base pat =>
        exact dagSplitPending_outerMapAux_nonProj ctx R fuel' (.symB σ ty_s) base _ acc k hk
      | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
        dsimp only [splitPendingOuterMapAux]; split
        · refine dagSplitPending_foldl_nonSpecial _ (fun r acc' =>
            match SymTy.giveBackSlotTy? [r] _ with
            | some slotTy =>
              match extractGiveBackSlotFromCarrier? ctx r _ _ a slotTy with
              | some a_slot => acc'.insert (.proj σ r) slotTy a_slot
              | none => acc'
            | none => acc') k (fun r m1 => by
            cases SymTy.giveBackSlotTy? [r] _ with
            | none => rfl
            | some slotTy =>
              dsimp only
              cases extractGiveBackSlotFromCarrier? ctx r _ _ a slotTy with
              | none => rfl
              | some a_slot =>
                dsimp only; simp [SlotValMap.insert, beq_false_of_ne (hk σ r)]) acc
        · rfl
    | borrowMut _ w =>
      cases ty with
      | pattern base pat => exact dagSplitPending_outerMapAux_nonProj ctx R fuel' _ base _ acc k hk
      | ref ρ' ty' kind =>
        cases kind with
        | Shared => rfl
        | Mut => exact dagSplitPending_outerMapAux_nonProj ctx R fuel' w ty' _ acc k hk
      | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl
    | box w =>
      cases ty with
      | pattern base pat => exact dagSplitPending_outerMapAux_nonProj ctx R fuel' _ base _ acc k hk
      | box ty' => exact dagSplitPending_outerMapAux_nonProj ctx R fuel' w ty' _ acc k hk
      | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl
    | tuple vs =>
      cases ty with
      | pattern base pat => exact dagSplitPending_outerMapAux_nonProj ctx R fuel' _ base _ acc k hk
      | tuple ts =>
        dsimp only [splitPendingOuterMapAux]
        refine dagSplitPending_foldl_nonSpecial _
          (fun (p : (SymVal × SymTy) × (Σ τ : SymTy, ctx.carrier τ)) acc' =>
            if h : p.2.1 = p.1.2 then
              splitPendingOuterMapAux ctx R fuel' p.1.1 p.1.2 (cast (congrArg ctx.carrier h) p.2.2) acc'
            else acc') k (fun p m0 => by
            split
            · exact dagSplitPending_outerMapAux_nonProj ctx R fuel' p.1.1 p.1.2 _ m0 k hk
            · rfl) acc
      | scalar _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl
    | array _ vs =>
      cases ty with
      | pattern base pat => exact dagSplitPending_outerMapAux_nonProj ctx R fuel' _ base _ acc k hk
      | array elem len =>
        dsimp only [splitPendingOuterMapAux]
        exact dagSplitPending_foldl_nonSpecial _ (fun (vᵢ, aᵢ) acc' =>
          splitPendingOuterMapAux ctx R fuel' vᵢ elem aᵢ acc') k
          (fun p m0 => dagSplitPending_outerMapAux_nonProj ctx R fuel' _ _ _ m0 k hk) acc
      | scalar _ | tuple _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl
    | slice _ vs =>
      cases ty with
      | pattern base pat => exact dagSplitPending_outerMapAux_nonProj ctx R fuel' _ base _ acc k hk
      | slice elem =>
        dsimp only [splitPendingOuterMapAux]
        exact dagSplitPending_foldl_nonSpecial _ (fun (vᵢ, aᵢ) acc' =>
          splitPendingOuterMapAux ctx R fuel' vᵢ elem aᵢ acc') k
          (fun p m0 => dagSplitPending_outerMapAux_nonProj ctx R fuel' _ _ _ m0 k hk) acc
      | scalar _ | tuple _ | array _ _ | adt _ _ _ _ _ | box _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl
    | bool _ | int _ _ | char _ | fnDef _ | sym _ _ | loanMut _ _
    | boxDerefPtr _ _ | bot _ | loanShr _ _ | borrowShr _ _
    | borrowRes _ _ | borrowFake _ | variant _ _ _ _ | ignored _ =>
      cases ty with
      | pattern base pat => exact dagSplitPending_outerMapAux_nonProj ctx R fuel' _ base _ acc k hk
      | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl

theorem dagSplitPending_outerMap_nonProj (ctx : PolyTyCtx Eff krate fd) (R : List RegionVar)
    (v_inner : SymVal) (ty_in : SymTy) (a : ctx.carrier ty_in)
    (k : BackSlotKey) (hk : ∀ σ r, k ≠ .proj σ r) :
    splitPendingOuterMap ctx R v_inner ty_in a k = none :=
  dagSplitPending_outerMapAux_nonProj ctx R
    (symValFuelSize v_inner + symTyFuelSize ty_in + 1) v_inner ty_in a (SlotValMap.empty ctx) k hk

private theorem dagSplitPending_valListToAbsEntries_mem {α : Type} (f : α → SymVal) :
    ∀ (xs : List α) (ys : List AbsProjEntry),
      valListToAbsEntries? (xs.map f) = some ys →
      ∀ x ∈ xs, ∃ es, valToAbsEntries? (f x) = some es ∧ ∀ e ∈ es, e ∈ ys
  | [], _, _, x, hx => by cases hx
  | x' :: xs', ys, hy, x, hx => by
    rw [List.map_cons, valListToAbsEntries?.eq_def] at hy
    dsimp only at hy
    cases hx' : valToAbsEntries? (f x') with
    | none => simp [hx'] at hy
    | some ex =>
      cases hxs : valListToAbsEntries? (xs'.map f) with
      | none => simp [hx', hxs] at hy
      | some exs =>
        rw [hx', hxs] at hy
        change some (ex ++ exs) = some ys at hy
        injection hy with hyeq
        subst hyeq
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ⟨ex, hx', fun e he => List.mem_append_left _ he⟩
        · obtain ⟨es, hes, hsub⟩ := dagSplitPending_valListToAbsEntries_mem f xs' exs hxs x htl
          exact ⟨es, hes, fun e he => List.mem_append_right _ (hsub e he)⟩

private theorem dagSplitPending_symB_fold_aux (ctx : PolyTyCtx Eff krate fd)
    (σ : SymId) (ty : SymTy) (a : ctx.carrier ty) (k : BackSlotKey) :
    ∀ (rs : List RegionVar) (m0 : SlotValMap ctx),
      (rs.foldl (fun acc' r =>
        match ty.giveBackSlotTy? [r] with
        | some slotTy =>
          match extractGiveBackSlotFromCarrier? ctx r (symTyFuelSize ty + 32) ty a slotTy with
          | some a_slot => acc'.insert (.proj σ r) slotTy a_slot
          | none => acc'
        | none => acc') m0) k ≠ m0 k →
      ∃ r ∈ rs, (ty.giveBackSlotTy? [r]).isSome = true ∧ k = .proj σ r
  | [], _, hd => absurd rfl hd
  | r :: rs, m0, hd => by
    simp only [List.foldl_cons] at hd
    let step := match ty.giveBackSlotTy? [r] with
      | some slotTy =>
        match extractGiveBackSlotFromCarrier? ctx r (symTyFuelSize ty + 32) ty a slotTy with
        | some a_slot => m0.insert (.proj σ r) slotTy a_slot
        | none => m0
      | none => m0
    by_cases hst : step k = m0 k
    · obtain ⟨r', hr', hgb, heq⟩ := dagSplitPending_symB_fold_aux ctx σ ty a k rs step (hst ▸ hd)
      exact ⟨r', .tail _ hr', hgb, heq⟩
    · refine ⟨r, .head _, ?_⟩
      dsimp only [step] at hst
      cases hgb : ty.giveBackSlotTy? [r] with
      | none => simp [hgb] at hst
      | some slotTy =>
        cases hext : extractGiveBackSlotFromCarrier? ctx r (symTyFuelSize ty + 32) ty a slotTy with
        | none => simp [hgb, hext] at hst
        | some a_slot =>
          refine ⟨rfl, Classical.byContradiction fun hne_k => hst ?_⟩
          simp [hgb, hext, SlotValMap.insert, beq_false_of_ne hne_k]

private theorem dagSplitPending_symB_fold_changed (ctx : PolyTyCtx Eff krate fd)
    (R : List RegionVar) (σ : SymId) (ty ty_outer : SymTy)
    (hall_eq : ty_outer.allRegions = ty.allRegions)
    (hgb_eq : ∀ r, ty_outer.giveBackSlotTy? [r] = ty.giveBackSlotTy? [r]) :
    ∀ (fuel : Nat) (a : ctx.carrier ty) (acc : SlotValMap ctx)
      (k : BackSlotKey) (outerEs : List AbsProjEntry) (isDag : Bool),
      valToAbsEntries? (if isDag then (splitPendingByTyDag R (.symB σ ty_outer) ty_outer).1
        else (splitPendingByTy R (.symB σ ty_outer) ty_outer).1) = some outerEs →
      splitPendingOuterMapAux ctx R fuel (.symB σ ty_outer) ty a acc k ≠ acc k →
      k ∈ (outerEs.flatMap absOutKeysOfEntry).map Prod.fst
  | 0, _, _, _, _, _, _, hne => absurd rfl hne
  | fuel' + 1, a, acc, k, outerEs, isDag, hve, hne => by
    cases ty with
    | pattern base pat =>
      have hall' : ty_outer.allRegions = base.allRegions := by simpa [SymTy.allRegions] using hall_eq
      have hgb' : ∀ r, ty_outer.giveBackSlotTy? [r] = base.giveBackSlotTy? [r] := fun r => by
        simpa [SymTy.giveBackSlotTy?] using hgb_eq r
      exact dagSplitPending_symB_fold_changed ctx R σ base ty_outer hall' hgb' fuel'
        (cast (ctx.carrier_pattern base pat) a) acc k outerEs isDag hve hne
    | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
    | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
      dsimp only [splitPendingOuterMapAux] at hne
      split at hne
      · rename_i hnot
        simp only [Bool.not_eq_true'] at hnot
        obtain ⟨r, hr_mem, hr_gb, rfl⟩ := dagSplitPending_symB_fold_aux ctx σ _ a k _ acc hne
        have hca : ty_outer.containsAnyRegion R = false := by
          simp only [SymTy.containsAnyRegion, SymTy.containsRegion, hall_eq] at hnot ⊢
          exact hnot
        have hval_outer : (if isDag then (splitPendingByTyDag R (.symB σ ty_outer) ty_outer).1
            else (splitPendingByTy R (.symB σ ty_outer) ty_outer).1) = .symB σ ty_outer := by
          cases isDag <;> simp [splitPendingByTyDag, splitPendingByTy, hca]
        rw [hval_outer] at hve
        rw [valToAbsEntries?.eq_def] at hve
        dsimp only at hve
        rw [hall_eq] at hve
        rw [← hall_eq] at hr_mem hve
        have hne_empty : (ty_outer.allRegions.eraseDups.filter (· != .erased)).isEmpty = false := by
          cases hregs : ty_outer.allRegions.eraseDups.filter (· != .erased) with
          | nil => rw [hregs] at hr_mem; cases hr_mem
          | cons _ _ => rfl
        simp only [hne_empty, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hve
        subst hve
        obtain ⟨τ_s, hτ⟩ := Option.isSome_iff_exists.mp hr_gb
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, absOutKeysOfEntry,
          List.mem_map, List.mem_filterMap, Option.map_eq_some_iff]
        exact ⟨(.proj σ r, τ_s), ⟨r, hr_mem, τ_s, by rw [hgb_eq r]; exact hτ, rfl⟩, rfl⟩
      · exact absurd rfl hne

private theorem dagSplitPending_outerMapAux_changed (ctx : PolyTyCtx Eff krate fd)
    (isDag : Bool) (R : List RegionVar) :
    ∀ (fuel : Nat) (v : SymVal) (ty : SymTy) (a : ctx.carrier ty)
      (acc : SlotValMap ctx) (k : BackSlotKey) (outerEs : List AbsProjEntry),
      (if isDag then splitPendingArgOKDag R v ty else splitPendingArgOK R v ty) = true →
      valToAbsEntries? (if isDag then (splitPendingByTyDag R v ty).1 else (splitPendingByTy R v ty).1) =
        some outerEs →
      splitPendingOuterMapAux ctx R fuel v ty a acc k ≠ acc k →
      k ∈ (outerEs.flatMap absOutKeysOfEntry).map Prod.fst
  | 0, _, _, _, acc, _, _, _, _, hne => absurd rfl hne
  | fuel' + 1, v, ty, a, acc, k, outerEs, hok, hve, hne => by
    cases v with
    | symB σ ty_s =>
      have hty_eq : ty_s = ty := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK,
          splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hok <;> exact hok.1
      subst hty_eq
      exact dagSplitPending_symB_fold_changed ctx R σ ty_s ty_s rfl (fun _ => rfl) (fuel' + 1) a acc k outerEs
        isDag hve hne
    | borrowMut ℓ w =>
      cases ty with
      | pattern base pat =>
        cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
      | ref ρ' ty' kind =>
        cases kind with
        | Shared => simp [splitPendingOuterMapAux] at hne
        | Mut =>
          have hcon : R.contains ρ' = true := by
            cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK,
              splitPendingArgOKDag, Bool.and_eq_true] at hok
            · exact hok.1.1
            · exact hok.1.1
          have hok' : (if isDag then splitPendingArgOKDag R w ty' else splitPendingArgOK R w ty') = true := by
            cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK,
              splitPendingArgOKDag, Bool.and_eq_true] at hok ⊢ <;> exact hok.2
          have hve' : valToAbsEntries? (if isDag then (splitPendingByTyDag R w ty').1
              else (splitPendingByTy R w ty').1) = some outerEs := by
            cases isDag
            · rw [splitPendingByTy] at hve; simp only [hcon, ↓reduceIte] at hve; exact hve
            · rw [splitPendingByTyDag] at hve; simp only [hcon, ↓reduceIte] at hve; exact hve
          exact dagSplitPending_outerMapAux_changed ctx isDag R fuel' w ty'
            (cast (ctx.carrier_ref ρ' ty' .Mut) a) acc k outerEs hok' hve' hne
      | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
        cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
    | box w =>
      cases ty with
      | pattern _ _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
      | box ty' =>
        have hok' : (if isDag then splitPendingArgOKDag R w ty' else splitPendingArgOK R w ty') = true := by
          cases isDag <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using hok
        have hve' : valToAbsEntries? (if isDag then (splitPendingByTyDag R w ty').1
            else (splitPendingByTy R w ty').1) = some outerEs := by
          cases isDag
          · rw [splitPendingByTy] at hve; rw [valToAbsEntries?.eq_def] at hve; exact hve
          · rw [splitPendingByTyDag] at hve; rw [valToAbsEntries?.eq_def] at hve; exact hve
        exact dagSplitPending_outerMapAux_changed ctx isDag R fuel' w ty'
          (cast (ctx.carrier_box ty') a) acc k outerEs hok' hve' hne
      | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
        cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
    | tuple vs =>
      cases ty with
      | pattern _ _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
      | tuple ts =>
        dsimp only [splitPendingOuterMapAux] at hne
        have hok' : ∀ (vᵢ : SymVal) (hv : vᵢ ∈ vs) (tᵢ : SymTy),
            (⟨vᵢ, hv⟩, tᵢ) ∈ vs.attach.zip ts →
            (if isDag then splitPendingArgOKDag R vᵢ tᵢ else splitPendingArgOK R vᵢ tᵢ) = true := by
          intro vᵢ hv tᵢ hm
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK,
            splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at hok
          · exact hok.2 (⟨vᵢ, hv⟩, tᵢ) hm
          · exact hok.2 (⟨vᵢ, hv⟩, tᵢ) hm
        let elemFn : {vᵢ // vᵢ ∈ vs} × SymTy → SymVal := fun p =>
          if isDag then (splitPendingByTyDag R p.1.1 p.2).1 else (splitPendingByTy R p.1.1 p.2).1
        have hve_map : valListToAbsEntries? ((vs.attach.zip ts).map elemFn) = some outerEs := by
          cases isDag
          · rw [splitPendingByTy] at hve; rw [valToAbsEntries?.eq_def] at hve
            simpa [elemFn, List.map_map, Function.comp_def] using hve
          · rw [splitPendingByTyDag] at hve; rw [valToAbsEntries?.eq_def] at hve
            simpa [elemFn, List.map_map, Function.comp_def] using hve
        let xs := unpackRightProd ctx ts (cast (ctx.carrier_tuple ts) a)
        have hfold : ∀ (ps : List ((SymVal × SymTy) × (Σ τ : SymTy, ctx.carrier τ)))
            (m0 : SlotValMap ctx),
            (∀ p ∈ ps, p.1 ∈ vs.zip ts) →
            (ps.foldl (fun acc' ((vᵢ, tᵢ), ⟨τ', aᵢ⟩) =>
              if h : τ' = tᵢ then
                splitPendingOuterMapAux ctx R fuel' vᵢ tᵢ (cast (congrArg ctx.carrier h) aᵢ) acc'
              else acc') m0) k ≠ m0 k →
            ∃ p ∈ ps, k ∈ (outerEs.flatMap absOutKeysOfEntry).map Prod.fst := by
          intro ps m0 hps hd
          induction ps generalizing m0 with
          | nil => exact absurd rfl hd
          | cons p ps ih =>
            simp only [List.foldl_cons] at hd
            let m1 := if h : p.2.1 = p.1.2 then
              splitPendingOuterMapAux ctx R fuel' p.1.1 p.1.2 (cast (congrArg ctx.carrier h) p.2.2) m0
              else m0
            by_cases hm1 : m1 k = m0 k
            · obtain ⟨q, hq, hqm⟩ := ih m1 (fun x hx => hps x (.tail _ hx)) (hm1 ▸ hd)
              exact ⟨q, .tail _ hq, hqm⟩
            · refine ⟨p, .head _, ?_⟩
              dsimp only [m1] at hm1
              split at hm1
              · rename_i heq
                obtain ⟨hv, hz⟩ := dagSplitPending_mem_attach_zip vs ts p.1 (hps p (.head _))
                obtain ⟨esᵢ, hveᵢ, hsubᵢ⟩ := dagSplitPending_valListToAbsEntries_mem elemFn
                  (vs.attach.zip ts) outerEs hve_map (⟨p.1.1, hv⟩, p.1.2) hz
                have hm_sub : k ∈ (esᵢ.flatMap absOutKeysOfEntry).map Prod.fst :=
                  dagSplitPending_outerMapAux_changed ctx isDag R fuel' p.1.1 p.1.2
                    (cast (congrArg ctx.carrier heq) p.2.2) m0 k esᵢ
                    (hok' p.1.1 hv p.1.2 hz) (by simpa [elemFn] using hveᵢ) hm1
                simp only [List.mem_map, List.mem_flatMap] at hm_sub ⊢
                rcases hm_sub with ⟨q, ⟨e, he, hqe⟩, rfl⟩
                exact ⟨q, ⟨e, hsubᵢ e he, hqe⟩, rfl⟩
              · exact absurd rfl hm1
        obtain ⟨_, _, hres⟩ := hfold ((vs.zip ts).zip xs) acc (fun p hp => (List.of_mem_zip hp).1) hne
        exact hres
      | scalar _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
        cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
    | array elemTy vs =>
      cases ty with
      | pattern _ _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
      | array elem len =>
        dsimp only [splitPendingOuterMapAux] at hne
        have hok' : ∀ (vᵢ : SymVal) (hv : vᵢ ∈ vs),
            (if isDag then splitPendingArgOKDag R vᵢ elem else splitPendingArgOK R vᵢ elem) = true := by
          intro vᵢ hv
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK,
            splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at hok
          · exact hok.2 ⟨vᵢ, hv⟩ (List.mem_attach _ _)
          · exact hok.2 ⟨vᵢ, hv⟩ (List.mem_attach _ _)
        let elemFn : {vᵢ // vᵢ ∈ vs} → SymVal := fun p =>
          if isDag then (splitPendingByTyDag R p.1 elem).1 else (splitPendingByTy R p.1 elem).1
        have hve_map : valListToAbsEntries? (vs.attach.map elemFn) = some outerEs := by
          cases isDag
          · rw [splitPendingByTy] at hve; rw [valToAbsEntries?.eq_def] at hve
            simpa [elemFn, List.map_map, Function.comp_def] using hve
          · rw [splitPendingByTyDag] at hve; rw [valToAbsEntries?.eq_def] at hve
            simpa [elemFn, List.map_map, Function.comp_def] using hve
        have hfold : ∀ (ps : List (SymVal × ctx.carrier elem)) (m0 : SlotValMap ctx),
            (∀ p ∈ ps, p.1 ∈ vs) →
            (ps.foldl (fun acc' (vᵢ, aᵢ) => splitPendingOuterMapAux ctx R fuel' vᵢ elem aᵢ acc') m0) k ≠ m0 k →
            k ∈ (outerEs.flatMap absOutKeysOfEntry).map Prod.fst := by
          intro ps m0 hps hd
          induction ps generalizing m0 with
          | nil => exact absurd rfl hd
          | cons p ps ih =>
            simp only [List.foldl_cons] at hd
            let m1 := splitPendingOuterMapAux ctx R fuel' p.1 elem p.2 m0
            by_cases hm1 : m1 k = m0 k
            · exact ih m1 (fun x hx => hps x (.tail _ hx)) (hm1 ▸ hd)
            · have hv : p.1 ∈ vs := hps p (.head _)
              obtain ⟨esᵢ, hveᵢ, hsubᵢ⟩ := dagSplitPending_valListToAbsEntries_mem elemFn
                vs.attach outerEs hve_map ⟨p.1, hv⟩ (List.mem_attach _ _)
              have hm_sub := dagSplitPending_outerMapAux_changed ctx isDag R fuel' p.1 elem p.2 m0 k esᵢ
                (hok' p.1 hv) (by simpa [elemFn] using hveᵢ) hm1
              simp only [List.mem_map, List.mem_flatMap] at hm_sub ⊢
              rcases hm_sub with ⟨q, ⟨e, he, hqe⟩, rfl⟩
              exact ⟨q, ⟨e, hsubᵢ e he, hqe⟩, rfl⟩
        exact hfold (vs.zip (cast (ctx.carrier_array elem len) a)) acc (fun p hp => (List.of_mem_zip hp).1) hne
      | scalar _ | tuple _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
        cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
    | slice elemTy vs =>
      cases ty with
      | pattern _ _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
      | slice elem =>
        dsimp only [splitPendingOuterMapAux] at hne
        have hok' : ∀ (vᵢ : SymVal) (hv : vᵢ ∈ vs),
            (if isDag then splitPendingArgOKDag R vᵢ elem else splitPendingArgOK R vᵢ elem) = true := by
          intro vᵢ hv
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK,
            splitPendingArgOKDag, List.all_eq_true] at hok
          · exact hok ⟨vᵢ, hv⟩ (List.mem_attach _ _)
          · exact hok ⟨vᵢ, hv⟩ (List.mem_attach _ _)
        let elemFn : {vᵢ // vᵢ ∈ vs} → SymVal := fun p =>
          if isDag then (splitPendingByTyDag R p.1 elem).1 else (splitPendingByTy R p.1 elem).1
        have hve_map : valListToAbsEntries? (vs.attach.map elemFn) = some outerEs := by
          cases isDag
          · rw [splitPendingByTy] at hve; rw [valToAbsEntries?.eq_def] at hve
            simpa [elemFn, List.map_map, Function.comp_def] using hve
          · rw [splitPendingByTyDag] at hve; rw [valToAbsEntries?.eq_def] at hve
            simpa [elemFn, List.map_map, Function.comp_def] using hve
        have hfold : ∀ (ps : List (SymVal × ctx.carrier elem)) (m0 : SlotValMap ctx),
            (∀ p ∈ ps, p.1 ∈ vs) →
            (ps.foldl (fun acc' (vᵢ, aᵢ) => splitPendingOuterMapAux ctx R fuel' vᵢ elem aᵢ acc') m0) k ≠ m0 k →
            k ∈ (outerEs.flatMap absOutKeysOfEntry).map Prod.fst := by
          intro ps m0 hps hd
          induction ps generalizing m0 with
          | nil => exact absurd rfl hd
          | cons p ps ih =>
            simp only [List.foldl_cons] at hd
            let m1 := splitPendingOuterMapAux ctx R fuel' p.1 elem p.2 m0
            by_cases hm1 : m1 k = m0 k
            · exact ih m1 (fun x hx => hps x (.tail _ hx)) (hm1 ▸ hd)
            · have hv : p.1 ∈ vs := hps p (.head _)
              obtain ⟨esᵢ, hveᵢ, hsubᵢ⟩ := dagSplitPending_valListToAbsEntries_mem elemFn
                vs.attach outerEs hve_map ⟨p.1, hv⟩ (List.mem_attach _ _)
              have hm_sub := dagSplitPending_outerMapAux_changed ctx isDag R fuel' p.1 elem p.2 m0 k esᵢ
                (hok' p.1 hv) (by simpa [elemFn] using hveᵢ) hm1
              simp only [List.mem_map, List.mem_flatMap] at hm_sub ⊢
              rcases hm_sub with ⟨q, ⟨e, he, hqe⟩, rfl⟩
              exact ⟨q, ⟨e, hsubᵢ e he, hqe⟩, rfl⟩
        exact hfold (vs.zip (cast (ctx.carrier_slice elem) a)) acc (fun p hp => (List.of_mem_zip hp).1) hne
      | scalar _ | tuple _ | array _ _ | adt _ _ _ _ _ | box _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
        cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
    | sym σ_s ty_s =>
      have hsym : ∀ (f : Nat) (ty' : SymTy) (a' : ctx.carrier ty') (m0 : SlotValMap ctx),
          splitPendingOuterMapAux ctx R f (.sym σ_s ty_s) ty' a' m0 = m0 := by
        intro f; induction f with
        | zero => intro _ _ _; rfl
        | succ f ihf =>
          intro ty' a' m0
          cases ty' with
          | pattern b' _ => exact ihf b' _ m0
          | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
          | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl
      exact absurd (congrFun (hsym (fuel' + 1) ty a acc) k) hne
    | loanMut ℓ_m ty_m =>
      have hlm : ∀ (f : Nat) (ty' : SymTy) (a' : ctx.carrier ty') (m0 : SlotValMap ctx),
          splitPendingOuterMapAux ctx R f (.loanMut ℓ_m ty_m) ty' a' m0 = m0 := by
        intro f; induction f with
        | zero => intro _ _ _; rfl
        | succ f ihf =>
          intro ty' a' m0
          cases ty' with
          | pattern b' _ => exact ihf b' _ m0
          | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
          | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never => rfl
      exact absurd (congrFun (hlm (fuel' + 1) ty a acc) k) hne
    | bool _ | int _ _ | char _ | fnDef _
    | boxDerefPtr _ _ | bot _ | loanShr _ _ | borrowShr _ _
    | borrowRes _ _ | borrowFake _ | variant _ _ _ _ | ignored _ =>
      cases ty with
      | pattern base pat =>
        cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok
      | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
      | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
        simp [splitPendingOuterMapAux] at hne
termination_by fuel _ _ _ _ _ _ _ _ => fuel

theorem dagSplitPending_outerMap_dom (ctx : PolyTyCtx Eff krate fd) (isDag : Bool) (R : List RegionVar)
    (v_inner : SymVal) (ty_in : SymTy) (a : ctx.carrier ty_in)
    (outerEs : List AbsProjEntry)
    (hok : (if isDag then splitPendingArgOKDag R v_inner ty_in else splitPendingArgOK R v_inner ty_in) = true)
    (hve : valToAbsEntries? (if isDag then (splitPendingByTyDag R v_inner ty_in).1
      else (splitPendingByTy R v_inner ty_in).1) = some outerEs) :
    ∀ k, (splitPendingOuterMap ctx R v_inner ty_in a k).isSome = true →
      k ∈ (outerEs.flatMap absOutKeysOfEntry).map Prod.fst := by
  intro k hk
  unfold splitPendingOuterMap at hk
  refine dagSplitPending_outerMapAux_changed ctx isDag R
    (symValFuelSize v_inner + symTyFuelSize ty_in + 1) v_inner ty_in a (SlotValMap.empty ctx)
    k outerEs hok hve (by intro heq; rw [heq] at hk; simp [SlotValMap.empty] at hk)

end DagSplitPendingPure

/-! ## Section 2: `WireSlotBag` / `InterpAbsOutEntries` / Combinator Helpers -/

section DagSplitPendingCombinators

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [LLBCBaseGS GF] in
private theorem dagSplitPending_bigSepL_mono {α : Type} {xs : List α} {Φ Ψ : α → IProp GF}
    (h : ∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) :
    ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans
      (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
    exact BI.sep_mono (h x (.head _)) (ih fun y hy => h y (.tail _ hy))

private theorem dagSplitPending_wireSlotBag_perm
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) {U : LLBC.Loan → Option Nat}
    {ks₁ ks₂ : List (BackSlotKey × SymTy)} (hp : ks₁.Perm ks₂) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L γt slotRes U ks₁ m ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U ks₂ m :=
  (BigSepL.bigSepL_perm (PROP := IProp GF) hp).1

/-- Partially apply `(.loan ℓ, ty, a)` into `A.id` while replacing entry `idx`
    (`.loanMut ℓ ty`) with `outerEs`, optionally post-mapping `splitPendingOuterMap` (`doPostOuter`). -/
private theorem dagSplitPending_partialApplyKey_replace
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A : RegionAbs} {fs fs' : List AbsEntryFrac}
    (doPostOuter : Bool) (m_outer_fix : SlotValMap ctx) (P_outer : IProp GF)
    (fs_pre : List AbsEntryFrac) (f_mid : AbsEntryFrac) (fs_outer fs_suf : List AbsEntryFrac)
    {pre suf outerEs : List AbsProjEntry} {ℓ : LLBC.Loan} {ty : SymTy} (a : ctx.carrier ty)
    (hentries : A.entries = pre ++ [AbsProjEntry.loanMut ℓ ty] ++ suf)
    (hfs_eq : fs = fs_pre ++ [f_mid] ++ fs_suf)
    (hfs'_eq : fs' = fs_pre ++ fs_outer ++ fs_suf)
    (hpre_len : pre.length = fs_pre.length)
    (hsuf_len : suf.length = fs_suf.length)
    (houter_len : outerEs.length = fs_outer.length)
    (hsc_e : EdgeResScoped ectx)
    (hsc_h : ∀ e ∈ edges, HandoffEdgeScoped e)
    (hne_pre_suf : ∀ p ∈ (pre ++ suf).flatMap absInKeysOfEntry, p.1 ≠ BackSlotKey.loan ℓ)
    (hm_outer_nonEdge : ∀ p c i, m_outer_fix (.edge p c i) = none)
    (hm_outer_dom : ∀ k, (∀ p c i, k ≠ .edge p c i) → (m_outer_fix k).isSome = true →
      k ∈ (outerEs.flatMap absOutKeysOfEntry).map Prod.fst)
    (hm_outer_disj : ∀ k ∈ ((pre ++ suf).flatMap absOutKeysOfEntry ++ ectx.outWiresOf A.id).map Prod.fst ++
      ectx.retiredWires A.id, m_outer_fix k = none)
    (hrel_a : SlotCarrierBridgeRel env ctx bridge ty a)
    (hrelay_outer : ∀ m_out : SlotValMap ctx, P_outer -∗
      |={⊤}=> WireSlotBag env ctx bridge L γt slotRes U (outerEs.flatMap absOutKeysOfEntry)
        (if doPostOuter then m_outer_fix.union m_out else m_out)) :
    let env_pa := env_exec.partialApplyKey A.id (.loan ℓ) ty a
    let env_outer := if doPostOuter then env_pa.postMapBack A.id (fun m_out => m_outer_fix.union m_out) else env_pa
    LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty a -∗
    P_outer -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_outer edges
      { A with entries := pre ++ outerEs ++ suf } fs' := by
  intro env_pa env_outer
  let g_out : SlotValMap ctx → SlotValMap ctx := fun m_out =>
    if doPostOuter then m_outer_fix.union m_out else m_out
  let m_fix : SlotValMap ctx := (SlotValMap.empty ctx).insert (.loan ℓ) ty a
  have hnone_ps : ∀ p ∈ (pre ++ suf).flatMap absInKeysOfEntry, m_fix p.1 = none := fun p hp => by
    simp [m_fix, SlotValMap.insert, beq_false_of_ne (hne_pre_suf p hp), SlotValMap.empty]
  have hnone_w : ∀ p ∈ ectx.inWiresOf A.id, m_fix p.1 = none := fun p hp => by
    simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> rfl
  have hres_fix : LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty a ⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ) ty m_fix := by
    iintro Hpay
    unfold SlotResEntry
    iexists a
    isplitr; · ipureintro; exact ⟨SlotValMap.getTyped?_insert_self _ _ _ _, hrel_a⟩
    iexact Hpay
  have hlen' : (pre ++ outerEs ++ suf).length = fs'.length := by
    simp only [hfs'_eq, List.length_append, hpre_len, houter_len, hsuf_len]
  have hg_pres : ∀ (m_out : SlotValMap ctx) {k : BackSlotKey},
      k ∈ ((pre ++ suf).flatMap absOutKeysOfEntry ++ ectx.outWiresOf A.id).map Prod.fst ++ ectx.retiredWires A.id →
      g_out m_out k = m_out k := fun m_out k hk => by
    dsimp only [g_out]
    cases doPostOuter
    · rfl
    · exact SlotValMap.union_eq_right (hm_outer_disj k hk)
  have hg_edge : ∀ (m_out : SlotValMap ctx) (p c : AbsId) (i : Nat),
      g_out m_out (.edge p c i) = m_out (.edge p c i) := fun m_out p c i => by
    dsimp only [g_out]
    cases doPostOuter
    · rfl
    · exact SlotValMap.union_eq_right (hm_outer_nonEdge p c i)
  unfold OwnAbsDagEntry InterpAbsDagWand
  iintro Hpay HP_outer ⟨%held, Hh, %hlen, Hwand⟩
  ihave Hfix := hres_fix $$ Hpay
  let held' : IProp GF := iprop(SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ) ty m_fix ∗ P_outer ∗ held)
  iexists held'
  isplitl [Hfix HP_outer Hh]; · dsimp only [held']; iframe Hfix HP_outer Hh
  isplitr; · ipureintro; exact hlen'
  iintro %m_in %TermPost %Ψ ⟨Hfix', HP_outer', Hh'⟩ Hpool Hin Hwin Hpar HexIn Hwp
  have hin_perm : ((pre ++ suf).flatMap absInKeysOfEntry ++ [(BackSlotKey.loan ℓ, ty)]).Perm
      ((pre ++ [AbsProjEntry.loanMut ℓ ty] ++ suf).flatMap absInKeysOfEntry) := by
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, absInKeysOfEntry,
      List.append_nil, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  have hHin' :
      InterpAbsInEntries env ctx bridge L γt slotRes U m_in (pre ++ outerEs ++ suf) ∗
      SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ) ty m_fix ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U (m_fix.union m_in) A.entries := by
    iintro ⟨H0, Hfx⟩
    ihave H0_bag := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in
      (pre ++ outerEs ++ suf)).1 $$ H0
    irevert H0_bag; simp only [List.flatMap_append]; iintro H0_bag
    icases (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_in).1 $$ H0_bag with ⟨Hpre_out, Hsuf⟩
    icases (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_in).1 $$ Hpre_out with ⟨Hpre, _⟩
    iapply (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes _ A.entries).2
    rw [hentries]
    iapply (dagSplitPending_wireSlotBag_perm env ctx bridge L γt slotRes hin_perm _)
    iapply (WireSlotBag_append env ctx bridge L γt slotRes _ _ _).2
    isplitl [Hpre Hsuf]
    · iapply (WireSlotBag_union_right hnone_ps)
      simp only [List.flatMap_append]
      iapply (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_in).2
      iframe Hpre Hsuf
    · iapply (WireSlotBag_cons env ctx bridge L γt slotRes (.loan ℓ, ty) [] _).2
      isplitl [Hfx]
      · iapply (SlotResEntry_extends (fun k v hk =>
          (SlotValMap.union_eq_left (Option.isSome_iff_exists.mpr ⟨v, hk⟩)).trans hk))
        iexact Hfx
      · rw [WireSlotBag_nil]; itrivial
  ihave Hin' := hHin' $$ [Hin Hfix']; · iframe Hin Hfix'
  ihave Hwin' := WireSlotBag_union_right hnone_w $$ Hwin
  have hedge_eq : ∀ p c k, (m_fix.union m_in) (.edge p c k) = m_in (.edge p c k) := fun p c k =>
    SlotValMap.union_eq_right rfl
  ihave Hpar' := (dagSplitPending_bigSepL_mono fun pid _ =>
    hsc_e pid A.id m_in (m_fix.union m_in) (fun k v hv => (hedge_eq pid A.id k).symm ▸ hv)) $$ Hpar
  ihave HexIn' := (dagSplitPending_bigSepL_mono (Ψ := fun p => p.2 (m_fix.union m_in)) fun p hp => by
    simp only [edgesExtraIn, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨e, ⟨he, hce⟩, rfl⟩
    have heq : e.consId = A.id := beq_iff_eq.mp hce
    exact hsc_h e he m_in (m_fix.union m_in) (fun k v hv => by
      rw [heq] at hv ⊢
      exact (hedge_eq e.prodId A.id k).symm ▸ hv)) $$ HexIn
  have hmap_eq : m_in.insert (.loan ℓ) ty a = m_fix.union m_in := by
    funext k
    by_cases heq : k = .loan ℓ
    · subst heq; simp [m_fix, SlotValMap.insert, SlotValMap.union]
    · simp [m_fix, SlotValMap.insert, SlotValMap.union, beq_false_of_ne heq, SlotValMap.empty]
  have Hres_step :
      ((∀ m_in' TermPost' Ψ', held -∗ NaPool γt (↑unsyncN) -∗
          InterpAbsInEntries env ctx bridge L γt slotRes U m_in' A.entries -∗
          WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) m_in' -∗
          ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id m_in') -∗
          ([∗list] p ∈ edgesExtraIn edges A.id, p.2 m_in') -∗
          Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (env_exec.backs A.id m_in') Ψ' -∗
          |={⊤}=> ∃ m_out, ⌜OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out⌝ ∗
            NaPool γt (↑unsyncN) ∗
            InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ∗
            WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out ∗
            ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ∗
            ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) ∗ Ψ' m_out) ∗
        held ∗ NaPool γt (↑unsyncN) ∗
        InterpAbsInEntries env ctx bridge L γt slotRes U (m_fix.union m_in) A.entries ∗
        WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) (m_fix.union m_in) ∗
        ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id (m_fix.union m_in)) ∗
        ([∗list] p ∈ edgesExtraIn edges A.id, p.2 (m_fix.union m_in)) ∗
        Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (env_outer.backs A.id m_in) Ψ) ⊢@{IProp GF}
      |={⊤}=> ∃ m_out, ⌜OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out⌝ ∗
        NaPool γt (↑unsyncN) ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ∗
        WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out ∗
        ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ∗
        ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) ∗
        Ψ (g_out m_out) := by
    iintro ⟨Hw_s, Hh_s, Hpool_s, Hin_s, Hwin_s, Hpar_s, HexIn_s, Hwp_s⟩
    irevert Hwp_s
    dsimp only [env_outer, env_pa, SymExecEnv.partialApplyKey, SymExecEnv.postMapBack,
      SymExecEnv.insertBack, g_out]
    cases doPostOuter
    · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hmap_eq]
      iintro Hwp_s
      imod Hw_s $$ %(m_fix.union m_in) %TermPost %Ψ Hh_s Hpool_s Hin_s Hwin_s Hpar_s HexIn_s Hwp_s with
        ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
      imodintro; iexists m_out
      isplitr; · ipureintro; exact hdom
      iframe Hpool' Hout Hwout Hcons HexOut Hψ
    · simp only [↓reduceIte, beq_self_eq_true, hmap_eq, Aeneas.ITree.wpWith_bind_eq]
      iintro Hwp_s
      imod Hw_s $$ %(m_fix.union m_in) %TermPost
        %(fun m_out => Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (pure (m_outer_fix.union m_out)) Ψ)
        Hh_s Hpool_s Hin_s Hwin_s Hpar_s HexIn_s Hwp_s with
        ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hwp_pure⟩
      irevert Hwp_pure; dsimp only; rw [Aeneas.ITree.wpWith_pure]; iintro Hfupd_ψ
      imod Hfupd_ψ with Hψ
      imodintro; iexists m_out
      isplitr; · ipureintro; exact hdom
      iframe Hpool' Hout Hwout Hcons HexOut Hψ
  ihave Hres_step' := Hres_step $$ [Hwand Hh' Hpool Hin' Hwin' Hpar' HexIn' Hwp]
  · iframe Hwand Hh' Hpool Hin' Hwin' Hpar' HexIn' Hwp
  imod Hres_step' with ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
  ihave Hrel_outer := hrelay_outer m_out $$ HP_outer'
  imod Hrel_outer with Houter_bag
  have hdom' : OutputKeyDom { A with entries := pre ++ outerEs ++ suf }
      (ectx.outWiresOf { A with entries := pre ++ outerEs ++ suf }.id)
      (ectx.retiredWires { A with entries := pre ++ outerEs ++ suf }.id) (g_out m_out) := by
    refine ⟨fun p c i hs => ?_, fun k hk hs => ?_⟩
    · rw [hg_edge] at hs; exact hdom.1 p c i hs
    · have hcase : (doPostOuter = true ∧ (m_outer_fix k).isSome = true) ∨ (m_out k).isSome = true := by
        dsimp only [g_out] at hs
        cases hdp : doPostOuter
        · rw [hdp] at hs; exact Or.inr hs
        · simp only [hdp, ↓reduceIte, SlotValMap.union] at hs
          cases hm1 : m_outer_fix k with
          | some _ => exact Or.inl ⟨rfl, rfl⟩
          | none => simp only [hm1] at hs; exact Or.inr hs
      rcases hcase with ⟨_, hm1⟩ | hm2
      · have hmem := hm_outer_dom k hk hm1
        simp only [absOutKeys, List.flatMap_append, List.map_append, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hmem)))
      · have h0 := hdom.2 k hk hm2
        simp only [List.map_append, List.mem_append] at h0 ⊢
        rcases h0 with (ha | hw) | hr
        · left; left
          simp only [absOutKeys, hentries, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            absOutKeysOfEntry_loanMut, List.append_nil, List.map_append, List.mem_append] at ha ⊢
          rcases ha with hp | hsuf
          · exact Or.inl (Or.inl hp)
          · exact Or.inr hsuf
        · left; right; exact hw
        · right; exact hr
  -- Split `Hout` into `pre` (`fs_pre`), `loanMut ℓ ty` (`[f_mid]`), and `suf` (`fs_suf`)
  have hpre_suf_split :
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out pre fs_pre ∗
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out suf fs_suf := by
    rw [hentries, hfs_eq]
    refine (InterpAbsOutEntries_append env ctx bridge L Γ Γ_symB S γt slotRes m_out
      (pre ++ [AbsProjEntry.loanMut ℓ ty]) suf (fs_pre ++ [f_mid]) fs_suf
      (by simp [hpre_len])).1.trans ?_
    refine BI.sep_mono ?_ .rfl
    refine (InterpAbsOutEntries_append env ctx bridge L Γ Γ_symB S γt slotRes m_out
      pre [AbsProjEntry.loanMut ℓ ty] fs_pre [f_mid] hpre_len).1.trans ?_
    iintro ⟨H0, _⟩; iexact H0
  icases hpre_suf_split $$ Hout with ⟨Hpre_out, Hsuf_out⟩
  have Hpre_trans :
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out pre fs_pre ⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U (g_out m_out) pre fs_pre := by
    refine (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out
      pre fs_pre hpre_len).1.trans ?_
    refine .trans ?_ (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes
      (g_out m_out) pre fs_pre hpre_len).2
    refine (WireSlotBag_congr_map fun p hp => (hg_pres m_out (by
      simp only [List.flatMap_append, List.map_append, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))))).symm).1
  have Hsuf_trans :
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out suf fs_suf ⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U (g_out m_out) suf fs_suf := by
    refine (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out
      suf fs_suf hsuf_len).1.trans ?_
    refine .trans ?_ (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes
      (g_out m_out) suf fs_suf hsuf_len).2
    refine (WireSlotBag_congr_map fun p hp => (hg_pres m_out (by
      simp only [List.flatMap_append, List.map_append, List.mem_append]
      exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))))).symm).1
  have Hwout_trans :
      WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) (g_out m_out) :=
    (WireSlotBag_congr_map fun p hp => (hg_pres m_out (by
      simp only [List.map_append, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩)))).symm).1
  have Hcons_trans :
      ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ⊢@{IProp GF}
      ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid (g_out m_out)) :=
    dagSplitPending_bigSepL_mono fun cid _ =>
      hsc_e A.id cid m_out (g_out m_out) (fun k v hv => (hg_edge m_out A.id cid k).symm ▸ hv)
  have HexOut_trans :
      ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) ⊢@{IProp GF}
      ([∗list] p ∈ edgesExtraOut edges A.id, p.2 (g_out m_out)) :=
    dagSplitPending_bigSepL_mono fun p hp => by
      simp only [edgesExtraOut, List.mem_map, List.mem_filter] at hp
      rcases hp with ⟨e, ⟨he, _⟩, rfl⟩
      exact hsc_h e he m_out (g_out m_out) (fun k v hv => (hg_edge m_out e.prodId e.consId k).symm ▸ hv)
  imodintro; iexists g_out m_out
  isplitr; · ipureintro; exact hdom'
  iframe Hpool' Hψ
  isplitl [Hpre_out Houter_bag Hsuf_out]
  · rw [hfs'_eq]
    have hpre_o : InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U (g_out m_out) outerEs fs_outer ⊣⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes U (outerEs.flatMap absOutKeysOfEntry) (g_out m_out) :=
      InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes
        (g_out m_out) outerEs fs_outer houter_len
    iapply (InterpAbsOutEntries_append env ctx bridge L Γ Γ_symB S γt slotRes (g_out m_out)
      (pre ++ outerEs) suf (fs_pre ++ fs_outer) fs_suf (by simp [hpre_len, houter_len])).2
    isplitl [Hpre_out Houter_bag]
    · iapply (InterpAbsOutEntries_append env ctx bridge L Γ Γ_symB S γt slotRes (g_out m_out)
        pre outerEs fs_pre fs_outer hpre_len).2
      isplitl [Hpre_out]; · iapply Hpre_trans; iexact Hpre_out
      · iapply hpre_o.2; iexact Houter_bag
    · iapply Hsuf_trans; iexact Hsuf_out
  isplitl [Hwout]; · iapply Hwout_trans; iexact Hwout
  isplitl [Hcons]; · iapply Hcons_trans; iexact Hcons
  · iapply HexOut_trans; iexact HexOut

/-- Post-map a single target `pipeId` with `splitPendingPostMap ctx ℓ_orig t.R_reg v_inner ty_in`,
    extracting resolved `(ℓ_orig, r, slotTy)` from `ectx.outWiresOf`, producing `pipeEntries`
    with exact fraction list `fs_t` (`[P2-2]`), and preserving `.edge`, `outerPipeOut`,
    unsplit `innerOut`, `retiredWires`, and existing `A_pipe.entries`. -/
private theorem dagSplitPending_postMap_pipe
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {env_exec : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {A_pipe : RegionAbs} {fs : List AbsEntryFrac}
    (isDag : Bool) (ℓ_orig : LLBC.Loan) (t : SplitPendingTarget) (v_inner : SymVal) (ty_in : SymTy)
    (pipeEntries : List AbsProjEntry) (fs_t : List AbsEntryFrac) (P_t : IProp GF)
    (hnp : dagSplitPending_noPatternSplit v_inner ty_in = true)
    (hflat : isDag = false → splitPendingArgOK t.R_reg v_inner ty_in = true)
    (hpipe_id : A_pipe.id = t.pipeId)
    (hpipe_in_nil : ∀ e ∈ pipeEntries, absInKeysOfEntry e = [])
    (hpipe_eq : pipeEntries = if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
      else (splitPendingByTy t.R_reg v_inner ty_in).2)
    (hlen_t : pipeEntries.length = fs_t.length)
    (hsc_e : EdgeResScoped ectx)
    (hsc_h : ∀ e ∈ edges, HandoffEdgeScoped e)
    (hwire_perm : (((ectx.innerOut t.pipeId).filter
      (fun p => p.1 == ℓ_orig && t.R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome)).map
      (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).Perm
      (dagSplitPending_wireKeys ℓ_orig t.R_reg ty_in))
    (hdisj_out : ∀ k ∈ (absOutKeys A_pipe ++
      (dagSplitPending_ectx_removeInner ectx ℓ_orig [t] (some ty_in)).outWiresOf t.pipeId).map Prod.fst,
      k ∉ (pipeEntries.flatMap absOutKeysOfEntry).map Prod.fst)
    (hrelay : ∀ m_out : SlotValMap ctx,
      P_t -∗
      WireSlotBag env ctx bridge L γt slotRes U (dagSplitPending_wireKeys ℓ_orig t.R_reg ty_in) m_out -∗
      |={⊤}=> InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U
        (splitPendingPostMap ctx ℓ_orig t.R_reg v_inner ty_in m_out) pipeEntries fs_t) :
    let ectx' := dagSplitPending_ectx_removeInner ectx ℓ_orig [t] (some ty_in)
    let g := splitPendingPostMap ctx ℓ_orig t.R_reg v_inner ty_in
    P_t -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A_pipe fs -∗
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx'
      (env_exec.postMapBack t.pipeId g) edges
      { A_pipe with entries := A_pipe.entries ++ pipeEntries } (fs ++ fs_t) := by
  intro ectx' g
  let A_new := { A_pipe with entries := A_pipe.entries ++ pipeEntries }
  have hnot_inner_abs : ∀ k ∈ (absOutKeys A_pipe).map Prod.fst, ∀ r ∈ t.R_reg,
      (ty_in.giveBackSlotTy? [r]).isSome = true → k ≠ .loanInner ℓ_orig r := by
    intro k hk r _ _ heq
    simp only [absOutKeys, List.mem_map, List.mem_flatMap] at hk
    rcases hk with ⟨⟨k₀, τ₀⟩, ⟨e, _, hkt⟩, rfl⟩
    cases e with
    | borrowMut ℓ_e v_e =>
      simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hkt
      rcases hkt with ⟨_, _, hkq⟩; rw [← hkq] at heq; cases heq
    | projBorrows σ_e ty_e rs_e =>
      simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hkt
      rcases hkt with ⟨_, _, _, _, hkq⟩; rw [← hkq] at heq; cases heq
    | symProj σ_e ty_e rs_e isL =>
      cases isL <;> simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hkt
      · rcases hkt with ⟨_, _, _, _, hkq⟩; rw [← hkq] at heq; cases heq
      · cases hkt
    | _ => simp [absOutKeysOfEntry] at hkt
  have hkept_not_mem : ∀ p ∈ (ectx.innerOut t.pipeId).filter
      (fun p => !(p.1 == ℓ_orig && t.R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome)),
      BackSlotKey.loanInner p.1 p.2.1 ∉ (pipeEntries.flatMap absOutKeysOfEntry).map Prod.fst :=
    fun p hp => hdisj_out _ (List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨p, by simpa [ectx', dagSplitPending_ectx_removeInner] using hp, rfl⟩)), rfl⟩)
  have hpres_g_key : ∀ (m_out : SlotValMap ctx) (k : BackSlotKey),
      (∀ r ∈ t.R_reg, (ty_in.giveBackSlotTy? [r]).isSome = true → k ≠ .loanInner ℓ_orig r) →
      k ∉ (pipeEntries.flatMap absOutKeysOfEntry).map Prod.fst →
      g m_out k = m_out k := fun m_out k hni hnm =>
    dagSplitPending_splitPendingPostMap_preserves_of_not_mem ctx isDag ℓ_orig t.R_reg v_inner ty_in
      m_out k hnp hflat hni (by cases isDag <;> simpa [hpipe_eq] using hnm)
  unfold OwnAbsDagEntry InterpAbsDagWand
  iintro HP ⟨%held, Hh, %hlen, Hwand⟩
  let held' : IProp GF := iprop(P_t ∗ held)
  iexists held'
  isplitl [HP Hh]; · dsimp only [held']; iframe HP Hh
  isplitr; · ipureintro; simp only [List.length_append, hlen, hlen_t]
  dsimp only [SymExecEnv.postMapBack, SymExecEnv.insertBack]
  iintro %m_in %TermPost %Ψ ⟨HP', Hh'⟩ Hpool Hin Hwin Hpar HexIn Hwp
  have hHin0 : InterpAbsInEntries env ctx bridge L γt slotRes U m_in A_new.entries ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U m_in A_pipe.entries := by
    refine (InterpAbsInEntries_equiv_wireSlotBag ..).1.trans ?_
    refine .trans ?_ (InterpAbsInEntries_equiv_wireSlotBag ..).2
    simp only [A_new, List.flatMap_append, List.flatMap_eq_nil_iff.mpr hpipe_in_nil, List.append_nil]
    exact .rfl
  ihave Hin0 := hHin0 $$ Hin
  have hwin_eq : ectx'.inWiresOf A_new.id = ectx.inWiresOf A_pipe.id := by
    simp [A_new, ectx', dagSplitPending_ectx_removeInner, EdgeResCtx.inWiresOf]
  irevert Hwin; rw [hwin_eq]; iintro Hwin0
  have hpar_eq : A_new.parents = A_pipe.parents := rfl
  have hpar_id : A_new.id = A_pipe.id := rfl
  have hedge_res_eq : ectx'.edgeRes = ectx.edgeRes := rfl
  irevert Hpar; rw [hpar_eq, hpar_id, hedge_res_eq]; iintro Hpar0
  have hexIn_eq : edgesExtraIn edges A_new.id = edgesExtraIn edges A_pipe.id := rfl
  irevert HexIn; rw [hexIn_eq]; iintro HexIn0
  irevert Hwp; simp only [hpipe_id, beq_self_eq_true, ↓reduceIte, Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
  imod Hwand $$ %m_in %TermPost %(fun m_out => Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (pure (g m_out)) Ψ)
    Hh' Hpool Hin0 Hwin0 Hpar0 HexIn0 Hwp with
    ⟨%m_out, %hdom0, Hpool', Hout, Hwout, Hcons0, HexOut0, Hwp_pure⟩
  -- Split `Hwout` into kept inner wires + outerPipeOut + consumed `(ℓ_orig, r, slotTy)` wires
  have hwout_eq : ectx.outWiresOf t.pipeId =
      (ectx.innerOut t.pipeId).map (fun (o, r, τ) => (.loanInner o r, τ)) ++
      (ectx.outerPipeOut t.pipeId).map (fun (o, r, τ) => (.outerToPipe o r, τ)) := rfl
  irevert Hwout; rw [hwout_eq]; iintro Hwout
  icases (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_out).1 $$ Hwout with ⟨Hinner_out, Houter_out⟩
  let P_pred : (LLBC.Loan × RegionVar × SymTy) → Bool := fun p =>
    !(p.1 == ℓ_orig && t.R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome)
  have hsplit_inner :
      WireSlotBag env ctx bridge L γt slotRes U
        ((ectx.innerOut t.pipeId).map (fun (o, r, τ) => (.loanInner o r, τ))) m_out ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U
        (((ectx.innerOut t.pipeId).filter P_pred).map (fun (o, r, τ) => (.loanInner o r, τ))) m_out ∗
      WireSlotBag env ctx bridge L γt slotRes U
        (((ectx.innerOut t.pipeId).filter (fun p => !P_pred p)).map (fun (o, r, τ) => (.loanInner o r, τ))) m_out := by
    have hperm_part : (ectx.innerOut t.pipeId).Perm
        ((ectx.innerOut t.pipeId).filter P_pred ++ (ectx.innerOut t.pipeId).filter (fun p => !P_pred p)) := by
      induction (ectx.innerOut t.pipeId) with
      | nil => simp
      | cons x xs ih =>
        by_cases hx : P_pred x = true
        · simp only [List.filter_cons, hx, Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.cons_append]
          exact List.Perm.cons x ih
        · have hxf : P_pred x = false := Bool.eq_false_iff.mpr hx
          simp only [List.filter_cons, hxf, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
          exact (List.Perm.cons x ih).trans List.perm_middle.symm
    refine (dagSplitPending_wireSlotBag_perm env ctx bridge L γt slotRes
      (hperm_part.map (fun (o, r, τ) => (.loanInner o r, τ))) m_out).trans ?_
    rw [List.map_append]
    exact (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_out).1
  icases hsplit_inner $$ Hinner_out with ⟨Hkept_inner, Hcons_inner⟩
  have hcons_eq : (ectx.innerOut t.pipeId).filter (fun p => !P_pred p) =
      (ectx.innerOut t.pipeId).filter
        (fun p => p.1 == ℓ_orig && t.R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome) := by
    refine List.filter_congr fun p _ => by simp [P_pred]
  irevert Hcons_inner; rw [hcons_eq]; iintro Hcons_inner
  ihave Hwire_in := (dagSplitPending_wireSlotBag_perm env ctx bridge L γt slotRes hwire_perm m_out) $$ Hcons_inner
  ihave Hrel := hrelay m_out $$ HP' Hwire_in
  imod Hrel with Hpipe_out
  have hdom' : OutputKeyDom A_new (ectx'.outWiresOf t.pipeId) (ectx'.retiredWires t.pipeId) (g m_out) := by
    refine ⟨fun p c i hs => ?_, fun k hk hs => ?_⟩
    · have hpe : (g m_out) (.edge p c i) = m_out (.edge p c i) :=
        dagSplitPending_splitPendingPostMap_preserves_edge ctx ℓ_orig t.R_reg v_inner ty_in m_out p c i
      rw [hpe] at hs; exact hpipe_id ▸ hdom0.1 p c i hs
    · by_cases hmem_p : k ∈ (pipeEntries.flatMap absOutKeysOfEntry).map Prod.fst
      · simp only [A_new, absOutKeys, List.flatMap_append, List.map_append, List.mem_append]
        exact Or.inl (Or.inl (Or.inr hmem_p))
      · have hnot_r : ∀ r ∈ t.R_reg, (ty_in.giveBackSlotTy? [r]).isSome = true → k ≠ .loanInner ℓ_orig r := by
          intro r hr hgb heq
          have he : (g m_out) (.loanInner ℓ_orig r) = none :=
            dagSplitPending_splitPendingPostMap_erased_inner ctx ℓ_orig t.R_reg v_inner ty_in m_out hr hgb
          rw [heq, he] at hs; simp at hs
        rw [hpres_g_key m_out k hnot_r hmem_p] at hs
        have h0 := hdom0.2 k hk hs
        simp only [List.map_append, List.mem_append] at h0 ⊢
        rcases h0 with (ha | hw) | hr_mem
        · simp only [A_new, absOutKeys, List.flatMap_append, List.map_append, List.mem_append]
          exact Or.inl (Or.inl (Or.inl ha))
        · rw [hwout_eq, List.map_append, List.mem_append] at hw
          rw [EdgeResCtx.outWiresOf, List.map_append, List.mem_append]
          rcases hw with hi | ho
          · refine Or.inl (Or.inr (Or.inl ?_))
            simp only [ectx', dagSplitPending_ectx_removeInner, List.find?_cons,
              beq_self_eq_true, List.mem_map] at hi ⊢
            rcases hi with ⟨q, ⟨p, hp, hqm⟩, rfl⟩
            refine ⟨(.loanInner p.1 p.2.1, p.2.2),
              ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩, congrArg Prod.fst hqm⟩
            cases htrue : (p.1 == ℓ_orig && t.R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome)
            · rfl
            · simp only [Bool.and_eq_true, beq_iff_eq] at htrue
              have heq_in : q.1 = .loanInner ℓ_orig p.2.1 := by
                rw [← congrArg Prod.fst hqm, htrue.1.1]
              exact absurd heq_in (hnot_r p.2.1 (List.contains_iff_mem.mp htrue.1.2) htrue.2)
          · refine Or.inl (Or.inr (Or.inr ?_))
            simp only [ectx', dagSplitPending_ectx_removeInner, List.mem_map] at ho ⊢
            rcases ho with ⟨q, ⟨p, hp, hqm⟩, rfl⟩
            exact ⟨q, ⟨p, hp, hqm⟩, rfl⟩
        · exact Or.inr (by simpa [ectx', dagSplitPending_ectx_removeInner, hpipe_id] using hr_mem)
  -- Transport existing `Hout` (`A_pipe.entries`), kept inner wires, outer pipe wires, edges, and extraOut to `g m_out`
  have Hout_pres : InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A_pipe.entries fs ⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U (g m_out) A_pipe.entries fs := by
    refine (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A_pipe.entries fs hlen).1.trans ?_
    refine .trans ?_ (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes (g m_out) A_pipe.entries fs hlen).2
    refine (WireSlotBag_congr_map fun p hp => (hpres_g_key m_out p.1 (hnot_inner_abs p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
      (hdisj_out p.1 (List.mem_map.mpr ⟨p, List.mem_append_left _ hp, rfl⟩))).symm).1
  have Hkept_pres :
      WireSlotBag env ctx bridge L γt slotRes U
        (((ectx.innerOut t.pipeId).filter P_pred).map (fun (o, r, τ) => (.loanInner o r, τ))) m_out ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U
        (((ectx.innerOut t.pipeId).filter P_pred).map (fun (o, r, τ) => (.loanInner o r, τ))) (g m_out) := by
    refine (WireSlotBag_congr_map fun q hq => ?_).1
    simp only [List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    obtain ⟨_, hp_pred⟩ := List.mem_filter.mp hp
    have hnot_r : ∀ r ∈ t.R_reg, (ty_in.giveBackSlotTy? [r]).isSome = true →
        BackSlotKey.loanInner p.1 p.2.1 ≠ .loanInner ℓ_orig r := fun r hr hgb heq => by
      have heq_o : p.1 = ℓ_orig := by injection heq
      have heq_r : p.2.1 = r := by injection heq
      have hp_ne : !(p.1 == ℓ_orig && t.R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome) = true := hp_pred
      simp [heq_o, heq_r, hr, hgb] at hp_ne
    exact (hpres_g_key m_out _ hnot_r (hkept_not_mem p hp)).symm
  have Houter_pres :
      WireSlotBag env ctx bridge L γt slotRes U
        ((ectx.outerPipeOut t.pipeId).map (fun (o, r, τ) => (.outerToPipe o r, τ))) m_out ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U
        ((ectx.outerPipeOut t.pipeId).map (fun (o, r, τ) => (.outerToPipe o r, τ))) (g m_out) := by
    refine (WireSlotBag_congr_map fun q hq => ?_).1
    simp only [List.mem_map] at hq
    rcases hq with ⟨p, _, rfl⟩
    exact (dagSplitPending_splitPendingPostMap_preserves_outerToPipe ctx ℓ_orig t.R_reg v_inner ty_in m_out p.1 p.2.1).symm
  have Hcons_pres :
      ([∗list] cid ∈ ectx.consumers t.pipeId, ectx.edgeRes t.pipeId cid m_out) ⊢@{IProp GF}
      ([∗list] cid ∈ ectx'.consumers t.pipeId, ectx.edgeRes t.pipeId cid (g m_out)) := by
    simp only [ectx', dagSplitPending_ectx_removeInner]
    exact dagSplitPending_bigSepL_mono fun cid _ =>
      (EdgeResScoped.equiv_of_eq hsc_e (fun idx =>
        (dagSplitPending_splitPendingPostMap_preserves_edge ctx ℓ_orig t.R_reg v_inner ty_in m_out t.pipeId cid idx).symm)).1
  have HexOut_pres :
      ([∗list] p ∈ edgesExtraOut edges t.pipeId, p.2 m_out) ⊢@{IProp GF}
      ([∗list] p ∈ edgesExtraOut edges t.pipeId, p.2 (g m_out)) :=
    dagSplitPending_bigSepL_mono fun p hp => by
      simp only [edgesExtraOut, List.mem_map, List.mem_filter] at hp
      rcases hp with ⟨e, ⟨he, _⟩, rfl⟩
      exact (HandoffEdgeScoped.equiv_of_eq (hsc_h e he) (fun idx =>
        (dagSplitPending_splitPendingPostMap_preserves_edge ctx ℓ_orig t.R_reg v_inner ty_in m_out e.prodId e.consId idx).symm)).1
  irevert Hwp_pure; dsimp only; rw [Aeneas.ITree.wpWith_pure]; iintro Hfupd_ψ
  imod Hfupd_ψ with Hψ
  imodintro; iexists g m_out
  have hdom_new : OutputKeyDom
      { id := t.pipeId, regions := A_pipe.regions, parents := A_pipe.parents,
        entries := A_pipe.entries ++ pipeEntries, canEnd := A_pipe.canEnd }
      (ectx'.outWiresOf t.pipeId) (ectx'.retiredWires t.pipeId) (g m_out) := by
    dsimp only [A_new] at hdom'
    exact (congrArg (fun aid => OutputKeyDom
      { id := aid, regions := A_pipe.regions, parents := A_pipe.parents,
        entries := A_pipe.entries ++ pipeEntries, canEnd := A_pipe.canEnd }
      (ectx'.outWiresOf t.pipeId) (ectx'.retiredWires t.pipeId) (g m_out)) hpipe_id).mp hdom'
  isplitr; · ipureintro; exact hdom_new
  iframe Hpool' Hψ
  isplitl [Hout Hpipe_out]
  · ihave Hout1 := Hout_pres $$ Hout
    have happ := InterpAbsOutEntries_append env ctx bridge L Γ Γ_symB S γt slotRes (U := U) (g m_out)
      A_pipe.entries pipeEntries fs fs_t hlen
    iapply happ.2; iframe Hout1 Hpipe_out
  isplitl [Hkept_inner Houter_out]
  · have hwo_eq : ectx'.outWiresOf t.pipeId =
        ((ectx.innerOut t.pipeId).filter P_pred).map (fun (o, r, τ) => (.loanInner o r, τ)) ++
        (ectx.outerPipeOut t.pipeId).map (fun (o, r, τ) => (.outerToPipe o r, τ)) := by
      simp [ectx', dagSplitPending_ectx_removeInner, EdgeResCtx.outWiresOf, P_pred]
    rw [hwo_eq]
    iapply (WireSlotBag_append env ctx bridge L γt slotRes _ _ (g m_out)).2
    isplitl [Hkept_inner]; · iapply Hkept_pres; iexact Hkept_inner
    · iapply Houter_pres; iexact Houter_out
  isplitl [Hcons0]; · iapply Hcons_pres; iexact Hcons0
  · iapply HexOut_pres; iexact HexOut0

end DagSplitPendingCombinators

/-! ## Section 3: `InterpAbsDag_splitPendingMutBorrow` & `InterpAbsDag_splitPendingMutBorrowMulti` -/

section DagSplitPendingPublic

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem dagSplitPending_findAbs?_id {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (h : Ω.findAbs? aid = some A) : A.id = aid := by
  dsimp only [SymState.findAbs?] at h
  generalize Ω.abs = xs at h
  induction xs with
  | nil => simp at h
  | cons B Bs ih =>
    simp only [List.find?_cons] at h
    cases hb : B.id == aid
    · simp only [hb] at h; exact ih h
    · simp only [hb, Option.some.injEq] at h; subst h; exact beq_iff_eq.mp hb

private theorem dagSplitPending_findAbs?_mem {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (h : Ω.findAbs? aid = some A) : A ∈ Ω.abs := by
  dsimp only [SymState.findAbs?] at h
  generalize Ω.abs = xs at h
  induction xs with
  | nil => simp at h
  | cons B Bs ih =>
    simp only [List.find?_cons] at h
    cases hb : B.id == aid
    · simp only [hb] at h; exact List.mem_cons_of_mem B (ih h)
    · simp only [hb, Option.some.injEq] at h; subst h; exact List.mem_cons_self

private theorem dagSplitPending_absHole_read_replace
    {Ω₁ Ω₂ : SymState} {outerId : AbsId} {idx : Nat} {ℓ : LLBC.Loan} {ty_in : SymTy} {w : SymVal}
    (hread : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in))
    (hupd : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ w = some Ω₂) :
    ∃ (A_o : RegionAbs) (outerEs : List AbsProjEntry),
      Ω₁.findAbs? outerId = some A_o ∧
      A_o.entries[idx]? = some (.loanMut ℓ ty_in) ∧
      A_o.entries = A_o.entries.take idx ++ [.loanMut ℓ ty_in] ++ A_o.entries.drop (idx + 1) ∧
      (A_o.entries.take idx).length = idx ∧
      valToAbsEntries? w = some outerEs ∧
      Ω₂ = Ω₁.updateAbsEntries outerId (A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1)) := by
  dsimp only [SymLoanTarget.read?] at hread
  dsimp only [SymLoanTarget.replaceWithVal?] at hupd
  cases hf : Ω₁.findAbs? outerId with
  | none => rw [hf] at hread; cases hread
  | some A_o =>
    rw [hf] at hread hupd; dsimp only at hread hupd
    cases hget : A_o.entries[idx]? with
    | none => rw [hget] at hread; cases hread
    | some e =>
      rw [hget] at hread hupd; dsimp only at hread hupd
      cases e with
      | loanMut ℓ' ty' =>
        simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.bind_some, Option.some.injEq,
          SymVal.loanMut.injEq] at hread
        obtain ⟨rfl, rfl⟩ := hread
        simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.isSome_some, ↓reduceIte,
          Option.map_eq_some_iff] at hupd
        rcases hupd with ⟨outerEs, hve, hω⟩
        have hlt : idx < A_o.entries.length := Classical.byContradiction fun hnot => by
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hnot)] at hget; cases hget
        have hsplit : A_o.entries = A_o.entries.take idx ++ [AbsProjEntry.loanMut ℓ' ty'] ++ A_o.entries.drop (idx + 1) := by
          have h1 := List.take_append_drop idx A_o.entries
          have ⟨_, hget_eq⟩ := List.getElem_of_getElem? hget
          have h2 : A_o.entries.drop idx = AbsProjEntry.loanMut ℓ' ty' :: A_o.entries.drop (idx + 1) := by
            rw [List.drop_eq_getElem_cons hlt, hget_eq]
          rw [h2] at h1; simpa [List.append_assoc] using h1.symm
        exact ⟨A_o, outerEs, rfl, hget, hsplit, by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)], hve, hω.symm⟩
      | borrowMut _ _ => simp [AbsProjEntry.loanVal?, SymValCtx.extract?] at hread
      | loanShr _ _ => simp [AbsProjEntry.loanVal?, SymValCtx.extract?] at hread
      | borrowShr _ _ => simp [AbsProjEntry.loanVal?, SymValCtx.extract?] at hread
      | projLoans _ _ _ => simp [AbsProjEntry.loanVal?] at hread
      | projBorrows _ _ _ => simp [AbsProjEntry.loanVal?] at hread
      | symProj _ _ _ _ => simp [AbsProjEntry.loanVal?] at hread

omit [LLBCBaseGS GF] in
private theorem dagSplitPending_ectx_wf_updateAbsEntries {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {ectx : EdgeResCtx ctx GF} {aid : AbsId} {es' : List AbsProjEntry}
    (hwf : EdgeResCtxWF Ω ectx) :
    EdgeResCtxWF (Ω.updateAbsEntries aid es') ectx := by
  have hid_eq : ((Ω.updateAbsEntries aid es').abs.map RegionAbs.id) = Ω.abs.map RegionAbs.id := by
    simp only [SymState.updateAbsEntries, List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp_def]; split <;> rfl
  have hmem_to : ∀ P ∈ (Ω.updateAbsEntries aid es').abs, ∃ Q ∈ Ω.abs, Q.id = P.id ∧ Q.parents = P.parents := by
    intro P hP
    simp only [SymState.updateAbsEntries, List.mem_map] at hP
    rcases hP with ⟨Q, hQ, rfl⟩
    exact ⟨Q, hQ, by split <;> rfl, by split <;> rfl⟩
  have hmem_from : ∀ Q ∈ Ω.abs, ∃ P ∈ (Ω.updateAbsEntries aid es').abs, P.id = Q.id ∧ P.parents = Q.parents := by
    intro Q hQ
    refine ⟨if Q.id == aid then { Q with entries := es' } else Q,
      by simp only [SymState.updateAbsEntries, List.mem_map]; exact ⟨Q, hQ, rfl⟩,
      by split <;> rfl, by split <;> rfl⟩
  refine ⟨hid_eq ▸ hwf.1, hwf.2.1, fun P hP => ?_, fun P hP k hk => ?_, ?_, ?_,
    fun A hA B hB p₁ hp₁ p₂ hp₂ heq => ?_, fun bid hfb => ?_⟩
  · obtain ⟨Q, hQ, hid, _⟩ := hmem_to P hP
    have ⟨hnd, hiff⟩ := hwf.2.2.1 Q hQ
    rw [← hid]
    refine ⟨hnd, fun cid => (hiff cid).trans ⟨?_, ?_⟩⟩
    · rintro ⟨C₀, hC₀, hcid, hmem⟩
      obtain ⟨C, hC, hid_c, hpar_c⟩ := hmem_from C₀ hC₀
      exact ⟨C, hC, hid_c.trans hcid, hpar_c ▸ hmem⟩
    · rintro ⟨C, hC, hcid, hmem⟩
      obtain ⟨C₀, hC₀, hid_c, hpar_c⟩ := hmem_to C hC
      exact ⟨C₀, hC₀, hid_c.trans hcid, hpar_c ▸ hmem⟩
  · obtain ⟨Q, hQ, hid, _⟩ := hmem_to P hP
    obtain ⟨hk_t, hk_in, hk_out⟩ := hwf.2.2.2.1 Q hQ k (hid ▸ hk)
    refine ⟨hk_t, fun B hB => ?_, fun B hB => ?_⟩
    · obtain ⟨B₀, hB₀, hid_b, _⟩ := hmem_to B hB
      rw [← hid_b]; exact hk_in B₀ hB₀
    · obtain ⟨B₀, hB₀, hid_b, _⟩ := hmem_to B hB
      rw [← hid_b]; exact hk_out B₀ hB₀
  · rw [SymState.updateAbsEntries]
    have h1 : (Ω.abs.flatMap fun A => ectx.inWiresOf (if A.id == aid then { A with entries := es' } else A).id) =
        Ω.abs.flatMap fun A => ectx.inWiresOf A.id := by
      induction Ω.abs with
      | nil => rfl
      | cons A As ih =>
        simp only [List.flatMap_cons]
        have hA : (if A.id == aid then { A with entries := es' } else A).id = A.id := by split <;> rfl
        rw [hA, ih]
    rw [List.flatMap_map]
    exact (congrArg (fun l => (l.map Prod.fst).Nodup) h1).mpr hwf.2.2.2.2.1
  · rw [SymState.updateAbsEntries]
    have h1 : (Ω.abs.flatMap fun A => ectx.outWiresOf (if A.id == aid then { A with entries := es' } else A).id) =
        Ω.abs.flatMap fun A => ectx.outWiresOf A.id := by
      induction Ω.abs with
      | nil => rfl
      | cons A As ih =>
        simp only [List.flatMap_cons]
        have hA : (if A.id == aid then { A with entries := es' } else A).id = A.id := by split <;> rfl
        rw [hA, ih]
    rw [List.flatMap_map]
    exact (congrArg (fun l => (l.map Prod.fst).Nodup) h1).mpr hwf.2.2.2.2.2.1
  · obtain ⟨A₀, hA₀, hid_a, _⟩ := hmem_to A hA
    obtain ⟨B₀, hB₀, hid_b, _⟩ := hmem_to B hB
    exact hwf.2.2.2.2.2.2.1 A₀ hA₀ B₀ hB₀ p₁ (hid_a ▸ hp₁) p₂ (hid_b ▸ hp₂) heq
  · exact hwf.2.2.2.2.2.2.2 bid fun ⟨Q, hQ, hqid⟩ => by
      obtain ⟨P, hP, hpid, _⟩ := hmem_from Q hQ
      exact hfb ⟨P, hP, hpid.trans hqid⟩

omit [LLBCBaseGS GF] in
private theorem dagSplitPending_ectx_wf_removeInner {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {ectx : EdgeResCtx ctx GF} (ℓ_orig : LLBC.Loan) (ts : List SplitPendingTarget)
    (ty_in? : Option SymTy := none)
    (hwf : EdgeResCtxWF Ω ectx) :
    EdgeResCtxWF Ω (dagSplitPending_ectx_removeInner ectx ℓ_orig ts ty_in?) := by
  let ectx' := dagSplitPending_ectx_removeInner ectx ℓ_orig ts ty_in?
  have hout_sub : ∀ aid, (ectx'.outWiresOf aid).Sublist (ectx.outWiresOf aid) := fun aid => by
    simp only [ectx', dagSplitPending_ectx_removeInner, EdgeResCtx.outWiresOf]
    refine List.Sublist.append ?_ (.refl _)
    split
    · exact List.Sublist.map _ List.filter_sublist
    · exact .refl _
  have hflat_sub : (Ω.abs.flatMap fun A => ectx'.outWiresOf A.id).Sublist
      (Ω.abs.flatMap fun A => ectx.outWiresOf A.id) := by
    induction Ω.abs with
    | nil => simp
    | cons A As ih =>
      simp only [List.flatMap_cons]
      exact (hout_sub A.id).append ih
  refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, fun P hP k hk => ?_, hwf.2.2.2.2.1, ?_, ?_, ?_⟩
  · obtain ⟨hk_t, hk_in, hk_out⟩ := hwf.2.2.2.1 P hP k hk
    exact ⟨hk_t, hk_in, fun B hB p hp => hk_out B hB p ((hout_sub B.id).subset hp)⟩
  · exact hwf.2.2.2.2.2.1.sublist (hflat_sub.map Prod.fst)
  · intro A hA B hB p₁ hp₁ p₂ hp₂ heq
    exact hwf.2.2.2.2.2.2.1 A hA B hB p₁ hp₁ p₂ ((hout_sub B.id).subset hp₂) heq
  · intro bid hfb
    obtain ⟨hc, hii, hio, hoi, hoo, hret⟩ := hwf.2.2.2.2.2.2.2 bid hfb
    refine ⟨hc, hii, ?_, hoi, hoo, hret⟩
    dsimp only [ectx', dagSplitPending_ectx_removeInner]; split
    · simp [hio]
    · exact hio

omit [LLBCBaseGS GF] in
private theorem dagSplitPending_ectx_usedOrigins_removeInner {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {ectx : EdgeResCtx ctx GF} {used : List LLBC.Loan}
    (ℓ_orig : LLBC.Loan) (ts : List SplitPendingTarget)
    (ty_in? : Option SymTy := none)
    (hwire : ∀ A ∈ Ω.abs, ∀ o r τ,
      (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id →
      o ∈ used) :
    ∀ A ∈ Ω.abs, ∀ o r τ,
      (o, r, τ) ∈ (dagSplitPending_ectx_removeInner ectx ℓ_orig ts ty_in?).innerIn A.id ++
        (dagSplitPending_ectx_removeInner ectx ℓ_orig ts ty_in?).innerOut A.id ++
        (dagSplitPending_ectx_removeInner ectx ℓ_orig ts ty_in?).outerPipeIn A.id ++
        (dagSplitPending_ectx_removeInner ectx ℓ_orig ts ty_in?).outerPipeOut A.id →
      o ∈ used := by
  intro A hA o r τ hm
  apply hwire A hA o r τ
  simp only [dagSplitPending_ectx_removeInner, List.mem_append] at hm ⊢
  rcases hm with ((h1 | h2) | h3) | h4
  · exact Or.inl (Or.inl (Or.inl h1))
  · refine Or.inl (Or.inl (Or.inr ?_))
    split at h2
    · exact (List.mem_filter.mp h2).1
    · exact h2
  · exact Or.inl (Or.inr h3)
  · exact Or.inr h4

private theorem dagSplitPending_absIdFresh_updateAbsEntries {Ω : SymState} {aid : AbsId}
    {es' : List AbsProjEntry} (bid : AbsId) :
    (Ω.updateAbsEntries aid es').AbsIdFresh bid ↔ Ω.AbsIdFresh bid := by
  constructor <;> intro hf ⟨A, hA, hid⟩ <;> apply hf
  · refine ⟨if A.id == aid then { A with entries := es' } else A,
      by simp [SymState.updateAbsEntries]; exact ⟨A, hA, rfl⟩,
      by split <;> exact hid⟩
  · simp only [SymState.updateAbsEntries, List.mem_map] at hA
    rcases hA with ⟨B, hB, rfl⟩
    exact ⟨B, hB, by split at hid <;> exact hid⟩

private theorem dagSplitPending_projCoherent_mono_subset {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hsub : ∀ A₁ ∈ Ω₁.abs, ∀ e ∈ A₁.entries, ∃ A₂ ∈ Ω₂.abs, e ∈ A₂.entries)
    (hcoh : ProjSlotTyCoherent Ω₂) :
    ProjSlotTyCoherent Ω₁ := by
  have hmem : ∀ σ r τ, SymStateProjTyAt Ω₁ σ r τ → SymStateProjTyAt Ω₂ σ r τ := by
    intro σ r τ hp
    rcases hp with ⟨A, hA, e, he, hm⟩ | ⟨hb, hreg⟩
    · obtain ⟨A₂, hA₂, he₂⟩ := hsub A hA e he
      exact Or.inl ⟨A₂, hA₂, e, he₂, hm⟩
    · refine Or.inr ⟨?_, hreg⟩
      rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hs⟩
      · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
      · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
      · obtain ⟨A₂, hA₂, he₂⟩ := hsub A hA e he
        exact Or.inr (Or.inr ⟨A₂, hA₂, e, he₂, hs⟩)
  intro σ r τ₁ τ₂ h1 h2 heq
  exact hcoh σ r τ₁ τ₂ (hmem σ r τ₁ h1) (hmem σ r τ₂ h2) heq

private theorem dagSplitPending_mutLoanCoherent_mono_subset
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons)
    (hsub : ∀ A₁ ∈ Ω₁.abs, ∀ e ∈ A₁.entries, ∃ A₂ ∈ Ω₂.abs, e ∈ A₂.entries)
    (hmut : MutLoanSlotTyCoherent env L U Ω₂) :
    MutLoanSlotTyCoherent env L U Ω₁ := by
  have hhas : ∀ ℓ ty, hasLoanMutAt Ω₁ ℓ ty → hasLoanMutAt Ω₂ ℓ ty := fun ℓ ty hl => by
    rcases hl with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub_e⟩
    · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
    · obtain ⟨A₂, hA₂, he₂⟩ := hsub A hA e he
      exact Or.inr (Or.inr ⟨A₂, hA₂, e, he₂, hsub_e⟩)
  intro A₁ hA₁ e₁ he₁ ℓ v he hv
  obtain ⟨A₁', hA₁', he₁'⟩ := hsub A₁ hA₁ e₁ he₁
  obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut A₁' hA₁' e₁ he₁' ℓ v he hv
  refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty (hhas ℓ ty hty)⟩
  unfold loanMutEraseTyCompat at hcomp ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
  refine ⟨⟨?_, ?_⟩, fun A₂ hA₂ e₂ he₂ => ?_⟩
  · simpa only [hloc] using hcomp.1.1
  · simpa only [hanon] using hcomp.1.2
  · obtain ⟨A₂', hA₂', he₂'⟩ := hsub A₂ hA₂ e₂ he₂
    exact hcomp.2 A₂' hA₂' e₂ he₂'

private theorem dagSplitPending_allLoans_mono_subset {Ω₁ Ω₂ : SymState}
    (hloc : Ω₁.locals = Ω₂.locals) (hanon : Ω₁.anons = Ω₂.anons) (hstat : Ω₁.staticLoans = Ω₂.staticLoans)
    (hsub : ∀ A₁ ∈ Ω₁.abs, ∀ e ∈ A₁.entries, ∃ A₂ ∈ Ω₂.abs, e ∈ A₂.entries) :
    ∀ ℓ ∈ Ω₁.allLoans, ℓ ∈ Ω₂.allLoans := by
  intro ℓ hℓ
  rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
  rcases hℓ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hst | ⟨A, hA, hAc⟩
  · exact Or.inl ⟨x, v, by simpa [SymState.getLocal?, hloc] using hx, hv⟩
  · exact Or.inr (Or.inl ⟨u, v, by simpa [SymState.getAnon?, hanon] using hu, hv⟩)
  · exact Or.inr (Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hstat] using hst)))
  · rw [RegionAbs.containsLoan, List.any_eq_true] at hAc
    obtain ⟨e, he, hec⟩ := hAc
    obtain ⟨A₂, hA₂, he₂⟩ := hsub A hA e he
    exact Or.inr (Or.inr (Or.inr ⟨A₂, hA₂, List.any_eq_true.mpr ⟨e, he₂, hec⟩⟩))

omit [LLBCBaseGS GF] in
private theorem dagSplitPending_edges_wf_updateAbsEntries {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {edges : List (HandoffEdge ctx GF)} {aid : AbsId} {es' : List AbsProjEntry}
    (hwf : HandoffEdgesWF Ω edges) :
    HandoffEdgesWF (Ω.updateAbsEntries aid es') edges := by
  intro e he
  obtain ⟨hs, ⟨P, hP, hp⟩, ⟨C, hC, hc, hmem⟩⟩ := hwf e he
  refine ⟨hs, ⟨if P.id == aid then { P with entries := es' } else P,
    List.mem_map.mpr ⟨P, hP, rfl⟩, by split <;> exact hp⟩,
    ⟨if C.id == aid then { C with entries := es' } else C,
    List.mem_map.mpr ⟨C, hC, rfl⟩, by split <;> exact hc, by split <;> exact hmem⟩⟩

private theorem dagSplitPending_updateAbsEntries_find_ne {Ω : SymState} {aid bid : AbsId}
    {es' : List AbsProjEntry} (hne : bid ≠ aid) :
    (Ω.updateAbsEntries aid es').findAbs? bid = Ω.findAbs? bid := by
  dsimp only [SymState.findAbs?, SymState.updateAbsEntries]
  induction Ω.abs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons, List.find?_cons]
    have hBeq : (if B.id == aid then { B with entries := es' } else B).id = B.id := by split <;> rfl
    rw [hBeq]
    cases hb : B.id == bid
    · simp only at ih ⊢; exact ih
    · have hna : (B.id == aid) = false := beq_false_of_ne (fun h => hne ((beq_iff_eq.mp hb).symm.trans h))
      simp [hna]

private theorem dagSplitPending_updateAbsEntries_unique {Ω : SymState} {aid bid : AbsId}
    {es' : List AbsProjEntry} (huniq : Ω.UniqueAbsAt bid) :
    (Ω.updateAbsEntries aid es').UniqueAbsAt bid := by
  simp only [SymState.UniqueAbsAt, SymState.updateAbsEntries, List.countP_map, Function.comp_def] at huniq ⊢
  have hfn : (fun x : RegionAbs => (if x.id == aid then { x with entries := es' } else x).id == bid) =
      (fun x : RegionAbs => x.id == bid) := by
    funext x; split <;> rfl
  rwa [hfn]

private theorem dagSplitPending_updateAbsEntries_perm_aux (xs : List RegionAbs) (aid : AbsId) (A : RegionAbs)
    (es' : List AbsProjEntry)
    (hfind : xs.find? (fun B => B.id == aid) = some A)
    (huniq : xs.countP (fun B => B.id == aid) ≤ 1) :
    (xs.map fun B => if B.id == aid then { B with entries := es' } else B).Perm
      ({ A with entries := es' } :: xs.filter (fun B => B.id != aid)) := by
  induction xs with
  | nil => simp at hfind
  | cons B Bs ih =>
    simp only [List.find?_cons] at hfind
    simp only [List.map_cons, List.filter_cons, List.countP_cons] at huniq ⊢
    cases h : B.id == aid
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hfind huniq ⊢
      have hne : (B.id != aid) = true := by simp [bne_iff_ne] at h ⊢; exact h
      simp only [hne, ↓reduceIte]
      exact (List.Perm.cons B (ih hfind huniq)).trans (List.Perm.swap _ B _)
    · rw [h] at hfind
      simp only [Option.some.injEq] at hfind
      subst hfind
      simp only [h, ↓reduceIte] at huniq
      have hne : (B.id != aid) = false := by simp [bne, h]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hzero : Bs.countP (fun C => C.id == aid) = 0 := by omega
      have hC_ne : ∀ C ∈ Bs, (C.id == aid) = false := fun C hC => by
        cases hc : C.id == aid
        · rfl
        · exfalso; have hpos := (List.countP_pos_iff (p := fun C => C.id == aid)).mpr ⟨C, hC, hc⟩; omega
      have hmap : Bs.map (fun C => if C.id == aid then { C with entries := es' } else C) = Bs := by
        have h1 : Bs.map (fun C => if C.id == aid then { C with entries := es' } else C) = Bs.map id :=
          List.map_congr_left fun C hC => by simp [hC_ne C hC]
        rwa [List.map_id] at h1
      have hfilt : Bs.filter (fun C => C.id != aid) = Bs := by
        apply List.filter_eq_self.mpr; intro C hC
        simp [bne, hC_ne C hC]
      rw [hmap, hfilt]

private theorem dagSplitPending_updateAbsEntries_perm {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    {es' : List AbsProjEntry} (hfind : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    (Ω.updateAbsEntries aid es').abs.Perm ({ A with entries := es' } :: (Ω.removeAbs aid).abs) :=
  dagSplitPending_updateAbsEntries_perm_aux Ω.abs aid A es' hfind huniq

omit [LLBCBaseGS GF] in
private theorem dagSplitPending_ectx_removeInner_cons_eq {ctx : PolyTyCtx Eff krate fd}
    (ectx : EdgeResCtx ctx GF) (ℓ_orig : LLBC.Loan) (t : SplitPendingTarget) (ts : List SplitPendingTarget)
    (ty_in? : Option SymTy := none)
    (hnd : t.pipeId ∉ ts.map SplitPendingTarget.pipeId) :
    dagSplitPending_ectx_removeInner (dagSplitPending_ectx_removeInner ectx ℓ_orig [t] ty_in?) ℓ_orig ts ty_in? =
      dagSplitPending_ectx_removeInner ectx ℓ_orig (t :: ts) ty_in? := by
  cases ectx
  simp only [dagSplitPending_ectx_removeInner]
  congr 1
  funext aid
  by_cases heq : t.pipeId == aid
  · have htid : t.pipeId = aid := beq_iff_eq.mp heq
    have hnot : ts.find? (fun t' => t'.pipeId == aid) = none :=
      List.find?_eq_none.mpr fun t' ht' hb => hnd (List.mem_map.mpr ⟨t', ht', (beq_iff_eq.mp hb).trans htid.symm⟩)
    simp [heq, hnot]
  · simp [heq]

omit [LLBCBaseGS GF] in
private theorem dagSplitPending_ectx_removeInner_outWiresOf_head {ctx : PolyTyCtx Eff krate fd}
    (ectx : EdgeResCtx ctx GF) (ℓ_orig : LLBC.Loan)
    (t : SplitPendingTarget) (ts : List SplitPendingTarget)
    (ty_in? : Option SymTy := none) :
    (dagSplitPending_ectx_removeInner ectx ℓ_orig [t] ty_in?).outWiresOf t.pipeId =
      (dagSplitPending_ectx_removeInner ectx ℓ_orig (t :: ts) ty_in?).outWiresOf t.pipeId := by
  simp [dagSplitPending_ectx_removeInner, EdgeResCtx.outWiresOf, List.find?_cons]

private def dagSplitPending_foldState (isDag : Bool) (Ω₀ : SymState) (targets : List SplitPendingTarget)
    (v_inner : SymVal) (ty_in : SymTy) : SymState :=
  targets.foldl (fun ΩAcc t =>
    let pipeEs := if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2 else (splitPendingByTy t.R_reg v_inner ty_in).2
    match ΩAcc.findAbs? t.pipeId with
    | some A => ΩAcc.updateAbsEntries t.pipeId (A.entries ++ pipeEs)
    | none => ΩAcc) Ω₀

private theorem dagSplitPending_foldState_fields (isDag : Bool) (v_inner : SymVal) (ty_in : SymTy) :
    ∀ (ts : List SplitPendingTarget) (Ω₀ : SymState),
      (dagSplitPending_foldState isDag Ω₀ ts v_inner ty_in).locals = Ω₀.locals ∧
      (dagSplitPending_foldState isDag Ω₀ ts v_inner ty_in).anons = Ω₀.anons ∧
      (dagSplitPending_foldState isDag Ω₀ ts v_inner ty_in).staticLoans = Ω₀.staticLoans
  | [], _ => ⟨rfl, rfl, rfl⟩
  | t :: ts, Ω₀ => by
    dsimp only [dagSplitPending_foldState]
    rw [List.foldl_cons]
    cases hf : Ω₀.findAbs? t.pipeId with
    | none => exact dagSplitPending_foldState_fields isDag v_inner ty_in ts Ω₀
    | some A => exact dagSplitPending_foldState_fields isDag v_inner ty_in ts _

private theorem dagSplitPending_abs_unique_eq {Ω : SymState} {aid : AbsId} {A B : RegionAbs}
    (hfind : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hB : B ∈ Ω.abs) (hBid : B.id = aid) : B = A := by
  have hmemA := dagSplitPending_findAbs?_mem hfind
  have hidA := dagSplitPending_findAbs?_id hfind
  have haux : ∀ (xs : List RegionAbs),
      xs.countP (fun x => x.id == aid) ≤ 1 → B ∈ xs → A ∈ xs → B = A := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons C Cs ih =>
      intro huc h1 h2
      simp only [List.mem_cons] at h1 h2
      simp only [List.countP_cons] at huc
      rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
      · rfl
      · exfalso; rw [beq_iff_eq.mpr hBid] at huc; simp only [↓reduceIte] at huc
        have hpos := (List.countP_pos_iff (p := fun x => x.id == aid)).mpr ⟨A, h2, beq_iff_eq.mpr hidA⟩
        omega
      · exfalso; rw [beq_iff_eq.mpr hidA] at huc; simp only [↓reduceIte] at huc
        have hpos := (List.countP_pos_iff (p := fun x => x.id == aid)).mpr ⟨B, h1, beq_iff_eq.mpr hBid⟩
        omega
      · exact ih (by omega) h1 h2
  exact haux Ω.abs huniq hB hmemA

private theorem dagSplitPending_foldState_entry_subset (isDag : Bool) (v_inner : SymVal) (ty_in : SymTy) :
    ∀ (ts : List SplitPendingTarget) (Ω₀ : SymState),
      (ts.map SplitPendingTarget.pipeId).Nodup →
      (∀ t ∈ ts, ∃ A, Ω₀.findAbs? t.pipeId = some A ∧ Ω₀.UniqueAbsAt t.pipeId) →
      ∀ A₁ ∈ Ω₀.abs, ∀ e ∈ A₁.entries,
        ∃ A₂ ∈ (dagSplitPending_foldState isDag Ω₀ ts v_inner ty_in).abs, e ∈ A₂.entries
  | [], Ω₀, _, _, A₁, hA₁, e, he => ⟨A₁, hA₁, he⟩
  | t :: ts, Ω₀, hnd, hall, A₁, hA₁, e, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨A₀, hf₀, hu₀⟩ := hall t (.head _)
    let pipeEs := if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2 else (splitPendingByTy t.R_reg v_inner ty_in).2
    let Ω₁ := Ω₀.updateAbsEntries t.pipeId (A₀.entries ++ pipeEs)
    have hstep : dagSplitPending_foldState isDag Ω₀ (t :: ts) v_inner ty_in =
        dagSplitPending_foldState isDag Ω₁ ts v_inner ty_in := by
      simp [dagSplitPending_foldState, hf₀, Ω₁, pipeEs]
    rw [hstep]
    have hall₁ : ∀ t' ∈ ts, ∃ A', Ω₁.findAbs? t'.pipeId = some A' ∧ Ω₁.UniqueAbsAt t'.pipeId := by
      intro t' ht'
      have hne : t'.pipeId ≠ t.pipeId := fun heq => hnd.1 (List.mem_map.mpr ⟨t', ht', heq⟩)
      obtain ⟨A', hfa, hua⟩ := hall t' (.tail _ ht')
      exact ⟨A', (dagSplitPending_updateAbsEntries_find_ne hne).trans hfa, dagSplitPending_updateAbsEntries_unique hua⟩
    let A₁' : RegionAbs := if A₁.id == t.pipeId then { A₁ with entries := A₀.entries ++ pipeEs } else A₁
    have hA₁' : A₁' ∈ Ω₁.abs := by
      simp only [Ω₁, SymState.updateAbsEntries, List.mem_map]; exact ⟨A₁, hA₁, rfl⟩
    have he₁' : e ∈ A₁'.entries := by
      dsimp only [A₁']
      split
      · rename_i heq
        have hBA := dagSplitPending_abs_unique_eq hf₀ hu₀ hA₁ (beq_iff_eq.mp heq)
        subst hBA; exact List.mem_append_left _ he
      · exact he
    exact dagSplitPending_foldState_entry_subset isDag v_inner ty_in ts Ω₁ hnd.2 hall₁ A₁' hA₁' e he₁'

private theorem dagSplitPending_fs_split_at_idx {α : Type} (xs : List α) (idx : Nat) (hlt : idx < xs.length) :
    xs = xs.take idx ++ [xs[idx]] ++ xs.drop (idx + 1) ∧
    (xs.take idx).length = idx ∧
    (xs.drop (idx + 1)).length = xs.length - (idx + 1) := by
  have h1 := List.take_append_drop idx xs
  have h2 : xs.drop idx = xs[idx] :: xs.drop (idx + 1) := List.drop_eq_getElem_cons hlt
  rw [h2] at h1
  refine ⟨by rw [List.append_assoc]; exact h1.symm,
    by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)],
    by simp [List.length_drop]⟩

private theorem dagSplitPending_foldState_eq_updateAbsListMultiSplit_aux
    (v_inner : SymVal) (ty_in : SymTy) :
    ∀ (ts : List SplitPendingTarget) (Ω₀ : SymState),
      (ts.map SplitPendingTarget.pipeId).Nodup →
      (∀ t ∈ ts, ∃ A, Ω₀.findAbs? t.pipeId = some A ∧ Ω₀.UniqueAbsAt t.pipeId) →
      (dagSplitPending_foldState true Ω₀ ts v_inner ty_in).abs =
        (updateAbsListMultiSplit Ω₀ ts v_inner ty_in).abs ∧
      (dagSplitPending_foldState true Ω₀ ts v_inner ty_in).locals = Ω₀.locals ∧
      (dagSplitPending_foldState true Ω₀ ts v_inner ty_in).anons = Ω₀.anons ∧
      (dagSplitPending_foldState true Ω₀ ts v_inner ty_in).staticLoans = Ω₀.staticLoans
  | [], Ω₀, _, _ => ⟨by simp [dagSplitPending_foldState, updateAbsListMultiSplit], rfl, rfl, rfl⟩
  | t :: ts, Ω₀, hnd, hall => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨A₀, hfind₀, huniq₀⟩ := hall t (.head _)
    let pipeEs := (splitPendingByTyDag t.R_reg v_inner ty_in).2
    let Ω₁ := Ω₀.updateAbsEntries t.pipeId (A₀.entries ++ pipeEs)
    have hall₁ : ∀ t' ∈ ts, ∃ A', Ω₁.findAbs? t'.pipeId = some A' ∧ Ω₁.UniqueAbsAt t'.pipeId := by
      intro t' ht'
      have hne : t'.pipeId ≠ t.pipeId := fun heq => hnd.1 (List.mem_map.mpr ⟨t', ht', heq⟩)
      obtain ⟨A', hfa, hua⟩ := hall t' (.tail _ ht')
      exact ⟨A', (dagSplitPending_updateAbsEntries_find_ne hne).trans hfa, dagSplitPending_updateAbsEntries_unique hua⟩
    have ih := dagSplitPending_foldState_eq_updateAbsListMultiSplit_aux v_inner ty_in ts Ω₁ hnd.2 hall₁
    have hstep_fold : dagSplitPending_foldState true Ω₀ (t :: ts) v_inner ty_in =
        dagSplitPending_foldState true Ω₁ ts v_inner ty_in := by
      simp [dagSplitPending_foldState, hfind₀, Ω₁, pipeEs]
    rw [hstep_fold]
    refine ⟨ih.1.trans ?_, ih.2.1, ih.2.2.1, ih.2.2.2⟩
    simp only [updateAbsListMultiSplit, Ω₁, SymState.updateAbsEntries, List.map_map]
    refine List.map_congr_left fun B hB => ?_
    dsimp only [Function.comp_def]
    by_cases hBt : B.id = t.pipeId
    · have hBeq : (B.id == t.pipeId) = true := beq_iff_eq.mpr hBt
      have hnot_ts : ts.find? (fun t' => t'.pipeId == B.id) = none := by
        refine List.find?_eq_none.mpr fun t' ht' heq => ?_
        exact hnd.1 (List.mem_map.mpr ⟨t', ht', (beq_iff_eq.mp heq).trans hBt⟩)
      have hBA : B = A₀ := by
        have hmemA := dagSplitPending_findAbs?_mem hfind₀
        have hidA := dagSplitPending_findAbs?_id hfind₀
        have haux_eq : ∀ (xs : List RegionAbs),
            xs.countP (fun x => x.id == t.pipeId) ≤ 1 →
            B ∈ xs → A₀ ∈ xs → B = A₀ := by
          intro xs; induction xs with
          | nil => intro _ h1; cases h1
          | cons C Cs ihC =>
            intro huc hB' hA'
            simp only [List.mem_cons] at hB' hA'
            simp only [List.countP_cons] at huc
            rcases hB' with rfl | hB' <;> rcases hA' with rfl | hA'
            · rfl
            · exfalso; rw [hBeq] at huc; simp only [↓reduceIte] at huc
              have hpos := (List.countP_pos_iff (p := fun x => x.id == t.pipeId)).mpr ⟨A₀, hA', beq_iff_eq.mpr hidA⟩
              omega
            · exfalso; rw [beq_iff_eq.mpr hidA] at huc; simp only [↓reduceIte] at huc
              have hpos := (List.countP_pos_iff (p := fun x => x.id == t.pipeId)).mpr ⟨B, hB', hBeq⟩
              omega
            · exact ihC (by omega) hB' hA'
        exact haux_eq Ω₀.abs huniq₀ hB hmemA
      subst hBA
      have hBeq' : (t.pipeId == B.id) = true := beq_iff_eq.mpr hBt.symm
      simp [hBeq, hBeq', hnot_ts, pipeEs]
    · have hBne : (B.id == t.pipeId) = false := beq_false_of_ne hBt
      have hBne' : (t.pipeId == B.id) = false := beq_false_of_ne (Ne.symm hBt)
      simp only [hBne, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hBne']

private theorem dagSplitPending_foldState_eq_updateAbsListMultiSplit
    (Ω₀ : SymState) (targets : List SplitPendingTarget) (v_inner : SymVal) (ty_in : SymTy)
    (hnd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (hall : ∀ t ∈ targets, ∃ A, Ω₀.findAbs? t.pipeId = some A ∧ Ω₀.UniqueAbsAt t.pipeId) :
    dagSplitPending_foldState true Ω₀ targets v_inner ty_in =
      updateAbsListMultiSplit Ω₀ targets v_inner ty_in := by
  have h := dagSplitPending_foldState_eq_updateAbsListMultiSplit_aux v_inner ty_in targets Ω₀ hnd hall
  exact SymState.ext h.2.1 h.2.2.1 h.2.2.2 h.1

/-- Unified `targets.foldl` induction over `InterpAbsDag` applying `splitPendingPostMap`
    (`isDag = false` for `splitPendingMutBorrow`, `isDag = true` for `splitPendingMutBorrowMulti`),
    with exact `F_abs'` fraction list alignment (`[P2-2]`). -/
private theorem dagSplitPending_fold_targets
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {edges : List (HandoffEdge ctx GF)}
    (isDag : Bool) (ℓ_orig : LLBC.Loan) (v_inner : SymVal) (ty_in : SymTy)
    (hnp : dagSplitPending_noPatternSplit v_inner ty_in = true) :
    ∀ (ts : List SplitPendingTarget) (Ω₀ : SymState) (env₀ : SymExecEnv ctx)
      (ectx₀ : EdgeResCtx ctx GF) (F₀ F_fin : AbsId → List AbsEntryFrac)
      (fs_t_of : SplitPendingTarget → List AbsEntryFrac)
      (P_target : SplitPendingTarget → IProp GF),
      let pipeEntriesOf : SplitPendingTarget → List AbsProjEntry := fun t =>
        if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
        else (splitPendingByTy t.R_reg v_inner ty_in).2
      (ts.map SplitPendingTarget.pipeId).Nodup →
      (∀ t ∈ ts, isDag = false → splitPendingArgOK t.R_reg v_inner ty_in = true) →
      (∀ t ∈ ts, ∃ A_p, Ω₀.findAbs? t.pipeId = some A_p ∧ Ω₀.UniqueAbsAt t.pipeId) →
      (∀ t ∈ ts, (pipeEntriesOf t).length = (fs_t_of t).length) →
      (∀ t ∈ ts, F_fin t.pipeId = F₀ t.pipeId ++ fs_t_of t) →
      (∀ bid, (∀ t ∈ ts, bid ≠ t.pipeId) → F_fin bid = F₀ bid) →
      (∀ t ∈ ts, (((ectx₀.innerOut t.pipeId).filter
        (fun p => p.1 == ℓ_orig && t.R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome)).map
        (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).Perm
        (dagSplitPending_wireKeys ℓ_orig t.R_reg ty_in)) →
      (∀ t ∈ ts, ∀ A_p, Ω₀.findAbs? t.pipeId = some A_p →
        ∀ k ∈ (absOutKeys A_p ++ (dagSplitPending_ectx_removeInner ectx₀ ℓ_orig ts (some ty_in)).outWiresOf t.pipeId).map Prod.fst,
          k ∉ ((pipeEntriesOf t).flatMap absOutKeysOfEntry).map Prod.fst) →
      ProjSlotTyCoherent (dagSplitPending_foldState isDag Ω₀ ts v_inner ty_in) →
      MutLoanSlotTyCoherent env L U (dagSplitPending_foldState isDag Ω₀ ts v_inner ty_in) →
      SlotResEraseCoherent ctx slotRes L U (· ∈ (dagSplitPending_foldState isDag Ω₀ ts v_inner ty_in).allLoans) →
      (∀ ℓ' ∈ (dagSplitPending_foldState isDag Ω₀ ts v_inner ty_in).allLoans,
        env₀.innerOrigin ℓ' ∈ env₀.usedOrigins) →
      (∀ t ∈ ts, ∀ m_out : SlotValMap ctx, P_target t -∗
        WireSlotBag env ctx bridge L γt slotRes U (dagSplitPending_wireKeys ℓ_orig t.R_reg ty_in) m_out -∗
        |={⊤}=> InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U
          (splitPendingPostMap ctx ℓ_orig t.R_reg v_inner ty_in m_out)
          (pipeEntriesOf t) (fs_t_of t)) →
      ([∗list] t ∈ ts, P_target t) -∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx₀ edges F₀ Ω₀ env₀ -∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U
        (dagSplitPending_ectx_removeInner ectx₀ ℓ_orig ts (some ty_in)) edges F_fin
        (dagSplitPending_foldState isDag Ω₀ ts v_inner ty_in)
        (ts.foldl (fun envAcc t =>
          envAcc.postMapBack t.pipeId (splitPendingPostMap ctx ℓ_orig t.R_reg v_inner ty_in)) env₀)
  | [], Ω₀, env₀, ectx₀, F₀, F_fin, _, _, _, _, _, _, _, hFother, _, _, _, _, _, _, _ => by
    iintro _ Hdag
    have hFeq : F_fin = F₀ := funext fun bid => hFother bid (fun _ h => by cases h)
    have hEeq : dagSplitPending_ectx_removeInner ectx₀ ℓ_orig [] (some ty_in) = ectx₀ := by
      cases ectx₀; simp [dagSplitPending_ectx_removeInner]
    rw [hFeq, hEeq]
    simp only [dagSplitPending_foldState, List.foldl_nil]
    iexact Hdag
  | t :: ts, Ω₀, env₀, ectx₀, F₀, F_fin, fs_t_of, P_target,
      hnd, hflat_all, hall, hlen_ts, hFpipe, hFother,
      hwire_p, hdisj_o, hcoh_fin, hmut_fin, hsr_fin, hloans_fin, hrelay => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨A_p, hfind_p, huniq_p⟩ := hall t (.head _)
    let pipeEs := if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
                  else (splitPendingByTy t.R_reg v_inner ty_in).2
    let Ω₁ := Ω₀.updateAbsEntries t.pipeId (A_p.entries ++ pipeEs)
    let env₁ := env₀.postMapBack t.pipeId (splitPendingPostMap ctx ℓ_orig t.R_reg v_inner ty_in)
    let ectx₁ := dagSplitPending_ectx_removeInner ectx₀ ℓ_orig [t] (some ty_in)
    let F₁ : AbsId → List AbsEntryFrac := fun bid => if bid == t.pipeId then F_fin t.pipeId else F₀ bid
    have hpipe_in_nil : ∀ e ∈ pipeEs, absInKeysOfEntry e = [] := by
      simp only [pipeEs]
      cases isDag
      · exact dagSplitPending_byTy_pipeEntries_absInKeys_nil t.R_reg v_inner ty_in
      · exact dagSplitPending_byTyDag_pipeEntries_absInKeys_nil t.R_reg v_inner ty_in
    have hpipe_eq : pipeEs = if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
        else (splitPendingByTy t.R_reg v_inner ty_in).2 := rfl
    have hid_p : A_p.id = t.pipeId := dagSplitPending_findAbs?_id hfind_p
    have hF_p_eq : F₁ t.pipeId = F₀ t.pipeId ++ fs_t_of t := by
      simp only [F₁, beq_self_eq_true, ↓reduceIte]; exact hFpipe t (.head _)
    iintro HP_all Hdag
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ HP_all with ⟨HP_t, HP_ts⟩
    icases InterpAbsDag_split_abs hfind_p huniq_p $$ Hdag with
      ⟨%⟨hwf_c₀, hwf_e₀, hEnv₀, _, _, _, hfr₀, _, hwire_u₀, hret_u₀⟩, HA_p, Hrest⟩
    have hdisj_p : ∀ k ∈ (absOutKeys A_p ++
        (dagSplitPending_ectx_removeInner ectx₀ ℓ_orig [t] (some ty_in)).outWiresOf t.pipeId).map Prod.fst,
        k ∉ (pipeEs.flatMap absOutKeysOfEntry).map Prod.fst := by
      intro k hk
      rw [dagSplitPending_ectx_removeInner_outWiresOf_head ectx₀ ℓ_orig t ts (some ty_in)] at hk
      exact hdisj_o t (.head _) A_p hfind_p k hk
    ihave HA_p_new := dagSplitPending_postMap_pipe isDag ℓ_orig t v_inner ty_in pipeEs (fs_t_of t)
      (P_target t) hnp (hflat_all t (.head _)) hid_p hpipe_in_nil hpipe_eq (hlen_ts t (.head _))
      hwf_c₀.2.1 (fun e he => (hwf_e₀ e he).1) (hwire_p t (.head _)) hdisj_p (hrelay t (.head _)) $$ HP_t HA_p
    irevert HA_p_new; rw [← hF_p_eq]; iintro HA_p_new
    have hrest_new :
        ([∗list] B ∈ (Ω₀.removeAbs t.pipeId).abs,
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx₀ env₀ edges B (F₀ B.id)) ⊢@{IProp GF}
        ([∗list] B ∈ (Ω₀.removeAbs t.pipeId).abs,
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx₁ env₁ edges B (F₁ B.id)) := by
      refine dagSplitPending_bigSepL_mono fun B hB => ?_
      have hBne : B.id ≠ t.pipeId := by
        have hb := (List.mem_filter.mp hB).2; simpa [bne_iff_ne] using hb
      have hF_B : F₁ B.id = F₀ B.id := by simp [F₁, hBne]
      have hback_B : env₀.backs B.id = env₁.backs B.id := by
        simp [env₁, SymExecEnv.postMapBack, SymExecEnv.insertBack, hBne]
      have hwout_B : ectx₀.outWiresOf B.id = ectx₁.outWiresOf B.id := by
        simp [ectx₁, dagSplitPending_ectx_removeInner, EdgeResCtx.outWiresOf, hBne.symm]
      rw [hF_B]
      refine (OwnAbsDagEntry_congr_back (ectx := ectx₀) hback_B).trans ?_
      exact OwnAbsDagEntry_congr_ectx rfl hwout_B rfl rfl (fun _ _ _ => .rfl) (fun _ _ _ => .rfl)
    ihave Hrest₁ := hrest_new $$ Hrest
    have hall₁ : ∀ t' ∈ ts, ∃ A', Ω₁.findAbs? t'.pipeId = some A' ∧ Ω₁.UniqueAbsAt t'.pipeId := by
      intro t' ht'
      have hne : t'.pipeId ≠ t.pipeId := fun heq => hnd.1 (List.mem_map.mpr ⟨t', ht', heq⟩)
      obtain ⟨A', hfa, hua⟩ := hall t' (.tail _ ht')
      exact ⟨A', (dagSplitPending_updateAbsEntries_find_ne hne).trans hfa, dagSplitPending_updateAbsEntries_unique hua⟩
    have hstep_fold : dagSplitPending_foldState isDag Ω₀ (t :: ts) v_inner ty_in =
        dagSplitPending_foldState isDag Ω₁ ts v_inner ty_in := by
      simp [dagSplitPending_foldState, hfind_p, Ω₁, pipeEs]
    rw [hstep_fold] at hcoh_fin hmut_fin hsr_fin hloans_fin
    have hfields_fin := dagSplitPending_foldState_fields isDag v_inner ty_in ts Ω₁
    have hsub_fin : ∀ A₁ ∈ Ω₁.abs, ∀ e ∈ A₁.entries,
        ∃ A₂ ∈ (dagSplitPending_foldState isDag Ω₁ ts v_inner ty_in).abs, e ∈ A₂.entries :=
      dagSplitPending_foldState_entry_subset isDag v_inner ty_in ts Ω₁ hnd.2 hall₁
    have hperm₁ := dagSplitPending_updateAbsEntries_perm (es' := A_p.entries ++ pipeEs) hfind_p huniq_p
    have hwf_c₁ : EdgeResCtxWF Ω₁ ectx₁ :=
      dagSplitPending_ectx_wf_removeInner ℓ_orig [t] (some ty_in) (dagSplitPending_ectx_wf_updateAbsEntries hwf_c₀)
    have hwf_e₁ : HandoffEdgesWF Ω₁ edges := dagSplitPending_edges_wf_updateAbsEntries hwf_e₀
    have hcoh₁ : ProjSlotTyCoherent Ω₁ :=
      dagSplitPending_projCoherent_mono_subset hfields_fin.1.symm hfields_fin.2.1.symm hsub_fin hcoh_fin
    have hmut₁ : MutLoanSlotTyCoherent env L U Ω₁ :=
      dagSplitPending_mutLoanCoherent_mono_subset hfields_fin.1.symm hfields_fin.2.1.symm hsub_fin hmut_fin
    have hsr₁ : SlotResEraseCoherent ctx slotRes L U (· ∈ Ω₁.allLoans) :=
      hsr_fin.mono_active (dagSplitPending_allLoans_mono_subset
        hfields_fin.1.symm hfields_fin.2.1.symm hfields_fin.2.2.symm hsub_fin)
    have hfr₁ : ∀ aid, Ω₁.AbsIdFresh aid → env₁.backs aid = fun _ => pure (SlotValMap.empty ctx) := by
      intro aid haid
      rw [dagSplitPending_absIdFresh_updateAbsEntries] at haid
      have hne_aid : aid ≠ t.pipeId := fun heq => haid ⟨A_p, dagSplitPending_findAbs?_mem hfind_p, hid_p.trans heq.symm⟩
      simpa [env₁, SymExecEnv.postMapBack, SymExecEnv.insertBack, hne_aid] using hfr₀ aid haid
    have hloans₁ : ∀ ℓ' ∈ Ω₁.allLoans, env₁.innerOrigin ℓ' ∈ env₁.usedOrigins := fun ℓ' hℓ' => by
      have hsub_l := dagSplitPending_allLoans_mono_subset hfields_fin.1.symm hfields_fin.2.1.symm
        hfields_fin.2.2.symm hsub_fin ℓ' hℓ'
      exact hloans_fin ℓ' hsub_l
    have hwire_u₁ : ∀ A ∈ Ω₁.abs, ∀ o r τ,
        (o, r, τ) ∈ ectx₁.innerIn A.id ++ ectx₁.innerOut A.id ++ ectx₁.outerPipeIn A.id ++ ectx₁.outerPipeOut A.id →
        o ∈ env₁.usedOrigins := by
      refine dagSplitPending_ectx_usedOrigins_removeInner ℓ_orig [t] (some ty_in) fun A hA o r τ hm => ?_
      simp only [Ω₁, SymState.updateAbsEntries, List.mem_map] at hA
      rcases hA with ⟨B, hB, rfl⟩
      have hBid : (if B.id == t.pipeId then { B with entries := A_p.entries ++ pipeEs } else B).id = B.id := by
        split <;> rfl
      rw [hBid] at hm
      exact hwire_u₀ B hB o r τ hm
    have hret_u₁ : ∀ A ∈ Ω₁.abs, ∀ k ∈ ectx₁.retiredWires A.id, ∀ o r,
        (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env₁.usedOrigins := by
      intro A hA k hk o r hkr
      simp only [Ω₁, SymState.updateAbsEntries, List.mem_map] at hA
      rcases hA with ⟨B, hB, rfl⟩
      have hBid : (if B.id == t.pipeId then { B with entries := A_p.entries ++ pipeEs } else B).id = B.id := by
        split <;> rfl
      rw [hBid] at hk
      exact hret_u₀ B hB k hk o r hkr
    have hlist₁ :
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx₁ env₁ edges
          { A_p with entries := A_p.entries ++ pipeEs } (F₁ t.pipeId) -∗
        ([∗list] B ∈ (Ω₀.removeAbs t.pipeId).abs,
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx₁ env₁ edges B (F₁ B.id)) -∗
        InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx₁ edges F₁ Ω₁ env₁ := by
      iintro Hhd Htl
      unfold InterpAbsDag
      isplitr
      · ipureintro; exact ⟨hwf_c₁, hwf_e₁, hEnv₀, hcoh₁, hmut₁, hsr₁, hfr₁, hloans₁, hwire_u₁, hret_u₁⟩
      · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm₁).2
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
        isplitl [Hhd]; · rw [hid_p]; iexact Hhd
        iexact Htl
    ihave hdag₁ := hlist₁ $$ HA_p_new Hrest₁
    have hFpipe₁ : ∀ t' ∈ ts, F_fin t'.pipeId = F₁ t'.pipeId ++ fs_t_of t' := by
      intro t' ht'
      have hne : t'.pipeId ≠ t.pipeId := fun heq => hnd.1 (List.mem_map.mpr ⟨t', ht', heq⟩)
      simp only [F₁, beq_false_of_ne hne]
      exact hFpipe t' (.tail _ ht')
    have hFother₁ : ∀ bid, (∀ t' ∈ ts, bid ≠ t'.pipeId) → F_fin bid = F₁ bid := by
      intro bid hnot
      by_cases hbt : bid = t.pipeId
      · subst hbt; simp [F₁]
      · simp only [F₁, beq_false_of_ne hbt]
        exact hFother bid fun t' ht' => by
          rcases List.mem_cons.mp ht' with rfl | htl
          · exact hbt
          · exact hnot t' htl
    have hwire_p₁ : ∀ t' ∈ ts, (((ectx₁.innerOut t'.pipeId).filter
        (fun p => p.1 == ℓ_orig && t'.R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome)).map
        (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).Perm
        (dagSplitPending_wireKeys ℓ_orig t'.R_reg ty_in) := by
      intro t' ht'
      have hne : t'.pipeId ≠ t.pipeId := fun heq => hnd.1 (List.mem_map.mpr ⟨t', ht', heq⟩)
      have hin_eq : ectx₁.innerOut t'.pipeId = ectx₀.innerOut t'.pipeId := by
        simp [ectx₁, dagSplitPending_ectx_removeInner, hne.symm]
      rw [hin_eq]; exact hwire_p t' (.tail _ ht')
    have hdisj_o₁ : ∀ t' ∈ ts, ∀ A', Ω₁.findAbs? t'.pipeId = some A' →
        ∀ k ∈ (absOutKeys A' ++ (dagSplitPending_ectx_removeInner ectx₁ ℓ_orig ts (some ty_in)).outWiresOf t'.pipeId).map Prod.fst,
          k ∉ ((if isDag then (splitPendingByTyDag t'.R_reg v_inner ty_in).2
            else (splitPendingByTy t'.R_reg v_inner ty_in).2).flatMap absOutKeysOfEntry).map Prod.fst := by
      intro t' ht' A' hfa' k hk
      have hne : t'.pipeId ≠ t.pipeId := fun heq => hnd.1 (List.mem_map.mpr ⟨t', ht', heq⟩)
      rw [dagSplitPending_updateAbsEntries_find_ne hne] at hfa'
      rw [dagSplitPending_ectx_removeInner_cons_eq ectx₀ ℓ_orig t ts (some ty_in) hnd.1] at hk
      exact hdisj_o t' (.tail _ ht') A' hfa' k hk
    rw [← dagSplitPending_ectx_removeInner_cons_eq ectx₀ ℓ_orig t ts (some ty_in) hnd.1, hstep_fold, List.foldl_cons]
    ihave Hfin := dagSplitPending_fold_targets isDag ℓ_orig v_inner ty_in hnp ts Ω₁ env₁ ectx₁ F₁ F_fin
        fs_t_of P_target hnd.2 (fun t' ht' => hflat_all t' (.tail _ ht')) hall₁
        (fun t' ht' => hlen_ts t' (.tail _ ht')) hFpipe₁ hFother₁ hwire_p₁ hdisj_o₁
        hcoh_fin hmut_fin hsr_fin hloans_fin (fun t' ht' => hrelay t' (.tail _ ht')) $$ HP_ts hdag₁
    iexact Hfin

/-- Multi-target DAG pending mutable-borrow splitting soundness
    (`ReorgOneWithEnv.splitPendingMutBorrowMulti`).
    1. Partially applies `(.loan ℓ, ty_in, a)` into `outerId` (replacing `.loanMut ℓ ty_in` with
       `outerEs`) and, when `(splitPendingByTyDag ...).1.hasBorrows = true`, post-maps
       `splitPendingOuterMap` onto `outerId` (`[P1-4]`).
    2. Folds `splitPendingPostMap` over every `t ∈ targets` using `hrelay` with explicit `fs_t_of`
       (`F_abs'` aligned via `[P2-2]`), consuming resolved `(ℓ_orig, r, slotTy)` inner wires
       from `ectx.innerOut t.pipeId` and preserving all 10 `InterpAbsDag` header invariants. -/
theorem InterpAbsDag_splitPendingMutBorrowMulti
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {Ω₁ Ω₂ : SymState} {env_exec : SymExecEnv ctx}
    {outerId : AbsId} {idx : Nat} {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {targets : List SplitPendingTarget} (a : ctx.carrier ty_in)
    (fs_outer : List AbsEntryFrac) (fs_t_of : SplitPendingTarget → List AbsEntryFrac)
    (P_outer : IProp GF) (P_target : SplitPendingTarget → IProp GF)
    (hne : ∀ t ∈ targets, outerId ≠ t.pipeId)
    (htargets_nd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in))
    (huniqOuter : Ω₁.UniqueAbsAt outerId)
    (hsplitOK : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_p, Ω₂.findAbs? t.pipeId = some A_p ∧ Ω₂.UniqueAbsAt t.pipeId)
    (hne_pre_suf : ∀ A_o, Ω₁.findAbs? outerId = some A_o →
      ∀ p ∈ (A_o.entries.take idx ++ A_o.entries.drop (idx + 1)).flatMap absInKeysOfEntry,
        p.1 ≠ BackSlotKey.loan ℓ)
    (houter_len : ∀ outerEs,
      valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 =
        some outerEs →
      outerEs.length = fs_outer.length)
    (hm_outer_disj : ∀ A_o, Ω₁.findAbs? outerId = some A_o → ∀ outerEs,
      valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 =
        some outerEs →
      ∀ k ∈ ((A_o.entries.take idx ++ A_o.entries.drop (idx + 1)).flatMap absOutKeysOfEntry).map Prod.fst,
        k ∉ (outerEs.flatMap absOutKeysOfEntry).map Prod.fst)
    (hrel_a : SlotCarrierBridgeRel env ctx bridge ty_in a)
    (hrelay_outer : ∀ outerEs,
      valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 =
        some outerEs →
      ∀ m_out : SlotValMap ctx, P_outer -∗
        |={⊤}=> WireSlotBag env ctx bridge L γt slotRes U (outerEs.flatMap absOutKeysOfEntry)
          (if (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1.hasBorrows then
            (splitPendingOuterMap ctx (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in a).union m_out
          else m_out))
    (hpipe_len : ∀ t ∈ targets, (splitPendingByTyDag t.R_reg v_inner ty_in).2.length = (fs_t_of t).length)
    (hF_outer : F_abs' outerId = (F_abs outerId).take idx ++ fs_outer ++ (F_abs outerId).drop (idx + 1))
    (hF_pipe : ∀ t ∈ targets, F_abs' t.pipeId = F_abs t.pipeId ++ fs_t_of t)
    (hF_other : ∀ bid, bid ≠ outerId → (∀ t ∈ targets, bid ≠ t.pipeId) → F_abs' bid = F_abs bid)
    (hwire_perm : ∀ t ∈ targets,
      (((ectx.innerOut t.pipeId).filter
        (fun p => p.1 == env_exec.innerOrigin ℓ && t.R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome)).map
        (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).Perm
        (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) t.R_reg ty_in))
    (hdisj_out : ∀ t ∈ targets, ∀ A_p, Ω₂.findAbs? t.pipeId = some A_p →
      ∀ k ∈ (absOutKeys A_p ++
        (dagSplitPending_ectx_removeInner ectx (env_exec.innerOrigin ℓ) targets (some ty_in)).outWiresOf t.pipeId).map Prod.fst,
        k ∉ ((splitPendingByTyDag t.R_reg v_inner ty_in).2.flatMap absOutKeysOfEntry).map Prod.fst)
    (hcoh_fin : ProjSlotTyCoherent (updateAbsListMultiSplit Ω₂ targets v_inner ty_in))
    (hmut_fin : MutLoanSlotTyCoherent env L U (updateAbsListMultiSplit Ω₂ targets v_inner ty_in))
    (hsr_fin : SlotResEraseCoherent ctx slotRes L U (· ∈ (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).allLoans))
    (hloans_fin : ∀ ℓ' ∈ (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).allLoans,
      env_exec.innerOrigin ℓ' ∈ env_exec.usedOrigins)
    (hrelay : ∀ t ∈ targets, ∀ m_out : SlotValMap ctx,
      P_target t -∗
      WireSlotBag env ctx bridge L γt slotRes U
        (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) t.R_reg ty_in) m_out -∗
      |={⊤}=> InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U
        (splitPendingPostMap ctx (env_exec.innerOrigin ℓ) t.R_reg v_inner ty_in m_out)
        (splitPendingByTyDag t.R_reg v_inner ty_in).2 (fs_t_of t)) :
    let R_all := targets.flatMap SplitPendingTarget.R_reg
    let vo := (splitPendingByTyDag R_all v_inner ty_in).1
    let env_pa := env_exec.partialApplyKey outerId (.loan ℓ) ty_in a
    let env₁ := if vo.hasBorrows then
      env_pa.postMapBack outerId (fun m_out => (splitPendingOuterMap ctx R_all v_inner ty_in a).union m_out)
      else env_pa
    let ℓ_orig := env_exec.innerOrigin ℓ
    let env_fin := targets.foldl (fun envAcc t =>
      envAcc.postMapBack t.pipeId (splitPendingPostMap ctx ℓ_orig t.R_reg v_inner ty_in)) env₁
    let ectx' := dagSplitPending_ectx_removeInner ectx ℓ_orig targets (some ty_in)
    LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty_in a -∗
    P_outer -∗
    ([∗list] t ∈ targets, P_target t) -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω₁ env_exec -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' edges F_abs'
      (updateAbsListMultiSplit Ω₂ targets v_inner ty_in) env_fin := by
  intro R_all vo env_pa env₁ ℓ_orig env_fin ectx'
  obtain ⟨A_o, outerEs, hfind_o, _, hsplit_o, hpre_idx, hve, rfl⟩ :=
    dagSplitPending_absHole_read_replace hloan hupd₂
  have hid_o : A_o.id = outerId := dagSplitPending_findAbs?_id hfind_o
  have hmem_o : A_o ∈ Ω₁.abs := dagSplitPending_findAbs?_mem hfind_o
  have hnp : dagSplitPending_noPatternSplit v_inner ty_in = true :=
    dagSplitPending_noPatternSplit_of_splitOK true R_all v_inner ty_in hsplitOK
  let pre := A_o.entries.take idx
  let suf := A_o.entries.drop (idx + 1)
  let fs_o := F_abs outerId
  let fs_pre := fs_o.take idx
  let fs_suf := fs_o.drop (idx + 1)
  let F_mid : AbsId → List AbsEntryFrac := fun bid => if bid == outerId then F_abs' outerId else F_abs bid
  iintro Hpay HP_outer HP_ts Hdag
  icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF₁_len, Hdag⟩
  have hlen_o : A_o.entries.length = fs_o.length := by
    have h := hF₁_len A_o hmem_o; rwa [hid_o] at h
  have hlt_fs : idx < fs_o.length := by
    have h := congrArg List.length hsplit_o
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    rw [← hlen_o, h]; omega
  obtain ⟨hfs_eq, hfs_pre_len, hfs_suf_len⟩ := dagSplitPending_fs_split_at_idx fs_o idx hlt_fs
  have hpre_len : pre.length = fs_pre.length := hpre_idx.trans hfs_pre_len.symm
  have hsuf_len : suf.length = fs_suf.length := by
    have hlen_split : A_o.entries.length = pre.length + 1 + suf.length := by
      have h := congrArg List.length hsplit_o
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      exact h
    have hp : pre.length = idx := hpre_len.trans hfs_pre_len
    have ho : A_o.entries.length = fs_o.length := hlen_o
    have hlt : idx < fs_o.length := hlt_fs
    rw [hfs_suf_len]; omega
  have hF_mid_eq : F_mid outerId = fs_pre ++ fs_outer ++ fs_suf := by
    simp only [F_mid, beq_self_eq_true, ↓reduceIte, hF_outer, fs_pre, fs_suf, fs_o]
  icases InterpAbsDag_split_abs hfind_o huniqOuter $$ Hdag with
    ⟨%⟨hwf_c₁, hwf_e₁, hEnv₁, _, _, _, hfr₁, _, hwire_u₁, hret_u₁⟩, HA_o, Hrest₁⟩
  have hm_nonEdge : ∀ p c i, (splitPendingOuterMap ctx R_all v_inner ty_in a) (.edge p c i) = none :=
    fun p c i => dagSplitPending_outerMap_nonProj ctx R_all v_inner ty_in a (.edge p c i) (fun _ _ h => by cases h)
  have hm_dom : ∀ k, (∀ p c i, k ≠ .edge p c i) →
      (splitPendingOuterMap ctx R_all v_inner ty_in a k).isSome = true →
      k ∈ (outerEs.flatMap absOutKeysOfEntry).map Prod.fst := fun k _ =>
    dagSplitPending_outerMap_dom ctx true R_all v_inner ty_in a outerEs hsplitOK hve k
  have hm_disj : ∀ k ∈ ((pre ++ suf).flatMap absOutKeysOfEntry ++ ectx.outWiresOf A_o.id).map Prod.fst ++
      ectx.retiredWires A_o.id, splitPendingOuterMap ctx R_all v_inner ty_in a k = none := by
    intro k hk
    simp only [List.map_append, List.mem_append] at hk
    rcases hk with (habs | hout_w) | hret_w
    · cases hmk : splitPendingOuterMap ctx R_all v_inner ty_in a k with
      | none => rfl
      | some _ =>
        have hdom_k := dagSplitPending_outerMap_dom ctx true R_all v_inner ty_in a outerEs hsplitOK hve k
          (by simp [hmk])
        exact absurd hdom_k (hm_outer_disj A_o hfind_o outerEs hve k (by simpa [pre, suf, List.flatMap_append] using habs))
    · simp only [EdgeResCtx.outWiresOf, List.mem_map, List.mem_append] at hout_w
      rcases hout_w with ⟨q, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, rfl⟩ <;>
        exact dagSplitPending_outerMap_nonProj ctx R_all v_inner ty_in a _ (fun _ _ h => by cases h)
    · obtain ⟨⟨o, r, hr⟩, _⟩ := hwf_c₁.2.2.2.1 A_o hmem_o k hret_w
      rcases hr with rfl | rfl <;>
        exact dagSplitPending_outerMap_nonProj ctx R_all v_inner ty_in a _ (fun _ _ h => by cases h)
  ihave HA_o_new := dagSplitPending_partialApplyKey_replace vo.hasBorrows
    (splitPendingOuterMap ctx R_all v_inner ty_in a) P_outer fs_pre fs_o[idx] fs_outer fs_suf a
    hsplit_o hfs_eq hF_mid_eq hpre_len hsuf_len (houter_len outerEs hve)
    hwf_c₁.2.1 (fun e he => (hwf_e₁ e he).1) (hne_pre_suf A_o hfind_o)
    hm_nonEdge hm_dom hm_disj hrel_a (hrelay_outer outerEs hve) $$ Hpay HP_outer HA_o
  have henv₁_eq : (if vo.hasBorrows then (env_exec.partialApplyKey A_o.id (.loan ℓ) ty_in a).postMapBack A_o.id
      (fun m_out => (splitPendingOuterMap ctx R_all v_inner ty_in a).union m_out)
      else env_exec.partialApplyKey A_o.id (.loan ℓ) ty_in a) = env₁ := by
    rw [hid_o]
  irevert HA_o_new; rw [henv₁_eq, hid_o]; iintro HA_o_new
  have hrest_mid :
      ([∗list] B ∈ (Ω₁.removeAbs outerId).abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) ⊢@{IProp GF}
      ([∗list] B ∈ (Ω₁.removeAbs outerId).abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges B (F_mid B.id)) := by
    refine dagSplitPending_bigSepL_mono fun B hB => ?_
    have hBne : B.id ≠ outerId := by
      have hb := (List.mem_filter.mp hB).2; simpa [bne_iff_ne] using hb
    have hF_B : F_mid B.id = F_abs B.id := by simp [F_mid, hBne]
    have hback_B : env_exec.backs B.id = env₁.backs B.id := by
      dsimp only [env₁, env_pa]
      cases vo.hasBorrows <;>
        simp [SymExecEnv.partialApplyKey, SymExecEnv.postMapBack, SymExecEnv.insertBack, hBne]
    rw [hF_B]
    exact OwnAbsDagEntry_congr_back (ectx := ectx) hback_B
  ihave Hrest_mid := hrest_mid $$ Hrest₁
  let Ω₂' := Ω₁.updateAbsEntries outerId (pre ++ outerEs ++ suf)
  have hperm_mid := dagSplitPending_updateAbsEntries_perm (es' := pre ++ outerEs ++ suf) hfind_o huniqOuter
  have hwf_c_mid : EdgeResCtxWF Ω₂' ectx := dagSplitPending_ectx_wf_updateAbsEntries hwf_c₁
  have hwf_e_mid : HandoffEdgesWF Ω₂' edges := dagSplitPending_edges_wf_updateAbsEntries hwf_e₁
  have hfold_eq : dagSplitPending_foldState true Ω₂' targets v_inner ty_in =
      updateAbsListMultiSplit Ω₂' targets v_inner ty_in :=
    dagSplitPending_foldState_eq_updateAbsListMultiSplit Ω₂' targets v_inner ty_in htargets_nd hpipes
  have hfields_fin := dagSplitPending_foldState_fields true v_inner ty_in targets Ω₂'
  have hsub_fin : ∀ A₁ ∈ Ω₂'.abs, ∀ e ∈ A₁.entries,
      ∃ A₂ ∈ (updateAbsListMultiSplit Ω₂' targets v_inner ty_in).abs, e ∈ A₂.entries := by
    rw [← hfold_eq]
    exact dagSplitPending_foldState_entry_subset true v_inner ty_in targets Ω₂' htargets_nd hpipes
  have hcoh_mid : ProjSlotTyCoherent Ω₂' :=
    dagSplitPending_projCoherent_mono_subset
      (hfold_eq ▸ hfields_fin.1).symm (hfold_eq ▸ hfields_fin.2.1).symm hsub_fin hcoh_fin
  have hmut_mid : MutLoanSlotTyCoherent env L U Ω₂' :=
    dagSplitPending_mutLoanCoherent_mono_subset
      (hfold_eq ▸ hfields_fin.1).symm (hfold_eq ▸ hfields_fin.2.1).symm hsub_fin hmut_fin
  have hsr_mid : SlotResEraseCoherent ctx slotRes L U (· ∈ Ω₂'.allLoans) :=
    hsr_fin.mono_active (dagSplitPending_allLoans_mono_subset
      (hfold_eq ▸ hfields_fin.1).symm (hfold_eq ▸ hfields_fin.2.1).symm (hfold_eq ▸ hfields_fin.2.2).symm
      hsub_fin)
  have hfr_mid : ∀ aid, Ω₂'.AbsIdFresh aid → env₁.backs aid = fun _ => pure (SlotValMap.empty ctx) := by
    intro aid haid
    rw [dagSplitPending_absIdFresh_updateAbsEntries] at haid
    have hne_aid : aid ≠ outerId := fun heq => haid ⟨A_o, hmem_o, hid_o.trans heq.symm⟩
    have hback_eq : env₁.backs aid = env_exec.backs aid := by
      dsimp only [env₁, env_pa]
      cases vo.hasBorrows <;>
        simp [SymExecEnv.partialApplyKey, SymExecEnv.postMapBack, SymExecEnv.insertBack, hne_aid]
    rw [hback_eq]; exact hfr₁ aid haid
  have henv₁_io : env₁.innerOrigin = env_exec.innerOrigin := by
    dsimp only [env₁, env_pa]; cases vo.hasBorrows <;> rfl
  have henv₁_uo : env₁.usedOrigins = env_exec.usedOrigins := by
    dsimp only [env₁, env_pa]; cases vo.hasBorrows <;> rfl
  have hloans_mid : ∀ ℓ' ∈ Ω₂'.allLoans, env₁.innerOrigin ℓ' ∈ env₁.usedOrigins := fun ℓ' hℓ' => by
    rw [henv₁_io, henv₁_uo]
    exact hloans_fin ℓ' (dagSplitPending_allLoans_mono_subset
      (hfold_eq ▸ hfields_fin.1).symm (hfold_eq ▸ hfields_fin.2.1).symm (hfold_eq ▸ hfields_fin.2.2).symm
      hsub_fin ℓ' hℓ')
  have hwire_u_mid : ∀ A ∈ Ω₂'.abs, ∀ o r τ,
      (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id →
      o ∈ env₁.usedOrigins := by
    intro A hA o r τ hm
    rw [henv₁_uo]
    simp only [Ω₂', SymState.updateAbsEntries, List.mem_map] at hA
    rcases hA with ⟨B, hB, rfl⟩
    have hBid : (if B.id == outerId then { B with entries := pre ++ outerEs ++ suf } else B).id = B.id := by
      split <;> rfl
    rw [hBid] at hm
    exact hwire_u₁ B hB o r τ hm
  have hret_u_mid : ∀ A ∈ Ω₂'.abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env₁.usedOrigins := by
    intro A hA k hk o r hkr
    rw [henv₁_uo]
    simp only [Ω₂', SymState.updateAbsEntries, List.mem_map] at hA
    rcases hA with ⟨B, hB, rfl⟩
    have hBid : (if B.id == outerId then { B with entries := pre ++ outerEs ++ suf } else B).id = B.id := by
      split <;> rfl
    rw [hBid] at hk
    exact hret_u₁ B hB k hk o r hkr
  have hAo_eq : RegionAbs.mk outerId A_o.regions A_o.parents (pre ++ outerEs ++ suf) A_o.canEnd =
      { A_o with entries := pre ++ outerEs ++ suf } := by
    cases A_o; simp; exact hid_o.symm
  have hlist_mid :
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges
        (RegionAbs.mk outerId A_o.regions A_o.parents (pre ++ outerEs ++ suf) A_o.canEnd) (F_mid outerId) -∗
      ([∗list] B ∈ (Ω₁.removeAbs outerId).abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges B (F_mid B.id)) -∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_mid Ω₂' env₁ := by
    iintro Hhd Htl
    unfold InterpAbsDag
    isplitr
    · ipureintro; exact ⟨hwf_c_mid, hwf_e_mid, hEnv₁, hcoh_mid, hmut_mid, hsr_mid, hfr_mid, hloans_mid, hwire_u_mid, hret_u_mid⟩
    · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm_mid).2
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
      isplitl [Hhd]; · rw [← hAo_eq]; iexact Hhd
      iexact Htl
  ihave hdag_mid := hlist_mid $$ HA_o_new Hrest_mid
  have hFpipe_mid : ∀ t ∈ targets, F_abs' t.pipeId = F_mid t.pipeId ++ fs_t_of t := by
    intro t ht
    have hne_t : t.pipeId ≠ outerId := (hne t ht).symm
    simp only [F_mid, beq_false_of_ne hne_t]
    exact hF_pipe t ht
  have hFother_mid : ∀ bid, (∀ t ∈ targets, bid ≠ t.pipeId) → F_abs' bid = F_mid bid := by
    intro bid hnot
    by_cases hbo : bid = outerId
    · subst hbo; simp [F_mid]
    · simp only [F_mid, beq_false_of_ne hbo]
      exact hF_other bid hbo hnot
  have hcoh_f' : ProjSlotTyCoherent (dagSplitPending_foldState true Ω₂' targets v_inner ty_in) :=
    hfold_eq ▸ hcoh_fin
  have hmut_f' : MutLoanSlotTyCoherent env L U (dagSplitPending_foldState true Ω₂' targets v_inner ty_in) :=
    hfold_eq ▸ hmut_fin
  have hsr_f' : SlotResEraseCoherent ctx slotRes L U
      (· ∈ (dagSplitPending_foldState true Ω₂' targets v_inner ty_in).allLoans) :=
    hfold_eq ▸ hsr_fin
  have hloans_f' : ∀ ℓ' ∈ (dagSplitPending_foldState true Ω₂' targets v_inner ty_in).allLoans,
      env₁.innerOrigin ℓ' ∈ env₁.usedOrigins := by
    rw [henv₁_io, henv₁_uo, hfold_eq]; exact hloans_fin
  ihave hfold_res := dagSplitPending_fold_targets true ℓ_orig v_inner ty_in hnp targets
    Ω₂' env₁ ectx F_mid F_abs' fs_t_of P_target
    htargets_nd (fun _ _ h => by cases h) hpipes hpipe_len hFpipe_mid hFother_mid
    hwire_perm hdisj_out hcoh_f' hmut_f' hsr_f' hloans_f' hrelay $$ HP_ts hdag_mid
  rw [hfold_eq]
  iexact hfold_res

/-- Single-target pending mutable-borrow splitting soundness
    (`ReorgOneWithEnv.splitPendingMutBorrow`). -/
theorem InterpAbsDag_splitPendingMutBorrow
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {Ω₁ Ω₂ : SymState} {env_exec : SymExecEnv ctx}
    {outerId pipeId : AbsId} {idx : Nat} {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {R_reg : List RegionVar} {A_pipe : RegionAbs} (a : ctx.carrier ty_in)
    (fs_outer fs_pipe : List AbsEntryFrac)
    (P_outer P_pipe : IProp GF)
    (hne : outerId ≠ pipeId)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in))
    (huniqOuter : Ω₁.UniqueAbsAt outerId)
    (hsplitOK : splitPendingArgOK R_reg v_inner ty_in = true)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (splitPendingByTy R_reg v_inner ty_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hne_pre_suf : ∀ A_o, Ω₁.findAbs? outerId = some A_o →
      ∀ p ∈ (A_o.entries.take idx ++ A_o.entries.drop (idx + 1)).flatMap absInKeysOfEntry,
        p.1 ≠ BackSlotKey.loan ℓ)
    (houter_len : ∀ outerEs,
      valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs →
      outerEs.length = fs_outer.length)
    (hm_outer_disj : ∀ A_o, Ω₁.findAbs? outerId = some A_o → ∀ outerEs,
      valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs →
      ∀ k ∈ ((A_o.entries.take idx ++ A_o.entries.drop (idx + 1)).flatMap absOutKeysOfEntry).map Prod.fst,
        k ∉ (outerEs.flatMap absOutKeysOfEntry).map Prod.fst)
    (hrel_a : SlotCarrierBridgeRel env ctx bridge ty_in a)
    (hrelay_outer : ∀ outerEs,
      valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs →
      ∀ m_out : SlotValMap ctx, P_outer -∗
        |={⊤}=> WireSlotBag env ctx bridge L γt slotRes U (outerEs.flatMap absOutKeysOfEntry)
          (if (splitPendingByTy R_reg v_inner ty_in).1.hasBorrows then
            (splitPendingOuterMap ctx R_reg v_inner ty_in a).union m_out
          else m_out))
    (hpipe_len : (splitPendingByTy R_reg v_inner ty_in).2.length = fs_pipe.length)
    (hF_outer : F_abs' outerId = (F_abs outerId).take idx ++ fs_outer ++ (F_abs outerId).drop (idx + 1))
    (hF_pipe : F_abs' pipeId = F_abs pipeId ++ fs_pipe)
    (hF_other : ∀ bid, bid ≠ outerId → bid ≠ pipeId → F_abs' bid = F_abs bid)
    (hwire_perm : (((ectx.innerOut pipeId).filter
      (fun p => p.1 == env_exec.innerOrigin ℓ && R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome)).map
      (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).Perm
      (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) R_reg ty_in))
    (hdisj_out : ∀ k ∈ (absOutKeys A_pipe ++
      (dagSplitPending_ectx_removeInner ectx (env_exec.innerOrigin ℓ) [{ pipeId, R_reg }] (some ty_in)).outWiresOf pipeId).map Prod.fst,
      k ∉ ((splitPendingByTy R_reg v_inner ty_in).2.flatMap absOutKeysOfEntry).map Prod.fst)
    (hcoh_fin : ProjSlotTyCoherent (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)))
    (hmut_fin : MutLoanSlotTyCoherent env L U (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)))
    (hsr_fin : SlotResEraseCoherent ctx slotRes L U (· ∈ (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)).allLoans))
    (hloans_fin : ∀ ℓ' ∈ (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)).allLoans,
      env_exec.innerOrigin ℓ' ∈ env_exec.usedOrigins)
    (hrelay : ∀ m_out : SlotValMap ctx,
      P_pipe -∗
      WireSlotBag env ctx bridge L γt slotRes U
        (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) R_reg ty_in) m_out -∗
      |={⊤}=> InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U
        (splitPendingPostMap ctx (env_exec.innerOrigin ℓ) R_reg v_inner ty_in m_out)
        (splitPendingByTy R_reg v_inner ty_in).2 fs_pipe) :
    let vo := (splitPendingByTy R_reg v_inner ty_in).1
    let env_pa := env_exec.partialApplyKey outerId (.loan ℓ) ty_in a
    let env₁ := if vo.hasBorrows then
      env_pa.postMapBack outerId (fun m_out => (splitPendingOuterMap ctx R_reg v_inner ty_in a).union m_out)
      else env_pa
    let env_fin := env₁.postMapBack pipeId (splitPendingPostMap ctx (env_exec.innerOrigin ℓ) R_reg v_inner ty_in)
    let ectx' := dagSplitPending_ectx_removeInner ectx (env_exec.innerOrigin ℓ) [{ pipeId, R_reg }] (some ty_in)
    LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty_in a -∗
    P_outer -∗
    P_pipe -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω₁ env_exec -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' edges F_abs'
      (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2))
      env_fin := by
  intro vo env_pa env₁ env_fin ectx'
  obtain ⟨A_o, outerEs, hfind_o, _, hsplit_o, hpre_idx, hve, rfl⟩ :=
    dagSplitPending_absHole_read_replace hloan hupd₂
  have hid_o : A_o.id = outerId := dagSplitPending_findAbs?_id hfind_o
  have hmem_o : A_o ∈ Ω₁.abs := dagSplitPending_findAbs?_mem hfind_o
  have hnp : dagSplitPending_noPatternSplit v_inner ty_in = true :=
    dagSplitPending_noPatternSplit_of_splitOK false R_reg v_inner ty_in hsplitOK
  let pre := A_o.entries.take idx
  let suf := A_o.entries.drop (idx + 1)
  let fs_o := F_abs outerId
  let fs_pre := fs_o.take idx
  let fs_suf := fs_o.drop (idx + 1)
  let F_mid : AbsId → List AbsEntryFrac := fun bid => if bid == outerId then F_abs' outerId else F_abs bid
  iintro Hpay HP_outer HP_pipe Hdag
  icases InterpAbsDag_F_abs_len_eq $$ Hdag with ⟨%hF₁_len, Hdag⟩
  have hlen_o : A_o.entries.length = fs_o.length := by
    have h := hF₁_len A_o hmem_o; rwa [hid_o] at h
  have hlt_fs : idx < fs_o.length := by
    have h := congrArg List.length hsplit_o
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    rw [← hlen_o, h]; omega
  obtain ⟨hfs_eq, hfs_pre_len, hfs_suf_len⟩ := dagSplitPending_fs_split_at_idx fs_o idx hlt_fs
  have hpre_len : pre.length = fs_pre.length := hpre_idx.trans hfs_pre_len.symm
  have hsuf_len : suf.length = fs_suf.length := by
    have hlen_split : A_o.entries.length = pre.length + 1 + suf.length := by
      have h := congrArg List.length hsplit_o
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      exact h
    have hp : pre.length = idx := hpre_len.trans hfs_pre_len
    have ho : A_o.entries.length = fs_o.length := hlen_o
    have hlt : idx < fs_o.length := hlt_fs
    rw [hfs_suf_len]; omega
  have hF_mid_eq : F_mid outerId = fs_pre ++ fs_outer ++ fs_suf := by
    simp only [F_mid, beq_self_eq_true, ↓reduceIte, hF_outer, fs_pre, fs_suf, fs_o]
  icases InterpAbsDag_split_abs hfind_o huniqOuter $$ Hdag with
    ⟨%⟨hwf_c₁, hwf_e₁, hEnv₁, _, _, _, hfr₁, _, hwire_u₁, hret_u₁⟩, HA_o, Hrest₁⟩
  have hm_nonEdge : ∀ p c i, (splitPendingOuterMap ctx R_reg v_inner ty_in a) (.edge p c i) = none :=
    fun p c i => dagSplitPending_outerMap_nonProj ctx R_reg v_inner ty_in a (.edge p c i) (fun _ _ h => by cases h)
  have hm_dom : ∀ k, (∀ p c i, k ≠ .edge p c i) →
      (splitPendingOuterMap ctx R_reg v_inner ty_in a k).isSome = true →
      k ∈ (outerEs.flatMap absOutKeysOfEntry).map Prod.fst := fun k _ =>
    dagSplitPending_outerMap_dom ctx false R_reg v_inner ty_in a outerEs hsplitOK hve k
  have hm_disj : ∀ k ∈ ((pre ++ suf).flatMap absOutKeysOfEntry ++ ectx.outWiresOf A_o.id).map Prod.fst ++
      ectx.retiredWires A_o.id, splitPendingOuterMap ctx R_reg v_inner ty_in a k = none := by
    intro k hk
    simp only [List.map_append, List.mem_append] at hk
    rcases hk with (habs | hout_w) | hret_w
    · cases hmk : splitPendingOuterMap ctx R_reg v_inner ty_in a k with
      | none => rfl
      | some _ =>
        have hdom_k := dagSplitPending_outerMap_dom ctx false R_reg v_inner ty_in a outerEs hsplitOK hve k
          (by simp [hmk])
        exact absurd hdom_k (hm_outer_disj A_o hfind_o outerEs hve k (by simpa [pre, suf, List.flatMap_append] using habs))
    · simp only [EdgeResCtx.outWiresOf, List.mem_map, List.mem_append] at hout_w
      rcases hout_w with ⟨q, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, rfl⟩ <;>
        exact dagSplitPending_outerMap_nonProj ctx R_reg v_inner ty_in a _ (fun _ _ h => by cases h)
    · obtain ⟨⟨o, r, hr⟩, _⟩ := hwf_c₁.2.2.2.1 A_o hmem_o k hret_w
      rcases hr with rfl | rfl <;>
        exact dagSplitPending_outerMap_nonProj ctx R_reg v_inner ty_in a _ (fun _ _ h => by cases h)
  ihave HA_o_new := dagSplitPending_partialApplyKey_replace vo.hasBorrows
    (splitPendingOuterMap ctx R_reg v_inner ty_in a) P_outer fs_pre fs_o[idx] fs_outer fs_suf a
    hsplit_o hfs_eq hF_mid_eq hpre_len hsuf_len (houter_len outerEs hve)
    hwf_c₁.2.1 (fun e he => (hwf_e₁ e he).1) (hne_pre_suf A_o hfind_o)
    hm_nonEdge hm_dom hm_disj hrel_a (hrelay_outer outerEs hve) $$ Hpay HP_outer HA_o
  have henv₁_eq : (if vo.hasBorrows then (env_exec.partialApplyKey A_o.id (.loan ℓ) ty_in a).postMapBack A_o.id
      (fun m_out => (splitPendingOuterMap ctx R_reg v_inner ty_in a).union m_out)
      else env_exec.partialApplyKey A_o.id (.loan ℓ) ty_in a) = env₁ := by
    rw [hid_o]
  irevert HA_o_new; rw [henv₁_eq, hid_o]; iintro HA_o_new
  have hrest_mid :
      ([∗list] B ∈ (Ω₁.removeAbs outerId).abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) ⊢@{IProp GF}
      ([∗list] B ∈ (Ω₁.removeAbs outerId).abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges B (F_mid B.id)) := by
    refine dagSplitPending_bigSepL_mono fun B hB => ?_
    have hBne : B.id ≠ outerId := by
      have hb := (List.mem_filter.mp hB).2; simpa [bne_iff_ne] using hb
    have hF_B : F_mid B.id = F_abs B.id := by simp [F_mid, hBne]
    have hback_B : env_exec.backs B.id = env₁.backs B.id := by
      dsimp only [env₁, env_pa]
      cases vo.hasBorrows <;>
        simp [SymExecEnv.partialApplyKey, SymExecEnv.postMapBack, SymExecEnv.insertBack, hBne]
    rw [hF_B]
    exact OwnAbsDagEntry_congr_back (ectx := ectx) hback_B
  ihave Hrest_mid := hrest_mid $$ Hrest₁
  let Ω₂' := Ω₁.updateAbsEntries outerId (pre ++ outerEs ++ suf)
  let t0 : SplitPendingTarget := { pipeId := pipeId, R_reg := R_reg }
  have hperm_mid := dagSplitPending_updateAbsEntries_perm (es' := pre ++ outerEs ++ suf) hfind_o huniqOuter
  have hwf_c_mid : EdgeResCtxWF Ω₂' ectx := dagSplitPending_ectx_wf_updateAbsEntries hwf_c₁
  have hwf_e_mid : HandoffEdgesWF Ω₂' edges := dagSplitPending_edges_wf_updateAbsEntries hwf_e₁
  have hfold_eq : dagSplitPending_foldState false Ω₂' [t0] v_inner ty_in =
      Ω₂'.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2) := by
    dsimp only [dagSplitPending_foldState, t0, Ω₂', pre, suf]
    simp only [List.foldl_cons, List.foldl_nil, hpipe, Bool.false_eq_true, ↓reduceIte]
  have hfields_fin := dagSplitPending_foldState_fields false v_inner ty_in [t0] Ω₂'
  have hsub_fin : ∀ A₁ ∈ Ω₂'.abs, ∀ e ∈ A₁.entries,
      ∃ A₂ ∈ (Ω₂'.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)).abs,
        e ∈ A₂.entries := by
    rw [← hfold_eq]
    exact dagSplitPending_foldState_entry_subset false v_inner ty_in [t0] Ω₂'
      (by simp) (fun t ht => by simp at ht; subst ht; exact ⟨A_pipe, hpipe, huniqPipe⟩)
  have hcoh_mid : ProjSlotTyCoherent Ω₂' :=
    dagSplitPending_projCoherent_mono_subset
      (hfold_eq ▸ hfields_fin.1).symm (hfold_eq ▸ hfields_fin.2.1).symm hsub_fin hcoh_fin
  have hmut_mid : MutLoanSlotTyCoherent env L U Ω₂' :=
    dagSplitPending_mutLoanCoherent_mono_subset
      (hfold_eq ▸ hfields_fin.1).symm (hfold_eq ▸ hfields_fin.2.1).symm hsub_fin hmut_fin
  have hsr_mid : SlotResEraseCoherent ctx slotRes L U (· ∈ Ω₂'.allLoans) :=
    hsr_fin.mono_active (dagSplitPending_allLoans_mono_subset
      (hfold_eq ▸ hfields_fin.1).symm (hfold_eq ▸ hfields_fin.2.1).symm (hfold_eq ▸ hfields_fin.2.2).symm
      hsub_fin)
  have hfr_mid : ∀ aid, Ω₂'.AbsIdFresh aid → env₁.backs aid = fun _ => pure (SlotValMap.empty ctx) := by
    intro aid haid
    rw [dagSplitPending_absIdFresh_updateAbsEntries] at haid
    have hne_aid : aid ≠ outerId := fun heq => haid ⟨A_o, hmem_o, hid_o.trans heq.symm⟩
    have hback_eq : env₁.backs aid = env_exec.backs aid := by
      dsimp only [env₁, env_pa]
      cases vo.hasBorrows <;>
        simp [SymExecEnv.partialApplyKey, SymExecEnv.postMapBack, SymExecEnv.insertBack, hne_aid]
    rw [hback_eq]; exact hfr₁ aid haid
  have henv₁_io : env₁.innerOrigin = env_exec.innerOrigin := by
    dsimp only [env₁, env_pa]; cases vo.hasBorrows <;> rfl
  have henv₁_uo : env₁.usedOrigins = env_exec.usedOrigins := by
    dsimp only [env₁, env_pa]; cases vo.hasBorrows <;> rfl
  have hloans_mid : ∀ ℓ' ∈ Ω₂'.allLoans, env₁.innerOrigin ℓ' ∈ env₁.usedOrigins := fun ℓ' hℓ' => by
    rw [henv₁_io, henv₁_uo]
    exact hloans_fin ℓ' (dagSplitPending_allLoans_mono_subset
      (hfold_eq ▸ hfields_fin.1).symm (hfold_eq ▸ hfields_fin.2.1).symm (hfold_eq ▸ hfields_fin.2.2).symm
      hsub_fin ℓ' hℓ')
  have hwire_u_mid : ∀ A ∈ Ω₂'.abs, ∀ o r τ,
      (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id →
      o ∈ env₁.usedOrigins := by
    intro A hA o r τ hm
    rw [henv₁_uo]
    simp only [Ω₂', SymState.updateAbsEntries, List.mem_map] at hA
    rcases hA with ⟨B, hB, rfl⟩
    have hBid : (if B.id == outerId then { B with entries := pre ++ outerEs ++ suf } else B).id = B.id := by
      split <;> rfl
    rw [hBid] at hm
    exact hwire_u₁ B hB o r τ hm
  have hret_u_mid : ∀ A ∈ Ω₂'.abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env₁.usedOrigins := by
    intro A hA k hk o r hkr
    rw [henv₁_uo]
    simp only [Ω₂', SymState.updateAbsEntries, List.mem_map] at hA
    rcases hA with ⟨B, hB, rfl⟩
    have hBid : (if B.id == outerId then { B with entries := pre ++ outerEs ++ suf } else B).id = B.id := by
      split <;> rfl
    rw [hBid] at hk
    exact hret_u₁ B hB k hk o r hkr
  have hAo_eq : RegionAbs.mk outerId A_o.regions A_o.parents (pre ++ outerEs ++ suf) A_o.canEnd =
      { A_o with entries := pre ++ outerEs ++ suf } := by
    cases A_o; simp; exact hid_o.symm
  have hlist_mid :
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges
        (RegionAbs.mk outerId A_o.regions A_o.parents (pre ++ outerEs ++ suf) A_o.canEnd) (F_mid outerId) -∗
      ([∗list] B ∈ (Ω₁.removeAbs outerId).abs,
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env₁ edges B (F_mid B.id)) -∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_mid Ω₂' env₁ := by
    iintro Hhd Htl
    unfold InterpAbsDag
    isplitr
    · ipureintro; exact ⟨hwf_c_mid, hwf_e_mid, hEnv₁, hcoh_mid, hmut_mid, hsr_mid, hfr_mid, hloans_mid, hwire_u_mid, hret_u_mid⟩
    · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm_mid).2
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
      isplitl [Hhd]; · rw [← hAo_eq]; iexact Hhd
      iexact Htl
  ihave hdag_mid := hlist_mid $$ HA_o_new Hrest_mid
  have hP_list : P_pipe ⊢@{IProp GF} ([∗list] t ∈ [t0], P_pipe) := by
    iintro HP
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    isplitl [HP]; · iexact HP
    exact (BigSepL.bigSepL_nil (PROP := IProp GF)).2
  ihave HP_singleton := hP_list $$ HP_pipe
  have hcoh_f' : ProjSlotTyCoherent (dagSplitPending_foldState false Ω₂' [t0] v_inner ty_in) :=
    hfold_eq ▸ hcoh_fin
  have hmut_f' : MutLoanSlotTyCoherent env L U (dagSplitPending_foldState false Ω₂' [t0] v_inner ty_in) :=
    hfold_eq ▸ hmut_fin
  have hsr_f' : SlotResEraseCoherent ctx slotRes L U
      (· ∈ (dagSplitPending_foldState false Ω₂' [t0] v_inner ty_in).allLoans) :=
    hfold_eq ▸ hsr_fin
  have hloans_f' : ∀ ℓ' ∈ (dagSplitPending_foldState false Ω₂' [t0] v_inner ty_in).allLoans,
      env₁.innerOrigin ℓ' ∈ env₁.usedOrigins := by
    rw [henv₁_io, henv₁_uo, hfold_eq]; exact hloans_fin
  ihave Hfin := dagSplitPending_fold_targets false (env_exec.innerOrigin ℓ) v_inner ty_in hnp [t0]
    Ω₂' env₁ ectx F_mid F_abs' (fun _ => fs_pipe) (fun _ => P_pipe)
    (by simp) (fun t ht _ => by simp at ht; subst ht; exact hsplitOK)
    (fun t ht => by simp at ht; subst ht; exact ⟨A_pipe, hpipe, huniqPipe⟩)
    (fun t ht => by simp at ht; subst ht; exact hpipe_len)
    (fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht
      dsimp only [t0]; simp only [F_mid, beq_false_of_ne hne.symm]; exact hF_pipe)
    (fun bid hnot => by
      have hbp : bid ≠ pipeId := hnot t0 (.head _)
      by_cases hbo : bid = outerId
      · subst hbo; simp [F_mid]
      · simp only [F_mid, beq_false_of_ne hbo]; exact hF_other bid hbo hbp)
    (fun t ht => by simp at ht; subst ht; exact hwire_perm)
    (fun t ht A' hfa k hk => by
      simp only [List.mem_singleton] at ht; subst ht
      dsimp only [t0] at hfa ⊢
      rw [hpipe, Option.some.injEq] at hfa; subst hfa
      exact hdisj_out k hk)
    hcoh_f' hmut_f' hsr_f' hloans_f' (fun t ht => by simp at ht; subst ht; exact hrelay) $$ HP_singleton hdag_mid
  irevert Hfin
  rw [hfold_eq]
  simp only [List.foldl_cons, List.foldl_nil]
  iintro Hfin; iexact Hfin

end DagSplitPendingPublic

/-! ## Section 4: Silent Kernel Sanity Canaries -/

section SilentCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {Ω₁ Ω₂ : SymState} {env_exec : SymExecEnv ctx}
    {outerId : AbsId} {idx : Nat} {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {targets : List SplitPendingTarget} (a : ctx.carrier ty_in)
    (fs_outer : List AbsEntryFrac) (fs_t_of : SplitPendingTarget → List AbsEntryFrac)
    (P_outer : IProp GF) (P_target : SplitPendingTarget → IProp GF)
    (hne : ∀ t ∈ targets, outerId ≠ t.pipeId)
    (htargets_nd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in))
    (huniqOuter : Ω₁.UniqueAbsAt outerId)
    (hsplitOK : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_p, Ω₂.findAbs? t.pipeId = some A_p ∧ Ω₂.UniqueAbsAt t.pipeId)
    (hne_pre_suf : ∀ A_o, Ω₁.findAbs? outerId = some A_o →
      ∀ p ∈ (A_o.entries.take idx ++ A_o.entries.drop (idx + 1)).flatMap absInKeysOfEntry,
        p.1 ≠ BackSlotKey.loan ℓ)
    (houter_len : ∀ outerEs,
      valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 =
        some outerEs →
      outerEs.length = fs_outer.length)
    (hm_outer_disj : ∀ A_o, Ω₁.findAbs? outerId = some A_o → ∀ outerEs,
      valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 =
        some outerEs →
      ∀ k ∈ ((A_o.entries.take idx ++ A_o.entries.drop (idx + 1)).flatMap absOutKeysOfEntry).map Prod.fst,
        k ∉ (outerEs.flatMap absOutKeysOfEntry).map Prod.fst)
    (hrel_a : SlotCarrierBridgeRel env ctx bridge ty_in a)
    (hrelay_outer : ∀ outerEs,
      valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 =
        some outerEs →
      ∀ m_out : SlotValMap ctx, P_outer -∗
        |={⊤}=> WireSlotBag env ctx bridge L γt slotRes U (outerEs.flatMap absOutKeysOfEntry)
          (if (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1.hasBorrows then
            (splitPendingOuterMap ctx (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in a).union m_out
          else m_out))
    (hpipe_len : ∀ t ∈ targets, (splitPendingByTyDag t.R_reg v_inner ty_in).2.length = (fs_t_of t).length)
    (hF_outer : F_abs' outerId = (F_abs outerId).take idx ++ fs_outer ++ (F_abs outerId).drop (idx + 1))
    (hF_pipe : ∀ t ∈ targets, F_abs' t.pipeId = F_abs t.pipeId ++ fs_t_of t)
    (hF_other : ∀ bid, bid ≠ outerId → (∀ t ∈ targets, bid ≠ t.pipeId) → F_abs' bid = F_abs bid)
    (hwire_perm : ∀ t ∈ targets,
      (((ectx.innerOut t.pipeId).filter
        (fun p => p.1 == env_exec.innerOrigin ℓ && t.R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome)).map
        (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).Perm
        (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) t.R_reg ty_in))
    (hdisj_out : ∀ t ∈ targets, ∀ A_p, Ω₂.findAbs? t.pipeId = some A_p →
      ∀ k ∈ (absOutKeys A_p ++
        (dagSplitPending_ectx_removeInner ectx (env_exec.innerOrigin ℓ) targets (some ty_in)).outWiresOf t.pipeId).map Prod.fst,
        k ∉ ((splitPendingByTyDag t.R_reg v_inner ty_in).2.flatMap absOutKeysOfEntry).map Prod.fst)
    (hcoh_fin : ProjSlotTyCoherent (updateAbsListMultiSplit Ω₂ targets v_inner ty_in))
    (hmut_fin : MutLoanSlotTyCoherent env L U (updateAbsListMultiSplit Ω₂ targets v_inner ty_in))
    (hsr_fin : SlotResEraseCoherent ctx slotRes L U (· ∈ (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).allLoans))
    (hloans_fin : ∀ ℓ' ∈ (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).allLoans,
      env_exec.innerOrigin ℓ' ∈ env_exec.usedOrigins)
    (hrelay : ∀ t ∈ targets, ∀ m_out : SlotValMap ctx,
      P_target t -∗
      WireSlotBag env ctx bridge L γt slotRes U
        (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) t.R_reg ty_in) m_out -∗
      |={⊤}=> InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U
        (splitPendingPostMap ctx (env_exec.innerOrigin ℓ) t.R_reg v_inner ty_in m_out)
        (splitPendingByTyDag t.R_reg v_inner ty_in).2 (fs_t_of t)) :
    let R_all := targets.flatMap SplitPendingTarget.R_reg
    let vo := (splitPendingByTyDag R_all v_inner ty_in).1
    let env_pa := env_exec.partialApplyKey outerId (.loan ℓ) ty_in a
    let env₁ := if vo.hasBorrows then
      env_pa.postMapBack outerId (fun m_out => (splitPendingOuterMap ctx R_all v_inner ty_in a).union m_out)
      else env_pa
    LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty_in a -∗
    P_outer -∗
    ([∗list] t ∈ targets, P_target t) -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω₁ env_exec -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U
      (dagSplitPending_ectx_removeInner ectx (env_exec.innerOrigin ℓ) targets (some ty_in)) edges F_abs'
      (updateAbsListMultiSplit Ω₂ targets v_inner ty_in)
      (targets.foldl (fun envAcc t =>
        envAcc.postMapBack t.pipeId (splitPendingPostMap ctx (env_exec.innerOrigin ℓ) t.R_reg v_inner ty_in))
        env₁) :=
  InterpAbsDag_splitPendingMutBorrowMulti a fs_outer fs_t_of P_outer P_target hne htargets_nd
    hloan huniqOuter hsplitOK hupd₂ hpipes hne_pre_suf houter_len hm_outer_disj hrel_a hrelay_outer
    hpipe_len hF_outer hF_pipe hF_other hwire_perm hdisj_out hcoh_fin hmut_fin hsr_fin hloans_fin hrelay

private example
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {Ω₁ Ω₂ : SymState} {env_exec : SymExecEnv ctx}
    {outerId pipeId : AbsId} {idx : Nat} {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {R_reg : List RegionVar} {A_pipe : RegionAbs} (a : ctx.carrier ty_in)
    (fs_outer fs_pipe : List AbsEntryFrac)
    (P_outer P_pipe : IProp GF)
    (hne : outerId ≠ pipeId)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in))
    (huniqOuter : Ω₁.UniqueAbsAt outerId)
    (hsplitOK : splitPendingArgOK R_reg v_inner ty_in = true)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (splitPendingByTy R_reg v_inner ty_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hne_pre_suf : ∀ A_o, Ω₁.findAbs? outerId = some A_o →
      ∀ p ∈ (A_o.entries.take idx ++ A_o.entries.drop (idx + 1)).flatMap absInKeysOfEntry,
        p.1 ≠ BackSlotKey.loan ℓ)
    (houter_len : ∀ outerEs,
      valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs →
      outerEs.length = fs_outer.length)
    (hm_outer_disj : ∀ A_o, Ω₁.findAbs? outerId = some A_o → ∀ outerEs,
      valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs →
      ∀ k ∈ ((A_o.entries.take idx ++ A_o.entries.drop (idx + 1)).flatMap absOutKeysOfEntry).map Prod.fst,
        k ∉ (outerEs.flatMap absOutKeysOfEntry).map Prod.fst)
    (hrel_a : SlotCarrierBridgeRel env ctx bridge ty_in a)
    (hrelay_outer : ∀ outerEs,
      valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 = some outerEs →
      ∀ m_out : SlotValMap ctx, P_outer -∗
        |={⊤}=> WireSlotBag env ctx bridge L γt slotRes U (outerEs.flatMap absOutKeysOfEntry)
          (if (splitPendingByTy R_reg v_inner ty_in).1.hasBorrows then
            (splitPendingOuterMap ctx R_reg v_inner ty_in a).union m_out
          else m_out))
    (hpipe_len : (splitPendingByTy R_reg v_inner ty_in).2.length = fs_pipe.length)
    (hF_outer : F_abs' outerId = (F_abs outerId).take idx ++ fs_outer ++ (F_abs outerId).drop (idx + 1))
    (hF_pipe : F_abs' pipeId = F_abs pipeId ++ fs_pipe)
    (hF_other : ∀ bid, bid ≠ outerId → bid ≠ pipeId → F_abs' bid = F_abs bid)
    (hwire_perm : (((ectx.innerOut pipeId).filter
      (fun p => p.1 == env_exec.innerOrigin ℓ && R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome)).map
      (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).Perm
      (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) R_reg ty_in))
    (hdisj_out : ∀ k ∈ (absOutKeys A_pipe ++
      (dagSplitPending_ectx_removeInner ectx (env_exec.innerOrigin ℓ) [{ pipeId, R_reg }] (some ty_in)).outWiresOf pipeId).map Prod.fst,
      k ∉ ((splitPendingByTy R_reg v_inner ty_in).2.flatMap absOutKeysOfEntry).map Prod.fst)
    (hcoh_fin : ProjSlotTyCoherent (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)))
    (hmut_fin : MutLoanSlotTyCoherent env L U (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)))
    (hsr_fin : SlotResEraseCoherent ctx slotRes L U (· ∈ (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)).allLoans))
    (hloans_fin : ∀ ℓ' ∈ (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)).allLoans,
      env_exec.innerOrigin ℓ' ∈ env_exec.usedOrigins)
    (hrelay : ∀ m_out : SlotValMap ctx,
      P_pipe -∗
      WireSlotBag env ctx bridge L γt slotRes U
        (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) R_reg ty_in) m_out -∗
      |={⊤}=> InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U
        (splitPendingPostMap ctx (env_exec.innerOrigin ℓ) R_reg v_inner ty_in m_out)
        (splitPendingByTy R_reg v_inner ty_in).2 fs_pipe) :
    let vo := (splitPendingByTy R_reg v_inner ty_in).1
    let env_pa := env_exec.partialApplyKey outerId (.loan ℓ) ty_in a
    let env₁ := if vo.hasBorrows then
      env_pa.postMapBack outerId (fun m_out => (splitPendingOuterMap ctx R_reg v_inner ty_in a).union m_out)
      else env_pa
    LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) ty_in a -∗
    P_outer -∗
    P_pipe -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω₁ env_exec -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U
      (dagSplitPending_ectx_removeInner ectx (env_exec.innerOrigin ℓ) [{ pipeId, R_reg }] (some ty_in)) edges F_abs'
      (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2))
      (env₁.postMapBack pipeId (splitPendingPostMap ctx (env_exec.innerOrigin ℓ) R_reg v_inner ty_in)) :=
  InterpAbsDag_splitPendingMutBorrow a fs_outer fs_pipe P_outer P_pipe hne
    hloan huniqOuter hsplitOK hupd₂ hpipe huniqPipe hne_pre_suf houter_len hm_outer_disj hrel_a hrelay_outer
    hpipe_len hF_outer hF_pipe hF_other hwire_perm hdisj_out hcoh_fin hmut_fin hsr_fin hloans_fin hrelay

end SilentCanaries

end Aeneas.IrisWP