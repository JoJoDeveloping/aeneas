/-
  Single-Wand DAG `StateRel` Pure & Split-Proj Core (`Aeneas.IrisWP.OwnStateDagStateRelCore`, split companion).

  Imports ONLY already-locked `Proofs.Aeneas.IrisWP.OwnStateDagCombinators` (transitively
  `OwnStateDagCore` / `OwnStateAbsBase` / `OwnStateSpecs` / `OwnStateCore` / `SemanticsITree`)
  and provides:
  - **Section 1 (`valToSymBRelay` Adapter)**:
      `OutputKeyDom_valToSymBRelay` and `OwnAbsDagEntry_valToSymBRelay`.
  - **Section 2 (`splitProjTuple`, `splitProjRegions`, & `splitProjAdt` Adapters)**:
      `OwnAbsDagEntry_splitProjTuple`, `OwnAbsDagEntry_splitProjRegions`,
      `SlotResEntry_splitProjAdtNone`, `SlotResEntry_splitProjAdtMergeFields`,
      `SlotResEntry_splitProjAdtExtractField`, `OwnAbsDagEntry_splitProjAdt`,
      plus `InterpAbsDag_splitProj{Tuple,Regions,Adt}`.
  - **Section 3 (`ToAbsBackSync` & `extractGiveBackSlotFromCarrier?_sound`)**:
      `extractGiveBackSlotFromCarrier?_sound`, `dsr_toAbsSymBMap`, `dsr_toAbsSymBMap_dom`,
      and `dsr_toAbsSymBMap_at_region` (`[P1-4]` Option A staged).
-/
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

/-! ## Section 1: `valToSymBRelay` Domain & Transfer (`OwnAbsDagEntry_valToSymBRelay`) -/

section ValToSymBRelayPure

variable {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}

private theorem dsr_map_attach_eq {α β : Type} (xs : List α) (f : α → β) :
    (xs.attach.map fun x => f x.1) = xs.map f := by
  induction xs with | nil => rfl | cons _ _ ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; exact congrArg _ ih

private theorem dsr_map_attach_snd_eq {α β γ : Type} (xs : List (α × β)) (f : β → γ) :
    (xs.attach.map fun ⟨⟨a, b⟩, _⟩ => (a, f b)) = xs.map fun (a, b) => (a, f b) := by
  induction xs with | nil => rfl | cons _ _ ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; exact congrArg _ ih

private theorem dsr_any_attach_eq {α : Type} (xs : List α) (p : α → Bool) :
    (xs.attach.any fun x => p x.1) = xs.any p := by
  induction xs with | nil => rfl | cons _ _ ih =>
    simp only [List.attach_cons, List.any_cons, List.any_map, Function.comp_def]; exact congrArg _ ih

private theorem dsr_filterMap_attach_eq {α β : Type} (xs : List α) (f : α → Option β) :
    (xs.attach.filterMap fun x => f x.1) = xs.filterMap f := by
  induction xs with | nil => rfl | cons x _ ih =>
    simp only [List.attach_cons, List.filterMap_cons, List.filterMap_map, Function.comp_def]
    cases f x <;> simp [ih]

private theorem dsr_filterMap_congr {α β : Type} {xs : List α} {f g : α → Option β}
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with | nil => rfl | cons x _ ih =>
    simp only [List.filterMap_cons, h x (.head _)]; cases g x <;> simp [ih fun y hy => h y (.tail _ hy)]

private theorem dsr_foldl_mem_dom {ctx : PolyTyCtx Eff krate fd} {α : Type}
    (xs : List α) (step : SlotValMap ctx → α → SlotValMap ctx) (P : BackSlotKey → Prop)
    (hstep : ∀ acc x, x ∈ xs → ∀ k, (step acc x k).isSome = true → (acc k).isSome = true ∨ P k) :
    ∀ (acc : SlotValMap ctx) (k : BackSlotKey),
      (xs.foldl step acc k).isSome = true → (acc k).isSome = true ∨ P k := by
  induction xs with
  | nil => intro _ _ hs; exact Or.inl hs
  | cons _ _ ih =>
    intro acc k hs; simp only [List.foldl_cons] at hs
    rcases ih (fun acc' y hy k' => hstep acc' y (.tail _ hy) k') _ k hs with h1 | hp
    · exact hstep acc _ (.head _) k h1
    · exact Or.inr hp

/-- Reachable mutable borrows visited by `relayValToSymBFull` and `ToAbs`. -/
def valReachableBorrowMut (ℓ : LLBC.Loan) : SymVal → Bool
  | .borrowMut ℓ' inner => (ℓ == ℓ') || valReachableBorrowMut ℓ inner
  | .box inner => valReachableBorrowMut ℓ inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; valReachableBorrowMut ℓ f
  | _ => false
termination_by v => sizeOf v

private theorem dsr_valReachableBorrowMut_hasBorrows {ℓ : LLBC.Loan} (v : SymVal) :
    valReachableBorrowMut ℓ v = true → v.hasBorrows = true := by
  intro h; induction v using SymVal.ind with
  | borrowMut _ _ => simp [SymVal.hasBorrows]
  | box _ ih => rw [valReachableBorrowMut.eq_def] at h; simpa [SymVal.hasBorrows] using ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [valReachableBorrowMut.eq_def] at h; dsimp only at h
    rw [dsr_any_attach_eq, List.any_eq_true] at h; rcases h with ⟨f, hf, hbf⟩
    rw [SymVal.hasBorrows.eq_def]; dsimp only; rw [dsr_any_attach_eq, List.any_eq_true]
    exact ⟨f, hf, ih f hf hbf⟩
  | _ => rw [valReachableBorrowMut.eq_def] at h; simp at h

private theorem dsr_vrbm_container {ℓ : LLBC.Loan} {fs : List SymVal} {f : SymVal}
    (hf : f ∈ fs) (h : valReachableBorrowMut ℓ f = true) :
    valReachableBorrowMut ℓ (.tuple fs) = true ∧
    (∀ id vid disc, valReachableBorrowMut ℓ (.variant id vid disc fs) = true) ∧
    (∀ ty, valReachableBorrowMut ℓ (.array ty fs) = true) ∧
    (∀ ty, valReachableBorrowMut ℓ (.slice ty fs) = true) := by
  have hm : (fs.attach.any fun x => valReachableBorrowMut ℓ x.1) = true := by
    rw [dsr_any_attach_eq, List.any_eq_true]; exact ⟨f, hf, h⟩
  exact ⟨by rw [valReachableBorrowMut.eq_def]; exact hm, fun _ _ _ => by rw [valReachableBorrowMut.eq_def]; exact hm,
    fun _ => by rw [valReachableBorrowMut.eq_def]; exact hm, fun _ => by rw [valReachableBorrowMut.eq_def]; exact hm⟩

theorem relayValToSymBFull_dom (opaqueAdts : List TypeDeclId) (ctx : PolyTyCtx Eff krate fd)
    (r : RegionVar) :
    ∀ (fuel : Nat) (ty : SymTy) (v : SymVal) (a : ctx.carrier ty) (acc : SlotValMap ctx)
      (k : BackSlotKey),
      (relayValToSymBFull opaqueAdts ctx r fuel ty v a acc k).isSome = true →
      (acc k).isSome = true ∨ ∃ ℓ, k = .loan ℓ ∧ valReachableBorrowMut ℓ v = true
  | 0, _, _, _, _, _, hs => Or.inl hs
  | fuel' + 1, ty, v, a, acc, k, hs => by
    cases ty with
    | ref ρ' inner kind =>
      cases kind with | Shared => exact Or.inl hs | Mut =>
        cases v with
        | borrowMut ℓ _ =>
          dsimp only [relayValToSymBFull] at hs; by_cases hρ : ρ' == r
          · simp only [hρ, ↓reduceIte] at hs; by_cases heq : k = .loan ℓ
            · subst heq; exact Or.inr ⟨ℓ, rfl, by simp [valReachableBorrowMut]⟩
            · simp only [SlotValMap.insert, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hs; exact Or.inl hs
          · simp only [hρ, Bool.false_eq_true, ↓reduceIte] at hs; exact Or.inl hs
        | _ => exact Or.inl hs
    | box inner =>
      cases v with
      | box v_in =>
        rcases relayValToSymBFull_dom opaqueAdts ctx r fuel' inner v_in _ acc k hs with h1 | ⟨ℓ, rfl, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨ℓ, rfl, by rw [valReachableBorrowMut.eq_def]; exact h2⟩
      | _ => exact Or.inl hs
    | pattern base _ => exact relayValToSymBFull_dom opaqueAdts ctx r fuel' base v _ acc k hs
    | array elem _ =>
      cases v with
      | array _ vs =>
        dsimp only [relayValToSymBFull] at hs
        refine dsr_foldl_mem_dom _ _ (fun k => ∃ ℓ, k = .loan ℓ ∧ valReachableBorrowMut ℓ (.array _ vs) = true)
          (fun acc' p hp k' h' => (relayValToSymBFull_dom opaqueAdts ctx r fuel' elem p.1 p.2 acc' k' h').elim Or.inl
            fun ⟨ℓ, heq, hrm⟩ => Or.inr ⟨ℓ, heq, (dsr_vrbm_container (List.of_mem_zip hp).1 hrm).2.2.1 _⟩) acc k hs
      | _ => exact Or.inl hs
    | slice elem =>
      cases v with
      | slice _ vs =>
        dsimp only [relayValToSymBFull] at hs
        refine dsr_foldl_mem_dom _ _ (fun k => ∃ ℓ, k = .loan ℓ ∧ valReachableBorrowMut ℓ (.slice _ vs) = true)
          (fun acc' p hp k' h' => (relayValToSymBFull_dom opaqueAdts ctx r fuel' elem p.1 p.2 acc' k' h').elim Or.inl
            fun ⟨ℓ, heq, hrm⟩ => Or.inr ⟨ℓ, heq, (dsr_vrbm_container (List.of_mem_zip hp).1 hrm).2.2.2 _⟩) acc k hs
      | _ => exact Or.inl hs
    | tuple _ =>
      cases v with
      | tuple vs =>
        dsimp only [relayValToSymBFull] at hs
        refine dsr_foldl_mem_dom _ _ (fun k => ∃ ℓ, k = .loan ℓ ∧ valReachableBorrowMut ℓ (.tuple vs) = true)
          (fun acc' p hp k' h' => by
            split at h'
            · exact (relayValToSymBFull_dom opaqueAdts ctx r fuel' p.1.1 p.1.2 _ acc' k' h').elim Or.inl
                fun ⟨ℓ, heq, hrm⟩ => Or.inr ⟨ℓ, heq, (dsr_vrbm_container (List.of_mem_zip (List.of_mem_zip hp).1).2 hrm).1⟩
            · exact Or.inl h') acc k hs
      | _ => exact Or.inl hs
    | adt _ _ _ _ _ =>
      cases v with
      | tuple fs =>
        dsimp only [relayValToSymBFull] at hs
        cases hst : _root_.Aeneas.Sym.structAdtFields? krate opaqueAdts _ _ _ _ _ ctx.aliasFuel with
        | none => rw [hst] at hs; exact Or.inl hs
        | some p =>
          rcases p with ⟨var?, fieldTys⟩; rw [hst] at hs
          cases var? with | some _ => exact Or.inl hs | none =>
            dsimp only at hs
            cases hunp : ctx.adtCodec.unpackStruct? _ _ _ _ _ fieldTys a with
            | none => rw [hunp] at hs; exact Or.inl hs
            | some _ =>
              rw [hunp] at hs
              refine dsr_foldl_mem_dom _ _ (fun k => ∃ ℓ, k = .loan ℓ ∧ valReachableBorrowMut ℓ (.tuple fs) = true)
                (fun acc' q hq k' h' => by
                  split at h'
                  · exact (relayValToSymBFull_dom opaqueAdts ctx r fuel' q.1.1 q.1.2 _ acc' k' h').elim Or.inl
                      fun ⟨ℓ, heq, hrm⟩ => Or.inr ⟨ℓ, heq, (dsr_vrbm_container (List.of_mem_zip (List.of_mem_zip hq).1).2 hrm).1⟩
                  · exact Or.inl h') acc k hs
      | variant _ _ _ fs =>
        dsimp only [relayValToSymBFull] at hs
        cases hen : enumAdtVariantFields? krate opaqueAdts _ _ _ _ _ _ (some _) ctx.aliasFuel with
        | none => rw [hen] at hs; exact Or.inl hs
        | some _ =>
          rw [hen] at hs; dsimp only at hs
          cases hunp : ctx.adtCodec.unpackVariant? _ _ _ _ _ a with
          | none => rw [hunp] at hs; exact Or.inl hs
          | some _ =>
            rw [hunp] at hs
            refine dsr_foldl_mem_dom _ _ (fun k => ∃ ℓ, k = .loan ℓ ∧ valReachableBorrowMut ℓ (.variant _ _ _ fs) = true)
              (fun acc' q hq k' h' => by
                split at h'
                · exact (relayValToSymBFull_dom opaqueAdts ctx r fuel' q.1.1 q.1.2 _ acc' k' h').elim Or.inl
                    fun ⟨ℓ, heq, hrm⟩ => Or.inr ⟨ℓ, heq, (dsr_vrbm_container (List.of_mem_zip (List.of_mem_zip hq).1).2 hrm).2.1 _ _ _⟩
                · exact Or.inl h') acc k hs
      | _ => exact Or.inl hs
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never | traitType _ _ => exact Or.inl hs

theorem relayValToSymBAtSlot_dom (opaqueAdts : List TypeDeclId) (ctx : PolyTyCtx Eff krate fd)
    (r : RegionVar) :
    ∀ (fuel : Nat) (ty : SymTy) (v : SymVal) (slotTy : SymTy) (a : ctx.carrier slotTy)
      (acc : SlotValMap ctx) (k : BackSlotKey),
      (relayValToSymBAtSlot opaqueAdts ctx r fuel ty v slotTy a acc k).isSome = true →
      (acc k).isSome = true ∨ ∃ ℓ, k = .loan ℓ ∧ valReachableBorrowMut ℓ v = true
  | 0, _, _, _, _, _, _, hs => Or.inl hs
  | fuel' + 1, ty, v, slotTy, a, acc, k, hs => by
    cases ty with
    | ref ρ' inner kind =>
      cases kind with | Shared => exact Or.inl hs | Mut =>
        cases v with
        | borrowMut ℓ _ =>
          dsimp only [relayValToSymBAtSlot] at hs; by_cases hρ : ρ' == r
          · simp only [hρ, ↓reduceIte] at hs; split at hs
            · by_cases heq : k = .loan ℓ
              · subst heq; exact Or.inr ⟨ℓ, rfl, by simp [valReachableBorrowMut]⟩
              · simp only [SlotValMap.insert, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hs; exact Or.inl hs
            · exact Or.inl hs
          · simp only [hρ, Bool.false_eq_true, ↓reduceIte] at hs; exact Or.inl hs
        | _ => exact Or.inl hs
    | box inner =>
      cases v with
      | box v_in =>
        exact (relayValToSymBAtSlot_dom opaqueAdts ctx r fuel' inner v_in slotTy a acc k hs).elim Or.inl
          fun ⟨ℓ, heq, h2⟩ => Or.inr ⟨ℓ, heq, by rw [valReachableBorrowMut.eq_def]; exact h2⟩
      | _ => exact Or.inl hs
    | pattern base _ => exact relayValToSymBAtSlot_dom opaqueAdts ctx r fuel' base v slotTy a acc k hs
    | array elem _ =>
      cases v with
      | array _ vs =>
        dsimp only [relayValToSymBAtSlot] at hs
        cases slotTy with
        | array t_s _ =>
          dsimp only at hs
          refine dsr_foldl_mem_dom _ _ (fun k => ∃ ℓ, k = .loan ℓ ∧ valReachableBorrowMut ℓ (.array _ vs) = true)
            (fun acc' p hp k' h' => (relayValToSymBAtSlot_dom opaqueAdts ctx r fuel' elem p.1 t_s p.2 acc' k' h').elim Or.inl
              fun ⟨ℓ, heq, hrm⟩ => Or.inr ⟨ℓ, heq, (dsr_vrbm_container (List.of_mem_zip hp).1 hrm).2.2.1 _⟩) acc k hs
        | _ => exact Or.inl hs
      | _ => exact Or.inl hs
    | slice elem =>
      cases v with
      | slice _ vs =>
        dsimp only [relayValToSymBAtSlot] at hs
        cases slotTy with
        | slice t_s =>
          dsimp only at hs
          refine dsr_foldl_mem_dom _ _ (fun k => ∃ ℓ, k = .loan ℓ ∧ valReachableBorrowMut ℓ (.slice _ vs) = true)
            (fun acc' p hp k' h' => (relayValToSymBAtSlot_dom opaqueAdts ctx r fuel' elem p.1 t_s p.2 acc' k' h').elim Or.inl
              fun ⟨ℓ, heq, hrm⟩ => Or.inr ⟨ℓ, heq, (dsr_vrbm_container (List.of_mem_zip hp).1 hrm).2.2.2 _⟩) acc k hs
        | _ => exact Or.inl hs
      | _ => exact Or.inl hs
    | tuple elems =>
      cases v with
      | tuple vs =>
        dsimp only [relayValToSymBAtSlot] at hs
        cases htk : takeSlotArgForTuple? ctx r elems slotTy a with
        | none => rw [htk] at hs; exact Or.inl hs
        | some _ =>
          rw [htk] at hs
          refine dsr_foldl_mem_dom _ _ (fun k => ∃ ℓ, k = .loan ℓ ∧ valReachableBorrowMut ℓ (.tuple vs) = true)
            (fun acc' p hp k' h' => (relayValToSymBAtSlot_dom opaqueAdts ctx r fuel' p.1.1 p.1.2 p.2.1 p.2.2 acc' k' h').elim Or.inl
              fun ⟨ℓ, heq, hrm⟩ => Or.inr ⟨ℓ, heq, (dsr_vrbm_container (List.of_mem_zip (List.mem_filter.mp (List.of_mem_zip hp).1).1).2 hrm).1⟩) acc k hs
      | _ => exact Or.inl hs
    | adt id rs ts cs trs =>
      dsimp only [relayValToSymBAtSlot] at hs
      by_cases hg : ((SymTy.adt id rs ts cs trs).giveBackSlotTy? [r]).isSome = true
      · simp only [hg, ↓reduceIte] at hs; split at hs
        · exact relayValToSymBFull_dom opaqueAdts ctx r fuel' (.adt id rs ts cs trs) v _ acc k hs
        · exact Or.inl hs
      · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte] at hs; exact Or.inl hs
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never | traitType _ _ => exact Or.inl hs

theorem valToSymBRelay_dom (opaqueAdts : List TypeDeclId) (ctx : PolyTyCtx Eff krate fd)
    (σ : SymId) (ty : SymTy) (v : SymVal) (m_in : SlotValMap ctx) (k : BackSlotKey) :
    (valToSymBRelay opaqueAdts ctx σ ty v m_in k).isSome = true →
    ∃ ℓ, k = .loan ℓ ∧ valReachableBorrowMut ℓ v = true := by
  intro hs; unfold valToSymBRelay at hs
  rcases dsr_foldl_mem_dom ty.projRegions _
      (fun k => ∃ ℓ, k = .loan ℓ ∧ valReachableBorrowMut ℓ v = true)
      (fun acc r _ k' h' => by
        cases hty : ty.giveBackSlotTy? [r] with
        | none => rw [hty] at h'; exact Or.inl h'
        | some ty_r =>
          rw [hty] at h'; dsimp only at h'; cases hm : m_in.getTyped? (.proj σ r) ty_r with
          | none => rw [hm] at h'; exact Or.inl h'
          | some a => rw [hm] at h'; exact relayValToSymBAtSlot_dom opaqueAdts ctx r 32 ty v ty_r a acc k' h')
      (SlotValMap.empty ctx) k hs with h0 | hres
  · simp [SlotValMap.empty] at h0
  · exact hres

mutual
  theorem ToAbs_reachableBorrowMut_mem_absOutKeys (opaqueAdts : List TypeDeclId) :
      ∀ {v : SymVal} {As : List RegionAbs} {ℓ : LLBC.Loan},
        ToAbs krate opaqueAdts v As → valReachableBorrowMut ℓ v = true →
        BackSlotKey.loan ℓ ∈ (As.flatMap absOutKeys).map Prod.fst
    | _, _, _, .empty hplain, h => by
      have hb := dsr_valReachableBorrowMut_hasBorrows _ h; simp [SymVal.hasNoLoansOrBorrows, hb] at hplain
    | _, _, _, .borrowFake _, h => by simp [valReachableBorrowMut] at h
    | _, _, _, .box hinner, h =>
      ToAbs_reachableBorrowMut_mem_absOutKeys opaqueAdts hinner (by rw [valReachableBorrowMut.eq_def] at h; exact h)
    | _, _, ℓ, .container (fs := fs) hfs hlist, h => by
      rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      · rw [valReachableBorrowMut.eq_def] at h; dsimp only at h; rw [dsr_any_attach_eq, List.any_eq_true] at h
        rcases h with ⟨f, hf, hbf⟩
        have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
        exact ToAbsList_reachableBorrowMut_mem_absOutKeys opaqueAdts f hlist hf hbf
    | _, _, _, .sharedBorrow _ _ _ _ _, h | _, _, _, .sharedLoan _ _ _ _ _ _, h
    | _, _, _, .mutLoan _ _ _ _ _, h | _, _, _, .symB _ _ _ _ _ _ _, h => by simp [valReachableBorrowMut] at h
    | _, _, ℓ, .mutBorrow aid regions ty hinner _ _ _, h => by
      simp only [valReachableBorrowMut, Bool.or_eq_true, beq_iff_eq] at h
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, absOutKeys,
        absOutKeysOfEntry, SymVal.absBorrowMutPointeeTy?, Option.toList_some,
        List.map_cons, List.map_nil, List.singleton_append, List.mem_cons]
      rcases h with rfl | h_in
      · exact Or.inl rfl
      · right; have hm := ToAbs_reachableBorrowMut_mem_absOutKeys opaqueAdts hinner h_in
        rw [List.mem_map] at hm ⊢; rcases hm with ⟨p, hp, hpeq⟩
        rw [List.mem_flatMap] at hp; rcases hp with ⟨B, hB, hpB⟩
        dsimp only [absOutKeys] at hpB; rw [List.mem_flatMap] at hpB; rcases hpB with ⟨e, he, hpe⟩
        exact ⟨p, List.mem_flatMap.mpr ⟨e, List.mem_flatMap.mpr ⟨B, hB, he⟩, hpe⟩, hpeq⟩
  termination_by v _ _ _ _ => sizeOf v
  decreasing_by
    all_goals (try subst_vars)
    all_goals simp_wf
    all_goals (try exact Nat.succ_pos _)
    all_goals omega

  theorem ToAbsList_reachableBorrowMut_mem_absOutKeys (opaqueAdts : List TypeDeclId) :
      ∀ {fs : List SymVal} {As : List RegionAbs} {ℓ : LLBC.Loan} (f : SymVal),
        ToAbsList krate opaqueAdts fs As → f ∈ fs → valReachableBorrowMut ℓ f = true →
        BackSlotKey.loan ℓ ∈ (As.flatMap absOutKeys).map Prod.fst
    | _, _, _, _, .nil, hf, _ => by cases hf
    | _, _, ℓ, f, .cons hd tl _, hf, h => by
      simp only [List.flatMap_append, List.map_append, List.mem_append]
      rcases List.mem_cons.mp hf with rfl | htl
      · exact Or.inl (ToAbs_reachableBorrowMut_mem_absOutKeys opaqueAdts hd h)
      · exact Or.inr (ToAbsList_reachableBorrowMut_mem_absOutKeys opaqueAdts f tl htl h)
  termination_by fs _ _ _ _ _ _ => sizeOf fs
  decreasing_by all_goals (simp_wf; all_goals try subst_vars; omega)
end

theorem OutputKeyDom_valToSymBRelay {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {v : SymVal} {As : List RegionAbs}
    (htoAbs : ToAbs krate opaqueAdts v As)
    (aid : AbsId) (regions : List RegionVar) (σ : SymId) (ty : SymTy) (m_in : SlotValMap ctx) :
    OutputKeyDom
      { id := aid, regions
        entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
      [] [] (valToSymBRelay opaqueAdts ctx σ ty v m_in) := by
  refine ⟨fun p c i hs => ?_, fun k _ hs => ?_⟩
  · obtain ⟨ℓ, heq, _⟩ := valToSymBRelay_dom opaqueAdts ctx σ ty v m_in (.edge p c i) hs; cases heq
  · obtain ⟨ℓ, rfl, hreach⟩ := valToSymBRelay_dom opaqueAdts ctx σ ty v m_in k hs
    have hm := ToAbs_reachableBorrowMut_mem_absOutKeys opaqueAdts htoAbs hreach
    refine List.mem_append_left _ ?_; simp only [List.append_nil]
    rw [List.mem_map] at hm ⊢; rcases hm with ⟨p, hp, hpeq⟩
    refine ⟨p, ?_, hpeq⟩
    dsimp only [absOutKeys] at hp ⊢; rw [List.flatMap_append]
    rw [List.mem_flatMap] at hp; rcases hp with ⟨B, hB, hpB⟩
    dsimp only [absOutKeys] at hpB; rw [List.mem_flatMap] at hpB; rcases hpB with ⟨e, he, hpe⟩
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, List.mem_flatMap.mpr ⟨B, hB, he⟩, hpe⟩)

end ValToSymBRelayPure

section ValToSymBRelayIris

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem dsr_absOutKeys_flatMap_eq (As : List RegionAbs) :
    (As.flatMap RegionAbs.entries).flatMap absOutKeysOfEntry = As.flatMap absOutKeys := by
  induction As with | nil => rfl | cons _ _ ih => simp only [List.flatMap_cons, List.flatMap_append, absOutKeys, ih]

private theorem dsr_interpAbsInEntries_projRegions (env : HiTypeEnv T GF Eff pc)
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) {U : LLBC.Loan → Option Nat}
    (m : SlotValMap ctx) (σ : SymId) (ty : SymTy) (rs : List RegionVar) :
    InterpAbsInEntries env ctx bridge L γt slotRes U m (rs.map fun r => AbsProjEntry.projLoans σ ty [r]) ⊣⊢@{IProp GF}
      [∗list] r ∈ rs, match ty.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m | none => iprop(emp) := by
  induction rs with
  | nil => simp only [List.map_nil, InterpAbsInEntries]; isplit <;> iintro _ <;> iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr <;> itrivial
  | cons _ _ ih =>
    simp only [List.map_cons, InterpAbsInEntries]
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)).trans (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).symm)
    refine BI.sep_congr ?_ ih; dsimp only [InterpAbsInEntry]
    exact (BigSepL.bigSepL_cons (PROP := IProp GF)).trans ((BI.sep_congr .rfl (BigSepL.bigSepL_nil (PROP := IProp GF))).trans BI.sep_emp)

/-- Complete `OwnAbsDagEntry` builder for `StateRelStepWithEnv.valToSymB`. -/
theorem OwnAbsDagEntry_valToSymBRelay {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ectx : EdgeResCtx ctx GF) (env_exec : SymExecEnv ctx) (edges : List (HandoffEdge ctx GF))
    (opaqueAdts : List TypeDeclId) (σ : SymId) (ty : SymTy) (v : SymVal)
    (As : List RegionAbs) (aid : AbsId) (regions : List RegionVar)
    (fs_as : List AbsEntryFrac) (held : IProp GF) (htoAbs : ToAbs krate opaqueAdts v As)
    (hlen_as : (As.flatMap RegionAbs.entries).length = fs_as.length)
    (hwo : ectx.outWiresOf aid = []) (hcons : ectx.consumers aid = []) (hexOut : edgesExtraOut edges aid = [])
    (hback : env_exec.backs aid = fun m_in => pure (valToSymBRelay opaqueAdts ctx σ ty v m_in))
    (htrans_wire : ∀ m_in : SlotValMap ctx, held -∗
      ([∗list] r ∈ ty.projRegions, match ty.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m_in | none => iprop(emp)) -∗
      WireSlotBag env ctx bridge L γt slotRes U (As.flatMap absOutKeys) (valToSymBRelay opaqueAdts ctx σ ty v m_in)) :
    let A : RegionAbs := { id := aid, regions, entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) }
    let fs := fs_as ++ List.replicate ty.projRegions.length .none
    held -∗ OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  intro A fs; have hlen : A.entries.length = fs.length := by dsimp only [A, fs]; simp [hlen_as]
  refine OwnAbsDagEntry_of_valToSymB env ctx bridge MSpecs L Γ Γ_symB S γt slotRes
    ectx env_exec edges opaqueAdts σ ty v A fs held hlen hwo hcons hexOut hback
    (OutputKeyDom_valToSymBRelay htoAbs aid regions σ ty) ?_
  intro m_in; iintro Hh Hin
  have h_eq : InterpAbsInEntries env ctx bridge L γt slotRes U m_in A.entries ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U m_in (As.flatMap RegionAbs.entries) ∗
      InterpAbsInEntries env ctx bridge L γt slotRes U m_in (ty.projRegions.map fun r => .projLoans σ ty [r]) := by
    dsimp only [A]; exact (BigSepL.bigSepL_append (PROP := IProp GF)).1
  icases h_eq $$ Hin with ⟨_, Hproj⟩
  ihave Hproj' := (dsr_interpAbsInEntries_projRegions env ctx bridge L γt slotRes m_in σ ty ty.projRegions).1 $$ Hproj
  ihave Hbag := htrans_wire m_in $$ Hh Hproj'
  iapply (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes
    (valToSymBRelay opaqueAdts ctx σ ty v m_in) A.entries fs hlen).2
  have h_out_keys : (A.entries.flatMap absOutKeysOfEntry) = As.flatMap absOutKeys := by
    dsimp only [A]; rw [List.flatMap_append, dsr_absOutKeys_flatMap_eq]
    have hnil : ((ty.projRegions.map fun r => AbsProjEntry.projLoans σ ty [r]).flatMap absOutKeysOfEntry) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro e he; rw [List.mem_map] at he; rcases he with ⟨_, _, rfl⟩; rfl
    rw [hnil, List.append_nil]
  rw [h_out_keys]; iexact Hbag

end ValToSymBRelayIris

/-! ## Section 2: `splitProjTuple`, `splitProjRegions`, & `splitProjAdt` Adapters -/

section SplitProjPure

variable {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}

mutual
  private theorem dsr_eraseSlotRegions_idem (tr : SymTraitRef) :
      tr.eraseSlotRegions.eraseSlotRegions = tr.eraseSlotRegions := by
    cases tr with
    | clause _ | selfId => simp [SymTraitRef.eraseSlotRegions]
    | parentClause b _ | itemClause b _ _ => simp [SymTraitRef.eraseSlotRegions, dsr_eraseSlotRegions_idem b]
    | traitImpl id rs ts cs trs =>
      simp only [SymTraitRef.eraseSlotRegions, dsr_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTraitRef.traitImpl id (rs.map fun _ => .erased) x cs)
        (List.map_congr_left fun t ht => have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs ts cs trs t ht; dsr_eraseSlotTy_idem t))
        (List.map_congr_left fun r hr => have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs ts cs trs r hr; dsr_eraseSlotRegions_idem r)
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.eraseSlotRegions, dsr_map_attach_snd_eq, List.map_map, Function.comp_def]; congr 1
      refine List.map_congr_left fun ⟨a, t⟩ ht => ?_
      have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      have : sizeOf t < 1 + tid + sizeOf assocTys := by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
      exact Prod.ext rfl (dsr_eraseSlotTy_idem t)
  termination_by sizeOf tr

  private theorem dsr_eraseSlotTy_idem (t : SymTy) : t.eraseSlotTy.eraseSlotTy = t.eraseSlotTy := by
    cases t with
    | scalar _ | fnDef _ _ | typeVar _ | never => simp [SymTy.eraseSlotTy]
    | tuple elems =>
      simp only [SymTy.eraseSlotTy, dsr_map_attach_eq, List.map_map, Function.comp_def]; congr 1
      exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; dsr_eraseSlotTy_idem e
    | array e _ | slice e | box e | ref _ e _ | rawPtr e _ | pattern e _ => simp [SymTy.eraseSlotTy, dsr_eraseSlotTy_idem e]
    | fnPtr inputs output =>
      simp only [SymTy.eraseSlotTy, dsr_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he =>
        have := @SymTy.mem_fnPtr_inputs_sizeOf_lt inputs output e he; dsr_eraseSlotTy_idem e)) (dsr_eraseSlotTy_idem output)
    | adt id rs ts cs trs =>
      simp only [SymTy.eraseSlotTy, dsr_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTy.adt id (rs.map fun _ => .erased) x cs)
        (List.map_congr_left fun e he => have := @SymTy.mem_adt_types_sizeOf_lt id rs ts cs trs e he; dsr_eraseSlotTy_idem e))
        (List.map_congr_left fun r hr => have := @SymTy.mem_adt_traitRefs_sizeOf_lt id rs ts cs trs r hr; dsr_eraseSlotRegions_idem r)
    | traitType tr _ => simp [SymTy.eraseSlotTy, dsr_eraseSlotRegions_idem tr]
  termination_by sizeOf t
end

theorem giveBackSlotTy?_eraseSlotTy :
    ∀ (R : List RegionVar) (ty ty_s : SymTy), ty.giveBackSlotTy? R = some ty_s → ty_s.eraseSlotTy = ty_s
  | _, .scalar _, _, h | _, .rawPtr _ _, _, h | _, .fnDef _ _, _, h | _, .fnPtr _ _, _, h
  | _, .typeVar _, _, h | _, .never, _, h | _, .traitType _ _, _, h | _, .ref _ _ .Shared, _, h => by
    simp [SymTy.giveBackSlotTy?] at h
  | R, .ref _ inner .Mut, _, h => by
    rw [SymTy.giveBackSlotTy?] at h; split at h
    · cases h; exact dsr_eraseSlotTy_idem inner
    · exact giveBackSlotTy?_eraseSlotTy R inner _ h
  | R, .box inner, _, h | R, .pattern inner _, _, h =>
    giveBackSlotTy?_eraseSlotTy R inner _ (by rw [SymTy.giveBackSlotTy?] at h; exact h)
  | R, .array elem len, _, h => by
    rw [SymTy.giveBackSlotTy?] at h; cases hg : elem.giveBackSlotTy? R with
    | none => rw [hg] at h; cases h
    | some t => rw [hg] at h; cases h; simp [SymTy.eraseSlotTy, giveBackSlotTy?_eraseSlotTy R elem t hg]
  | R, .slice elem, _, h => by
    rw [SymTy.giveBackSlotTy?] at h; cases hg : elem.giveBackSlotTy? R with
    | none => rw [hg] at h; cases h
    | some t => rw [hg] at h; cases h; simp [SymTy.eraseSlotTy, giveBackSlotTy?_eraseSlotTy R elem t hg]
  | R, .tuple elems, _, h => by
    rw [SymTy.giveBackSlotTy?] at h
    have hmem : ∀ t ∈ elems.attach.filterMap (fun ⟨e, _⟩ => e.giveBackSlotTy? R), t.eraseSlotTy = t := by
      intro t ht; rw [List.mem_filterMap] at ht; rcases ht with ⟨⟨e, he⟩, _, hg⟩
      have hsz : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact giveBackSlotTy?_eraseSlotTy R e t hg
    cases hts : elems.attach.filterMap (fun ⟨e, _⟩ => e.giveBackSlotTy? R) with
    | nil => rw [hts] at h; dsimp only [combineTupleBackTys] at h; cases h
    | cons x xs =>
      cases xs with
      | nil => rw [hts] at h; dsimp only [combineTupleBackTys] at h; cases h; exact hmem _ (hts ▸ .head _)
      | cons _ _ =>
        rw [hts] at h; dsimp only [combineTupleBackTys] at h; cases h; simp only [SymTy.eraseSlotTy, dsr_map_attach_eq]
        congr 1; exact (List.map_congr_left fun t ht => hmem t (hts ▸ ht)).trans (List.map_id _)
  | R, .adt id rs ts cs trs, _, h => by
    rw [SymTy.giveBackSlotTy?] at h; split at h
    · cases h; simp only [SymTy.eraseSlotTy, dsr_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTy.adt id (rs.map fun _ => .erased) x cs)
        (List.map_congr_left fun e he => have := @SymTy.mem_adt_types_sizeOf_lt id rs ts cs trs e he; dsr_eraseSlotTy_idem e))
        (List.map_congr_left fun r hr => have := @SymTy.mem_adt_traitRefs_sizeOf_lt id rs ts cs trs r hr; dsr_eraseSlotRegions_idem r)
    · cases h
termination_by _ ty _ => sizeOf ty
decreasing_by
  all_goals (try exact hsz)
  all_goals simp_wf
  all_goals omega

theorem giveBackSlotTy?_none_of_hasBorrows_false :
    ∀ (R : List RegionVar) (ty : SymTy), ty.hasBorrows = false → ty.giveBackSlotTy? R = none
  | _, .scalar _, _ | _, .rawPtr _ _, _ | _, .fnDef _ _, _ | _, .fnPtr _ _, _
  | _, .typeVar _, _ | _, .never, _ | _, .traitType _ _, _ | _, .ref _ _ .Shared, _ => by
    simp [SymTy.giveBackSlotTy?]
  | _, .ref _ _ .Mut, h => by simp [SymTy.hasBorrows] at h
  | R, .box inner, h | R, .pattern inner _, h => by
    rw [SymTy.giveBackSlotTy?]; exact giveBackSlotTy?_none_of_hasBorrows_false R inner (by simpa [SymTy.hasBorrows] using h)
  | R, .array elem _, h => by
    rw [SymTy.giveBackSlotTy?, giveBackSlotTy?_none_of_hasBorrows_false R elem (by simpa [SymTy.hasBorrows] using h)]; rfl
  | R, .slice elem, h => by
    rw [SymTy.giveBackSlotTy?, giveBackSlotTy?_none_of_hasBorrows_false R elem (by simpa [SymTy.hasBorrows] using h)]; rfl
  | R, .tuple elems, h => by
    rw [SymTy.hasBorrows, dsr_any_attach_eq, List.any_eq_false] at h
    have hnil : (elems.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? R) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact giveBackSlotTy?_none_of_hasBorrows_false R e (Bool.eq_false_iff.mpr (h e he))
    rw [SymTy.giveBackSlotTy?, hnil, combineTupleBackTys]
  | R, .adt id _ ts cs trs, h => by
    rw [SymTy.hasBorrows] at h
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff, dsr_any_attach_eq, List.any_eq_false] at h
    rcases h with ⟨⟨rfl, hts⟩, _⟩
    have hnil : (ts.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? R) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf (SymTy.adt id [] ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      exact giveBackSlotTy?_none_of_hasBorrows_false R e (Bool.eq_false_iff.mpr (hts e he))
    simp [SymTy.giveBackSlotTy?, hnil]
termination_by _ ty => sizeOf ty

theorem giveBackSlotTy?_none_of_containsRegion_false :
    ∀ (r : RegionVar) (ty : SymTy), ty.containsRegion r = false → ty.giveBackSlotTy? [r] = none
  | _, .scalar _, _ | _, .rawPtr _ _, _ | _, .fnDef _ _, _ | _, .fnPtr _ _, _
  | _, .typeVar _, _ | _, .never, _ | _, .traitType _ _, _ | _, .ref _ _ .Shared, _ => by
    simp [SymTy.giveBackSlotTy?]
  | r, .ref ρ' inner .Mut, h => by
    have hnot : r ∉ (SymTy.ref ρ' inner .Mut).allRegions := fun hm => by
      have hc := (SymTy.containsRegion_iff_mem_allRegions r _).mpr hm; rw [h] at hc; cases hc
    simp only [SymTy.allRegions, List.mem_cons, not_or] at hnot
    have hne : ρ' ≠ r := fun he => hnot.1 he.symm
    have h_in : inner.containsRegion r = false :=
      Bool.eq_false_iff.mpr fun hc => hnot.2 ((SymTy.containsRegion_iff_mem_allRegions r inner).mp hc)
    simp [SymTy.giveBackSlotTy?, hne, giveBackSlotTy?_none_of_containsRegion_false r inner h_in]
  | r, .box inner, h | r, .pattern inner _, h => by
    rw [SymTy.giveBackSlotTy?]
    exact giveBackSlotTy?_none_of_containsRegion_false r inner (by simpa [SymTy.containsRegion, SymTy.allRegions] using h)
  | r, .array elem _, h => by
    rw [SymTy.giveBackSlotTy?, giveBackSlotTy?_none_of_containsRegion_false r elem
      (by simpa [SymTy.containsRegion, SymTy.allRegions] using h)]; rfl
  | r, .slice elem, h => by
    rw [SymTy.giveBackSlotTy?, giveBackSlotTy?_none_of_containsRegion_false r elem
      (by simpa [SymTy.containsRegion, SymTy.allRegions] using h)]; rfl
  | r, .tuple elems, h => by
    have hnot : r ∉ (SymTy.tuple elems).allRegions := fun hm => by
      have hc := (SymTy.containsRegion_iff_mem_allRegions r (.tuple elems)).mpr hm; rw [h] at hc; cases hc
    simp only [SymTy.allRegions, List.mem_flatMap] at hnot
    have hnil : (elems.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact giveBackSlotTy?_none_of_containsRegion_false r e (Bool.eq_false_iff.mpr fun hc =>
        hnot ⟨⟨e, he⟩, List.mem_attach elems ⟨e, he⟩, (SymTy.containsRegion_iff_mem_allRegions r e).mp hc⟩)
    rw [SymTy.giveBackSlotTy?, hnil, combineTupleBackTys]
  | r, .adt id rs ts cs trs, h => by
    have hnot : r ∉ (SymTy.adt id rs ts cs trs).allRegions := fun hm => by
      have hc := (SymTy.containsRegion_iff_mem_allRegions r (.adt id rs ts cs trs)).mpr hm; rw [h] at hc; cases hc
    simp only [SymTy.allRegions, List.mem_append, List.mem_flatMap, not_or] at hnot
    have h_any : rs.any ([r].contains ·) = false := List.any_eq_false.mpr fun ρ hρ hc =>
      hnot.1.1 ((by simpa using hc : ρ = r) ▸ hρ)
    have hnil : (ts.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      exact giveBackSlotTy?_none_of_containsRegion_false r e (Bool.eq_false_iff.mpr fun hc =>
        hnot.1.2 ⟨⟨e, he⟩, List.mem_attach ts ⟨e, he⟩, (SymTy.containsRegion_iff_mem_allRegions r e).mp hc⟩)
    rw [SymTy.giveBackSlotTy?]; simp only [h_any, hnil, Bool.false_or, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
termination_by _ ty => sizeOf ty

theorem giveBackSlotTy?_tuple_unique (r : RegionVar) :
    ∀ (elems : List SymTy) (ft : SymTy),
      elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) = 1 →
      ft ∈ elems → ft.hasBorrows = true → ft.containsRegion r = true →
      (SymTy.tuple elems).giveBackSlotTy? [r] = ft.giveBackSlotTy? [r] := by
  have hnil_zero : ∀ xs : List SymTy, xs.countP (fun ty => ty.hasBorrows && ty.containsRegion r) = 0 →
      xs.filterMap (fun e => e.giveBackSlotTy? [r]) = [] := fun xs h0 => by
    rw [List.filterMap_eq_nil_iff]; intro e he
    have hc := List.countP_eq_zero.mp h0 e he; simp only [Bool.and_eq_true, not_and] at hc
    by_cases hb : e.hasBorrows = true
    · exact giveBackSlotTy?_none_of_containsRegion_false r e (Bool.eq_false_iff.mpr (hc hb))
    · exact giveBackSlotTy?_none_of_hasBorrows_false [r] e (Bool.eq_false_iff.mpr hb)
  intro elems ft hcnt hmem hb hc
  rw [SymTy.giveBackSlotTy?, dsr_filterMap_attach_eq]
  obtain ⟨pre, suf, rfl⟩ := List.mem_iff_append.mp hmem
  simp only [List.countP_append, List.countP_cons, hb, hc, Bool.and_self, ↓reduceIte] at hcnt
  simp only [List.filterMap_append, List.filterMap_cons, hnil_zero pre (by omega), hnil_zero suf (by omega), List.nil_append]
  cases ft.giveBackSlotTy? [r] <;> simp [combineTupleBackTys]

private theorem dsr_splitProjEntriesForTys_keys_perm (isLoan : Bool) (σ : SymId)
    (elems : List SymTy) (rs : List RegionVar)
    (hcp : rs.all (fun r => elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true) :
    ((rs.filterMap fun r =>
        ((elems.find? (fun ty => ty.hasBorrows && ty.containsRegion r)).bind
          (·.giveBackSlotTy? [r])).map fun τ_s => (BackSlotKey.proj σ r, τ_s))).Perm
      ((splitProjEntriesForTys isLoan σ rs elems).flatMap
        (if isLoan then absInKeysOfEntry else absOutKeysOfEntry)) := by
  have h_flat : ∀ (xs : List RegionVar),
      (∀ r ∈ xs, elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) = 1) →
      ((xs.filterMap fun r =>
          ((elems.find? (fun ty => ty.hasBorrows && ty.containsRegion r)).bind
            (·.giveBackSlotTy? [r])).map fun τ_s => (BackSlotKey.proj σ r, τ_s))).Perm
        ((splitProjEntriesForTys isLoan σ xs elems).flatMap
          (if isLoan then absInKeysOfEntry else absOutKeysOfEntry)) := by
    intro xs; induction xs with
    | nil =>
      intro _; simp only [List.filterMap_nil]
      rw [show (splitProjEntriesForTys isLoan σ [] elems).flatMap (if isLoan then absInKeysOfEntry else absOutKeysOfEntry) = [] from by
        rw [List.flatMap_eq_nil_iff]; intro e he
        simp only [splitProjEntriesForTys, List.mem_filterMap] at he
        rcases he with ⟨ft, _, hs⟩; split at hs <;> try contradiction
        rename_i hcond; simp at hcond]
    | cons r rs' ih =>
      intro hcp'
      have hcnt1 := hcp' r (.head _)
      obtain ⟨ft, hft, hcond⟩ := List.countP_pos_iff.mp (by rw [hcnt1]; decide)
      simp only [Bool.and_eq_true] at hcond; rcases hcond with ⟨hb, hcr⟩
      obtain ⟨elPre, elSuf, rfl⟩ := List.mem_iff_append.mp hft
      simp only [List.countP_append, List.countP_cons, hb, hcr, Bool.and_self, ↓reduceIte] at hcnt1
      have h0p : ∀ e ∈ elPre, (e.hasBorrows && e.containsRegion r) = false := fun e he => by
        cases hbc : e.hasBorrows && e.containsRegion r; rfl
        have := (List.countP_pos_iff (p := fun ty => ty.hasBorrows && SymTy.containsRegion r ty)).mpr ⟨e, he, hbc⟩; omega
      have h0s : ∀ e ∈ elSuf, (e.hasBorrows && e.containsRegion r) = false := fun e he => by
        cases hbc : e.hasBorrows && e.containsRegion r; rfl
        have := (List.countP_pos_iff (p := fun ty => ty.hasBorrows && SymTy.containsRegion r ty)).mpr ⟨e, he, hbc⟩; omega
      have hz : ∀ ys : List SymTy, (∀ e ∈ ys, (e.hasBorrows && e.containsRegion r) = false) →
          splitProjEntriesForTys isLoan σ (r :: rs') ys = splitProjEntriesForTys isLoan σ rs' ys := fun ys hys => by
        unfold splitProjEntriesForTys; refine dsr_filterMap_congr fun e he => ?_
        have hce := hys e he; by_cases hbe : e.hasBorrows = true
        · simp only [hbe, Bool.true_and] at hce; simp [hbe, hce]
        · simp [Bool.eq_false_iff.mpr hbe]
      have hfind : (elPre ++ ft :: elSuf).find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ft := by
        have hp_none : elPre.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = none := by
          rw [List.find?_eq_none]; intro e he hc; rw [h0p e he] at hc; cases hc
        rw [List.find?_append, hp_none, Option.none_or,
          @List.find?_cons_of_pos SymTy (fun ty => ty.hasBorrows && ty.containsRegion r) ft elSuf (by simp [hb, hcr])]
      have ih' := ih (fun r' hr' => hcp' r' (.tail _ hr'))
      have hpre_eq := hz elPre h0p; have hsuf_eq := hz elSuf h0s
      have hmid_filt : (r :: rs').filter (ft.containsRegion ·) = r :: rs'.filter (ft.containsRegion ·) := by simp [hcr]
      rw [show splitProjEntriesForTys isLoan σ (r :: rs') (elPre ++ ft :: elSuf) =
          splitProjEntriesForTys isLoan σ (r :: rs') elPre ++
          [if isLoan then .projLoans σ ft (r :: rs'.filter (ft.containsRegion ·))
            else .projBorrows σ ft (r :: rs'.filter (ft.containsRegion ·))] ++
          splitProjEntriesForTys isLoan σ (r :: rs') elSuf by
        simp only [splitProjEntriesForTys, List.filterMap_append, List.filterMap_cons, hmid_filt, hb]; cases isLoan <;> simp]
      rw [show splitProjEntriesForTys isLoan σ rs' (elPre ++ ft :: elSuf) =
          splitProjEntriesForTys isLoan σ rs' elPre ++
          (if !(rs'.filter (ft.containsRegion ·)).isEmpty then
            [if isLoan then .projLoans σ ft (rs'.filter (ft.containsRegion ·)) else .projBorrows σ ft (rs'.filter (ft.containsRegion ·))]
           else []) ++ splitProjEntriesForTys isLoan σ rs' elSuf by
        simp only [splitProjEntriesForTys, List.filterMap_append, List.filterMap_cons, hb]; cases (rs'.filter (ft.containsRegion ·)).isEmpty <;> simp] at ih'
      rw [List.flatMap_append, List.flatMap_append, hpre_eq, hsuf_eq]
      rw [List.flatMap_append, List.flatMap_append] at ih'
      have hmid_lhs : ([if isLoan then AbsProjEntry.projLoans σ ft (r :: rs'.filter (ft.containsRegion ·))
          else .projBorrows σ ft (r :: rs'.filter (ft.containsRegion ·))].flatMap (if isLoan then absInKeysOfEntry else absOutKeysOfEntry)) =
          (ft.giveBackSlotTy? [r]).toList.map (fun τ_s => (BackSlotKey.proj σ r, τ_s)) ++
          ((if !(rs'.filter (ft.containsRegion ·)).isEmpty then
            [if isLoan then AbsProjEntry.projLoans σ ft (rs'.filter (ft.containsRegion ·)) else .projBorrows σ ft (rs'.filter (ft.containsRegion ·))]
           else []).flatMap (if isLoan then absInKeysOfEntry else absOutKeysOfEntry)) := by
        cases isLoan <;> cases hne : (rs'.filter (ft.containsRegion ·)).isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          dsimp only [absOutKeysOfEntry]; rw [List.filterMap_cons]; cases ft.giveBackSlotTy? [r] <;> simp
        · have hnil : rs'.filter (ft.containsRegion ·) = [] := List.isEmpty_iff.mp hne
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, List.flatMap_cons, List.flatMap_nil, List.append_nil, hnil]
          dsimp only [absOutKeysOfEntry]; rw [List.filterMap_cons, List.filterMap_nil]; cases ft.giveBackSlotTy? [r] <;> simp
        · simp only [↓reduceIte, Bool.not_false, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          dsimp only [absInKeysOfEntry]; rw [List.filterMap_cons]; cases ft.giveBackSlotTy? [r] <;> simp
        · have hnil : rs'.filter (ft.containsRegion ·) = [] := List.isEmpty_iff.mp hne
          simp only [↓reduceIte, Bool.not_true, List.flatMap_cons, List.flatMap_nil, List.append_nil, hnil]
          dsimp only [absInKeysOfEntry]; rw [List.filterMap_cons, List.filterMap_nil]; cases ft.giveBackSlotTy? [r] <;> simp
      rw [hmid_lhs]
      have hperm_mid :
          ((splitProjEntriesForTys isLoan σ rs' elPre).flatMap (if isLoan then absInKeysOfEntry else absOutKeysOfEntry) ++
            ((ft.giveBackSlotTy? [r]).toList.map (fun τ_s => (BackSlotKey.proj σ r, τ_s)) ++
             (if !(rs'.filter (ft.containsRegion ·)).isEmpty then
               [if isLoan then AbsProjEntry.projLoans σ ft (rs'.filter (ft.containsRegion ·)) else .projBorrows σ ft (rs'.filter (ft.containsRegion ·))]
              else []).flatMap (if isLoan then absInKeysOfEntry else absOutKeysOfEntry)) ++
            (splitProjEntriesForTys isLoan σ rs' elSuf).flatMap (if isLoan then absInKeysOfEntry else absOutKeysOfEntry)).Perm
          ((ft.giveBackSlotTy? [r]).toList.map (fun τ_s => (BackSlotKey.proj σ r, τ_s)) ++
            ((splitProjEntriesForTys isLoan σ rs' elPre).flatMap (if isLoan then absInKeysOfEntry else absOutKeysOfEntry) ++
             (if !(rs'.filter (ft.containsRegion ·)).isEmpty then
               [if isLoan then AbsProjEntry.projLoans σ ft (rs'.filter (ft.containsRegion ·)) else .projBorrows σ ft (rs'.filter (ft.containsRegion ·))]
              else []).flatMap (if isLoan then absInKeysOfEntry else absOutKeysOfEntry) ++
             (splitProjEntriesForTys isLoan σ rs' elSuf).flatMap (if isLoan then absInKeysOfEntry else absOutKeysOfEntry))) := by
        simpa [List.append_assoc] using List.perm_append_comm_assoc _ _ _
      simp only [List.filterMap_cons, hfind, Option.bind_some]
      cases hgr : ft.giveBackSlotTy? [r] with
      | none =>
        simp only [Option.map_none]; refine ih'.trans ?_
        have hperm' := hperm_mid.symm; rw [hgr] at hperm'; simp
      | some τ_s =>
        simp only [Option.map_some]; refine (List.Perm.cons _ ih').trans ?_
        have hperm' := hperm_mid.symm; rw [hgr] at hperm'; simpa using hperm'
  exact h_flat rs (fun r hr => beq_iff_eq.mp (List.all_eq_true.mp hcp r hr))

private theorem dsr_splitProjTuple_keys_perm (isLoan : Bool) (σ : SymId)
    (elems : List SymTy) (rs : List RegionVar)
    (hcp : rs.all (fun r => elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true) :
    ((rs.filterMap fun r => ((SymTy.tuple elems).giveBackSlotTy? [r]).map fun τ_s => (BackSlotKey.proj σ r, τ_s))).Perm
      ((splitProjEntriesForTys isLoan σ rs elems).flatMap (if isLoan then absInKeysOfEntry else absOutKeysOfEntry)) := by
  have heq : (rs.filterMap fun r => ((SymTy.tuple elems).giveBackSlotTy? [r]).map fun τ_s => (BackSlotKey.proj σ r, τ_s)) =
      (rs.filterMap fun r => ((elems.find? (fun ty => ty.hasBorrows && ty.containsRegion r)).bind
        (·.giveBackSlotTy? [r])).map fun τ_s => (BackSlotKey.proj σ r, τ_s)) := by
    refine dsr_filterMap_congr fun r hr => ?_
    have hcnt := beq_iff_eq.mp (List.all_eq_true.mp hcp r hr)
    obtain ⟨ft, hft, hcond⟩ := List.countP_pos_iff.mp (by rw [hcnt]; decide)
    simp only [Bool.and_eq_true] at hcond
    have hfind : elems.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ft := by
      obtain ⟨elPre, elSuf, rfl⟩ := List.mem_iff_append.mp hft
      simp only [List.countP_append, List.countP_cons, hcond.1, hcond.2, Bool.and_self, ↓reduceIte] at hcnt
      have h0 : elPre.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = none := by
        rw [List.find?_eq_none]; intro e he hc
        have := (List.countP_pos_iff (p := fun ty => ty.hasBorrows && SymTy.containsRegion r ty)).mpr ⟨e, he, hc⟩; omega
      rw [List.find?_append, h0, Option.none_or,
        @List.find?_cons_of_pos SymTy (fun ty => ty.hasBorrows && ty.containsRegion r) ft elSuf (by simp [hcond])]
    rw [hfind, Option.bind_some, giveBackSlotTy?_tuple_unique r elems ft
      (beq_iff_eq.mp (List.all_eq_true.mp hcp r hr)) hft hcond.1 hcond.2]
  rw [heq]; exact dsr_splitProjEntriesForTys_keys_perm isLoan σ elems rs hcp

private theorem dsr_splitProjRegions_perm (rs R₁ R₂ : List RegionVar) (hrs : rs.Nodup)
    (hcond : (!R₁.isEmpty && !R₂.isEmpty && R₁.all (rs.contains ·) && R₂.all (rs.contains ·) &&
        R₁.all (fun r => !R₂.contains r) && rs.all (fun r => R₁.contains r || R₂.contains r) &&
        (R₁.eraseDups == R₁) && (R₂.eraseDups == R₂)) = true) :
    rs.Perm (R₁ ++ R₂) := by
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hR1⟩, hR2⟩, hdisj⟩, hcov⟩, he1⟩, he2⟩
  refine (List.perm_ext_iff_of_nodup hrs (List.nodup_append.mpr
      ⟨he1 ▸ nodup_eraseDups_local R₁, he2 ▸ nodup_eraseDups_local R₂, fun a ha b hb heq => by
        subst heq; exact absurd (List.contains_iff_mem.mpr hb) (by rw [hdisj a ha]; decide)⟩)).mpr fun r => ?_
  constructor
  · intro hr; have hc := hcov r hr; simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hc; exact List.mem_append.mpr hc
  · intro hm; rcases List.mem_append.mp hm with h1 | h2; exact List.contains_iff_mem.mp (hR1 r h1); exact List.contains_iff_mem.mp (hR2 r h2)

end SplitProjPure

section SplitProjIris

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem dsr_itree_pure_inj {α : Type} {a b : α}
    (h : (pure a : _root_.ITree.ITree (termE ⊕ₑ Eff) α) = pure b) : a = b := by
  have h1 := congrArg _root_.ITree.ITree.unfold h
  simpa [Pure.pure, _root_.ITree.unfold_ret] using h1

private theorem dsr_updateAbs_mem_iff (Ω : SymState) (aid : AbsId) (f : RegionAbs → RegionAbs) (B : RegionAbs) :
    B ∈ (Ω.updateAbs aid f).abs ↔
      (B ∈ Ω.abs ∧ B.id ≠ aid) ∨ ∃ A ∈ Ω.abs, A.id = aid ∧ f A = B := by
  dsimp only [SymState.updateAbs]; rw [List.mem_map]; constructor
  · rintro ⟨A, hA, rfl⟩
    by_cases h : A.id = aid
    · exact Or.inr ⟨A, hA, h, by simp [h]⟩
    · exact Or.inl ⟨by simp [h, hA], by simp [h]⟩
  · rintro (⟨hB, hne⟩ | ⟨A, hA, hid, rfl⟩)
    · exact ⟨B, hB, by simp [hne]⟩
    · exact ⟨A, hA, by simp [hid]⟩

private theorem dsr_wireSlotBag_perm {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) {U : LLBC.Loan → Option Nat}
    {ks₁ ks₂ : List (BackSlotKey × SymTy)} (hp : ks₁.Perm ks₂) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L γt slotRes U ks₁ m ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U ks₂ m :=
  ⟨(BigSepL.bigSepL_perm (PROP := IProp GF) hp).1, (BigSepL.bigSepL_perm (PROP := IProp GF) hp.symm).1⟩

private theorem dsr_ownAbsDagEntry_len {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx}
    {edges : List (HandoffEdge ctx GF)} {A : RegionAbs} {fs : List AbsEntryFrac} :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊢@{IProp GF}
      ⌜A.entries.length = fs.length⌝ ∗
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs := by
  unfold OwnAbsDagEntry InterpAbsDagWand; iintro ⟨%held, Hh, %hl, Hw⟩
  isplitr; · ipureintro; exact hl
  iexists held; isplitl [Hh]; · iexact Hh
  isplitr; · ipureintro; exact hl
  iexact Hw

theorem dsr_interpAbsDag_peek_pure {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx} :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ⌜EdgeResCtxWF Ω ectx ∧ HandoffEdgesWF Ω edges ∧ HiEnvEraseCoherent env ctx bridge ∧
       ProjSlotTyCoherent Ω ∧ MutLoanSlotTyCoherent env L U Ω ∧
       SlotResEraseCoherent ctx slotRes L U (· ∈ Ω.allLoans) ∧
       (∀ aid, Ω.AbsIdFresh aid → env_exec.backs aid = fun _ => pure (SlotValMap.empty ctx)) ∧
       (∀ ℓ ∈ Ω.allLoans, env_exec.innerOrigin ℓ ∈ env_exec.usedOrigins) ∧
       (∀ A ∈ Ω.abs, ∀ o r τ, (o, r, τ) ∈ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id → o ∈ env_exec.usedOrigins) ∧
       (∀ A ∈ Ω.abs, ∀ k ∈ ectx.retiredWires A.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env_exec.usedOrigins)⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec := by
  unfold InterpAbsDag; iintro ⟨#%hp, Hlist⟩
  isplitr; · ipureintro; exact hp
  isplitr; · ipureintro; exact hp
  iexact Hlist

private theorem dsr_ownAbsDagEntry_replace_perm {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx}
    {edges : List (HandoffEdge ctx GF)} {A : RegionAbs} {fs : List AbsEntryFrac}
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hes : A.entries = pre ++ [e] ++ suf)
    (hpin : (absInKeysOfEntry e).Perm (repl.flatMap absInKeysOfEntry))
    (hpout : (absOutKeysOfEntry e).Perm (repl.flatMap absOutKeysOfEntry)) :
    let A' := { A with entries := pre ++ repl ++ suf }
    let fs' := fs.take pre.length ++ List.replicate repl.length .none ++ fs.drop (pre.length + 1)
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A' fs' := by
  intro A' fs'; unfold OwnAbsDagEntry InterpAbsDagWand
  iintro ⟨%held, Hh, %hlen, Hwand⟩
  have hlen' : A'.entries.length = fs'.length := by
    dsimp only [A', fs']; rw [hes] at hlen; simp only [List.length_append, List.length_singleton,
      List.length_replicate, List.length_take, List.length_drop] at hlen ⊢; omega
  have hperm_in : (A'.entries.flatMap absInKeysOfEntry).Perm (A.entries.flatMap absInKeysOfEntry) := by
    dsimp only [A']; rw [hes]; simp only [List.append_assoc, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact .append_left _ (.append_right _ hpin.symm)
  have hperm_out : (A.entries.flatMap absOutKeysOfEntry).Perm (A'.entries.flatMap absOutKeysOfEntry) := by
    dsimp only [A']; rw [hes]; simp only [List.append_assoc, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact .append_left _ (.append_right _ hpout)
  iexists held; isplitl [Hh]; · iexact Hh
  isplitr; · ipureintro; exact hlen'
  iintro %m_in %TermPost %Ψ Hh Hpool Hin Hwin Hpar HexIn Hwp
  have h_in_eq : InterpAbsInEntries env ctx bridge L γt slotRes U m_in A'.entries ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U m_in A.entries :=
    (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in A'.entries).1.trans
      ((dsr_wireSlotBag_perm env ctx bridge L γt slotRes hperm_in m_in).1.trans
        (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in A.entries).2)
  ihave Hin' := h_in_eq $$ Hin
  imod Hwand $$ %m_in %TermPost %Ψ Hh Hpool Hin' Hwin Hpar HexIn Hwp with ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
  imodintro; iexists m_out; isplitr
  · ipureintro; refine OutputKeyDom_mono (A := A) (A' := A') rfl (fun k hk => ?_) hdom
    simp only [List.map_append, List.mem_append, List.mem_map] at hk ⊢
    rcases hk with (⟨p, hp, rfl⟩ | h) | hr
    · exact Or.inl (Or.inl ⟨p, hperm_out.subset hp, rfl⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr hr
  isplitl [Hpool']; · iexact Hpool'
  isplitl [Hout]
  · iapply (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A'.entries fs' hlen').2
    iapply (dsr_wireSlotBag_perm env ctx bridge L γt slotRes hperm_out m_out).1
    iapply (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries fs hlen).1; iexact Hout
  iframe Hwout Hcons HexOut Hψ

/-- `OwnAbsDagEntry` adapter for `StateRelStep.splitProjTuple`. -/
theorem OwnAbsDagEntry_splitProjTuple {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx}
    {edges : List (HandoffEdge ctx GF)} {A : RegionAbs} {fs : List AbsEntryFrac}
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hes : A.entries = pre ++ [e] ++ suf) (hsplit : splitProjTupleEntry? e = some repl) :
    let A' := { A with entries := pre ++ repl ++ suf }
    let fs' := fs.take pre.length ++ List.replicate repl.length .none ++ fs.drop (pre.length + 1)
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A' fs' := by
  have hperms : (absInKeysOfEntry e).Perm (repl.flatMap absInKeysOfEntry) ∧
      (absOutKeysOfEntry e).Perm (repl.flatMap absOutKeysOfEntry) := by
    cases e with
    | projLoans σ ty rs =>
      cases ty with
      | tuple elems =>
        dsimp only [splitProjTupleEntry?] at hsplit
        by_cases hcp : rs.all (fun r => elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true
        · simp only [hcp, ↓reduceIte, Option.some.injEq] at hsplit; subst hsplit
          refine ⟨dsr_splitProjTuple_keys_perm true σ elems rs hcp, ?_⟩
          rw [show (splitProjEntriesForTys true σ rs elems).flatMap absOutKeysOfEntry = [] from by
            rw [List.flatMap_eq_nil_iff]; intro x hx; simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
            rcases hx with ⟨_, _, hs⟩; split at hs; cases hs; rfl; cases hs]
          simp [absOutKeysOfEntry]
        · simp [hcp] at hsplit
      | _ => dsimp only [splitProjTupleEntry?] at hsplit; cases hsplit
    | projBorrows σ ty rs =>
      cases ty with
      | tuple elems =>
        dsimp only [splitProjTupleEntry?] at hsplit
        by_cases hcp : rs.all (fun r => elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true
        · simp only [hcp, ↓reduceIte, Option.some.injEq] at hsplit; subst hsplit
          refine ⟨?_, dsr_splitProjTuple_keys_perm false σ elems rs hcp⟩
          rw [show (splitProjEntriesForTys false σ rs elems).flatMap absInKeysOfEntry = [] from by
            rw [List.flatMap_eq_nil_iff]; intro x hx; simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
            rcases hx with ⟨_, _, hs⟩; split at hs; cases hs; rfl; cases hs]
          simp [absInKeysOfEntry]
        · simp [hcp] at hsplit
      | _ => dsimp only [splitProjTupleEntry?] at hsplit; cases hsplit
    | _ => dsimp only [splitProjTupleEntry?] at hsplit; cases hsplit
  exact dsr_ownAbsDagEntry_replace_perm pre e repl suf hes hperms.1 hperms.2

/-- `OwnAbsDagEntry` adapter for `StateRelStep.splitProjRegions`. -/
theorem OwnAbsDagEntry_splitProjRegions {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {env_exec : SymExecEnv ctx}
    {edges : List (HandoffEdge ctx GF)} {A : RegionAbs} {fs : List AbsEntryFrac}
    (R₁ R₂ : List RegionVar) (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hes : A.entries = pre ++ [e] ++ suf) (hrs_nd : e.regions.Nodup)
    (hsplit : splitProjRegionsEntry? R₁ R₂ e = some repl) :
    let A' := { A with entries := pre ++ repl ++ suf }
    let fs' := fs.take pre.length ++ List.replicate repl.length .none ++ fs.drop (pre.length + 1)
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A' fs' := by
  have hperms : (absInKeysOfEntry e).Perm (repl.flatMap absInKeysOfEntry) ∧
      (absOutKeysOfEntry e).Perm (repl.flatMap absOutKeysOfEntry) := by
    cases e with
    | projLoans σ ty rs =>
      dsimp only [splitProjRegionsEntry?] at hsplit; split at hsplit <;> try cases hsplit
      rename_i hcond; refine ⟨?_, by simp [absOutKeysOfEntry]⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, absInKeysOfEntry, ← List.filterMap_append]
      exact (dsr_splitProjRegions_perm rs R₁ R₂ hrs_nd hcond).filterMap _
    | projBorrows σ ty rs =>
      dsimp only [splitProjRegionsEntry?] at hsplit; split at hsplit <;> try cases hsplit
      rename_i hcond; refine ⟨by simp [absInKeysOfEntry], ?_⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, absOutKeysOfEntry, ← List.filterMap_append]
      exact (dsr_splitProjRegions_perm rs R₁ R₂ hrs_nd hcond).filterMap _
    | _ => dsimp only [splitProjRegionsEntry?] at hsplit; cases hsplit
  exact dsr_ownAbsDagEntry_replace_perm pre e repl suf hes hperms.1 hperms.2

private theorem dsr_updateAbsEntries_eq_updateAbs_const (Ω : SymState) {A : RegionAbs}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id) (es : List AbsProjEntry) :
    Ω.updateAbsEntries A.id es = Ω.updateAbs A.id (fun _ => { A with entries := es }) := by
  rw [SymState.updateAbsEntries_eq_updateAbs]; dsimp only [SymState.updateAbs]; congr 1
  exact List.map_congr_left fun B hB => by
    by_cases h : B.id = A.id
    · simp only [h, beq_self_eq_true, ↓reduceIte, RegionAbs.withEntries]
      have hm := List.mem_of_find?_eq_some hA
      by_cases hne : B = A
      · subst hne; rfl
      · exfalso; obtain ⟨p₁, s₁, h1⟩ := List.mem_iff_append.mp hm
        have hBm : B ∈ p₁ ++ s₁ := by
          have := h1 ▸ hB; simp only [List.mem_append, List.mem_cons] at this ⊢
          rcases this with h0 | rfl | h0; exact Or.inl h0; exact absurd rfl hne; exact Or.inr h0
        have hp := (List.countP_pos_iff (p := fun X => X.id == A.id)).mpr ⟨B, hBm, by rw [h]; exact beq_self_eq_true _⟩
        rw [List.countP_append] at hp; have hu := huniq; unfold SymState.UniqueAbsAt at hu
        simp only [h1, List.countP_append, List.countP_cons, beq_self_eq_true, ↓reduceIte] at hu; omega
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]

private theorem dsr_mutLoanSlotTyCoherent_updateEntries
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω : SymState} {aid : AbsId} {A : RegionAbs} (hA : Ω.findAbs? aid = some A)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hes : A.entries = pre ++ [e] ++ suf)
    (hrepl_no : ∀ e' ∈ repl, ∀ ℓ v,
      e' ≠ .borrowMut ℓ v ∧ (∀ ty, e' ≠ .loanMut ℓ ty) ∧ (∀ s, e' ≠ .loanShr ℓ s))
    (hmut : MutLoanSlotTyCoherent env L U Ω) :
    MutLoanSlotTyCoherent env L U (Ω.updateAbs aid (fun _ => { A with entries := pre ++ repl ++ suf })) := by
  have hhas : ∀ ℓ ty, hasLoanMutAt (Ω.updateAbs aid (fun _ => { A with entries := pre ++ repl ++ suf })) ℓ ty →
      hasLoanMutAt Ω ℓ ty := fun ℓ ty hm => by
    rcases hm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, eb, heb, hsub⟩
    · exact Or.inl ⟨x, v, hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
    · rw [dsr_updateAbs_mem_iff] at hB
      rcases hB with ⟨hB, _⟩ | ⟨_, _, _, rfl⟩
      · exact Or.inr (Or.inr ⟨B, hB, eb, heb, hsub⟩)
      · dsimp only at heb; refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hA, eb, ?_, hsub⟩); rw [hes]
        rcases List.mem_append.mp heb with h1 | hsuf
        · rcases List.mem_append.mp h1 with hpre | hr
          · exact List.mem_append_left _ (List.mem_append_left _ hpre)
          · exfalso; have hno := hrepl_no eb hr
            rcases hsub with rfl | ⟨ℓ', w, rfl, _⟩ | ⟨ℓ', w, rfl, _⟩
            · exact (hno ℓ (.bool false)).2.1 ty rfl
            · exact (hno ℓ' w).1 rfl
            · exact (hno ℓ' w).2.2 w rfl
        · exact List.mem_append_right _ hsuf
  intro A₁ hA₁ e₁ he₁ ℓ v he hv
  have hex : ∃ A₀ ∈ Ω.abs, e₁ ∈ A₀.entries := by
    rw [dsr_updateAbs_mem_iff] at hA₁; rcases hA₁ with ⟨h1, _⟩ | ⟨_, _, _, rfl⟩
    · exact ⟨A₁, h1, he₁⟩
    · dsimp only at he₁; refine ⟨A, List.mem_of_find?_eq_some hA, ?_⟩; rw [hes]
      rcases List.mem_append.mp he₁ with h1 | hsuf
      · rcases List.mem_append.mp h1 with hpre | hr; exact List.mem_append_left _ (List.mem_append_left _ hpre)
        exact absurd he (hrepl_no e₁ hr ℓ v).1
      · exact List.mem_append_right _ hsuf
  rcases hex with ⟨A₀, hA₀, he₀⟩
  obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut A₀ hA₀ e₁ he₀ ℓ v he hv
  refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty (hhas ℓ ty hty)⟩
  unfold loanMutEraseTyCompat at hcomp ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
  refine ⟨hcomp.1, fun B hB e_b he_b => ?_⟩
  rw [dsr_updateAbs_mem_iff] at hB; rcases hB with ⟨hB, _⟩ | ⟨_, _, _, rfl⟩
  · exact hcomp.2 B hB e_b he_b
  · dsimp only at he_b
    have he_orig : e_b ∈ A.entries → _ := fun hm => hcomp.2 A (List.mem_of_find?_eq_some hA) e_b hm
    rcases List.mem_append.mp he_b with h1 | hsuf
    · rcases List.mem_append.mp h1 with hpre | hr
      · exact he_orig (hes ▸ List.mem_append_left _ (List.mem_append_left _ hpre))
      · have hno := hrepl_no e_b hr
        cases e_b <;> try rfl
        · exact absurd rfl ((hno _ (.bool false)).2.1 _)
        · exact absurd rfl (hno _ _).1
        · exact absurd rfl ((hno _ (.bool false)).2.2 _)
    · exact he_orig (hes ▸ List.mem_append_right _ hsuf)

private theorem dsr_loansInAbs_updateProj_subset {A : RegionAbs}
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hes : A.entries = pre ++ [e] ++ suf) (hrepl : ∀ e' ∈ repl, loansInAbsEntry e' = []) :
    ∀ ℓ ∈ loansInAbs { A with entries := pre ++ repl ++ suf }, ℓ ∈ loansInAbs A := fun ℓ hℓ => by
  simp only [loansInAbs, List.mem_flatMap] at hℓ ⊢; rcases hℓ with ⟨x, hx, hl⟩
  rcases List.mem_append.mp hx with h1 | hsuf
  · rcases List.mem_append.mp h1 with hpre | hr; exact ⟨x, hes ▸ List.mem_append_left _ (List.mem_append_left _ hpre), hl⟩
    rw [hrepl x hr] at hl; cases hl
  · exact ⟨x, hes ▸ List.mem_append_right _ hsuf, hl⟩

private theorem dsr_allLoans_updateProj_subset {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (pre : List AbsProjEntry) (e : AbsProjEntry)
    (repl suf : List AbsProjEntry) (hes : A.entries = pre ++ [e] ++ suf)
    (hrepl : ∀ e' ∈ repl, loansInAbsEntry e' = []) :
    ∀ ℓ ∈ (Ω.updateAbs aid (fun _ => { A with entries := pre ++ repl ++ suf })).allLoans, ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
  rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
  rcases hℓ with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hst | ⟨B, hB, hb⟩
  · exact Or.inl ⟨x, v, hx, hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
  · exact Or.inr (Or.inr (Or.inl hst))
  · rw [dsr_updateAbs_mem_iff] at hB; rcases hB with ⟨hB, _⟩ | ⟨_, _, _, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨B, hB, hb⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hA,
        (mem_loansInAbs_iff ℓ A).mp (dsr_loansInAbs_updateProj_subset pre e repl suf hes hrepl ℓ ((mem_loansInAbs_iff ℓ _).mpr hb))⟩))

private theorem dsr_interpAbsDag_splitProj_focus {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec env' : SymExecEnv ctx} {A : RegionAbs}
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf)
    (hrepl_proj : ∀ e' ∈ repl, ∃ σ ty rs, e' = .projLoans σ ty rs ∨ e' = .projBorrows σ ty rs)
    (hcoh_of : ProjSlotTyCoherent Ω →
      ProjSlotTyCoherent (Ω.updateAbs A.id (fun _ => { A with entries := pre ++ repl ++ suf })))
    (hused : ∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins)
    (hio_eq : ∀ ℓ, env'.innerOrigin ℓ = env_exec.innerOrigin ℓ)
    (hbacks : ∀ bid, bid ≠ A.id → env'.backs bid = env_exec.backs bid)
    (hent : EdgeResScoped ectx → (∀ ed ∈ edges, HandoffEdgeScoped ed) →
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A (F_abs A.id) ⊢@{IProp GF}
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env' edges
          { A with entries := pre ++ repl ++ suf }
          ((F_abs A.id).take pre.length ++ List.replicate repl.length .none ++ (F_abs A.id).drop (pre.length + 1))) :
    let fs' := (F_abs A.id).take pre.length ++ List.replicate repl.length .none ++ (F_abs A.id).drop (pre.length + 1)
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges
        (fun id => if id == A.id then fs' else F_abs id)
        (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)) env' := by
  intro fs'
  have hrepl_no : ∀ e' ∈ repl, ∀ ℓ v,
      e' ≠ .borrowMut ℓ v ∧ (∀ ty, e' ≠ .loanMut ℓ ty) ∧ (∀ s, e' ≠ .loanShr ℓ s) := fun e' he' _ _ => by
    rcases hrepl_proj e' he' with ⟨_, _, _, rfl | rfl⟩ <;> exact ⟨by simp, fun _ => by simp, fun _ => by simp⟩
  have hrepl_loans : ∀ e' ∈ repl, loansInAbsEntry e' = [] := fun e' he' => by
    rcases hrepl_proj e' he' with ⟨_, _, _, rfl | rfl⟩ <;> rfl
  rw [dsr_updateAbsEntries_eq_updateAbs_const Ω hA huniq (pre ++ repl ++ suf)]
  refine (dsr_interpAbsDag_peek_pure (GF := GF)).trans ?_
  iintro ⟨%⟨hwf_c, hwf_e, _, hcoh, hmut, _, _, hio, _, _⟩, Hdag⟩
  icases (InterpAbsDag_focus_abs_update_F hA huniq) $$ Hdag with ⟨HA, Hw⟩
  ihave HA' := (hent hwf_c.2.1 (fun ed hed => (hwf_e ed hed).1)) $$ HA
  have hio' : ∀ ℓ ∈ (Ω.updateAbs A.id (fun _ => { A with entries := pre ++ repl ++ suf })).allLoans,
      env'.innerOrigin ℓ ∈ env'.usedOrigins := fun ℓ hℓ => by
    rw [hio_eq]; exact hused _ (hio ℓ (dsr_allLoans_updateProj_subset hA pre e repl suf hes hrepl_loans ℓ hℓ))
  ihave Hfin := Hw $$ %{ A with entries := pre ++ repl ++ suf } %fs' %env'
  iapply Hfin
  · ipureintro; exact ⟨rfl, rfl, hcoh_of hcoh, dsr_mutLoanSlotTyCoherent_updateEntries hA pre e repl suf hes hrepl_no hmut,
      fun ℓ hℓ => (mem_allLoans_iff_containsLoan Ω ℓ).mpr
        (Or.inr (Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hA,
          (mem_loansInAbs_iff ℓ A).mp (dsr_loansInAbs_updateProj_subset pre e repl suf hes hrepl_loans ℓ hℓ)⟩))),
      hio', hused, hbacks⟩
  · iexact HA'

/-- `InterpAbsDag` adapter for `StateRelStep.splitProjTuple`. -/
theorem InterpAbsDag_splitProjTuple {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx} {A : RegionAbs}
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hsplit : splitProjTupleEntry? e = some repl)
    (hcoh' : ProjSlotTyCoherent (Ω.updateAbsEntries A.id (pre ++ repl ++ suf))) :
    let fs' := (F_abs A.id).take pre.length ++ List.replicate repl.length .none ++ (F_abs A.id).drop (pre.length + 1)
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges
        (fun id => if id == A.id then fs' else F_abs id)
        (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)) env_exec := by
  have hrepl_proj : ∀ e' ∈ repl, ∃ σ ty rs, e' = .projLoans σ ty rs ∨ e' = .projBorrows σ ty rs := by
    intro e' he'
    have hex : ∃ isLoan σ rs elems, repl = splitProjEntriesForTys isLoan σ rs elems := by
      cases e with
      | projLoans σ ty rs =>
        cases ty with
        | tuple elems =>
          dsimp only [splitProjTupleEntry?] at hsplit
          by_cases hcp : rs.all (fun r => elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true
          · simp only [hcp, ↓reduceIte, Option.some.injEq] at hsplit; exact ⟨true, σ, rs, elems, hsplit.symm⟩
          · simp [hcp] at hsplit
        | _ => dsimp only [splitProjTupleEntry?] at hsplit; cases hsplit
      | projBorrows σ ty rs =>
        cases ty with
        | tuple elems =>
          dsimp only [splitProjTupleEntry?] at hsplit
          by_cases hcp : rs.all (fun r => elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true
          · simp only [hcp, ↓reduceIte, Option.some.injEq] at hsplit; exact ⟨false, σ, rs, elems, hsplit.symm⟩
          · simp [hcp] at hsplit
        | _ => dsimp only [splitProjTupleEntry?] at hsplit; cases hsplit
      | _ => dsimp only [splitProjTupleEntry?] at hsplit; cases hsplit
    rcases hex with ⟨isLoan, σ, rs, elems, rfl⟩
    simp only [splitProjEntriesForTys, List.mem_filterMap] at he'
    rcases he' with ⟨ty, _, hs⟩; split at hs; cases hs
    · cases isLoan
      · exact ⟨σ, ty, _, Or.inr rfl⟩
      · exact ⟨σ, ty, _, Or.inl rfl⟩
    · cases hs
  rw [dsr_updateAbsEntries_eq_updateAbs_const Ω hA huniq (pre ++ repl ++ suf)] at hcoh'
  exact dsr_interpAbsDag_splitProj_focus pre e repl suf hA huniq hes hrepl_proj
    (fun _ => hcoh') (fun _ h => h) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => OwnAbsDagEntry_splitProjTuple pre e repl suf hes hsplit)

/-- `InterpAbsDag` adapter for `StateRelStep.splitProjRegions` (auto-discharges `ProjSlotTyCoherent`). -/
theorem InterpAbsDag_splitProjRegions {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx} {A : RegionAbs} (R₁ R₂ : List RegionVar)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hrs_nd : e.regions.Nodup)
    (hsplit : splitProjRegionsEntry? R₁ R₂ e = some repl) :
    let fs' := (F_abs A.id).take pre.length ++ List.replicate repl.length .none ++ (F_abs A.id).drop (pre.length + 1)
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges
        (fun id => if id == A.id then fs' else F_abs id)
        (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)) env_exec := by
  have hrepl_proj : ∀ e' ∈ repl, ∃ σ ty rs, e' = .projLoans σ ty rs ∨ e' = .projBorrows σ ty rs := by
    intro e' he'
    cases e <;> dsimp only [splitProjRegionsEntry?] at hsplit <;> try cases hsplit
    · split at hsplit
      · cases hsplit; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he'
        rcases he' with rfl | rfl <;> exact ⟨_, _, _, Or.inl rfl⟩
      · cases hsplit
    · split at hsplit
      · cases hsplit; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at he'
        rcases he' with rfl | rfl <;> exact ⟨_, _, _, Or.inr rfl⟩
      · cases hsplit
  refine dsr_interpAbsDag_splitProj_focus pre e repl suf hA huniq hes hrepl_proj
    (fun hcoh σ r τ₁ τ₂ h1 h2 => ?_) (fun _ h => h) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => OwnAbsDagEntry_splitProjRegions R₁ R₂ pre e repl suf hes hrs_nd hsplit)
  have hsub : ∀ τ, SymStateProjTyAt (Ω.updateAbs A.id (fun _ => { A with entries := pre ++ repl ++ suf })) σ r τ →
      SymStateProjTyAt Ω σ r τ := fun τ hp => by
    rcases hp with ⟨B, hB, eb, heb, hm⟩ | ⟨hb, hreg⟩
    · rw [dsr_updateAbs_mem_iff] at hB; rcases hB with ⟨hB, _⟩ | ⟨_, _, _, rfl⟩
      · exact Or.inl ⟨B, hB, eb, heb, hm⟩
      · dsimp only at heb; rcases List.mem_append.mp heb with h1' | hsuf
        · rcases List.mem_append.mp h1' with hpre | hr
          · exact Or.inl ⟨A, List.mem_of_find?_eq_some hA, eb, hes ▸ List.mem_append_left _ (List.mem_append_left _ hpre), hm⟩
          · cases e <;> dsimp only [splitProjRegionsEntry?] at hsplit <;> try cases hsplit
            · split at hsplit
              · rename_i hcond; cases hsplit; have hperm := dsr_splitProjRegions_perm _ _ _ hrs_nd hcond
                simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hr
                rcases hr with rfl | rfl <;> rcases hm with ⟨rfl, hr', rfl⟩
                · exact Or.inl ⟨A, List.mem_of_find?_eq_some hA, .projLoans _ _ _, hes ▸ List.mem_append_left _ (List.mem_append_right _ (.head _)), ⟨rfl, hperm.symm.subset (List.mem_append_left _ hr'), rfl⟩⟩
                · exact Or.inl ⟨A, List.mem_of_find?_eq_some hA, .projLoans _ _ _, hes ▸ List.mem_append_left _ (List.mem_append_right _ (.head _)), ⟨rfl, hperm.symm.subset (List.mem_append_right _ hr'), rfl⟩⟩
              · cases hsplit
            · split at hsplit
              · rename_i hcond; cases hsplit; have hperm := dsr_splitProjRegions_perm _ _ _ hrs_nd hcond
                simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hr
                rcases hr with rfl | rfl <;> rcases hm with ⟨rfl, hr', rfl⟩
                · exact Or.inl ⟨A, List.mem_of_find?_eq_some hA, .projBorrows _ _ _, hes ▸ List.mem_append_left _ (List.mem_append_right _ (.head _)), ⟨rfl, hperm.symm.subset (List.mem_append_left _ hr'), rfl⟩⟩
                · exact Or.inl ⟨A, List.mem_of_find?_eq_some hA, .projBorrows _ _ _, hes ▸ List.mem_append_left _ (List.mem_append_right _ (.head _)), ⟨rfl, hperm.symm.subset (List.mem_append_right _ hr'), rfl⟩⟩
              · cases hsplit
        · exact Or.inl ⟨A, List.mem_of_find?_eq_some hA, eb, hes ▸ List.mem_append_right _ hsuf, hm⟩
    · refine Or.inr ⟨?_, hreg⟩
      rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, eb, heb, hsub⟩
      · exact Or.inl ⟨x, v, hx, hv⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
      · rw [dsr_updateAbs_mem_iff] at hB; rcases hB with ⟨hB, _⟩ | ⟨_, _, _, rfl⟩
        · exact Or.inr (Or.inr ⟨B, hB, eb, heb, hsub⟩)
        · dsimp only at heb; rcases List.mem_append.mp heb with h1' | hsuf
          · rcases List.mem_append.mp h1' with hpre | hr
            · exact Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hA, eb, hes ▸ List.mem_append_left _ (List.mem_append_left _ hpre), hsub⟩)
            · exfalso; rcases hrepl_proj eb hr with ⟨_, _, _, rfl | rfl⟩ <;>
                rcases hsub with ⟨_, _, h_eq, _⟩ | ⟨_, _, h_eq, _⟩ <;> cases h_eq
          · exact Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hA, eb, hes ▸ List.mem_append_right _ hsuf, hsub⟩)
  exact hcoh σ r τ₁ τ₂ (hsub τ₁ h1) (hsub τ₂ h2)

/-- Clean `AdtCodec` + `slotRes` contract for `splitProjAdt` on `.projLoans`. -/
def SplitProjAdtLoansCoh {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (slotRes : SlotResMap ctx GF)
    (vals : SymValEnv ctx) (σ : SymId) (id : TypeDeclId) (rsArgs : List RegionVar)
    (tsArgs : List SymTy) (csArgs : List Int) (trsArgs : List SymTraitRef)
    (rs : List RegionVar) (fieldTys : List SymTy) : Prop :=
  let adtTy : SymTy := .adt id rsArgs tsArgs csArgs trsArgs
  ∃ a_orig origTup,
    vals σ adtTy = some a_orig ∧
    ctx.adtCodec.unpackStruct? id rsArgs tsArgs csArgs trsArgs fieldTys a_orig = some origTup ∧
    ∀ r ∈ rs, ∀ adtSlotTy, adtTy.giveBackSlotTy? [r] = some adtSlotTy →
      ∃ ty_f,
        fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f ∧
        match ty_f.giveBackSlotTy? [r] with
        | some fSlotTy =>
          ∀ (m_in : SlotValMap ctx) (a_field : ctx.carrier fSlotTy),
            m_in.getTyped? (.proj σ r) fSlotTy = some a_field →
            SlotCarrierBridgeRel env ctx bridge fSlotTy a_field →
            ∃ updVals tup' a_new,
              splitProjAdtMergeFields? ctx r a_field (fieldTys.zip (unpackRightProd ctx fieldTys origTup)) = some updVals ∧
              rightProdOfTypedList? ctx fieldTys updVals = some tup' ∧
              ctx.adtCodec.packStruct? id rsArgs tsArgs csArgs trsArgs fieldTys tup' = some a_new ∧
              ∀ (he : adtTy.eraseSlotTy = adtSlotTy.eraseSlotTy),
                let a_adt := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_new
                SlotCarrierBridgeRel env ctx bridge adtSlotTy a_adt ∧
                (slotRes (.proj σ r) fSlotTy a_field ⊢@{IProp GF} slotRes (.proj σ r) adtSlotTy a_adt)
        | none =>
          ∀ (he : adtTy.eraseSlotTy = adtSlotTy.eraseSlotTy),
            let a_adt := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_orig
            SlotCarrierBridgeRel env ctx bridge adtSlotTy a_adt ∧
            (⊢@{IProp GF} slotRes (.proj σ r) adtSlotTy a_adt)

/-- Clean `AdtCodec` + `slotRes` contract for `splitProjAdt` on `.projBorrows`. -/
def SplitProjAdtBorrowsCoh {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (slotRes : SlotResMap ctx GF)
    (σ : SymId) (id : TypeDeclId) (rsArgs : List RegionVar) (tsArgs : List SymTy)
    (csArgs : List Int) (trsArgs : List SymTraitRef) (rs : List RegionVar)
    (fieldTys : List SymTy) : Prop :=
  let adtTy : SymTy := .adt id rsArgs tsArgs csArgs trsArgs
  ∀ r ∈ rs, ∀ ty_f fSlotTy,
    fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f →
    ty_f.giveBackSlotTy? [r] = some fSlotTy →
    ∃ adtSlotTy, adtTy.giveBackSlotTy? [r] = some adtSlotTy ∧
      ∀ (m_out : SlotValMap ctx) (a_adt : ctx.carrier adtSlotTy),
        m_out.getTyped? (.proj σ r) adtSlotTy = some a_adt →
        SlotCarrierBridgeRel env ctx bridge adtSlotTy a_adt →
        ∀ (he : adtSlotTy.eraseSlotTy = adtTy.eraseSlotTy),
          let a_adt' := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_adt
          ∃ tup a_field,
            ctx.adtCodec.unpackStruct? id rsArgs tsArgs csArgs trsArgs fieldTys a_adt' = some tup ∧
            splitProjAdtExtractField? ctx r fSlotTy (fieldTys.zip (unpackRightProd ctx fieldTys tup)) = some a_field ∧
            SlotCarrierBridgeRel env ctx bridge fSlotTy a_field ∧
            (slotRes (.proj σ r) adtSlotTy a_adt ⊢@{IProp GF} slotRes (.proj σ r) fSlotTy a_field)

private def dsr_splitProjAdtPreStep {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (id : TypeDeclId) (rsArgs : List RegionVar) (tsArgs : List SymTy) (csArgs : List Int)
    (trsArgs : List SymTraitRef) (fieldTys : List SymTy)
    (a_orig : ctx.carrier (.adt id rsArgs tsArgs csArgs trsArgs))
    (origVals : List (Σ τ : SymTy, ctx.carrier τ))
    (σ : SymId) (accM : SlotValMap ctx) (r : RegionVar) : SlotValMap ctx :=
  let adtTy : SymTy := .adt id rsArgs tsArgs csArgs trsArgs
  match fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r), adtTy.giveBackSlotTy? [r] with
  | some ty_f, some adtSlotTy =>
    match ty_f.giveBackSlotTy? [r] with
    | none =>
      if he : adtTy.eraseSlotTy = adtSlotTy.eraseSlotTy then
        accM.insert (.proj σ r) adtSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_orig)
      else accM
    | some fSlotTy =>
      match accM.getTyped? (.proj σ r) fSlotTy with
      | none => accM
      | some a_field =>
        match splitProjAdtMergeFields? ctx r a_field (fieldTys.zip origVals) with
        | none => accM
        | some updVals =>
          match rightProdOfTypedList? ctx fieldTys updVals with
          | none => accM
          | some tup' =>
            match ctx.adtCodec.packStruct? id rsArgs tsArgs csArgs trsArgs fieldTys tup' with
            | none => accM
            | some a_new =>
              if he : adtTy.eraseSlotTy = adtSlotTy.eraseSlotTy then
                accM.insert (.proj σ r) adtSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_new)
              else accM
  | _, _ => accM

private def dsr_splitProjAdtPostStep {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (id : TypeDeclId) (rsArgs : List RegionVar) (tsArgs : List SymTy) (csArgs : List Int)
    (trsArgs : List SymTraitRef) (fieldTys : List SymTy) (σ : SymId)
    (m_out accM : SlotValMap ctx) (r : RegionVar) : SlotValMap ctx :=
  let adtTy : SymTy := .adt id rsArgs tsArgs csArgs trsArgs
  match fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r), adtTy.giveBackSlotTy? [r] with
  | some ty_f, some adtSlotTy =>
    match ty_f.giveBackSlotTy? [r] with
    | none => accM
    | some fSlotTy =>
      match m_out.getTyped? (.proj σ r) adtSlotTy with
      | none => accM
      | some a_adt =>
        if he : adtSlotTy.eraseSlotTy = adtTy.eraseSlotTy then
          let a_adt' : ctx.carrier adtTy := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_adt
          match ctx.adtCodec.unpackStruct? id rsArgs tsArgs csArgs trsArgs fieldTys a_adt' with
          | none => accM
          | some tup =>
            let origVals := unpackRightProd ctx fieldTys tup
            match splitProjAdtExtractField? ctx r fSlotTy (fieldTys.zip origVals) with
            | none => accM
            | some a_field => accM.insert (.proj σ r) fSlotTy a_field
        else accM
  | _, _ => accM

private theorem dsr_splitProjAdtPreStep_ne {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (id : TypeDeclId) (rsArgs : List RegionVar) (tsArgs : List SymTy) (csArgs : List Int)
    (trsArgs : List SymTraitRef) (fieldTys : List SymTy)
    (a_orig : ctx.carrier (.adt id rsArgs tsArgs csArgs trsArgs))
    (origVals : List (Σ τ : SymTy, ctx.carrier τ))
    (σ : SymId) (r' : RegionVar) (accM : SlotValMap ctx) {k : BackSlotKey} (hk : k ≠ .proj σ r') :
    dsr_splitProjAdtPreStep ctx id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals σ accM r' k = accM k := by
  dsimp only [dsr_splitProjAdtPreStep]
  cases fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r') with | none => rfl | some ty_f =>
  cases (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r'] with | none => rfl | some adtSlotTy =>
  dsimp only; cases ty_f.giveBackSlotTy? [r'] with
  | none =>
    dsimp only; split
    · simp [SlotValMap.insert, hk]
    · rfl
  | some fSlotTy =>
  dsimp only; cases accM.getTyped? (.proj σ r') fSlotTy with | none => rfl | some a_field =>
  dsimp only; cases splitProjAdtMergeFields? ctx r' a_field (fieldTys.zip origVals) with | none => rfl | some updVals =>
  dsimp only; cases rightProdOfTypedList? ctx fieldTys updVals with | none => rfl | some tup' =>
  dsimp only; cases ctx.adtCodec.packStruct? id rsArgs tsArgs csArgs trsArgs fieldTys tup' with | none => rfl | some a_new =>
  dsimp only; split
  · simp [SlotValMap.insert, hk]
  · rfl

private theorem dsr_splitProjAdtPostStep_ne {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (id : TypeDeclId) (rsArgs : List RegionVar) (tsArgs : List SymTy) (csArgs : List Int)
    (trsArgs : List SymTraitRef) (fieldTys : List SymTy) (σ : SymId) (r' : RegionVar)
    (m_out accM : SlotValMap ctx) {k : BackSlotKey} (hk : k ≠ .proj σ r') :
    dsr_splitProjAdtPostStep ctx id rsArgs tsArgs csArgs trsArgs fieldTys σ m_out accM r' k = accM k := by
  dsimp only [dsr_splitProjAdtPostStep]
  cases fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r') with | none => rfl | some ty_f =>
  cases (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r'] with | none => rfl | some adtSlotTy =>
  dsimp only; cases ty_f.giveBackSlotTy? [r'] with | none => rfl | some fSlotTy =>
  dsimp only; cases m_out.getTyped? (.proj σ r') adtSlotTy with | none => rfl | some a_adt =>
  dsimp only; split
  · cases ctx.adtCodec.unpackStruct? id rsArgs tsArgs csArgs trsArgs fieldTys _ with | none => rfl | some tup =>
    dsimp only; cases splitProjAdtExtractField? ctx r' fSlotTy (fieldTys.zip (unpackRightProd ctx fieldTys tup)) with
    | none => rfl | some _ => simp [SlotValMap.insert, hk]
  · rfl

private theorem dsr_adt_giveBack_eraseSlotTy (id : TypeDeclId) (rsArgs : List RegionVar) (tsArgs : List SymTy)
    (csArgs : List Int) (trsArgs : List SymTraitRef) (r : RegionVar) (adtSlotTy : SymTy)
    (hadt : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r] = some adtSlotTy) :
    (SymTy.adt id rsArgs tsArgs csArgs trsArgs).eraseSlotTy = adtSlotTy.eraseSlotTy := by
  rw [giveBackSlotTy?_eraseSlotTy [r] (.adt id rsArgs tsArgs csArgs trsArgs) adtSlotTy hadt]
  rw [SymTy.giveBackSlotTy?] at hadt; split at hadt
  · cases hadt; rw [SymTy.eraseSlotTy.eq_def]
  · cases hadt

/-- Per-region `SlotResEntry` transport for `splitProjAdtBackWrap` on `.projLoans`
    when the matching field has `ty_f.giveBackSlotTy? [r] = none` (`a_orig` pass-through, `[P1-4]`). -/
theorem SlotResEntry_splitProjAdtNone {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) {U : LLBC.Loan → Option Nat}
    (id : TypeDeclId) (rsArgs : List RegionVar) (tsArgs : List SymTy) (csArgs : List Int)
    (trsArgs : List SymTraitRef) (fieldTys : List SymTy)
    (a_orig : ctx.carrier (.adt id rsArgs tsArgs csArgs trsArgs))
    (origVals : List (Σ τ : SymTy, ctx.carrier τ)) (σ : SymId) (r : RegionVar)
    (ty_f adtSlotTy : SymTy) (rs : List RegionVar) (hrs_nd : rs.Nodup) (hr : r ∈ rs)
    (m_in : SlotValMap ctx)
    (hfind : fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f)
    (hadt : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r] = some adtSlotTy)
    (hf : ty_f.giveBackSlotTy? [r] = none)
    (hsr_none : ∀ (he : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).eraseSlotTy = adtSlotTy.eraseSlotTy),
      let a_adt := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_orig
      SlotCarrierBridgeRel env ctx bridge adtSlotTy a_adt ∧
      (⊢@{IProp GF} slotRes (.proj σ r) adtSlotTy a_adt)) :
    iprop(emp) ⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) adtSlotTy
        (rs.foldl (dsr_splitProjAdtPreStep ctx id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals σ) m_in) := by
  let step := dsr_splitProjAdtPreStep ctx id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals σ
  have hfold_pres : ∀ (xs : List RegionVar) (acc : SlotValMap ctx), r ∉ xs → (xs.foldl step acc) (.proj σ r) = acc (.proj σ r) := by
    intro xs acc hr_not; induction xs generalizing acc with
    | nil => rfl
    | cons x _ ih =>
      simp only [List.foldl_cons]; rw [ih _ (fun hm => hr_not (.tail _ hm))]
      exact dsr_splitProjAdtPreStep_ne id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals σ x acc
        (fun heq => hr_not (by cases (BackSlotKey.proj.inj heq).2; exact .head _))
  obtain ⟨rPre, rSuf, rfl⟩ := List.mem_iff_append.mp hr
  simp only [List.nodup_append, List.nodup_cons] at hrs_nd
  have he_er := dsr_adt_giveBack_eraseSlotTy id rsArgs tsArgs csArgs trsArgs r adtSlotTy hadt
  have hstep_eq : step (rPre.foldl step m_in) r =
      (rPre.foldl step m_in).insert (.proj σ r) adtSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he_er) a_orig) := by
    dsimp only [step, dsr_splitProjAdtPreStep]; rw [hfind, hadt]; dsimp only; rw [hf]; dsimp only; simp [he_er]
  have hfin_eq : ((rPre ++ r :: rSuf).foldl step m_in) (.proj σ r) =
      some ⟨adtSlotTy, cast (ctx.carrier_eq_of_eraseSlotTy_eq he_er) a_orig⟩ := by
    rw [List.foldl_append, List.foldl_cons, hfold_pres rSuf _ hrs_nd.2.1.1, hstep_eq]; simp [SlotValMap.insert]
  obtain ⟨hrel', Hpay⟩ := hsr_none he_er
  iintro _; unfold SlotResEntry
  iexists cast (ctx.carrier_eq_of_eraseSlotTy_eq he_er) a_orig
  isplitr; · ipureintro; exact ⟨by unfold SlotValMap.getTyped?; rw [hfin_eq]; simp, hrel'⟩
  dsimp only [LoanMutSlotPayload]; iapply Hpay

/-- Per-region `SlotResEntry` transport for `splitProjAdtBackWrap` on `.projLoans`. -/
theorem SlotResEntry_splitProjAdtMergeFields {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) {U : LLBC.Loan → Option Nat}
    (id : TypeDeclId) (rsArgs : List RegionVar) (tsArgs : List SymTy) (csArgs : List Int)
    (trsArgs : List SymTraitRef) (fieldTys : List SymTy)
    (a_orig : ctx.carrier (.adt id rsArgs tsArgs csArgs trsArgs))
    (origVals : List (Σ τ : SymTy, ctx.carrier τ)) (σ : SymId) (r : RegionVar)
    (ty_f fSlotTy adtSlotTy : SymTy) (rs : List RegionVar) (hrs_nd : rs.Nodup) (hr : r ∈ rs)
    (m_in : SlotValMap ctx)
    (hfind : fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f)
    (hadt : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r] = some adtSlotTy)
    (hf : ty_f.giveBackSlotTy? [r] = some fSlotTy)
    (hsr_merge : ∀ (a_field : ctx.carrier fSlotTy),
      m_in.getTyped? (.proj σ r) fSlotTy = some a_field → SlotCarrierBridgeRel env ctx bridge fSlotTy a_field →
      ∃ updVals tup' a_new,
        splitProjAdtMergeFields? ctx r a_field (fieldTys.zip origVals) = some updVals ∧
        rightProdOfTypedList? ctx fieldTys updVals = some tup' ∧
        ctx.adtCodec.packStruct? id rsArgs tsArgs csArgs trsArgs fieldTys tup' = some a_new ∧
        ∀ (he : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).eraseSlotTy = adtSlotTy.eraseSlotTy),
          let a_adt := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_new
          SlotCarrierBridgeRel env ctx bridge adtSlotTy a_adt ∧
          (slotRes (.proj σ r) fSlotTy a_field ⊢@{IProp GF} slotRes (.proj σ r) adtSlotTy a_adt)) :
    SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) fSlotTy m_in ⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) adtSlotTy
        (rs.foldl (dsr_splitProjAdtPreStep ctx id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals σ) m_in) := by
  let step := dsr_splitProjAdtPreStep ctx id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals σ
  have hfold_pres : ∀ (xs : List RegionVar) (acc : SlotValMap ctx), r ∉ xs → (xs.foldl step acc) (.proj σ r) = acc (.proj σ r) := by
    intro xs acc hr_not; induction xs generalizing acc with
    | nil => rfl
    | cons x _ ih =>
      simp only [List.foldl_cons]; rw [ih _ (fun hm => hr_not (.tail _ hm))]
      exact dsr_splitProjAdtPreStep_ne id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals σ x acc
        (fun heq => hr_not (by cases (BackSlotKey.proj.inj heq).2; exact .head _))
  obtain ⟨rPre, rSuf, rfl⟩ := List.mem_iff_append.mp hr
  simp only [List.nodup_append, List.nodup_cons] at hrs_nd
  have hacc_pre := hfold_pres rPre m_in (fun hm => hrs_nd.2.2 r hm r (List.mem_cons_self ..) rfl)
  have he_er := dsr_adt_giveBack_eraseSlotTy id rsArgs tsArgs csArgs trsArgs r adtSlotTy hadt
  unfold SlotResEntry; iintro ⟨%a_field, %⟨hg, hrel⟩, Hpay⟩
  obtain ⟨updVals, tup', a_new, hm_sp, hrp, hpk, hsr⟩ := hsr_merge a_field hg hrel
  have hstep_eq : step (rPre.foldl step m_in) r =
      (rPre.foldl step m_in).insert (.proj σ r) adtSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq he_er) a_new) := by
    dsimp only [step, dsr_splitProjAdtPreStep]; rw [hfind, hadt]; dsimp only; rw [hf]; dsimp only
    rw [SlotValMap.getTyped?_congr hacc_pre, hg]; dsimp only; rw [hm_sp]; dsimp only; rw [hrp]; dsimp only; rw [hpk]; dsimp only; simp [he_er]
  have hfin_eq : ((rPre ++ r :: rSuf).foldl step m_in) (.proj σ r) =
      some ⟨adtSlotTy, cast (ctx.carrier_eq_of_eraseSlotTy_eq he_er) a_new⟩ := by
    rw [List.foldl_append, List.foldl_cons, hfold_pres rSuf _ hrs_nd.2.1.1, hstep_eq]; simp [SlotValMap.insert]
  obtain ⟨hrel', Hwand⟩ := hsr he_er
  iexists cast (ctx.carrier_eq_of_eraseSlotTy_eq he_er) a_new
  isplitr; · ipureintro; exact ⟨by unfold SlotValMap.getTyped?; rw [hfin_eq]; simp, hrel'⟩
  dsimp only [LoanMutSlotPayload]; iapply Hwand; iexact Hpay

/-- Per-region `SlotResEntry` transport for `splitProjAdtBackWrap` on `.projBorrows`. -/
theorem SlotResEntry_splitProjAdtExtractField {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) {U : LLBC.Loan → Option Nat}
    (id : TypeDeclId) (rsArgs : List RegionVar) (tsArgs : List SymTy) (csArgs : List Int)
    (trsArgs : List SymTraitRef) (fieldTys : List SymTy) (σ : SymId) (r : RegionVar)
    (ty_f fSlotTy adtSlotTy : SymTy) (rs : List RegionVar) (hrs_nd : rs.Nodup) (hr : r ∈ rs)
    (m_out : SlotValMap ctx)
    (hfind : fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) = some ty_f)
    (hadt : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r] = some adtSlotTy)
    (hf : ty_f.giveBackSlotTy? [r] = some fSlotTy)
    (hsr_extract : ∀ (a_adt : ctx.carrier adtSlotTy),
      m_out.getTyped? (.proj σ r) adtSlotTy = some a_adt → SlotCarrierBridgeRel env ctx bridge adtSlotTy a_adt →
      ∀ (he : adtSlotTy.eraseSlotTy = (SymTy.adt id rsArgs tsArgs csArgs trsArgs).eraseSlotTy),
        let a_adt' := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_adt
        ∃ tup a_field,
          ctx.adtCodec.unpackStruct? id rsArgs tsArgs csArgs trsArgs fieldTys a_adt' = some tup ∧
          splitProjAdtExtractField? ctx r fSlotTy (fieldTys.zip (unpackRightProd ctx fieldTys tup)) = some a_field ∧
          SlotCarrierBridgeRel env ctx bridge fSlotTy a_field ∧
          (slotRes (.proj σ r) adtSlotTy a_adt ⊢@{IProp GF} slotRes (.proj σ r) fSlotTy a_field)) :
    let m_clean := rs.foldl (fun accM r' => accM.erase (.proj σ r')) m_out
    SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) adtSlotTy m_out ⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) fSlotTy
        (rs.foldl (dsr_splitProjAdtPostStep ctx id rsArgs tsArgs csArgs trsArgs fieldTys σ m_out) m_clean) := by
  intro m_clean; let step := dsr_splitProjAdtPostStep ctx id rsArgs tsArgs csArgs trsArgs fieldTys σ m_out
  have hfold_pres : ∀ (xs : List RegionVar) (acc : SlotValMap ctx), r ∉ xs → (xs.foldl step acc) (.proj σ r) = acc (.proj σ r) := by
    intro xs acc hr_not; induction xs generalizing acc with
    | nil => rfl
    | cons x _ ih =>
      simp only [List.foldl_cons]; rw [ih _ (fun hm => hr_not (.tail _ hm))]
      exact dsr_splitProjAdtPostStep_ne id rsArgs tsArgs csArgs trsArgs fieldTys σ x m_out acc
        (fun heq => hr_not (by cases (BackSlotKey.proj.inj heq).2; exact .head _))
  obtain ⟨rPre, rSuf, rfl⟩ := List.mem_iff_append.mp hr
  simp only [List.nodup_append, List.nodup_cons] at hrs_nd
  have he_er := (dsr_adt_giveBack_eraseSlotTy id rsArgs tsArgs csArgs trsArgs r adtSlotTy hadt).symm
  unfold SlotResEntry; iintro ⟨%a_adt, %⟨hg, hrel⟩, Hpay⟩
  obtain ⟨tup, a_field, hunp, hext, hrel', Hwand⟩ := hsr_extract a_adt hg hrel he_er
  have hstep_eq : step (rPre.foldl step m_clean) r = (rPre.foldl step m_clean).insert (.proj σ r) fSlotTy a_field := by
    dsimp only [step, dsr_splitProjAdtPostStep]; rw [hfind, hadt]; dsimp only; rw [hf]; dsimp only; rw [hg]; dsimp only
    simp only [he_er, ↓reduceDIte]; rw [hunp]; dsimp only; rw [hext]
  have hfin_eq : ((rPre ++ r :: rSuf).foldl step m_clean) (.proj σ r) = some ⟨fSlotTy, a_field⟩ := by
    rw [List.foldl_append, List.foldl_cons, hfold_pres rSuf _ hrs_nd.2.1.1, hstep_eq]; simp [SlotValMap.insert]
  iexists a_field; isplitr; · ipureintro; exact ⟨by unfold SlotValMap.getTyped?; rw [hfin_eq]; simp, hrel'⟩
  dsimp only [LoanMutSlotPayload]; iapply Hwand; iexact Hpay

private theorem dsr_foldl_erase_proj_ne {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (σ : SymId) (rs : List RegionVar) (m : SlotValMap ctx)
    (k : BackSlotKey) (hk : ∀ r ∈ rs, k ≠ .proj σ r) :
    (rs.foldl (fun accM r => accM.erase (.proj σ r)) m) k = m k := by
  induction rs generalizing m with
  | nil => rfl
  | cons r _ ih => simp only [List.foldl_cons]; rw [ih _ (fun r' hr' => hk r' (.tail _ hr'))]; simp [SlotValMap.erase, beq_false_of_ne (hk r (.head _))]

private theorem dsr_foldl_erase_proj_mem {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (σ : SymId) (r : RegionVar) :
    ∀ (rs : List RegionVar) (m : SlotValMap ctx), r ∈ rs → (rs.foldl (fun accM r' => accM.erase (.proj σ r')) m) (.proj σ r) = none
  | [], _, hr => by cases hr
  | r' :: rs, m, hr => by
    simp only [List.foldl_cons]; rcases List.mem_cons.mp hr with rfl | htl
    · by_cases hm : r ∈ rs
      · exact dsr_foldl_erase_proj_mem σ r rs _ hm
      · rw [dsr_foldl_erase_proj_ne σ rs _ (.proj σ r) (fun r₀ hr₀ he => hm (by cases (BackSlotKey.proj.inj he).2; exact hr₀))]; simp [SlotValMap.erase]
    · exact dsr_foldl_erase_proj_mem σ r rs _ htl

/-- `OwnAbsDagEntry` adapter for `StateRelStepWithEnv.splitProjAdt`. -/
theorem OwnAbsDagEntry_splitProjAdt {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF} {env_exec env' : SymExecEnv ctx}
    {edges : List (HandoffEdge ctx GF)} (opaqueAdts : List TypeDeclId)
    {A : RegionAbs} {fs : List AbsEntryFrac}
    (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hes : A.entries = pre ++ [e] ++ suf) (hsplit : splitProjAdtEntry? krate opaqueAdts 16 e = some repl)
    (hrs_nd : e.regions.Nodup) (hscoped_c : EdgeResScoped ectx)
    (hscoped_e : ∀ ed ∈ edges, ed.consId = A.id ∨ ed.prodId = A.id → HandoffEdgeScoped ed)
    (hno_alias_in : ∀ p ∈ (pre ++ suf).flatMap absInKeysOfEntry, ∀ r ∈ e.regions, ∀ σ, e.symId? = some σ → p.1 ≠ .proj σ r)
    (hno_alias_out : ∀ p ∈ (pre ++ suf).flatMap absOutKeysOfEntry, ∀ r ∈ e.regions, ∀ σ, e.symId? = some σ → p.1 ≠ .proj σ r)
    (henv' : splitProjAdtBackWrap krate opaqueAdts ctx A.id e env_exec = pure env')
    (hcodec_loans : ∀ σ id rsArgs tsArgs csArgs trsArgs rs fieldTys,
      e = .projLoans σ (.adt id rsArgs tsArgs csArgs trsArgs) rs →
      _root_.Aeneas.Sym.structFieldSymTys? krate opaqueAdts 16 id rsArgs tsArgs csArgs trsArgs = some fieldTys →
      SplitProjAdtLoansCoh env ctx bridge slotRes env_exec.vals σ id rsArgs tsArgs csArgs trsArgs rs fieldTys)
    (hcodec_borrows : ∀ σ id rsArgs tsArgs csArgs trsArgs rs fieldTys,
      e = .projBorrows σ (.adt id rsArgs tsArgs csArgs trsArgs) rs →
      _root_.Aeneas.Sym.structFieldSymTys? krate opaqueAdts 16 id rsArgs tsArgs csArgs trsArgs = some fieldTys →
      SplitProjAdtBorrowsCoh env ctx bridge slotRes σ id rsArgs tsArgs csArgs trsArgs rs fieldTys) :
    let A' := { A with entries := pre ++ repl ++ suf }
    let fs' := fs.take pre.length ++ List.replicate repl.length .none ++ fs.drop (pre.length + 1)
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env' edges A' fs' := by
  intro A' fs'; refine dsr_ownAbsDagEntry_len.trans ?_; iintro ⟨%hlen, Hent⟩
  have hlen' : A'.entries.length = fs'.length := by
    dsimp only [A', fs']; rw [hes] at hlen; simp only [List.length_append, List.length_singleton,
      List.length_replicate, List.length_take, List.length_drop] at hlen ⊢; omega
  cases e with
  | projLoans σ ty rs =>
    cases ty with
    | adt id rsArgs tsArgs csArgs trsArgs =>
      dsimp only [splitProjAdtEntry?] at hsplit
      rw [Option.bind_eq_some_iff] at hsplit
      rcases hsplit with ⟨fieldTys, hftys, hsp⟩
      by_cases hcp : rs.all (fun r => fieldTys.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true
      · simp only [hcp, ↓reduceIte, Option.some.injEq] at hsp; subst hsp
        obtain ⟨a_orig, origTup, hval, hunp, hmerge_all⟩ := hcodec_loans σ id rsArgs tsArgs csArgs trsArgs rs fieldTys rfl hftys
        let origVals := unpackRightProd ctx fieldTys origTup
        let f_merge := fun m_in => rs.foldl (dsr_splitProjAdtPreStep ctx id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals σ) m_in
        have henv_eq : env' = env_exec.preMapBack A.id f_merge := by
          dsimp only [splitProjAdtBackWrap] at henv'; rw [hftys, hval] at henv'; dsimp only at henv'
          rw [hunp] at henv'; dsimp only at henv'; exact (dsr_itree_pure_inj henv').symm
        rw [henv_eq]
        have hf_pres_ne : ∀ (xs : List RegionVar) m_in k, (∀ r ∈ xs, k ≠ .proj σ r) →
            (xs.foldl (dsr_splitProjAdtPreStep ctx id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals σ) m_in) k = m_in k := by
          intro xs m_in k hk; induction xs generalizing m_in with
          | nil => rfl
          | cons r _ ih =>
            simp only [List.foldl_cons]; rw [ih _ (fun r' hr' => hk r' (.tail _ hr'))]
            exact dsr_splitProjAdtPreStep_ne id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals σ r m_in (hk r (.head _))
        have hperm_repl := dsr_splitProjEntriesForTys_keys_perm true σ fieldTys rs hcp
        have hnil_out : (splitProjEntriesForTys true σ rs fieldTys).flatMap absOutKeysOfEntry = [] := by
          rw [List.flatMap_eq_nil_iff]; intro x hx; simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
          rcases hx with ⟨_, _, hs⟩; split at hs; cases hs; rfl; cases hs
        iapply (OwnAbsDagEntry_preMap (A := A) (A' := A') (fs := fs) (fs' := fs') f_merge rfl rfl hlen' hscoped_c
          (Or.inr fun ed hed hc => hscoped_e ed hed (Or.inl hc))
          (fun m_in p c i => hf_pres_ne rs m_in (.edge p c i) (fun _ _ => by simp))
          (fun m_in => by
            iintro Hin' Hwin'; isplitr [Hwin']
            · iapply (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (f_merge m_in) A.entries).2
              rw [hes, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
              iapply (WireSlotBag_append env ctx bridge L γt slotRes (pre.flatMap absInKeysOfEntry) _ (f_merge m_in)).mpr
              ihave Hbag' := (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in A'.entries).1 $$ Hin'
              irevert Hbag'; dsimp only [A']; rw [List.append_assoc, List.flatMap_append, List.flatMap_append]; iintro Hbag'
              icases (WireSlotBag_append env ctx bridge L γt slotRes (pre.flatMap absInKeysOfEntry) _ m_in).1 $$ Hbag' with ⟨Hpre, Hrest⟩
              icases (WireSlotBag_append env ctx bridge L γt slotRes _ (suf.flatMap absInKeysOfEntry) m_in).1 $$ Hrest with ⟨Hrepl, Hsuf⟩
              isplitl [Hpre]
              · iapply (WireSlotBag_congr_map (m₁ := m_in) (m₂ := f_merge m_in) fun p hp =>
                  (hf_pres_ne rs m_in p.1 fun r hr => hno_alias_in p (by rw [List.flatMap_append]; exact List.mem_append_left _ hp) r hr σ rfl).symm).1; iexact Hpre
              iapply (WireSlotBag_append env ctx bridge L γt slotRes (absInKeysOfEntry (.projLoans σ (.adt id rsArgs tsArgs csArgs trsArgs) rs)) (suf.flatMap absInKeysOfEntry) (f_merge m_in)).mpr; isplitl [Hrepl]
              · ihave Hrepl_rs := (dsr_wireSlotBag_perm (U := U) env ctx bridge L γt slotRes (by simpa using hperm_repl.symm) m_in).1 $$ Hrepl
                have hregs_in : ∀ (xs : List RegionVar), (∀ r ∈ xs, r ∈ rs) →
                    WireSlotBag env ctx bridge L γt slotRes U (xs.filterMap fun r => ((fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r)).bind (·.giveBackSlotTy? [r])).map fun τ_s => (.proj σ r, τ_s)) m_in ⊢@{IProp GF}
                    WireSlotBag env ctx bridge L γt slotRes U (xs.filterMap fun r => ((SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) (f_merge m_in) := by
                  intro xs hxs; induction xs with
                  | nil => simp only [List.filterMap_nil, WireSlotBag_nil]; exact .rfl
                  | cons r' _ ih =>
                    simp only [List.filterMap_cons]; have hr' := hxs r' (.head _); have ih' := ih (fun x hx => hxs x (.tail _ hx))
                    cases hadt_r : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r'] with
                    | none =>
                      cases hfr : (fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r')).bind (·.giveBackSlotTy? [r']) with
                      | none => exact ih'
                      | some _ => simp only [Option.map_some, Option.map_none]; refine (WireSlotBag_cons env ctx bridge L γt slotRes _ _ m_in).1.trans ?_; iintro ⟨_, Htl⟩; iapply ih'; iexact Htl
                    | some adtSlotTy =>
                      obtain ⟨ty_f, hfind_r, hcase_r⟩ := hmerge_all r' hr' adtSlotTy hadt_r
                      rw [hfind_r, Option.bind_some]
                      cases hf_r : ty_f.giveBackSlotTy? [r'] with
                      | none =>
                        rw [hf_r] at hcase_r
                        dsimp only at hcase_r
                        simp only [Option.map_none, Option.map_some]
                        refine .trans ?_ (WireSlotBag_cons env ctx bridge L γt slotRes (.proj σ r', adtSlotTy) _ (f_merge m_in)).2
                        iintro Htl; isplitl []
                        · iapply (SlotResEntry_splitProjAdtNone env ctx bridge L γt slotRes id rsArgs tsArgs csArgs trsArgs
                            fieldTys a_orig origVals σ r' ty_f adtSlotTy rs hrs_nd hr' m_in hfind_r hadt_r hf_r hcase_r); itrivial
                        · iapply ih'; iexact Htl
                      | some fSlotTy =>
                        rw [hf_r] at hcase_r
                        dsimp only at hcase_r
                        simp only [Option.map_some]
                        refine (WireSlotBag_cons env ctx bridge L γt slotRes _ _ m_in).1.trans (.trans ?_ (WireSlotBag_cons env ctx bridge L γt slotRes _ _ (f_merge m_in)).2)
                        exact BI.sep_mono (SlotResEntry_splitProjAdtMergeFields env ctx bridge L γt slotRes id rsArgs tsArgs csArgs trsArgs fieldTys a_orig origVals σ r' ty_f fSlotTy adtSlotTy rs hrs_nd hr' m_in hfind_r hadt_r hf_r (hcase_r m_in)) ih'
                have h_in_goal_eq : (rs.filterMap fun r => ((fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r)).bind
                    ((Option.map fun τ_s => (BackSlotKey.proj σ r, τ_s)) ∘ fun x => SymTy.giveBackSlotTy? [r] x))) =
                    (rs.filterMap fun r => ((fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r)).bind
                      (·.giveBackSlotTy? [r])).map fun τ_s => (.proj σ r, τ_s)) :=
                  dsr_filterMap_congr fun r _ => by cases fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) <;> rfl
                irevert Hrepl_rs; rw [h_in_goal_eq]; iintro Hrepl_rs
                rw [show absInKeysOfEntry (.projLoans σ (.adt id rsArgs tsArgs csArgs trsArgs) rs) =
                    rs.filterMap (fun r => ((SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) from rfl]
                iapply (hregs_in rs fun _ h => h); iexact Hrepl_rs
              · iapply (WireSlotBag_congr_map (m₁ := m_in) (m₂ := f_merge m_in) fun p hp =>
                  (hf_pres_ne rs m_in p.1 fun r hr => hno_alias_in p (by rw [List.flatMap_append]; exact List.mem_append_right _ hp) r hr σ rfl).symm).1; iexact Hsuf
            · iapply (WireSlotBag_congr_map (m₁ := m_in) (m₂ := f_merge m_in) fun p hp => by
                refine (hf_pres_ne rs m_in p.1 fun r _ => ?_).symm
                simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp
                rcases hp with ⟨⟨_, _, _⟩, _, hpeq⟩ | ⟨⟨_, _, _⟩, _, hpeq⟩ <;> rw [← hpeq] <;> simp).1; iexact Hwin')
          (fun m_out hdom => OutputKeyDom_mono (A := A) (A' := A') rfl (fun k hk => by
            dsimp only [A', absOutKeys] at hk ⊢; rw [hes] at hk
            simp only [List.append_assoc, List.flatMap_append, List.flatMap_cons, absOutKeysOfEntry_projLoans,
              List.nil_append, hnil_out] at hk ⊢; exact hk) hdom)
          (fun m_out => by
            refine (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries fs hlen).1.trans
              (.trans ?_ (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A'.entries fs' hlen').2)
            rw [hes]; dsimp only [A']; simp only [List.append_assoc, List.flatMap_append, List.flatMap_cons,
              absOutKeysOfEntry_projLoans, List.nil_append, hnil_out]; exact .rfl))
        iexact Hent
      · simp [hcp] at hsp
    | _ => dsimp only [splitProjAdtEntry?] at hsplit; cases hsplit
  | projBorrows σ ty rs =>
    cases ty with
    | adt id rsArgs tsArgs csArgs trsArgs =>
      dsimp only [splitProjAdtEntry?] at hsplit
      rw [Option.bind_eq_some_iff] at hsplit
      rcases hsplit with ⟨fieldTys, hftys, hsp⟩
      by_cases hcp : rs.all (fun r => fieldTys.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true
      · simp only [hcp, ↓reduceIte, Option.some.injEq] at hsp; subst hsp
        have hext_all := hcodec_borrows σ id rsArgs tsArgs csArgs trsArgs rs fieldTys rfl hftys
        let g_extract := fun m_out => rs.foldl (dsr_splitProjAdtPostStep ctx id rsArgs tsArgs csArgs trsArgs fieldTys σ m_out)
          (rs.foldl (fun accM r => accM.erase (.proj σ r)) m_out)
        have henv_eq : env' = env_exec.postMapBack A.id g_extract := by
          dsimp only [splitProjAdtBackWrap] at henv'; rw [hftys] at henv'; exact (dsr_itree_pure_inj henv').symm
        rw [henv_eq]
        have hg_pres_ne : ∀ m_out k, (∀ r ∈ rs, k ≠ .proj σ r) → g_extract m_out k = m_out k := fun m_out k hk => by
          dsimp only [g_extract]
          have hstep_pres : ∀ (xs : List RegionVar) acc, (∀ r ∈ xs, k ≠ .proj σ r) →
              (xs.foldl (dsr_splitProjAdtPostStep ctx id rsArgs tsArgs csArgs trsArgs fieldTys σ m_out) acc) k = acc k := by
            intro xs acc hxs; induction xs generalizing acc with
            | nil => rfl
            | cons r _ ih => simp only [List.foldl_cons]; rw [ih _ (fun r' hr' => hxs r' (.tail _ hr'))]; exact dsr_splitProjAdtPostStep_ne id rsArgs tsArgs csArgs trsArgs fieldTys σ r m_out acc (hxs r (.head _))
          rw [hstep_pres rs _ hk, dsr_foldl_erase_proj_ne σ rs m_out k hk]
        have hg_dom_only : ∀ m_out k, (g_extract m_out k).isSome = true →
            (∃ r ∈ rs, k = .proj σ r ∧ ((fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r)).bind (·.giveBackSlotTy? [r])).isSome = true) ∨
            (∀ r ∈ rs, k ≠ .proj σ r) ∧ (m_out k).isSome = true := fun m_out k hs => by
          by_cases hproj : ∃ r ∈ rs, k = .proj σ r
          · rcases hproj with ⟨r, hr, rfl⟩; left; refine ⟨r, hr, rfl, ?_⟩
            have hstep_only : ∀ (xs : List RegionVar) (acc : SlotValMap ctx),
                (xs.foldl (dsr_splitProjAdtPostStep ctx id rsArgs tsArgs csArgs trsArgs fieldTys σ m_out) acc (.proj σ r)).isSome = true →
                (acc (.proj σ r)).isSome = true ∨ ((fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r)).bind (·.giveBackSlotTy? [r])).isSome = true := by
              intro xs acc hacc; induction xs generalizing acc with
              | nil => exact Or.inl hacc
              | cons r' _ ih =>
                simp only [List.foldl_cons] at hacc; rcases ih _ hacc with h1 | h2
                · by_cases heq : r' = r
                  · subst heq; dsimp only [dsr_splitProjAdtPostStep] at h1
                    cases hfd : fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r') with
                    | none => rw [hfd] at h1; exact Or.inl h1
                    | some ty_f =>
                      cases hadt_r : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r'] with
                      | none => rw [hfd, hadt_r] at h1; exact Or.inl h1
                      | some _ =>
                        cases hf_r : ty_f.giveBackSlotTy? [r'] with
                        | none => rw [hfd, hadt_r] at h1; dsimp only at h1; rw [hf_r] at h1; exact Or.inl h1
                        | some _ => exact Or.inr (by simp [hf_r])
                  · rw [dsr_splitProjAdtPostStep_ne id rsArgs tsArgs csArgs trsArgs fieldTys σ r' m_out acc (fun h => heq (BackSlotKey.proj.inj h).2.symm)] at h1; exact Or.inl h1
                · exact Or.inr h2
            rcases hstep_only rs _ hs with hclean | hok
            · rw [dsr_foldl_erase_proj_mem σ r rs m_out hr] at hclean; simp at hclean
            · exact hok
          · have hk_ne : ∀ r ∈ rs, k ≠ .proj σ r := fun r hr he => hproj ⟨r, hr, he⟩
            rw [hg_pres_ne m_out k hk_ne] at hs; exact Or.inr ⟨hk_ne, hs⟩
        have hpres_edge : ∀ m_out p c i, (g_extract m_out) (.edge p c i) = m_out (.edge p c i) :=
          fun m_out p c i => hg_pres_ne m_out (.edge p c i) (fun _ _ => by simp)
        have hperm_repl := dsr_splitProjEntriesForTys_keys_perm false σ fieldTys rs hcp
        have hnil_in : (splitProjEntriesForTys false σ rs fieldTys).flatMap absInKeysOfEntry = [] := by
          rw [List.flatMap_eq_nil_iff]; intro x hx; simp only [splitProjEntriesForTys, List.mem_filterMap] at hx
          rcases hx with ⟨_, _, hs⟩; split at hs; cases hs; rfl; cases hs
        iapply (OwnAbsDagEntry_postMap (A := A) (A' := A') (fs := fs) (fs' := fs') g_extract rfl rfl hlen' hscoped_c
          (Or.inr fun ed hed hp => hscoped_e ed hed (Or.inr hp)) hpres_edge
          (fun m_in => by
            refine (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in A'.entries).1.trans
              (.trans ?_ (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in A.entries).2)
            rw [hes]; dsimp only [A']; simp only [List.append_assoc, List.flatMap_append, List.flatMap_cons,
              absInKeysOfEntry_projBorrows, List.nil_append, hnil_in]; exact .rfl)
          (fun m_out hdom => by
            refine ⟨fun p c i hs => by rw [hpres_edge] at hs; exact hdom.1 p c i hs, fun k hk hs => ?_⟩
            rcases hg_dom_only m_out k hs with ⟨r, hr, rfl, hsome⟩ | ⟨hk_ne, hs'⟩
            · cases hfd : (fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r)).bind (·.giveBackSlotTy? [r]) with
              | none => rw [hfd] at hsome; simp at hsome
              | some fSlotTy =>
                have hp_mem : (BackSlotKey.proj σ r, fSlotTy) ∈ (splitProjEntriesForTys false σ rs fieldTys).flatMap absOutKeysOfEntry :=
                  hperm_repl.subset (List.mem_filterMap.mpr ⟨r, hr, by simp [hfd]⟩)
                refine List.mem_append_left _ (List.mem_map.mpr ⟨(.proj σ r, fSlotTy), List.mem_append_left _ ?_, rfl⟩)
                dsimp only [A', absOutKeys]; rw [List.append_assoc, List.flatMap_append, List.flatMap_append]
                exact List.mem_append_right _ (List.mem_append_left _ hp_mem)
            · have hm := hdom.2 k hk hs'; rw [List.mem_append] at hm ⊢
              rcases hm with hm_out | hm_ret
              · refine Or.inl ?_; rw [List.map_append, List.mem_append, List.mem_map, List.mem_map] at hm_out ⊢
                rcases hm_out with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
                · dsimp only [absOutKeys] at hp; rw [hes, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at hp
                  rcases List.mem_append.mp hp with hpre | hrest
                  · exact Or.inl ⟨p, by dsimp only [A', absOutKeys]; rw [List.append_assoc, List.flatMap_append]; exact List.mem_append_left _ hpre, rfl⟩
                  · rcases List.mem_append.mp hrest with he_mem | hsuf
                    · exfalso; simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at he_mem
                      rcases he_mem with ⟨r, hr, _, _, hpeq⟩; exact hk_ne r hr (congrArg Prod.fst hpeq).symm
                    · exact Or.inl ⟨p, by dsimp only [A', absOutKeys]; rw [List.append_assoc, List.flatMap_append, List.flatMap_append]; exact List.mem_append_right _ (List.mem_append_right _ hsuf), rfl⟩
                · exact Or.inr ⟨p, hp, rfl⟩
              · exact Or.inr hm_ret)
          (fun m_out => by
            iintro Hout Hwout; isplitr [Hwout]
            · iapply (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes (g_extract m_out) A'.entries fs' hlen').2
              icases (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries fs hlen).1 $$ Hout with Hbag
              irevert Hbag; rw [hes, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]; iintro Hbag
              icases (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_out).1 $$ Hbag with ⟨Hpre, Hrest⟩
              icases (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_out).1 $$ Hrest with ⟨He_bag, Hsuf⟩
              dsimp only [A']; rw [List.append_assoc, List.flatMap_append, List.flatMap_append]
              iapply (WireSlotBag_append env ctx bridge L γt slotRes (pre.flatMap absOutKeysOfEntry) _ (g_extract m_out)).mpr; isplitl [Hpre]
              · iapply (WireSlotBag_congr_map (m₁ := m_out) (m₂ := g_extract m_out) fun p hp =>
                  (hg_pres_ne m_out p.1 fun r hr => hno_alias_out p (by rw [List.flatMap_append]; exact List.mem_append_left _ hp) r hr σ rfl).symm).1; iexact Hpre
              iapply (WireSlotBag_append env ctx bridge L γt slotRes ((splitProjEntriesForTys false σ rs fieldTys).flatMap absOutKeysOfEntry) (suf.flatMap absOutKeysOfEntry) (g_extract m_out)).mpr; isplitl [He_bag]
              · iapply (dsr_wireSlotBag_perm (U := U) env ctx bridge L γt slotRes (by simpa using hperm_repl) (g_extract m_out)).1
                have hregs_out : ∀ (xs : List RegionVar), (∀ r ∈ xs, r ∈ rs) →
                    WireSlotBag env ctx bridge L γt slotRes U (xs.filterMap fun r => ((SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) m_out ⊢@{IProp GF}
                    WireSlotBag env ctx bridge L γt slotRes U (xs.filterMap fun r => ((fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r)).bind (·.giveBackSlotTy? [r])).map fun τ_s => (.proj σ r, τ_s)) (g_extract m_out) := by
                  intro xs hxs; induction xs with
                  | nil => simp only [List.filterMap_nil, WireSlotBag_nil]; exact .rfl
                  | cons r' _ ih =>
                    simp only [List.filterMap_cons]; have hr' := hxs r' (.head _); have ih' := ih (fun x hx => hxs x (.tail _ hx))
                    cases hfd : fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r') with
                    | none =>
                      cases hadt_r : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r'] with
                      | none => exact ih'
                      | some _ =>
                        simp only [Option.bind_none, Option.map_none, Option.map_some]
                        refine (WireSlotBag_cons env ctx bridge L γt slotRes _ _ m_out).1.trans ?_; iintro ⟨_, Htl⟩; iapply ih'; iexact Htl
                    | some ty_f =>
                      cases hf_r : ty_f.giveBackSlotTy? [r'] with
                      | none =>
                        cases hadt_r : (SymTy.adt id rsArgs tsArgs csArgs trsArgs).giveBackSlotTy? [r'] with
                        | none => simp only [Option.bind_some, hf_r, Option.map_none]; exact ih'
                        | some _ =>
                          simp only [Option.bind_some, hf_r, Option.map_none, Option.map_some]
                          refine (WireSlotBag_cons env ctx bridge L γt slotRes _ _ m_out).1.trans ?_; iintro ⟨_, Htl⟩; iapply ih'; iexact Htl
                      | some fSlotTy =>
                        obtain ⟨adtSlotTy, hadt_r, hsr_r⟩ := hext_all r' hr' ty_f fSlotTy hfd hf_r
                        simp only [Option.bind_some, hf_r, hadt_r, Option.map_some]
                        refine (WireSlotBag_cons env ctx bridge L γt slotRes _ _ m_out).1.trans (.trans ?_ (WireSlotBag_cons env ctx bridge L γt slotRes _ _ (g_extract m_out)).2)
                        exact BI.sep_mono (SlotResEntry_splitProjAdtExtractField env ctx bridge L γt slotRes id rsArgs tsArgs csArgs trsArgs fieldTys σ r' ty_f fSlotTy adtSlotTy rs hrs_nd hr' m_out hfd hadt_r hf_r (hsr_r m_out)) ih'
                irevert He_bag; simp only [absOutKeysOfEntry]; iintro He_bag
                have h_goal_eq : (rs.filterMap fun r => ((fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r)).bind
                    ((Option.map fun τ_s => (BackSlotKey.proj σ r, τ_s)) ∘ fun x => SymTy.giveBackSlotTy? [r] x))) =
                    (rs.filterMap fun r => ((fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r)).bind
                      (·.giveBackSlotTy? [r])).map fun τ_s => (.proj σ r, τ_s)) :=
                  dsr_filterMap_congr fun r _ => by cases fieldTys.find? (fun ty => ty.hasBorrows && ty.containsRegion r) <;> rfl
                rw [h_goal_eq]; iapply (hregs_out rs fun _ h => h); iexact He_bag
              · iapply (WireSlotBag_congr_map (m₁ := m_out) (m₂ := g_extract m_out) fun p hp =>
                  (hg_pres_ne m_out p.1 fun r hr => hno_alias_out p (by rw [List.flatMap_append]; exact List.mem_append_right _ hp) r hr σ rfl).symm).1; iexact Hsuf
            · iapply (WireSlotBag_congr_map (m₁ := m_out) (m₂ := g_extract m_out) fun p hp => by
                refine (hg_pres_ne m_out p.1 fun r _ => ?_).symm
                simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
                rcases hp with ⟨⟨_, _, _⟩, _, hpeq⟩ | ⟨⟨_, _, _⟩, _, hpeq⟩ <;> rw [← hpeq] <;> simp).1; iexact Hwout))
        iexact Hent
      · simp [hcp] at hsp
    | _ => dsimp only [splitProjAdtEntry?] at hsplit; cases hsplit
  | _ => dsimp only [splitProjAdtEntry?] at hsplit; cases hsplit

/-- `InterpAbsDag` adapter for `StateRelStepWithEnv.splitProjAdt`. -/
theorem InterpAbsDag_splitProjAdt {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec env' : SymExecEnv ctx} (opaqueAdts : List TypeDeclId)
    {A : RegionAbs} (pre : List AbsProjEntry) (e : AbsProjEntry) (repl suf : List AbsProjEntry)
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf) (hrs_nd : e.regions.Nodup)
    (hsplit : splitProjAdtEntry? krate opaqueAdts 16 e = some repl)
    (hcoh' : ProjSlotTyCoherent (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)))
    (hno_alias_in : ∀ p ∈ (pre ++ suf).flatMap absInKeysOfEntry, ∀ r ∈ e.regions, ∀ σ, e.symId? = some σ → p.1 ≠ .proj σ r)
    (hno_alias_out : ∀ p ∈ (pre ++ suf).flatMap absOutKeysOfEntry, ∀ r ∈ e.regions, ∀ σ, e.symId? = some σ → p.1 ≠ .proj σ r)
    (henv' : splitProjAdtBackWrap krate opaqueAdts ctx A.id e env_exec = pure env')
    (hcodec_loans : ∀ σ id rsArgs tsArgs csArgs trsArgs rs fieldTys,
      e = .projLoans σ (.adt id rsArgs tsArgs csArgs trsArgs) rs →
      _root_.Aeneas.Sym.structFieldSymTys? krate opaqueAdts 16 id rsArgs tsArgs csArgs trsArgs = some fieldTys →
      SplitProjAdtLoansCoh env ctx bridge slotRes env_exec.vals σ id rsArgs tsArgs csArgs trsArgs rs fieldTys)
    (hcodec_borrows : ∀ σ id rsArgs tsArgs csArgs trsArgs rs fieldTys,
      e = .projBorrows σ (.adt id rsArgs tsArgs csArgs trsArgs) rs →
      _root_.Aeneas.Sym.structFieldSymTys? krate opaqueAdts 16 id rsArgs tsArgs csArgs trsArgs = some fieldTys →
      SplitProjAdtBorrowsCoh env ctx bridge slotRes σ id rsArgs tsArgs csArgs trsArgs rs fieldTys) :
    let fs' := (F_abs A.id).take pre.length ++ List.replicate repl.length .none ++ (F_abs A.id).drop (pre.length + 1)
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges
        (fun id => if id == A.id then fs' else F_abs id)
        (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)) env' := by
  have hrepl_proj : ∀ e' ∈ repl, ∃ σ ty rs, e' = .projLoans σ ty rs ∨ e' = .projBorrows σ ty rs := by
    intro e' he'
    have hex : ∃ isLoan σ rs fieldTys, repl = splitProjEntriesForTys isLoan σ rs fieldTys := by
      cases e with
      | projLoans σ ty rs =>
        cases ty with
        | adt =>
          dsimp only [splitProjAdtEntry?] at hsplit; rw [Option.bind_eq_some_iff] at hsplit
          rcases hsplit with ⟨fieldTys, _, hsp⟩
          by_cases hcp : rs.all (fun r => fieldTys.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true
          · simp only [hcp, ↓reduceIte, Option.some.injEq] at hsp; exact ⟨true, σ, rs, fieldTys, hsp.symm⟩
          · simp [hcp] at hsp
        | _ => dsimp only [splitProjAdtEntry?] at hsplit; cases hsplit
      | projBorrows σ ty rs =>
        cases ty with
        | adt =>
          dsimp only [splitProjAdtEntry?] at hsplit; rw [Option.bind_eq_some_iff] at hsplit
          rcases hsplit with ⟨fieldTys, _, hsp⟩
          by_cases hcp : rs.all (fun r => fieldTys.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) = true
          · simp only [hcp, ↓reduceIte, Option.some.injEq] at hsp; exact ⟨false, σ, rs, fieldTys, hsp.symm⟩
          · simp [hcp] at hsp
        | _ => dsimp only [splitProjAdtEntry?] at hsplit; cases hsplit
      | _ => dsimp only [splitProjAdtEntry?] at hsplit; cases hsplit
    rcases hex with ⟨isLoan, σ, rs, fieldTys, rfl⟩
    simp only [splitProjEntriesForTys, List.mem_filterMap] at he'
    rcases he' with ⟨ty, _, hs⟩; split at hs; cases hs
    · cases isLoan
      · exact ⟨σ, ty, _, Or.inr rfl⟩
      · exact ⟨σ, ty, _, Or.inl rfl⟩
    · cases hs
  have h_env_pres : (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
      (∀ ℓ, env'.innerOrigin ℓ = env_exec.innerOrigin ℓ) ∧
      (∀ bid, bid ≠ A.id → env'.backs bid = env_exec.backs bid) := by
    cases e with
    | projLoans σ ty rs =>
      cases ty with
      | adt =>
        dsimp only [splitProjAdtEntry?] at hsplit; rw [Option.bind_eq_some_iff] at hsplit
        rcases hsplit with ⟨fieldTys, hftys, hsp⟩; split at hsp <;> try cases hsp
        obtain ⟨a_orig, origTup, hval, hunp, _⟩ := hcodec_loans _ _ _ _ _ _ _ fieldTys rfl hftys
        dsimp only [splitProjAdtBackWrap] at henv'; rw [hftys, hval] at henv'; dsimp only at henv'
        rw [hunp] at henv'; dsimp only at henv'; cases dsr_itree_pure_inj henv'
        exact ⟨fun _ h => h, fun _ => rfl, fun bid hne => by simp [SymExecEnv.preMapBack, SymExecEnv.insertBack, hne]⟩
      | _ => dsimp only [splitProjAdtEntry?] at hsplit; cases hsplit
    | projBorrows σ ty rs =>
      cases ty with
      | adt =>
        dsimp only [splitProjAdtEntry?] at hsplit; rw [Option.bind_eq_some_iff] at hsplit
        rcases hsplit with ⟨fieldTys, hftys, hsp⟩; split at hsp <;> try cases hsp
        dsimp only [splitProjAdtBackWrap] at henv'; rw [hftys] at henv'; cases dsr_itree_pure_inj henv'
        exact ⟨fun _ h => h, fun _ => rfl, fun bid hne => by simp [SymExecEnv.postMapBack, SymExecEnv.insertBack, hne]⟩
      | _ => dsimp only [splitProjAdtEntry?] at hsplit; cases hsplit
    | _ => dsimp only [splitProjAdtEntry?] at hsplit; cases hsplit
  rw [dsr_updateAbsEntries_eq_updateAbs_const Ω hA huniq (pre ++ repl ++ suf)] at hcoh'
  exact dsr_interpAbsDag_splitProj_focus pre e repl suf hA huniq hes hrepl_proj
    (fun _ => hcoh') h_env_pres.1 h_env_pres.2.1 h_env_pres.2.2
    (fun hsc hse => OwnAbsDagEntry_splitProjAdt opaqueAdts pre e repl suf hes hsplit hrs_nd hsc
      (fun ed hed _ => hse ed hed) hno_alias_in hno_alias_out henv' hcodec_loans hcodec_borrows)

end SplitProjIris

/-! ## Section 3: `ToAbsBackSync` & `extractGiveBackSlotFromCarrier?_sound` -/

section ToAbsBackSyncPure

variable {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}

/-- Recursive fuel bound sufficient for `extractGiveBackSlotFromCarrier?`. -/
def symTyFuelDepth : SymTy → Nat
  | .ref _ inner .Mut | .box inner | .pattern inner _ | .array inner _ | .slice inner =>
    symTyFuelDepth inner + 1
  | .tuple elems =>
    (elems.attach.map fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf elems := list_mem_sizeOf_lt he
      symTyFuelDepth e).foldl max 0 + 1
  | _ => 1
termination_by ty => sizeOf ty
decreasing_by all_goals (simp_wf; all_goals try omega)

private theorem dsr_le_foldl_max : ∀ (xs : List Nat) (acc x : Nat), x ∈ xs → x ≤ xs.foldl max acc
  | [], _, _, hx => by cases hx
  | y :: ys, acc, x, hx => by
    simp only [List.foldl_cons]; rcases List.mem_cons.mp hx with rfl | htl
    · have hle : ∀ (zs : List Nat) (a : Nat), a ≤ zs.foldl max a := by
        intro zs; induction zs with | nil => intro a; exact Nat.le_refl _ | cons z zs ih =>
          intro a; simp only [List.foldl_cons]; exact Nat.le_trans (Nat.le_max_left a z) (ih _)
      exact Nat.le_trans (Nat.le_max_right acc x) (hle ys (max acc x))
    · exact dsr_le_foldl_max ys (max acc y) x htl

private theorem dsr_extractGiveBackSeq?_some {ctx : PolyTyCtx Eff krate fd} {elem t_s : SymTy}
    (f : ctx.carrier elem → Option (ctx.carrier t_s))
    (hf : ∀ x : ctx.carrier elem, ∃ y, f x = some y) :
    ∀ xs : List (ctx.carrier elem), ∃ ys, extractGiveBackSeq? ctx f xs = some ys
  | [] => ⟨[], rfl⟩
  | x :: xs => by
    obtain ⟨y, hy⟩ := hf x; obtain ⟨ys, hys⟩ := dsr_extractGiveBackSeq?_some f hf xs
    exact ⟨y :: ys, by simp [extractGiveBackSeq?, hy, hys]⟩

private theorem dsr_unpackRightProd_map_fst (ctx : PolyTyCtx Eff krate fd) :
    ∀ (τs : List SymTy) (a : rightProdType (τs.map ctx.carrier)),
      (unpackRightProd ctx τs a).map Sigma.fst = τs
  | [], _ | [_], _ => rfl
  | τ₁ :: τ₂ :: τs, (_, tl) => by
    simp only [unpackRightProd, List.map_cons]
    exact congrArg (τ₁ :: ·) (dsr_unpackRightProd_map_fst ctx (τ₂ :: τs) tl)

private theorem dsr_rightProdOfTypedList?_some (ctx : PolyTyCtx Eff krate fd) :
    ∀ (τs : List SymTy) (ps : List (Σ τ : SymTy, ctx.carrier τ)),
      ps.map Sigma.fst = τs → ∃ tup, rightProdOfTypedList? ctx τs ps = some tup
  | [], [], _ => ⟨(), rfl⟩
  | [τ], [⟨τ', a⟩], h => by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, _root_.and_true] at h; subst h
    exact ⟨a, by simp [rightProdOfTypedList?]⟩
  | τ₁ :: τ₂ :: rest, ⟨τ', a⟩ :: ps, h => by
    simp only [List.map_cons, List.cons.injEq] at h; rcases h with ⟨rfl, htl⟩
    obtain ⟨tup, htup⟩ := dsr_rightProdOfTypedList?_some ctx (τ₂ :: rest) ps htl
    exact ⟨(a, tup), by simp [rightProdOfTypedList?, htup]⟩
  | [], _ :: _, h | _ :: _, [], h => by simp at h

private theorem dsr_extractGiveBackActive?_some {ctx : PolyTyCtx Eff krate fd} (r : RegionVar)
    (extractOne : (ty : SymTy) → ctx.carrier ty → (slotTy : SymTy) → Option (ctx.carrier slotTy)) :
    ∀ (elems : List SymTy) (origVals : List (Σ τ : SymTy, ctx.carrier τ)),
      origVals.map Sigma.fst = elems →
      (∀ e ∈ elems, ∀ sTy, e.giveBackSlotTy? [r] = some sTy →
        ∀ a_e : ctx.carrier e, ∃ a_s, extractOne e a_e sTy = some a_s) →
      ∃ active, extractGiveBackActive? ctx r extractOne elems origVals = some active ∧
        active.map Sigma.fst = elems.filterMap (·.giveBackSlotTy? [r])
  | [], [], _, _ => ⟨[], rfl, rfl⟩
  | e :: es, ⟨τ', a_e⟩ :: rest, hmap, hex => by
    simp only [List.map_cons, List.cons.injEq] at hmap; rcases hmap with ⟨rfl, htl⟩
    obtain ⟨tl, htl_eq, htl_map⟩ := dsr_extractGiveBackActive?_some r extractOne es rest htl
      fun e' he' => hex e' (.tail _ he')
    simp only [extractGiveBackActive?, htl_eq, List.filterMap_cons]
    cases hgb : τ'.giveBackSlotTy? [r] with
    | none => exact ⟨tl, rfl, htl_map⟩
    | some sTy =>
      obtain ⟨a_s, has⟩ := hex τ' (.head _) sTy hgb a_e
      exact ⟨⟨sTy, a_s⟩ :: tl, by simp [has], by simp [htl_map]⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h

private theorem dsr_symTyFuelDepth_pos (ty : SymTy) : 0 < symTyFuelDepth ty := by
  rw [symTyFuelDepth.eq_def]; split <;> omega

/-- Soundness & completeness of `extractGiveBackSlotFromCarrier?` whenever `symTyFuelDepth ty ≤ fuel`
    and `ty.giveBackSlotTy? [r] = some slotTy`. -/
theorem extractGiveBackSlotFromCarrier?_sound {ctx : PolyTyCtx Eff krate fd} (r : RegionVar) :
    ∀ (fuel : Nat) (ty : SymTy) (a : ctx.carrier ty) (slotTy : SymTy),
      symTyFuelDepth ty ≤ fuel → ty.giveBackSlotTy? [r] = some slotTy →
      ∃ a_s : ctx.carrier slotTy, extractGiveBackSlotFromCarrier? ctx r fuel ty a slotTy = some a_s
  | 0, ty, _, _, hf, _ => absurd (dsr_symTyFuelDepth_pos ty) (by omega)
  | fuel' + 1, ty, a, slotTy, hf, hgb => by
    cases ty with
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never | traitType _ _ =>
      simp [SymTy.giveBackSlotTy?] at hgb
    | ref ρ' inner kind =>
      cases kind with
      | Shared => simp [SymTy.giveBackSlotTy?] at hgb
      | Mut =>
        rw [symTyFuelDepth.eq_def] at hf; dsimp only at hf; rw [SymTy.giveBackSlotTy?] at hgb
        by_cases hρ : ρ' == r
        · simp only [hρ, List.contains_cons, List.contains_nil, Bool.or_false, ↓reduceIte] at hgb
          simp only [extractGiveBackSlotFromCarrier?, hρ, ↓reduceIte]
          cases hgb
          have her : (SymTy.ref ρ' inner .Mut).eraseSlotTy = inner.eraseSlotTy.eraseSlotTy := by
            simp only [SymTy.eraseSlotTy_ref]; exact (dsr_eraseSlotTy_idem inner).symm
          exact ⟨cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a, by simp [her]⟩
        · have hc : ([r].contains ρ') = false := by simpa using hρ
          rw [hc] at hgb
          simp only [extractGiveBackSlotFromCarrier?, hρ, Bool.false_eq_true, ↓reduceIte]
          exact extractGiveBackSlotFromCarrier?_sound r fuel' inner (cast (ctx.carrier_ref ρ' inner .Mut) a) slotTy (by omega) hgb
    | box inner =>
      rw [symTyFuelDepth.eq_def] at hf; dsimp only at hf; rw [SymTy.giveBackSlotTy?] at hgb
      simpa only [extractGiveBackSlotFromCarrier?] using
        extractGiveBackSlotFromCarrier?_sound r fuel' inner (cast (ctx.carrier_box inner) a) slotTy (by omega) hgb
    | pattern base pat =>
      rw [symTyFuelDepth.eq_def] at hf; dsimp only at hf; rw [SymTy.giveBackSlotTy?] at hgb
      simpa only [extractGiveBackSlotFromCarrier?] using
        extractGiveBackSlotFromCarrier?_sound r fuel' base (cast (ctx.carrier_pattern base pat) a) slotTy (by omega) hgb
    | array elem len =>
      rw [symTyFuelDepth.eq_def] at hf; dsimp only at hf; rw [SymTy.giveBackSlotTy?] at hgb
      cases hge : elem.giveBackSlotTy? [r] with
      | none => rw [hge] at hgb; cases hgb
      | some t_s =>
        rw [hge] at hgb; simp only [Option.map_some, Option.some.injEq] at hgb; subst hgb
        obtain ⟨ys, hys⟩ := dsr_extractGiveBackSeq?_some
          (extractGiveBackSlotFromCarrier? ctx r fuel' elem · t_s)
          (fun x => extractGiveBackSlotFromCarrier?_sound r fuel' elem x t_s (by omega) hge)
          (cast (ctx.carrier_array elem len) a)
        exact ⟨cast (ctx.carrier_array t_s len).symm ys, by simp [extractGiveBackSlotFromCarrier?, hys]⟩
    | slice elem =>
      rw [symTyFuelDepth.eq_def] at hf; dsimp only at hf; rw [SymTy.giveBackSlotTy?] at hgb
      cases hge : elem.giveBackSlotTy? [r] with
      | none => rw [hge] at hgb; cases hgb
      | some t_s =>
        rw [hge] at hgb; simp only [Option.map_some, Option.some.injEq] at hgb; subst hgb
        obtain ⟨ys, hys⟩ := dsr_extractGiveBackSeq?_some
          (extractGiveBackSlotFromCarrier? ctx r fuel' elem · t_s)
          (fun x => extractGiveBackSlotFromCarrier?_sound r fuel' elem x t_s (by omega) hge)
          (cast (ctx.carrier_slice elem) a)
        exact ⟨cast (ctx.carrier_slice t_s).symm ys, by simp [extractGiveBackSlotFromCarrier?, hys]⟩
    | tuple elems =>
      rw [symTyFuelDepth.eq_def] at hf; dsimp only at hf; rw [SymTy.giveBackSlotTy?] at hgb
      have helem_ih : ∀ e ∈ elems, ∀ sTy, e.giveBackSlotTy? [r] = some sTy →
          ∀ a_e : ctx.carrier e, ∃ a_s, extractGiveBackSlotFromCarrier? ctx r fuel' e a_e sTy = some a_s := by
        intro e he sTy hsTy a_e
        have hmem_d : symTyFuelDepth e ∈ elems.attach.map (fun x => symTyFuelDepth x.val) :=
          List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach elems ⟨e, he⟩, rfl⟩
        have hle := dsr_le_foldl_max _ 0 _ hmem_d
        exact extractGiveBackSlotFromCarrier?_sound r fuel' e a_e sTy (by omega) hsTy
      obtain ⟨active, hact, hmap⟩ := dsr_extractGiveBackActive?_some r
        (extractGiveBackSlotFromCarrier? ctx r fuel') elems
        (unpackRightProd ctx elems (cast (ctx.carrier_tuple elems) a))
        (dsr_unpackRightProd_map_fst ctx elems _) helem_ih
      rw [dsr_filterMap_attach_eq] at hgb
      simp only [extractGiveBackSlotFromCarrier?, hact]
      cases active with
      | nil => simp only [← hmap, List.map_nil] at hgb; cases hgb
      | cons p₁ tl =>
        cases tl with
        | nil =>
          rcases p₁ with ⟨t₀, a₀⟩; simp only [List.map_cons, List.map_nil] at hmap
          rw [← hmap] at hgb; dsimp only [combineTupleBackTys] at hgb; cases hgb
          exact ⟨a₀, by simp⟩
        | cons p₂ ps =>
          simp only [← hmap] at hgb; dsimp only [combineTupleBackTys] at hgb; cases hgb
          obtain ⟨tup, htup⟩ := dsr_rightProdOfTypedList?_some ctx ((p₁ :: p₂ :: ps).map Sigma.fst) (p₁ :: p₂ :: ps) rfl
          exact ⟨cast (ctx.carrier_tuple _).symm tup, by simp [htup]⟩
    | adt id rs ts cs trs =>
      refine ⟨cast (ctx.carrier_eq_of_eraseSlotTy_eq (dsr_adt_giveBack_eraseSlotTy id rs ts cs trs r slotTy hgb)) a, ?_⟩
      simp only [extractGiveBackSlotFromCarrier?, hgb, Option.isSome_some, ↓reduceIte,
        dsr_adt_giveBack_eraseSlotTy id rs ts cs trs r slotTy hgb, ↓reduceDIte]

def dsr_toAbsSymBMap {ctx : PolyTyCtx Eff krate fd} (σ : SymId) (ty : SymTy)
    (a : ctx.carrier ty) : SlotValMap ctx :=
  ty.projRegions.foldl (fun acc r =>
    match ty.giveBackSlotTy? [r] with
    | some ty_r =>
      match extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
      | some a_r => acc.insert (.proj σ r) ty_r a_r
      | none => acc
    | none => acc) (SlotValMap.empty ctx)

private theorem dsr_toAbsSymBMap_step_ne {ctx : PolyTyCtx Eff krate fd} (σ : SymId) (ty : SymTy)
    (a : ctx.carrier ty) (acc : SlotValMap ctx) (r : RegionVar) {k : BackSlotKey}
    (hk : k ≠ .proj σ r) :
    (match ty.giveBackSlotTy? [r] with
      | some ty_r =>
        match extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
        | some a_r => acc.insert (.proj σ r) ty_r a_r
        | none => acc
      | none => acc) k = acc k := by
  cases ty.giveBackSlotTy? [r] with | none => rfl | some ty_r =>
  dsimp only; cases extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with | none => rfl | some a_r =>
  simp [SlotValMap.insert, hk]

private theorem dsr_toAbsSymBMap_foldl_ne {ctx : PolyTyCtx Eff krate fd} (σ : SymId) (ty : SymTy)
    (a : ctx.carrier ty) :
    ∀ (xs : List RegionVar) (acc : SlotValMap ctx) (k : BackSlotKey),
      (∀ r ∈ xs, k ≠ .proj σ r) →
      (xs.foldl (fun acc r => match ty.giveBackSlotTy? [r] with
        | some ty_r => match extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
          | some a_r => acc.insert (.proj σ r) ty_r a_r | none => acc
        | none => acc) acc) k = acc k
  | [], acc, _, _ => rfl
  | r :: rs, acc, k, hk => by
    simp only [List.foldl_cons]
    rw [dsr_toAbsSymBMap_foldl_ne σ ty a rs _ k (fun r' hr' => hk r' (.tail _ hr'))]
    exact dsr_toAbsSymBMap_step_ne σ ty a acc r (hk r (.head _))

theorem dsr_toAbsSymBMap_dom {ctx : PolyTyCtx Eff krate fd} (σ : SymId) (ty : SymTy)
    (a : ctx.carrier ty) (k : BackSlotKey) :
    (dsr_toAbsSymBMap σ ty a k).isSome = true →
    ∃ r ∈ ty.projRegions, ∃ ty_r, k = .proj σ r ∧ ty.giveBackSlotTy? [r] = some ty_r := by
  intro hs; unfold dsr_toAbsSymBMap at hs
  rcases dsr_foldl_mem_dom ty.projRegions _
      (fun k => ∃ r ∈ ty.projRegions, ∃ ty_r, k = .proj σ r ∧ ty.giveBackSlotTy? [r] = some ty_r)
      (fun acc r hr k' h' => by
        cases hg : ty.giveBackSlotTy? [r] with
        | none => rw [hg] at h'; exact Or.inl h'
        | some ty_r =>
          rw [hg] at h'; dsimp only at h'
          cases hex : extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
          | none => rw [hex] at h'; exact Or.inl h'
          | some a_r =>
            rw [hex] at h'; by_cases hk : k' = .proj σ r
            · subst hk; exact Or.inr ⟨r, hr, ty_r, rfl, hg⟩
            · simp [SlotValMap.insert, hk] at h'; exact Or.inl h')
      (SlotValMap.empty ctx) k hs with h0 | hres
  · simp [SlotValMap.empty] at h0
  · exact hres

theorem dsr_toAbsSymBMap_at_region {ctx : PolyTyCtx Eff krate fd} (σ : SymId) (ty : SymTy)
    (a : ctx.carrier ty) :
    ∀ (xs : List RegionVar) (acc : SlotValMap ctx) (r₀ : RegionVar) (ty₀ : SymTy) (a₀ : ctx.carrier ty₀),
      xs.Nodup → r₀ ∈ xs → ty.giveBackSlotTy? [r₀] = some ty₀ →
      extractGiveBackSlotFromCarrier? ctx r₀ 32 ty a ty₀ = some a₀ →
      (xs.foldl (fun acc r => match ty.giveBackSlotTy? [r] with
        | some ty_r => match extractGiveBackSlotFromCarrier? ctx r 32 ty a ty_r with
          | some a_r => acc.insert (.proj σ r) ty_r a_r | none => acc
        | none => acc) acc) (.proj σ r₀) = some ⟨ty₀, a₀⟩ := by
  intro xs acc r₀ ty₀ a₀ hnd hr hgb hex
  obtain ⟨pre, suf, rfl⟩ := List.mem_iff_append.mp hr
  simp only [List.nodup_append, List.nodup_cons] at hnd
  rw [List.foldl_append, List.foldl_cons,
    dsr_toAbsSymBMap_foldl_ne σ ty a suf _ (.proj σ r₀) fun r' hr' heq =>
      hnd.2.1.1 ((BackSlotKey.proj.inj heq).2 ▸ hr')]
  simp [hgb, hex, SlotValMap.insert]

end ToAbsBackSyncPure

end Aeneas.IrisWP
