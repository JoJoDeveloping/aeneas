/-
  Phase-2 Lockstep `OwnWireOrigAt` / `NestedInnerWireAgreedPins` Relay Helpers
  (`Aeneas.IrisWP.CharonStateOpsSplitPendingWireStep`, Milestone `M50` / Phase 2).

  Companion module importing `Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingRelayInst`
  (`≤ 3,150` LoC, `0` `sorry`, `0` banned tokens):
  - `spTyHasNoBorrowAdtOrSlice`, `sph_spTyHasNoBorrowAdtOrSlice_of_argOK`,
  - `sph_wireOrigAt_step_idx_pins`, `sph_nestedInnerWireAgreedPinsStep_nextIdx_eq`,
  - `sph_ownWireOrigAtStep_fuel_indep`, `sph_splitPendingRelayAtSlot_fuel_indep`,
  - `sph_nestedMutCount_zero_of_hasBorrows_false`, `sph_nestedMutCount_eq_wireLeafCount_of_noSymB_r`,
  - `sph_wireOrigAt_relay_step` (discharging pinned & unpinned `.borrowMut` leaves plus `.symB`).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingRelayInst

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Lockstep `OwnWireOrigAt` / `splitPendingPostMap` Step Relay -/

section SplitPendingWireStepSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
def spTyHasNoBorrowAdtOrSlice : SymTy → Bool
  | .pattern b _ | .box b => spTyHasNoBorrowAdtOrSlice b
  | .ref _ inner .Mut => !inner.hasBorrows || spTyHasNoBorrowAdtOrSlice inner
  | .tuple elems => elems.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf elems := list_mem_sizeOf_lt he
      !e.hasBorrows || spTyHasNoBorrowAdtOrSlice e
  | .array elem _ => !elem.hasBorrows || spTyHasNoBorrowAdtOrSlice elem
  | .slice elem => !elem.hasBorrows
  | .adt _ _ _ _ _ => false
  | _ => true
termination_by τ => sizeOf τ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sph_symTyFuelSize_pos (τ : SymTy) : 1 ≤ symTyFuelSize τ := by
  cases τ <;> simp [symTyFuelSize] <;> omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_spTyHasNoBorrowAdtOrSlice_of_argOK :
    ∀ {v : SymVal} {τ : SymTy},
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      SpNoBorrowSlice v τ →
      (∀ σ τ_s, SpNestedSymBAt σ τ_s v τ → τ_s.hasBorrows = true → spTyHasNoBorrowAdtOrSlice τ_s = true) →
      τ.hasBorrows = true → spTyHasNoBorrowAdtOrSlice τ = true := by
  intro v; induction v using SymVal.ind with
  | symB σ ty_s =>
    intro τ ⟨_, hok⟩ _ hsym hbt
    have heq : ty_s = τ := by
      rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
    subst heq; exact hsym σ ty_s .here hbt
  | borrowMut _ w ih =>
    intro τ ⟨R, hok⟩ hnbs hsym _
    cases τ with
    | ref _ inner rk => cases rk with
      | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      | Mut =>
        rw [spTyHasNoBorrowAdtOrSlice]; cases hbi : inner.hasBorrows with
        | false => simp
        | true =>
          simp only [hbi, Bool.not_true, Bool.false_eq_true, Bool.false_or]
          exact ih ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
            (by simpa [SpNoBorrowSlice] using hnbs) (fun σ τ_s hm => hsym σ τ_s (.borrowMut hm)) rfl
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowShr _ _ =>
    intro τ ⟨_, hok⟩ _ _ _; cases τ with
    | ref _ _ rk => cases rk with
      | Mut => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      | Shared => rw [spTyHasNoBorrowAdtOrSlice]
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | box w ih =>
    intro τ ⟨R, hok⟩ hnbs hsym hbt; cases τ with
    | box inner =>
      rw [spTyHasNoBorrowAdtOrSlice]
      exact ih ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
        (by simpa [SpNoBorrowSlice] using hnbs) (fun σ τ_s hm => hsym σ τ_s (.box hm)) (by simpa [SymTy.hasBorrows] using hbt)
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple vs ih =>
    intro τ ⟨R, hok⟩ hnbs hsym _; obtain ⟨ts, rfl, hlen⟩ := (sp_sc_argOK_container_shape ⟨R, hok⟩).1 vs rfl
    rw [spTyHasNoBorrowAdtOrSlice, List.all_eq_true]; intro ⟨e, he⟩ _
    cases hbe : e.hasBorrows with
    | false => simp
    | true =>
      simp only [hbe, Bool.not_true, Bool.false_eq_true, Bool.false_or]
      obtain ⟨k, hkt, rfl⟩ := List.mem_iff_getElem.mp he
      have hkv : k < vs.length := hlen.symm ▸ hkt
      have hzm : (⟨vs[k], List.getElem_mem hkv⟩, ts[k]) ∈ vs.attach.zip ts := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hkv], by simp⟩
      have hmem_z : (vs[k], ts[k]) ∈ vs.zip ts := by rw [List.mem_iff_getElem]; exact ⟨k, by simp [hkv, hkt], by simp⟩
      exact ih vs[k] (List.getElem_mem hkv)
        ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm)⟩
        ((by simpa [SpNoBorrowSlice] using hnbs).2 _ hmem_z) (fun σ τ_s hm => hsym σ τ_s (.tuple hmem_z hm)) rfl
  | array _ es ih =>
    intro τ ⟨R, hok⟩ hnbs hsym hbt; obtain ⟨el, len, rfl, _⟩ := (sp_sc_argOK_container_shape ⟨R, hok⟩).2.2.1 _ es rfl
    rw [spTyHasNoBorrowAdtOrSlice]; cases hbe : el.hasBorrows with
    | false => simp
    | true =>
      have hne : es ≠ [] := fun hn => by
        rw [hn] at hbt; cases hok with | inl h | inr h =>
          simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq, List.length_nil] at h
          have := h.1; subst this; cases hn; simp [SymTy.hasBorrows] at hbt
      obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil es hne
      simp only [hbe, Bool.not_true, Bool.false_eq_true, Bool.false_or]
      exact ih e₀ he₀
        ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e₀, he₀⟩ (List.mem_attach _ _))⟩
        ((by simpa [SpNoBorrowSlice] using hnbs) e₀ he₀) (fun σ τ_s hm => hsym σ τ_s (.array he₀ hm)) rfl
  | slice _ es ih =>
    intro τ ⟨R, hok⟩ hnbs _ _; obtain ⟨el, rfl⟩ := (sp_sc_argOK_container_shape ⟨R, hok⟩).2.2.2 _ es rfl
    rw [spTyHasNoBorrowAdtOrSlice]; simpa [SpNoBorrowSlice] using hnbs
  | _ => intro τ ⟨_, hok⟩ _ _ hbt; cases τ <;> rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag, SymTy.hasBorrows] at h hbt

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sph_spWireOrigLeafCount_zero_of_giveBack_none {r : RegionVar} (hr : r ≠ .erased) :
    ∀ {τ : SymTy}, (!τ.hasBorrows || spTyHasNoBorrowAdtOrSlice τ) = true →
      τ.giveBackSlotTy? [r] = none → spWireOrigLeafCount r τ = 0 := by
  have hcomb : ∀ (xs : List SymTy), xs ≠ [] → (combineTupleBackTys xs).isSome = true
    | [], h => absurd rfl h | [_], _ => by simp [combineTupleBackTys] | _ :: _ :: _, _ => by simp [combineTupleBackTys]
  intro τ; induction τ using SymTy.ind with
  | pattern b _ ih | box b ih =>
    intro hc hg
    have hc' : (!b.hasBorrows || spTyHasNoBorrowAdtOrSlice b) = true := by
      rcases Bool.or_eq_true _ _ |>.mp hc with hnb | hcl
      · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (by simpa [SymTy.hasBorrows] using hnb))
      · rw [spTyHasNoBorrowAdtOrSlice] at hcl; exact Bool.or_eq_true _ _ |>.mpr (Or.inr hcl)
    rw [spWireOrigLeafCount]; exact ih hc' (by simpa [SymTy.giveBackSlotTy?] using hg)
  | ref ρ inner rk ih =>
    intro hc hg; cases rk with
    | Shared => rw [spWireOrigLeafCount]
    | Mut =>
      rw [SymTy.giveBackSlotTy?] at hg; dsimp only at hg
      have hne : ρ ≠ r := fun heq => by subst heq; simp [List.contains] at hg
      have hcf : ([r] : List RegionVar).contains ρ = false := by simp [List.contains, hne]
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hg
      have hc' : (!inner.hasBorrows || spTyHasNoBorrowAdtOrSlice inner) = true := by
        rcases Bool.or_eq_true _ _ |>.mp hc with hnb | hcl
        · simp [SymTy.hasBorrows] at hnb
        · rw [spTyHasNoBorrowAdtOrSlice] at hcl; exact hcl
      have hb : (ρ != .erased && ρ == r) = false := by cases ρ <;> simp [beq_false_of_ne hne]
      rw [spWireOrigLeafCount, hb]; exact ih hc' hg
  | tuple elems ih =>
    intro hc hg; rw [spWireOrigLeafCount, List.sum_eq_zero_iff]; intro n hn
    simp only [List.mem_map] at hn; rcases hn with ⟨⟨e, he⟩, _, rfl⟩
    have hc' : (!e.hasBorrows || spTyHasNoBorrowAdtOrSlice e) = true := by
      rcases Bool.or_eq_true _ _ |>.mp hc with hnb | hcl
      · simp only [SymTy.hasBorrows, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at hnb
        exact Bool.or_eq_true _ _ |>.mpr (Or.inl (by simp [hnb ⟨e, he⟩]))
      · rw [spTyHasNoBorrowAdtOrSlice, List.all_eq_true] at hcl; exact hcl ⟨e, he⟩ (List.mem_attach _ _)
    have hg' : e.giveBackSlotTy? [r] = none := by
      cases h0 : e.giveBackSlotTy? [r] with | none => rfl | some s =>
        exfalso; rw [SymTy.giveBackSlotTy?] at hg
        have hne : (elems.attach.filterMap fun ⟨x, _⟩ => x.giveBackSlotTy? [r]) ≠ [] := fun hn => by
          have hf := List.filterMap_eq_nil_iff.mp hn ⟨e, he⟩ (List.mem_attach _ _); rw [h0] at hf; cases hf
        have hsm := hcomb _ hne; rw [hg] at hsm; cases hsm
    exact ih e he hc' hg'
  | array elem len ih =>
    intro hc hg; rw [spWireOrigLeafCount]
    have hc' : (!elem.hasBorrows || spTyHasNoBorrowAdtOrSlice elem) = true := by
      rcases Bool.or_eq_true _ _ |>.mp hc with hnb | hcl
      · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (by simpa [SymTy.hasBorrows] using hnb))
      · rw [spTyHasNoBorrowAdtOrSlice] at hcl; exact hcl
    have hg' : elem.giveBackSlotTy? [r] = none := by rw [SymTy.giveBackSlotTy?] at hg; cases h : elem.giveBackSlotTy? [r] <;> simp_all
    rw [ih hc' hg', Nat.mul_zero]
  | adt _ _ _ _ _ =>
    intro hc _
    rcases Bool.or_eq_true _ _ |>.mp hc with hnb | hcl
    · have hnb' : (SymTy.adt _ _ _ _ _).hasBorrows = false := Bool.eq_false_iff.mpr fun ht => by simp [ht] at hnb
      exact absurd (sp_hasBorrows_false_imp_not_containsRegion r hnb') (fun _ => by rw [spWireOrigLeafCount])
    · rw [spTyHasNoBorrowAdtOrSlice] at hcl; cases hcl
  | _ => intro _ _; rw [spWireOrigLeafCount]

private theorem sph_wireOrigAt_step_idx_pins
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan) (r : RegionVar) (hr_ne : r ≠ .erased) :
    ∀ (fuel idx : Nat) (ty_orig : SymTy) (pins : List MrPlace) (slotTy : SymTy) (a_slot : sc.ctx.carrier slotTy),
      symTyFuelSize ty_orig ≤ fuel →
      spTyHasNoBorrowAdtOrSlice ty_orig = true →
      ty_orig.giveBackSlotTy? [r] = some slotTy →
      spCarrierArrayLensMatch sc.ctx r ty_orig slotTy a_slot →
      (OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
        fuel idx ty_orig pins slotTy.eraseSlotTy (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem slotTy).symm) a_slot)).2 =
        (idx + spWireOrigLeafCount r ty_orig, pins.drop (spWireOrigLeafCount r ty_orig)) := by
  intro fuel; induction fuel with
  | zero => intro _ ty_orig _ _ _ h; have := sph_symTyFuelSize_pos ty_orig; omega
  | succ fuel' ih =>
    intro idx ty_orig pins slotTy a_slot hfuel hclean hgb hal
    rw [OwnWireOrigAtStep.eq_def]; dsimp only
    cases ty_orig with
    | pattern base _ | box base =>
      have hf' : symTyFuelSize base ≤ fuel' := by
        cases ‹SymTy› <;> simp [symTyFuelSize] at hfuel <;> omega
      rw [spWireOrigLeafCount]
      exact ih idx base pins slotTy a_slot hf' (by simpa [spTyHasNoBorrowAdtOrSlice] using hclean)
        (by simpa [SymTy.giveBackSlotTy?] using hgb) (by simpa [spCarrierArrayLensMatch] using hal)
    | ref ρ inner rk => cases rk with | Shared => rw [SymTy.giveBackSlotTy?] at hgb; cases hgb | Mut =>
      dsimp only; by_cases hρ : ρ = r
      · subst hρ; have hb : (ρ != .erased && ρ == ρ) = true := by cases ρ <;> simp_all
        simp only [beq_self_eq_true, ↓reduceIte, spWireOrigLeafCount, hb, List.drop_one]
      · have hbf : (ρ == r) = false := beq_false_of_ne hρ
        have hcf : ([r] : List RegionVar).contains ρ = false := by simp [List.contains, hρ]
        have hbb : (ρ != .erased && ρ == r) = false := by simp [hbf]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, spWireOrigLeafCount, hbb]
        have hgb' : inner.giveBackSlotTy? [r] = some slotTy := by rw [SymTy.giveBackSlotTy?] at hgb; simpa [hcf] using hgb
        have hbt_i : inner.hasBorrows = true := by
          cases h0 : inner.hasBorrows with | true => rfl | false =>
            exfalso; rw [sp_giveBackSlotTy?_none_of_hasBorrows_false [r] h0] at hgb'; cases hgb'
        have hcl' : spTyHasNoBorrowAdtOrSlice inner = true := by
          rw [spTyHasNoBorrowAdtOrSlice] at hclean; simpa [hbt_i] using hclean
        have hf' : symTyFuelSize inner ≤ fuel' := by have := sph_symTyFuel_mono.2.1 ρ inner .Mut; omega
        exact ih idx inner pins slotTy a_slot hf' hcl' hgb' (by rw [spCarrierArrayLensMatch] at hal; simpa [hbf] using hal)
    | tuple elems =>
      have hact_eq : (elems.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) = elems.filterMap (·.giveBackSlotTy? [r]) := by
        clear hgb hfuel hclean hal ih; induction elems with | nil => rfl | cons e es ihe =>
          simp only [List.attach_cons, List.filterMap_cons, List.filterMap_map]; cases e.giveBackSlotTy? [r] <;> simp [ihe]
      rw [SymTy.giveBackSlotTy?, hact_eq] at hgb
      let activeTys := elems.filterMap (·.giveBackSlotTy? [r])
      let activeElems := elems.filter (fun e => (e.giveBackSlotTy? [r]).isSome)
      have hact_map : ∀ (es : List SymTy),
          (es.filterMap (·.giveBackSlotTy? [r])).length = (es.filter (fun e => (e.giveBackSlotTy? [r]).isSome)).length ∧
          ∀ (k : Nat) (hk : k < (es.filterMap (·.giveBackSlotTy? [r])).length),
            ((es.filter (fun e => (e.giveBackSlotTy? [r]).isSome))[k]'(by omega)).giveBackSlotTy? [r] =
              some ((es.filterMap (·.giveBackSlotTy? [r]))[k]'hk) := by
        intro es; induction es with | nil => exact ⟨rfl, fun _ h => by cases h⟩ | cons x xs ihx =>
          cases hx : x.giveBackSlotTy? [r] with
          | none => simp only [List.filterMap_cons, List.filter_cons, hx, Option.isSome_none]; exact ihx
          | some sx =>
            simp only [List.filterMap_cons, List.filter_cons, hx, Option.isSome_some, List.length_cons]
            refine ⟨congrArg Nat.succ ihx.1, fun k hk => ?_⟩
            cases k with | zero => exact hx | succ k' => exact ihx.2 k' (by omega)
      have hclean_el : ∀ e ∈ elems, (!e.hasBorrows || spTyHasNoBorrowAdtOrSlice e) = true := fun e he => by
        rw [spTyHasNoBorrowAdtOrSlice, List.all_eq_true] at hclean; exact hclean ⟨e, he⟩ (List.mem_attach _ _)
      cases hact : activeTys with
      | nil => rw [hact] at hgb; simp [combineTupleBackTys] at hgb
      | cons t₀ rest =>
        cases rest with
        | nil =>
          simp only [hact, combineTupleBackTys, Option.some.injEq] at hgb; subst hgb
          have hl1 : activeElems.length = 1 := by dsimp only [activeElems]; rw [← (hact_map elems).1]; simp [activeTys, hact]
          obtain ⟨e₀, he₀⟩ : ∃ e₀, activeElems = [e₀] := by
            cases activeElems with | nil => simp at hl1 | cons x xs => cases xs with | nil => exact ⟨x, rfl⟩ | cons _ _ => simp at hl1
          have hgb₀ : e₀.giveBackSlotTy? [r] = some slotTy := by
            have h0 := (hact_map elems).2 0 (by simp [activeTys, hact]); simpa [activeElems, he₀, activeTys, hact] using h0
          have he_mem : e₀ ∈ elems := (List.mem_filter.mp (he₀ ▸ .head _)).1
          have hbt₀ : e₀.hasBorrows = true := by
            cases h0 : e₀.hasBorrows with | true => rfl | false =>
              exfalso; rw [sp_giveBackSlotTy?_none_of_hasBorrows_false [r] h0] at hgb₀; cases hgb₀
          have hcl₀ : spTyHasNoBorrowAdtOrSlice e₀ = true := by simpa [hbt₀] using hclean_el e₀ he_mem
          have hf₀ : symTyFuelSize e₀ ≤ fuel' := by have := sph_symTyFuel_mono.2.2.1 elems e₀ he_mem; omega
          have hal₀ : spCarrierArrayLensMatch sc.ctx r e₀ slotTy a_slot := by
            rw [spCarrierArrayLensMatch] at hal; dsimp only at hal; simpa [takeSlotArgForTuple?, takeSlotArgForActiveTys?, hact, he₀] using hal
          rw [he₀]; dsimp only
          have hrec := ih idx e₀ pins slotTy a_slot hf₀ hcl₀ hgb₀ hal₀
          have hsum_eq : (elems.attach.map fun p => spWireOrigLeafCount r p.1).sum = spWireOrigLeafCount r e₀ := by
            clear hrec ih hfuel hal; have hcount : (elems.filter (fun e => (e.giveBackSlotTy? [r]).isSome)).length = 1 := by simpa [activeElems] using hl1
            obtain ⟨k, hkt, hgk⟩ := List.mem_iff_getElem.mp he_mem
            have hmem_k : elems[k] ∈ activeElems := hgk ▸ (he₀ ▸ .head _)
            have hother : ∀ j (hj : j < elems.length), j ≠ k → elems[j].giveBackSlotTy? [r] = none := by
              intro j hj hne; cases hg : elems[j].giveBackSlotTy? [r] with | none => rfl | some s =>
                exfalso; have hm_j := List.mem_filter.mpr ⟨List.getElem_mem hj, by simp [hg]⟩
                clear hgb₀ hgk he_mem hclean_el hact; induction elems generalizing k j with
                | nil => cases hkt
                | cons y ys ihy => cases k with
                  | zero => cases j with | zero => exact hne rfl | succ j' =>
                    simp only [List.filter_cons] at hcount; have hpy := (List.mem_filter.mp (he₀ ▸ .head _)).2
                    simp only [hpy, ↓reduceIte, List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff, List.filter_eq_nil_iff] at hcount
                    exact absurd (by simp [hg]) (hcount (ys[j']) (List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
                  | succ k' => cases j with
                    | zero =>
                      simp only [List.filter_cons] at hcount; simp only [List.getElem_cons_zero] at hg
                      simp only [hg, Option.isSome_some, ↓reduceIte, List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff, List.filter_eq_nil_iff] at hcount
                      exact absurd (List.mem_filter.mp (he₀ ▸ .head _)).2 (hcount (ys[k']) (List.getElem_mem (Nat.lt_of_succ_lt_succ hkt)))
                    | succ j' =>
                      simp only [List.filter_cons] at hcount; split at hcount; simp at hcount
                      exact ihy hcount (Nat.lt_of_succ_lt_succ hkt) (Nat.lt_of_succ_lt_succ hj) (fun h => hne (congrArg Nat.succ h)) (by simpa using hm_j) hg
            have hsum_all : ∀ (ws : List SymTy) (k₀ : Nat) (hk0 : k₀ < ws.length),
                (∀ w ∈ ws, (!w.hasBorrows || spTyHasNoBorrowAdtOrSlice w) = true) →
                (∀ j (hj : j < ws.length), j ≠ k₀ → ws[j].giveBackSlotTy? [r] = none) →
                (ws.attach.map fun p => spWireOrigLeafCount r p.1).sum = spWireOrigLeafCount r ws[k₀] := by
              intro ws; induction ws with | nil => intro _ hk0; cases hk0 | cons w ws ihw =>
                intro k₀ hk0 hcw ho_w
                simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.sum_cons]
                cases k₀ with
                | zero =>
                  have hs0 : (ws.attach.map fun p => spWireOrigLeafCount r p.1).sum = 0 := by
                    rw [List.sum_eq_zero_iff]; intro n hn; simp only [List.mem_map] at hn; rcases hn with ⟨⟨x, hx⟩, _, rfl⟩
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
                    exact sph_spWireOrigLeafCount_zero_of_giveBack_none hr_ne (hcw _ (.tail _ (List.getElem_mem hj)))
                      (ho_w (j + 1) (Nat.succ_lt_succ hj) (by omega))
                  rw [hs0, Nat.add_zero]; rfl
                | succ k' =>
                  have hz := sph_spWireOrigLeafCount_zero_of_giveBack_none hr_ne (hcw _ (.head _)) (ho_w 0 (Nat.zero_lt_succ _) (by omega))
                  rw [hz, Nat.zero_add]
                  exact ihw k' (Nat.lt_of_succ_lt_succ hk0) (fun z hz' => hcw z (.tail _ hz'))
                    fun j hj hne => ho_w (j + 1) (Nat.succ_lt_succ hj) (fun h => hne (Nat.succ.inj h))
            exact hgk ▸ hsum_all elems k hkt hclean_el hother
          rw [spWireOrigLeafCount, hsum_eq]; exact hrec
        | cons t₁ rest' =>
          simp only [hact, combineTupleBackTys, Option.some.injEq] at hgb; subst hgb
          have hl_ge : activeElems.length = (t₀ :: t₁ :: rest').length := by
            dsimp only [activeElems]; rw [← (hact_map elems).1]; exact congrArg List.length hact
          obtain ⟨e₀, e₁, es', he_eq⟩ : ∃ e₀ e₁ es', activeElems = e₀ :: e₁ :: es' := by
            cases activeElems with | nil => simp at hl_ge | cons a l1 => cases l1 with | nil => simp at hl_ge | cons b l2 => exact ⟨a, b, l2, rfl⟩
          rw [he_eq]; dsimp only
          simp only [SymTy.eraseSlotTy, map_attach_eq_core]
          have hlen_er : ((t₀ :: t₁ :: rest').map SymTy.eraseSlotTy).length = (e₀ :: e₁ :: es').length := by
            rw [List.length_map, ← he_eq]; exact hl_ge.symm
          simp only [hlen_er, ↓reduceDIte]
          let a_tup := cast (sc.ctx.carrier_tuple (t₀ :: t₁ :: rest')) a_slot
          let a_er := cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem (.tuple (t₀ :: t₁ :: rest'))).symm) a_slot
          let a_tup_er := cast (sc.ctx.carrier_tuple ((t₀ :: t₁ :: rest').map SymTy.eraseSlotTy)) a_er
          have heq_tup : HEq a_tup a_tup_er := (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
          have hup := sph_unpackRightProd_eraseSlotTy (t₀ :: t₁ :: rest') a_tup a_tup_er heq_tup
          let sv := unpackRightProd sc.ctx (t₀ :: t₁ :: rest') a_tup
          have hmap_sv : (unpackRightProd sc.ctx ((t₀ :: t₁ :: rest').map SymTy.eraseSlotTy) a_tup_er) =
              sv.map (fun ⟨τ, a⟩ => ⟨τ.eraseSlotTy, cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem τ).symm) a⟩) := by
            apply List.ext_getElem
            · rw [sc.ctx.unpackRightProd_length, List.length_map, List.length_map, sc.ctx.unpackRightProd_length]
            · intro i hi _; simp only [List.getElem_map]
              have hi' : i < (t₀ :: t₁ :: rest').length := by rw [sc.ctx.unpackRightProd_length, List.length_map] at hi; exact hi
              have hu := hup.2.2 i hi'; exact Sigma.ext hu.2.1 ((cast_heq _ _).trans hu.2.2.symm)
          rw [spCarrierArrayLensMatch] at hal; dsimp only at hal
          have htk_eq : takeSlotArgForTuple? sc.ctx r elems (.tuple (t₀ :: t₁ :: rest')) a_slot = some sv := by
            dsimp only [takeSlotArgForTuple?, takeSlotArgForActiveTys?]; rw [hact]; rfl
          rw [htk_eq] at hal
          have hl_ae_sv : (e₀ :: e₁ :: es').length = sv.length := by rw [← he_eq, hl_ge, sc.ctx.unpackRightProd_length]
          have hwalk : ∀ (ae : List SymTy) (sv' : List (Σ τ, sc.ctx.carrier τ)) (idx' : Nat) (pins' : List MrPlace),
              ae.length = sv'.length → (∀ e ∈ ae, e ∈ elems) →
              (∀ k (hk : k < ae.length), ae[k].giveBackSlotTy? [r] = some (sv'[k]'(by omega)).1 ∧
                spCarrierArrayLensMatch sc.ctx r ae[k] (sv'[k]'(by omega)).1 (sv'[k]'(by omega)).2) →
              (OwnWireOrigAtTuple sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
                fuel' idx' ae (sv'.map fun ⟨τ, a⟩ => ⟨τ.eraseSlotTy, cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem τ).symm) a⟩) pins').2 =
              (idx' + (ae.map (spWireOrigLeafCount r)).sum, pins'.drop (ae.map (spWireOrigLeafCount r)).sum) := by
            intro ae; induction ae with
            | nil => intro sv' idx' pins' hl _ _; cases sv' <;> try simp at hl; rw [OwnWireOrigAtTuple.eq_def]; simp
            | cons e ae iha =>
              intro sv' idx' pins' hl hsub hsv; cases sv' with | nil => simp at hl | cons ⟨τ₀, a₀⟩ sv' =>
                have he_m := hsub e (.head _)
                obtain ⟨hgb_e, hal_e⟩ := hsv 0 (by simp)
                have hbt_e : e.hasBorrows = true := by
                  cases h0 : e.hasBorrows with | true => rfl | false =>
                    exfalso; rw [sp_giveBackSlotTy?_none_of_hasBorrows_false [r] h0] at hgb_e; cases hgb_e
                have hcl_e : spTyHasNoBorrowAdtOrSlice e = true := by simpa [hbt_e] using hclean_el e he_m
                have hf_e : symTyFuelSize e ≤ fuel' := by have := sph_symTyFuel_mono.2.2.1 elems e he_m; omega
                have hstep0 := ih idx' e pins' τ₀ a₀ hf_e hcl_e hgb_e hal_e
                have hrec := iha sv' (idx' + spWireOrigLeafCount r e) (pins'.drop (spWireOrigLeafCount r e)) (Nat.succ.inj hl)
                  (fun z hz => hsub z (.tail _ hz)) (fun k hk => hsv (k + 1) (Nat.succ_lt_succ hk))
                rw [OwnWireOrigAtTuple.eq_def]; dsimp only [List.map_cons]
                rw [hstep0] at hrec ⊢; dsimp only at hrec ⊢; rw [hrec]
                simp only [List.sum_cons, List.drop_drop]; exact Prod.ext (by omega) (by rw [Nat.add_comm])
          have hsum_act : ((e₀ :: e₁ :: es').map (spWireOrigLeafCount r)).sum = (elems.attach.map fun p => spWireOrigLeafCount r p.1).sum := by
            rw [← he_eq]; clear hgb hact hmap_sv hwalk ih hfuel hal
            induction elems with | nil => simp [activeElems] | cons e es ihe =>
              simp only [activeElems, List.filter_cons, List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.sum_cons]
              have hrest := ihe (fun z hz => hclean_el z (.tail _ hz))
              cases hg : e.giveBackSlotTy? [r] with
              | some _ => simp [hg, hrest]
              | none =>
                have hz := sph_spWireOrigLeafCount_zero_of_giveBack_none hr_ne (hclean_el e (.head _)) hg
                simp [hg, hz, hrest]
          rw [hmap_sv, hwalk (e₀ :: e₁ :: es') sv idx pins hl_ae_sv
            (fun e he => (List.mem_filter.mp (he_eq ▸ he)).1)
            (fun k hk => by
              have hkt : k < (t₀ :: t₁ :: rest').length := by omega
              have hfst : sv[k].1 = (t₀ :: t₁ :: rest')[k] := sc.ctx.unpackRightProd_fst_eq_getElem _ _ k hkt
              have hgb_k := (hact_map elems).2 k (by simp [activeTys, hact]; exact hkt)
              have ht_k : (elems.filterMap (·.giveBackSlotTy? [r]))[k] = (t₀ :: t₁ :: rest')[k] := by simp [activeTys, hact]
              have ha_k : activeElems[k]'(by omega) = (e₀ :: e₁ :: es')[k] := by simp [he_eq]
              rw [ht_k, ← hfst] at hgb_k; rw [ha_k] at hgb_k
              have hp_z : (activeElems[k]'(by omega), sv[k]'(by omega)) ∈ activeElems.zip sv := by
                have := List.getElem_zip (l₁ := activeElems) (l₂ := sv) (by simp [hl_ge, sc.ctx.unpackRightProd_length]; exact hkt)
                rw [← this]; exact List.getElem_mem _
              exact ⟨hgb_k, ha_k ▸ hal.2 _ hp_z⟩), hsum_act]; rfl
    | array el len =>
      rw [SymTy.giveBackSlotTy?] at hgb; simp only [Option.map_eq_some_iff] at hgb
      rcases hgb with ⟨t_s, hgb_el, rfl⟩
      rw [spCarrierArrayLensMatch] at hal; dsimp only at hal
      rcases hal with ⟨_, hlen_xs, hal_xs⟩
      simp only [SymTy.eraseSlotTy, beq_self_eq_true, hlen_xs, Bool.and_self, ↓reduceIte]
      let xs := cast (sc.ctx.carrier_array t_s len) a_slot
      let xs_er := cast (sc.ctx.carrier_array t_s.eraseSlotTy len)
        (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem (.array t_s len)).symm) a_slot)
      have heq_xs : HEq (xs.map (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm))) xs_er := by
        have hca := sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm; cases hca
        exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
      have hlen_er : xs.length = xs_er.length := by
        rw [← List.length_map (f := cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm))]
        exact congrArg List.length (eq_of_heq heq_xs)
      have hbt_el : el.hasBorrows = true := by
        cases h0 : el.hasBorrows with | true => rfl | false =>
          exfalso; rw [sp_giveBackSlotTy?_none_of_hasBorrows_false [r] h0] at hgb_el; cases hgb_el
      have hcl_el : spTyHasNoBorrowAdtOrSlice el = true := by rw [spTyHasNoBorrowAdtOrSlice] at hclean; simpa [hbt_el] using hclean
      have hf_el : symTyFuelSize el ≤ fuel' := by have := sph_symTyFuel_mono.2.2.2.1 el len; omega
      have hseq : ∀ (gs_x : List (sc.ctx.carrier t_s)) (gs_er : List (sc.ctx.carrier t_s.eraseSlotTy))
          (idx' : Nat) (pins' : List MrPlace),
          gs_x.length = gs_er.length →
          (∀ i (hi : i < gs_x.length), HEq (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm) gs_x[i]) (gs_er[i]'(by omega))) →
          (∀ gx ∈ gs_x, spCarrierArrayLensMatch sc.ctx r el t_s gx) →
          (OwnWireOrigAtSeq sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
            fuel' el t_s.eraseSlotTy idx' gs_er pins').2 =
          (idx' + gs_x.length * spWireOrigLeafCount r el, pins'.drop (gs_x.length * spWireOrigLeafCount r el)) := by
        intro gs_x; induction gs_x with
        | nil => intro gs_er idx' pins' h _ _; cases gs_er <;> try simp at h; rw [OwnWireOrigAtSeq.eq_def]; simp
        | cons gx gs_x ihg =>
          intro gs_er idx' pins' h heq hal_g; cases gs_er with | nil => simp at h | cons g_er gs_er =>
            have heq0 : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm) gx = g_er := eq_of_heq (heq 0 (Nat.zero_lt_succ _))
            have hstep0 := ih idx' el pins' t_s gx hf_el hcl_el hgb_el (hal_g gx (.head _))
            rw [heq0] at hstep0
            have hrec := ihg gs_er (idx' + spWireOrigLeafCount r el) (pins'.drop (spWireOrigLeafCount r el))
              (Nat.succ.inj h) (fun i hi => heq (i + 1) (Nat.succ_lt_succ hi)) (fun z hz => hal_g z (.tail _ hz))
            rw [OwnWireOrigAtSeq.eq_def]; dsimp only
            rw [hstep0] at hrec ⊢; dsimp only at hrec ⊢; rw [hrec]
            simp only [List.length_cons, Nat.succ_mul, List.drop_drop]
            exact Prod.ext (by omega) (by rw [Nat.add_comm])
      rw [spWireOrigLeafCount, ← hlen_xs]
      exact hseq xs xs_er idx pins hlen_er (fun i hi => by
        have hm := congrArg (fun l => l[i]?) (eq_of_heq heq_xs)
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega : i < xs_er.length), Option.map_some, Option.some.injEq] at hm
        rw [hm]) hal_xs
    | slice el =>
      rw [spTyHasNoBorrowAdtOrSlice] at hclean
      rw [SymTy.giveBackSlotTy?, sp_giveBackSlotTy?_none_of_hasBorrows_false [r] (by simpa using hclean)] at hgb; cases hgb
    | adt _ _ _ _ _ => simp [spTyHasNoBorrowAdtOrSlice] at hclean
    | _ => rw [SymTy.giveBackSlotTy?] at hgb; cases hgb

private theorem sph_nestedInnerWireAgreedPinsStep_nextIdx_eq
    (krateEnv : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (γMap : RegionVar → Option GName) (ℓ_outer : LLBC.Loan)
    (r : RegionVar) (hr_ne : r ≠ .erased) :
    ∀ (v : SymVal) (τ : SymTy) (ni : RegionVar → Nat),
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      SpNoErasedMutRegion v τ → SpNoBorrowSlice v τ →
      splitPendingTargetNoOverlap [r] v τ = true →
      (∀ σ τ_s, SpNestedSymBAt σ τ_s v τ → τ_s.hasBorrows = true → spTyHasNoBorrowAdtOrSlice τ_s = true) →
      (NestedInnerWireAgreedPinsStep (GF := GF) krateEnv L io placePin γMap ℓ_outer ni v τ).2 r =
        ni r + spWireOrigLeafCount r τ := by
  have hlist : ∀ (vs : List SymVal) (τs : List SymTy) (ni : RegionVar → Nat),
      vs.length = τs.length →
      (∀ p ∈ vs.attach.zip τs, ∀ ni',
        (NestedInnerWireAgreedPinsStep (GF := GF) krateEnv L io placePin γMap ℓ_outer ni' p.1.1 p.2).2 r =
          ni' r + spWireOrigLeafCount r p.2) →
      (NestedInnerWireAgreedPinsList (GF := GF) krateEnv L io placePin γMap ℓ_outer ni vs τs).2 r =
        ni r + (τs.attach.map fun p => spWireOrigLeafCount r p.1).sum := by
    intro vs; induction vs with
    | nil => intro τs ni hl _; cases τs <;> try simp at hl; simp [NestedInnerWireAgreedPinsList]
    | cons v vs ihv =>
      intro τs ni hl hih; cases τs with | nil => simp at hl | cons τ τs =>
        rw [NestedInnerWireAgreedPinsList.eq_def]; dsimp only
        have h1 := hih (⟨v, .head _⟩, τ) (.head _) ni
        have h2 := ihv τs _ (Nat.succ.inj hl) fun ⟨⟨x, hx⟩, t⟩ hm ni' =>
          hih (⟨x, .tail _ hx⟩, t) (by rw [List.attach_cons, List.zip_cons_cons, List.zip_map_left]; exact .tail _ (List.mem_map.mpr ⟨_, hm, rfl⟩)) ni'
        rw [h2, h1]; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.sum_cons]; omega
  intro v; induction v using SymVal.ind with
  | symB σ ty_s =>
    intro τ ni ⟨_, hok⟩ _ _ _ _
    have heq : ty_s = τ := by
      rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
    subst heq; cases ty_s <;> simp [NestedInnerWireAgreedPinsStep, spWireOrigLeafCount]
  | borrowMut ℓ_in w ih =>
    intro τ ni ⟨R, hok⟩ hner hnbs hnoOv hsym
    cases τ with
    | ref ρ inner rk => cases rk with | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Mut =>
      have hner_in : SpNoErasedMutRegion w inner := (by simpa [SpNoErasedMutRegion] using hner).2
      have hok_in : ∃ R', splitPendingArgOK R' w inner = true ∨ splitPendingArgOKDag R' w inner = true :=
        ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
      have hnbs_in : SpNoBorrowSlice w inner := by simpa [SpNoBorrowSlice] using hnbs
      have hno_in : splitPendingTargetNoOverlap [r] w inner = true := by simp only [splitPendingTargetNoOverlap, Bool.and_eq_true] at hnoOv; exact hnoOv.2
      rw [NestedInnerWireAgreedPinsStep.eq_def, spWireOrigLeafCount]; dsimp only
      by_cases hρ : ρ = r
      · subst hρ; have hb : (ρ != .erased && ρ == ρ) = true := by cases ρ <;> simp_all
        simp only [hb, ↓reduceIte]; split
        · rw [ih inner _ hok_in hner_in hnbs_in hno_in (fun σ τ_s hm => hsym σ τ_s (.borrowMut hm))]
          have hno' : !([ρ].contains ρ && inner.containsAnyRegion [ρ]) = true := by
            simpa [splitPendingTargetNoOverlap] using (Bool.and_eq_true _ _ |>.mp hnoOv).1
          simp only [List.contains, beq_self_eq_true, Bool.true_and, Bool.not_eq_true'] at hno'
          have hnc : inner.containsRegion ρ = false := by
            cases h0 : inner.containsRegion ρ with | false => rfl | true => exfalso; simp [SymTy.containsAnyRegion, h0] at hno'
          have hcl : spTyHasNoBorrowAdtOrSlice inner = true :=
            sph_spTyHasNoBorrowAdtOrSlice_of_argOK hok_in hnbs_in (fun σ τ_s hm => hsym σ τ_s (.borrowMut hm)) (by assumption)
          have hgb_n : inner.giveBackSlotTy? [ρ] = none := by
            cases h0 : inner.giveBackSlotTy? [ρ] with | none => rfl | some s =>
              exfalso; have hc := sph_containsRegion_of_giveBackSlotTy?_some hr_ne h0; rw [hc] at hnc; cases hnc
          rw [sph_spWireOrigLeafCount_zero_of_giveBack_none hr_ne (Bool.or_eq_true _ _ |>.mpr (Or.inr hcl)) hgb_n]; simp
        · simp
      · have hbf : (ρ == r) = false := beq_false_of_ne hρ
        have hbb : (ρ != .erased && ρ == r) = false := by simp [hbf]
        simp only [hbb, Bool.false_eq_true, ↓reduceIte]; split
        · rw [ih inner ni hok_in hner_in hnbs_in hno_in (fun σ τ_s hm => hsym σ τ_s (.borrowMut hm))]; simp [hbf]
        · rename_i hnb
          have hnb' : inner.hasBorrows = false := Bool.eq_false_iff.mpr hnb
          have hgb_n := sp_giveBackSlotTy?_none_of_hasBorrows_false [r] hnb'
          rw [sph_spWireOrigLeafCount_zero_of_giveBack_none hr_ne (Bool.or_eq_true _ _ |>.mpr (Or.inl (by simp [hnb']))) hgb_n]; simp [hbf]
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | box w ih =>
    intro τ ni ⟨R, hok⟩ hner hnbs hnoOv hsym; cases τ with
    | box i =>
      rw [NestedInnerWireAgreedPinsStep.eq_def, spWireOrigLeafCount]
      exact ih i ni ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
        (by simpa [SpNoErasedMutRegion] using hner) (by simpa [SpNoBorrowSlice] using hnbs)
        (by simpa [splitPendingTargetNoOverlap] using hnoOv) (fun σ τ_s hm => hsym σ τ_s (.box hm))
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple vs ih =>
    intro τ ni ⟨R, hok⟩ hner hnbs hnoOv hsym; obtain ⟨ts, rfl, hlen⟩ := (sp_sc_argOK_container_shape ⟨R, hok⟩).1 vs rfl
    rw [NestedInnerWireAgreedPinsStep.eq_def, spWireOrigLeafCount]
    exact hlist vs ts ni hlen fun ⟨⟨x, hx⟩, t⟩ hm ni' => by
      have hm_z : (x, t) ∈ vs.zip ts := by
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm; simp only [List.length_zip, List.length_attach] at hk
        have hg := List.getElem_zip hk; rw [hget] at hg; rw [List.mem_iff_getElem]
        exact ⟨k, by simp [hlen]; omega, by rw [List.getElem_zip]; exact Prod.ext hg.1 hg.2⟩
      exact ih x hx t ni' ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hm)⟩
        ((by simpa [SpNoErasedMutRegion] using hner).2 _ hm_z) ((by simpa [SpNoBorrowSlice] using hnbs).2 _ hm_z)
        (by simp only [splitPendingTargetNoOverlap, List.all_eq_true] at hnoOv; exact hnoOv _ hm) (fun σ τ_s hm' => hsym σ τ_s (.tuple hm_z hm'))
  | array _ es ih =>
    intro τ ni ⟨R, hok⟩ hner hnbs hnoOv hsym; obtain ⟨el, len, rfl, hlen⟩ := (sp_sc_argOK_container_shape ⟨R, hok⟩).2.2.1 _ es rfl
    rw [NestedInnerWireAgreedPinsStep.eq_def, spWireOrigLeafCount]
    have hres := hlist es (es.map fun _ => el) ni (by simp) fun ⟨⟨x, hx⟩, t⟩ hm ni' => by
      have ht : t = el := by have hm2 := (List.of_mem_zip hm).2; simp only [List.mem_map] at hm2; rcases hm2 with ⟨_, _, rfl⟩; rfl
      subst ht
      exact ih x hx el ni' ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨x, hx⟩ (List.mem_attach _ _))⟩
        ((by simpa [SpNoErasedMutRegion] using hner) x hx) ((by simpa [SpNoBorrowSlice] using hnbs) x hx)
        (by simp only [splitPendingTargetNoOverlap, List.all_eq_true] at hnoOv; exact hnoOv ⟨x, hx⟩ (List.mem_attach _ _))
        (fun σ τ_s hm' => hsym σ τ_s (.array hx hm'))
    rw [hres]; congr 1
    have hsum : ((es.map fun _ => el).attach.map fun p => spWireOrigLeafCount r p.1).sum = es.length * spWireOrigLeafCount r el := by
      clear hres hlist ih hok hner hnbs hnoOv hsym hlen; induction es with | nil => simp | cons _ _ ih =>
        simp only [List.map_cons, List.attach_cons, List.map_map, Function.comp_def, List.sum_cons, List.length_cons] at ih ⊢; rw [ih]; omega
    rw [hsum, hlen]
  | slice _ es ih =>
    intro τ ni ⟨R, hok⟩ _ hnbs _ _; obtain ⟨el, rfl⟩ := (sp_sc_argOK_container_shape ⟨R, hok⟩).2.2.2 _ es rfl
    have hnb_el : el.hasBorrows = false := by simpa [SpNoBorrowSlice] using hnbs
    have hcl : (!el.hasBorrows || spTyHasNoBorrowAdtOrSlice el) = true := Bool.or_eq_true _ _ |>.mpr (Or.inl (by simp [hnb_el]))
    have hgb := sp_giveBackSlotTy?_none_of_hasBorrows_false [r] hnb_el
    have hz := sph_spWireOrigLeafCount_zero_of_giveBack_none hr_ne hcl hgb
    have hno_b : ∀ x : SymVal, x ∈ es → ∀ ni',
        (NestedInnerWireAgreedPinsStep (GF := GF) krateEnv L io placePin γMap ℓ_outer ni' x el).2 r = ni' r := by
      intro x hx ni'
      have hok_x : splitPendingArgOK R x el = true ∨ splitPendingArgOKDag R x el = true := by
        rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨x, hx⟩ (List.mem_attach _ _))
      have hnb_x : SpNoBorrowSlice x el := by
        clear hok hnbs hcl hgb hz hok_x ih; induction x using SymVal.ind generalizing el with
        | bool _ | int _ _ | char _ | fnDef _ | sym _ _ | symB _ _ => simp [SpNoBorrowSlice]
        | box _ ihb => cases el with | box e' => exact ihb (by simpa [SymTy.hasBorrows] using hnb_el) ⟨R, by rcases hok_x with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩ | _ => rcases hok_x with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
        | borrowMut _ _ | borrowShr _ _ => cases el <;> rcases hok_x with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h <;> simp [SymTy.hasBorrows] at hnb_el
        | tuple _ iht =>
          obtain ⟨ts, rfl, hlen⟩ := (sp_sc_argOK_container_shape ⟨R, hok_x⟩).1 _ rfl
          intro p hp; have ht_m := (List.of_mem_zip hp).2
          have hnb_t : p.2.hasBorrows = false := by
            simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnb_el
            exact hnb_el ⟨p.2, ht_m⟩
          have hzm : ∃ hx' : p.1 ∈ _, (⟨p.1, hx'⟩, p.2) ∈ List.attach _ |>.zip ts := by
            clear hok_x hnb_el iht; induction ‹List SymVal› generalizing ts with | nil => cases hp | cons a l1 iha => cases ts with | nil => cases hp | cons b l2 =>
              simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
              rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
              obtain ⟨hx', hm'⟩ := iha htl (Nat.succ.inj hlen); exact ⟨.tail _ hx', .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm')⟩
          exact iht p.1 (List.of_mem_zip hp).1 hnb_t ⟨R, by rcases hok_x with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)⟩
        | array _ _ iha =>
          obtain ⟨el', _, rfl, _⟩ := (sp_sc_argOK_container_shape ⟨R, hok_x⟩).2.2.1 _ _ rfl
          intro e he; exact iha e he (by simpa [SymTy.hasBorrows] using hnb_el)
            ⟨R, by rcases hok_x with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))⟩
        | slice _ _ _ => cases el <;> rcases hok_x with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h <;> simp [SymTy.hasBorrows] at hnb_el
        | _ => cases el <;> rcases hok_x with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      have hner_x : SpNoErasedMutRegion x el := by
        clear hok hnbs hcl hgb hz hnb_x ih; induction x using SymVal.ind generalizing el with
        | bool _ | int _ _ | char _ | fnDef _ | sym _ _ | symB _ _ => simp [SpNoErasedMutRegion]
        | box _ ihb => cases el with | box e' => exact ihb (by simpa [SymTy.hasBorrows] using hnb_el) ⟨R, by rcases hok_x with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩ | _ => rcases hok_x with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
        | borrowMut _ _ | borrowShr _ _ => cases el <;> rcases hok_x with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h <;> simp [SymTy.hasBorrows] at hnb_el
        | tuple _ iht =>
          obtain ⟨ts, rfl, hlen⟩ := (sp_sc_argOK_container_shape ⟨R, hok_x⟩).1 _ rfl
          refine ⟨hlen, fun p hp => ?_⟩
          have ht_m := (List.of_mem_zip hp).2
          have hnb_t : p.2.hasBorrows = false := by
            simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnb_el
            exact hnb_el ⟨p.2, ht_m⟩
          have hzm : ∃ hx' : p.1 ∈ _, (⟨p.1, hx'⟩, p.2) ∈ List.attach _ |>.zip ts := by
            clear hok_x hnb_el iht; induction ‹List SymVal› generalizing ts with | nil => cases hp | cons a l1 iha => cases ts with | nil => cases hp | cons b l2 =>
              simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
              rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
              obtain ⟨hx', hm'⟩ := iha htl (Nat.succ.inj hlen); exact ⟨.tail _ hx', .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm')⟩
          exact iht p.1 (List.of_mem_zip hp).1 hnb_t ⟨R, by rcases hok_x with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)⟩
        | array _ _ iha =>
          obtain ⟨el', _, rfl, _⟩ := (sp_sc_argOK_container_shape ⟨R, hok_x⟩).2.2.1 _ _ rfl
          intro e he; exact iha e he (by simpa [SymTy.hasBorrows] using hnb_el)
            ⟨R, by rcases hok_x with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))⟩
        | slice _ _ _ => cases el <;> rcases hok_x with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h <;> simp [SymTy.hasBorrows] at hnb_el
        | _ => cases el <;> rcases hok_x with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      have hno_x : splitPendingTargetNoOverlap [r] x el = true := by
        clear hok hnbs hcl hgb hz hnb_x hner_x ih; induction x using SymVal.ind generalizing el with
        | bool _ | int _ _ | char _ | fnDef _ | sym _ _ | symB _ _ => simp [splitPendingTargetNoOverlap]
        | box _ ihb => cases el with | box e' => exact ihb (by simpa [SymTy.hasBorrows] using hnb_el) ⟨R, by rcases hok_x with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩ | _ => rcases hok_x with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
        | borrowMut _ _ | borrowShr _ _ => cases el <;> rcases hok_x with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h <;> simp [SymTy.hasBorrows] at hnb_el
        | tuple _ iht =>
          obtain ⟨ts, rfl, hlen⟩ := (sp_sc_argOK_container_shape ⟨R, hok_x⟩).1 _ rfl
          simp only [splitPendingTargetNoOverlap, List.all_eq_true]; intro ⟨⟨a, ha⟩, t⟩ hm
          have ht_m : t ∈ ts := (List.of_mem_zip hm).2
          have hnb_t : t.hasBorrows = false := by
            simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnb_el
            exact hnb_el ⟨t, ht_m⟩
          exact iht a ha hnb_t ⟨R, by rcases hok_x with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hm)⟩
        | array _ _ iha =>
          obtain ⟨el', _, rfl, _⟩ := (sp_sc_argOK_container_shape ⟨R, hok_x⟩).2.2.1 _ _ rfl
          simp only [splitPendingTargetNoOverlap, List.all_eq_true]; intro ⟨e, he⟩ _
          exact iha e he (by simpa [SymTy.hasBorrows] using hnb_el)
            ⟨R, by rcases hok_x with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))⟩
        | slice _ _ _ => cases el <;> rcases hok_x with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h <;> simp [SymTy.hasBorrows] at hnb_el
        | _ => cases el <;> rcases hok_x with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      have hsym_x : ∀ σ τ_s, SpNestedSymBAt σ τ_s x el → τ_s.hasBorrows = true → spTyHasNoBorrowAdtOrSlice τ_s = true := by
        intro σ τ_s hm hbt; exfalso
        have : ∀ w τ₀, SpNestedSymBAt σ τ_s w τ₀ → τ₀.hasBorrows = false → False := by
          intro w τ₀ hm' hn'; induction hm' with
          | here => rw [hbt] at hn'; cases hn'
          | box _ ih' => exact ih' (by simpa [SymTy.hasBorrows] using hn')
          | borrowMut _ => simp [SymTy.hasBorrows] at hn'
          | tuple hm_z _ ih' =>
            simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hn'
            exact ih' (hn' ⟨_, (List.of_mem_zip hm_z).2⟩)
          | array _ _ ih' | slice _ _ ih' => exact ih' (by simpa [SymTy.hasBorrows] using hn')
        exact this x el hm hnb_el
      rw [ih x hx el ni' ⟨R, hok_x⟩ hner_x hnb_x hno_x hsym_x, hz, Nat.add_zero]
    rw [NestedInnerWireAgreedPinsStep.eq_def, spWireOrigLeafCount]
    have hl_step : ∀ (gs : List SymVal) (ni' : RegionVar → Nat),
        (∀ g ∈ gs, ∀ ni₀, (NestedInnerWireAgreedPinsStep (GF := GF) krateEnv L io placePin γMap ℓ_outer ni₀ g el).2 r = ni₀ r) →
        (NestedInnerWireAgreedPinsList (GF := GF) krateEnv L io placePin γMap ℓ_outer ni' gs (gs.map fun _ => el)).2 r = ni' r := by
      intro gs; induction gs with | nil => intro ni' _; simp [NestedInnerWireAgreedPinsList]
      | cons g gs ihg => intro ni' hg; rw [NestedInnerWireAgreedPinsList.eq_def]; dsimp only
        rw [ihg _ (fun z hz => hg z (.tail _ hz)), hg g (.head _) ni']
    exact (hl_step es ni hno_b).trans (Nat.add_zero _).symm
  | _ => intro τ ni ⟨_, hok⟩ _ _ _ _; cases τ <;> cases hok <;> simp [splitPendingArgOK, splitPendingArgOKDag, spWireOrigLeafCount, NestedInnerWireAgreedPinsStep] at *

private theorem sph_ownWireOrigAtStep_fuel_indep
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan) (r : RegionVar) :
    ∀ (f₁ f₂ idx : Nat) (ty_orig : SymTy) (pins : List MrPlace) (slotTy : SymTy) (a_er : sc.ctx.carrier slotTy.eraseSlotTy),
      symTyFuelSize ty_orig ≤ f₁ → symTyFuelSize ty_orig ≤ f₂ →
      ty_orig.giveBackSlotTy? [r] = some slotTy →
      OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r f₁ idx ty_orig pins slotTy.eraseSlotTy a_er =
      OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r f₂ idx ty_orig pins slotTy.eraseSlotTy a_er := by
  intro f₁; induction f₁ with
  | zero => intro _ _ ty_orig _ _ _ h1; have := sph_symTyFuelSize_pos ty_orig; omega
  | succ f₁' ih =>
    intro f₂ idx ty_orig pins slotTy a_er h1 h2 hgb
    cases f₂ with
    | zero => have := sph_symTyFuelSize_pos ty_orig; omega
    | succ f₂' =>
      rw [OwnWireOrigAtStep.eq_def, OwnWireOrigAtStep.eq_def]; dsimp only
      cases ty_orig with
      | pattern base _ | box base =>
        have hb1 : symTyFuelSize base ≤ f₁' := by cases ‹SymTy› <;> simp [symTyFuelSize] at h1 <;> omega
        have hb2 : symTyFuelSize base ≤ f₂' := by cases ‹SymTy› <;> simp [symTyFuelSize] at h2 <;> omega
        exact ih f₂' idx base pins slotTy a_er hb1 hb2 (by simpa [SymTy.giveBackSlotTy?] using hgb)
      | ref ρ inner rk => cases rk with
        | Shared => rw [SymTy.giveBackSlotTy?] at hgb; cases hgb
        | Mut =>
          dsimp only; split
          · rfl
          · have hf1 : symTyFuelSize inner ≤ f₁' := by have := sph_symTyFuel_mono.2.1 ρ inner .Mut; omega
            have hf2 : symTyFuelSize inner ≤ f₂' := by have := sph_symTyFuel_mono.2.1 ρ inner .Mut; omega
            have hcf : ([r] : List RegionVar).contains ρ = false := by simp [List.contains]; intro h; subst h; simp_all
            exact ih f₂' idx inner pins slotTy a_er hf1 hf2 (by rw [SymTy.giveBackSlotTy?] at hgb; simpa [hcf] using hgb)
      | tuple elems =>
        have hact_eq : (elems.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) = elems.filterMap (·.giveBackSlotTy? [r]) := by
          clear hgb h1 h2 ih; induction elems with | nil => rfl | cons e es ihe =>
            simp only [List.attach_cons, List.filterMap_cons, List.filterMap_map]; cases e.giveBackSlotTy? [r] <;> simp [ihe]
        rw [SymTy.giveBackSlotTy?, hact_eq] at hgb
        let activeTys := elems.filterMap (·.giveBackSlotTy? [r])
        let activeElems := elems.filter (fun e => (e.giveBackSlotTy? [r]).isSome)
        have hact_map : ∀ (es : List SymTy),
            (es.filterMap (·.giveBackSlotTy? [r])).length = (es.filter (fun e => (e.giveBackSlotTy? [r]).isSome)).length ∧
            ∀ (k : Nat) (hk : k < (es.filterMap (·.giveBackSlotTy? [r])).length),
              ((es.filter (fun e => (e.giveBackSlotTy? [r]).isSome))[k]'(by omega)).giveBackSlotTy? [r] =
                some ((es.filterMap (·.giveBackSlotTy? [r]))[k]'hk) := by
          intro es; induction es with | nil => exact ⟨rfl, fun _ h => by cases h⟩ | cons x xs ihx =>
            cases hx : x.giveBackSlotTy? [r] with
            | none => simp only [List.filterMap_cons, List.filter_cons, hx, Option.isSome_none]; exact ihx
            | some sx =>
              simp only [List.filterMap_cons, List.filter_cons, hx, Option.isSome_some, List.length_cons]
              refine ⟨congrArg Nat.succ ihx.1, fun k hk => ?_⟩
              cases k with | zero => exact hx | succ k' => exact ihx.2 k' (by omega)
        dsimp only
        cases hact : activeTys with
        | nil => rfl
        | cons t₀ rest => cases rest with
          | nil =>
            simp only [hact, combineTupleBackTys, Option.some.injEq] at hgb; subst hgb
            have hl1 : activeElems.length = 1 := by dsimp only [activeElems]; rw [← (hact_map elems).1]; simp [activeTys, hact]
            obtain ⟨e₀, he₀⟩ : ∃ e₀, activeElems = [e₀] := by
              cases activeElems with | nil => simp at hl1 | cons x xs => cases xs with | nil => exact ⟨x, rfl⟩ | cons _ _ => simp at hl1
            have hgb₀ : e₀.giveBackSlotTy? [r] = some slotTy := by
              have h0 := (hact_map elems).2 0 (by simp [activeTys, hact]); simpa [activeElems, he₀, activeTys, hact] using h0
            have he_m : e₀ ∈ elems := (List.mem_filter.mp (he₀ ▸ .head _)).1
            have hf1 : symTyFuelSize e₀ ≤ f₁' := by have := sph_symTyFuel_mono.2.2.1 elems e₀ he_m; omega
            have hf2 : symTyFuelSize e₀ ≤ f₂' := by have := sph_symTyFuel_mono.2.2.1 elems e₀ he_m; omega
            rw [he₀]; dsimp only; exact ih f₂' idx e₀ pins slotTy a_er hf1 hf2 hgb₀
          | cons t₁ rest' =>
            simp only [hact, combineTupleBackTys, Option.some.injEq] at hgb; subst hgb
            have hl_ge : activeElems.length = (t₀ :: t₁ :: rest').length := by
              dsimp only [activeElems]; rw [← (hact_map elems).1]; exact congrArg List.length hact
            obtain ⟨e₀, e₁, es', he_eq⟩ : ∃ e₀ e₁ es', activeElems = e₀ :: e₁ :: es' := by
              cases activeElems with | nil => simp at hl_ge | cons a l1 => cases l1 with | nil => simp at hl_ge | cons b l2 => exact ⟨a, b, l2, rfl⟩
            rw [he_eq]; dsimp only [SymTy.eraseSlotTy, map_attach_eq_core]; split
            · have htup : ∀ (ae : List SymTy) (vs : List (Σ τ, sc.ctx.carrier τ)) (idx' : Nat) (pins' : List MrPlace),
                  ae.length = vs.length → (∀ e ∈ ae, e ∈ elems) →
                  (∀ k (hk : k < ae.length), ∃ s_k, ae[k].giveBackSlotTy? [r] = some s_k ∧ (vs[k]'(by omega)).1 = s_k.eraseSlotTy) →
                  OwnWireOrigAtTuple sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r f₁' idx' ae vs pins' =
                  OwnWireOrigAtTuple sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r f₂' idx' ae vs pins' := by
                intro ae; induction ae with
                | nil => intro vs idx' pins' hl _ _; cases vs <;> try simp at hl; rfl
                | cons e ae iha =>
                  intro vs idx' pins' hl hsub hsv; cases vs with | nil => simp at hl | cons ⟨τ₀, a₀⟩ vs =>
                    obtain ⟨s₀, hgb_e, hτ₀⟩ := hsv 0 (by simp)
                    have he_m := hsub e (.head _); have hf1 : symTyFuelSize e ≤ f₁' := by have := sph_symTyFuel_mono.2.2.1 elems e he_m; omega
                    have hf2 : symTyFuelSize e ≤ f₂' := by have := sph_symTyFuel_mono.2.2.1 elems e he_m; omega
                    subst hτ₀
                    have hstep := ih f₂' idx' e pins' s₀ a₀ hf1 hf2 hgb_e
                    rw [OwnWireOrigAtTuple.eq_def, OwnWireOrigAtTuple.eq_def]; dsimp only
                    rw [hstep]
                    have hrec := iha vs _ _ (Nat.succ.inj hl) (fun z hz => hsub z (.tail _ hz)) (fun k hk => hsv (k + 1) (Nat.succ_lt_succ hk))
                    rw [hrec]
              exact htup (e₀ :: e₁ :: es') _ idx pins (by simp [sc.ctx.unpackRightProd_length, List.length_map, ← he_eq, hl_ge])
                (fun e he => (List.mem_filter.mp (he_eq ▸ he)).1)
                (fun k hk => by
                  have hkt : k < (t₀ :: t₁ :: rest').length := by omega
                  have hgb_k := (hact_map elems).2 k (by simp [activeTys, hact]; exact hkt)
                  have ht_k : (elems.filterMap (·.giveBackSlotTy? [r]))[k] = (t₀ :: t₁ :: rest')[k] := by simp [activeTys, hact]
                  have ha_k : activeElems[k]'(by omega) = (e₀ :: e₁ :: es')[k] := by simp [he_eq]
                  have hfst := sc.ctx.unpackRightProd_fst_eq_getElem ((t₀ :: t₁ :: rest').map SymTy.eraseSlotTy)
                    (cast (sc.ctx.carrier_tuple ((t₀ :: t₁ :: rest').map SymTy.eraseSlotTy)) a_er) k (by simpa using hkt)
                  refine ⟨(t₀ :: t₁ :: rest')[k], by rw [← ha_k, ← ht_k]; exact hgb_k, ?_⟩
                  rw [hfst]; simp)
            · rfl
      | array elem len =>
        rw [SymTy.giveBackSlotTy?] at hgb; simp only [Option.map_eq_some_iff] at hgb
        rcases hgb with ⟨t_s, hgb_el, rfl⟩; simp only [SymTy.eraseSlotTy]; dsimp only; split
        · have hf1 : symTyFuelSize elem ≤ f₁' := by have := sph_symTyFuel_mono.2.2.2.1 elem len; omega
          have hf2 : symTyFuelSize elem ≤ f₂' := by have := sph_symTyFuel_mono.2.2.2.1 elem len; omega
          have hseq : ∀ (xs : List (sc.ctx.carrier t_s.eraseSlotTy)) (idx' : Nat) (pins' : List MrPlace),
              OwnWireOrigAtSeq sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r f₁' elem t_s.eraseSlotTy idx' xs pins' =
              OwnWireOrigAtSeq sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r f₂' elem t_s.eraseSlotTy idx' xs pins' := by
            intro xs; induction xs with | nil => intro _ _; rfl | cons x xs ihx =>
              intro idx' pins'; rw [OwnWireOrigAtSeq.eq_def, OwnWireOrigAtSeq.eq_def]; dsimp only
              rw [ih f₂' idx' elem pins' t_s x hf1 hf2 hgb_el, ihx]
          exact hseq _ idx pins
        · rfl
      | slice elem =>
        rw [SymTy.giveBackSlotTy?] at hgb; simp only [Option.map_eq_some_iff] at hgb
        rcases hgb with ⟨t_s, hgb_el, rfl⟩; simp only [SymTy.eraseSlotTy]; dsimp only
        have hf1 : symTyFuelSize elem ≤ f₁' := by have := sph_symTyFuel_mono.2.2.2.2 elem; omega
        have hf2 : symTyFuelSize elem ≤ f₂' := by have := sph_symTyFuel_mono.2.2.2.2 elem; omega
        have hseq : ∀ (xs : List (sc.ctx.carrier t_s.eraseSlotTy)) (idx' : Nat) (pins' : List MrPlace),
            OwnWireOrigAtSeq sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r f₁' elem t_s.eraseSlotTy idx' xs pins' =
            OwnWireOrigAtSeq sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r f₂' elem t_s.eraseSlotTy idx' xs pins' := by
          intro xs; induction xs with | nil => intro _ _; rfl | cons x xs ihx =>
            intro idx' pins'; rw [OwnWireOrigAtSeq.eq_def, OwnWireOrigAtSeq.eq_def]; dsimp only
            rw [ih f₂' idx' elem pins' t_s x hf1 hf2 hgb_el, ihx]
        exact hseq _ idx pins
      | adt id rs ts cs trs =>
        rw [SymTy.giveBackSlotTy?] at hgb; dsimp only at hgb; split at hgb
        · simp only [Option.some.injEq] at hgb; subst hgb
          have he : (SymTy.adt id (rs.map fun _ => .erased) (ts.attach.map fun ⟨e, _⟩ => e.eraseSlotTy) cs
              (trs.attach.map fun ⟨r, _⟩ => r.eraseSlotRegions)).eraseSlotTy =
              (SymTy.adt id rs ts cs trs).eraseSlotTy := by
            simpa [SymTy.eraseSlotTy] using oss_eraseSlotTy_idem (.adt id rs ts cs trs)
          simp only [he, ↓reduceDIte]
        · cases hgb
      | _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sph_spAgreeOnRegionKeys_list_pres_other
    {ctx : PolyTyCtx Eff krate fd} {r : RegionVar} (hr : r ≠ .erased)
    (fuel : Nat) (ps : List ((SymVal × SymTy) × (Σ τ, ctx.carrier τ)))
    (acc : SlotValMap ctx) (k : BackSlotKey)
    (hnl : ∀ p ∈ ps, ∀ ℓ' ty', k = .loan ℓ' → (ℓ', ty') ∉ spPipeBorrowMutsAt r p.1.1 p.1.2)
    (hnp : ∀ p ∈ ps, ∀ σ' r', k = .proj σ' r' → r' ≠ r ∨ ∀ τ_s, (σ', τ_s) ∉ spPipeProjSymsAt r p.1.1 p.1.2)
    (hgb : ∀ p ∈ ps, (p.1.2.giveBackSlotTy? [r]).isSome = true) :
    (ps.foldl (fun mAcc ((vᵢ, tᵢ), ⟨sTy, aᵢ⟩) => splitPendingRelayAtSlot ctx r fuel vᵢ tᵢ sTy aᵢ mAcc) acc) k = acc k := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun z hz => hnl z (.tail _ hz)) (fun z hz => hnp z (.tail _ hz)) (fun z hz => hgb z (.tail _ hz))]
    exact sph_splitPendingRelayAtSlot_preserves_not_mem ctx r fuel p.1.1 p.1.2 p.2.1 p.2.2 acc k
      (hgb p (.head _)) (hnl p (.head _)) (hnp p (.head _))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sph_spAgreeOnRegionKeys_arr_pres_other
    {ctx : PolyTyCtx Eff krate fd} {r : RegionVar}
    (fuel : Nat) (el t_s : SymTy) (ps : List (SymVal × ctx.carrier t_s))
    (acc : SlotValMap ctx) (k : BackSlotKey)
    (hnl : ∀ p ∈ ps, ∀ ℓ' ty', k = .loan ℓ' → (ℓ', ty') ∉ spPipeBorrowMutsAt r p.1 el)
    (hnp : ∀ p ∈ ps, ∀ σ' r', k = .proj σ' r' → r' ≠ r ∨ ∀ τ_s, (σ', τ_s) ∉ spPipeProjSymsAt r p.1 el)
    (hgb : (el.giveBackSlotTy? [r]).isSome = true) :
    (ps.foldl (fun mAcc (vᵢ, aᵢ) => splitPendingRelayAtSlot ctx r fuel vᵢ el t_s aᵢ mAcc) acc) k = acc k := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun z hz => hnl z (.tail _ hz)) (fun z hz => hnp z (.tail _ hz))]
    exact sph_splitPendingRelayAtSlot_preserves_not_mem ctx r fuel p.1 el t_s p.2 acc k hgb
      (hnl p (.head _)) (hnp p (.head _))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sph_nodup_flatMap_disj {α β : Type _} [DecidableEq β] (f : α → List β) :
    ∀ {xs : List α} {i j : Nat} (hi : i < xs.length) (hj : j < xs.length), i ≠ j →
      (xs.flatMap f).Nodup → ∀ y, y ∈ f xs[i] → y ∈ f xs[j] → False
  | [], i, _, hi, _ => by cases hi
  | x :: xs, 0, 0, _, _, hij => absurd rfl hij
  | x :: xs, 0, j' + 1, _, hj, _, hnd, y, hy1, hy2 => by
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    exact hnd.2.2 y hy1 (List.mem_flatMap.mpr ⟨xs[j'], List.getElem_mem (Nat.lt_of_succ_lt_succ hj), hy2⟩)
  | x :: xs, i' + 1, 0, hi, _, _, hnd, y, hy1, hy2 => by
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    exact hnd.2.2 y hy2 (List.mem_flatMap.mpr ⟨xs[i'], List.getElem_mem (Nat.lt_of_succ_lt_succ hi), hy1⟩)
  | x :: xs, i' + 1, j' + 1, hi, hj, hij, hnd, y, hy1, hy2 => by
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    exact sph_nodup_flatMap_disj f (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
      (fun h => hij (congrArg Nat.succ h)) hnd.2.1 y hy1 hy2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sph_splitPendingRelayAtSlot_fuel_indep
    (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) :
    ∀ (f₁ f₂ : Nat) (v : SymVal) (ty slotTy : SymTy) (a_slot : ctx.carrier slotTy) (acc : SlotValMap ctx),
      symValFuelSize v + symTyFuelSize ty ≤ f₁ → symValFuelSize v + symTyFuelSize ty ≤ f₂ →
      splitPendingRelayAtSlot ctx r f₁ v ty slotTy a_slot acc =
      splitPendingRelayAtSlot ctx r f₂ v ty slotTy a_slot acc := by
  have hvs_pos : ∀ v : SymVal, 1 ≤ symValFuelSize v := fun v => by
    cases v <;> simp [symValFuelSize] <;> omega
  intro f₁; induction f₁ with
  | zero => intro _ v ty _ _ _ h1; have := hvs_pos v; omega
  | succ f₁' ih =>
    intro f₂ v ty slotTy a_slot acc h1 h2
    cases f₂ with
    | zero => have := hvs_pos v; omega
    | succ f₂' =>
      cases v <;> cases ty <;> try rfl
      case borrowMut.ref ℓ_in w ρ' ty' rk =>
        cases rk with | Shared => rfl | Mut =>
          dsimp only [splitPendingRelayAtSlot]; split
          · rfl
          · have hv := sph_symValFuel_mono.2.1 ℓ_in w rfl; have ht := sph_symTyFuel_mono.2.1 ρ' ty' .Mut
            exact ih f₂' w ty' slotTy a_slot acc (by omega) (by omega)
      case box.box w ty' =>
        have hv := sph_symValFuel_mono.1 w ty' rfl; have ht := sph_symTyFuel_mono.1 ty'
        exact ih f₂' w ty' slotTy a_slot acc (by omega) (by omega)
      case box.pattern w base _ =>
        have ht : symTyFuelSize base < symTyFuelSize (.pattern base ‹_›) := by simp [symTyFuelSize]
        exact ih f₂' (.box w) base slotTy a_slot acc (by omega) (by omega)
      case tuple.tuple vs ts =>
        dsimp only [splitPendingRelayAtSlot]
        cases takeSlotArgForTuple? ctx r ts slotTy a_slot with
        | none => rfl
        | some slotVals =>
          let ap := (vs.zip ts).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome)
          have hfold : ∀ (ps : List ((SymVal × SymTy) × (Σ τ, ctx.carrier τ))) (m : SlotValMap ctx),
              (∀ p ∈ ps, p.1 ∈ vs.zip ts) →
              (ps.foldl (fun mAcc ((vᵢ, tᵢ), ⟨sTy, aᵢ⟩) => splitPendingRelayAtSlot ctx r f₁' vᵢ tᵢ sTy aᵢ mAcc) m) =
              (ps.foldl (fun mAcc ((vᵢ, tᵢ), ⟨sTy, aᵢ⟩) => splitPendingRelayAtSlot ctx r f₂' vᵢ tᵢ sTy aᵢ mAcc) m) := by
            intro ps; induction ps with | nil => intro _ _; rfl | cons p ps ihp =>
              intro m hp; simp only [List.foldl_cons]
              have hm := List.of_mem_zip (hp p (.head _))
              have hv := sph_symValFuel_mono.2.2.1 vs p.1.1 rfl hm.1
              have ht := sph_symTyFuel_mono.2.2.1 ts p.1.2 hm.2
              rw [ih f₂' p.1.1 p.1.2 p.2.1 p.2.2 m (by omega) (by omega)]
              exact ihp _ fun z hz => hp z (.tail _ hz)
          exact hfold (ap.zip slotVals) acc fun p hp => (List.mem_filter.mp (List.of_mem_zip hp).1).1
      case array.array _ vs ty' len =>
        cases slotTy with | _ => rfl | array t_s len' =>
          dsimp only [splitPendingRelayAtSlot]
          have hfold : ∀ (ps : List (SymVal × ctx.carrier t_s)) (m : SlotValMap ctx),
              (∀ p ∈ ps, p.1 ∈ vs) →
              (ps.foldl (fun mAcc (vᵢ, aᵢ) => splitPendingRelayAtSlot ctx r f₁' vᵢ ty' t_s aᵢ mAcc) m) =
              (ps.foldl (fun mAcc (vᵢ, aᵢ) => splitPendingRelayAtSlot ctx r f₂' vᵢ ty' t_s aᵢ mAcc) m) := by
            intro ps; induction ps with | nil => intro _ _; rfl | cons p ps ihp =>
              intro m hp; simp only [List.foldl_cons]
              have hv := sph_symValFuel_mono.2.2.2 _ vs p.1 (Or.inl rfl) (hp p (.head _))
              have ht := sph_symTyFuel_mono.2.2.2.1 ty' len
              rw [ih f₂' p.1 ty' t_s p.2 m (by omega) (by omega)]
              exact ihp _ fun z hz => hp z (.tail _ hz)
          exact hfold (vs.zip (cast (ctx.carrier_array t_s len') a_slot)) acc fun p hp => (List.of_mem_zip hp).1
      case slice.slice _ vs ty' =>
        cases slotTy with | _ => rfl | slice t_s =>
          dsimp only [splitPendingRelayAtSlot]
          have hfold : ∀ (ps : List (SymVal × ctx.carrier t_s)) (m : SlotValMap ctx),
              (∀ p ∈ ps, p.1 ∈ vs) →
              (ps.foldl (fun mAcc (vᵢ, aᵢ) => splitPendingRelayAtSlot ctx r f₁' vᵢ ty' t_s aᵢ mAcc) m) =
              (ps.foldl (fun mAcc (vᵢ, aᵢ) => splitPendingRelayAtSlot ctx r f₂' vᵢ ty' t_s aᵢ mAcc) m) := by
            intro ps; induction ps with | nil => intro _ _; rfl | cons p ps ihp =>
              intro m hp; simp only [List.foldl_cons]
              have hv := sph_symValFuel_mono.2.2.2 _ vs p.1 (Or.inr rfl) (hp p (.head _))
              have ht := sph_symTyFuel_mono.2.2.2.2 ty'
              rw [ih f₂' p.1 ty' t_s p.2 m (by omega) (by omega)]
              exact ihp _ fun z hz => hp z (.tail _ hz)
          exact hfold (vs.zip (cast (ctx.carrier_slice t_s) a_slot)) acc fun p hp => (List.of_mem_zip hp).1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sph_nestedMutCount_zero_of_hasBorrows_false (r : RegionVar) :
    ∀ {v : SymVal} {τ : SymTy},
      τ.hasBorrows = false → (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      spNestedMutCount r v τ = 0 := by
  intro v; induction v using SymVal.ind with
  | box w ih =>
    intro τ hnb ⟨R, hok⟩; cases τ with | box inner =>
      rw [spNestedMutCount]; exact ih (by simpa [SymTy.hasBorrows] using hnb)
        ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut _ _ | borrowShr _ _ =>
    intro τ hnb ⟨_, hok⟩; cases τ <;> rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h <;> simp [SymTy.hasBorrows] at hnb
  | tuple vs ih =>
    intro τ hnb ⟨R, hok⟩; obtain ⟨ts, rfl, hlen⟩ := (sp_sc_argOK_container_shape ⟨R, hok⟩).1 vs rfl
    rw [spNestedMutCount, List.sum_eq_zero_iff]; intro n hn
    simp only [List.mem_map] at hn; rcases hn with ⟨⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩, hm, rfl⟩
    have hnb_i : tᵢ.hasBorrows = false := by
      have hm_z : (⟨vᵢ, hvᵢ⟩, tᵢ) ∈ vs.attach.zip ts := hm
      have ht_m : tᵢ ∈ ts := (List.of_mem_zip hm_z).2
      simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnb
      exact hnb ⟨tᵢ, ht_m⟩
    exact ih vᵢ hvᵢ hnb_i ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hm)⟩
  | array _ es ih =>
    intro τ hnb ⟨R, hok⟩; obtain ⟨el, _, rfl, _⟩ := (sp_sc_argOK_container_shape ⟨R, hok⟩).2.2.1 _ es rfl
    rw [spNestedMutCount, List.sum_eq_zero_iff]; intro n hn
    simp only [List.mem_map] at hn; rcases hn with ⟨⟨e, he⟩, _, rfl⟩
    exact ih e he (by simpa [SymTy.hasBorrows] using hnb)
      ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))⟩
  | slice _ es ih =>
    intro τ hnb ⟨R, hok⟩; obtain ⟨el, rfl⟩ := (sp_sc_argOK_container_shape ⟨R, hok⟩).2.2.2 _ es rfl
    rw [spNestedMutCount, List.sum_eq_zero_iff]; intro n hn
    simp only [List.mem_map] at hn; rcases hn with ⟨⟨e, he⟩, _, rfl⟩
    exact ih e he (by simpa [SymTy.hasBorrows] using hnb)
      ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨e, he⟩ (List.mem_attach _ _))⟩
  | _ => intro _ _ _; rw [spNestedMutCount]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem sph_nestedMutCount_eq_wireLeafCount_of_noSymB_r {r : RegionVar} (hr : r ≠ .erased) :
    ∀ {v : SymVal} {τ : SymTy},
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      SpNoErasedMutRegion v τ → SpNoBorrowSlice v τ →
      splitPendingTargetNoOverlap [r] v τ = true →
      (∀ σ τ_s, SpNestedSymBAt σ τ_s v τ → τ_s.containsRegion r = false) →
      spNestedMutCount r v τ = spWireOrigLeafCount r τ := by
  have hzero_nc : ∀ {τ : SymTy}, τ.containsRegion r = false → spWireOrigLeafCount r τ = 0 := by
    intro τ; induction τ using SymTy.ind with
    | pattern b _ ih | box b ih => intro h; exact ih (by simpa [SymTy.containsRegion] using h)
    | ref ρ inner rk ih =>
      intro h; cases rk with | Shared => rfl | Mut =>
        rw [spWireOrigLeafCount]; simp only [SymTy.containsRegion, Bool.or_eq_false_iff] at h
        have hb : (ρ != .erased && ρ == r) = false := by
          cases hρ : ρ == .erased <;> cases heq : ρ == r <;> simp_all [SymTy.containsRegion]
          subst heq; exact absurd h.1 (by simp [hr])
        rw [hb]; exact ih h.2
    | tuple elems ih =>
      intro h; rw [spWireOrigLeafCount, List.sum_eq_zero_iff]; intro n hn
      simp only [List.mem_map] at hn; rcases hn with ⟨⟨e, he⟩, _, rfl⟩
      simp only [SymTy.containsRegion, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      exact ih e he (h ⟨e, he⟩)
    | array el _ ih => intro h; rw [spWireOrigLeafCount, ih (by simpa [SymTy.containsRegion] using h)]; simp
    | _ => intro _; rw [spWireOrigLeafCount]
  intro v; induction v using SymVal.ind with
  | symB σ ty_s =>
    intro τ ⟨_, hok⟩ _ _ _ hno
    have heq : ty_s = τ := by rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
    subst heq; rw [spNestedMutCount, hzero_nc (hno σ ty_s .here)]
  | borrowMut ℓ w ih =>
    intro τ ⟨R, hok⟩ hner hnbs hnoOv hno; cases τ with | ref ρ inner rk => cases rk with | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Mut =>
      have hner' : SpNoErasedMutRegion w inner := (by simpa [SpNoErasedMutRegion] using hner).2
      have hok' : ∃ R', splitPendingArgOK R' w inner = true ∨ splitPendingArgOKDag R' w inner = true :=
        ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
      have hnbs' : SpNoBorrowSlice w inner := by simpa [SpNoBorrowSlice] using hnbs
      have hnoOv' : splitPendingTargetNoOverlap [r] w inner = true := by simp only [splitPendingTargetNoOverlap, Bool.and_eq_true] at hnoOv; exact hnoOv.2
      rw [spNestedMutCount, spWireOrigLeafCount]; dsimp only
      by_cases hρ : ρ = r
      · subst hρ; have hb : (ρ != .erased && ρ == ρ) = true := by cases ρ <;> simp_all
        simp only [beq_self_eq_true, ↓reduceIte, hb]
        have hno' : !([ρ].contains ρ && inner.containsAnyRegion [ρ]) = true := by
          simpa [splitPendingTargetNoOverlap] using (Bool.and_eq_true _ _ |>.mp hnoOv).1
        simp only [List.contains, beq_self_eq_true, Bool.true_and, Bool.not_eq_true'] at hno'
        have hnc : inner.containsRegion ρ = false := by
          cases h0 : inner.containsRegion ρ with | false => rfl | true => exfalso; simp [SymTy.containsAnyRegion, h0] at hno'
        have hrec := ih hok' hner' hnbs' hnoOv' (fun σ τ_s hm => hno σ τ_s (.borrowMut hm))
        split
        · rw [hrec, hzero_nc hnc]
        · rfl
      · have hbf : (ρ == r) = false := beq_false_of_ne hρ
        have hbb : (ρ != .erased && ρ == r) = false := by simp [hbf]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hbb, Nat.zero_add]
        have hrec := ih hok' hner' hnbs' hnoOv' (fun σ τ_s hm => hno σ τ_s (.borrowMut hm))
        split
        · exact hrec
        · rename_i hnb
          have hnb' : inner.hasBorrows = false := Bool.eq_false_iff.mpr hnb
          exact (hzero_nc (sp_hasBorrows_false_imp_not_containsRegion r hnb')).symm
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | box w ih =>
    intro τ ⟨R, hok⟩ hner hnbs hnoOv hno; cases τ with | box inner =>
      rw [spNestedMutCount, spWireOrigLeafCount]
      exact ih ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
        (by simpa [SpNoErasedMutRegion] using hner) (by simpa [SpNoBorrowSlice] using hnbs)
        (by simpa [splitPendingTargetNoOverlap] using hnoOv) (fun σ τ_s hm => hno σ τ_s (.box hm))
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple vs ih =>
    intro τ ⟨R, hok⟩ hner hnbs hnoOv hno; obtain ⟨ts, rfl, hlen⟩ := (sp_sc_argOK_container_shape ⟨R, hok⟩).1 vs rfl
    rw [spNestedMutCount, spWireOrigLeafCount]
    clear hzero_nc; induction vs generalizing ts with | nil => cases ts <;> rfl | cons v vs ihv => cases ts with | nil => simp at hlen | cons t ts =>
      simp only [List.attach_cons, List.zip_cons_cons, List.map_cons, List.zip_map_left, List.map_map, Function.comp_def, List.sum_cons]
      have hhd := ih v (.head _) ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ (.head _))⟩
        ((by simpa [SpNoErasedMutRegion] using hner).2 _ (.head _)) ((by simpa [SpNoBorrowSlice] using hnbs).2 _ (.head _))
        (by simp only [splitPendingTargetNoOverlap, List.all_eq_true] at hnoOv; exact hnoOv _ (.head _))
        (fun σ τ_s hm => hno σ τ_s (.tuple (.head _) hm))
      have htl := ihv (fun z hz => ih z (.tail _ hz)) (Nat.succ.inj hlen)
        ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; refine ⟨rfl, fun ⟨⟨x, hx⟩, y⟩ hm => h.2 ⟨x, .tail _ hx⟩ (by rw [List.attach_cons, List.zip_cons_cons, List.zip_map_left]; exact .tail _ (List.mem_map.mpr ⟨_, hm, rfl⟩))⟩)⟩
        ⟨Nat.succ.inj hlen, fun p hp => (by simpa [SpNoErasedMutRegion] using hner).2 p (.tail _ hp)⟩
        ⟨Nat.succ.inj hlen, fun p hp => (by simpa [SpNoBorrowSlice] using hnbs).2 p (.tail _ hp)⟩
        (by simp only [splitPendingTargetNoOverlap, List.all_eq_true] at hnoOv ⊢; intro ⟨⟨x, hx⟩, y⟩ hm; exact hnoOv ⟨x, .tail _ hx⟩ (by rw [List.attach_cons, List.zip_cons_cons, List.zip_map_left]; exact .tail _ (List.mem_map.mpr ⟨_, hm, rfl⟩)))
        (fun σ τ_s hm => by cases hm with | tuple hm_z hm' => exact hno σ τ_s (.tuple (.tail _ hm_z) hm'))
      rw [hhd, htl]
  | array et es ih =>
    intro τ ⟨R, hok⟩ hner hnbs hnoOv hno; obtain ⟨el, len, rfl, hlen⟩ := (sp_sc_argOK_container_shape ⟨R, hok⟩).2.2.1 et es rfl
    rw [spNestedMutCount, spWireOrigLeafCount, ← hlen]
    clear hzero_nc hlen; induction es with | nil => simp | cons e es ihe =>
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.sum_cons, List.length_cons]
      have hhd := ih e (.head _) ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, .head _⟩ (List.mem_attach _ _))⟩
        ((by simpa [SpNoErasedMutRegion] using hner) e (.head _)) ((by simpa [SpNoBorrowSlice] using hnbs) e (.head _))
        (by simp only [splitPendingTargetNoOverlap, List.all_eq_true] at hnoOv; exact hnoOv ⟨e, .head _⟩ (List.mem_attach _ _))
        (fun σ τ_s hm => hno σ τ_s (.array (.head _) hm))
      have htl := ihe (fun z hz => ih z (.tail _ hz))
        ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; refine ⟨rfl, fun ⟨x, hx⟩ _ => h.2 ⟨x, .tail _ hx⟩ (List.mem_attach _ _)⟩)⟩
        (fun z hz => (by simpa [SpNoErasedMutRegion] using hner) z (.tail _ hz))
        (fun z hz => (by simpa [SpNoBorrowSlice] using hnbs) z (.tail _ hz))
        (by simp only [splitPendingTargetNoOverlap, List.all_eq_true] at hnoOv ⊢; intro ⟨x, hx⟩ _; exact hnoOv ⟨x, .tail _ hx⟩ (List.mem_attach _ _))
        (fun σ τ_s hm => by cases hm with | array hm_e hm' => exact hno σ τ_s (.array (.tail _ hm_e) hm'))
      rw [hhd, htl]; omega
  | slice et es ih =>
    intro τ ⟨R, hok⟩ _ hnbs _ _; obtain ⟨el, rfl⟩ := (sp_sc_argOK_container_shape ⟨R, hok⟩).2.2.2 et es rfl
    have hnb_el : el.hasBorrows = false := by simpa [SpNoBorrowSlice] using hnbs
    rw [spWireOrigLeafCount, spNestedMutCount, List.sum_eq_zero_iff]; intro n hn
    simp only [List.mem_map] at hn; rcases hn with ⟨⟨e, he⟩, _, rfl⟩
    exact sph_nestedMutCount_zero_of_hasBorrows_false r hnb_el
      ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨e, he⟩ (List.mem_attach _ _))⟩
  | _ => intro τ ⟨_, hok⟩ _ _ _ _; cases τ <;> rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag, spNestedMutCount, spWireOrigLeafCount] at *

theorem sph_wireOrigAt_relay_step
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    {srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes}
    (hstaticWf : SplitPendingStaticWf sc)
    (hsrCoh : CharonSlotResWitCoherent sc γt Ω env_exec wit srWit)
    (γMap : RegionVar → Option GName) (ℓ : LLBC.Loan) (ty_in : SymTy) (v_inner : SymVal)
    (r : RegionVar) (hr_ne : r ≠ .erased)
    (hgb_in : (ty_in.giveBackSlotTy? [r]).isSome = true)
    (hwire_coh :
      (∀ σ_in ty_s, SpNestedSymBAt σ_in ty_s v_inner ty_in → ty_s.containsRegion r = true →
        srWit.wireOrig? (.proj σ_in r) = some (r, ty_s) ∧
        srWit.shrPoolOf (.proj σ_in r) = srWit.shrPoolOf (.loanInner (env_exec.innerOrigin ℓ) r) ∧
        srWit.wireOuterLoanOf (.proj σ_in r) = srWit.wireOuterLoanOf (.loanInner (env_exec.innerOrigin ℓ) r) ∧
        (∀ ρ' o' k p', srWit.subTicketOf (.loanInner (env_exec.innerOrigin ℓ) r) ρ' o' k p' ⊢@{IProp GF}
          srWit.subTicketOf (.proj σ_in r) ρ' o' k p') ∧
        (∀ j_base j p_s, srWit.ticketOf (.loanInner (env_exec.innerOrigin ℓ) r) (j_base + j) p_s ⊢@{IProp GF}
          srWit.ticketOf (.proj σ_in r) j p_s) ∧
        srWit.placePin (.proj σ_in r) = [] ∧
        srWit.placePin (.loanInner (env_exec.innerOrigin ℓ) r) = []) ∧
      (∀ ℓ_in j ty', SpNestedBorrowMutLeafAt ℓ_in r j ty' v_inner ty_in →
        (srWit.placePin (.loanInner (env_exec.innerOrigin ℓ) r))[j]? = none →
        ∃ γ_w, γMap r = some γ_w ∧
          ∀ j' p_in, srWit.ticketOf (.loanInner (env_exec.innerOrigin ℓ) r) j' p_in ⊢@{IProp GF}
            spWireAgreed (GF := GF) γ_w j' p_in) ∧
      (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' v_inner ty_in →
        (∀ x_sl, ovsStripPatternsCore ty' = .slice x_sl → wit.U (wit.L ℓ_in) = none) ∧
        (!ty'.hasBorrows = true → ∃ H_u, sc.env.resolve? ty' = some H_u) ∧
        (ty'.hasBorrows = true →
          ossIsSliceOrArray ty' = false ∧ srWit.loanResKind ℓ_in = .full ty' ∧
          srWit.shrPoolOf (.loan ℓ_in) = srWit.shrPoolOf (.loanInner (env_exec.innerOrigin ℓ) r) ∧
          ∀ ρ' j p', srWit.subTicketOf (.loanInner (env_exec.innerOrigin ℓ) r) ρ'
              (srWit.wireOuterLoanOf (.loanInner (env_exec.innerOrigin ℓ) r)) j p' ⊢@{IProp GF}
            srWit.loanTicketOf ℓ_in ρ' (wit.L ℓ_in) j p'))) :
    ∀ (fuel_wire fuel_relay idx_w idx_m : Nat) (ni : RegionVar → Nat)
      (v : SymVal) (ty_orig : SymTy) (pins : List MrPlace) (slotTy : SymTy) (a_slot : sc.ctx.carrier slotTy)
      (m_post : SlotValMap sc.ctx),
      symTyFuelSize ty_orig ≤ fuel_wire → symTyFuelSize ty_orig ≤ 32 →
      symValFuelSize v + symTyFuelSize ty_orig < fuel_relay →
      spTyHasNoBorrowAdtOrSlice ty_orig = true →
      (∃ R, splitPendingArgOK R v ty_orig = true ∨ splitPendingArgOKDag R v ty_orig = true) →
      (mutBorrowsInVal v).Nodup → (symBsInVal v).Nodup →
      SpNoErasedMutRegion v ty_orig → SpNoBorrowSlice v ty_orig →
      splitPendingTargetNoOverlap [r] v ty_orig = true →
      ty_orig.giveBackSlotTy? [r] = some slotTy →
      spCarrierArrayLensMatch sc.ctx r ty_orig slotTy a_slot →
      ni r = idx_w →
      pins = (srWit.placePin (.loanInner (env_exec.innerOrigin ℓ) r)).drop idx_w →
      (srWit.placePin (.loanInner (env_exec.innerOrigin ℓ) r) = [] ∨ idx_m = idx_w) →
      spAgreeOnRegionKeys r v ty_orig
        (splitPendingRelayAtSlot sc.ctx r fuel_relay v ty_orig slotTy a_slot (SlotValMap.empty sc.ctx)) m_post →
      (∀ σ τ_s, SpNestedSymBAt σ τ_s v ty_orig → SpNestedSymBAt σ τ_s v_inner ty_in) →
      (∀ σ τ_s, SpNestedSymBAt σ τ_s v ty_orig → τ_s.hasBorrows = true → spTyHasNoBorrowAdtOrSlice τ_s = true) →
      (∀ ℓ_in ty', SpNestedBorrowMutAt ℓ_in ty' v ty_orig → SpNestedBorrowMutAt ℓ_in ty' v_inner ty_in) →
      (∀ ℓ_in j ty', SpNestedBorrowMutLeafAt ℓ_in r j ty' v ty_orig →
        SpNestedBorrowMutLeafAt ℓ_in r (idx_m + j) ty' v_inner ty_in) →
      (NestedInnerWireAgreedPinsStep sc.env.krate wit.L env_exec.innerOrigin wit.placePin γMap ℓ ni v ty_orig).1 -∗
      (OwnWireOrigAtStep sc.env sc.ctx sc.bridge srWit.opaqueSpec γt
        (srWit.shrPoolOf (.loanInner (env_exec.innerOrigin ℓ) r))
        (srWit.subTicketOf (.loanInner (env_exec.innerOrigin ℓ) r))
        (srWit.ticketOf (.loanInner (env_exec.innerOrigin ℓ) r))
        (srWit.wireOuterLoanOf (.loanInner (env_exec.innerOrigin ℓ) r))
        r fuel_wire idx_w ty_orig pins slotTy.eraseSlotTy
        (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem slotTy).symm) a_slot)).1 -∗
        ([∗list] p ∈ spPipeBorrowMutsAt r v ty_orig,
          SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan p.1) p.2 m_post) ∗
        ([∗list] q ∈ spPipeProjSymsAt r v ty_orig,
          match q.2.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.proj q.1 r) τ_s m_post
          | none => iprop(emp)) := by
  let k_orig := BackSlotKey.loanInner (env_exec.innerOrigin ℓ) r
  intro fuel_wire fuel_relay idx_w idx_m ni v
  induction v using SymVal.ind generalizing fuel_wire fuel_relay idx_w idx_m ni with
  | symB σ ty_s =>
    intro ty_orig pins slotTy a_slot m_post hfw h32 _ _ ⟨_, hok⟩ _ _ _ _ _ hgb _ _ hpins _ hagree hsb_lift _ _ _
    have hty : ty_s = ty_orig := by
      rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
    subst hty
    have hc_r : ty_s.containsRegion r = true := sph_containsRegion_of_giveBackSlotTy?_some hr_ne hgb
    obtain ⟨hwo, hshr_s, hwo_l, hsub_s, htk_s, hpin_s, _⟩ := hwire_coh.1 σ ty_s (hsb_lift σ ty_s .here) hc_r
    have hm_get : m_post.getTyped? (.proj σ r) slotTy = some a_slot := by
      have h1 := hagree.2 σ ty_s (by simp [spPipeProjSymsAt, hgb])
      dsimp only [SlotValMap.getTyped?] at *; rw [h1]
      have hins : (splitPendingRelayAtSlot sc.ctx r fuel_relay (.symB σ ty_s) ty_s slotTy a_slot (SlotValMap.empty sc.ctx)) (.proj σ r) =
          some ⟨slotTy, a_slot⟩ := by
        cases hfr' : fuel_relay with | zero => omega | succ _ => cases ty_s <;> simp [splitPendingRelayAtSlot, hc_r, SlotValMap.insert]
      rw [hins]; dsimp only; split; rename_i h; rw [cast_eq]; rfl; exact absurd rfl h
    iintro _ Hwire
    ihave %hbr := sph_slotCarrierBridgeRel_of_ownWireOrigAt hstaticWf srWit.opaqueSpec γt
      (srWit.shrPoolOf k_orig) (srWit.subTicketOf k_orig) (srWit.ticketOf k_orig)
      (srWit.wireOuterLoanOf k_orig) r fuel_wire idx_w ty_s pins slotTy a_slot hgb $$ Hwire
    ihave Hwire0 := (sph_ownWireOrigAt_mono sc srWit.opaqueSpec γt
      (srWit.shrPoolOf k_orig) (srWit.shrPoolOf (.proj σ r))
      (srWit.subTicketOf k_orig) (srWit.subTicketOf (.proj σ r))
      (srWit.ticketOf k_orig) (srWit.ticketOf (.proj σ r))
      (srWit.wireOuterLoanOf k_orig) (srWit.wireOuterLoanOf (.proj σ r)) r idx_w
      hshr_s.symm hsub_s (fun j p => by simpa [Nat.add_zero] using htk_s idx_w j p) hwo_l
      fuel_wire 0 ty_s pins slotTy.eraseSlotTy _).1 $$ (by simpa [Nat.add_zero] using Hwire)
    have hwire_f :
        OwnWireOrigAt sc.env sc.ctx sc.bridge srWit.opaqueSpec γt
          (srWit.shrPoolOf (.proj σ r)) (srWit.subTicketOf (.proj σ r)) (srWit.ticketOf (.proj σ r))
          (srWit.wireOuterLoanOf (.proj σ r)) r 32 ty_s (srWit.placePin (.proj σ r)) slotTy.eraseSlotTy
          (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem slotTy).symm) a_slot) =
        (OwnWireOrigAtStep sc.env sc.ctx sc.bridge srWit.opaqueSpec γt
          (srWit.shrPoolOf (.proj σ r)) (srWit.subTicketOf (.proj σ r)) (srWit.ticketOf (.proj σ r))
          (srWit.wireOuterLoanOf (.proj σ r)) r fuel_wire 0 ty_s [] slotTy.eraseSlotTy
          (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem slotTy).symm) a_slot)).1 := by
      unfold OwnWireOrigAt; rw [hpin_s]
      exact congrArg Prod.fst (sph_ownWireOrigAtStep_fuel_indep srWit.opaqueSpec γt
        (srWit.shrPoolOf (.proj σ r)) (srWit.subTicketOf (.proj σ r)) (srWit.ticketOf (.proj σ r))
        (srWit.wireOuterLoanOf (.proj σ r)) r 32 fuel_wire 0 ty_s [] slotTy _ h32 hfw hgb)
    have Hslot : wit.slotRes (.proj σ r) slotTy a_slot := (srWit.proj_equiv σ r slotTy a_slot).2 $$ (by
      unfold OwnWireSlotRes OwnWireSlotResBody; rw [hwo, hwire_f]; iexact Hwire0)
    simp only [spPipeBorrowMutsAt, spPipeProjSymsAt, hgb, Option.isSome_some, ↓reduceIte,
      BigSepL.bigSepL_nil, BigSepL.bigSepL_singleton]
    isplitr; · itrivial
    · unfold SlotResEntry; iexists a_slot; isplitr; · ipureintro; exact ⟨hm_get, hbr⟩; · iexact Hslot
  | borrowMut ℓ_in w ih =>
    intro ty_orig pins slotTy a_slot m_post hfw h32 hfr hclean ⟨R, hok⟩ hnd_m hnd_s hner hnbs hnoOv hgb hal hni hpins hrel_idx hagree hsb_lift hsb_cl hmut_lift hleaf_lift
    cases ty_orig with
    | ref ρ inner rk => cases rk with | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Mut =>
      by_cases hρ : ρ = r
      · subst hρ
        have hgb_eq : slotTy = inner.eraseSlotTy := by
          rw [SymTy.giveBackSlotTy?] at hgb; simp only [List.contains, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hgb; exact hgb.symm
        subst hgb_eq
        have he_id : inner.eraseSlotTy.eraseSlotTy = inner.eraseSlotTy := oss_eraseSlotTy_idem inner
        let a_inner : sc.ctx.carrier inner := cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he_id) a_slot
        have hm_get : m_post.getTyped? (.loan ℓ_in) inner = some a_inner := by
          have h1 := hagree.1 ℓ_in inner (by simp [spPipeBorrowMutsAt])
          dsimp only [SlotValMap.getTyped?] at *; rw [h1]
          have hins : (splitPendingRelayAtSlot sc.ctx ρ fuel_relay (.borrowMut ℓ_in w) (.ref ρ inner .Mut)
              inner.eraseSlotTy a_slot (SlotValMap.empty sc.ctx)) (.loan ℓ_in) = some ⟨inner, a_inner⟩ := by
            cases fuel_relay with | zero => omega | succ _ => simp [splitPendingRelayAtSlot, he_id, SlotValMap.insert]; rfl
          rw [hins]; dsimp only; split; rename_i h; rw [cast_eq]; rfl; exact absurd rfl h
        have hfw_pos : ∃ fw', fuel_wire = fw' + 1 := by
          have := sph_symTyFuelSize_pos (.ref ρ inner .Mut); obtain ⟨fw', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega); exact ⟨fw', rfl⟩
        obtain ⟨fw', rfl⟩ := hfw_pos
        obtain ⟨hU_fn, hnb_fn, hbt_fn⟩ := hwire_coh.2.2 ℓ_in inner (hmut_lift ℓ_in inner .here)
        iintro Hpin Hwire
        rw [NestedInnerWireAgreedPinsStep.eq_def] at Hpin; dsimp only at Hpin
        have Hhere_pin : (match (wit.placePin k_orig)[ni ρ]? with
            | some p_in => iprop((wit.L ℓ_in) ↦addr p_in)
            | none => iprop(∃ p_in : MrPlace, (wit.L ℓ_in) ↦addr p_in ∗
                match γMap ρ with | some γ_w => spWireAgreed (GF := GF) γ_w (ni ρ) p_in | none => iprop(emp))) $$ [Hpin] := by
          cases inner.hasBorrows <;> simp only [Bool.false_eq_true, ↓reduceIte] at Hpin
          · iexact Hpin
          · icases Hpin with ⟨H0, _⟩; iexact H0
        rw [OwnWireOrigAtStep.eq_def] at Hwire; simp only [beq_self_eq_true, ↓reduceIte] at Hwire
        have hhead_eq : pins.head? = (srWit.placePin k_orig)[idx_w]? := by
          rw [hpins]; cases hget : (srWit.placePin k_orig)[idx_w]? with
          | none =>
            have hle : (srWit.placePin k_orig).length ≤ idx_w := List.getElem?_eq_none_iff.mp hget
            rw [List.drop_eq_nil_of_le hle]; rfl
          | some p₀ => rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hget).1]; simp [hget]
        rw [← hsrCoh.placePin_eq, hni] at Hhere_pin
        have Hentry : SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ_in) inner m_post $$ [Hhere_pin Hwire] := by
          have hbuild_with_addr : ∀ p_in,
              ((wit.L ℓ_in) ↦addr p_in) -∗
              OwnWireLeafRes sc.env sc.ctx sc.bridge srWit.opaqueSpec γt (srWit.shrPoolOf k_orig) (srWit.subTicketOf k_orig)
                (some p_in) (srWit.ticketOf k_orig idx_w) inner inner.eraseSlotTy
                (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he_id.symm) a_slot) (srWit.wireOuterLoanOf k_orig) -∗
              SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ_in) inner m_post := fun p_in => by
            iintro #Haddr Hleaf
            by_cases hnb_i : inner.hasBorrows = false
            · obtain ⟨H_u, hres_u⟩ := hnb_fn hnb_i
              unfold OwnWireLeafRes at Hleaf; simp only [hnb_i, Bool.not_false, ↓reduceIte, hres_u, he_id, ↓reduceDIte] at Hleaf
              icases Hleaf with ⟨%p_wire, %v_wire, %a_hi, %⟨_, hpeq, hrel_hi⟩, Hown, _, _⟩
              have hp_eq : p_wire = p_in := hpeq p_in rfl; subst hp_eq
              have hcast_a : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he_id)
                  (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he_id.symm) a_slot) = a_inner := by
                apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
              rw [hcast_a] at hrel_hi
              have hU_i : match ovsStripPatternsCore inner with | .slice _ => wit.U (wit.L ℓ_in) = none | _ => True := by
                cases hsp : ovsStripPatternsCore inner with | slice x_sl => exact hU_fn x_sl hsp | _ => trivial
              have hbr_a : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge inner a_inner := fun H' hres' => by
                rw [hres_u] at hres'; cases hres'; exact ⟨a_hi, hrel_hi⟩
              iapply (by unfold SlotResEntry; iexists a_inner; isplitr; ipureintro; exact ⟨hm_get, hbr_a⟩; iexact ·)
              iapply (LoanMutSlotPayload_of_hiLoanMutTok sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
                ℓ_in inner a_inner hres_u a_hi hrel_hi hU_i)
              iapply (hiLoanMutTok_of_ownHiPlace H_u γt (wit.L ℓ_in) p_wire a_hi v_wire) $$ Haddr Hown
            · have hbt_i : inner.hasBorrows = true := Bool.eq_true_of_not_eq_false hnb_i
              obtain ⟨hns_i, hkind_i, hshr_eq_i, hsub_tk_i⟩ := hbt_fn hbt_i
              unfold OwnWireLeafRes at Hleaf; simp only [hbt_i, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he_id, ↓reduceDIte] at Hleaf
              icases Hleaf with ⟨%p_wire, %H_pt, %mv_pt, %ty_pt, %⟨hal_w, hpeq, hty_w⟩, Hpts, #Hinb, _, Hnest⟩
              have hp_eq : p_wire = p_in := hpeq p_in rfl; subst hp_eq
              have hcast_a : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he_id)
                  (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he_id.symm) a_slot) = a_inner := by
                apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
              rw [hcast_a] at Hnest
              have hlay_w : ty_pt.layout? T = some H_pt.semInterp.resolvedTy.layout := hty_w ▸ H_pt.semInterp.tyWf.layout_eq
              have hres_n : sc.env.resolve? inner = none := hstaticWf.borrowsResolveNone inner _ hbt_i
              have hlg_i : loanSliceLenGuard sc.ctx (wit.U (wit.L ℓ_in)) inner a_inner :=
                (loanSliceLenGuard_eq_true_of_not_slice sc.ctx (wit.U (wit.L ℓ_in)) inner a_inner fun ⟨e, he⟩ => by
                  simp [ossIsSliceOrArray, he] at hns_i).mpr trivial
              have hbr_a : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge inner a_inner :=
                sp_slotCarrierBridgeRel_of_borrows hstaticWf.borrowsResolveNone hbt_i a_inner
              have hnsl_pt : ∀ el, ty_pt ≠ .Slice el := fun el heq => by rw [heq, Ty.layout?.eq_def] at hlay_w; simp at hlay_w
              ihave Hnest' := (sph_ownNestedMutTargetValCore_mono_ticket_loan srWit.opaqueSpec γt
                (srWit.shrPoolOf k_orig) (srWit.subTicketOf k_orig) (srWit.loanTicketOf ℓ_in)
                (srWit.wireOuterLoanOf k_orig) (wit.L ℓ_in)
                (fun ρ' j' p' => by
                  by_cases ho : srWit.wireOuterLoanOf k_orig = srWit.wireOuterLoanOf k_orig
                  · exact hsub_tk_i ρ' j' p'
                  · exact absurd rfl ho) 32 inner a_inner mv_pt ty_pt (fun _ => 0)) $$ Hnest
              rw [← hshr_eq_i] at Hnest'
              unfold SlotResEntry; iexists a_inner; isplitr; · ipureintro; exact ⟨hm_get, hbr_a⟩
              unfold LoanMutSlotPayload; rw [hres_n]; isplitr; · ipureintro; exact hlg_i
              iapply (srWit.loan_none_equiv ℓ_in inner a_inner hres_n hns_i).mpr; rw [hkind_i]
              unfold CharonLoanResKind.interp OwnBorrowMutPointeePlace
              have hre_id : inner.eraseSlotTy = inner.eraseSlotTy := rfl
              simp only [hre_id, ↓reduceDIte]
              iexists p_wire, mv_pt, ty_pt, H_pt.semInterp.resolvedTy.pointeeInfo
              isplitr; · ipureintro; exact ⟨hal_w, hlay_w⟩
              isplitr; · iexact Haddr
              isplitl [Hpts]; · unfold liveOwnedPointeePts; cases hm : ty_pt with | Slice el => exact absurd hm (hnsl_pt el) | _ => iexact Hpts
              isplitr; · rw [PlaceInboundsFor, hty_w] at Hinb; iexact Hinb
              · exact Hnest'
          cases hget : (srWit.placePin k_orig)[idx_w]? with
          | some p₀ =>
            rw [hget] at Hhere_pin
            rw [hhead_eq, hget] at Hwire
            exact hbuild_with_addr p₀ $$ Hhere_pin Hwire
          | none =>
            rw [hget] at Hhere_pin; rw [hhead_eq, hget] at Hwire
            have hget_m : (srWit.placePin k_orig)[idx_m]? = none := by
              rcases hrel_idx with h0 | heq; simp [h0]; rw [heq]; exact hget
            obtain ⟨γ_w, hγ, htk_w⟩ := hwire_coh.2.1 ℓ_in idx_m inner (hleaf_lift ℓ_in 0 inner (by rw [SpNestedBorrowMutLeafAt]; exact Or.inl ⟨rfl, rfl, rfl, rfl⟩)) hget_m
            rw [hγ] at Hhere_pin
            icases Hhere_pin with ⟨%p_in, #Haddr, #Hag_in⟩
            by_cases hnb_i : inner.hasBorrows = false
            · obtain ⟨H_u, hres_u⟩ := hnb_fn hnb_i
              unfold OwnWireLeafRes at Hwire; simp only [hnb_i, Bool.not_false, ↓reduceIte, hres_u, he_id, ↓reduceDIte] at Hwire
              icases Hwire with ⟨%p_wire, %v_wire, %a_hi, %⟨hal_w, _, hrel_hi⟩, Hown, #Hinb, Htk⟩
              ihave #Hag_w := htk_w idx_w p_wire $$ Htk
              icases (frameMap_frag_agree (GF := GF) $$ Hag_in Hag_w) with %hveq
              injection hveq with _ hbox; injection hbox with hpeq; subst hpeq
              have Hleaf' : OwnWireLeafRes sc.env sc.ctx sc.bridge srWit.opaqueSpec γt (srWit.shrPoolOf k_orig) (srWit.subTicketOf k_orig)
                  (some p_in) (srWit.ticketOf k_orig idx_w) inner inner.eraseSlotTy
                  (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he_id.symm) a_slot) (srWit.wireOuterLoanOf k_orig) := by
                unfold OwnWireLeafRes; simp only [hnb_i, Bool.not_false, ↓reduceIte, hres_u, he_id, ↓reduceDIte]
                iexists p_in, v_wire, a_hi; isplitr; · ipureintro; exact ⟨hal_w, (fun _ h => by cases h; rfl), hrel_hi⟩
                iframe Hown Hinb; itrivial
              exact hbuild_with_addr p_in $$ Haddr Hleaf'
            · have hbt_i : inner.hasBorrows = true := Bool.eq_true_of_not_eq_false hnb_i
              unfold OwnWireLeafRes at Hwire; simp only [hbt_i, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he_id, ↓reduceDIte] at Hwire
              icases Hwire with ⟨%p_wire, %H_pt, %mv_pt, %ty_pt, %⟨hal_w, _, hty_w⟩, Hpts, #Hinb, Htk, Hnest⟩
              ihave #Hag_w := htk_w idx_w p_wire $$ Htk
              icases (frameMap_frag_agree (GF := GF) $$ Hag_in Hag_w) with %hveq
              injection hveq with _ hbox; injection hbox with hpeq; subst hpeq
              have Hleaf' : OwnWireLeafRes sc.env sc.ctx sc.bridge srWit.opaqueSpec γt (srWit.shrPoolOf k_orig) (srWit.subTicketOf k_orig)
                  (some p_in) (srWit.ticketOf k_orig idx_w) inner inner.eraseSlotTy
                  (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he_id.symm) a_slot) (srWit.wireOuterLoanOf k_orig) := by
                unfold OwnWireLeafRes; simp only [hbt_i, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he_id, ↓reduceDIte]
                iexists p_in, H_pt, mv_pt, ty_pt; isplitr; · ipureintro; exact ⟨hal_w, (fun _ h => by cases h; rfl), hty_w⟩
                iframe Hpts Hinb Hnest; itrivial
              exact hbuild_with_addr p_in $$ Haddr Hleaf'
        simp only [spPipeBorrowMutsAt, spPipeProjSymsAt, beq_self_eq_true, ↓reduceIte, BigSepL.bigSepL_singleton, BigSepL.bigSepL_nil]
        isplitl [Hentry]; · iexact Hentry; · itrivial
      · have hbf : (ρ == r) = false := beq_false_of_ne hρ
        have hcf : ([r] : List RegionVar).contains ρ = false := by simp [List.contains, hρ]
        have hgb' : inner.giveBackSlotTy? [r] = some slotTy := by rw [SymTy.giveBackSlotTy?] at hgb; simpa [hcf] using hgb
        have hbt_i : inner.hasBorrows = true := by
          cases h0 : inner.hasBorrows with | true => rfl | false =>
            exfalso; rw [sp_giveBackSlotTy?_none_of_hasBorrows_false [r] h0] at hgb'; cases hgb'
        have hfw_pos : ∃ fw', fuel_wire = fw' + 1 := by
          have := sph_symTyFuelSize_pos (.ref ρ inner .Mut); obtain ⟨fw', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega); exact ⟨fw', rfl⟩
        obtain ⟨fw', rfl⟩ := hfw_pos
        have hfw' : symTyFuelSize inner ≤ fw' := by have := sph_symTyFuel_mono.2.1 ρ inner .Mut; omega
        have h32' : symTyFuelSize inner ≤ 32 := by have := sph_symTyFuel_mono.2.1 ρ inner .Mut; omega
        have hfr' : symValFuelSize w + symTyFuelSize inner < fuel_relay := by
          have := sph_symValFuel_mono.2.1 ℓ_in w rfl; have := sph_symTyFuel_mono.2.1 ρ inner .Mut; omega
        have hcl' : spTyHasNoBorrowAdtOrSlice inner = true := by rw [spTyHasNoBorrowAdtOrSlice] at hclean; simpa [hbt_i] using hclean
        have hal' : spCarrierArrayLensMatch sc.ctx r inner slotTy a_slot := by rw [spCarrierArrayLensMatch] at hal; simpa [hbf] using hal
        have hnd_w : (mutBorrowsInVal w).Nodup := by rw [mutBorrowsInVal, collectInVal_borrowMut] at hnd_m; exact (List.nodup_cons.mp hnd_m).2
        have hnd_sw : (symBsInVal w).Nodup := by simpa [symBsInVal, collectInVal_borrowMut] using hnd_s
        have hagree' : spAgreeOnRegionKeys r w inner
            (splitPendingRelayAtSlot sc.ctx r fuel_relay w inner slotTy a_slot (SlotValMap.empty sc.ctx)) m_post := by
          refine ⟨fun ℓ' ty' hm => ?_, fun σ' τ_s hm => ?_⟩
          · have h1 := hagree.1 ℓ' ty' (by simpa [spPipeBorrowMutsAt, hbf] using hm)
            cases hfr_c : fuel_relay with | zero => omega | succ fr' =>
              rw [← h1]
              have hr_eq : splitPendingRelayAtSlot sc.ctx r (fr' + 1) (.borrowMut ℓ_in w) (.ref ρ inner .Mut) slotTy a_slot (SlotValMap.empty sc.ctx) =
                  splitPendingRelayAtSlot sc.ctx r fr' w inner slotTy a_slot (SlotValMap.empty sc.ctx) := by simp [splitPendingRelayAtSlot, hbf]
              rw [hr_eq]
              exact sph_splitPendingRelayAtSlot_indep_acc_on_mem sc.ctx hr_ne fr' w inner slotTy a_slot _ _ (.loan ℓ')
                (by omega) ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
                (by simpa [SpNoBorrowSlice] using hnbs) hgb' hal' (Or.inl ⟨ℓ', ty', rfl, hm⟩)
          · have h1 := hagree.2 σ' τ_s (by simpa [spPipeProjSymsAt, hbf] using hm)
            cases hfr_c : fuel_relay with | zero => omega | succ fr' =>
              rw [← h1]
              have hr_eq : splitPendingRelayAtSlot sc.ctx r (fr' + 1) (.borrowMut ℓ_in w) (.ref ρ inner .Mut) slotTy a_slot (SlotValMap.empty sc.ctx) =
                  splitPendingRelayAtSlot sc.ctx r fr' w inner slotTy a_slot (SlotValMap.empty sc.ctx) := by simp [splitPendingRelayAtSlot, hbf]
              rw [hr_eq]
              exact sph_splitPendingRelayAtSlot_indep_acc_on_mem sc.ctx hr_ne fr' w inner slotTy a_slot _ _ (.proj σ' r)
                (by omega) ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
                (by simpa [SpNoBorrowSlice] using hnbs) hgb' hal' (Or.inr ⟨σ', τ_s, rfl, hm⟩)
        iintro Hpin Hwire
        rw [NestedInnerWireAgreedPinsStep.eq_def] at Hpin; simp only [hbf, Bool.false_eq_true, ↓reduceIte, hbt_i, ↓reduceIte] at Hpin
        rw [OwnWireOrigAtStep.eq_def] at Hwire; simp only [hbf, Bool.false_eq_true, ↓reduceIte] at Hwire
        icases Hpin with ⟨_, Hpin_w⟩
        have hni' : (fun ρ₀ => if ρ₀ == ρ then ni ρ₀ + 1 else ni ρ₀) r = idx_w := by simp [hbf, hni]
        simp only [spPipeBorrowMutsAt, spPipeProjSymsAt, hbf, Bool.false_eq_true, ↓reduceIte]
        exact ih fw' fuel_relay idx_w idx_m _ inner pins slotTy a_slot m_post hfw' h32' hfr' hcl'
          ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
          hnd_w hnd_sw (by simpa [SpNoErasedMutRegion] using hner).2 (by simpa [SpNoBorrowSlice] using hnbs)
          (by simp only [splitPendingTargetNoOverlap, Bool.and_eq_true] at hnoOv; exact hnoOv.2) hgb' hal' hni' hpins hrel_idx hagree'
          (fun σ τ_s hm => hsb_lift σ τ_s (.borrowMut hm)) (fun σ τ_s hm => hsb_cl σ τ_s (.borrowMut hm))
          (fun ℓ' ty' hm => hmut_lift ℓ' ty' (.borrowMut hm))
          (fun ℓ' j ty' hm => hleaf_lift ℓ' j ty' (by rw [SpNestedBorrowMutLeafAt]; right; exact ⟨hbt_i, Nat.zero_le _, by simpa [hbf] using hm⟩))
          $$ Hpin_w Hwire
  | box w ih =>
    intro ty_orig pins slotTy a_slot m_post hfw h32 hfr hclean ⟨R, hok⟩ hnd_m hnd_s hner hnbs hnoOv hgb hal hni hpins hrel_idx hagree hsb_lift hsb_cl hmut_lift hleaf_lift
    cases ty_orig with
    | box inner =>
      have hfw_pos : ∃ fw', fuel_wire = fw' + 1 := by
        have := sph_symTyFuelSize_pos (.box inner); obtain ⟨fw', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega); exact ⟨fw', rfl⟩
      obtain ⟨fw', rfl⟩ := hfw_pos
      have hfw' : symTyFuelSize inner ≤ fw' := by have := sph_symTyFuel_mono.1 inner; omega
      have h32' : symTyFuelSize inner ≤ 32 := by have := sph_symTyFuel_mono.1 inner; omega
      have hfr' : symValFuelSize w + symTyFuelSize inner < fuel_relay := by
        have := sph_symValFuel_mono.1 w inner rfl; have := sph_symTyFuel_mono.1 inner; omega
      have hgb' : inner.giveBackSlotTy? [r] = some slotTy := by simpa [SymTy.giveBackSlotTy?] using hgb
      have hal' : spCarrierArrayLensMatch sc.ctx r inner slotTy a_slot := by simpa [spCarrierArrayLensMatch] using hal
      have hagree' : spAgreeOnRegionKeys r w inner
          (splitPendingRelayAtSlot sc.ctx r fuel_relay w inner slotTy a_slot (SlotValMap.empty sc.ctx)) m_post := by
        refine ⟨fun ℓ' ty' hm => ?_, fun σ' τ_s hm => ?_⟩
        · have h1 := hagree.1 ℓ' ty' (by simpa [spPipeBorrowMutsAt] using hm)
          cases hfr_c : fuel_relay with | zero => omega | succ fr' =>
            rw [← h1]
            have hr_eq : splitPendingRelayAtSlot sc.ctx r (fr' + 1) (.box w) (.box inner) slotTy a_slot (SlotValMap.empty sc.ctx) =
                splitPendingRelayAtSlot sc.ctx r fr' w inner slotTy a_slot (SlotValMap.empty sc.ctx) := rfl
            rw [hr_eq]
            exact sph_splitPendingRelayAtSlot_indep_acc_on_mem sc.ctx hr_ne fr' w inner slotTy a_slot _ _ (.loan ℓ')
              (by omega) ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
              (by simpa [SpNoBorrowSlice] using hnbs) hgb' hal' (Or.inl ⟨ℓ', ty', rfl, hm⟩)
        · have h1 := hagree.2 σ' τ_s (by simpa [spPipeProjSymsAt] using hm)
          cases hfr_c : fuel_relay with | zero => omega | succ fr' =>
            rw [← h1]
            have hr_eq : splitPendingRelayAtSlot sc.ctx r (fr' + 1) (.box w) (.box inner) slotTy a_slot (SlotValMap.empty sc.ctx) =
                splitPendingRelayAtSlot sc.ctx r fr' w inner slotTy a_slot (SlotValMap.empty sc.ctx) := rfl
            rw [hr_eq]
            exact sph_splitPendingRelayAtSlot_indep_acc_on_mem sc.ctx hr_ne fr' w inner slotTy a_slot _ _ (.proj σ' r)
              (by omega) ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
              (by simpa [SpNoBorrowSlice] using hnbs) hgb' hal' (Or.inr ⟨σ', τ_s, rfl, hm⟩)
      iintro Hpin Hwire
      rw [NestedInnerWireAgreedPinsStep.eq_def] at Hpin; rw [OwnWireOrigAtStep.eq_def] at Hwire
      simp only [spPipeBorrowMutsAt, spPipeProjSymsAt]
      exact ih fw' fuel_relay idx_w idx_m ni inner pins slotTy a_slot m_post hfw' h32' hfr'
        (by simpa [spTyHasNoBorrowAdtOrSlice] using hclean)
        ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
        (by simpa [mutBorrowsInVal, collectInVal_box] using hnd_m)
        (by simpa [symBsInVal, collectInVal_box] using hnd_s)
        (by simpa [SpNoErasedMutRegion] using hner) (by simpa [SpNoBorrowSlice] using hnbs)
        (by simpa [splitPendingTargetNoOverlap] using hnoOv) hgb' hal' hni hpins hrel_idx hagree'
        (fun σ τ_s hm => hsb_lift σ τ_s (.box hm)) (fun σ τ_s hm => hsb_cl σ τ_s (.box hm))
        (fun ℓ' ty' hm => hmut_lift ℓ' ty' (.box hm)) (fun ℓ' j ty' hm => hleaf_lift ℓ' j ty' (.box hm)) $$ Hpin Hwire
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple vs ih =>
    intro ty_orig pins slotTy a_slot m_post hfw h32 hfr hclean ⟨R, hok⟩ hnd_m hnd_s hner hnbs hnoOv hgb hal hni hpins hrel_idx hagree hsb_lift hsb_cl hmut_lift hleaf_lift
    obtain ⟨ts, rfl, hlen⟩ := (sp_sc_argOK_container_shape ⟨R, hok⟩).1 vs rfl
    have hfw_pos : ∃ fw', fuel_wire = fw' + 1 := by
      have := sph_symTyFuelSize_pos (.tuple ts); obtain ⟨fw', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega); exact ⟨fw', rfl⟩
    obtain ⟨fw', rfl⟩ := hfw_pos
    have hact_eq : (ts.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) = ts.filterMap (·.giveBackSlotTy? [r]) := by
      clear hgb hfw h32 hfr hclean hok hal hpins hagree ih; induction ts with | nil => rfl | cons e es ihe =>
        simp only [List.attach_cons, List.filterMap_cons, List.filterMap_map]; cases e.giveBackSlotTy? [r] <;> simp [ihe]
    rw [SymTy.giveBackSlotTy?, hact_eq] at hgb
    let activeTys := ts.filterMap (·.giveBackSlotTy? [r])
    let activeElems := ts.filter (fun e => (e.giveBackSlotTy? [r]).isSome)
    have hact_map : ∀ (es : List SymTy),
        (es.filterMap (·.giveBackSlotTy? [r])).length = (es.filter (fun e => (e.giveBackSlotTy? [r]).isSome)).length ∧
        ∀ (k : Nat) (hk : k < (es.filterMap (·.giveBackSlotTy? [r])).length),
          ((es.filter (fun e => (e.giveBackSlotTy? [r]).isSome))[k]'(by omega)).giveBackSlotTy? [r] =
            some ((es.filterMap (·.giveBackSlotTy? [r]))[k]'hk) := by
      intro es; induction es with | nil => exact ⟨rfl, fun _ h => by cases h⟩ | cons x xs ihx =>
        cases hx : x.giveBackSlotTy? [r] with
        | none => simp only [List.filterMap_cons, List.filter_cons, hx, Option.isSome_none]; exact ihx
        | some sx =>
          simp only [List.filterMap_cons, List.filter_cons, hx, Option.isSome_some, List.length_cons]
          refine ⟨congrArg Nat.succ ihx.1, fun k hk => ?_⟩
          cases k with | zero => exact hx | succ k' => exact ihx.2 k' (by omega)
    have hclean_el : ∀ e ∈ ts, (!e.hasBorrows || spTyHasNoBorrowAdtOrSlice e) = true := fun e he => by
      rw [spTyHasNoBorrowAdtOrSlice, List.all_eq_true] at hclean; exact hclean ⟨e, he⟩ (List.mem_attach _ _)
    have hok_p : ∀ p ∈ vs.zip ts, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true := fun ⟨vᵢ, tᵢ⟩ hm => by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm; simp only [List.length_zip] at hk
      have hzm : (⟨vs[k], List.getElem_mem (by omega)⟩, ts[k]'(by omega)) ∈ vs.attach.zip ts := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen]; omega, by simp⟩
      have hg := List.getElem_zip hk; rw [hget] at hg
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; rw [← hg.1, ← hg.2]; exact h.2 _ hzm)
    have hnd_v : ∀ v ∈ vs, (mutBorrowsInVal v).Nodup ∧ (symBsInVal v).Nodup := fun v hv => by
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hv
      rw [mutBorrowsInVal, collectInVal_tuple, List.flatMap_append, List.flatMap_cons] at hnd_m
      rw [symBsInVal, collectInVal_tuple, List.flatMap_append, List.flatMap_cons] at hnd_s
      exact ⟨(List.nodup_append.mp (List.nodup_append.mp hnd_m).2).1, (List.nodup_append.mp (List.nodup_append.mp hnd_s).2).1⟩
    have hner_p : ∀ p ∈ vs.zip ts, SpNoErasedMutRegion p.1 p.2 := (by simpa [SpNoErasedMutRegion] using hner).2
    have hnbs_p : ∀ p ∈ vs.zip ts, SpNoBorrowSlice p.1 p.2 := (by simpa [SpNoBorrowSlice] using hnbs).2
    have hnoOv_p : ∀ p ∈ vs.zip ts, splitPendingTargetNoOverlap [r] p.1 p.2 = true := fun ⟨vᵢ, tᵢ⟩ hm => by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm; simp only [List.length_zip] at hk
      have hzm : (⟨vs[k], List.getElem_mem (by omega)⟩, ts[k]'(by omega)) ∈ vs.attach.zip ts := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen]; omega, by simp⟩
      have hg := List.getElem_zip hk; rw [hget] at hg
      simp only [splitPendingTargetNoOverlap, List.all_eq_true] at hnoOv
      rw [← hg.1, ← hg.2]; exact hnoOv _ hzm
    have hagree_mem : ∀ (k_pos : Nat) (hkv : k_pos < vs.length) (hkt : k_pos < ts.length) (sTy_k : SymTy) (a_k : sc.ctx.carrier sTy_k),
        ts[k_pos].giveBackSlotTy? [r] = some sTy_k →
        (∀ x_pos : Nat, ∀ (hkx : x_pos < activeElems.length), activeElems[x_pos] = ts[k_pos] →
          True) → True := fun _ _ _ _ _ _ _ => trivial
    cases hact : activeTys with
    | nil => rw [hact] at hgb; simp [combineTupleBackTys] at hgb
    | cons t₀ rest =>
      cases rest with
      | nil =>
        simp only [hact, combineTupleBackTys, Option.some.injEq] at hgb; subst hgb
        have hl1 : activeElems.length = 1 := by dsimp only [activeElems]; rw [← (hact_map ts).1]; simp [activeTys, hact]
        obtain ⟨e₀, he₀⟩ : ∃ e₀, activeElems = [e₀] := by
          cases activeElems with | nil => simp at hl1 | cons x xs => cases xs with | nil => exact ⟨x, rfl⟩ | cons _ _ => simp at hl1
        have hgb₀ : e₀.giveBackSlotTy? [r] = some slotTy := by
          have h0 := (hact_map ts).2 0 (by simp [activeTys, hact]); simpa [activeElems, he₀, activeTys, hact] using h0
        have he_mem : e₀ ∈ activeElems := he₀ ▸ .head _
        obtain ⟨k, hkt, hgk⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp he_mem).1
        have hkv : k < vs.length := hlen ▸ hkt
        have hother : ∀ j (hj : j < ts.length), j ≠ k → ts[j].giveBackSlotTy? [r] = none := by
          intro j hj hne; cases hg : ts[j].giveBackSlotTy? [r] with | none => rfl | some s =>
            exfalso; have hm_j := List.mem_filter.mpr ⟨List.getElem_mem hj, by simp [hg]⟩
            have hcount : (ts.filter (fun e => (e.giveBackSlotTy? [r]).isSome)).length = 1 := by simpa [activeElems] using hl1
            clear hgb hact he₀ hgk hact_eq hact_map hok_p hnd_v hner_p hnbs_p hnoOv_p; induction ts generalizing k j with
            | nil => cases hkt | cons y ys ihy => cases k with
              | zero => cases j with | zero => exact hne rfl | succ j' =>
                simp only [List.filter_cons] at hcount; have hpy := (List.mem_filter.mp (he₀ ▸ .head _)).2
                simp only [hpy, ↓reduceIte, List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff, List.filter_eq_nil_iff] at hcount
                exact absurd (by simp [hg]) (hcount (ys[j']) (List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
              | succ k' => cases j with
                | zero =>
                  simp only [List.filter_cons] at hcount; simp only [List.getElem_cons_zero] at hg
                  simp only [hg, Option.isSome_some, ↓reduceIte, List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff, List.filter_eq_nil_iff] at hcount
                  exact absurd (List.mem_filter.mp (he₀ ▸ .head _)).2 (hcount (ys[k']) (List.getElem_mem (Nat.lt_of_succ_lt_succ hkt)))
                | succ j' =>
                  simp only [List.filter_cons] at hcount; split at hcount; simp at hcount
                  exact ihy hcount (Nat.lt_of_succ_lt_succ hkt) (Nat.lt_of_succ_lt_succ hj) (fun h => hne (congrArg Nat.succ h)) (by simpa using hm_j) hg
        have hmem_z : (vs[k], ts[k]) ∈ vs.zip ts := by rw [List.mem_iff_getElem]; exact ⟨k, by simp [hkv, hkt], by simp⟩
        have hvk_m := List.getElem_mem hkv; have htk_m := List.getElem_mem hkt
        have hgb_k : ts[k].giveBackSlotTy? [r] = some slotTy := hgk ▸ hgb₀
        have hbt_k : ts[k].hasBorrows = true := by
          cases h0 : ts[k].hasBorrows with | true => rfl | false =>
            exfalso; rw [sp_giveBackSlotTy?_none_of_hasBorrows_false [r] h0] at hgb_k; cases hgb_k
        have hcl_k : spTyHasNoBorrowAdtOrSlice ts[k] = true := by simpa [hbt_k] using hclean_el ts[k] htk_m
        have hal_k : spCarrierArrayLensMatch sc.ctx r ts[k] slotTy a_slot := by
          rw [spCarrierArrayLensMatch] at hal; dsimp only at hal; simpa [takeSlotArgForTuple?, takeSlotArgForActiveTys?, hact, he₀, hgk] using hal
        have hnil_other : ∀ j (hj : j < ts.length), j ≠ k →
            spPipeBorrowMutsAt r (vs[j]'(hlen ▸ hj)) ts[j] = [] ∧ spPipeProjSymsAt r (vs[j]'(hlen ▸ hj)) ts[j] = [] := fun j hj hne =>
          sph_spPipeLists_nil_of_giveBack_none ⟨R, hok_p _ (by rw [List.mem_iff_getElem]; exact ⟨j, by simp [hlen, hj], by simp⟩)⟩ (hother j hj hne)
        have hp_bm : spPipeBorrowMutsAt r (.tuple vs) (.tuple ts) = spPipeBorrowMutsAt r vs[k] ts[k] := by
          clear ih hagree hfw h32 hfr hgb hact hal; rw [spPipeBorrowMutsAt]
          have aux : ∀ (us : List SymVal) (ws : List SymTy) (k₀ : Nat) (hku : k₀ < us.length) (hl : us.length = ws.length),
              (∀ j (hj : j < ws.length), j ≠ k₀ → spPipeBorrowMutsAt r (us[j]'(hl ▸ hj)) ws[j] = []) →
              ((us.zip ws).flatMap fun p => spPipeBorrowMutsAt r p.1 p.2) = spPipeBorrowMutsAt r us[k₀] (ws[k₀]'(hl ▸ hku)) := by
            intro us; induction us with | nil => intro _ _ hku; cases hku | cons u us ihu =>
              intro ws k₀ hku hl ho; cases ws with | nil => simp at hl | cons w ws =>
                simp only [List.zip_cons_cons, List.flatMap_cons]
                cases k₀ with
                | zero =>
                  have h0 : ((us.zip ws).flatMap fun p => spPipeBorrowMutsAt r p.1 p.2) = [] := by
                    rw [List.flatMap_eq_nil_iff]; intro p hp; obtain ⟨j, hj, hgp⟩ := List.mem_iff_getElem.mp hp; simp only [List.length_zip] at hj
                    have hg := List.getElem_zip hj; rw [hgp] at hg; rw [← hg.1, ← hg.2]
                    exact ho (j + 1) (by simp; omega) (by omega)
                  rw [h0, List.append_nil]; rfl
                | succ k' =>
                  rw [ho 0 (Nat.zero_lt_succ _) (by omega), List.nil_append]
                  exact ihu ws k' (Nat.lt_of_succ_lt_succ hku) (Nat.succ.inj hl) fun j hj hne => ho (j + 1) (Nat.succ_lt_succ hj) (fun h => hne (Nat.succ.inj h))
          exact aux vs ts k hkv hlen fun j hj hne => (hnil_other j hj hne).1
        have hp_ps : spPipeProjSymsAt r (.tuple vs) (.tuple ts) = spPipeProjSymsAt r vs[k] ts[k] := by
          clear ih hagree hfw h32 hfr hgb hact hal; rw [spPipeProjSymsAt]
          have aux : ∀ (us : List SymVal) (ws : List SymTy) (k₀ : Nat) (hku : k₀ < us.length) (hl : us.length = ws.length),
              (∀ j (hj : j < ws.length), j ≠ k₀ → spPipeProjSymsAt r (us[j]'(hl ▸ hj)) ws[j] = []) →
              ((us.zip ws).flatMap fun p => spPipeProjSymsAt r p.1 p.2) = spPipeProjSymsAt r us[k₀] (ws[k₀]'(hl ▸ hku)) := by
            intro us; induction us with | nil => intro _ _ hku; cases hku | cons u us ihu =>
              intro ws k₀ hku hl ho; cases ws with | nil => simp at hl | cons w ws =>
                simp only [List.zip_cons_cons, List.flatMap_cons]
                cases k₀ with
                | zero =>
                  have h0 : ((us.zip ws).flatMap fun p => spPipeProjSymsAt r p.1 p.2) = [] := by
                    rw [List.flatMap_eq_nil_iff]; intro p hp; obtain ⟨j, hj, hgp⟩ := List.mem_iff_getElem.mp hp; simp only [List.length_zip] at hj
                    have hg := List.getElem_zip hj; rw [hgp] at hg; rw [← hg.1, ← hg.2]
                    exact ho (j + 1) (by simp; omega) (by omega)
                  rw [h0, List.append_nil]; rfl
                | succ k' =>
                  rw [ho 0 (Nat.zero_lt_succ _) (by omega), List.nil_append]
                  exact ihu ws k' (Nat.lt_of_succ_lt_succ hku) (Nat.succ.inj hl) fun j hj hne => ho (j + 1) (Nat.succ_lt_succ hj) (fun h => hne (Nat.succ.inj h))
          exact aux vs ts k hkv hlen fun j hj hne => (hnil_other j hj hne).2
        have hagree_k : spAgreeOnRegionKeys r vs[k] ts[k]
            (splitPendingRelayAtSlot sc.ctx r fuel_relay vs[k] ts[k] slotTy a_slot (SlotValMap.empty sc.ctx)) m_post := by
          -- Single active element `e₀ = ts[k]` inside `(vs, ts)` -> relay on `(.tuple vs, .tuple ts)` passes `a_slot` only to `k`!
          refine ⟨fun ℓ' ty' hm => ?_, fun σ' τ_s hm => ?_⟩
          · have h1 := hagree.1 ℓ' ty' (hp_bm.symm ▸ hm)
            cases hfr_c : fuel_relay with | zero => omega | succ fr' =>
              rw [← h1]
              have htup_eq : splitPendingRelayAtSlot sc.ctx r (fr' + 1) (.tuple vs) (.tuple ts) slotTy a_slot (SlotValMap.empty sc.ctx) =
                  (([(vs[k], ts[k])].zip [⟨slotTy, a_slot⟩]).foldl
                    (fun mAcc ((vᵢ, tᵢ), ⟨sTy, aᵢ⟩) => splitPendingRelayAtSlot sc.ctx r fr' vᵢ tᵢ sTy aᵢ mAcc) (SlotValMap.empty sc.ctx)) := by
                dsimp only [splitPendingRelayAtSlot, takeSlotArgForTuple?, takeSlotArgForActiveTys?]
                rw [hact]; simp only
                have hfl_eq : (vs.zip ts).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome) = [(vs[k], ts[k])] := by
                  clear h1 hgb hact he₀ hgk ih; induction vs generalizing ts k with
                  | nil => cases hkv | cons u us ihu => cases ts with | nil => cases hkt | cons w ws =>
                    simp only [List.zip_cons_cons, List.filter_cons]
                    cases k with
                    | zero =>
                      have hgs : (w.giveBackSlotTy? [r]).isSome = true := by simp [hgb_k]
                      have hnil : (us.zip ws).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome) = [] := by
                        rw [List.filter_eq_nil_iff]; intro p hp; obtain ⟨j, hj, hgp⟩ := List.mem_iff_getElem.mp hp
                        simp only [List.length_zip] at hj; have hg := List.getElem_zip hj; rw [hgp] at hg; rw [← hg.2]
                        simp [hother (j + 1) (by simp; omega) (by omega)]
                      simp [hgs, hnil]
                    | succ k' =>
                      have hgn : (w.giveBackSlotTy? [r]).isSome = false := by simp [hother 0 (Nat.zero_lt_succ _) (by omega)]
                      simp only [hgn, Bool.false_eq_true, ↓reduceIte]
                      exact ihu ws k' (Nat.lt_of_succ_lt_succ hkv) (Nat.succ.inj hlen) (Nat.lt_of_succ_lt_succ hkt) hgb_k hclean_el
                        (fun j hj hne => hother (j + 1) (Nat.succ_lt_succ hj) (fun h => hne (Nat.succ.inj h)))
                rw [hfl_eq]; rfl
              rw [htup_eq]; simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
              exact (sph_splitPendingRelayAtSlot_indep_acc_on_mem sc.ctx hr_ne fr' vs[k] ts[k] slotTy a_slot _ _ (.loan ℓ')
                (by have := sph_symValFuel_mono.2.2.1 vs vs[k] rfl hvk_m; have := sph_symTyFuel_mono.2.2.1 ts ts[k] htk_m; omega)
                ⟨R, hok_p _ hmem_z⟩ (hnbs_p _ hmem_z) hgb_k hal_k (Or.inl ⟨ℓ', ty', rfl, hm⟩)).symm
          · have h1 := hagree.2 σ' τ_s (hp_ps.symm ▸ hm)
            cases hfr_c : fuel_relay with | zero => omega | succ fr' =>
              rw [← h1]
              have htup_eq : splitPendingRelayAtSlot sc.ctx r (fr' + 1) (.tuple vs) (.tuple ts) slotTy a_slot (SlotValMap.empty sc.ctx) =
                  (([(vs[k], ts[k])].zip [⟨slotTy, a_slot⟩]).foldl
                    (fun mAcc ((vᵢ, tᵢ), ⟨sTy, aᵢ⟩) => splitPendingRelayAtSlot sc.ctx r fr' vᵢ tᵢ sTy aᵢ mAcc) (SlotValMap.empty sc.ctx)) := by
                dsimp only [splitPendingRelayAtSlot, takeSlotArgForTuple?, takeSlotArgForActiveTys?]
                rw [hact]; simp only
                have hfl_eq : (vs.zip ts).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome) = [(vs[k], ts[k])] := by
                  clear h1 hgb hact he₀ hgk ih; induction vs generalizing ts k with
                  | nil => cases hkv | cons u us ihu => cases ts with | nil => cases hkt | cons w ws =>
                    simp only [List.zip_cons_cons, List.filter_cons]
                    cases k with
                    | zero =>
                      have hgs : (w.giveBackSlotTy? [r]).isSome = true := by simp [hgb_k]
                      have hnil : (us.zip ws).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome) = [] := by
                        rw [List.filter_eq_nil_iff]; intro p hp; obtain ⟨j, hj, hgp⟩ := List.mem_iff_getElem.mp hp
                        simp only [List.length_zip] at hj; have hg := List.getElem_zip hj; rw [hgp] at hg; rw [← hg.2]
                        simp [hother (j + 1) (by simp; omega) (by omega)]
                      simp [hgs, hnil]
                    | succ k' =>
                      have hgn : (w.giveBackSlotTy? [r]).isSome = false := by simp [hother 0 (Nat.zero_lt_succ _) (by omega)]
                      simp only [hgn, Bool.false_eq_true, ↓reduceIte]
                      exact ihu ws k' (Nat.lt_of_succ_lt_succ hkv) (Nat.succ.inj hlen) (Nat.lt_of_succ_lt_succ hkt) hgb_k hclean_el
                        (fun j hj hne => hother (j + 1) (Nat.succ_lt_succ hj) (fun h => hne (Nat.succ.inj h)))
                rw [hfl_eq]; rfl
              rw [htup_eq]; simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
              exact (sph_splitPendingRelayAtSlot_indep_acc_on_mem sc.ctx hr_ne fr' vs[k] ts[k] slotTy a_slot _ _ (.proj σ' r)
                (by have := sph_symValFuel_mono.2.2.1 vs vs[k] rfl hvk_m; have := sph_symTyFuel_mono.2.2.1 ts ts[k] htk_m; omega)
                ⟨R, hok_p _ hmem_z⟩ (hnbs_p _ hmem_z) hgb_k hal_k (Or.inr ⟨σ', τ_s, rfl, hm⟩)).symm
        iintro Hpin Hwire
        rw [NestedInnerWireAgreedPinsStep.eq_def] at Hpin; rw [OwnWireOrigAtStep.eq_def] at Hwire; dsimp only at Hwire
        rw [he₀] at Hwire; dsimp only at Hwire
        have hpick_pin : ∀ (us : List SymVal) (ws : List SymTy) (k₀ : Nat) (hku : k₀ < us.length) (hl : us.length = ws.length) (ni' : RegionVar → Nat),
            (∀ p ∈ us.zip ws, (∃ R', splitPendingArgOK R' p.1 p.2 = true ∨ splitPendingArgOKDag R' p.1 p.2 = true) ∧
              SpNoErasedMutRegion p.1 p.2 ∧ SpNoBorrowSlice p.1 p.2 ∧ splitPendingTargetNoOverlap [r] p.1 p.2 = true) →
            (∀ w ∈ ws, (!w.hasBorrows || spTyHasNoBorrowAdtOrSlice w) = true) →
            (∀ σ τ_s, (∃ p ∈ us.zip ws, SpNestedSymBAt σ τ_s p.1 p.2) → τ_s.hasBorrows = true → spTyHasNoBorrowAdtOrSlice τ_s = true) →
            (∀ j (hj : j < ws.length), j ≠ k₀ → ws[j].giveBackSlotTy? [r] = none) →
            (NestedInnerWireAgreedPinsList sc.env.krate wit.L env_exec.innerOrigin wit.placePin γMap ℓ ni' us ws).1 ⊢@{IProp GF}
              ∃ ni₀ : RegionVar → Nat, ⌜ni₀ r = ni' r⌝ ∗
                (NestedInnerWireAgreedPinsStep sc.env.krate wit.L env_exec.innerOrigin wit.placePin γMap ℓ ni₀ (us[k₀]) (ws[k₀]'(hl ▸ hku))).1 := by
          intro us; induction us with | nil => intro _ _ hku; cases hku | cons u us ihu =>
            intro ws k₀ hku hl ni' hp_a hcw hsb_a ho_a; cases ws with | nil => simp at hl | cons w ws =>
              rw [NestedInnerWireAgreedPinsList.eq_def]; dsimp only; iintro ⟨Hhd, Htl⟩
              cases k₀ with
              | zero => iexists ni'; isplitr; · ipureintro; rfl; · iexact Hhd
              | succ k' =>
                have hzero_c := sph_spWireOrigLeafCount_zero_of_giveBack_none hr_ne (hcw _ (.head _)) (ho_a 0 (Nat.zero_lt_succ _) (by omega))
                have hni_eq := sph_nestedInnerWireAgreedPinsStep_nextIdx_eq sc.env.krate wit.L env_exec.innerOrigin wit.placePin γMap ℓ r hr_ne u w ni'
                  (hp_a _ (.head _)).1 (hp_a _ (.head _)).2.1 (hp_a _ (.head _)).2.2.1 (hp_a _ (.head _)).2.2.2
                  (fun σ τ_s hm => hsb_a σ τ_s ⟨_, .head _, hm⟩)
                icases (ihu ws k' (Nat.lt_of_succ_lt_succ hku) (Nat.succ.inj hl) _
                  (fun p hp => hp_a p (.tail _ hp)) (fun z hz => hcw z (.tail _ hz))
                  (fun σ τ_s ⟨p, hp, hm⟩ => hsb_a σ τ_s ⟨p, .tail _ hp, hm⟩)
                  (fun j hj hne => ho_a (j + 1) (Nat.succ_lt_succ hj) (fun h => hne (Nat.succ.inj h)))) $$ Htl with
                  ⟨%ni₀, %hni₀, Hres⟩
                iexists ni₀; isplitr; · ipureintro; rw [hni₀, hni_eq, hzero_c, Nat.add_zero]; · iexact Hres
        icases (hpick_pin vs ts k hkv hlen ni
          (fun p hp => ⟨⟨R, hok_p p hp⟩, hner_p p hp, hnbs_p p hp, hnoOv_p p hp⟩) hclean_el
          (fun σ τ_s ⟨p, hp, hm⟩ => hsb_cl σ τ_s (.tuple hp hm)) hother) $$ Hpin with ⟨%ni₀, %hni₀, Hpin_k⟩
        have hzero_pre : ((vs.take k).attach.zip (ts.take k)).map (fun p => spNestedMutCount r p.1.1 p.2) |>.sum = 0 := by
          rw [List.sum_eq_zero_iff]; intro n hn; simp only [List.mem_map] at hn; rcases hn with ⟨⟨⟨x, hx⟩, t⟩, hm, rfl⟩
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hm; simp only [List.length_zip, List.length_attach, List.length_take] at hj
          have hg := List.getElem_zip hj; rw [hget] at hg
          have hjk : j < k := by omega
          have hj_t : j < ts.length := by omega
          have hmt : (x, t) ∈ vs.zip ts := by
            rw [List.mem_iff_getElem]; refine ⟨j, by simp [hlen, hj_t], ?_⟩
            have h1 := congrArg Subtype.val hg.1; simp only [List.getElem_attach, List.getElem_take] at h1
            have h2 := hg.2; simp only [List.getElem_take] at h2; rw [List.getElem_zip]; exact Prod.ext h1 h2
          exact sph_nestedMutCount_zero_of_giveBack_none ⟨R, hok_p _ hmt⟩ (hner_p _ hmt)
            (by have h2 := hg.2; simp only [List.getElem_take] at h2; rw [← h2]; exact hother j hj_t (by omega))
        rw [hp_bm, hp_ps]
        exact ih fw' fuel_relay idx_w idx_m ni₀ ts[k] pins slotTy a_slot m_post
          (by have := sph_symTyFuel_mono.2.2.1 ts ts[k] htk_m; omega) (by have := sph_symTyFuel_mono.2.2.1 ts ts[k] htk_m; omega)
          (by have := sph_symValFuel_mono.2.2.1 vs vs[k] rfl hvk_m; have := sph_symTyFuel_mono.2.2.1 ts ts[k] htk_m; omega)
          hcl_k ⟨R, hok_p _ hmem_z⟩ (hnd_v _ hvk_m).1 (hnd_v _ hvk_m).2 (hner_p _ hmem_z) (hnbs_p _ hmem_z) (hnoOv_p _ hmem_z)
          hgb_k hal_k (hni₀.trans hni) hpins hrel_idx hagree_k
          (fun σ τ_s hm => hsb_lift σ τ_s (.tuple hmem_z hm)) (fun σ τ_s hm => hsb_cl σ τ_s (.tuple hmem_z hm))
          (fun ℓ' ty' hm => hmut_lift ℓ' ty' (.tuple hmem_z hm))
          (fun ℓ' j ty' hm => hleaf_lift ℓ' (0 + j) ty' (by
            rw [SpNestedBorrowMutLeafAt]; refine ⟨k, hkv, hkt, ?_⟩
            simpa [hzero_pre] using hm) |> fun h => by simpa [Nat.zero_add] using h)
          $$ Hpin_k (hgk ▸ Hwire)
      | cons t₁ rest' =>
        simp only [hact, combineTupleBackTys, Option.some.injEq] at hgb; subst hgb
        have hl_ge : activeElems.length = (t₀ :: t₁ :: rest').length := by
          dsimp only [activeElems]; rw [← (hact_map ts).1]; exact congrArg List.length hact
        obtain ⟨e₀, e₁, es', he_eq⟩ : ∃ e₀ e₁ es', activeElems = e₀ :: e₁ :: es' := by
          cases activeElems with | nil => simp at hl_ge | cons a l1 => cases l1 with | nil => simp at hl_ge | cons b l2 => exact ⟨a, b, l2, rfl⟩
        let a_tup := cast (sc.ctx.carrier_tuple (t₀ :: t₁ :: rest')) a_slot
        let a_er := cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem (.tuple (t₀ :: t₁ :: rest'))).symm) a_slot
        let a_tup_er := cast (sc.ctx.carrier_tuple ((t₀ :: t₁ :: rest').map SymTy.eraseSlotTy)) a_er
        have heq_tup : HEq a_tup a_tup_er := (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
        have hup := sph_unpackRightProd_eraseSlotTy (t₀ :: t₁ :: rest') a_tup a_tup_er heq_tup
        let sv := unpackRightProd sc.ctx (t₀ :: t₁ :: rest') a_tup
        have hmap_sv : (unpackRightProd sc.ctx ((t₀ :: t₁ :: rest').map SymTy.eraseSlotTy) a_tup_er) =
            sv.map (fun ⟨τ, a⟩ => ⟨τ.eraseSlotTy, cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem τ).symm) a⟩) := by
          apply List.ext_getElem
          · rw [sc.ctx.unpackRightProd_length, List.length_map, List.length_map, sc.ctx.unpackRightProd_length]
          · intro i hi _; simp only [List.getElem_map]
            have hi' : i < (t₀ :: t₁ :: rest').length := by rw [sc.ctx.unpackRightProd_length, List.length_map] at hi; exact hi
            have hu := hup.2.2 i hi'; exact Sigma.ext hu.2.1 ((cast_heq _ _).trans hu.2.2.symm)
        rw [spCarrierArrayLensMatch] at hal; dsimp only at hal
        have htk_eq : takeSlotArgForTuple? sc.ctx r ts (.tuple (t₀ :: t₁ :: rest')) a_slot = some sv := by
          dsimp only [takeSlotArgForTuple?, takeSlotArgForActiveTys?]; rw [hact]; rfl
        rw [htk_eq] at hal
        let ap := (vs.zip ts).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome)
        have hap_snd : ap.map Prod.snd = e₀ :: e₁ :: es' := by
          rw [← he_eq]; clear hgb hact hal; dsimp only [ap, activeElems]; induction vs generalizing ts with
          | nil => cases ts <;> rfl | cons x xs ihx => cases ts with | nil => simp at hlen | cons y ys =>
            simp only [List.zip_cons_cons, List.filter_cons, List.map_cons]; cases (y.giveBackSlotTy? [r]).isSome <;> simp [ihx (Nat.succ.inj hlen)]
        have hl_ap_sv : ap.length = sv.length := by rw [← List.length_map (f := Prod.snd), hap_snd, ← he_eq, hl_ge, sc.ctx.unpackRightProd_length]
        have hagree_el : ∀ (k_pos : Nat) (hk : k_pos < ap.length),
            let vᵢ := ap[k_pos].1; let tᵢ := ap[k_pos].2; let svᵢ := sv[k_pos]'(by omega)
            tᵢ.giveBackSlotTy? [r] = some svᵢ.1 →
            spCarrierArrayLensMatch sc.ctx r tᵢ svᵢ.1 svᵢ.2 →
            (vᵢ, tᵢ) ∈ vs.zip ts →
            spAgreeOnRegionKeys r vᵢ tᵢ
              (splitPendingRelayAtSlot sc.ctx r fuel_relay vᵢ tᵢ svᵢ.1 svᵢ.2 (SlotValMap.empty sc.ctx)) m_post := by
          intro k_pos hk vᵢ tᵢ svᵢ hgbᵢ halᵢ hm_z
          have hk_z : k_pos < (ap.zip sv).length := by simp [hk, hl_ap_sv]
          have hsp_z : ap.zip sv = (ap.zip sv).take k_pos ++ (ap[k_pos], sv[k_pos]'(by omega)) :: (ap.zip sv).drop (k_pos + 1) := by
            have h1 := (List.take_append_drop k_pos (ap.zip sv)).symm
            rw [List.drop_eq_getElem_cons hk_z] at h1
            have hg := List.getElem_zip hk_z; rw [← hg] at h1; exact h1
          have hfilt_pos : ∀ {α : Type _} (l : List α) (p : α → Bool) (i₁ i₂ : Nat)
              (h1 : i₁ < (l.filter p).length) (h2 : i₂ < (l.filter p).length), i₁ ≠ i₂ →
              ∃ j₁ j₂ (hj1 : j₁ < l.length) (hj2 : j₂ < l.length),
                j₁ ≠ j₂ ∧ (l.filter p)[i₁] = l[j₁] ∧ (l.filter p)[i₂] = l[j₂] := by
            intro α l p; induction l with
            | nil => intro i₁ _ h1; simp at h1
            | cons x xs ihl =>
              intro i₁ i₂ h1 h2 hne
              simp only [List.filter_cons] at h1 h2 ⊢; split at h1 <;> simp only [List.filter_cons] at *
              · split
                · rename_i hp; simp only [hp, ↓reduceIte] at h1 h2
                  cases i₁ with
                  | zero => cases i₂ with
                    | zero => exact absurd rfl hne
                    | succ i₂' =>
                      obtain ⟨j₁, j₂, hj1, hj2, _, he1, he2⟩ := ihl 0 i₂' (Nat.zero_lt_succ _) (Nat.lt_of_succ_lt_succ h2) (by omega)
                      exact ⟨0, j₂ + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj2, by omega, rfl, he2⟩
                  | succ i₁' => cases i₂ with
                    | zero =>
                      obtain ⟨j₁, j₂, hj1, hj2, _, he1, he2⟩ := ihl i₁' 0 (Nat.lt_of_succ_lt_succ h1) (Nat.zero_lt_succ _) (by omega)
                      exact ⟨j₁ + 1, 0, Nat.succ_lt_succ hj1, Nat.zero_lt_succ _, by omega, he1, rfl⟩
                    | succ i₂' =>
                      obtain ⟨j₁, j₂, hj1, hj2, hne', he1, he2⟩ := ihl i₁' i₂' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) (fun h => hne (congrArg Nat.succ h))
                      exact ⟨j₁ + 1, j₂ + 1, Nat.succ_lt_succ hj1, Nat.succ_lt_succ hj2, fun h => hne' (Nat.succ.inj h), he1, he2⟩
                · contradiction
              · rename_i hp; simp only [hp, Bool.false_eq_true, ↓reduceIte] at h1 h2
                obtain ⟨j₁, j₂, hj1, hj2, hne', he1, he2⟩ := ihl i₁ i₂ h1 h2 hne
                exact ⟨j₁ + 1, j₂ + 1, Nat.succ_lt_succ hj1, Nat.succ_lt_succ hj2, fun h => hne' (Nat.succ.inj h), he1, he2⟩
          have hdisj_other : ∀ q ∈ (ap.zip sv).take k_pos ++ (ap.zip sv).drop (k_pos + 1),
              (q.1.1, q.1.2) ∈ vs.zip ts ∧ (q.1.2.giveBackSlotTy? [r]).isSome = true ∧
              (∀ ℓ' ty' ty₀, (ℓ', ty₀) ∈ spPipeBorrowMutsAt r vᵢ tᵢ → (ℓ', ty') ∉ spPipeBorrowMutsAt r q.1.1 q.1.2) ∧
              (∀ σ' τ_s τ₀, (σ', τ₀) ∈ spPipeProjSymsAt r vᵢ tᵢ → (σ', τ_s) ∉ spPipeProjSymsAt r q.1.1 q.1.2) := by
            intro q hq
            have hidx_ne : ∃ j_pos (hj : j_pos < (ap.zip sv).length), j_pos ≠ k_pos ∧ q = (ap.zip sv)[j_pos]'hj := by
              rcases List.mem_append.mp hq with h1 | h2
              · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h1; simp only [List.length_take] at hj
                exact ⟨j, by omega, by omega, by simp⟩
              · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h2; simp only [List.length_drop] at hj
                exact ⟨k_pos + 1 + j, by omega, by omega, by simp⟩
            obtain ⟨j_pos, hj_z, hne_jk, rfl⟩ := hidx_ne
            have hj_ap : j_pos < ap.length := by simp at hj_z; omega
            have hgm := List.mem_filter.mp (List.getElem_mem hj_ap)
            have hg_z := List.getElem_zip hj_z
            obtain ⟨j₁, j₂, hj1, hj2, hne12, he1, he2⟩ := hfilt_pos (vs.zip ts) (fun p => (p.2.giveBackSlotTy? [r]).isSome) j_pos k_pos hj_ap hk hne_jk
            have hj1' : j₁ < vs.length := by simp only [List.length_zip] at hj1; omega
            have hj2' : j₂ < vs.length := by simp only [List.length_zip] at hj2; omega
            have hgv1 : (vs.zip ts)[j₁].1 = vs[j₁] := (List.getElem_zip hj1).1
            have hgv2 : (vs.zip ts)[j₂].1 = vs[j₂] := (List.getElem_zip hj2).1
            refine ⟨hg_z.1 ▸ hgm.1, hg_z.1 ▸ hgm.2, fun ℓ' ty' ty₀ hm₀ hmq => ?_, fun σ' τ_s τ₀ hm₀ hmq => ?_⟩
            · have hm1 := sph_spPipeBorrowMutsAt_mem_mutBorrowsInVal hm₀
              have hm2 := sph_spPipeBorrowMutsAt_mem_mutBorrowsInVal hmq
              rw [mutBorrowsInVal, collectInVal_tuple] at hnd_m
              have hp1 : ((ap.zip sv)[j_pos]).1.1 = vs[j₁] := by rw [hg_z.1, ← hgv1, he1]
              have hp2 : vᵢ = vs[j₂] := by dsimp only [vᵢ]; rw [← hgv2, he2]
              exact sph_nodup_flatMap_disj mutBorrowsInVal hj1' hj2' hne12 hnd_m ℓ' (hp1 ▸ hm2) (hp2 ▸ hm1)
            · have hm1 := sph_spPipeProjSymsAt_mem_symBsInVal hm₀
              have hm2 := sph_spPipeProjSymsAt_mem_symBsInVal hmq
              rw [symBsInVal, collectInVal_tuple] at hnd_s
              have hp1 : ((ap.zip sv)[j_pos]).1.1 = vs[j₁] := by rw [hg_z.1, ← hgv1, he1]
              have hp2 : vᵢ = vs[j₂] := by dsimp only [vᵢ]; rw [← hgv2, he2]
              exact sph_nodup_flatMap_disj symBsInVal hj1' hj2' hne12 hnd_s σ' (hp1 ▸ hm2) (hp2 ▸ hm1)
          have hpost_sub := fun q hq => hdisj_other q (List.mem_append_right _ hq)
          refine ⟨fun ℓ' ty' hm => ?_, fun σ' τ_s hm => ?_⟩
          · have hmem_top : (ℓ', ty') ∈ spPipeBorrowMutsAt r (.tuple vs) (.tuple ts) := by
              rw [spPipeBorrowMutsAt, List.mem_flatMap]; exact ⟨(vᵢ, tᵢ), hm_z, hm⟩
            have h1 := hagree.1 ℓ' ty' hmem_top
            cases hfr_c : fuel_relay with | zero => omega | succ fr' =>
              rw [← h1]
              have htup_eq : splitPendingRelayAtSlot sc.ctx r (fr' + 1) (.tuple vs) (.tuple ts) slotTy a_slot (SlotValMap.empty sc.ctx) =
                  ((ap.zip sv).foldl (fun mAcc ((u, t), ⟨sTy, a_u⟩) => splitPendingRelayAtSlot sc.ctx r fr' u t sTy a_u mAcc)
                    (SlotValMap.empty sc.ctx)) := by
                dsimp only [splitPendingRelayAtSlot, takeSlotArgForTuple?, takeSlotArgForActiveTys?]; rw [hact]; rfl
              rw [htup_eq, hsp_z, List.foldl_append, List.foldl_cons]
              rw [sph_spAgreeOnRegionKeys_list_pres_other hr_ne fr' ((ap.zip sv).drop (k_pos + 1)) _ (.loan ℓ')
                (fun q hq ℓ₀ ty₀ hk_eq => by injection hk_eq with rfl; exact (hpost_sub q hq).2.2.1 ℓ' ty₀ ty' hm)
                (fun _ _ _ _ h => by cases h) (fun q hq => (hpost_sub q hq).2.1)]
              have hf_i : symValFuelSize vᵢ + symTyFuelSize tᵢ < fr' + 1 := by
                have := sph_symValFuel_mono.2.2.1 vs vᵢ rfl (List.of_mem_zip hm_z).1
                have := sph_symTyFuel_mono.2.2.1 ts tᵢ (List.of_mem_zip hm_z).2; omega
              rw [sph_splitPendingRelayAtSlot_indep_acc_on_mem sc.ctx hr_ne fr' vᵢ tᵢ svᵢ.1 svᵢ.2 _ (SlotValMap.empty sc.ctx) (.loan ℓ')
                hf_i ⟨R, hok_p _ hm_z⟩ (hnbs_p _ hm_z) hgbᵢ halᵢ (Or.inl ⟨ℓ', ty', rfl, hm⟩)]
              rw [sph_splitPendingRelayAtSlot_fuel_indep sc.ctx r (fr' + 1) fr' vᵢ tᵢ svᵢ.1 svᵢ.2 _ (by omega) (by omega)]
          · have hmem_top : (σ', τ_s) ∈ spPipeProjSymsAt r (.tuple vs) (.tuple ts) := by
              rw [spPipeProjSymsAt, List.mem_flatMap]; exact ⟨(vᵢ, tᵢ), hm_z, hm⟩
            have h1 := hagree.2 σ' τ_s hmem_top
            cases hfr_c : fuel_relay with | zero => omega | succ fr' =>
              rw [← h1]
              have htup_eq : splitPendingRelayAtSlot sc.ctx r (fr' + 1) (.tuple vs) (.tuple ts) slotTy a_slot (SlotValMap.empty sc.ctx) =
                  ((ap.zip sv).foldl (fun mAcc ((u, t), ⟨sTy, a_u⟩) => splitPendingRelayAtSlot sc.ctx r fr' u t sTy a_u mAcc)
                    (SlotValMap.empty sc.ctx)) := by
                dsimp only [splitPendingRelayAtSlot, takeSlotArgForTuple?, takeSlotArgForActiveTys?]; rw [hact]; rfl
              rw [htup_eq, hsp_z, List.foldl_append, List.foldl_cons]
              rw [sph_spAgreeOnRegionKeys_list_pres_other hr_ne fr' ((ap.zip sv).drop (k_pos + 1)) _ (.proj σ' r)
                (fun _ _ _ _ h => by cases h)
                (fun q hq σ₀ r₀ hk_eq => by
                  injection hk_eq with rfl rfl; exact Or.inr fun τ₀ hmq => (hpost_sub q hq).2.2.2 σ' τ₀ τ_s hm hmq)
                (fun q hq => (hpost_sub q hq).2.1)]
              have hf_i : symValFuelSize vᵢ + symTyFuelSize tᵢ < fr' + 1 := by
                have := sph_symValFuel_mono.2.2.1 vs vᵢ rfl (List.of_mem_zip hm_z).1
                have := sph_symTyFuel_mono.2.2.1 ts tᵢ (List.of_mem_zip hm_z).2; omega
              rw [sph_splitPendingRelayAtSlot_indep_acc_on_mem sc.ctx hr_ne fr' vᵢ tᵢ svᵢ.1 svᵢ.2 _ (SlotValMap.empty sc.ctx) (.proj σ' r)
                hf_i ⟨R, hok_p _ hm_z⟩ (hnbs_p _ hm_z) hgbᵢ halᵢ (Or.inr ⟨σ', τ_s, rfl, hm⟩)]
              rw [sph_splitPendingRelayAtSlot_fuel_indep sc.ctx r (fr' + 1) fr' vᵢ tᵢ svᵢ.1 svᵢ.2 _ (by omega) (by omega)]
        have htup_walk : ∀ (k_off k_ap idx_w' idx_m' : Nat) (ni' : RegionVar → Nat)
            (us : List SymVal) (ws : List SymTy) (sv_r : List (Σ τ, sc.ctx.carrier τ)) (pins' : List MrPlace),
            k_off + us.length = vs.length → us.length = ws.length →
            k_ap + sv_r.length = sv.length →
            (∀ j (hj : j < us.length), us[j] = vs[k_off + j]'(by omega) ∧ ws[j] = ts[k_off + j]'(by rw [← hlen]; omega)) →
            ((us.zip ws).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome)).length = sv_r.length →
            (∀ j (hj : j < sv_r.length), sv_r[j] = sv[k_ap + j]'(by omega) ∧
              ((us.zip ws).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome))[j]'(by omega) = ap[k_ap + j]'(by omega)) →
            ni' r = idx_w' →
            pins' = (srWit.placePin k_orig).drop idx_w' →
            (srWit.placePin k_orig = [] ∨ idx_m' = idx_w') →
            (∀ σ τ_s, (∃ p ∈ us.zip ws, SpNestedSymBAt σ τ_s p.1 p.2) → SpNestedSymBAt σ τ_s v_inner ty_in) →
            (∀ σ τ_s, (∃ p ∈ us.zip ws, SpNestedSymBAt σ τ_s p.1 p.2) → τ_s.hasBorrows = true → spTyHasNoBorrowAdtOrSlice τ_s = true) →
            (∀ ℓ_in ty', (∃ p ∈ us.zip ws, SpNestedBorrowMutAt ℓ_in ty' p.1 p.2) → SpNestedBorrowMutAt ℓ_in ty' v_inner ty_in) →
            (∀ ℓ_in j ty', (∃ k_p (hku : k_p < us.length) (hkw : k_p < ws.length),
                let preM := (((us.take k_p).attach.zip (ws.take k_p)).map fun p => spNestedMutCount r p.1.1 p.2).sum
                preM ≤ j ∧ SpNestedBorrowMutLeafAt ℓ_in r (j - preM) ty' us[k_p] ws[k_p]) →
              SpNestedBorrowMutLeafAt ℓ_in r (idx_m' + j) ty' v_inner ty_in) →
            (NestedInnerWireAgreedPinsList sc.env.krate wit.L env_exec.innerOrigin wit.placePin γMap ℓ ni' us ws).1 -∗
            (OwnWireOrigAtTuple sc.env sc.ctx sc.bridge srWit.opaqueSpec γt (srWit.shrPoolOf k_orig)
              (srWit.subTicketOf k_orig) (srWit.ticketOf k_orig) (srWit.wireOuterLoanOf k_orig) r
              fw' idx_w' (ws.filter (fun e => (e.giveBackSlotTy? [r]).isSome))
              (sv_r.map fun ⟨τ, a⟩ => ⟨τ.eraseSlotTy, cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem τ).symm) a⟩) pins').1 -∗
              ([∗list] p ∈ ((us.zip ws).flatMap fun p => spPipeBorrowMutsAt r p.1 p.2),
                SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan p.1) p.2 m_post) ∗
              ([∗list] q ∈ ((us.zip ws).flatMap fun p => spPipeProjSymsAt r p.1 p.2),
                match q.2.giveBackSlotTy? [r] with
                | some τ_s => SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.proj q.1 r) τ_s m_post
                | none => iprop(emp)) := by
          intro k_off k_ap idx_w' idx_m' ni' us; induction us generalizing k_off k_ap idx_w' idx_m' ni' with
          | nil =>
            intro ws sv_r pins' _ hl _ _ hl_f _ _ _ _ _ _ _ _
            cases ws with | cons _ _ => simp at hl | nil =>
              simp only [List.zip_nil_right, List.flatMap_nil]
              iintro _ _; isplitr <;> itrivial
          | cons u us ihu =>
            intro ws sv_r pins' hsum hl hsum_sv hget_uw hl_f hget_sv hni' hpins' hrel' hsb_u hcl_u hmut_u hleaf_u
            cases ws with | nil => simp at hl | cons w ws =>
              have hgw0 := hget_uw 0 (Nat.zero_lt_succ _)
              have hku_off : k_off < vs.length := by simp at hsum; omega
              have hkw_off : k_off < ts.length := hlen ▸ hku_off
              have hu_m : u ∈ vs := hgw0.1 ▸ List.getElem_mem hku_off
              have hw_m : w ∈ ts := hgw0.2 ▸ List.getElem_mem hkw_off
              have hm_uw : (u, w) ∈ vs.zip ts := by rw [List.mem_iff_getElem]; exact ⟨k_off, by simp [hku_off, hkw_off], by rw [List.getElem_zip]; exact Prod.ext hgw0.1.symm hgw0.2.symm⟩
              have hok_hd := hok_p _ hm_uw; have hnd_hd := hnd_v _ hu_m; have hner_hd := hner_p _ hm_uw
              have hnbs_hd := hnbs_p _ hm_uw; have hno_hd := hnoOv_p _ hm_uw; have hcl_hw := hclean_el w hw_m
              have hleaf_hd : ∀ ℓ_in j ty', SpNestedBorrowMutLeafAt ℓ_in r j ty' u w → SpNestedBorrowMutLeafAt ℓ_in r (idx_m' + j) ty' v_inner ty_in :=
                fun ℓ_in j ty' hm => hleaf_u ℓ_in j ty' ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, by simp, by simpa using hm⟩
              have hni_next := sph_nestedInnerWireAgreedPinsStep_nextIdx_eq sc.env.krate wit.L env_exec.innerOrigin wit.placePin γMap ℓ r hr_ne
                u w ni' ⟨R, hok_hd⟩ hner_hd hnbs_hd hno_hd (fun σ τ_s hm => hcl_u σ τ_s ⟨_, .head _, hm⟩)
              rw [NestedInnerWireAgreedPinsList.eq_def]; dsimp only
              simp only [List.zip_cons_cons, List.flatMap_cons]
              iintro ⟨Hpin_hd, Hpin_tl⟩ Hwire_l
              cases hw_gb : w.giveBackSlotTy? [r] with
              | none =>
                have hnil_hd := sph_spPipeLists_nil_of_giveBack_none ⟨R, hok_hd⟩ hw_gb
                have hzero_c := sph_spWireOrigLeafCount_zero_of_giveBack_none hr_ne hcl_hw hw_gb
                have hzero_m := sph_nestedMutCount_zero_of_giveBack_none ⟨R, hok_hd⟩ hner_hd hw_gb
                rw [hnil_hd.1, hnil_hd.2, List.nil_append, List.nil_append]
                simp only [List.filter_cons, hw_gb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hl_f hget_sv Hwire_l ⊢
                exact ihu ws sv_r pins' (k_off + 1) k_ap idx_w' idx_m' _ (by simp at hsum; omega) (Nat.succ.inj hl) hsum_sv
                  (fun j hj => by have := hget_uw (j + 1) (Nat.succ_lt_succ hj); rw [show k_off + (j + 1) = k_off + 1 + j by omega] at this; exact this)
                  hl_f hget_sv (by rw [hni_next, hzero_c, Nat.add_zero, hni']) hpins' hrel'
                  (fun σ τ_s ⟨p, hp, hm⟩ => hsb_u σ τ_s ⟨p, .tail _ hp, hm⟩)
                  (fun σ τ_s ⟨p, hp, hm⟩ => hcl_u σ τ_s ⟨p, .tail _ hp, hm⟩)
                  (fun ℓ' ty' ⟨p, hp, hm⟩ => hmut_u ℓ' ty' ⟨p, .tail _ hp, hm⟩)
                  (fun ℓ' j ty' ⟨k_p, hk1, hk2, hpre, hm⟩ => by
                    have hpre_full : (((List.take (k_p + 1) (u :: us)).attach.zip (List.take (k_p + 1) (w :: ws))).map fun p => spNestedMutCount r p.1.1 p.2).sum =
                        0 + (((us.take k_p).attach.zip (ws.take k_p)).map fun p => spNestedMutCount r p.1.1 p.2).sum := by
                      simp only [List.take_succ_cons, List.attach_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, List.zip_map_left, List.map_map]; rw [← hzero_m]; rfl
                    exact hleaf_u ℓ' j ty' ⟨k_p + 1, Nat.succ_lt_succ hk1, Nat.succ_lt_succ hk2, by rw [hpre_full, Nat.zero_add]; exact hpre, by
                      rw [hpre_full, Nat.zero_add]; exact hm⟩) $$ Hpin_tl Hwire_l
              | some sw_hd =>
                simp only [List.filter_cons, hw_gb, Option.isSome_some, ↓reduceIte] at hl_f hget_sv Hwire_l
                cases sv_r with | nil => simp at hl_f | cons ⟨τ₀, a₀⟩ sv_r =>
                  have hsv0 := hget_sv 0 (by simp); simp only [List.getElem_cons_zero] at hsv0
                  have hk_ap : k_ap < ap.length := by have := hl_ap_sv ▸ (by omega : k_ap + (sv_r.length + 1) = sv.length); omega
                  have hap0 : ap[k_ap] = (u, w) := hsv0.2.symm
                  have hfst0 : sv[k_ap].1 = sw_hd := by
                    have hkt : k_ap < (t₀ :: t₁ :: rest').length := by omega
                    have hf := sc.ctx.unpackRightProd_fst_eq_getElem (t₀ :: t₁ :: rest') a_tup k_ap hkt
                    have hgb_k := (hact_map ts).2 k_ap (by simp [activeTys, hact]; exact hkt)
                    have ht_k : (ts.filterMap (·.giveBackSlotTy? [r]))[k_ap] = (t₀ :: t₁ :: rest')[k_ap] := by simp [activeTys, hact]
                    have hap_get : (activeElems[k_ap]'(by omega)) = w := by
                      have := congrArg (fun l => l[k_ap]?) hap_snd; rw [List.getElem?_map, List.getElem?_eq_getElem hk_ap, hap0] at this
                      have h2 := congrArg (·.bind (fun l => some l)) (List.getElem?_eq_getElem (by omega : k_ap < activeElems.length))
                      clear * - hap_snd he_eq hk_ap hl_ge hl_ap_sv; dsimp only [ap, activeElems] at *; induction vs generalizing ts k_ap with
                      | nil => cases ts <;> simp at hk_ap | cons x xs ihx => cases ts with | nil => simp at hk_ap | cons y ys =>
                        simp only [List.zip_cons_cons, List.filter_cons] at hk_ap hap0 ⊢
                        cases hg_y : (y.giveBackSlotTy? [r]).isSome with
                        | false => simp only [hg_y] at hk_ap hap0 ⊢; exact ihx ys (Nat.succ.inj hlen) k_ap hk_ap hap0
                        | true => simp only [hg_y] at hk_ap hap0 ⊢; cases k_ap with | zero => simp only [List.getElem_cons_zero] at hap0 ⊢; exact congrArg Prod.snd hap0 | succ k' => exact ihx ys (Nat.succ.inj hlen) k' (by simp at hk_ap; omega) hap0
                    rw [← hap_get, hgb_k] at ht_k; rw [hw_gb] at ht_k; injection ht_k with ht_k'; rw [hf, ht_k']
                  have hτ0 : τ₀ = sw_hd := by rw [← hfst0, ← hsv0.1]
                  subst hτ0
                  have hap_el_mem : (activeElems[k_ap]'(by omega), sv[k_ap]'(by omega)) ∈ activeElems.zip sv := by
                    have hg := List.getElem_zip (l₁ := activeElems) (l₂ := sv) (by simp [hl_ge, sc.ctx.unpackRightProd_length]; omega); rw [← hg]; exact List.getElem_mem _
                  have hap_get' : activeElems[k_ap]'(by omega) = w := by
                    clear * - hap0 hl_ge he_eq hk_ap hlen; dsimp only [ap, activeElems] at *; induction vs generalizing ts k_ap with
                    | nil => cases ts <;> simp at hk_ap | cons x xs ihx => cases ts with | nil => simp at hk_ap | cons y ys =>
                      simp only [List.zip_cons_cons, List.filter_cons] at hk_ap hap0 ⊢
                      cases hg_y : (y.giveBackSlotTy? [r]).isSome with
                      | false => simp only [hg_y] at hk_ap hap0 ⊢; exact ihx ys (Nat.succ.inj hlen) k_ap hk_ap hap0
                      | true => simp only [hg_y] at hk_ap hap0 ⊢; cases k_ap with | zero => simp only [List.getElem_cons_zero] at hap0 ⊢; exact congrArg Prod.snd hap0 | succ k' => exact ihx ys (Nat.succ.inj hlen) k' (by simp at hk_ap; omega) hap0
                  have hal0 : spCarrierArrayLensMatch sc.ctx r w τ₀ a₀ := by
                    have hal_k := hal.2 _ hap_el_mem; rw [hap_get', hsv0.1] at hal_k; exact hal_k
                  have hagree0 : spAgreeOnRegionKeys r u w (splitPendingRelayAtSlot sc.ctx r fuel_relay u w τ₀ a₀ (SlotValMap.empty sc.ctx)) m_post := by
                    have h := hagree_el k_ap hk_ap (by rw [hap0, hw_gb, hsv0.1]) (by rw [hap0, hsv0.1]; exact hal0) (by rw [hap0]; exact hm_uw)
                    rw [hap0, hsv0.1] at h; exact h
                  have hbt_w : w.hasBorrows = true := by
                    cases h0 : w.hasBorrows with | true => rfl | false =>
                      exfalso; rw [sp_giveBackSlotTy?_none_of_hasBorrows_false [r] h0] at hw_gb; cases hw_gb
                  have hcl_w : spTyHasNoBorrowAdtOrSlice w = true := by simpa [hbt_w] using hcl_hw
                  have hfw_w : symTyFuelSize w ≤ fw' := by have := sph_symTyFuel_mono.2.2.1 ts w hw_m; omega
                  have h32_w : symTyFuelSize w ≤ 32 := by have := sph_symTyFuel_mono.2.2.1 ts w hw_m; omega
                  have hfr_w : symValFuelSize u + symTyFuelSize w < fuel_relay := by
                    have := sph_symValFuel_mono.2.2.1 vs u rfl hu_m; have := sph_symTyFuel_mono.2.2.1 ts w hw_m; omega
                  rw [OwnWireOrigAtTuple.eq_def] at Hwire_l; dsimp only at Hwire_l
                  icases Hwire_l with ⟨Hwire_hd, Hwire_tl⟩
                  have hstep_idx := sph_wireOrigAt_step_idx_pins srWit.opaqueSpec γt (srWit.shrPoolOf k_orig)
                    (srWit.subTicketOf k_orig) (srWit.ticketOf k_orig) (srWit.wireOuterLoanOf k_orig) r hr_ne
                    fw' idx_w' w pins' τ₀ a₀ hfw_w hcl_w hw_gb hal0
                  have hrel_next : srWit.placePin k_orig = [] ∨ idx_m' + spNestedMutCount r u w = idx_w' + spWireOrigLeafCount r w := by
                    rcases hrel' with h0 | heq; exact Or.inl h0
                    by_cases hnil : srWit.placePin k_orig = []
                    · exact Or.inl hnil
                    · right; rw [heq]; congr 1
                      exact sph_nestedMutCount_eq_wireLeafCount_of_noSymB_r hr_ne ⟨R, hok_hd⟩ hner_hd hnbs_hd hno_hd fun σ τ_s hm => by
                        by_contra hc
                        exact hnil (hwire_coh.1 σ τ_s (hsb_u σ τ_s ⟨_, .head _, hm⟩) (Bool.eq_true_of_not_eq_false hc)).2.2.2.2.2.2
                  ihave Hhd_res := ih fw' fuel_relay idx_w' idx_m' ni' w pins' τ₀ a₀ m_post hfw_w h32_w hfr_w hcl_w
                    ⟨R, hok_hd⟩ hnd_hd.1 hnd_hd.2 hner_hd hnbs_hd hno_hd hw_gb hal0 hni' hpins' hrel' hagree0
                    (fun σ τ_s hm => hsb_u σ τ_s ⟨_, .head _, hm⟩) (fun σ τ_s hm => hcl_u σ τ_s ⟨_, .head _, hm⟩)
                    (fun ℓ' ty' hm => hmut_u ℓ' ty' ⟨_, .head _, hm⟩) hleaf_hd $$ Hpin_hd Hwire_hd
                  rw [hstep_idx] at Hwire_tl; dsimp only at Hwire_tl
                  ihave Htl_res := ihu ws sv_r (pins'.drop (spWireOrigLeafCount r w)) (k_off + 1) (k_ap + 1)
                    (idx_w' + spWireOrigLeafCount r w) (idx_m' + spNestedMutCount r u w) _
                    (by simp at hsum; omega) (Nat.succ.inj hl) (by simp at hsum_sv; omega)
                    (fun j hj => by have := hget_uw (j + 1) (Nat.succ_lt_succ hj); rw [show k_off + (j + 1) = k_off + 1 + j by omega] at this; exact this)
                    (by simp at hl_f; exact hl_f)
                    (fun j hj => by have := hget_sv (j + 1) (Nat.succ_lt_succ hj); rw [show k_ap + (j + 1) = k_ap + 1 + j by omega] at this; exact this)
                    (by rw [hni_next, hni']) (by rw [hpins', List.drop_drop, Nat.add_comm]) hrel_next
                    (fun σ τ_s ⟨p, hp, hm⟩ => hsb_u σ τ_s ⟨p, .tail _ hp, hm⟩)
                    (fun σ τ_s ⟨p, hp, hm⟩ => hcl_u σ τ_s ⟨p, .tail _ hp, hm⟩)
                    (fun ℓ' ty' ⟨p, hp, hm⟩ => hmut_u ℓ' ty' ⟨p, .tail _ hp, hm⟩)
                    (fun ℓ' j ty' ⟨k_p, hk1, hk2, hpre, hm⟩ => by
                      have hpre_full : (((List.take (k_p + 1) (u :: us)).attach.zip (List.take (k_p + 1) (w :: ws))).map fun p => spNestedMutCount r p.1.1 p.2).sum =
                          spNestedMutCount r u w + (((us.take k_p).attach.zip (ws.take k_p)).map fun p => spNestedMutCount r p.1.1 p.2).sum := by
                        simp only [List.take_succ_cons, List.attach_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, List.zip_map_left, List.map_map]; rfl
                      have := hleaf_u ℓ' (spNestedMutCount r u w + j) ty' ⟨k_p + 1, Nat.succ_lt_succ hk1, Nat.succ_lt_succ hk2,
                        by rw [hpre_full]; omega, by rw [hpre_full, show spNestedMutCount r u w + j - (spNestedMutCount r u w + (((us.take k_p).attach.zip (ws.take k_p)).map fun p => spNestedMutCount r p.1.1 p.2).sum) = j - (((us.take k_p).attach.zip (ws.take k_p)).map fun p => spNestedMutCount r p.1.1 p.2).sum by omega]; exact hm⟩
                      rwa [Nat.add_assoc]) $$ Hpin_tl Hwire_tl
                  icases Hhd_res with ⟨Hhd_b, Hhd_p⟩; icases Htl_res with ⟨Htl_b, Htl_p⟩
                  isplitl [Hhd_b Htl_b]
                  · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2; iframe Hhd_b Htl_b
                  · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2; iframe Hhd_p Htl_p
        iintro Hpin Hwire
        rw [NestedInnerWireAgreedPinsStep.eq_def] at Hpin; rw [OwnWireOrigAtStep.eq_def] at Hwire; dsimp only at Hwire
        rw [he_eq] at Hwire; dsimp only [SymTy.eraseSlotTy, map_attach_eq_core] at Hwire
        have hlen_er : ((t₀ :: t₁ :: rest').map SymTy.eraseSlotTy).length = (e₀ :: e₁ :: es').length := by
          rw [List.length_map, ← he_eq]; exact hl_ge.symm
        simp only [hlen_er, ↓reduceDIte, ← he_eq] at Hwire
        rw [hmap_sv] at Hwire
        exact htup_walk 0 0 idx_w idx_m ni vs ts sv pins (by omega) hlen (by omega)
          (fun j hj => by simp) hl_ap_sv
          (fun j hj => ⟨rfl, by
            have := congrArg (fun l => l[j]?) (show (vs.zip ts).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome) = ap from rfl)
            rfl⟩)
          hni hpins hrel_idx hsb_lift hsb_cl hmut_lift hleaf_lift $$ Hpin Hwire
  | array et es ih =>
    intro ty_orig pins slotTy a_slot m_post hfw h32 hfr hclean ⟨R, hok⟩ hnd_m hnd_s hner hnbs hnoOv hgb hal hni hpins hrel_idx hagree hsb_lift hsb_cl hmut_lift hleaf_lift
    obtain ⟨el, len, rfl, hlen⟩ := (sp_sc_argOK_container_shape ⟨R, hok⟩).2.2.1 et es rfl
    have hfw_pos : ∃ fw', fuel_wire = fw' + 1 := by
      have := sph_symTyFuelSize_pos (.array el len); obtain ⟨fw', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega); exact ⟨fw', rfl⟩
    obtain ⟨fw', rfl⟩ := hfw_pos
    rw [SymTy.giveBackSlotTy?] at hgb; simp only [Option.map_eq_some_iff] at hgb
    rcases hgb with ⟨t_s, hgb_el, rfl⟩
    rw [spCarrierArrayLensMatch] at hal; dsimp only at hal
    rcases hal with ⟨_, hlen_xs, hal_xs⟩
    let xs := cast (sc.ctx.carrier_array t_s len) a_slot
    let xs_er := cast (sc.ctx.carrier_array t_s.eraseSlotTy len)
      (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem (.array t_s len)).symm) a_slot)
    have heq_xs : HEq (xs.map (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm))) xs_er := by
      have hca := sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm; cases hca
      exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
    have hlen_er : xs.length = xs_er.length := by
      rw [← List.length_map (f := cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm))]
      exact congrArg List.length (eq_of_heq heq_xs)
    have hbt_el : el.hasBorrows = true := by
      cases h0 : el.hasBorrows with | true => rfl | false =>
        exfalso; rw [sp_giveBackSlotTy?_none_of_hasBorrows_false [r] h0] at hgb_el; cases hgb_el
    have hcl_el : spTyHasNoBorrowAdtOrSlice el = true := by rw [spTyHasNoBorrowAdtOrSlice] at hclean; simpa [hbt_el] using hclean
    have hok_e : ∀ e ∈ es, splitPendingArgOK R e el = true ∨ splitPendingArgOKDag R e el = true := fun e he => by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))
    have hnd_e : ∀ e ∈ es, (mutBorrowsInVal e).Nodup ∧ (symBsInVal e).Nodup := fun e he => by
      obtain ⟨a, b, rfl⟩ := List.append_of_mem he
      rw [mutBorrowsInVal, collectInVal_array, List.flatMap_append, List.flatMap_cons] at hnd_m
      rw [symBsInVal, collectInVal_array, List.flatMap_append, List.flatMap_cons] at hnd_s
      exact ⟨(List.nodup_append.mp (List.nodup_append.mp hnd_m).2).1, (List.nodup_append.mp (List.nodup_append.mp hnd_s).2).1⟩
    have hnoOv_e : ∀ e ∈ es, splitPendingTargetNoOverlap [r] e el = true := fun e he => by
      simp only [splitPendingTargetNoOverlap, List.all_eq_true] at hnoOv; exact hnoOv ⟨e, he⟩ (List.mem_attach _ _)
    have hagree_el : ∀ (k_pos : Nat) (hke : k_pos < es.length) (hkx : k_pos < xs.length),
        spAgreeOnRegionKeys r es[k_pos] el
          (splitPendingRelayAtSlot sc.ctx r fuel_relay es[k_pos] el t_s xs[k_pos] (SlotValMap.empty sc.ctx)) m_post := by
      intro k_pos hke hkx
      have hk_z : k_pos < (es.zip xs).length := by simp [hke, hkx]
      have hsp_z : es.zip xs = (es.zip xs).take k_pos ++ (es[k_pos], xs[k_pos]) :: (es.zip xs).drop (k_pos + 1) := by
        have h1 := (List.take_append_drop k_pos (es.zip xs)).symm
        rw [List.drop_eq_getElem_cons hk_z] at h1
        have hg := List.getElem_zip hk_z; rw [← hg] at h1; exact h1
      have hdisj_post : ∀ q ∈ (es.zip xs).drop (k_pos + 1),
          (∀ ℓ' ty' ty₀, (ℓ', ty₀) ∈ spPipeBorrowMutsAt r es[k_pos] el → (ℓ', ty') ∉ spPipeBorrowMutsAt r q.1 el) ∧
          (∀ σ' τ_s τ₀, (σ', τ₀) ∈ spPipeProjSymsAt r es[k_pos] el → (σ', τ_s) ∉ spPipeProjSymsAt r q.1 el) := by
        intro q hq; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq; simp only [List.length_drop] at hj
        have hjp : k_pos + 1 + j < (es.zip xs).length := by omega
        have hge : k_pos + 1 + j < es.length := by simp at hjp; exact hjp
        have hg := List.getElem_zip hjp; simp only [List.getElem_drop]
        refine ⟨fun ℓ' ty' ty₀ hm₀ hmq => ?_, fun σ' τ_s τ₀ hm₀ hmq => ?_⟩
        · rw [mutBorrowsInVal, collectInVal_array] at hnd_m
          exact sph_nodup_flatMap_disj mutBorrowsInVal hge hke (by omega) hnd_m ℓ'
            (hg.1 ▸ sph_spPipeBorrowMutsAt_mem_mutBorrowsInVal hmq) (sph_spPipeBorrowMutsAt_mem_mutBorrowsInVal hm₀)
        · rw [symBsInVal, collectInVal_array] at hnd_s
          exact sph_nodup_flatMap_disj symBsInVal hge hke (by omega) hnd_s σ'
            (hg.1 ▸ sph_spPipeProjSymsAt_mem_symBsInVal hmq) (sph_spPipeProjSymsAt_mem_symBsInVal hm₀)
      have he_m := List.getElem_mem hke; have hx_m := List.getElem_mem hkx
      refine ⟨fun ℓ' ty' hm => ?_, fun σ' τ_s hm => ?_⟩
      · have h1 := hagree.1 ℓ' ty' (by rw [spPipeBorrowMutsAt, List.mem_flatMap]; exact ⟨es[k_pos], he_m, hm⟩)
        cases hfr_c : fuel_relay with | zero => omega | succ fr' =>
          rw [← h1]
          have harr_eq : splitPendingRelayAtSlot sc.ctx r (fr' + 1) (.array et es) (.array el len) (.array t_s len) a_slot (SlotValMap.empty sc.ctx) =
              ((es.zip xs).foldl (fun mAcc (vᵢ, aᵢ) => splitPendingRelayAtSlot sc.ctx r fr' vᵢ el t_s aᵢ mAcc) (SlotValMap.empty sc.ctx)) := rfl
          rw [harr_eq, hsp_z, List.foldl_append, List.foldl_cons]
          rw [sph_spAgreeOnRegionKeys_arr_pres_other fr' el t_s ((es.zip xs).drop (k_pos + 1)) _ (.loan ℓ')
            (fun q hq ℓ₀ ty₀ hk_eq => by injection hk_eq with rfl; exact (hdisj_post q hq).1 ℓ' ty₀ ty' hm)
            (fun _ _ _ _ h => by cases h) (by simp [hgb_el])]
          have hf_e : symValFuelSize es[k_pos] + symTyFuelSize el < fr' + 1 := by
            have := sph_symValFuel_mono.2.2.2 et es es[k_pos] (Or.inl rfl) he_m; have := sph_symTyFuel_mono.2.2.2.1 el len; omega
          rw [sph_splitPendingRelayAtSlot_indep_acc_on_mem sc.ctx hr_ne fr' es[k_pos] el t_s xs[k_pos] _ (SlotValMap.empty sc.ctx) (.loan ℓ')
            hf_e ⟨R, hok_e _ he_m⟩ ((by simpa [SpNoBorrowSlice] using hnbs) _ he_m) hgb_el (hal_xs _ hx_m) (Or.inl ⟨ℓ', ty', rfl, hm⟩)]
          rw [sph_splitPendingRelayAtSlot_fuel_indep sc.ctx r (fr' + 1) fr' es[k_pos] el t_s xs[k_pos] _ (by omega) (by omega)]
      · have h1 := hagree.2 σ' τ_s (by rw [spPipeProjSymsAt, List.mem_flatMap]; exact ⟨es[k_pos], he_m, hm⟩)
        cases hfr_c : fuel_relay with | zero => omega | succ fr' =>
          rw [← h1]
          have harr_eq : splitPendingRelayAtSlot sc.ctx r (fr' + 1) (.array et es) (.array el len) (.array t_s len) a_slot (SlotValMap.empty sc.ctx) =
              ((es.zip xs).foldl (fun mAcc (vᵢ, aᵢ) => splitPendingRelayAtSlot sc.ctx r fr' vᵢ el t_s aᵢ mAcc) (SlotValMap.empty sc.ctx)) := rfl
          rw [harr_eq, hsp_z, List.foldl_append, List.foldl_cons]
          rw [sph_spAgreeOnRegionKeys_arr_pres_other fr' el t_s ((es.zip xs).drop (k_pos + 1)) _ (.proj σ' r)
            (fun _ _ _ _ h => by cases h)
            (fun q hq σ₀ r₀ hk_eq => by injection hk_eq with rfl rfl; exact Or.inr fun τ₀ hmq => (hdisj_post q hq).2 σ' τ₀ τ_s hm hmq)
            (by simp [hgb_el])]
          have hf_e : symValFuelSize es[k_pos] + symTyFuelSize el < fr' + 1 := by
            have := sph_symValFuel_mono.2.2.2 et es es[k_pos] (Or.inl rfl) he_m; have := sph_symTyFuel_mono.2.2.2.1 el len; omega
          rw [sph_splitPendingRelayAtSlot_indep_acc_on_mem sc.ctx hr_ne fr' es[k_pos] el t_s xs[k_pos] _ (SlotValMap.empty sc.ctx) (.proj σ' r)
            hf_e ⟨R, hok_e _ he_m⟩ ((by simpa [SpNoBorrowSlice] using hnbs) _ he_m) hgb_el (hal_xs _ hx_m) (Or.inr ⟨σ', τ_s, rfl, hm⟩)]
          rw [sph_splitPendingRelayAtSlot_fuel_indep sc.ctx r (fr' + 1) fr' es[k_pos] el t_s xs[k_pos] _ (by omega) (by omega)]
    have harr_walk : ∀ (k_off idx_w' idx_m' : Nat) (ni' : RegionVar → Nat)
        (gs : List SymVal) (gs_x : List (sc.ctx.carrier t_s)) (gs_er : List (sc.ctx.carrier t_s.eraseSlotTy)) (pins' : List MrPlace),
        k_off + gs.length = es.length → gs.length = gs_x.length → gs_x.length = gs_er.length →
        (∀ j (hj : j < gs.length), gs[j] = es[k_off + j]'(by omega) ∧ gs_x[j]'(by omega) = xs[k_off + j]'(by rw [hlen_xs, ← hlen]; omega)) →
        (∀ i (hi : i < gs_x.length), HEq (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm) gs_x[i]) (gs_er[i]'(by omega))) →
        ni' r = idx_w' → pins' = (srWit.placePin k_orig).drop idx_w' →
        (srWit.placePin k_orig = [] ∨ idx_m' = idx_w') →
        (∀ σ τ_s, (∃ g ∈ gs, SpNestedSymBAt σ τ_s g el) → SpNestedSymBAt σ τ_s v_inner ty_in) →
        (∀ σ τ_s, (∃ g ∈ gs, SpNestedSymBAt σ τ_s g el) → τ_s.hasBorrows = true → spTyHasNoBorrowAdtOrSlice τ_s = true) →
        (∀ ℓ_in ty', (∃ g ∈ gs, SpNestedBorrowMutAt ℓ_in ty' g el) → SpNestedBorrowMutAt ℓ_in ty' v_inner ty_in) →
        (∀ ℓ_in j ty', (∃ k_p (hkg : k_p < gs.length),
            let preM := ((gs.take k_p).attach.map fun p => spNestedMutCount r p.1 el).sum
            preM ≤ j ∧ SpNestedBorrowMutLeafAt ℓ_in r (j - preM) ty' gs[k_p] el) →
          SpNestedBorrowMutLeafAt ℓ_in r (idx_m' + j) ty' v_inner ty_in) →
        (NestedInnerWireAgreedPinsList sc.env.krate wit.L env_exec.innerOrigin wit.placePin γMap ℓ ni' gs (gs.map fun _ => el)).1 -∗
        (OwnWireOrigAtSeq sc.env sc.ctx sc.bridge srWit.opaqueSpec γt (srWit.shrPoolOf k_orig)
          (srWit.subTicketOf k_orig) (srWit.ticketOf k_orig) (srWit.wireOuterLoanOf k_orig) r
          fw' el t_s.eraseSlotTy idx_w' gs_er pins').1 -∗
          ([∗list] p ∈ (gs.flatMap fun vᵢ => spPipeBorrowMutsAt r vᵢ el),
            SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan p.1) p.2 m_post) ∗
          ([∗list] q ∈ (gs.flatMap fun vᵢ => spPipeProjSymsAt r vᵢ el),
            match q.2.giveBackSlotTy? [r] with
            | some τ_s => SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.proj q.1 r) τ_s m_post
            | none => iprop(emp)) := by
      intro k_off idx_w' idx_m' ni' gs; induction gs generalizing k_off idx_w' idx_m' ni' with
      | nil => intro gs_x gs_er pins' _ h1 h2 _ _ _ _ _ _ _ _ _; cases gs_er <;> try simp at h1 h2; simp; iintro _ _; isplitr <;> itrivial
      | cons g gs ihg =>
        intro gs_x gs_er pins' hsum h1 h2 hget_g hheq hni' hpins' hrel' hsb_g hcl_g hmut_g hleaf_g
        cases gs_x with | nil => simp at h1 | cons gx gs_x => cases gs_er with | nil => simp at h2 | cons g_er gs_er =>
          have hgg0 := hget_g 0 (Nat.zero_lt_succ _)
          have hke_off : k_off < es.length := by simp at hsum; omega
          have hkx_off : k_off < xs.length := by rw [hlen_xs, ← hlen]; exact hke_off
          have hg_m : g ∈ es := hgg0.1 ▸ List.getElem_mem hke_off
          have hgx_m : gx ∈ xs := hgg0.2 ▸ List.getElem_mem hkx_off
          have heq0 : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm) gx = g_er := eq_of_heq (hheq 0 (Nat.zero_lt_succ _))
          have hok_hd := hok_e g hg_m; have hnd_hd := hnd_e g hg_m
          have hner_hd := (by simpa [SpNoErasedMutRegion] using hner) g hg_m
          have hnbs_hd := (by simpa [SpNoBorrowSlice] using hnbs) g hg_m
          have hno_hd := hnoOv_e g hg_m; have hal0 := hal_xs gx hgx_m
          have hagree0 : spAgreeOnRegionKeys r g el (splitPendingRelayAtSlot sc.ctx r fuel_relay g el t_s gx (SlotValMap.empty sc.ctx)) m_post := by
            have h := hagree_el k_off hke_off hkx_off; rw [← hgg0.1, ← hgg0.2] at h; exact h
          have hfw_el : symTyFuelSize el ≤ fw' := by have := sph_symTyFuel_mono.2.2.2.1 el len; omega
          have h32_el : symTyFuelSize el ≤ 32 := by have := sph_symTyFuel_mono.2.2.2.1 el len; omega
          have hfr_el : symValFuelSize g + symTyFuelSize el < fuel_relay := by
            have := sph_symValFuel_mono.2.2.2 et es g (Or.inl rfl) hg_m; have := sph_symTyFuel_mono.2.2.2.1 el len; omega
          have hni_next := sph_nestedInnerWireAgreedPinsStep_nextIdx_eq sc.env.krate wit.L env_exec.innerOrigin wit.placePin γMap ℓ r hr_ne
            g el ni' ⟨R, hok_hd⟩ hner_hd hnbs_hd hno_hd (fun σ τ_s hm => hcl_g σ τ_s ⟨g, .head _, hm⟩)
          have hstep_idx := sph_wireOrigAt_step_idx_pins srWit.opaqueSpec γt (srWit.shrPoolOf k_orig)
            (srWit.subTicketOf k_orig) (srWit.ticketOf k_orig) (srWit.wireOuterLoanOf k_orig) r hr_ne
            fw' idx_w' el pins' t_s gx hfw_el hcl_el hgb_el hal0
          have hrel_next : srWit.placePin k_orig = [] ∨ idx_m' + spNestedMutCount r g el = idx_w' + spWireOrigLeafCount r el := by
            rcases hrel' with h0 | heq; exact Or.inl h0
            by_cases hnil : srWit.placePin k_orig = []
            · exact Or.inl hnil
            · right; rw [heq]; congr 1
              exact sph_nestedMutCount_eq_wireLeafCount_of_noSymB_r hr_ne ⟨R, hok_hd⟩ hner_hd hnbs_hd hno_hd fun σ τ_s hm => by
                by_contra hc; exact hnil (hwire_coh.1 σ τ_s (hsb_g σ τ_s ⟨g, .head _, hm⟩) (Bool.eq_true_of_not_eq_false hc)).2.2.2.2.2.2
          simp only [List.map_cons, List.flatMap_cons]
          rw [NestedInnerWireAgreedPinsList.eq_def, OwnWireOrigAtSeq.eq_def]; dsimp only
          iintro ⟨Hpin_hd, Hpin_tl⟩ ⟨Hwire_hd, Hwire_tl⟩
          rw [← heq0] at Hwire_hd Hwire_tl
          ihave Hhd_res := ih fw' fuel_relay idx_w' idx_m' ni' el pins' t_s gx m_post hfw_el h32_el hfr_el hcl_el
            ⟨R, hok_hd⟩ hnd_hd.1 hnd_hd.2 hner_hd hnbs_hd hno_hd hgb_el hal0 hni' hpins' hrel' hagree0
            (fun σ τ_s hm => hsb_g σ τ_s ⟨g, .head _, hm⟩) (fun σ τ_s hm => hcl_g σ τ_s ⟨g, .head _, hm⟩)
            (fun ℓ' ty' hm => hmut_g ℓ' ty' ⟨g, .head _, hm⟩)
            (fun ℓ' j ty' hm => hleaf_g ℓ' j ty' ⟨0, Nat.zero_lt_succ _, by simp, by simpa using hm⟩) $$ Hpin_hd Hwire_hd
          rw [hstep_idx] at Hwire_tl; dsimp only at Hwire_tl
          ihave Htl_res := ihg gs_x gs_er (pins'.drop (spWireOrigLeafCount r el)) (k_off + 1)
            (idx_w' + spWireOrigLeafCount r el) (idx_m' + spNestedMutCount r g el) _
            (by simp at hsum; omega) (Nat.succ.inj h1) (Nat.succ.inj h2)
            (fun j hj => by have := hget_g (j + 1) (Nat.succ_lt_succ hj); rw [show k_off + (j + 1) = k_off + 1 + j by omega] at this; exact this)
            (fun i hi => hheq (i + 1) (Nat.succ_lt_succ hi))
            (by rw [hni_next, hni']) (by rw [hpins', List.drop_drop, Nat.add_comm]) hrel_next
            (fun σ τ_s ⟨z, hz, hm⟩ => hsb_g σ τ_s ⟨z, .tail _ hz, hm⟩)
            (fun σ τ_s ⟨z, hz, hm⟩ => hcl_g σ τ_s ⟨z, .tail _ hz, hm⟩)
            (fun ℓ' ty' ⟨z, hz, hm⟩ => hmut_g ℓ' ty' ⟨z, .tail _ hz, hm⟩)
            (fun ℓ' j ty' ⟨k_p, hk1, hpre, hm⟩ => by
              have hpre_full : ((List.take (k_p + 1) (g :: gs)).attach.map fun p => spNestedMutCount r p.1 el).sum =
                  spNestedMutCount r g el + ((gs.take k_p).attach.map fun p => spNestedMutCount r p.1 el).sum := by
                simp only [List.take_succ_cons, List.attach_cons, List.map_cons, List.sum_cons, List.map_map]; rfl
              have := hleaf_g ℓ' (spNestedMutCount r g el + j) ty' ⟨k_p + 1, Nat.succ_lt_succ hk1,
                by rw [hpre_full]; omega, by rw [hpre_full, show spNestedMutCount r g el + j - (spNestedMutCount r g el + ((gs.take k_p).attach.map fun p => spNestedMutCount r p.1 el).sum) = j - ((gs.take k_p).attach.map fun p => spNestedMutCount r p.1 el).sum by omega]; exact hm⟩
              rwa [Nat.add_assoc]) $$ Hpin_tl Hwire_tl
          icases Hhd_res with ⟨Hhd_b, Hhd_p⟩; icases Htl_res with ⟨Htl_b, Htl_p⟩
          isplitl [Hhd_b Htl_b]
          · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2; iframe Hhd_b Htl_b
          · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2; iframe Hhd_p Htl_p
    iintro Hpin Hwire
    rw [NestedInnerWireAgreedPinsStep.eq_def] at Hpin; rw [OwnWireOrigAtStep.eq_def] at Hwire; dsimp only at Hwire
    simp only [SymTy.eraseSlotTy, beq_self_eq_true, hlen_xs, Bool.and_self, ↓reduceIte] at Hwire
    rw [map_attach_eq_core] at Hpin; simp only [spPipeBorrowMutsAt, spPipeProjSymsAt]
    exact harr_walk 0 idx_w idx_m ni es xs xs_er pins (by omega) (hlen.trans hlen_xs.symm) hlen_er (fun j hj => ⟨rfl, rfl⟩)
      (fun i hi => by
        have hm := congrArg (fun l => l[i]?) (eq_of_heq heq_xs)
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega : i < xs_er.length), Option.map_some, Option.some.injEq] at hm
        rw [hm])
      hni hpins hrel_idx hsb_lift hsb_cl hmut_lift hleaf_lift $$ Hpin Hwire
  | slice _ es ih =>
    intro _ _ _ _ _ ty_orig _ _ _ _ _ _ _ ⟨R, hok⟩ _ _ _ hnbs _ hgb _ _ _ _ _ _ _ _ _
    obtain ⟨el, rfl⟩ := (sp_sc_argOK_container_shape ⟨R, hok⟩).2.2.2 _ es rfl
    have hnb_el : el.hasBorrows = false := by simpa [SpNoBorrowSlice] using hnbs
    rw [SymTy.giveBackSlotTy?, sp_giveBackSlotTy?_none_of_hasBorrows_false [r] hnb_el] at hgb; cases hgb
  | _ =>
    intro _ _ _ _ _ ty_orig _ _ _ _ _ _ _ ⟨_, hok⟩ _ _ _ _ _ _ hgb _ _ _ _ _ _ _ _ _
    exfalso; cases ty_orig <;> rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h <;>
      rw [SymTy.giveBackSlotTy?] at hgb <;> cases hgb


end SplitPendingWireStepSection

end Aeneas.IrisWP
