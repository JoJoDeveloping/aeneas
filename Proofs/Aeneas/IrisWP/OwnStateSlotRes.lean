/-
  Concrete `slotRes` Invariant (`CharonSlotResWit`), Wire/Borrow-Mut Pointee Predicates,
  `AnonMutPayloads`, & `M50`/`M51`/`M52` Relay Bridges (`Aeneas.IrisWP.OwnStateSlotRes`).

  Imports ONLY `OwnStateDagCombinators` (zero edits to `OwnStateAbsBase`, `OwnStateSpecs`,
  or any `OwnStateDag*` module).
-/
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

/-! ## Section 1: Region-Erasure Helpers & Canonical Wire / Pointee Predicates -/

section SlotResCoreDefs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem oss_map_attach_eq {α β : Type _} (xs : List α) (f : α → β) :
    (xs.attach.map fun ⟨x, _⟩ => f x) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, ih]

private theorem oss_map_attach_snd_eq {α β γ : Type _} (xs : List (α × β)) (f : β → γ) :
    (xs.attach.map fun ⟨⟨a, b⟩, _⟩ => (a, f b)) = xs.map fun (a, b) => (a, f b) := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, ih]

mutual
  private theorem oss_eraseSlotRegions_idem (tr : SymTraitRef) :
      tr.eraseSlotRegions.eraseSlotRegions = tr.eraseSlotRegions := by
    cases tr with
    | clause _ | selfId => simp [SymTraitRef.eraseSlotRegions]
    | parentClause b _ | itemClause b _ _ => simp [SymTraitRef.eraseSlotRegions, oss_eraseSlotRegions_idem b]
    | traitImpl id rs ts cs trs =>
      simp only [SymTraitRef.eraseSlotRegions, oss_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTraitRef.traitImpl id (rs.map fun _ => .erased) x cs)
        (List.map_congr_left fun t ht => have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs ts cs trs t ht; oss_eraseSlotTy_idem t))
        (List.map_congr_left fun r hr => have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs ts cs trs r hr; oss_eraseSlotRegions_idem r)
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.eraseSlotRegions, oss_map_attach_snd_eq, List.map_map, Function.comp_def]; congr 1
      refine List.map_congr_left fun ⟨a, t⟩ ht => ?_
      have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      have : sizeOf t < 1 + tid + sizeOf assocTys := by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
      exact Prod.ext rfl (oss_eraseSlotTy_idem t)
  termination_by sizeOf tr

  theorem oss_eraseSlotTy_idem (t : SymTy) : t.eraseSlotTy.eraseSlotTy = t.eraseSlotTy := by
    cases t with
    | scalar _ | fnDef _ _ | typeVar _ | never => simp [SymTy.eraseSlotTy]
    | tuple elems =>
      simp only [SymTy.eraseSlotTy, oss_map_attach_eq, List.map_map, Function.comp_def]; congr 1
      exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; oss_eraseSlotTy_idem e
    | array e _ | slice e | box e | ref _ e _ | rawPtr e _ | pattern e _ =>
      simp [SymTy.eraseSlotTy, oss_eraseSlotTy_idem e]
    | fnPtr inputs output =>
      simp only [SymTy.eraseSlotTy, oss_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he =>
        have := @SymTy.mem_fnPtr_inputs_sizeOf_lt inputs output e he; oss_eraseSlotTy_idem e)) (oss_eraseSlotTy_idem output)
    | adt id rs ts cs trs =>
      simp only [SymTy.eraseSlotTy, oss_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTy.adt id (rs.map fun _ => .erased) x cs)
        (List.map_congr_left fun e he => have := @SymTy.mem_adt_types_sizeOf_lt id rs ts cs trs e he; oss_eraseSlotTy_idem e))
        (List.map_congr_left fun r hr => have := @SymTy.mem_adt_traitRefs_sizeOf_lt id rs ts cs trs r hr; oss_eraseSlotRegions_idem r)
    | traitType tr _ => simp [SymTy.eraseSlotTy, oss_eraseSlotRegions_idem tr]
  termination_by sizeOf t
end

def ossIsSliceOrArray (τ : SymTy) : Bool :=
  match ovsStripPatternsCore τ with | .slice _ | .array _ _ => true | _ => false

theorem ossIsSliceOrArray_eqUpToRegions (τ₁ τ₂ : SymTy) (h : τ₁.eqUpToRegions τ₂ = true) :
    ossIsSliceOrArray τ₁ = ossIsSliceOrArray τ₂ := by
  cases τ₁ with
  | pattern b₁ _ =>
    cases τ₂ with
    | pattern b₂ _ =>
      rw [SymTy.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true] at h
      exact ossIsSliceOrArray_eqUpToRegions b₁ b₂ h.1
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
  | _ => cases τ₂ <;> first | rfl | (rw [SymTy.eqUpToRegions.eq_def] at h; cases h)
termination_by sizeOf τ₁

/-- Single wire-leaf ownership for `.loanInner o r` and `.proj σ r`, optionally pinning the
    inner leaf `MrPlace` to `p_pin?` and threading the physical outer loan `ℓ_outer` into
    `ownNestedMutTargetValCore`. Matches `OwnPipeLeafSlot` (`OwnStateSpecs.lean:L1796`). -/
noncomputable def OwnWireLeafRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (p_pin? : Option MrPlace) (ticket : MrPlace → IProp GF)
    (innerU τ_slot : SymTy) (a_slot : ctx.carrier τ_slot) (ℓ_outer : LLBC.Loan := 0) : IProp GF :=
  if !innerU.hasBorrows then
    match hres_U : env.resolve? innerU with
    | some H_U =>
      if he : τ_slot.eraseSlotTy = innerU.eraseSlotTy then
        let a_u : ctx.carrier innerU := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
        iprop(∃ (p_inner : MrPlace) (v_inner : LLBCVal) (a_hi : H_U.HiTy),
          ⌜p_inner.aligned = true ∧ (∀ p₀, p_pin? = some p₀ → p_inner = p₀) ∧
            bridge.rel innerU H_U hres_U a_u a_hi⌝ ∗
          H_U.ownHiPlace γt p_inner a_hi v_inner ∗ PlaceInboundsFor H_U p_inner ∗ ticket p_inner)
      else iprop(⌜False⌝)
    | none => iprop(⌜False⌝)
  else
    if he : τ_slot.eraseSlotTy = innerU.eraseSlotTy then
      let a_u : ctx.carrier innerU := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot
      iprop(∃ (p_inner : MrPlace) (H_pt : HiTyRel T GF Eff pc) (mv_pt : MrValue) (ty_pt : _root_.MiniRust.Ty),
        ⌜p_inner.aligned = true ∧ (∀ p₀, p_pin? = some p₀ → p_inner = p₀) ∧
          H_pt.semInterp.resolvedTy.ty = ty_pt⌝ ∗
        live_place_pts T pc.env p_inner (.own 1) mv_pt ty_pt ∗ PlaceInboundsFor H_pt p_inner ∗
        ticket p_inner ∗
        ownNestedMutTargetValCore env ctx bridge opaqueSpec shrPool subTicket γt ℓ_outer 32 innerU a_u mv_pt ty_pt (fun _ => 0))
    else iprop(⌜False⌝)

theorem OwnWireLeafRes_eraseSlotTy_congr {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (p_pin? : Option MrPlace) (ticket : MrPlace → IProp GF)
    (innerU : SymTy) {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (a₁ : ctx.carrier τ₁) (ℓ_outer : LLBC.Loan := 0) :
    OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket p_pin? ticket innerU τ₁ a₁ ℓ_outer ⊢@{IProp GF}
      OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket p_pin? ticket innerU τ₂
        (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) ℓ_outer := by
  unfold OwnWireLeafRes
  by_cases hnb : innerU.hasBorrows = false
  · simp only [hnb, Bool.not_false, ↓reduceIte]
    split
    · by_cases he1 : τ₁.eraseSlotTy = innerU.eraseSlotTy
      · have he2 : τ₂.eraseSlotTy = innerU.eraseSlotTy := her.symm.trans he1
        simp only [he1, he2, ↓reduceDIte]
        have hcast : cast (ctx.carrier_eq_of_eraseSlotTy_eq he2) (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) =
            cast (ctx.carrier_eq_of_eraseSlotTy_eq he1) a₁ := by
          apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
        rw [hcast]
      · have hne2 : τ₂.eraseSlotTy ≠ innerU.eraseSlotTy := fun h => he1 (her.trans h)
        simp only [he1, hne2, ↓reduceDIte]; exact .rfl
    · exact .rfl
  · have hbt : innerU.hasBorrows = true := by cases h : innerU.hasBorrows <;> simp_all
    simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases he1 : τ₁.eraseSlotTy = innerU.eraseSlotTy
    · have he2 : τ₂.eraseSlotTy = innerU.eraseSlotTy := her.symm.trans he1
      simp only [he1, he2, ↓reduceDIte]
      have hcast : cast (ctx.carrier_eq_of_eraseSlotTy_eq he2) (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) =
          cast (ctx.carrier_eq_of_eraseSlotTy_eq he1) a₁ := by
        apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
      rw [hcast]
    · have hne2 : τ₂.eraseSlotTy ≠ innerU.eraseSlotTy := fun h => he1 (her.trans h)
      simp only [he1, hne2, ↓reduceDIte]; exact .rfl

theorem OwnWireLeafRes_to_OwnPipeLeafSlot {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (p_pin? : Option MrPlace) (ticket : MrPlace → IProp GF)
    (innerU τ_slot : SymTy) (a_slot : ctx.carrier τ_slot) (ℓ_outer : LLBC.Loan := 0) :
    OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket p_pin? ticket innerU τ_slot a_slot ℓ_outer ⊢@{IProp GF}
      OwnPipeLeafSlot env ctx bridge γt ticket innerU τ_slot a_slot opaqueSpec shrPool subTicket ℓ_outer := by
  unfold OwnWireLeafRes OwnPipeLeafSlot
  by_cases hnb : innerU.hasBorrows = false
  · simp only [hnb, Bool.not_false, ↓reduceIte]
    split
    · rename_i H_U hres
      by_cases he : τ_slot.eraseSlotTy = innerU.eraseSlotTy
      · simp only [he, ↓reduceDIte]; split <;> rename_i hres'
        · rw [hres] at hres'; cases hres'
          iintro ⟨%p_in, %v_in, %a_hi, %⟨hal, _, hrel⟩, Hown, #Hinb, Htk⟩
          iexists p_in, v_in, a_hi; isplitr; · ipureintro; exact ⟨hal, hrel⟩
          iframe Hown Hinb Htk
        · rw [hres] at hres'; cases hres'
      · simp only [he, ↓reduceDIte]; split <;> exact .rfl
    · rename_i hres; split <;> rename_i hres'
      · rw [hres] at hres'; cases hres'
      · exact .rfl
  · have hbt : innerU.hasBorrows = true := by cases h : innerU.hasBorrows <;> simp_all
    simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases he : τ_slot.eraseSlotTy = innerU.eraseSlotTy
    · simp only [he, ↓reduceDIte]
      iintro ⟨%p_in, %H_pt, %mv_pt, %ty_pt, %⟨hal, _, hty⟩, Hpts, #Hinb, Htk, Hnest⟩
      iexists p_in, H_pt, mv_pt, ty_pt; isplitr; · ipureintro; exact ⟨hal, hty⟩
      iframe Hpts Hinb Htk Hnest
    · simp only [he, ↓reduceDIte]; exact .rfl

theorem OwnPipeLeafSlot_to_OwnWireLeafRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (p_pin? : Option MrPlace) (ticket ticket' : MrPlace → IProp GF)
    (innerU τ_slot : SymTy) (a_slot : ctx.carrier τ_slot)
    (htk : ∀ p, ticket p ⊢@{IProp GF} ⌜∀ p₀, p_pin? = some p₀ → p = p₀⌝ ∗ ticket' p)
    (ℓ_outer : LLBC.Loan := 0) :
    OwnPipeLeafSlot env ctx bridge γt ticket innerU τ_slot a_slot opaqueSpec shrPool subTicket ℓ_outer ⊢@{IProp GF}
      OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket p_pin? ticket' innerU τ_slot a_slot ℓ_outer := by
  unfold OwnPipeLeafSlot OwnWireLeafRes
  by_cases hnb : innerU.hasBorrows = false
  · simp only [hnb, Bool.not_false, ↓reduceIte]
    split
    · rename_i H_U hres
      by_cases he : τ_slot.eraseSlotTy = innerU.eraseSlotTy
      · simp only [he, ↓reduceDIte]; split <;> rename_i hres'
        · rw [hres] at hres'; cases hres'
          iintro ⟨%p_in, %v_in, %a_hi, %⟨hal, hrel⟩, Hown, #Hinb, Htk⟩
          icases htk p_in $$ Htk with ⟨%hpin, Htk'⟩
          iexists p_in, v_in, a_hi; isplitr; · ipureintro; exact ⟨hal, hpin, hrel⟩
          iframe Hown Hinb Htk'
        · rw [hres] at hres'; cases hres'
      · simp only [he, ↓reduceDIte]; split <;> exact .rfl
    · rename_i hres; split <;> rename_i hres'
      · rw [hres] at hres'; cases hres'
      · exact .rfl
  · have hbt : innerU.hasBorrows = true := by cases h : innerU.hasBorrows <;> simp_all
    simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases he : τ_slot.eraseSlotTy = innerU.eraseSlotTy
    · simp only [he, ↓reduceDIte]
      iintro ⟨%p_in, %H_pt, %mv_pt, %ty_pt, %⟨hal, hty⟩, Hpts, #Hinb, Htk, Hnest⟩
      icases htk p_in $$ Htk with ⟨%hpin, Htk'⟩
      iexists p_in, H_pt, mv_pt, ty_pt; isplitr; · ipureintro; exact ⟨hal, hpin, hty⟩
      iframe Hpts Hinb Htk' Hnest
    · simp only [he, ↓reduceDIte]; exact .rfl

/-- Combine an `OwnWireLeafRes` (for borrow-free `innerU` pinned at `p₀`) with persistent
    `(L ℓ ↦addr p₀)` to obtain `LoanMutSlotPayload (.loan ℓ) innerU a_u`. -/
theorem OwnWireLeafRes_to_LoanMutSlotPayload_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF) (ticket : MrPlace → IProp GF)
    (ℓ : LLBC.Loan) (p₀ : MrPlace) (innerU τ_slot : SymTy) (a_slot : ctx.carrier τ_slot)
    {H_U : HiTyRel T GF Eff pc} (hnb : innerU.hasBorrows = false) (hres : env.resolve? innerU = some H_U)
    (he : τ_slot.eraseSlotTy = innerU.eraseSlotTy)
    (hU : match ovsStripPatternsCore innerU with | .slice _ => U (L ℓ) = none | _ => True)
    (ℓ_outer : LLBC.Loan := 0) :
    ((L ℓ) ↦addr p₀) -∗
    OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket (some p₀) ticket innerU τ_slot a_slot ℓ_outer -∗
      LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) innerU
        (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot) := by
  unfold OwnWireLeafRes; simp only [hnb, Bool.not_false, ↓reduceIte]
  split <;> rename_i h'
  · rw [hres] at h'; cases h'; simp only [he, ↓reduceDIte]
    iintro #Haddr ⟨%p_in, %v_in, %a_hi, %⟨_, hpin, hrel⟩, Hown, _, _⟩
    have hpeq : p_in = p₀ := hpin p₀ rfl; subst hpeq
    iapply (LoanMutSlotPayload_of_hiLoanMutTok env ctx bridge L γt slotRes U ℓ innerU
      (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot) hres a_hi hrel hU)
    iapply (hiLoanMutTok_of_ownHiPlace H_U γt (L ℓ) p_in a_hi v_in) $$ Haddr Hown
  · rw [hres] at h'; cases h'

/-- Static type-level count of inner mutable-borrow leaf slots at region `r` inside `orig : SymTy`
    (per-element count for `.slice`), resolving transparent struct and single-variant enum ADTs. -/
def wireLeafCount (krate : Crate) (r : RegionVar) : (fuel : Nat := 32) → SymTy → Nat
  | 0, _ => 0
  | fuel' + 1, .pattern base _ | fuel' + 1, .box base => wireLeafCount krate r (fuel' + 1) base
  | fuel' + 1, .ref ρ inner .Mut => if ρ == r then 1 else wireLeafCount krate r (fuel' + 1) inner
  | fuel' + 1, .tuple elems =>
    (elems.attach.map fun ⟨e, he⟩ => have : sizeOf e < sizeOf elems := list_mem_sizeOf_lt he; wireLeafCount krate r (fuel' + 1) e).sum
  | fuel' + 1, .array elem len => len * wireLeafCount krate r (fuel' + 1) elem
  | fuel' + 1, .slice elem => wireLeafCount krate r (fuel' + 1) elem
  | fuel' + 1, .adt id rs ts cs trs =>
    match structFieldSymTys? krate id rs ts cs trs with
    | some fieldTys => (fieldTys.map (wireLeafCount krate r fuel')).sum
    | none =>
      match (krate.typeDecls[id]?).join with
      | some td =>
        match td.kind with
        | .Enum [_] =>
          match enumAdtVariantFields? krate [] id rs ts cs trs 0 none with
          | some (_, vFieldTys) => (vFieldTys.map (wireLeafCount krate r fuel')).sum
          | none => 0
        | _ => 0
      | none => 0
  | _, _ => 0
termination_by fuel t => (fuel, sizeOf t)
decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

mutual
  noncomputable def OwnWireOrigAtTuple {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
      (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
      (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
      (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan) (r : RegionVar) (fuel : Nat) :
      Nat → List SymTy → List (Σ τ : SymTy, ctx.carrier τ) → List MrPlace → IProp GF × Nat × List MrPlace
    | idx, [], [], ps => (iprop(emp), idx, ps)
    | idx, eᵢ :: es', ⟨τᵢ, aᵢ⟩ :: vs', ps =>
      let (P₁, idx₁, ps₁) := OwnWireOrigAtStep env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel idx eᵢ ps τᵢ aᵢ
      let (P₂, idx₂, ps₂) := OwnWireOrigAtTuple env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel idx₁ es' vs' ps₁
      (iprop(P₁ ∗ P₂), idx₂, ps₂)
    | idx, _, _, ps => (iprop(⌜False⌝), idx, ps)
  termination_by _ es _ _ => (fuel, 1, sizeOf es)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.right; apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

  noncomputable def OwnWireOrigAtSeq {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
      (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
      (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
      (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan)
      (r : RegionVar) (fuel : Nat) (elem elem_er : SymTy) :
      Nat → List (ctx.carrier elem_er) → List MrPlace → IProp GF × Nat × List MrPlace
    | idx, [], ps => (iprop(emp), idx, ps)
    | idx, x :: xs', ps =>
      let (P₁, idx₁, ps₁) := OwnWireOrigAtStep env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel idx elem ps elem_er x
      let (P₂, idx₂, ps₂) := OwnWireOrigAtSeq env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel elem elem_er idx₁ xs' ps₁
      (iprop(P₁ ∗ P₂), idx₂, ps₂)
  termination_by _ xs _ => (fuel, 2, xs.length)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.right; apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

  /-- Cursor-threading wire-slot ownership stepper for `(ty_orig, r)` paired with `(τ_er, a_er)`,
      threading leaf index `baseIdx` and `pins` across `.ref`, `.tuple`, `.array`, `.slice`,
      and transparent `.adt`s (`extractProjAdtMutSlotsAt`). -/
  noncomputable def OwnWireOrigAtStep {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
      (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
      (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
      (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan) (r : RegionVar) :
      Nat → Nat → SymTy → List MrPlace → (τ_er : SymTy) → ctx.carrier τ_er → IProp GF × Nat × List MrPlace
    | 0, idx, _, pins, _, _ => (iprop(⌜False⌝), idx, pins)
    | fuel' + 1, idx, ty_orig, pins, τ_er, a_er =>
      match ty_orig with
      | .pattern base _ | .box base =>
        OwnWireOrigAtStep env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel' idx base pins τ_er a_er
      | .ref ρ innerU .Mut =>
        if ρ == r then
          (OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket pins.head? (ticket idx) innerU τ_er a_er ℓ_outer, idx + 1, pins.tail)
        else
          OwnWireOrigAtStep env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel' idx innerU pins τ_er a_er
      | .tuple elems =>
        match elems.filter (fun e => (e.giveBackSlotTy? [r]).isSome) with
        | [] => (iprop(emp), idx, pins)
        | [e₀] => OwnWireOrigAtStep env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel' idx e₀ pins τ_er a_er
        | e₁ :: e₂ :: es =>
          match τ_er with
          | .tuple ts =>
            if _ : ts.length = (e₁ :: e₂ :: es).length then
              OwnWireOrigAtTuple env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel' idx
                (e₁ :: e₂ :: es) (unpackRightProd ctx ts (cast (ctx.carrier_tuple ts) a_er)) pins
            else (iprop(⌜False⌝), idx, pins)
          | _ => (iprop(⌜False⌝), idx, pins)
      | .array elem _ =>
        match τ_er with
        | .array elem_er len' =>
          OwnWireOrigAtSeq env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel' elem elem_er idx
            (cast (ctx.carrier_array elem_er len') a_er) pins
        | _ => (iprop(⌜False⌝), idx, pins)
      | .slice elem =>
        match τ_er with
        | .slice elem_er =>
          OwnWireOrigAtSeq env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel' elem elem_er idx
            (cast (ctx.carrier_slice elem_er) a_er) pins
        | _ => (iprop(⌜False⌝), idx, pins)
      | .adt id rs ts cs trs =>
        if he : τ_er = (SymTy.adt id rs ts cs trs).eraseSlotTy then
          let a_orig : ctx.carrier (.adt id rs ts cs trs) :=
            cast (ctx.carrier_eq_of_eraseSlotTy_eq (by rw [he]; exact oss_eraseSlotTy_idem _)) a_er
          match extractProjAdtMutSlotsAt env.krate ctx r 32 (.adt id rs ts cs trs) a_orig with
          | some extracted =>
            (iprop([∗list] j ↦ p ∈ extracted,
              OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket (pins[j]?) (ticket (idx + j)) p.1 p.1 p.2 ℓ_outer),
             idx + extracted.length, pins.drop extracted.length)
          | none => (iprop(⌜False⌝), idx, pins)
        else (iprop(⌜False⌝), idx, pins)
      | _ => (iprop(emp), idx, pins)
  termination_by fuel _ _ _ _ _ => (fuel, 0, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

/-- Canonical wire-slot ownership for `(ty_orig, r)` paired with `τ_er`, `pins`, leaf-indexed
    `ticket : Nat → MrPlace → IProp GF`, and outer physical loan `ℓ_outer`. -/
noncomputable def OwnWireOrigAt {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan) (r : RegionVar)
    (fuel : Nat) (ty_orig : SymTy) (pins : List MrPlace) (τ_er : SymTy) (a_er : ctx.carrier τ_er) : IProp GF :=
  (OwnWireOrigAtStep env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r fuel 0 ty_orig pins τ_er a_er).1

theorem OwnWireOrigAt_ref_self_to_OwnPipeLeafSlot {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan) (r : RegionVar)
    (fuel' : Nat) (innerU : SymTy) (pins : List MrPlace) (τ_er : SymTy) (a_er : ctx.carrier τ_er) :
    OwnWireOrigAt env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
        (fuel' + 1) (.ref r innerU .Mut) pins τ_er a_er ⊢@{IProp GF}
      OwnPipeLeafSlot env ctx bridge γt (ticket 0) innerU τ_er a_er opaqueSpec shrPool subTicket ℓ_outer := by
  unfold OwnWireOrigAt; rw [OwnWireOrigAtStep.eq_def]; simp only [beq_self_eq_true, ↓reduceIte]
  exact OwnWireLeafRes_to_OwnPipeLeafSlot env ctx bridge opaqueSpec γt shrPool subTicket pins.head? (ticket 0) innerU τ_er a_er ℓ_outer

theorem OwnWireOrigAt_adt_to_OwnPipeLeafSlots {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan) (r : RegionVar)
    (fuel' : Nat) (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef) (pins : List MrPlace)
    (a_orig : ctx.carrier (.adt id rs ts cs trs)) {extracted : List (Σ t : SymTy, ctx.carrier t)}
    (hext : extractProjAdtMutSlotsAt env.krate ctx r 32 (.adt id rs ts cs trs) a_orig = some extracted) :
    let τ_er := (SymTy.adt id rs ts cs trs).eraseSlotTy
    let a_er : ctx.carrier τ_er := cast (ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem _).symm) a_orig
    OwnWireOrigAt env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
        (fuel' + 1) (.adt id rs ts cs trs) pins τ_er a_er ⊢@{IProp GF}
      [∗list] j ↦ p ∈ extracted, OwnPipeLeafSlot env ctx bridge γt (ticket j) p.1 p.1 p.2 opaqueSpec shrPool subTicket ℓ_outer := by
  intro τ_er a_er; unfold OwnWireOrigAt; rw [OwnWireOrigAtStep.eq_def]; dsimp only [τ_er, a_er]; simp only [↓reduceDIte]
  have hcast : cast (ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem (.adt id rs ts cs trs)))
      (cast (ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem (.adt id rs ts cs trs)).symm) a_orig) = a_orig := by
    apply eq_of_heq; exact (cast_heq _ _).trans (cast_heq _ _)
  rw [hcast, hext]; dsimp only; apply BigSepL.bigSepL_mono; intro j p _; rw [Nat.zero_add]
  exact OwnWireLeafRes_to_OwnPipeLeafSlot env ctx bridge opaqueSpec γt shrPool subTicket (pins[j]?) (ticket j) p.1 p.1 p.2 ℓ_outer

noncomputable def OwnWireSlotResBody {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan)
    (orig? : Option (RegionVar × SymTy)) (pins : List MrPlace) (τ_er : SymTy) (a_er : ctx.carrier τ_er) : IProp GF :=
  match orig? with
  | some (r, ty_orig) => OwnWireOrigAt env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r 32 ty_orig pins τ_er a_er
  | none =>
    if !τ_er.hasBorrows then
      match env.resolve? τ_er with
      | some _ => OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket pins.head? (ticket 0) τ_er τ_er a_er ℓ_outer
      | none => match τ_er with | .tuple [] => iprop(emp) | _ => iprop(⌜False⌝)
    else iprop(⌜False⌝)

/-- Erasure-canonical wire slot predicate (`τ_slot` wrapped via `τ_slot.eraseSlotTy`). -/
noncomputable def OwnWireSlotRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan)
    (orig? : Option (RegionVar × SymTy)) (pins : List MrPlace) (τ_slot : SymTy) (a_slot : ctx.carrier τ_slot) : IProp GF :=
  OwnWireSlotResBody env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer orig? pins
    τ_slot.eraseSlotTy (cast (ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem τ_slot).symm) a_slot)

omit [LLBCBaseGS GF] in
private theorem oss_sigma_pred_eq {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (F : (e : SymTy) → ctx.carrier e → IProp GF)
    {e₁ e₂ : SymTy} (he : e₁ = e₂) {a₁ : ctx.carrier e₁} {a₂ : ctx.carrier e₂}
    (ha : HEq a₁ a₂) : F e₁ a₁ = F e₂ a₂ := by subst he; rw [eq_of_heq ha]

theorem OwnWireSlotRes_eraseSlotTy_congr {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan)
    (orig? : Option (RegionVar × SymTy)) (pins : List MrPlace)
    {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy) (a₁ : ctx.carrier τ₁) :
    OwnWireSlotRes env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer orig? pins τ₁ a₁ ⊢@{IProp GF}
      OwnWireSlotRes env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer orig? pins τ₂
        (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) := by
  unfold OwnWireSlotRes
  have hcast : HEq (cast (ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem τ₁).symm) a₁)
      (cast (ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem τ₂).symm) (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁)) :=
    (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
  rw [oss_sigma_pred_eq ctx (OwnWireSlotResBody env ctx bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer orig? pins) her hcast]

/-- Outer-place + nested-pointee ownership for borrow-bearing `.loan ℓ` (`env.resolve? τ = none`),
    preserving exact un-erased inner region variables on `ty_orig` and delegating directly to
    `OwnStateSpecs.ownNestedMutTargetValCore`. -/
noncomputable def OwnBorrowMutPointeePlace {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (ticket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ℓ : LLBC.Loan) (ty_orig τ : SymTy) (a_l1 : ctx.carrier τ) : IProp GF :=
  if he : τ.eraseSlotTy = ty_orig.eraseSlotTy then
    let a_orig : ctx.carrier ty_orig := cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_l1
    iprop(∃ (p_out : MrPlace) (mv_in : MrValue) (ty_mr : _root_.MiniRust.Ty) (pt : PointeeInfo),
      ⌜p_out.aligned = true ∧ ty_mr.layout? T = some pt.layout⌝ ∗
      ((L ℓ) ↦addr p_out) ∗ live_place_pts T pc.env p_out (.own 1) mv_in ty_mr ∗
      PlaceInboundsForTy T ty_mr p_out ∗
      ownNestedMutTargetValCore env ctx bridge opaqueSpec shrPool ticket γt (L ℓ) 32 ty_orig a_orig mv_in ty_mr (fun _ => 0))
  else iprop(⌜False⌝)

theorem OwnBorrowMutPointeePlace_congr_L {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (ticket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    {ℓ₁ ℓ₂ : LLBC.Loan} (ty_orig τ : SymTy) (a_l1 : ctx.carrier τ) (hL : L₁ ℓ₁ = L₂ ℓ₂) :
    OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L₁ γt shrPool ticket ℓ₁ ty_orig τ a_l1 =
      OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L₂ γt shrPool ticket ℓ₂ ty_orig τ a_l1 := by
  unfold OwnBorrowMutPointeePlace; simp only [hL]

theorem OwnBorrowMutPointeePlace_eraseSlotTy_congr {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (ticket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ℓ : LLBC.Loan) (ty_orig : SymTy) {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy) (a₁ : ctx.carrier τ₁) :
    OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L γt shrPool ticket ℓ ty_orig τ₁ a₁ ⊢@{IProp GF}
      OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L γt shrPool ticket ℓ ty_orig τ₂
        (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) := by
  unfold OwnBorrowMutPointeePlace
  by_cases he1 : τ₁.eraseSlotTy = ty_orig.eraseSlotTy
  · have he2 : τ₂.eraseSlotTy = ty_orig.eraseSlotTy := her.symm.trans he1
    simp only [he1, he2, ↓reduceDIte]
    have hcast : cast (ctx.carrier_eq_of_eraseSlotTy_eq he2) (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) =
        cast (ctx.carrier_eq_of_eraseSlotTy_eq he1) a₁ := by
      apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
    rw [hcast]
  · have hne2 : τ₂.eraseSlotTy ≠ ty_orig.eraseSlotTy := fun h => he1 (her.trans h)
    simp only [he1, hne2, ↓reduceDIte]; exact .rfl

/-- Unpack `OwnBorrowMutPointeePlace` into `OwnMutBindPlace` (`OwnStateSpecs.lean:L1566`). -/
theorem OwnBorrowMutPointeePlace_to_OwnMutBindPlace {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (ticket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (H_in : HiTyRel T GF Eff pc) (ℓ : LLBC.Loan) (ty_orig τ : SymTy) (a_l1 : ctx.carrier τ)
    (hres : env.resolve? ty_orig = none) :
    OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L γt shrPool ticket ℓ ty_orig τ a_l1 ⊢@{IProp GF}
      ∃ (p_out : MrPlace) (ty_mr : _root_.MiniRust.Ty) (pt : PointeeInfo),
        ⌜p_out.aligned = true ∧ ty_mr.layout? T = some pt.layout⌝ ∗
        OwnMutBindPlace env ctx bridge γt
          { innerTy := ty_orig, H_in := H_in, place := p_out, loan := L ℓ, ty_mr := ty_mr }
          τ a_l1 shrPool ticket opaqueSpec := by
  unfold OwnBorrowMutPointeePlace OwnMutBindPlace; dsimp only
  by_cases he : τ.eraseSlotTy = ty_orig.eraseSlotTy
  · simp only [he, ↓reduceDIte]
    iintro ⟨%p_out, %mv_in, %ty_mr, %pt, %⟨hal, hlay⟩, #Haddr, Hpts, #Hinb, Hcore⟩
    iexists p_out, ty_mr, pt; isplitr; · ipureintro; exact ⟨hal, hlay⟩
    split <;> rename_i h'
    · rw [hres] at h'; cases h'
    · iexists mv_in; isplitr; · ipureintro; exact hal
      iframe Haddr Hpts Hinb Hcore
  · simp only [he, ↓reduceDIte]; iintro %hf; exact False.elim hf

/-- Re-pack `OwnMutBindPlace` (`env.resolve? b.innerTy = none`) back into `OwnBorrowMutPointeePlace`. -/
theorem OwnMutBindPlace_to_OwnBorrowMutPointeePlace {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (ticket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (b : MutPlaceBind T GF Eff pc) (ℓ : LLBC.Loan) (pt : PointeeInfo)
    (τ : SymTy) (a_l1 : ctx.carrier τ)
    (hres : env.resolve? b.innerTy = none) (hloan : b.loan = L ℓ) (hlay : b.ty_mr.layout? T = some pt.layout) :
    OwnMutBindPlace env ctx bridge γt b τ a_l1 shrPool ticket opaqueSpec ⊢@{IProp GF}
      OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L γt shrPool ticket ℓ b.innerTy τ a_l1 := by
  unfold OwnMutBindPlace OwnBorrowMutPointeePlace
  split <;> rename_i h'
  · rw [hres] at h'; cases h'
  · by_cases he : τ.eraseSlotTy = b.innerTy.eraseSlotTy
    · simp only [he, ↓reduceDIte, hloan]
      iintro ⟨%mv_in, %hal, #Haddr, Hpts, #Hinb, Hcore⟩
      iexists b.place, mv_in, b.ty_mr, pt; isplitr; · ipureintro; exact ⟨hal, hlay⟩
      iframe Haddr Hpts Hinb Hcore
    · simp only [he, ↓reduceDIte]; exact .rfl

end SlotResCoreDefs

/-! ## Section 2: `CharonSlotResWit`, Default Instantiation, & State Transitions -/

section CharonSlotResWitSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Default concrete `SlotResMap` for `CharonSlotResWit` (reused at `init_empty` instead of `emp`). -/
noncomputable def charonDefaultSlotRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (placePin : BackSlotKey → List MrPlace) (wireOrig? : BackSlotKey → Option (RegionVar × SymTy))
    (loanOrig? : LLBC.Loan → Option SymTy)
    (shrPoolOf : BackSlotKey → RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicketOf : BackSlotKey → RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticketOf : BackSlotKey → Nat → MrPlace → IProp GF)
    (loanTicketOf : LLBC.Loan → RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (outerToPipeRes : LLBC.Loan → RegionVar → (τ : SymTy) → ctx.carrier τ → IProp GF)
    (wireOuterLoanOf : BackSlotKey → LLBC.Loan := fun _ => 0) : SlotResMap ctx GF := fun k τ a =>
  match k with
  | .edge _ _ _ => iprop(emp)
  | .outerToPipe o r => outerToPipeRes o r τ a
  | .loan ℓ =>
    match env.resolve? τ with
    | some _ => iprop(emp)
    | none =>
      if ossIsSliceOrArray τ then iprop(emp)
      else match loanOrig? ℓ with
        | some ty_orig => OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L γt (shrPoolOf (.loan ℓ)) (loanTicketOf ℓ) ℓ ty_orig τ a
        | none => iprop(emp)
  | .loanInner o r =>
    OwnWireSlotRes env ctx bridge opaqueSpec γt (shrPoolOf (.loanInner o r))
      (subTicketOf (.loanInner o r)) (ticketOf (.loanInner o r)) (wireOuterLoanOf (.loanInner o r))
      (wireOrig? (.loanInner o r)) (placePin (.loanInner o r)) τ a
  | .proj σ r =>
    OwnWireSlotRes env ctx bridge opaqueSpec γt (shrPoolOf (.proj σ r))
      (subTicketOf (.proj σ r)) (ticketOf (.proj σ r)) (wireOuterLoanOf (.proj σ r))
      (wireOrig? (.proj σ r)) (placePin (.proj σ r)) τ a

/-- Witness bundle characterizing `slotRes : SlotResMap ctx GF` across all 5 `BackSlotKey` shapes. -/
structure CharonSlotResWit {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) : Type 2 where
  placePin        : BackSlotKey → List MrPlace
  wireOrig?       : BackSlotKey → Option (RegionVar × SymTy)
  loanOrig?       : LLBC.Loan → Option SymTy
  wireOuterLoanOf : BackSlotKey → LLBC.Loan := fun _ => 0
  opaqueSpec      : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty
  shrPoolOf       : BackSlotKey → RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ _ => []
  subTicketOf     : BackSlotKey → RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ _ => iprop(emp)
  ticketOf        : BackSlotKey → Nat → MrPlace → IProp GF := fun _ _ _ => iprop(emp)
  loanTicketOf    : LLBC.Loan → RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ _ => iprop(emp)
  edge_emp        : ∀ p c i τ a, slotRes (.edge p c i) τ a ⊣⊢@{IProp GF} iprop(emp)
  loan_some_emp   : ∀ ℓ τ H, env.resolve? τ = some H → ∀ a, slotRes (.loan ℓ) τ a ⊣⊢@{IProp GF} iprop(emp)
  loan_none_equiv : ∀ ℓ τ a, env.resolve? τ = none → ossIsSliceOrArray τ = false →
    slotRes (.loan ℓ) τ a ⊣⊢@{IProp GF}
      match loanOrig? ℓ with
      | some ty_orig => OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L γt (shrPoolOf (.loan ℓ)) (loanTicketOf ℓ) ℓ ty_orig τ a
      | none => iprop(emp)
  loan_slice_emp : ∀ ℓ τ a, env.resolve? τ = none → ossIsSliceOrArray τ = true → slotRes (.loan ℓ) τ a ⊣⊢@{IProp GF} iprop(emp)
  wire_equiv : ∀ o r τ a, slotRes (.loanInner o r) τ a ⊣⊢@{IProp GF}
    OwnWireSlotRes env ctx bridge opaqueSpec γt (shrPoolOf (.loanInner o r))
      (subTicketOf (.loanInner o r)) (ticketOf (.loanInner o r)) (wireOuterLoanOf (.loanInner o r))
      (wireOrig? (.loanInner o r)) (placePin (.loanInner o r)) τ a
  proj_equiv : ∀ σ r τ a, slotRes (.proj σ r) τ a ⊣⊢@{IProp GF}
    OwnWireSlotRes env ctx bridge opaqueSpec γt (shrPoolOf (.proj σ r))
      (subTicketOf (.proj σ r)) (ticketOf (.proj σ r)) (wireOuterLoanOf (.proj σ r))
      (wireOrig? (.proj σ r)) (placePin (.proj σ r)) τ a
  outerToPipe_erased : ∀ o r τ₁ τ₂ (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy) (a₁ : ctx.carrier τ₁),
    slotRes (.outerToPipe o r) τ₁ a₁ ⊢@{IProp GF} slotRes (.outerToPipe o r) τ₂ (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁)

/-- Clean `SlotResEraseCoherent` derived directly from `CharonSlotResWit`. -/
theorem CharonSlotResWit.slotResEraseCoherent {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (hEnv : HiEnvEraseCoherent env ctx bridge)
    (U : LLBC.Loan → Option Nat) (activeLoan : LLBC.Loan → Prop) :
    SlotResEraseCoherent ctx slotRes L U activeLoan := by
  refine ⟨fun k τ₁ τ₂ _ heq her a₁ => ?_, fun ℓ e₁ e₂ len _ _ _ a₁ a₂ _ _ _ => ?_⟩
  · cases k with
    | edge p c i => exact (w.edge_emp p c i τ₁ a₁).1.trans (w.edge_emp p c i τ₂ _).2
    | outerToPipe o r => exact w.outerToPipe_erased o r τ₁ τ₂ her a₁
    | loanInner o r =>
      exact (w.wire_equiv o r τ₁ a₁).1.trans ((OwnWireSlotRes_eraseSlotTy_congr env ctx bridge w.opaqueSpec γt
        (w.shrPoolOf (.loanInner o r)) (w.subTicketOf (.loanInner o r)) (w.ticketOf (.loanInner o r))
        (w.wireOuterLoanOf (.loanInner o r)) (w.wireOrig? (.loanInner o r)) (w.placePin (.loanInner o r)) her a₁).trans
        (w.wire_equiv o r τ₂ _).2)
    | proj σ r =>
      exact (w.proj_equiv σ r τ₁ a₁).1.trans ((OwnWireSlotRes_eraseSlotTy_congr env ctx bridge w.opaqueSpec γt
        (w.shrPoolOf (.proj σ r)) (w.subTicketOf (.proj σ r)) (w.ticketOf (.proj σ r))
        (w.wireOuterLoanOf (.proj σ r)) (w.wireOrig? (.proj σ r)) (w.placePin (.proj σ r)) her a₁).trans
        (w.proj_equiv σ r τ₂ _).2)
    | loan ℓ =>
      have heq' := heq ℓ rfl; have hres_eq := (hEnv heq' her).1
      have hso_eq := ossIsSliceOrArray_eqUpToRegions τ₁ τ₂ heq'
      cases hr1 : env.resolve? τ₁ with
      | some H₁ => exact (w.loan_some_emp ℓ τ₁ H₁ hr1 a₁).1.trans (w.loan_some_emp ℓ τ₂ H₁ (hres_eq ▸ hr1) _).2
      | none =>
        have hr2 : env.resolve? τ₂ = none := hres_eq ▸ hr1
        cases hs1 : ossIsSliceOrArray τ₁ with
        | true => exact (w.loan_slice_emp ℓ τ₁ a₁ hr1 hs1).1.trans (w.loan_slice_emp ℓ τ₂ _ hr2 (hso_eq ▸ hs1)).2
        | false =>
          refine (w.loan_none_equiv ℓ τ₁ a₁ hr1 hs1).1.trans (.trans ?_ (w.loan_none_equiv ℓ τ₂ _ hr2 (hso_eq ▸ hs1)).2)
          cases w.loanOrig? ℓ with
          | none => exact .rfl
          | some ty_orig =>
            exact OwnBorrowMutPointeePlace_eraseSlotTy_congr env ctx bridge w.opaqueSpec L γt
              (w.shrPoolOf (.loan ℓ)) (w.loanTicketOf ℓ) ℓ ty_orig her a₁
  · have hpre : slotRes (.loan ℓ) (.slice e₁) a₁ ⊢@{IProp GF} iprop(emp) := by
      cases hr1 : env.resolve? (.slice e₁) with
      | some H₁ => exact (w.loan_some_emp ℓ (.slice e₁) H₁ hr1 a₁).1
      | none => exact (w.loan_slice_emp ℓ (.slice e₁) a₁ hr1 rfl).1
    have hpost : iprop(emp) ⊢@{IProp GF} slotRes (.loan ℓ) (.array e₂ len) a₂ := by
      cases hr2 : env.resolve? (.array e₂ len) with
      | some H₂ => exact (w.loan_some_emp ℓ (.array e₂ len) H₂ hr2 a₂).2
      | none => exact (w.loan_slice_emp ℓ (.array e₂ len) a₂ hr2 rfl).2
    exact hpre.trans hpost

private def ossEmptyPins : BackSlotKey → List MrPlace := fun _ => []
private def ossEmptyWireOrig? : BackSlotKey → Option (RegionVar × SymTy) := fun _ => none
private def ossEmptyLoanOrig? : LLBC.Loan → Option SymTy := fun _ => none
private def ossEmptyWireOuterLoanOf : BackSlotKey → LLBC.Loan := fun _ => 0
private def ossEmptyShrPoolOf : BackSlotKey → RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ _ => []
private def ossEmptySubTicketOf : BackSlotKey → RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ _ => iprop(emp)
private def ossEmptyTicketOf : BackSlotKey → Nat → MrPlace → IProp GF := fun _ _ _ => iprop(emp)
private def ossEmptyLoanTicketOf : LLBC.Loan → RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ _ => iprop(emp)
private def ossEmptyOuterToPipeRes {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
    LLBC.Loan → RegionVar → (τ : SymTy) → ctx.carrier τ → IProp GF := fun _ _ _ _ => iprop(emp)

/-- Default empty `CharonSlotResWit` for `charonDefaultSlotRes` (`init_empty`). -/
noncomputable def charonDefaultSlotRes_wit {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) :
    CharonSlotResWit env ctx bridge L γt
      (charonDefaultSlotRes env ctx bridge OpaqueBorrowAdtSpec.empty L γt
        ossEmptyPins ossEmptyWireOrig? ossEmptyLoanOrig? ossEmptyShrPoolOf ossEmptySubTicketOf
        ossEmptyTicketOf ossEmptyLoanTicketOf (ossEmptyOuterToPipeRes ctx) ossEmptyWireOuterLoanOf) where
  placePin := ossEmptyPins; wireOrig? := ossEmptyWireOrig?; loanOrig? := ossEmptyLoanOrig?
  wireOuterLoanOf := ossEmptyWireOuterLoanOf; opaqueSpec := OpaqueBorrowAdtSpec.empty
  shrPoolOf := ossEmptyShrPoolOf; subTicketOf := ossEmptySubTicketOf
  ticketOf := ossEmptyTicketOf; loanTicketOf := ossEmptyLoanTicketOf
  edge_emp := fun _ _ _ _ _ => ⟨.rfl, .rfl⟩
  loan_some_emp := fun _ _ _ hr _ => by dsimp only [charonDefaultSlotRes]; rw [hr]; exact ⟨.rfl, .rfl⟩
  loan_none_equiv := fun _ _ _ hnone hns => by
    dsimp only [charonDefaultSlotRes]; rw [hnone]; dsimp only; rw [hns]
    simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨.rfl, .rfl⟩
  loan_slice_emp := fun _ _ _ hnone hs => by
    dsimp only [charonDefaultSlotRes]; rw [hnone]; dsimp only; rw [hs]; simp only [↓reduceIte]; exact ⟨.rfl, .rfl⟩
  wire_equiv := fun _ _ _ _ => ⟨.rfl, .rfl⟩
  proj_equiv := fun _ _ _ _ => ⟨.rfl, .rfl⟩
  outerToPipe_erased := fun _ _ _ _ _ _ => .rfl

/-- Empty-state `CharonSlotResWit` + `SlotResEraseCoherent` (`init_empty`). -/
theorem charonDefaultSlotRes_wit_and_coh {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (hEnv : HiEnvEraseCoherent env ctx bridge) (U : LLBC.Loan → Option Nat) (activeLoan : LLBC.Loan → Prop) :
    let sr := charonDefaultSlotRes env ctx bridge OpaqueBorrowAdtSpec.empty L γt
      ossEmptyPins ossEmptyWireOrig? ossEmptyLoanOrig? ossEmptyShrPoolOf ossEmptySubTicketOf
      ossEmptyTicketOf ossEmptyLoanTicketOf (ossEmptyOuterToPipeRes ctx) ossEmptyWireOuterLoanOf
    ∃ _w : CharonSlotResWit env ctx bridge L γt sr, SlotResEraseCoherent ctx sr L U activeLoan :=
  ⟨charonDefaultSlotRes_wit env ctx bridge L γt,
   (charonDefaultSlotRes_wit env ctx bridge L γt).slotResEraseCoherent hEnv U activeLoan⟩

/-- Transport `CharonSlotResWit` from `L` to `L'` on the exact same `slotRes` whenever `L'` agrees
    with `L` on all loans `ℓ` where `w.loanOrig? ℓ ≠ none`. -/
def CharonSlotResWit.congr_L {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (hL : ∀ ℓ ty_orig, w.loanOrig? ℓ = some ty_orig → L' ℓ = L ℓ) :
    CharonSlotResWit env ctx bridge L' γt slotRes :=
  { w with
    loan_none_equiv := fun ℓ τ a hnone hns => by
      have h0 := w.loan_none_equiv ℓ τ a hnone hns
      cases hlo : w.loanOrig? ℓ with
      | none => rw [hlo] at h0; exact h0
      | some ty_orig =>
        rw [hlo] at h0; dsimp only at h0 ⊢
        rw [OwnBorrowMutPointeePlace_congr_L env ctx bridge w.opaqueSpec γt (w.shrPoolOf (.loan ℓ))
          (w.loanTicketOf ℓ) ty_orig τ a (hL ℓ ty_orig hlo)]
        exact h0 }

/-- Update `slotRes` at a single borrow-bearing `.loan ℓ₀` key while leaving all other keys untouched. -/
noncomputable def SlotResMap.setLoanOrig {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (ℓ₀ : LLBC.Loan) (ty_orig? : Option SymTy)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (loanTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp)) :
    SlotResMap ctx GF := fun k τ a =>
  match k with
  | .loan ℓ =>
    if ℓ == ℓ₀ then
      match env.resolve? τ with
      | some _ => iprop(emp)
      | none =>
        if ossIsSliceOrArray τ then iprop(emp)
        else match ty_orig? with
          | some ty_orig => OwnBorrowMutPointeePlace env ctx bridge opaqueSpec L γt shrPool loanTk ℓ ty_orig τ a
          | none => iprop(emp)
    else slotRes (.loan ℓ) τ a
  | k => slotRes k τ a

/-- Update `CharonSlotResWit` when setting or clearing `loanOrig? ℓ₀` via `SlotResMap.setLoanOrig`. -/
noncomputable def CharonSlotResWit.setLoanOrig {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (ℓ₀ : LLBC.Loan) (ty_orig? : Option SymTy)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (loanTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp)) :
    CharonSlotResWit env ctx bridge L γt
      (SlotResMap.setLoanOrig env ctx bridge w.opaqueSpec L γt slotRes ℓ₀ ty_orig? shrPool loanTk) where
  placePin := w.placePin; wireOrig? := w.wireOrig?; wireOuterLoanOf := w.wireOuterLoanOf
  loanOrig? := fun ℓ => if ℓ == ℓ₀ then ty_orig? else w.loanOrig? ℓ
  opaqueSpec := w.opaqueSpec; subTicketOf := w.subTicketOf; ticketOf := w.ticketOf
  shrPoolOf := fun k => if k == .loan ℓ₀ then shrPool else w.shrPoolOf k
  loanTicketOf := fun ℓ => if ℓ == ℓ₀ then loanTk else w.loanTicketOf ℓ
  edge_emp := w.edge_emp; outerToPipe_erased := w.outerToPipe_erased
  loan_some_emp := fun ℓ τ H hr a => by
    dsimp only [SlotResMap.setLoanOrig]
    by_cases h : ℓ = ℓ₀
    · subst h; simp [hr]
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]; exact w.loan_some_emp ℓ τ H hr a
  loan_none_equiv := fun ℓ τ a hnone hns => by
    dsimp only [SlotResMap.setLoanOrig]
    by_cases h : ℓ = ℓ₀
    · subst h; simp [hnone, hns]
    · have hk : (BackSlotKey.loan ℓ == BackSlotKey.loan ℓ₀) = false :=
        Bool.eq_false_iff.mpr fun hc => h (BackSlotKey.loan.inj (beq_iff_eq.mp hc))
      simp only [beq_false_of_ne h, hk, Bool.false_eq_true, ↓reduceIte]; exact w.loan_none_equiv ℓ τ a hnone hns
  loan_slice_emp := fun ℓ τ a hnone hs => by
    dsimp only [SlotResMap.setLoanOrig]
    by_cases h : ℓ = ℓ₀
    · subst h; simp [hnone, hs]
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]; exact w.loan_slice_emp ℓ τ a hnone hs
  wire_equiv := fun o r τ a => by dsimp only [SlotResMap.setLoanOrig]; simpa using w.wire_equiv o r τ a
  proj_equiv := fun σ r τ a => by dsimp only [SlotResMap.setLoanOrig]; simpa using w.proj_equiv σ r τ a

private def ossIsWireOrProjKey : BackSlotKey → Bool | .loanInner _ _ | .proj _ _ => true | _ => false

/-- Update `slotRes` at a single wire/projector key `k₀` (`.loanInner o r` or `.proj σ r`). -/
noncomputable def SlotResMap.setWirePin {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (k₀ : BackSlotKey)
    (pins : List MrPlace) (orig? : Option (RegionVar × SymTy)) (ℓ_outer : LLBC.Loan := 0)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (subTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp))
    (tk : Nat → MrPlace → IProp GF := fun _ _ => iprop(emp)) : SlotResMap ctx GF := fun k τ a =>
  if ossIsWireOrProjKey k && k == k₀ then
    OwnWireSlotRes env ctx bridge opaqueSpec γt shrPool subTk tk ℓ_outer orig? pins τ a
  else slotRes k τ a

/-- Update `CharonSlotResWit` when minting or retargeting wire/projector pins via `SlotResMap.setWirePin`. -/
noncomputable def CharonSlotResWit.setWirePin {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (k₀ : BackSlotKey) (pins : List MrPlace) (orig? : Option (RegionVar × SymTy)) (ℓ_outer : LLBC.Loan := 0)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (subTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp))
    (tk : Nat → MrPlace → IProp GF := fun _ _ => iprop(emp)) :
    CharonSlotResWit env ctx bridge L γt
      (SlotResMap.setWirePin env ctx bridge w.opaqueSpec γt slotRes k₀ pins orig? ℓ_outer shrPool subTk tk) where
  placePin := fun k => if ossIsWireOrProjKey k && k == k₀ then pins else w.placePin k
  wireOrig? := fun k => if ossIsWireOrProjKey k && k == k₀ then orig? else w.wireOrig? k
  loanOrig? := w.loanOrig?; opaqueSpec := w.opaqueSpec; loanTicketOf := w.loanTicketOf
  wireOuterLoanOf := fun k => if ossIsWireOrProjKey k && k == k₀ then ℓ_outer else w.wireOuterLoanOf k
  shrPoolOf := fun k => if ossIsWireOrProjKey k && k == k₀ then shrPool else w.shrPoolOf k
  subTicketOf := fun k => if ossIsWireOrProjKey k && k == k₀ then subTk else w.subTicketOf k
  ticketOf := fun k => if ossIsWireOrProjKey k && k == k₀ then tk else w.ticketOf k
  edge_emp := w.edge_emp; loan_some_emp := w.loan_some_emp; loan_none_equiv := w.loan_none_equiv
  loan_slice_emp := w.loan_slice_emp; outerToPipe_erased := w.outerToPipe_erased
  wire_equiv := fun o r τ a => by
    dsimp only [SlotResMap.setWirePin, ossIsWireOrProjKey]
    by_cases h : (BackSlotKey.loanInner o r == k₀) = true
    · simp [h]
    · simp only [Bool.true_and, Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact w.wire_equiv o r τ a
  proj_equiv := fun σ r τ a => by
    dsimp only [SlotResMap.setWirePin, ossIsWireOrProjKey]
    by_cases h : (BackSlotKey.proj σ r == k₀) = true
    · simp [h]
    · simp only [Bool.true_and, Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact w.proj_equiv σ r τ a

private def CharonSlotResWit.precompKey {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes slotRes' : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (remap : BackSlotKey → BackSlotKey) (swLoan : LLBC.Loan → LLBC.Loan)
    (heq : ∀ k τ a, slotRes' k τ a = slotRes (remap k) τ a)
    (hedge : ∀ p c i, remap (.edge p c i) = .edge p c i)
    (hloan : ∀ ℓ, remap (.loan ℓ) = .loan (swLoan ℓ))
    (hwire : ∀ o r, ∃ o', remap (.loanInner o r) = .loanInner o' r)
    (hproj : ∀ σ r, (∃ σ', remap (.proj σ r) = .proj σ' r) ∨ (∃ o', remap (.proj σ r) = .loanInner o' r))
    (hpipe : ∀ o r, ∃ o', remap (.outerToPipe o r) = .outerToPipe o' r) :
    CharonSlotResWit env ctx bridge (fun ℓ => L (swLoan ℓ)) γt slotRes' where
  placePin := fun k => w.placePin (remap k)
  wireOrig? := fun k => w.wireOrig? (remap k)
  loanOrig? := fun ℓ => w.loanOrig? (swLoan ℓ)
  wireOuterLoanOf := fun k => w.wireOuterLoanOf (remap k)
  opaqueSpec := w.opaqueSpec
  shrPoolOf := fun k => w.shrPoolOf (remap k)
  subTicketOf := fun k => w.subTicketOf (remap k)
  ticketOf := fun k => w.ticketOf (remap k)
  loanTicketOf := fun ℓ => w.loanTicketOf (swLoan ℓ)
  edge_emp := fun p c i τ a => by rw [heq, hedge]; exact w.edge_emp p c i τ a
  loan_some_emp := fun ℓ τ H hr a => by rw [heq, hloan]; exact w.loan_some_emp (swLoan ℓ) τ H hr a
  loan_none_equiv := fun ℓ τ a hnone hns => by
    rw [heq, hloan]; have h0 := w.loan_none_equiv (swLoan ℓ) τ a hnone hns
    cases hlo : w.loanOrig? (swLoan ℓ) with
    | none => rw [hlo] at h0; exact h0
    | some ty_orig =>
      rw [hlo] at h0; dsimp only at h0 ⊢
      rw [OwnBorrowMutPointeePlace_congr_L env ctx bridge w.opaqueSpec γt
        (w.shrPoolOf (.loan (swLoan ℓ))) (w.loanTicketOf (swLoan ℓ)) ty_orig τ a rfl]
      exact h0
  loan_slice_emp := fun ℓ τ a hnone hs => by rw [heq, hloan]; exact w.loan_slice_emp (swLoan ℓ) τ a hnone hs
  wire_equiv := fun o r τ a => by obtain ⟨o', ho⟩ := hwire o r; rw [heq]; simp only [ho]; exact w.wire_equiv o' r τ a
  proj_equiv := fun σ r τ a => by
    rw [heq]; rcases hproj σ r with ⟨σ', hσ⟩ | ⟨o', ho⟩
    · simp only [hσ]; exact w.proj_equiv σ' r τ a
    · simp only [ho]; exact w.wire_equiv o' r τ a
  outerToPipe_erased := fun o r τ₁ τ₂ her a₁ => by
    obtain ⟨o', ho⟩ := hpipe o r; rw [heq, heq, ho]; exact w.outerToPipe_erased o' r τ₁ τ₂ her a₁

/-- Transport `CharonSlotResWit` across `slotRes.precomp (BackSlotKey.swapLoan ℓ₁ ℓ₂)`. -/
def CharonSlotResWit.swapLoan {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (ℓ₁ ℓ₂ : LLBC.Loan) :
    let sw := fun ℓ : LLBC.Loan => if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ
    CharonSlotResWit env ctx bridge (fun ℓ => L (sw ℓ)) γt (slotRes.precomp (BackSlotKey.swapLoan ℓ₁ ℓ₂)) :=
  w.precompKey (BackSlotKey.swapLoan ℓ₁ ℓ₂) (fun ℓ => if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => Or.inl ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)

/-- Transport `CharonSlotResWit` across `slotRes.precomp (BackSlotKey.swapLoanKeepInner ℓ₁ ℓ₂)`. -/
def CharonSlotResWit.swapLoanKeepInner {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (ℓ₁ ℓ₂ : LLBC.Loan) :
    let sw := fun ℓ : LLBC.Loan => if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ
    CharonSlotResWit env ctx bridge (fun ℓ => L (sw ℓ)) γt (slotRes.precomp (BackSlotKey.swapLoanKeepInner ℓ₁ ℓ₂)) :=
  w.precompKey (BackSlotKey.swapLoanKeepInner ℓ₁ ℓ₂) (fun ℓ => if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => Or.inl ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)

/-- Transport `CharonSlotResWit` across `slotRes.precomp (BackSlotKey.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂)`. -/
def CharonSlotResWit.swapLoanInnerAndOuterPipeOnly {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (ℓ₁ ℓ₂ : LLBC.Loan) :
    CharonSlotResWit env ctx bridge L γt (slotRes.precomp (BackSlotKey.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂)) :=
  w.precompKey (BackSlotKey.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂) id
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => Or.inl ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)

/-- Transport `CharonSlotResWit` across `slotRes.precomp (BackSlotKey.swapSym σ_new σ_old)`. -/
def CharonSlotResWit.swapSym {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (σ_new σ_old : SymId) :
    CharonSlotResWit env ctx bridge L γt (slotRes.precomp (BackSlotKey.swapSym σ_new σ_old)) :=
  w.precompKey (BackSlotKey.swapSym σ_new σ_old) id
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => Or.inl ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)

/-- Post-`endAbsDag` `SlotResMap` shape (reducible alias definitionally equal to
    `OwnStateDagEnd.dagEnd_slotRes'`). -/
noncomputable abbrev ossEndAbsSlotRes {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (slotRes : SlotResMap ctx GF) (innerOrigin : LLBC.Loan → LLBC.Loan)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) : SlotResMap ctx GF := fun k τ a =>
  match k with
  | .proj σ r =>
    match outSyms.find? (fun os => os.2.2.hasBorrows && (os.2.1 == σ)) with
    | some os => slotRes (.loanInner (innerOrigin os.1) r) τ a
    | none => slotRes (.proj σ r) τ a
  | _ => slotRes k τ a

/-- Transport `CharonSlotResWit` across `dagEnd_slotRes' slotRes innerOrigin outSyms`
    (or any `slotRes'` definitionally/propositionally equal to `ossEndAbsSlotRes`). -/
def CharonSlotResWit.endAbsDag {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (innerOrigin : LLBC.Loan → LLBC.Loan) (outSyms : List (LLBC.Loan × SymId × SymTy))
    (slotRes' : SlotResMap ctx GF := ossEndAbsSlotRes slotRes innerOrigin outSyms)
    (hslot : slotRes' = ossEndAbsSlotRes slotRes innerOrigin outSyms := by rfl) :
    CharonSlotResWit env ctx bridge L γt slotRes' :=
  let remap : BackSlotKey → BackSlotKey := fun k =>
    match k with
    | .proj σ r =>
      match outSyms.find? (fun os => os.2.2.hasBorrows && (os.2.1 == σ)) with
      | some os => .loanInner (innerOrigin os.1) r
      | none => .proj σ r
    | _ => k
  w.precompKey remap id
    (fun k _ _ => by rw [hslot]; cases k with | proj σ r => dsimp only [ossEndAbsSlotRes, remap]; cases outSyms.find? _ <;> rfl | _ => rfl)
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => ⟨_, rfl⟩)
    (fun σ r => by
      dsimp only [remap]
      cases outSyms.find? _ with
      | none => exact Or.inl ⟨_, rfl⟩
      | some _ => exact Or.inr ⟨_, rfl⟩)
    (fun _ _ => ⟨_, rfl⟩)

/-- Partial left-inverse of an injective origin permutation `sw : LLBC.Loan → LLBC.Loan`. -/
private noncomputable def ossInvLoan (sw : LLBC.Loan → LLBC.Loan) (o' : LLBC.Loan) : Option LLBC.Loan :=
  open Classical in if h : ∃ o, sw o = o' then some (Classical.choose h) else none

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ossInvLoan_apply {sw : LLBC.Loan → LLBC.Loan} (hinj : Function.Injective sw) (o : LLBC.Loan) :
    ossInvLoan sw (sw o) = some o := by
  have hex : ∃ x, sw x = sw o := ⟨o, rfl⟩
  unfold ossInvLoan; simp only [hex, ↓reduceDIte, Option.some.injEq]; exact hinj (Classical.choose_spec hex)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_absKeys_shape (A : RegionAbs) :
    ∀ p ∈ absInKeys A ++ absOutKeys A,
      (∃ ℓ, p.1 = .loan ℓ ∧ A.containsLoan ℓ = true) ∨ (∃ σ r, p.1 = .proj σ r) := by
  intro p hp; simp only [absInKeys, absOutKeys, List.mem_append, List.mem_flatMap] at hp
  rcases hp with ⟨e, he, hpe⟩ | ⟨e, he, hpe⟩
  · cases e with
    | loanMut ℓ _ =>
      simp only [absInKeysOfEntry, List.mem_cons, List.not_mem_nil, _root_.or_false] at hpe; subst hpe
      exact Or.inl ⟨ℓ, rfl, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩⟩
    | projLoans σ _ _ =>
      simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
    | symProj σ _ _ isLoan =>
      cases isLoan <;> simp only [absInKeysOfEntry, List.not_mem_nil, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
    | _ => simp [absInKeysOfEntry] at hpe
  · cases e with
    | borrowMut ℓ _ =>
      simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hpe; rcases hpe with ⟨_, _, rfl⟩
      exact Or.inl ⟨ℓ, rfl, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩⟩
    | projBorrows σ _ _ =>
      simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
    | symProj σ _ _ isLoan =>
      cases isLoan <;> simp only [absOutKeysOfEntry, List.not_mem_nil, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨r, _, _, _, rfl⟩; exact Or.inr ⟨σ, r, rfl⟩
    | _ => simp [absOutKeysOfEntry] at hpe

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_bigSepL_mono_mem {α : Type _} {Φ Ψ : α → IProp GF} {xs : List α}
    (h : ∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) : ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x) := by
  apply BigSepL.bigSepL_mono; intro _ x hx; exact h x (List.mem_of_getElem? hx)

/-- Transport `InterpAbsDag` across `SlotResMap.setLoanOrig` for any fresh/unreferenced loan `ℓ₀`
    (`∀ A ∈ Ω.abs, A.containsLoan ℓ₀ = false`). -/
theorem InterpAbsDag_setLoanOrig_wit {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (ℓ₀ : LLBC.Loan) (ty_orig? : Option SymTy)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (loanTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp))
    (hfr_abs : ∀ A ∈ Ω.abs, A.containsLoan ℓ₀ = false) :
    let sr' := SlotResMap.setLoanOrig env ctx bridge w.opaqueSpec L γt slotRes ℓ₀ ty_orig? shrPool loanTk
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ⌜∃ w' : CharonSlotResWit env ctx bridge L γt sr',
        w'.loanOrig? ℓ₀ = ty_orig? ∧ (∀ ℓ, ℓ ≠ ℓ₀ → w'.loanOrig? ℓ = w.loanOrig? ℓ) ∧
        w'.placePin = w.placePin ∧ w'.wireOrig? = w.wireOrig?⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt sr' U ectx edges F_abs Ω env_exec := by
  intro sr'; let w' := w.setLoanOrig ℓ₀ ty_orig? shrPool loanTk
  unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, _, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
  isplitr
  · ipureintro; exact ⟨w', by simp [w', CharonSlotResWit.setLoanOrig],
      fun ℓ hne => by simp [w', CharonSlotResWit.setLoanOrig, hne], rfl, rfl⟩
  isplitr
  · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh, hmut, w'.slotResEraseCoherent hEnv U (· ∈ Ω.allLoans), hfr, hio, hwire_u, hret_u⟩
  iapply (oss_bigSepL_mono_mem fun A hA =>
    (OwnAbsDagEntry_congr_slotRes (slotRes₁ := slotRes) (slotRes₂ := sr') fun p hp a => by
      have hne : p.1 ≠ .loan ℓ₀ := fun hEq => by
        simp only [List.mem_append] at hp; rcases hp with ((hp1 | hp2) | hp3) | hp4
        · rcases oss_absKeys_shape A p (List.mem_append_left _ hp1) with ⟨ℓ, hk, hcl⟩ | ⟨_, _, hk⟩
          · rw [hEq] at hk; injection hk with hℓ; subst hℓ; rw [hfr_abs A hA] at hcl; cases hcl
          · rw [hEq] at hk; cases hk
        · simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp2
          rcases hp2 with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hEq
        · rcases oss_absKeys_shape A p (List.mem_append_right _ hp3) with ⟨ℓ, hk, hcl⟩ | ⟨_, _, hk⟩
          · rw [hEq] at hk; injection hk with hℓ; subst hℓ; rw [hfr_abs A hA] at hcl; cases hcl
          · rw [hEq] at hk; cases hk
        · simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp4
          rcases hp4 with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hEq
      have hsr_eq : slotRes p.1 p.2 a = sr' p.1 p.2 a := by
        cases hk : p.1 with
        | loan ℓ => have hℓ : ℓ ≠ ℓ₀ := fun h => hne (hk ▸ h ▸ rfl); dsimp only [sr', SlotResMap.setLoanOrig]; simp [hℓ]
        | _ => rfl
      rw [hsr_eq]; exact .rfl).1)
  iexact Hlist

/-- Transport `InterpAbsDag` across `SlotResMap.setWirePin` for any fresh/unreferenced wire key `k₀`. -/
theorem InterpAbsDag_setWirePin_wit {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (k₀ : BackSlotKey) (pins : List MrPlace) (orig? : Option (RegionVar × SymTy)) (ℓ_outer : LLBC.Loan := 0)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (subTk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp))
    (tk : Nat → MrPlace → IProp GF := fun _ _ => iprop(emp)) (hwk : ossIsWireOrProjKey k₀ = true)
    (hfr_k : ∀ A ∈ Ω.abs, ∀ τ, (k₀, τ) ∉ absInKeys A ++ ectx.inWiresOf A.id ++ absOutKeys A ++ ectx.outWiresOf A.id) :
    let sr' := SlotResMap.setWirePin env ctx bridge w.opaqueSpec γt slotRes k₀ pins orig? ℓ_outer shrPool subTk tk
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ⌜∃ w' : CharonSlotResWit env ctx bridge L γt sr',
        w'.loanOrig? = w.loanOrig? ∧ w'.placePin k₀ = pins ∧ w'.wireOrig? k₀ = orig? ∧
        w'.wireOuterLoanOf k₀ = ℓ_outer ∧
        (∀ k, k ≠ k₀ → w'.placePin k = w.placePin k ∧ w'.wireOrig? k = w.wireOrig? k ∧
          w'.wireOuterLoanOf k = w.wireOuterLoanOf k)⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt sr' U ectx edges F_abs Ω env_exec := by
  intro sr'; let w' := w.setWirePin k₀ pins orig? ℓ_outer shrPool subTk tk
  unfold InterpAbsDag; iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, _, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
  isplitr
  · ipureintro; exact ⟨w', rfl, by simp [w', CharonSlotResWit.setWirePin, hwk],
      by simp [w', CharonSlotResWit.setWirePin, hwk], by simp [w', CharonSlotResWit.setWirePin, hwk],
      fun k hne => by simp [w', CharonSlotResWit.setWirePin, hne]⟩
  isplitr
  · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh, hmut, w'.slotResEraseCoherent hEnv U (· ∈ Ω.allLoans), hfr, hio, hwire_u, hret_u⟩
  iapply (oss_bigSepL_mono_mem fun A hA =>
    (OwnAbsDagEntry_congr_slotRes (slotRes₁ := slotRes) (slotRes₂ := sr') fun p hp a => by
      have hne : p.1 ≠ k₀ := fun hEq => hfr_k A hA p.2 (by rw [← hEq]; exact hp)
      have hsr_eq : slotRes p.1 p.2 a = sr' p.1 p.2 a := by dsimp only [sr', SlotResMap.setWirePin]; simp [hne]
      rw [hsr_eq]; exact .rfl).1)
  iexact Hlist

private noncomputable def ossInvSlotResMap {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (loanMap : LLBC.Loan → Option LLBC.Loan)
    (sw : LLBC.Loan → LLBC.Loan) : SlotResMap ctx GF := fun k τ a =>
  match k with
  | .edge _ _ _ => iprop(emp)
  | .proj σ r => slotRes (.proj σ r) τ a
  | .loan k => match loanMap k with | some k₀ => slotRes (.loan k₀) τ a | none => iprop(emp)
  | .loanInner o' r =>
    match ossInvLoan sw o' with
    | some o => slotRes (.loanInner o r) τ a
    | none => OwnWireSlotRes env ctx bridge opaqueSpec γt (fun _ => []) (fun _ _ _ _ => iprop(emp)) (fun _ _ => iprop(emp)) 0 none [] τ a
  | .outerToPipe o' r => match ossInvLoan sw o' with | some o => slotRes (.outerToPipe o r) τ a | none => iprop(emp)

private noncomputable def ossInvSlotResWit {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {L L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (loanMap : LLBC.Loan → Option LLBC.Loan) (sw : LLBC.Loan → LLBC.Loan)
    (hL_map : ∀ k k₀, loanMap k = some k₀ → L' k = L k₀) :
    CharonSlotResWit env ctx bridge L' γt
      (ossInvSlotResMap env ctx bridge w.opaqueSpec γt slotRes loanMap sw) where
  placePin := fun | .loanInner o' r => (match ossInvLoan sw o' with | some o => w.placePin (.loanInner o r) | none => []) | k => w.placePin k
  wireOrig? := fun | .loanInner o' r => (match ossInvLoan sw o' with | some o => w.wireOrig? (.loanInner o r) | none => none) | k => w.wireOrig? k
  loanOrig? := fun k => (loanMap k).bind w.loanOrig?
  wireOuterLoanOf := fun | .loanInner o' r => (match ossInvLoan sw o' with | some o => w.wireOuterLoanOf (.loanInner o r) | none => 0) | k => w.wireOuterLoanOf k
  opaqueSpec := w.opaqueSpec
  shrPoolOf := fun
    | .loan k => (match loanMap k with | some k₀ => w.shrPoolOf (.loan k₀) | none => (fun _ => []))
    | .loanInner o' r => (match ossInvLoan sw o' with | some o => w.shrPoolOf (.loanInner o r) | none => (fun _ => []))
    | k => w.shrPoolOf k
  subTicketOf := fun | .loanInner o' r => (match ossInvLoan sw o' with | some o => w.subTicketOf (.loanInner o r) | none => (fun _ _ _ _ => iprop(emp))) | k => w.subTicketOf k
  ticketOf := fun | .loanInner o' r => (match ossInvLoan sw o' with | some o => w.ticketOf (.loanInner o r) | none => (fun _ _ => iprop(emp))) | k => w.ticketOf k
  loanTicketOf := fun k => match loanMap k with | some k₀ => w.loanTicketOf k₀ | none => (fun _ _ _ _ => iprop(emp))
  edge_emp := fun _ _ _ _ _ => ⟨.rfl, .rfl⟩
  loan_some_emp := fun k τ H hr a => by
    dsimp only [ossInvSlotResMap]; cases loanMap k with | none => exact ⟨.rfl, .rfl⟩ | some k₀ => exact w.loan_some_emp k₀ τ H hr a
  loan_none_equiv := fun k τ a hnone hns => by
    dsimp only [ossInvSlotResMap]
    cases hlm : loanMap k with
    | none => simp
    | some k₀ =>
      dsimp only [Option.bind]; have h0 := w.loan_none_equiv k₀ τ a hnone hns
      cases hlo : w.loanOrig? k₀ with
      | none => rw [hlo] at h0; exact h0
      | some ty_orig =>
        rw [hlo] at h0; dsimp only at h0 ⊢
        rw [OwnBorrowMutPointeePlace_congr_L env ctx bridge w.opaqueSpec γt (w.shrPoolOf (.loan k₀))
          (w.loanTicketOf k₀) ty_orig τ a (hL_map k k₀ hlm)]
        exact h0
  loan_slice_emp := fun k τ a hnone hs => by
    dsimp only [ossInvSlotResMap]; cases loanMap k with | none => exact ⟨.rfl, .rfl⟩ | some k₀ => exact w.loan_slice_emp k₀ τ a hnone hs
  wire_equiv := fun o' r τ a => by
    dsimp only [ossInvSlotResMap]
    cases ossInvLoan sw o' with
    | none => exact ⟨.rfl, .rfl⟩
    | some o => exact w.wire_equiv o r τ a
  proj_equiv := w.proj_equiv
  outerToPipe_erased := fun o' r τ₁ τ₂ her a₁ => by
    dsimp only [ossInvSlotResMap]
    cases ossInvLoan sw o' with
    | none => exact .rfl
    | some o => exact w.outerToPipe_erased o r τ₁ τ₂ her a₁

private theorem oss_dagEntries_congr_invMap {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes slotRes₁ : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx ectx' : EdgeResCtx ctx GF} {edges : List (HandoffEdge ctx GF)}
    {F_abs : AbsId → List AbsEntryFrac} {env_exec : SymExecEnv ctx}
    {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc}
    {loanMap : LLBC.Loan → Option LLBC.Loan} {sw : LLBC.Loan → LLBC.Loan}
    (hsw_inj : Function.Injective sw)
    (hproj₁ : ∀ σ r, slotRes₁ (.proj σ r) = slotRes (.proj σ r))
    (hwire₁ : ∀ o r, slotRes₁ (.loanInner (sw o) r) = slotRes (.loanInner o r) ∧
      slotRes₁ (.outerToPipe (sw o) r) = slotRes (.outerToPipe o r))
    (hectx_eq : ∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
      ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
      ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
      ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ)))
    {absList : List RegionAbs}
    (hloan_abs : ∀ A ∈ absList, ∀ ℓ, A.containsLoan ℓ = true → ∀ τ a,
      slotRes₁ (.loan ℓ) τ a = ossInvSlotResMap env ctx bridge opaqueSpec γt slotRes loanMap sw (.loan ℓ) τ a) :
    ([∗list] A ∈ absList, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes₁ U ectx' env_exec edges A (F_abs A.id)) ⊢@{IProp GF}
      ([∗list] A ∈ absList, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt
        (ossInvSlotResMap env ctx bridge opaqueSpec γt slotRes loanMap sw) U ectx' env_exec edges A (F_abs A.id)) := by
  refine oss_bigSepL_mono_mem fun A hA => (OwnAbsDagEntry_congr_slotRes fun p hp a => ?_).1
  have heq_p : slotRes₁ p.1 p.2 a = ossInvSlotResMap env ctx bridge opaqueSpec γt slotRes loanMap sw p.1 p.2 a := by
    simp only [List.mem_append] at hp; rcases hp with ((hp1 | hp2) | hp3) | hp4
    · rcases oss_absKeys_shape A p (List.mem_append_left _ hp1) with ⟨ℓ, hk, hcl⟩ | ⟨σ, r, hk⟩
      · rw [hk]; exact hloan_abs A hA ℓ hcl p.2 a
      · rw [hk]; exact congrFun (congrFun (hproj₁ σ r) p.2) a
    · simp only [EdgeResCtx.inWiresOf, (hectx_eq A.id).1, (hectx_eq A.id).2.2.1, List.mem_append, List.mem_map] at hp2
      rcases hp2 with ⟨_, ⟨⟨o, r, τ⟩, _, rfl⟩, rfl⟩ | ⟨_, ⟨⟨o, r, τ⟩, _, rfl⟩, rfl⟩ <;>
        (dsimp only [ossInvSlotResMap]; rw [ossInvLoan_apply hsw_inj o])
      · exact congrFun (congrFun (hwire₁ o r).1 τ) a
      · exact congrFun (congrFun (hwire₁ o r).2 τ) a
    · rcases oss_absKeys_shape A p (List.mem_append_right _ hp3) with ⟨ℓ, hk, hcl⟩ | ⟨σ, r, hk⟩
      · rw [hk]; exact hloan_abs A hA ℓ hcl p.2 a
      · rw [hk]; exact congrFun (congrFun (hproj₁ σ r) p.2) a
    · simp only [EdgeResCtx.outWiresOf, (hectx_eq A.id).2.1, (hectx_eq A.id).2.2.2, List.mem_append, List.mem_map] at hp4
      rcases hp4 with ⟨_, ⟨⟨o, r, τ⟩, _, rfl⟩, rfl⟩ | ⟨_, ⟨⟨o, r, τ⟩, _, rfl⟩, rfl⟩ <;>
        (dsimp only [ossInvSlotResMap]; rw [ossInvLoan_apply hsw_inj o])
      · exact congrFun (congrFun (hwire₁ o r).1 τ) a
      · exact congrFun (congrFun (hwire₁ o r).2 τ) a
  rw [heq_p]; exact .rfl

/-- `CharonSlotResWit`-preserving wrapper around `InterpAbsDag_mintFreshLoan`. -/
theorem InterpAbsDag_mintFreshLoan_wit {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF),
        ⌜(∀ ℓ, slotRes' (.loan ℓ) = slotRes (.loan ℓ)) ∧
         (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧
         (let env' := env_exec.mintFreshLoan liveLoans ℓ_fresh
          env'.innerOrigin ℓ_fresh = ℓ_fresh ∧ ℓ_fresh ∈ env'.usedOrigins ∧
          (∀ o ∈ env_exec.usedOrigins, o ∈ env'.usedOrigins) ∧
          (∀ x ∈ liveLoans, x ≠ ℓ_fresh → env'.innerOrigin x ≠ ℓ_fresh) ∧
          (∀ x, x ≠ ℓ_fresh → env_exec.innerOrigin x ≠ ℓ_fresh → env'.innerOrigin x = env_exec.innerOrigin x)) ∧
         (∀ A ∈ Ω.abs,
           (∀ r τ, (ℓ_fresh, r, τ) ∉ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id) ∧
           (∀ r, .loanInner ℓ_fresh r ∉ ectx'.retiredWires A.id) ∧ (∀ r, .outerToPipe ℓ_fresh r ∉ ectx'.retiredWires A.id) ∧
           (∀ o ∈ env_exec.usedOrigins, o ≠ ℓ_fresh →
             ((∀ r τ, (o, r, τ) ∉ ectx.innerIn A.id ++ ectx.innerOut A.id ++ ectx.outerPipeIn A.id ++ ectx.outerPipeOut A.id) →
               ∀ r τ, (o, r, τ) ∉ ectx'.innerIn A.id ++ ectx'.innerOut A.id ++ ectx'.outerPipeIn A.id ++ ectx'.outerPipeOut A.id) ∧
             ((∀ r, .loanInner o r ∉ ectx.retiredWires A.id) → ∀ r, .loanInner o r ∉ ectx'.retiredWires A.id) ∧
             ((∀ r, .outerToPipe o r ∉ ectx.retiredWires A.id) → ∀ r, .outerToPipe o r ∉ ectx'.retiredWires A.id))) ∧
         (∃ (sw : LLBC.Loan → LLBC.Loan) (w' : CharonSlotResWit env ctx bridge L γt slotRes'),
           Function.Injective sw ∧
           (∀ x ∈ Ω.allLoans, x ≠ ℓ_fresh → sw (env_exec.innerOrigin x) = (env_exec.mintFreshLoan liveLoans ℓ_fresh).innerOrigin x) ∧
           (∀ o r, slotRes' (.loanInner (sw o) r) = slotRes (.loanInner o r) ∧
             slotRes' (.outerToPipe (sw o) r) = slotRes (.outerToPipe o r)) ∧
           (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw o, r, τ)) ∧
             ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw o, r, τ))) ∧
           w'.loanOrig? = w.loanOrig? ∧
           (∀ σ r, w'.placePin (.proj σ r) = w.placePin (.proj σ r) ∧
             w'.wireOrig? (.proj σ r) = w.wireOrig? (.proj σ r) ∧
             w'.wireOuterLoanOf (.proj σ r) = w.wireOuterLoanOf (.proj σ r)) ∧
           (∀ o r, w'.placePin (.loanInner (sw o) r) = w.placePin (.loanInner o r) ∧
             w'.wireOrig? (.loanInner (sw o) r) = w.wireOrig? (.loanInner o r) ∧
             w'.wireOuterLoanOf (.loanInner (sw o) r) = w.wireOuterLoanOf (.loanInner o r)))⌝ ∗
        InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U ectx' edges F_abs Ω
          (env_exec.mintFreshLoan liveLoans ℓ_fresh) := by
  refine (InterpAbsDag_mintFreshLoan liveLoans ℓ_fresh).trans ?_
  iintro ⟨%slotRes₁, %ectx', %⟨hloan₁, hproj₁, _, hio_post, habs_post, sw, hsw_inj, hsw_io, hwire₁, hectx_eq⟩, Hdag₁⟩
  let slotRes' := ossInvSlotResMap env ctx bridge w.opaqueSpec γt slotRes some sw
  let w' : CharonSlotResWit env ctx bridge L γt slotRes' := ossInvSlotResWit w some sw (fun _ _ h => congrArg L (Option.some.inj h))
  iexists slotRes', ectx'; irevert Hdag₁; unfold InterpAbsDag
  iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, _, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
  isplitr
  · ipureintro
    refine ⟨fun _ => rfl, fun _ _ => rfl, hio_post, habs_post,
      ⟨sw, w', hsw_inj, hsw_io, fun o r => ?_, hectx_eq, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun o r => ?_⟩⟩
    · exact ⟨funext fun τ => funext fun a => by dsimp only [slotRes', ossInvSlotResMap]; rw [ossInvLoan_apply hsw_inj o],
        funext fun τ => funext fun a => by dsimp only [slotRes', ossInvSlotResMap]; rw [ossInvLoan_apply hsw_inj o]⟩
    · dsimp only [w', ossInvSlotResWit]; rw [ossInvLoan_apply hsw_inj o]; exact ⟨rfl, rfl, rfl⟩
  isplitr
  · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh, hmut, w'.slotResEraseCoherent hEnv U (· ∈ Ω.allLoans), hfr, hio, hwire_u, hret_u⟩
  iapply (oss_dagEntries_congr_invMap (opaqueSpec := w.opaqueSpec) (loanMap := some)
    hsw_inj hproj₁ hwire₁ hectx_eq fun _ _ ℓ _ τ a => congrFun (congrFun (hloan₁ ℓ) τ) a)
  iexact Hlist

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_substLoan_abs_containsLoan_rev {ℓ_new ℓ_old ℓ : LLBC.Loan} {A : RegionAbs}
    (hcl : (A.substLoan ℓ_new ℓ_old).containsLoan ℓ = true) :
    ∃ ℓ₀, A.containsLoan ℓ₀ = true ∧ ℓ = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
  have hval : ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).containsLoan ℓ = true →
      ∃ ℓ₀, v.containsLoan ℓ₀ = true ∧ ℓ = (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
    intro v; induction v using SymVal.ind with
    | loanMut ℓ₀ _ | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
      intro h; simp only [SymVal.substLoan, SymVal.containsLoan] at h; exact ⟨ℓ₀, by simp [SymVal.containsLoan], beq_iff_eq.mp h⟩
    | borrowMut ℓ₀ _ ih | loanShr ℓ₀ _ ih =>
      intro h; simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_true] at h
      rcases h with heq | hs
      · exact ⟨ℓ₀, by simp [SymVal.containsLoan], beq_iff_eq.mp heq⟩
      · obtain ⟨ℓ₁, h1, he⟩ := ih hs; exact ⟨ℓ₁, by simp [SymVal.containsLoan, h1], he⟩
    | box _ ih =>
      intro h; obtain ⟨ℓ₀, h0, he⟩ := ih (by simpa [SymVal.substLoan, SymVal.containsLoan] using h)
      exact ⟨ℓ₀, by simpa [SymVal.containsLoan] using h0, he⟩
    | tuple _ ih | variant _ _ _ _ ih | array _ _ ih | slice _ _ ih =>
      intro h; simp only [SymVal.substLoan, osib_map_attach_substLoan, SymVal.containsLoan,
        List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at h
      rcases h with ⟨_, ⟨f, hf, rfl⟩, hc⟩; obtain ⟨ℓ₀, h0, he⟩ := ih f hf hc
      exact ⟨ℓ₀, by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, h0⟩, he⟩
    | _ => intro h; simp [SymVal.substLoan, SymVal.containsLoan] at h
  simp only [RegionAbs.containsLoan, RegionAbs.substLoan, List.any_eq_true, List.mem_map] at hcl
  rcases hcl with ⟨_, ⟨e, he, rfl⟩, hce⟩
  cases e with
  | loanMut ℓ₀ _ | borrowShr ℓ₀ _ =>
    simp only [AbsProjEntry.substLoan, AbsProjEntry.containsLoan] at hce
    exact ⟨ℓ₀, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩, beq_iff_eq.mp hce⟩
  | borrowMut ℓ₀ v | loanShr ℓ₀ v =>
    simp only [AbsProjEntry.substLoan, AbsProjEntry.containsLoan, Bool.or_eq_true] at hce
    rcases hce with heq | hv
    · exact ⟨ℓ₀, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan]⟩, beq_iff_eq.mp heq⟩
    · obtain ⟨ℓ₁, h1, heq⟩ := hval v hv
      exact ⟨ℓ₁, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoan, h1]⟩, heq⟩
  | _ => simp [AbsProjEntry.substLoan, AbsProjEntry.containsLoan] at hce

/-- `CharonSlotResWit`-preserving wrapper around `InterpAbsDag_renameLoanKey`. -/
theorem InterpAbsDag_renameLoanKey_wit {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (w : CharonSlotResWit env ctx bridge L γt slotRes)
    (liveLoans : List LLBC.Loan) (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω.LoanFresh ℓ_new) (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hnot_static : Ω.getStaticLoan? ℓ_old = none) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ∃ (slotRes' : SlotResMap ctx GF) (ectx' : EdgeResCtx ctx GF) (sw_tot : LLBC.Loan → LLBC.Loan),
        ⌜let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
         Function.Injective sw_tot ∧
         (∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan (ren ℓ)) = slotRes (.loan ℓ)) ∧
         (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) ∧
         (∀ o r, slotRes' (.loanInner (sw_tot o) r) = slotRes (.loanInner o r) ∧
           slotRes' (.outerToPipe (sw_tot o) r) = slotRes (.outerToPipe o r)) ∧
         (∀ x ∈ Ω.allLoans, sw_tot (env_exec.innerOrigin x) =
           (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old).innerOrigin (ren x)) ∧
         (∀ id, ectx'.innerIn id = (ectx.innerIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
           ectx'.innerOut id = (ectx.innerOut id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
           ectx'.outerPipeIn id = (ectx.outerPipeIn id).map (fun (o, r, τ) => (sw_tot o, r, τ)) ∧
           ectx'.outerPipeOut id = (ectx.outerPipeOut id).map (fun (o, r, τ) => (sw_tot o, r, τ))) ∧
         (∃ w' : CharonSlotResWit env ctx bridge L' γt slotRes',
           (∀ ℓ, ℓ ≠ ℓ_new → w'.loanOrig? (ren ℓ) = w.loanOrig? ℓ) ∧
           (∀ σ r, w'.placePin (.proj σ r) = w.placePin (.proj σ r) ∧
             w'.wireOrig? (.proj σ r) = w.wireOrig? (.proj σ r) ∧
             w'.wireOuterLoanOf (.proj σ r) = w.wireOuterLoanOf (.proj σ r)) ∧
           (∀ o r, w'.placePin (.loanInner (sw_tot o) r) = w.placePin (.loanInner o r) ∧
             w'.wireOrig? (.loanInner (sw_tot o) r) = w.wireOrig? (.loanInner o r) ∧
             w'.wireOuterLoanOf (.loanInner (sw_tot o) r) = w.wireOuterLoanOf (.loanInner o r)))⌝ ∗
        InterpAbsDag env ctx bridge MSpecs L' Γ Γ_symB S γt slotRes' U ectx' edges F_abs
          (Ω.substLoan ℓ_new ℓ_old) (env_exec.renameLoanKey liveLoans ℓ_new ℓ_old) := by
  refine (InterpAbsDag_renameLoanKey liveLoans ℓ_new ℓ_old hfresh hL_new hL_ne hnot_static).trans ?_
  iintro ⟨%slotRes₁, %ectx', %sw_tot, %⟨hsw_inj, hloan₁, hproj₁, _, hwire₁, hio_tot, hectx_eq⟩, Hdag₁⟩
  let loanMap : LLBC.Loan → Option LLBC.Loan := fun k => if k == ℓ_new then some ℓ_old else if k == ℓ_old then none else some k
  let slotRes' := ossInvSlotResMap env ctx bridge w.opaqueSpec γt slotRes loanMap sw_tot
  let w' : CharonSlotResWit env ctx bridge L' γt slotRes' := ossInvSlotResWit w loanMap sw_tot fun k k₀ hlm => by
    dsimp only [loanMap] at hlm
    by_cases hn : k = ℓ_new
    · subst hn; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlm; subst hlm; exact hL_new
    · simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte] at hlm
      by_cases ho : k = ℓ_old
      · subst ho; simp at hlm
      · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlm
        subst hlm; exact hL_ne _ hn
  iexists slotRes', ectx', sw_tot; irevert Hdag₁; unfold InterpAbsDag
  iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, _, hfr, hio, hwire_u, hret_u⟩, Hlist⟩
  isplitr
  · ipureintro; intro ren
    refine ⟨hsw_inj, fun ℓ hne => ?_, fun _ _ => rfl, fun o r => ?_, hio_tot, hectx_eq,
      ⟨w', fun ℓ hne => ?_, fun _ _ => ⟨rfl, rfl, rfl⟩, fun o r => ?_⟩⟩
    · funext τ a; dsimp only [slotRes', ossInvSlotResMap, loanMap, ren]
      by_cases ho : ℓ = ℓ_old
      · subst ho; simp
      · simp [beq_false_of_ne ho, beq_false_of_ne hne]
    · exact ⟨funext fun τ => funext fun a => by dsimp only [slotRes', ossInvSlotResMap]; rw [ossInvLoan_apply hsw_inj o],
        funext fun τ => funext fun a => by dsimp only [slotRes', ossInvSlotResMap]; rw [ossInvLoan_apply hsw_inj o]⟩
    · dsimp only [w', ossInvSlotResWit, loanMap, ren]
      by_cases ho : ℓ = ℓ_old
      · subst ho; simp
      · simp [beq_false_of_ne ho, beq_false_of_ne hne]
    · dsimp only [w', ossInvSlotResWit]; rw [ossInvLoan_apply hsw_inj o]; exact ⟨rfl, rfl, rfl⟩
  isplitr
  · ipureintro; exact ⟨hwf_c, hwf_e, hEnv, hcoh, hmut,
      w'.slotResEraseCoherent hEnv U (· ∈ (Ω.substLoan ℓ_new ℓ_old).allLoans), hfr, hio, hwire_u, hret_u⟩
  iapply (oss_dagEntries_congr_invMap (opaqueSpec := w.opaqueSpec) (loanMap := loanMap)
    hsw_inj hproj₁ hwire₁ hectx_eq fun A' hA' ℓ hcl τ a => by
    simp only [SymState.substLoan, List.mem_map] at hA'; rcases hA' with ⟨A₀, hA₀, rfl⟩
    obtain ⟨ℓ₀, hcl₀, rfl⟩ := oss_substLoan_abs_containsLoan_rev hcl
    have hne₀ : ℓ₀ ≠ ℓ_new := fun h => hfresh (Or.inr (Or.inr (Or.inr ⟨A₀, hA₀, h ▸ hcl₀⟩)))
    rw [congrFun (congrFun (hloan₁ ℓ₀ hne₀) τ) a]; dsimp only [ossInvSlotResMap, loanMap]
    by_cases ho : ℓ₀ = ℓ_old
    · subst ho; simp
    · simp [beq_false_of_ne ho, beq_false_of_ne hne₀])
  iexact Hlist

/-- `CharonSlotResWit`-preserving wrapper around `InterpAbsDag_renameSymBKey`. -/
theorem InterpAbsDag_renameSymBKey_wit {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (w : CharonSlotResWit env ctx bridge L γt slotRes) (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new) :
    let sr' := slotRes.precomp (BackSlotKey.swapSym σ_new σ_old)
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      ⌜∃ w' : CharonSlotResWit env ctx bridge L γt sr',
        w'.loanOrig? = w.loanOrig? ∧
        (∀ o r, w'.placePin (.loanInner o r) = w.placePin (.loanInner o r)) ∧
        (∀ σ r, w'.placePin (.proj σ r) = w.placePin ((BackSlotKey.proj σ r).swapSym σ_new σ_old))⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt sr' U ectx edges F_abs
        (Ω.substSymB σ_new σ_old) (env_exec.renameSymBKey σ_new σ_old) := by
  intro sr'; refine (InterpAbsDag_renameSymBKey σ_new σ_old hfresh).trans ?_
  iintro Hdag; isplitr; · ipureintro; exact ⟨w.swapSym σ_new σ_old, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  iexact Hdag

end CharonSlotResWitSection

/-! ## Section 3: `AnonMutPayloads` (Detached `.borrowMut` & Inner Address Tokens in `Ω.anons`) -/

section AnonMutPayloadsSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

mutual
  /-- Cursor-threading inner `(L ℓ_in ↦addr p_in)` address-pinning stepper over `v : SymVal`
      at `τ : SymTy`, advancing per-region leaf indices across `.pattern`, `.box`, `.borrowMut`
      (including depth-`≥ 2`), `.tuple`, transparent `.adt`s, `.array`, and `.slice`. -/
  noncomputable def NestedInnerAddrPinsStep (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
      (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan)
      (nextIdx : RegionVar → Nat) (v : SymVal) (τ : SymTy) : IProp GF × (RegionVar → Nat) :=
    match τ with
    | .pattern τ_in _ => NestedInnerAddrPinsStep krate L io placePin ℓ_outer nextIdx v τ_in
    | .box τ_in => match v with | .box w => NestedInnerAddrPinsStep krate L io placePin ℓ_outer nextIdx w τ_in | _ => (iprop(emp), nextIdx)
    | .ref r τ_in .Mut =>
      match v with
      | .borrowMut ℓ_in w_in =>
        let P_here : IProp GF :=
          match (placePin (.loanInner (io ℓ_outer) r))[nextIdx r]? with
          | some p_in => iprop((L ℓ_in) ↦addr p_in)
          | none => iprop(∃ p_in : MrPlace, (L ℓ_in) ↦addr p_in)
        let next₁ : RegionVar → Nat := fun ρ => if ρ == r then nextIdx ρ + 1 else nextIdx ρ
        if τ_in.hasBorrows then
          let (P_sub, next₂) := NestedInnerAddrPinsStep krate L io placePin ℓ_outer next₁ w_in τ_in
          (iprop(P_here ∗ P_sub), next₂)
        else (P_here, next₁)
      | _ => (iprop(emp), nextIdx)
    | .tuple τs => match v with | .tuple vs => NestedInnerAddrPinsList krate L io placePin ℓ_outer nextIdx vs τs | _ => (iprop(emp), nextIdx)
    | .adt id rs ts cs trs =>
      match v with
      | .tuple vs =>
        match structFieldSymTys? krate id rs ts cs trs with
        | some fTys => NestedInnerAddrPinsList krate L io placePin ℓ_outer nextIdx vs fTys
        | none => (iprop(emp), nextIdx)
      | .variant tyId vid disc vs =>
        if tyId == id then
          match enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | some vTys => NestedInnerAddrPinsList krate L io placePin ℓ_outer nextIdx vs vTys
          | none => (iprop(emp), nextIdx)
        else (iprop(emp), nextIdx)
      | _ => (iprop(emp), nextIdx)
    | .array elemTy _ | .slice elemTy =>
      match v with
      | .array _ es | .slice _ es => NestedInnerAddrPinsList krate L io placePin ℓ_outer nextIdx es (es.map fun _ => elemTy)
      | _ => (iprop(emp), nextIdx)
    | _ => (iprop(emp), nextIdx)
  termination_by (sizeOf v, sizeOf τ)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

  noncomputable def NestedInnerAddrPinsList (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
      (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan) :
      (RegionVar → Nat) → List SymVal → List SymTy → IProp GF × (RegionVar → Nat)
    | nextIdx, v :: vs, τ :: τs =>
      let (P_hd, next₁) := NestedInnerAddrPinsStep krate L io placePin ℓ_outer nextIdx v τ
      let (P_tl, next₂) := NestedInnerAddrPinsList krate L io placePin ℓ_outer next₁ vs τs
      (iprop(P_hd ∗ P_tl), next₂)
    | nextIdx, _, _ => (iprop(emp), nextIdx)
  termination_by _ vs _ => (sizeOf vs, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

/-- Persistent inner `(L ℓ_in ↦addr p_in)` address-pinning tokens for nested `.borrowMut` leaves. -/
noncomputable def NestedInnerAddrPins (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ_outer : LLBC.Loan)
    (nextIdx : RegionVar → Nat) (v : SymVal) (τ : SymTy) : IProp GF :=
  (NestedInnerAddrPinsStep krate L io placePin ℓ_outer nextIdx v τ).1

mutual
  /-- Detached mutable-borrow payloads for all outer `.borrowMut ℓ w` leaves inside `v : SymVal` at `τ : SymTy`. -/
  noncomputable def AnonValMutPayloads {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
      (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
      (v : SymVal) (τ : SymTy) : IProp GF :=
    match τ with
    | .pattern τ_in _ => AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ_in
    | .box τ_in => match v with | .box w => AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin w τ_in | _ => iprop(emp)
    | .ref _ τ_in .Mut =>
      match v with
      | .borrowMut ℓ w =>
        iprop(∃ a_in : ctx.carrier τ_in,
          ⌜EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in ∧ SlotCarrierBridgeRel env ctx bridge τ_in a_in⌝ ∗
          LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ_in a_in ∗
          NestedInnerAddrPins krate L env_exec.innerOrigin placePin ℓ (fun _ => 0) w τ_in)
      | _ => iprop(emp)
    | .tuple τs => match v with | .tuple vs => AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin vs τs | _ => iprop(emp)
    | .adt id rs ts cs trs =>
      match v with
      | .tuple vs =>
        match structFieldSymTys? krate id rs ts cs trs with
        | some fTys => AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin vs fTys
        | none => iprop(emp)
      | .variant tyId vid disc vs =>
        if tyId == id then
          match enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | some vTys => AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin vs vTys
          | none => iprop(emp)
        else iprop(emp)
      | _ => iprop(emp)
    | .array elemTy _ | .slice elemTy =>
      match v with
      | .array _ es | .slice _ es => AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin es (es.map fun _ => elemTy)
      | _ => iprop(emp)
    | _ => iprop(emp)
  termination_by (sizeOf v, sizeOf τ)
  decreasing_by all_goals simp_wf; all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

  noncomputable def AnonValMutPayloadsList {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
      (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace) :
      List SymVal → List SymTy → IProp GF
    | v :: vs, τ :: τs =>
      iprop(AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ ∗
        AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin vs τs)
    | _, _ => iprop(emp)
  termination_by vs _ => (sizeOf vs, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

/-- Single-slot `AnonMutPayloads` entry partitioned cleanly against `OwnAnonPolyVals`:
    emits `emp` when `anonApp? u = some t_u`, and `AnonValMutPayloads` when `anonApp? u = none`. -/
noncomputable def AnonMutSlot {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none)
    (u : LLBC.Unnamed) (v_sym : SymVal) : IProp GF :=
  match anonTy? u, anonApp? u with
  | some τ_a, none => AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_sym τ_a
  | _, _ => iprop(emp)

@[simp] theorem AnonMutSlot_eq_emp_of_anonApp_some {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx)
    {anonApp? : LLBC.Unnamed → Option TyApp} {u : LLBC.Unnamed} {t_u : TyApp}
    (ht : anonApp? u = some t_u) (v_sym : SymVal) :
    AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? u v_sym = iprop(emp) := by
  unfold AnonMutSlot; cases anonTy? u <;> simp [ht]

theorem AnonMutSlot_eq_of_anonApp_none {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {anonTy? : LLBC.Unnamed → Option SymTy} (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx)
    {anonApp? : LLBC.Unnamed → Option TyApp} {u : LLBC.Unnamed} {τ_a : SymTy}
    (hτ : anonTy? u = some τ_a) (ht : anonApp? u = none) (v_sym : SymVal) :
    AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? u v_sym =
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_sym τ_a := by
  simp [AnonMutSlot, hτ, ht]

/-- Whole-state detached mutable-borrow payload bag over `Ω.anons`, partitioned against `OwnAnonPolyVals`. -/
noncomputable def AnonMutPayloads {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) : IProp GF :=
  iprop([∗list] p ∈ Ω.anons.toList,
    AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? p.1 p.2)

theorem AnonMutPayloads_empty {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (env_exec : SymExecEnv ctx) (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin SymState.empty env_exec anonApp? ⊣⊢@{IProp GF} iprop(emp) := by
  unfold AnonMutPayloads; simp only [SymState.empty, cntExtTreeMap_empty_toList]; exact BigSepL.bigSepL_nil

theorem AnonMutPayloads_congr_ctx {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {anonTy₁? anonTy₂? : LLBC.Unnamed → Option SymTy} {anonApp₁? anonApp₂? : LLBC.Unnamed → Option TyApp}
    (placePin : BackSlotKey → List MrPlace) (Ω : SymState) (env_exec : SymExecEnv ctx)
    (hτ : ∀ u v, Ω.getAnon? u = some v → anonTy₁? u = anonTy₂? u)
    (ht : ∀ u v, Ω.getAnon? u = some v → anonApp₁? u = anonApp₂? u) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy₁? placePin Ω env_exec anonApp₁? ⊣⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy₂? placePin Ω env_exec anonApp₂? := by
  unfold AnonMutPayloads
  constructor <;> apply BigSepL.bigSepL_mono <;> intro _ ⟨u, v⟩ hmem <;>
    have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem) <;>
    simp only [AnonMutSlot, hτ u v hu, ht u v hu] <;> exact .rfl

private theorem oss_LoanMutSlotPayload_congr_slotRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes₁ slotRes₂ : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (ℓ : LLBC.Loan) (τ : SymTy) (a_l1 : ctx.carrier τ)
    (hsr : slotRes₁ (.loan ℓ) τ a_l1 ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a_l1) :
    LoanMutSlotPayload env ctx bridge L γt slotRes₁ U (.loan ℓ) τ a_l1 ⊢@{IProp GF}
      LoanMutSlotPayload env ctx bridge L γt slotRes₂ U (.loan ℓ) τ a_l1 := by
  unfold LoanMutSlotPayload; dsimp only; split
  · exact .rfl
  · exact BI.sep_mono .rfl hsr

private theorem oss_LoanMutSlotPayload_rename_eq {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) {ℓ₁ ℓ₂ : LLBC.Loan} (τ : SymTy) (a_l1 : ctx.carrier τ)
    (hL : L₂ ℓ₂ = L₁ ℓ₁) (hsr : slotRes₂ (.loan ℓ₂) τ a_l1 = slotRes₁ (.loan ℓ₁) τ a_l1) :
    LoanMutSlotPayload env ctx bridge L₂ γt slotRes₂ U (.loan ℓ₂) τ a_l1 =
      LoanMutSlotPayload env ctx bridge L₁ γt slotRes₁ U (.loan ℓ₁) τ a_l1 := by
  unfold LoanMutSlotPayload; dsimp only; split <;> simp only [hL, hsr]

private def ossValShapeTag : SymVal → Nat
  | .box _ => 1 | .borrowMut _ _ => 2 | .tuple _ => 3 | .variant _ _ _ _ => 4 | .array _ _ => 5 | .slice _ _ => 6 | _ => 0

private structure OssSymValMapSpec (f : SymVal → SymVal) (fLoan : LLBC.Loan → LLBC.Loan) : Prop where
  tag_eq : ∀ v, ossValShapeTag (f v) = ossValShapeTag v
  box_eq : ∀ w, f (.box w) = .box (f w)
  bm_eq  : ∀ ℓ w, f (.borrowMut ℓ w) = .borrowMut (fLoan ℓ) (f w)
  tup_eq : ∀ vs, f (.tuple vs) = .tuple (vs.map f)
  var_eq : ∀ a b c vs, f (.variant a b c vs) = .variant a b c (vs.map f)
  arr_eq : ∀ et es, ∃ et', f (.array et es) = .array et' (es.map f)
  sl_eq  : ∀ et es, ∃ et', f (.slice et es) = .slice et' (es.map f)

private structure OssSymValSubClosed (inv : SymVal → Prop) : Prop where
  box_sub : ∀ w, inv (.box w) → inv w
  tup_sub : ∀ vs, inv (.tuple vs) → ∀ v ∈ vs, inv v
  var_sub : ∀ a b c vs, inv (.variant a b c vs) → ∀ v ∈ vs, inv v
  arr_sub : ∀ et es, inv (.array et es) → ∀ e ∈ es, inv e
  sl_sub  : ∀ et es, inv (.slice et es) → ∀ e ∈ es, inv e

private def ossStripTopPat : SymTy → SymTy
  | .pattern base _ => ossStripTopPat base
  | τ => τ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem ossStripTopPat_not_pattern : ∀ (τ : SymTy) (b : SymTy) (p : TypePattern), ossStripTopPat τ ≠ .pattern b p
  | .pattern base _, b, p => ossStripTopPat_not_pattern base b p
  | .scalar _, _, _ | .tuple _, _, _ | .adt _ _ _ _ _, _, _ | .array _ _, _, _ | .slice _, _, _ | .box _, _, _
  | .ref _ _ _, _, _ | .rawPtr _ _, _, _ | .fnPtr _ _, _, _ | .fnDef _ _, _, _ | .typeVar _, _, _
  | .traitType _ _, _, _ | .never, _, _ => fun h => by cases h

private theorem oss_AnonValMutPayloads_stripTopPat {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    (v : SymVal) : ∀ τ : SymTy,
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v (ossStripTopPat τ) =
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ
  | .pattern base _ => by
    rw [ossStripTopPat, oss_AnonValMutPayloads_stripTopPat env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v base]
    conv => rhs; rw [AnonValMutPayloads.eq_def]
  | .scalar _ | .tuple _ | .adt _ _ _ _ _ | .array _ _ | .slice _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnPtr _ _ | .fnDef _ _ | .typeVar _ | .traitType _ _ | .never => rfl

private theorem oss_AnonValMutPayloads_eq_emp_of_tag_zero {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    {v : SymVal} (ht : ossValShapeTag v = 0) (τ : SymTy) :
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ = iprop(emp) := by
  rw [← oss_AnonValMutPayloads_stripTopPat env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ]
  generalize hτ : ossStripTopPat τ = τ'
  cases τ' with
  | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
  | box _ | tuple _ | adt _ _ _ _ _ | array _ _ | slice _ =>
    rw [AnonValMutPayloads.eq_def]; dsimp only; cases v <;> first | contradiction | rfl
  | ref _ _ kd =>
    cases kd with
    | Shared => rw [AnonValMutPayloads.eq_def]
    | Mut => rw [AnonValMutPayloads.eq_def]; dsimp only; cases v <;> first | contradiction | rfl
  | _ => rw [AnonValMutPayloads.eq_def]

private theorem oss_AnonValMutPayloadsList_step {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω₁ Ω₂ : SymState} {env_exec₁ env_exec₂ : SymExecEnv ctx}
    {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
    {f : SymVal → SymVal} {inv : SymVal → Prop} :
    ∀ (vs : List SymVal),
      (∀ w ∈ vs, ∀ τ', inv w →
        AnonValMutPayloads env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ w τ' ⊢@{IProp GF}
          AnonValMutPayloads env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (f w) τ') →
      ∀ (τs : List SymTy), (∀ w ∈ vs, inv w) →
        AnonValMutPayloadsList env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ vs τs ⊢@{IProp GF}
          AnonValMutPayloadsList env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (vs.map f) τs
  | [], _, _, _ => by rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; exact .rfl
  | _ :: _, _, [], _ => by rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; exact .rfl
  | v :: vs', ih, τ :: τs', hvs => by
    rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
    exact BI.sep_mono (ih v (.head _) τ (hvs v (.head _)))
      (oss_AnonValMutPayloadsList_step env ctx bridge γt U opaqueAdts sglobSig vs'
        (fun w hw => ih w (.tail _ hw)) τs' (fun w hw => hvs w (.tail _ hw)))

private theorem oss_AnonValMutPayloads_map {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω₁ Ω₂ : SymState} {env_exec₁ env_exec₂ : SymExecEnv ctx}
    {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
    {f : SymVal → SymVal} {fLoan : LLBC.Loan → LLBC.Loan} (hf : OssSymValMapSpec f fLoan)
    {inv : SymVal → Prop} (hinv : OssSymValSubClosed inv)
    (hbm : ∀ ℓ w τ_in, inv (.borrowMut ℓ w) →
      (∃ a_in : ctx.carrier τ_in,
        ⌜EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env_exec₁.vals w τ_in a_in ∧ SlotCarrierBridgeRel env ctx bridge τ_in a_in⌝ ∗
        LoanMutSlotPayload env ctx bridge L₁ γt slotRes₁ U (.loan ℓ) τ_in a_in ∗
        NestedInnerAddrPins krate L₁ env_exec₁.innerOrigin placePin₁ ℓ (fun _ => 0) w τ_in) ⊢@{IProp GF}
      (∃ a_in : ctx.carrier τ_in,
        ⌜EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env_exec₂.vals (f w) τ_in a_in ∧ SlotCarrierBridgeRel env ctx bridge τ_in a_in⌝ ∗
        LoanMutSlotPayload env ctx bridge L₂ γt slotRes₂ U (.loan (fLoan ℓ)) τ_in a_in ∗
        NestedInnerAddrPins krate L₂ env_exec₂.innerOrigin placePin₂ (fLoan ℓ) (fun _ => 0) (f w) τ_in))
    (v : SymVal) (τ : SymTy) (hv : inv v) :
    AnonValMutPayloads env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ v τ ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (f v) τ := by
  induction v using SymVal.ind generalizing τ with
  | box w ih =>
    rw [hf.box_eq,
        ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ (.box w) τ,
        ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (.box (f w)) τ]
    generalize hτ : ossStripTopPat τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | box τ_in => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact ih τ_in (hinv.box_sub w hv)
    | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | borrowMut ℓ w _ =>
    rw [hf.bm_eq,
        ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ (.borrowMut ℓ w) τ,
        ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (.borrowMut (fLoan ℓ) (f w)) τ]
    generalize hτ : ossStripTopPat τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | ref _ τ_in kd =>
      cases kd with
      | Shared => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      | Mut => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact hbm ℓ w τ_in hv
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | tuple vs ih =>
    rw [hf.tup_eq,
        ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ (.tuple vs) τ,
        ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (.tuple (vs.map f)) τ]
    generalize hτ : ossStripTopPat τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | tuple τs =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact oss_AnonValMutPayloadsList_step env ctx bridge γt U opaqueAdts sglobSig vs ih τs (hinv.tup_sub vs hv)
    | adt id rs ts cs trs =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
      cases structFieldSymTys? krate id rs ts cs trs with
      | none => exact .rfl
      | some fTys => exact oss_AnonValMutPayloadsList_step env ctx bridge γt U opaqueAdts sglobSig vs ih fTys (hinv.tup_sub vs hv)
    | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | variant tyId vid disc vs ih =>
    rw [hf.var_eq,
        ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ (.variant tyId vid disc vs) τ,
        ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (.variant tyId vid disc (vs.map f)) τ]
    generalize hτ : ossStripTopPat τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | adt id rs ts cs trs =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
      by_cases h : (tyId == id) = true
      · simp only [h, ↓reduceIte]
        cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
        | none => exact .rfl
        | some vTys => exact oss_AnonValMutPayloadsList_step env ctx bridge γt U opaqueAdts sglobSig vs ih vTys (hinv.var_sub tyId vid disc vs hv)
      · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact .rfl
    | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | array et es ih =>
    obtain ⟨et', heq⟩ := hf.arr_eq et es
    rw [heq,
        ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ (.array et es) τ,
        ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (.array et' (es.map f)) τ]
    generalize hτ : ossStripTopPat τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | array elemTy _ | slice elemTy =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only; simp only [List.map_map, Function.comp_def]
      exact oss_AnonValMutPayloadsList_step env ctx bridge γt U opaqueAdts sglobSig es ih (es.map fun _ => elemTy) (hinv.arr_sub et es hv)
    | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | slice et es ih =>
    obtain ⟨et', heq⟩ := hf.sl_eq et es
    rw [heq,
        ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ (.slice et es) τ,
        ← oss_AnonValMutPayloads_stripTopPat env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (.slice et' (es.map f)) τ]
    generalize hτ : ossStripTopPat τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | array elemTy _ | slice elemTy =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only; simp only [List.map_map, Function.comp_def]
      exact oss_AnonValMutPayloadsList_step env ctx bridge γt U opaqueAdts sglobSig es ih (es.map fun _ => elemTy) (hinv.sl_sub et es hv)
    | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | loanShr _ _ _ | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    rw [oss_AnonValMutPayloads_eq_emp_of_tag_zero env ctx bridge L₁ γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec₁ placePin₁ rfl τ,
        oss_AnonValMutPayloads_eq_emp_of_tag_zero env ctx bridge L₂ γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec₂ placePin₂ (hf.tag_eq _) τ]

private theorem oss_mapSpec_id : OssSymValMapSpec id id :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
   fun xs => congrArg SymVal.tuple (List.map_id xs).symm,
   fun a b c xs => congrArg (SymVal.variant a b c) (List.map_id xs).symm,
   fun et es => ⟨et, congrArg (SymVal.array et) (List.map_id es).symm⟩,
   fun et es => ⟨et, congrArg (SymVal.slice et) (List.map_id es).symm⟩⟩

private theorem oss_AnonValMutPayloads_mono_id {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes₁ slotRes₂ : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    (hsr : ∀ ℓ τ a, slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a)
    (hev : ∀ {w : SymVal} {τ_in : SymTy} {a_in : ctx.carrier τ_in},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ env_exec.vals w τ_in a_in →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ env_exec.vals w τ_in a_in)
    (v : SymVal) (τ : SymTy) :
    AnonValMutPayloads env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig Ω₁ env_exec placePin v τ ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig Ω₂ env_exec placePin v τ :=
  oss_AnonValMutPayloads_map env ctx bridge γt U opaqueAdts sglobSig oss_mapSpec_id
    (inv := fun _ => True) ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
    (fun ℓ _ τ_in _ => by
      dsimp only [id]
      iintro ⟨%a_in, %⟨he, hb⟩, Hpay, Hpins⟩; iexists a_in; isplitr; · ipureintro; exact ⟨hev he, hb⟩
      isplitl [Hpay]; · iapply (oss_LoanMutSlotPayload_congr_slotRes env ctx bridge L γt slotRes₁ slotRes₂ U ℓ τ_in a_in (hsr ℓ τ_in a_in)); iexact Hpay
      iexact Hpins) v τ trivial

theorem AnonValMutPayloads_congr_slotRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes₁ slotRes₂ : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    (hsr_loan : ∀ ℓ τ a, slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a) (v : SymVal) (τ : SymTy) :
    AnonValMutPayloads env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig Ω env_exec placePin v τ ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig Ω env_exec placePin v τ :=
  oss_AnonValMutPayloads_mono_id env ctx bridge L γt slotRes₁ slotRes₂ U opaqueAdts sglobSig Ω Ω env_exec placePin hsr_loan id v τ

theorem AnonMutPayloads_congr_slotRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes₁ slotRes₂ : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx)
    (hsr_loan : ∀ ℓ τ a, slotRes₁ (.loan ℓ) τ a ⊢@{IProp GF} slotRes₂ (.loan ℓ) τ a)
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) :
    AnonMutPayloads env ctx bridge L γt slotRes₁ U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes₂ U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? := by
  unfold AnonMutPayloads; apply BigSepL.bigSepL_mono; intro _ p _
  unfold AnonMutSlot; cases anonTy? p.1 <;> cases anonApp? p.1 <;> try exact .rfl
  exact AnonValMutPayloads_congr_slotRes env ctx bridge L γt slotRes₁ slotRes₂ U opaqueAdts sglobSig Ω env_exec placePin hsr_loan p.2 _

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_pairwise_perm_eq {α : Type _} {R : α → α → Prop} (hasym : ∀ a b, R a b → ¬ R b a) :
    ∀ {xs ys : List α}, xs.Pairwise R → ys.Pairwise R → xs.Perm ys → xs = ys
  | [], _, _, _, hp => hp.nil_eq
  | _ :: _, [], _, _, hp => (hp.symm.nil_eq).symm
  | x :: xs, y :: ys, hpx, hpy, hp => by
    rw [List.pairwise_cons] at hpx hpy
    have hxy : x = y := by
      rcases List.mem_cons.mp (hp.subset (.head _)) with h | hmy
      · exact h
      · rcases List.mem_cons.mp (hp.symm.subset (.head _)) with h | hmx
        · exact h.symm
        · exact False.elim (hasym x y (hpx.1 y hmx) (hpy.1 x hmy))
    subst hxy; exact congrArg (x :: ·) (oss_pairwise_perm_eq hasym hpx.2 hpy.2 hp.cons_inv)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_extTreeMap_insert_none_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} (v : β) (hnone : m[k]? = none) :
    (m.insert k v).toList.Perm ((k, v) :: m.toList) := by
  have hnotin : (k, v) ∉ m.toList := by rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, hnone]; intro h; cases h
  apply cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup (m.insert k v)) (List.nodup_cons.mpr ⟨hnotin, cntExtTreeMap_toList_nodup m⟩)
  intro ⟨k', v'⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert, List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  by_cases heq : k = k'
  · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, hnone, Option.some.injEq, Prod.mk.injEq, _root_.true_and, reduceCtorEq, _root_.or_false]; exact ⟨Eq.symm, Eq.symm⟩
  · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
    simp [hc, Prod.mk.injEq, Ne.symm heq]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_extTreeMap_map_toList_eq {α β γ : Type} [DecidableEq α] [DecidableEq γ]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (m : Std.ExtTreeMap α β cmp) (f : β → γ) :
    (m.map (fun _ v => f v)).toList = m.toList.map fun p => (p.1, f p.2) :=
  oss_pairwise_perm_eq (fun _ _ hlt hba => by rw [Std.OrientedCmp.gt_of_lt hlt] at hba; cases hba)
    (m.map (fun _ v => f v)).ordered_keys_toList (List.pairwise_map.mpr m.ordered_keys_toList) (cntExtTreeMap_map_toList_perm m f)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_extTreeMap_erase_toList_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (m : Std.ExtTreeMap α β cmp) (k : α) :
    (m.erase k).toList = m.toList.filter (fun p => !(p.1 == k)) := by
  refine oss_pairwise_perm_eq (fun _ _ hlt hba => by rw [Std.OrientedCmp.gt_of_lt hlt] at hba; cases hba)
    (m.erase k).ordered_keys_toList (m.ordered_keys_toList.filter _) ?_
  apply cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup (m.erase k)) ((cntExtTreeMap_toList_nodup m).filter _)
  intro ⟨k', v'⟩
  rw [List.mem_filter, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  by_cases heq : k' = k
  · subst heq; simp [Std.ReflCmp.compare_self]
  · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
    simp [hc, heq]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_extTreeMap_insert_none_filter_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} (v : β) (hnone : m[k]? = none) :
    (m.insert k v).toList.filter (fun p => !(p.1 == k)) = m.toList := by
  rw [← oss_extTreeMap_erase_toList_eq (m.insert k v) k]; congr 1
  apply Std.ExtTreeMap.ext_getElem?; intro k'; rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert]
  by_cases heq : k = k'
  · subst heq; simp [Std.ReflCmp.compare_self, hnone]
  · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h); simp [hc]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_findSome?_congr {α β : Type _} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.findSome? f = xs.findSome? g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.findSome?_cons, h x (.head _)]
    cases g x with | some _ => rfl | none => exact oss_findSome?_congr fun y hy => h y (.tail _ hy)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_findSome?_filter_of_none {α β : Type _} (p : α → Bool) (f : α → Option β) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = false → f x = none) → xs.findSome? f = (xs.filter p).findSome? f
  | [], _ => rfl
  | x :: xs, h => by
    cases hp : p x with
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp]; decide), List.findSome?_cons, h x (.head _) hp]
      exact oss_findSome?_filter_of_none p f xs fun y hy => h y (.tail _ hy)
    | true =>
      rw [List.filter_cons_of_pos hp, List.findSome?_cons, List.findSome?_cons]
      cases f x with | some _ => rfl | none => exact oss_findSome?_filter_of_none p f xs fun y hy => h y (.tail _ hy)

mutual
  private theorem oss_findLoanShrInVal?_eq_none_of_not_contains (ℓ : LLBC.Loan) (v : SymVal)
      (h : v.containsLoanShr ℓ = false) : findLoanShrInVal? ℓ v = none := by
    rw [findLoanShrInVal?.eq_def]
    cases v with
    | loanShr ℓ' snap =>
      simp only [SymVal.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      simp [beq_false_of_ne h.1.symm, oss_findLoanShrInVal?_eq_none_of_not_contains ℓ snap h.2]
    | borrowMut _ inner | box inner =>
      simp only [SymVal.containsLoanShr] at h; simp [oss_findLoanShrInVal?_eq_none_of_not_contains ℓ inner h]
    | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
      rw [SymVal.containsLoanShr] at h; simp [oss_findLoanShrInList?_eq_none_of_not_contains ℓ fs (osib_containsLoanShr_list_false h)]
    | _ => rfl
  termination_by sizeOf v

  private theorem oss_findLoanShrInList?_eq_none_of_not_contains (ℓ : LLBC.Loan) (xs : List SymVal)
      (h : ∀ x ∈ xs, x.containsLoanShr ℓ = false) : findLoanShrInList? ℓ xs = none := by
    rw [findLoanShrInList?.eq_def]
    cases xs with
    | nil => rfl
    | cons x rest =>
      simp [oss_findLoanShrInVal?_eq_none_of_not_contains ℓ x (h x (.head _)),
        oss_findLoanShrInList?_eq_none_of_not_contains ℓ rest fun y hy => h y (.tail _ hy)]
  termination_by sizeOf xs
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_extract?_not_loanShr_of_not_contains {C : SymValCtx} {root snap : SymVal}
    {ℓ : LLBC.Loan} (hno : root.containsLoanShr ℓ = false) (hex : C.extract? root = some (.loanShr ℓ snap)) : False := by
  have hplug := SymValCtx.extract?_eq_some_iff.mp hex; subst hplug; clear hex
  induction C with
  | hole => simp [SymValCtx.plug, SymVal.containsLoanShr] at hno
  | box _ ih | borrowMut _ _ ih => simp only [SymValCtx.plug, SymVal.containsLoanShr] at hno; exact ih hno
  | loanShr _ _ ih => simp only [SymValCtx.plug, SymVal.containsLoanShr, Bool.or_eq_false_iff] at hno; exact ih hno.2
  | tuple _ C _ ih | variant _ _ _ _ C _ ih | array _ _ C _ ih | slice _ _ C _ ih =>
    simp only [SymValCtx.plug] at hno; rw [SymVal.containsLoanShr] at hno
    exact ih (osib_containsLoanShr_list_false hno (C.plug (.loanShr ℓ snap)) (by simp))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_findLoanShr?_setAnon_eq {Ω : SymState} {u : LLBC.Unnamed} {v_sym : SymVal}
    (hnone : Ω.getAnon? u = none) (hno : ∀ ℓ, v_sym.containsLoanShr ℓ = false) (ℓ : LLBC.Loan) :
    findLoanShr? (Ω.setAnon u v_sym) ℓ = findLoanShr? Ω ℓ := by
  unfold findLoanShr?
  have hloc : (Ω.setAnon u v_sym).locals = Ω.locals := rfl
  have hgl : ∀ x, (Ω.setAnon u v_sym).getLocal? x = Ω.getLocal? x := fun _ => rfl
  simp only [hloc, hgl]
  cases Ω.locals.toList.findSome? _ with
  | some _ => rfl
  | none =>
    let fa₂ : LLBC.Unnamed × SymVal → Option SymReadTarget := fun (u', _) =>
      match (Ω.setAnon u v_sym).getAnon? u' with | some v' => (findLoanShrInVal? ℓ v').map fun C => .symHole (.anonHole u' C) | none => none
    let fa₁ : LLBC.Unnamed × SymVal → Option SymReadTarget := fun (u', _) =>
      match Ω.getAnon? u' with | some v' => (findLoanShrInVal? ℓ v').map fun C => .symHole (.anonHole u' C) | none => none
    have han : (Ω.setAnon u v_sym).anons.toList.findSome? fa₂ = Ω.anons.toList.findSome? fa₁ := by
      rw [oss_findSome?_filter_of_none (fun p : LLBC.Unnamed × SymVal => !(p.1 == u)) fa₂ (Ω.setAnon u v_sym).anons.toList fun ⟨u', _⟩ _ hp => by
        have heq : u' = u := by simpa using hp
        subst heq; dsimp only [fa₂]; simp [SymState.getAnon?_setAnon_self, oss_findLoanShrInVal?_eq_none_of_not_contains ℓ v_sym (hno ℓ)]]
      change ((Ω.anons.insert u v_sym).toList.filter (fun p => !(p.1 == u))).findSome? fa₂ = _
      rw [oss_extTreeMap_insert_none_filter_eq Ω.anons v_sym hnone]
      refine oss_findSome?_congr fun ⟨u', v'⟩ hmem => ?_
      have hne : u ≠ u' := fun h => by subst h; have := (Ω.getAnon?_eq_some_iff_mem_toList u v').mpr hmem; rw [hnone] at this; cases this
      dsimp only [fa₂, fa₁]; simp only [SymState.getAnon?_setAnon_ne Ω v_sym hne]
    change (match (Ω.setAnon u v_sym).anons.toList.findSome? fa₂ with | some t => some t | none => _) =
      (match Ω.anons.toList.findSome? fa₁ with | some t => some t | none => _)
    rw [han]; rfl

mutual
  private theorem oss_EvalSymVal_congr_loanShr {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {Γ : SymValEnv ctx}
      (hstat_eq : ∀ ℓ, Ω₂.getStaticLoan? ℓ = Ω₁.getStaticLoan? ℓ)
      (hpres : ∀ ℓ t snap, findLoanShr? Ω₁ ℓ = some t → t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ snap) →
        findLoanShr? Ω₂ ℓ = some t ∧ t.read? Ω₂ = some (.loanShr ℓ snap)) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglob Ω₁ Γ v τ a → EvalSymVal krate opaqueAdts ctx sglob Ω₂ Γ v τ a
    | _, _, _, .bool b => .bool b | _, _, _, .uint uty n u hu => .uint uty n u hu
    | _, _, _, .sint ity n i hi => .sint ity n i hi | _, _, _, .char c => .char c
    | _, _, _, .fnDef hfp heq => .fnDef hfp heq | _, _, _, .boxDerefPtr heqTy heq => .boxDerefPtr heqTy heq
    | _, _, _, .sym hget heqTy heq => .sym hget heqTy heq | _, _, _, .symB hget heqTy heq => .symB hget heqTy heq
    | _, _, _, .symSliceAsArray hget heqTy heq => .symSliceAsArray hget heqTy heq
    | _, _, _, .symBSliceAsArray hget heqTy heq => .symBSliceAsArray hget heqTy heq
    | _, _, _, .box hinner => .box (oss_EvalSymVal_congr_loanShr hstat_eq hpres hinner)
    | _, _, _, .borrowMut hinner => .borrowMut (oss_EvalSymVal_congr_loanShr hstat_eq hpres hinner)
    | _, _, _, .borrowShrLocal hfind ht hread hsnap =>
      let ⟨hf₂, hr₂⟩ := hpres _ _ _ hfind ht hread; .borrowShrLocal hf₂ ht hr₂ (oss_EvalSymVal_congr_loanShr hstat_eq hpres hsnap)
    | _, _, _, .borrowRes hfind ht hread hsnap =>
      let ⟨hf₂, hr₂⟩ := hpres _ _ _ hfind ht hread; .borrowRes hf₂ ht hr₂ (oss_EvalSymVal_congr_loanShr hstat_eq hpres hsnap)
    | _, _, _, .borrowShrStatic hsglob hloan heqTy heq => .borrowShrStatic hsglob hloan heqTy heq
    | _, _, _, .borrowShrDynStatic hstat hnotGlob hget heqTy heq =>
      .borrowShrDynStatic (by rw [hstat_eq]; exact hstat) hnotGlob hget heqTy heq
    | _, _, _, .loanShr hsnap => .loanShr (oss_EvalSymVal_congr_loanShr hstat_eq hpres hsnap)
    | _, _, _, .array heqTy hlen helems => .array heqTy hlen (oss_EvalSymValList_congr_loanShr hstat_eq hpres helems)
    | _, _, _, .slice heqTy helems => .slice heqTy (oss_EvalSymValList_congr_loanShr hstat_eq hpres helems)
    | _, _, _, .arrayAsSlice heqTy helems => .arrayAsSlice heqTy (oss_EvalSymValList_congr_loanShr hstat_eq hpres helems)
    | _, _, _, .sliceAsArray heqTy hlen helems => .sliceAsArray heqTy hlen (oss_EvalSymValList_congr_loanShr hstat_eq hpres helems)
    | _, _, _, .tuple htup heq ha => .tuple (oss_EvalSymValTuple_congr_loanShr hstat_eq hpres htup) heq ha
    | _, _, _, .pattern hbase heq => .pattern (oss_EvalSymVal_congr_loanShr hstat_eq hpres hbase) heq
    | _, _, _, .structAdt hfields htup hpack => .structAdt hfields (oss_EvalSymValTuple_congr_loanShr hstat_eq hpres htup) hpack
    | _, _, _, .enumAdt hfields htup hpack => .enumAdt hfields (oss_EvalSymValTuple_congr_loanShr hstat_eq hpres htup) hpack

  private theorem oss_EvalSymValList_congr_loanShr {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {Γ : SymValEnv ctx}
      (hstat_eq : ∀ ℓ, Ω₂.getStaticLoan? ℓ = Ω₁.getStaticLoan? ℓ)
      (hpres : ∀ ℓ t snap, findLoanShr? Ω₁ ℓ = some t → t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ snap) →
        findLoanShr? Ω₂ ℓ = some t ∧ t.read? Ω₂ = some (.loanShr ℓ snap)) :
      ∀ {es : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        EvalSymValList krate opaqueAdts ctx sglob Ω₁ Γ es elemTy as' → EvalSymValList krate opaqueAdts ctx sglob Ω₂ Γ es elemTy as'
    | _, _, _, .nil elemTy => .nil elemTy
    | _, _, _, .cons hhd htl => .cons (oss_EvalSymVal_congr_loanShr hstat_eq hpres hhd) (oss_EvalSymValList_congr_loanShr hstat_eq hpres htl)

  private theorem oss_EvalSymValTuple_congr_loanShr {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {Γ : SymValEnv ctx}
      (hstat_eq : ∀ ℓ, Ω₂.getStaticLoan? ℓ = Ω₁.getStaticLoan? ℓ)
      (hpres : ∀ ℓ t snap, findLoanShr? Ω₁ ℓ = some t → t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ snap) →
        findLoanShr? Ω₂ ℓ = some t ∧ t.read? Ω₂ = some (.loanShr ℓ snap)) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglob Ω₁ Γ vs τs tup → EvalSymValTuple krate opaqueAdts ctx sglob Ω₂ Γ vs τs tup
    | _, _, _, .nil => .nil
    | _, _, _, .single ha => .single (oss_EvalSymVal_congr_loanShr hstat_eq hpres ha)
    | _, _, _, .cons hhd htl => .cons (oss_EvalSymVal_congr_loanShr hstat_eq hpres hhd) (oss_EvalSymValTuple_congr_loanShr hstat_eq hpres htl)
end

private theorem oss_evalSymVal_setAnon_iff {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValEnv ctx} {u : LLBC.Unnamed} {v_sym : SymVal}
    (hnone : Ω.getAnon? u = none) (hno_shr : ∀ ℓ, v_sym.containsLoanShr ℓ = false)
    {w : SymVal} {τ : SymTy} {a : ctx.carrier τ} :
    EvalSymVal krate opaqueAdts ctx sglob (Ω.setAnon u v_sym) Γ w τ a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω Γ w τ a := by
  constructor <;> intro hev
  · refine oss_EvalSymVal_congr_loanShr (Ω₁ := Ω.setAnon u v_sym) (Ω₂ := Ω) (fun _ => rfl) (fun ℓ t snap hf ht hr =>
      ⟨(oss_findLoanShr?_setAnon_eq hnone hno_shr ℓ).symm.trans hf, ?_⟩) hev
    cases t with
    | symHole sh =>
      cases sh with
      | localHole _ _ => exact hr
      | anonHole u' _ =>
        by_cases hu : u = u'
        · subst hu; simp only [SymReadTarget.read?, SymHole.read?, SymState.getAnon?_setAnon_self] at hr
          exact False.elim (oss_extract?_not_loanShr_of_not_contains (hno_shr ℓ) hr)
        · simpa [SymReadTarget.read?, SymHole.read?, SymState.getAnon?_setAnon_ne Ω v_sym hu] using hr
    | absHole _ _ _ => exact hr
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
  · refine oss_EvalSymVal_congr_loanShr (Ω₁ := Ω) (Ω₂ := Ω.setAnon u v_sym) (fun _ => rfl) (fun ℓ t snap hf ht hr =>
      ⟨(oss_findLoanShr?_setAnon_eq hnone hno_shr ℓ).trans hf, ?_⟩) hev
    cases t with
    | symHole sh =>
      cases sh with
      | localHole _ _ => exact hr
      | anonHole u' _ =>
        have hne : u ≠ u' := fun heq => by subst heq; simp [SymReadTarget.read?, SymHole.read?, hnone] at hr
        simpa [SymReadTarget.read?, SymHole.read?, SymState.getAnon?_setAnon_ne Ω v_sym hne] using hr
    | absHole _ _ _ => exact hr
    | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

/-- Insert a fresh anonymous slot `u ↦ v_sym` (`Ω.getAnon? u = none`, without `.loanShr` defs) into `AnonMutPayloads`. -/
theorem AnonMutPayloads_insert_fresh {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) {u : LLBC.Unnamed} (v_sym : SymVal)
    (hnone : Ω.getAnon? u = none) (hno_shr : ∀ ℓ, v_sym.containsLoanShr ℓ = false)
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin (Ω.setAnon u v_sym) env_exec anonApp? ⊣⊢@{IProp GF}
      AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? u v_sym ∗
        AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? := by
  have hslot_eq : ∀ u' v',
      AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin (Ω.setAnon u v_sym) env_exec anonApp? u' v' ⊣⊢@{IProp GF}
      AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? u' v' := fun u' v' => by
    unfold AnonMutSlot; cases anonTy? u' <;> cases anonApp? u' <;> try exact ⟨.rfl, .rfl⟩
    exact ⟨oss_AnonValMutPayloads_mono_id env ctx bridge L γt slotRes slotRes U opaqueAdts sglobSig
        (Ω.setAnon u v_sym) Ω env_exec placePin (fun _ _ _ => .rfl) (oss_evalSymVal_setAnon_iff hnone hno_shr).mp v' _,
      oss_AnonValMutPayloads_mono_id env ctx bridge L γt slotRes slotRes U opaqueAdts sglobSig
        Ω (Ω.setAnon u v_sym) env_exec placePin (fun _ _ _ => .rfl) (oss_evalSymVal_setAnon_iff hnone hno_shr).mpr v' _⟩
  unfold AnonMutPayloads
  refine (BigSepL.bigSepL_perm (oss_extTreeMap_insert_none_perm Ω.anons v_sym hnone)).trans (BigSepL.bigSepL_cons.trans ⟨?_, ?_⟩)
  · refine BI.sep_mono (hslot_eq u v_sym).1 ?_; apply BigSepL.bigSepL_mono; intro _ p _; exact (hslot_eq p.1 p.2).1
  · refine BI.sep_mono (hslot_eq u v_sym).2 ?_; apply BigSepL.bigSepL_mono; intro _ p _; exact (hslot_eq p.1 p.2).2

/-- Extract an existing anonymous slot `u ↦ v_sym` (`Ω.getAnon? u = some v_sym`, without `.loanShr` defs) out of `AnonMutPayloads`. -/
theorem AnonMutPayloads_extract {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) {u : LLBC.Unnamed} {v_sym : SymVal}
    (hsome : Ω.getAnon? u = some v_sym) (hno_shr : ∀ ℓ, v_sym.containsLoanShr ℓ = false)
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? ⊣⊢@{IProp GF}
      AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin (Ω.eraseAnon u) env_exec anonApp? u v_sym ∗
        AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin (Ω.eraseAnon u) env_exec anonApp? := by
  have hset : (Ω.eraseAnon u).setAnon u v_sym = Ω := by
    refine SymState.ext rfl ?_ rfl rfl; dsimp only [SymState.setAnon, SymState.eraseAnon]
    apply Std.ExtTreeMap.ext_getElem?; intro u'; rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase]
    by_cases heq : u = u'
    · subst heq; simpa [Std.ReflCmp.compare_self, SymState.getAnon?] using hsome.symm
    · have hc : ¬ (compare u u' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h); simp [hc]
  have hnone_er : (Ω.eraseAnon u).getAnon? u = none := by simp [SymState.getAnon?, SymState.eraseAnon]
  conv => lhs; rw [← hset]
  exact AnonMutPayloads_insert_fresh env ctx bridge L γt slotRes U opaqueAdts sglobSig
    anonTy? placePin (Ω.eraseAnon u) env_exec v_sym hnone_er hno_shr anonApp?

/-- Erase an anonymous slot `u ↦ v_sym` (`Ω.getAnon? u = some v_sym`, without `.loanShr` defs) from `AnonMutPayloads`. -/
theorem AnonMutPayloads_erase {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (Ω : SymState) (env_exec : SymExecEnv ctx) {u : LLBC.Unnamed} {v_sym : SymVal}
    (hsome : Ω.getAnon? u = some v_sym) (hno_shr : ∀ ℓ, v_sym.containsLoanShr ℓ = false)
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin (Ω.eraseAnon u) env_exec anonApp? := by
  iintro H; icases (AnonMutPayloads_extract env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy?
    placePin Ω env_exec hsome hno_shr anonApp?).1 $$ H with ⟨_, H'⟩; iexact H'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem oss_NestedInnerAddrPins_stripTopPat (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ : LLBC.Loan) (nextIdx : RegionVar → Nat) (v : SymVal) :
    ∀ τ : SymTy,
      NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ nextIdx v (ossStripTopPat τ) =
        NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ nextIdx v τ
  | .pattern base _ => by
    rw [ossStripTopPat, oss_NestedInnerAddrPins_stripTopPat krate L io placePin ℓ nextIdx v base]
    conv => rhs; rw [NestedInnerAddrPinsStep.eq_def]
  | .scalar _ | .tuple _ | .adt _ _ _ _ _ | .array _ _ | .slice _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnPtr _ _ | .fnDef _ _ | .typeVar _ | .traitType _ _ | .never => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem oss_NestedInnerAddrPins_eq_emp_of_tag_zero (krate : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ : LLBC.Loan) (nextIdx : RegionVar → Nat)
    {v : SymVal} (ht : ossValShapeTag v = 0) (τ : SymTy) :
    NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ nextIdx v τ = (iprop(emp), nextIdx) := by
  rw [← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L io placePin ℓ nextIdx v τ]
  generalize hτ : ossStripTopPat τ = τ'
  cases τ' with
  | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
  | box _ | tuple _ | adt _ _ _ _ _ | array _ _ | slice _ =>
    rw [NestedInnerAddrPinsStep.eq_def]; dsimp only; cases v <;> first | contradiction | rfl
  | ref _ _ kd =>
    cases kd with
    | Shared => rw [NestedInnerAddrPinsStep.eq_def]
    | Mut => rw [NestedInnerAddrPinsStep.eq_def]; dsimp only; cases v <;> first | contradiction | rfl
  | _ => rw [NestedInnerAddrPinsStep.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem oss_NestedInnerAddrPinsList_step (krate : Crate)
    {L₁ L₂ io₁ io₂ : LLBC.Loan → LLBC.Loan} {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
    {ℓ₁ ℓ₂ : LLBC.Loan} {f : SymVal → SymVal} {inv : SymVal → Prop} :
    ∀ (vs : List SymVal),
      (∀ w ∈ vs, ∀ nextIdx τ', inv w →
        NestedInnerAddrPinsStep (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (f w) τ' =
          NestedInnerAddrPinsStep (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx w τ') →
      ∀ (nextIdx : RegionVar → Nat) (τs : List SymTy), (∀ w ∈ vs, inv w) →
        NestedInnerAddrPinsList (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (vs.map f) τs =
          NestedInnerAddrPinsList (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx vs τs
  | [], _, _, _, _ => by rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; rfl
  | _ :: _, _, _, [], _ => by rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; rfl
  | v :: vs', ih, nextIdx, τ :: τs', hvs => by
    rw [NestedInnerAddrPinsList.eq_def, NestedInnerAddrPinsList.eq_def]; simp only [List.map_cons]
    rw [ih v (.head _) nextIdx τ (hvs v (.head _))]
    rw [oss_NestedInnerAddrPinsList_step krate vs' (fun w hw => ih w (.tail _ hw))
      (NestedInnerAddrPinsStep (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx v τ).2 τs'
      (fun w hw => hvs w (.tail _ hw))]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
private theorem oss_NestedInnerAddrPins_map (krate : Crate)
    {L₁ L₂ io₁ io₂ : LLBC.Loan → LLBC.Loan} {placePin₁ placePin₂ : BackSlotKey → List MrPlace}
    {ℓ₁ ℓ₂ : LLBC.Loan} {f : SymVal → SymVal} {fLoan : LLBC.Loan → LLBC.Loan} (hf : OssSymValMapSpec f fLoan)
    {inv : SymVal → Prop} (hinv : OssSymValSubClosed inv) (hbm_sub : ∀ ℓ w, inv (.borrowMut ℓ w) → inv w)
    (hpin : ∀ r, placePin₂ (.loanInner (io₂ ℓ₂) r) = placePin₁ (.loanInner (io₁ ℓ₁) r))
    (hL_bm : ∀ ℓ w, inv (.borrowMut ℓ w) → L₂ (fLoan ℓ) = L₁ ℓ)
    (nextIdx : RegionVar → Nat) (v : SymVal) (τ : SymTy) (hv : inv v) :
    NestedInnerAddrPinsStep (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (f v) τ =
      NestedInnerAddrPinsStep (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx v τ := by
  induction v using SymVal.ind generalizing nextIdx τ with
  | box w ih =>
    rw [hf.box_eq,
        ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (.box (f w)) τ,
        ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx (.box w) τ]
    generalize hτ : ossStripTopPat τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | box τ_in => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; exact ih nextIdx τ_in (hinv.box_sub w hv)
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
    | _ => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
  | borrowMut ℓ_in w_in ih =>
    rw [hf.bm_eq,
        ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (.borrowMut (fLoan ℓ_in) (f w_in)) τ,
        ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx (.borrowMut ℓ_in w_in) τ]
    generalize hτ : ossStripTopPat τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | ref r τ_in kd =>
      cases kd with
      | Shared => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      | Mut =>
        rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only
        rw [hpin r, hL_bm ℓ_in w_in hv]
        cases τ_in.hasBorrows with
        | false => rfl
        | true => rw [ih _ τ_in (hbm_sub ℓ_in w_in hv)]
    | _ => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
  | tuple vs ih =>
    rw [hf.tup_eq,
        ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (.tuple (vs.map f)) τ,
        ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx (.tuple vs) τ]
    generalize hτ : ossStripTopPat τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | tuple τs =>
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
      exact oss_NestedInnerAddrPinsList_step (GF := GF) krate vs ih nextIdx τs (hinv.tup_sub vs hv)
    | adt id rs ts cs trs =>
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only
      cases structFieldSymTys? krate id rs ts cs trs with
      | none => rfl
      | some fTys => exact oss_NestedInnerAddrPinsList_step (GF := GF) krate vs ih nextIdx fTys (hinv.tup_sub vs hv)
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
    | _ => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
  | variant tyId vid disc vs ih =>
    rw [hf.var_eq,
        ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (.variant tyId vid disc (vs.map f)) τ,
        ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx (.variant tyId vid disc vs) τ]
    generalize hτ : ossStripTopPat τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | adt id rs ts cs trs =>
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only
      by_cases h : (tyId == id) = true
      · simp only [h, ↓reduceIte]
        cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
        | none => rfl
        | some vTys => exact oss_NestedInnerAddrPinsList_step (GF := GF) krate vs ih nextIdx vTys (hinv.var_sub tyId vid disc vs hv)
      · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
    | _ => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
  | array et es ih =>
    obtain ⟨et', heq⟩ := hf.arr_eq et es
    rw [heq,
        ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (.array et' (es.map f)) τ,
        ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx (.array et es) τ]
    generalize hτ : ossStripTopPat τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | array elemTy _ | slice elemTy =>
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only; simp only [List.map_map, Function.comp_def]
      exact oss_NestedInnerAddrPinsList_step (GF := GF) krate es ih nextIdx (es.map fun _ => elemTy) (hinv.arr_sub et es hv)
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
    | _ => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
  | slice et es ih =>
    obtain ⟨et', heq⟩ := hf.sl_eq et es
    rw [heq,
        ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (.slice et' (es.map f)) τ,
        ← oss_NestedInnerAddrPins_stripTopPat (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx (.slice et es) τ]
    generalize hτ : ossStripTopPat τ = τ'
    cases τ' with
    | pattern b p => exact False.elim (ossStripTopPat_not_pattern τ b p hτ)
    | array elemTy _ | slice elemTy =>
      rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]; dsimp only; simp only [List.map_map, Function.comp_def]
      exact oss_NestedInnerAddrPinsList_step (GF := GF) krate es ih nextIdx (es.map fun _ => elemTy) (hinv.sl_sub et es hv)
    | ref _ _ kd => cases kd <;> rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
    | _ => rw [NestedInnerAddrPinsStep.eq_def, NestedInnerAddrPinsStep.eq_def]
  | loanShr _ _ _ | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    rw [oss_NestedInnerAddrPins_eq_emp_of_tag_zero (GF := GF) krate L₂ io₂ placePin₂ ℓ₂ nextIdx (hf.tag_eq _) τ,
        oss_NestedInnerAddrPins_eq_emp_of_tag_zero (GF := GF) krate L₁ io₁ placePin₁ ℓ₁ nextIdx rfl τ]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_mapSpec_substLoan (ℓ_new ℓ_old : LLBC.Loan) :
    OssSymValMapSpec (SymVal.substLoan ℓ_new ℓ_old) (fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ) where
  tag_eq v := by rw [SymVal.substLoan.eq_def]; cases v <;> rfl
  box_eq _ := by rw [SymVal.substLoan.eq_def]
  bm_eq _ _ := by rw [SymVal.substLoan.eq_def]
  tup_eq _ := by rw [SymVal.substLoan.eq_def]; simp
  var_eq _ _ _ _ := by rw [SymVal.substLoan.eq_def]; simp
  arr_eq et _ := ⟨et, by rw [SymVal.substLoan.eq_def]; simp⟩
  sl_eq et _ := ⟨et, by rw [SymVal.substLoan.eq_def]; simp⟩

/-- Transport `AnonMutPayloads` across `Ω.substLoan ℓ_new ℓ_old` and `InterpAbsDag_renameLoanKey_wit`. -/
theorem AnonMutPayloads_substLoan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L L' : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes slotRes' : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) {placePin placePin' : BackSlotKey → List MrPlace}
    {Ω : SymState} {env_exec env_exec' : SymExecEnv ctx} (ℓ_new ℓ_old : LLBC.Loan) (sw_tot : LLBC.Loan → LLBC.Loan)
    (huniq : Ω.UniqueLoanDefs) (hfresh : Ω.LoanFresh ℓ_new)
    (hstat : StaticGlobalSigValid Ω sglobSig) (hno_old_stat : Ω.getStaticLoan? ℓ_old = none)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hsr_loan : ∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan (if ℓ == ℓ_old then ℓ_new else ℓ)) = slotRes (.loan ℓ))
    (hvals : env_exec'.vals = env_exec.vals)
    (hio_tot : ∀ x ∈ Ω.allLoans, sw_tot (env_exec.innerOrigin x) = env_exec'.innerOrigin (if x == ℓ_old then ℓ_new else x))
    (hpin : ∀ o r, placePin' (.loanInner (sw_tot o) r) = placePin (.loanInner o r))
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L' γt slotRes' U opaqueAdts sglobSig anonTy? placePin'
        (Ω.substLoan ℓ_new ℓ_old) env_exec' anonApp? := by
  have hsub_closed : OssSymValSubClosed (fun w : SymVal => ∀ ℓ, w.containsLoan ℓ = true → Ω.containsLoan ℓ) :=
    ⟨fun _ h ℓ hc => h ℓ (by simpa [SymVal.containsLoan] using hc),
     fun _ h f hf ℓ hc => h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hc⟩),
     fun _ _ _ _ h f hf ℓ hc => h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hc⟩),
     fun _ _ h f hf ℓ hc => h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hc⟩),
     fun _ _ h f hf ℓ hc => h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨f, hf, hc⟩)⟩
  have hno_closed : OssSymValSubClosed (fun w : SymVal => w.containsLoan ℓ_new = false) :=
    ⟨fun _ h => by simpa [SymVal.containsLoan] using h,
     fun _ h => osib_containsLoan_list_false (by rw [SymVal.containsLoan] at h; exact h),
     fun _ _ _ _ h => osib_containsLoan_list_false (by rw [SymVal.containsLoan] at h; exact h),
     fun _ _ h => osib_containsLoan_list_false (by rw [SymVal.containsLoan] at h; exact h),
     fun _ _ h => osib_containsLoan_list_false (by rw [SymVal.containsLoan] at h; exact h)⟩
  unfold AnonMutPayloads
  change ([∗list] p ∈ Ω.anons.toList, _) ⊢ ([∗list] p ∈ (Ω.anons.map fun _ val => val.substLoan ℓ_new ℓ_old).toList, _)
  rw [oss_extTreeMap_map_toList_eq Ω.anons (SymVal.substLoan ℓ_new ℓ_old), BigSepL.bigSepL_map]
  apply BigSepL.bigSepL_mono; intro _ ⟨u, v⟩ hmem
  have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
  unfold AnonMutSlot; cases anonTy? u <;> cases anonApp? u <;> try exact .rfl
  refine oss_AnonValMutPayloads_map env ctx bridge γt U opaqueAdts sglobSig (oss_mapSpec_substLoan ℓ_new ℓ_old) hsub_closed
    (fun ℓ w τ_in hsub => ?_) v _ fun ℓ hc => Or.inr (Or.inl ⟨u, v, hu, hc⟩)
  have hv_fr : (SymVal.borrowMut ℓ w).containsLoan ℓ_new = false := Bool.eq_false_iff.mpr fun hc => hfresh (hsub ℓ_new hc)
  simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv_fr
  have hne : ℓ ≠ ℓ_new := hv_fr.1.symm
  have hℓ_all : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (hsub ℓ (by simp [SymVal.containsLoan]))
  have hpins_eq : NestedInnerAddrPins (GF := GF) krate L' env_exec'.innerOrigin placePin'
      (if ℓ == ℓ_old then ℓ_new else ℓ) (fun _ => 0) (w.substLoan ℓ_new ℓ_old) τ_in =
      NestedInnerAddrPins (GF := GF) krate L env_exec.innerOrigin placePin ℓ (fun _ => 0) w τ_in :=
    congrArg Prod.fst (oss_NestedInnerAddrPins_map (GF := GF) krate (oss_mapSpec_substLoan ℓ_new ℓ_old) hno_closed
      (fun _ _ h => by simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at h; exact h.2)
      (fun r => by rw [← hio_tot ℓ hℓ_all, hpin])
      (fun ℓ_in _ h => by simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h; exact osib_substLoan_loan_eq hL_new hL_ne h.1.symm)
      (fun _ => 0) w τ_in hv_fr.2)
  iintro ⟨%a_in, %⟨hev, hbr⟩, Hpay, Hpins⟩; iexists a_in
  isplitr
  · ipureintro; refine ⟨?_, hbr⟩; rw [hvals]
    have hno_ls : w.containsLoanShr ℓ_new = false := Bool.eq_false_iff.mpr fun h => by
      have hc := SymVal.containsLoan_of_containsLoanShr h; rw [hv_fr.2] at hc; cases hc
    have hno_br : w.containsBorrowShrRes ℓ_new = false := Bool.eq_false_iff.mpr fun h => by
      have hc := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hv_fr.2] at hc; cases hc
    exact EvalSymVal_substLoan ℓ_new ℓ_old huniq hfresh hstat hno_old_stat hev ⟨hno_ls, hno_br⟩
  rw [oss_LoanMutSlotPayload_rename_eq env ctx bridge γt U τ_in a_in (osib_substLoan_loan_eq hL_new hL_ne hne)
        (congrFun (congrFun (hsr_loan ℓ hne) τ_in) a_in), hpins_eq]
  iframe Hpay Hpins

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_map_attach_substSymB (σ_new σ_old : SymId) (xs : List SymVal) :
    (xs.attach.map fun ⟨x, _⟩ => x.substSymB σ_new σ_old) = xs.map (SymVal.substSymB σ_new σ_old) :=
  oss_map_attach_eq xs (SymVal.substSymB σ_new σ_old)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_mapSpec_substSymB (σ_new σ_old : SymId) :
    OssSymValMapSpec (SymVal.substSymB σ_new σ_old) id where
  tag_eq v := by rw [SymVal.substSymB.eq_def]; cases v with | symB _ _ => dsimp only; split <;> rfl | _ => rfl
  box_eq _ := by rw [SymVal.substSymB.eq_def]
  bm_eq _ _ := by rw [SymVal.substSymB.eq_def]; rfl
  tup_eq _ := by rw [SymVal.substSymB.eq_def]; simp
  var_eq _ _ _ _ := by rw [SymVal.substSymB.eq_def]; simp
  arr_eq et _ := ⟨et, by rw [SymVal.substSymB.eq_def]; simp⟩
  sl_eq et _ := ⟨et, by rw [SymVal.substSymB.eq_def]; simp⟩

private def ossReadTargetSubstSymB (σ_new σ_old : SymId) : SymReadTarget → SymReadTarget
  | .symHole (.localHole x C) => .symHole (.localHole x (C.substSymB σ_new σ_old))
  | .symHole (.anonHole u C) => .symHole (.anonHole u (C.substSymB σ_new σ_old))
  | .absHole aid idx C => .absHole aid idx (C.substSymB σ_new σ_old)
  | t => t

mutual
  private theorem oss_findLoanShrInVal?_substSymB (σ_new σ_old : SymId) (ℓ : LLBC.Loan) (v : SymVal) :
      findLoanShrInVal? ℓ (v.substSymB σ_new σ_old) = (findLoanShrInVal? ℓ v).map (SymValCtx.substSymB σ_new σ_old) := by
    rw [findLoanShrInVal?.eq_def, SymVal.substSymB.eq_def]
    cases v with
    | loanShr ℓ' snap =>
      rw [findLoanShrInVal?.eq_def]; dsimp only
      by_cases h : (ℓ' == ℓ) = true
      · simp [h, SymValCtx.substSymB]
      · simp [Bool.eq_false_iff.mpr h, oss_findLoanShrInVal?_substSymB σ_new σ_old ℓ snap, Option.map_map, Function.comp_def, SymValCtx.substSymB]
    | borrowMut _ inner | box inner =>
      rw [findLoanShrInVal?.eq_def]
      simp [oss_findLoanShrInVal?_substSymB σ_new σ_old ℓ inner, Option.map_map, Function.comp_def, SymValCtx.substSymB]
    | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
      rw [findLoanShrInVal?.eq_def]
      simp [oss_findLoanShrInList?_substSymB σ_new σ_old ℓ fs, Option.map_map, Function.comp_def, SymValCtx.substSymB]
    | symB _ _ => rw [findLoanShrInVal?.eq_def]; rfl
    | _ => rw [findLoanShrInVal?.eq_def]; rfl
  termination_by sizeOf v

  private theorem oss_findLoanShrInList?_substSymB (σ_new σ_old : SymId) (ℓ : LLBC.Loan) (xs : List SymVal) :
      findLoanShrInList? ℓ (xs.map (SymVal.substSymB σ_new σ_old)) =
        (findLoanShrInList? ℓ xs).map fun (pre, C, post) =>
          (pre.map (SymVal.substSymB σ_new σ_old), C.substSymB σ_new σ_old, post.map (SymVal.substSymB σ_new σ_old)) := by
    rw [findLoanShrInList?.eq_def]
    cases xs with
    | nil => rw [findLoanShrInList?.eq_def]; rfl
    | cons x rest =>
      rw [findLoanShrInList?.eq_def]; simp only [List.map_cons, oss_findLoanShrInVal?_substSymB σ_new σ_old ℓ x]
      cases findLoanShrInVal? ℓ x with
      | some _ => rfl
      | none => simp [oss_findLoanShrInList?_substSymB σ_new σ_old ℓ rest, Option.map_map, Function.comp_def]
  termination_by sizeOf xs
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_findLoanShr?_substSymB (σ_new σ_old : SymId) (Ω : SymState) (ℓ : LLBC.Loan) :
    findLoanShr? (Ω.substSymB σ_new σ_old) ℓ = (findLoanShr? Ω ℓ).map (ossReadTargetSubstSymB σ_new σ_old) := by
  have hfm : ∀ {α α' β β' : Type _} (xs : List α) (g : α → α') (f₁ : α → Option β) (f₂ : α' → Option β') (h : β → β'),
      (∀ x ∈ xs, f₂ (g x) = (f₁ x).map h) → (xs.map g).findSome? f₂ = (xs.findSome? f₁).map h := by
    intro _ _ _ _ xs g f₁ f₂ h hfg; induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.findSome?_cons]; rw [hfg x (.head _)]
      cases f₁ x with | some _ => rfl | none => exact ih fun y hy => hfg y (.tail _ hy)
  have hmatch : ∀ {o₁ o₂ r₁ r₂ : Option SymReadTarget},
      o₂ = o₁.map (ossReadTargetSubstSymB σ_new σ_old) →
      r₂ = r₁.map (ossReadTargetSubstSymB σ_new σ_old) →
      (match o₂ with | some t => some t | none => r₂) =
        (match o₁ with | some t => some t | none => r₁).map (ossReadTargetSubstSymB σ_new σ_old) := by
    intro o₁ _ _ _ ho hr; subst ho hr; cases o₁ <;> rfl
  have hloc_map : (Ω.substSymB σ_new σ_old).locals = Ω.locals.map (fun _ s => s.substSymB σ_new σ_old) := rfl
  have han_map : (Ω.substSymB σ_new σ_old).anons = Ω.anons.map (fun _ v => v.substSymB σ_new σ_old) := rfl
  have habs_map : (Ω.substSymB σ_new σ_old).abs = Ω.abs.map (RegionAbs.substSymB σ_new σ_old) := rfl
  unfold findLoanShr?
  refine hmatch ?_ (hmatch ?_ (hmatch ?_ ?_))
  · rw [hloc_map, oss_extTreeMap_map_toList_eq Ω.locals (LocalSlot.substSymB σ_new σ_old)]
    apply hfm; intro ⟨x, _⟩ _
    simp only [SymState.substSymB_getLocal?]
    cases Ω.getLocal? x with
    | none => rfl
    | some s => cases s with | dead _ => rfl | live v => simp [LocalSlot.substSymB, oss_findLoanShrInVal?_substSymB, Option.map_map, Function.comp_def, ossReadTargetSubstSymB]
  · rw [han_map, oss_extTreeMap_map_toList_eq Ω.anons (SymVal.substSymB σ_new σ_old)]
    apply hfm; intro ⟨u, _⟩ _
    simp only [SymState.substSymB_getAnon?]
    cases Ω.getAnon? u with
    | none => rfl
    | some v => simp [oss_findLoanShrInVal?_substSymB, Option.map_map, Function.comp_def, ossReadTargetSubstSymB]
  · rw [habs_map]; apply hfm; intro A _
    have hid : (A.substSymB σ_new σ_old).id = A.id := rfl
    rw [hid, SymState.findAbs?_substSymB]
    cases Ω.findAbs? A.id with
    | none => rfl
    | some A' =>
      dsimp only [RegionAbs.substSymB, Option.map_some]; generalize A'.entries = es; generalize (0 : Nat) = idx
      induction es generalizing idx with
      | nil => rfl
      | cons e rest ih =>
        cases e with
        | loanMut _ _ | borrowShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => exact ih (idx + 1)
        | borrowMut ℓ₀ v₀ =>
          rw [List.map_cons]
          conv => lhs; arg 2; whnf
          conv => rhs; arg 2; arg 2; whnf
          dsimp only [AbsProjEntry.substSymB, AbsProjEntry.val?, Option.bind]
          have h_eq := oss_findLoanShrInVal?_substSymB σ_new σ_old ℓ (.borrowMut ℓ₀ v₀)
          rw [SymVal.substSymB.eq_def] at h_eq
          rw [h_eq]
          cases findLoanShrInVal? ℓ (.borrowMut ℓ₀ v₀) with | some _ => rfl | none => exact ih (idx + 1)
        | loanShr ℓ₀ v₀ =>
          rw [List.map_cons]
          conv => lhs; arg 2; whnf
          conv => rhs; arg 2; arg 2; whnf
          dsimp only [AbsProjEntry.substSymB, AbsProjEntry.val?, Option.bind]
          have h_eq := oss_findLoanShrInVal?_substSymB σ_new σ_old ℓ (.loanShr ℓ₀ v₀)
          rw [SymVal.substSymB.eq_def] at h_eq
          rw [h_eq]
          cases findLoanShrInVal? ℓ (.loanShr ℓ₀ v₀) with | some _ => rfl | none => exact ih (idx + 1)
  · simp [SymState.substSymB_getStaticLoan?, Option.map_map, Function.comp_def, ossReadTargetSubstSymB]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_readTarget_read?_substSymB (σ_new σ_old : SymId) (Ω : SymState)
    {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some (.loanShr ℓ snap)) :
    (ossReadTargetSubstSymB σ_new σ_old t).isHoleTarget = true ∧
      (ossReadTargetSubstSymB σ_new σ_old t).read? (Ω.substSymB σ_new σ_old) = some (.loanShr ℓ (snap.substSymB σ_new σ_old)) := by
  have hex_step : ∀ {C : SymValCtx} {root : SymVal}, C.extract? root = some (.loanShr ℓ snap) →
      (C.substSymB σ_new σ_old).extract? (root.substSymB σ_new σ_old) = some (.loanShr ℓ (snap.substSymB σ_new σ_old)) := fun hc => by
    rw [SymValCtx.extract?_eq_some_iff.mp hc, SymValCtx.substSymB_plug, SymValCtx.extract?_plug, SymVal.substSymB.eq_def]
  cases t with
  | symHole sh =>
    cases sh with
    | localHole x C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i s; cases s <;> simp only at hr <;> try contradiction
      exact ⟨rfl, by simp [ossReadTargetSubstSymB, SymReadTarget.read?, SymHole.read?, SymState.substSymB_getLocal?, hx, LocalSlot.substSymB, hex_step hr]⟩
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      exact ⟨rfl, by simp [ossReadTargetSubstSymB, SymReadTarget.read?, SymHole.read?, SymState.substSymB_getAnon?, hu, hex_step hr]⟩
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
    have hev : (e.substSymB σ_new σ_old).val? = some (v.substSymB σ_new σ_old) := by
      cases e with
      | borrowMut ℓ₀ v₀ | loanShr ℓ₀ v₀ =>
        simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
        rw [SymVal.substSymB.eq_def]; rfl
      | _ => simp [AbsProjEntry.val?] at hv
    exact ⟨rfl, by simp [ossReadTargetSubstSymB, SymReadTarget.read?, SymState.findAbs?_substSymB, hfa, RegionAbs.substSymB, he, hev, hex_step hex]⟩
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_containsSym_list_false {σ : SymId} {xs : List SymVal}
    (h : (xs.attach.any fun ⟨f, _⟩ => f.containsSym σ) = false) : ∀ f ∈ xs, f.containsSym σ = false := fun f hf =>
  Bool.eq_false_iff.mpr fun ht => by rw [List.any_eq_false] at h; exact absurd ht (by simpa using h ⟨f, hf⟩ (List.mem_attach _ _))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oss_readTarget_read?_symFresh {Ω : SymState} {σ_new : SymId}
    (hfresh : Ω.SymFresh σ_new) {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some (.loanShr ℓ snap)) : snap.containsSym σ_new = false := by
  have hex_sub : ∀ {C : SymValCtx} {root : SymVal}, C.extract? root = some (.loanShr ℓ snap) →
      root.containsSym σ_new = false → snap.containsSym σ_new = false := by
    intro C root hc hroot; have hp := SymValCtx.extract?_eq_some_iff.mp hc; subst hp; clear hc
    induction C with
    | hole => simpa [SymValCtx.plug, SymVal.containsSym] using hroot
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih (by simpa [SymValCtx.plug, SymVal.containsSym] using hroot)
    | tuple _ C _ ih | variant _ _ _ _ C _ ih | array _ _ C _ ih | slice _ _ C _ ih =>
      simp only [SymValCtx.plug] at hroot; rw [SymVal.containsSym] at hroot
      exact ih (oss_containsSym_list_false hroot (C.plug (.loanShr ℓ snap)) (by simp))
  cases t with
  | symHole sh =>
    cases sh with
    | localHole x _ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i s; cases s <;> simp only at hr <;> try contradiction
      exact hex_sub hr (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inl ⟨x, _, hx, hc⟩))
    | anonHole u _ =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      exact hex_sub hr (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, _, hu, hc⟩)))
  | absHole aid idx _ =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
    refine hex_sub hex (Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)))
    cases e with
    | borrowMut ℓ₀ v₀ | loanShr ℓ₀ v₀ =>
      simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv
      simpa [AbsProjEntry.containsSym, SymVal.containsSym] using hc
    | _ => simp [AbsProjEntry.val?] at hv
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

mutual
  private theorem oss_EvalSymVal_substSymB {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {Γ₁ Γ₂ : SymValEnv ctx} (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new)
      (hvals_new : Γ₂ σ_new = Γ₁ σ_old) (hvals_ne : ∀ σ, σ ≠ σ_new → Γ₂ σ = Γ₁ σ)
      (hstat_vals : Γ₂.stat = Γ₁.stat) :
      ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ₁ v τ a → v.containsSym σ_new = false →
        EvalSymVal krate opaqueAdts ctx sglob (Ω.substSymB σ_new σ_old) Γ₂ (v.substSymB σ_new σ_old) τ a
    | _, _, _, .bool b, _ => by rw [SymVal.substSymB.eq_def]; exact .bool b
    | _, _, _, .uint uty n u hu, _ => by rw [SymVal.substSymB.eq_def]; exact .uint uty n u hu
    | _, _, _, .sint ity n i hi, _ => by rw [SymVal.substSymB.eq_def]; exact .sint ity n i hi
    | _, _, _, .char c, _ => by rw [SymVal.substSymB.eq_def]; exact .char c
    | _, _, _, .fnDef hfp heq, _ => by rw [SymVal.substSymB.eq_def]; exact .fnDef hfp heq
    | _, _, _, .boxDerefPtr heqTy heq, _ => by rw [SymVal.substSymB.eq_def]; exact .boxDerefPtr heqTy heq
    | _, _, _, .sym (σ := σ) hget heqTy heq, hfr => by
      have hne : σ ≠ σ_new := fun h => by subst h; simp [SymVal.containsSym] at hfr
      rw [SymVal.substSymB.eq_def]; exact .sym (by rw [congrFun (hvals_ne σ hne)]; exact hget) heqTy heq
    | _, _, _, .symB (σ := σ) hget heqTy heq, hfr => by
      have hne : σ ≠ σ_new := fun h => by subst h; simp [SymVal.containsSym] at hfr
      rw [SymVal.substSymB.eq_def]
      by_cases ho : σ = σ_old
      · subst ho; simp only [beq_self_eq_true, ↓reduceIte]; exact .symB (by rw [congrFun hvals_new]; exact hget) heqTy heq
      · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]; exact .symB (by rw [congrFun (hvals_ne σ hne)]; exact hget) heqTy heq
    | _, _, _, .symSliceAsArray (σ := σ) hget heqTy heq, hfr => by
      have hne : σ ≠ σ_new := fun h => by subst h; simp [SymVal.containsSym] at hfr
      rw [SymVal.substSymB.eq_def]; exact .symSliceAsArray (by rw [congrFun (hvals_ne σ hne)]; exact hget) heqTy heq
    | _, _, _, .symBSliceAsArray (σ := σ) hget heqTy heq, hfr => by
      have hne : σ ≠ σ_new := fun h => by subst h; simp [SymVal.containsSym] at hfr
      rw [SymVal.substSymB.eq_def]
      by_cases ho : σ = σ_old
      · subst ho; simp only [beq_self_eq_true, ↓reduceIte]; exact .symBSliceAsArray (by rw [congrFun hvals_new]; exact hget) heqTy heq
      · simp only [beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte]; exact .symBSliceAsArray (by rw [congrFun (hvals_ne σ hne)]; exact hget) heqTy heq
    | _, _, _, .box hinner, hfr => by
      rw [SymVal.substSymB.eq_def]; exact .box (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals hinner (by simpa [SymVal.containsSym] using hfr))
    | _, _, _, .borrowMut hinner, hfr => by
      rw [SymVal.substSymB.eq_def]; exact .borrowMut (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals hinner (by simpa [SymVal.containsSym] using hfr))
    | _, _, _, .borrowShrLocal hfind ht hread hsnap, _ => by
      rw [SymVal.substSymB.eq_def]; obtain ⟨ht', hread'⟩ := oss_readTarget_read?_substSymB σ_new σ_old Ω ht hread
      exact .borrowShrLocal (by rw [oss_findLoanShr?_substSymB, hfind]; rfl) ht' hread'
        (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals hsnap (oss_readTarget_read?_symFresh hfresh ht hread))
    | _, _, _, .borrowRes hfind ht hread hsnap, _ => by
      rw [SymVal.substSymB.eq_def]; obtain ⟨ht', hread'⟩ := oss_readTarget_read?_substSymB σ_new σ_old Ω ht hread
      exact .borrowRes (by rw [oss_findLoanShr?_substSymB, hfind]; rfl) ht' hread'
        (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals hsnap (oss_readTarget_read?_symFresh hfresh ht hread))
    | _, _, _, .borrowShrStatic hsglob hloan heqTy heq, _ => by rw [SymVal.substSymB.eq_def]; exact .borrowShrStatic hsglob hloan heqTy heq
    | _, _, _, .borrowShrDynStatic hstat hnotGlob hget heqTy heq, _ => by
      rw [SymVal.substSymB.eq_def]
      exact .borrowShrDynStatic (by rw [SymState.substSymB_getStaticLoan?]; exact hstat) hnotGlob (by rw [hstat_vals]; exact hget) heqTy heq
    | _, _, _, .loanShr hsnap, hfr => by
      rw [SymVal.substSymB.eq_def]; exact .loanShr (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals hsnap (by simpa [SymVal.containsSym] using hfr))
    | _, _, _, .array heqTy hlen helems, hfr => by
      rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_substSymB]
      exact .array heqTy (by simp [hlen]) (oss_EvalSymValList_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals helems (oss_containsSym_list_false hfr))
    | _, _, _, .slice heqTy helems, hfr => by
      rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_substSymB]
      exact .slice heqTy (oss_EvalSymValList_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals helems (oss_containsSym_list_false hfr))
    | _, _, _, .arrayAsSlice heqTy helems, hfr => by
      rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_substSymB]
      exact .arrayAsSlice heqTy (oss_EvalSymValList_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals helems (oss_containsSym_list_false hfr))
    | _, _, _, .sliceAsArray heqTy hlen helems, hfr => by
      rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_substSymB]
      exact .sliceAsArray heqTy (by simp [hlen]) (oss_EvalSymValList_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals helems (oss_containsSym_list_false hfr))
    | _, _, _, .tuple htup heq ha, hfr => by
      rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_substSymB]
      exact .tuple (oss_EvalSymValTuple_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals htup (oss_containsSym_list_false hfr)) heq ha
    | _, _, _, .pattern hbase heq, hfr => .pattern (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals hbase hfr) heq
    | _, _, _, .structAdt hfields htup hpack, hfr => by
      rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_substSymB]
      exact .structAdt hfields (oss_EvalSymValTuple_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals htup (oss_containsSym_list_false hfr)) hpack
    | _, _, _, .enumAdt hfields htup hpack, hfr => by
      rw [SymVal.containsSym] at hfr; rw [SymVal.substSymB.eq_def]; simp only [oss_map_attach_substSymB]
      exact .enumAdt hfields (oss_EvalSymValTuple_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals htup (oss_containsSym_list_false hfr)) hpack

  private theorem oss_EvalSymValList_substSymB {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {Γ₁ Γ₂ : SymValEnv ctx} (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new)
      (hvals_new : Γ₂ σ_new = Γ₁ σ_old) (hvals_ne : ∀ σ, σ ≠ σ_new → Γ₂ σ = Γ₁ σ)
      (hstat_vals : Γ₂.stat = Γ₁.stat) :
      ∀ {es : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
        EvalSymValList krate opaqueAdts ctx sglob Ω Γ₁ es elemTy as' → (∀ e ∈ es, e.containsSym σ_new = false) →
        EvalSymValList krate opaqueAdts ctx sglob (Ω.substSymB σ_new σ_old) Γ₂ (es.map (SymVal.substSymB σ_new σ_old)) elemTy as'
    | _, _, _, .nil elemTy, _ => .nil elemTy
    | _, _, _, .cons hhd htl, hfr =>
      .cons (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals hhd (hfr _ (.head _)))
        (oss_EvalSymValList_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals htl fun g hg => hfr g (.tail _ hg))

  private theorem oss_EvalSymValTuple_substSymB {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
      {Ω : SymState} {Γ₁ Γ₂ : SymValEnv ctx} (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new)
      (hvals_new : Γ₂ σ_new = Γ₁ σ_old) (hvals_ne : ∀ σ, σ ≠ σ_new → Γ₂ σ = Γ₁ σ)
      (hstat_vals : Γ₂.stat = Γ₁.stat) :
      ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
        EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ₁ vs τs tup → (∀ v ∈ vs, v.containsSym σ_new = false) →
        EvalSymValTuple krate opaqueAdts ctx sglob (Ω.substSymB σ_new σ_old) Γ₂ (vs.map (SymVal.substSymB σ_new σ_old)) τs tup
    | _, _, _, .nil, _ => .nil
    | _, _, _, .single ha, hfr => .single (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals ha (hfr _ (.head _)))
    | _, _, _, .cons hhd htl, hfr =>
      .cons (oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals hhd (hfr _ (.head _)))
        (oss_EvalSymValTuple_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals htl fun g hg => hfr g (.tail _ hg))
end

/-- Transport `AnonMutPayloads` across `Ω.substSymB σ_new σ_old` and `InterpAbsDag_renameSymBKey_wit`. -/
theorem AnonMutPayloads_substSymB {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) {slotRes slotRes' : SlotResMap ctx GF}
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) {placePin placePin' : BackSlotKey → List MrPlace}
    {Ω : SymState} {env_exec env_exec' : SymExecEnv ctx}
    (σ_new σ_old : SymId) (hfresh : Ω.SymFresh σ_new)
    (hsr_loan : ∀ ℓ τ a, slotRes (.loan ℓ) τ a ⊢@{IProp GF} slotRes' (.loan ℓ) τ a)
    (hvals_new : env_exec'.vals σ_new = env_exec.vals σ_old)
    (hvals_ne : ∀ σ, σ ≠ σ_new → env_exec'.vals σ = env_exec.vals σ)
    (hio : env_exec'.innerOrigin = env_exec.innerOrigin)
    (hpin : ∀ o r, placePin' (.loanInner o r) = placePin (.loanInner o r))
    (anonApp? : LLBC.Unnamed → Option TyApp := fun _ => none)
    (hstat_vals : env_exec'.vals.stat = env_exec.vals.stat := by rfl) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes' U opaqueAdts sglobSig anonTy? placePin'
        (Ω.substSymB σ_new σ_old) env_exec' anonApp? := by
  have hsym_closed : OssSymValSubClosed (fun w : SymVal => w.containsSym σ_new = false) :=
    ⟨fun _ h => by simpa [SymVal.containsSym] using h,
     fun _ h => oss_containsSym_list_false (by rw [SymVal.containsSym] at h; exact h),
     fun _ _ _ _ h => oss_containsSym_list_false (by rw [SymVal.containsSym] at h; exact h),
     fun _ _ h => oss_containsSym_list_false (by rw [SymVal.containsSym] at h; exact h),
     fun _ _ h => oss_containsSym_list_false (by rw [SymVal.containsSym] at h; exact h)⟩
  have htrue_closed : OssSymValSubClosed (fun _ : SymVal => True) :=
    ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  unfold AnonMutPayloads
  change ([∗list] p ∈ Ω.anons.toList, _) ⊢ ([∗list] p ∈ (Ω.anons.map fun _ val => val.substSymB σ_new σ_old).toList, _)
  rw [oss_extTreeMap_map_toList_eq Ω.anons (SymVal.substSymB σ_new σ_old), BigSepL.bigSepL_map]
  apply BigSepL.bigSepL_mono; intro _ ⟨u, v⟩ hmem
  have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hmem)
  have hv_fr : v.containsSym σ_new = false := Bool.eq_false_iff.mpr fun hc => hfresh (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
  unfold AnonMutSlot; cases anonTy? u <;> cases anonApp? u <;> try exact .rfl
  refine oss_AnonValMutPayloads_map env ctx bridge γt U opaqueAdts sglobSig (oss_mapSpec_substSymB σ_new σ_old) hsym_closed
    (fun ℓ w τ_in hfr => ?_) v _ hv_fr
  have hpins_eq : NestedInnerAddrPins (GF := GF) krate L env_exec'.innerOrigin placePin' ℓ (fun _ => 0)
      (w.substSymB σ_new σ_old) τ_in = NestedInnerAddrPins (GF := GF) krate L env_exec.innerOrigin placePin ℓ (fun _ => 0) w τ_in :=
    congrArg Prod.fst (oss_NestedInnerAddrPins_map (GF := GF) krate (oss_mapSpec_substSymB σ_new σ_old) htrue_closed
      (fun _ _ _ => trivial) (fun r => by rw [congrFun hio ℓ, hpin]) (fun _ _ _ => rfl) (fun _ => 0) w τ_in trivial)
  iintro ⟨%a_in, %⟨hev, hbr⟩, Hpay, Hpins⟩; iexists a_in
  isplitr
  · ipureintro; exact ⟨oss_EvalSymVal_substSymB σ_new σ_old hfresh hvals_new hvals_ne hstat_vals hev (by simpa [SymVal.containsSym] using hfr), hbr⟩
  dsimp only [id]; rw [hpins_eq]
  isplitl [Hpay]; · iapply (oss_LoanMutSlotPayload_congr_slotRes env ctx bridge L γt slotRes slotRes' U ℓ τ_in a_in (hsr_loan ℓ τ_in a_in)); iexact Hpay
  iexact Hpins

end AnonMutPayloadsSection

/-! ## Section 4: `M50` / `M51` Relay Bridges & Silent Kernel Sanity Canaries -/

section RelayBridgesAndCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Trivial `hrelay_outer` discharge whenever `vo` emits zero `.projBorrows`/`.borrowMut` keys. -/
theorem hrelay_outer_of_outKeys_nil {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (outerEs : List AbsProjEntry) (m_out : SlotValMap ctx)
    (hnil : outerEs.flatMap absOutKeysOfEntry = []) :
    iprop(emp) ⊢@{IProp GF} |={⊤}=> WireSlotBag env ctx bridge L γt slotRes U (outerEs.flatMap absOutKeysOfEntry) m_out := by
  rw [hnil, WireSlotBag_nil]; iintro _; imodintro; itrivial

/-- Leaf relay step for `.borrowMut ℓ_in (.ignored ty')` in `M50`'s `hrelay`. -/
theorem m50_relay_leaf_borrowMut {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF) (ticket : MrPlace → IProp GF)
    (ℓ_in : LLBC.Loan) (p_in : MrPlace) (ty' τ_slot : SymTy) (a_slot : ctx.carrier τ_slot)
    {H_U : HiTyRel T GF Eff pc} (hnb : ty'.hasBorrows = false) (hres : env.resolve? ty' = some H_U)
    (he : τ_slot.eraseSlotTy = ty'.eraseSlotTy)
    (hU : match ovsStripPatternsCore ty' with | .slice _ => U (L ℓ_in) = none | _ => True)
    (m_post : SlotValMap ctx)
    (hm_get : m_post.getTyped? (.loan ℓ_in) ty' = some (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot))
    (hrel_a : SlotCarrierBridgeRel env ctx bridge ty' (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot))
    (ℓ_outer : LLBC.Loan := 0) :
    ((L ℓ_in) ↦addr p_in) -∗
    OwnWireLeafRes env ctx bridge opaqueSpec γt shrPool subTicket (some p_in) ticket ty' τ_slot a_slot ℓ_outer -∗
      SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ_in) ty' m_post := by
  iintro #Haddr Hleaf
  ihave Hpay := OwnWireLeafRes_to_LoanMutSlotPayload_borrowFree env ctx bridge opaqueSpec L γt slotRes U
    shrPool subTicket ticket ℓ_in p_in ty' τ_slot a_slot hnb hres he hU ℓ_outer $$ Haddr Hleaf
  unfold SlotResEntry; iexists (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot)
  isplitr; · ipureintro; exact ⟨hm_get, hrel_a⟩
  iexact Hpay

/-! ### Silent Kernel Sanity Canaries (`private example`) -/

private example (t : SymTy) : t.eraseSlotTy.eraseSlotTy = t.eraseSlotTy := oss_eraseSlotTy_idem t

private example (krate : Crate) (r : RegionVar) (elem : SymTy) :
    wireLeafCount krate r 1 (.array (.ref r elem .Mut) 4) = 4 := by
  unfold wireLeafCount; dsimp only; unfold wireLeafCount; simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_one]

private example {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (hEnv : HiEnvEraseCoherent env ctx bridge)
    (U : LLBC.Loan → Option Nat) (activeLoan : LLBC.Loan → Prop) :
    let sr := charonDefaultSlotRes env ctx bridge OpaqueBorrowAdtSpec.empty L γt
      ossEmptyPins ossEmptyWireOrig? ossEmptyLoanOrig? ossEmptyShrPoolOf ossEmptySubTicketOf
      ossEmptyTicketOf ossEmptyLoanTicketOf (ossEmptyOuterToPipeRes ctx) ossEmptyWireOuterLoanOf
    ∃ _w : CharonSlotResWit env ctx bridge L γt sr, SlotResEraseCoherent ctx sr L U activeLoan :=
  charonDefaultSlotRes_wit_and_coh env ctx bridge L γt hEnv U activeLoan

private example {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    (env_exec : SymExecEnv ctx) (u : LLBC.Unnamed) (t_u : TyApp) (v_sym : SymVal) :
    AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin SymState.empty env_exec
      (fun _ => some t_u) u v_sym = iprop(emp) :=
  AnonMutSlot_eq_emp_of_anonApp_some env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy?
    placePin SymState.empty env_exec rfl v_sym

end RelayBridgesAndCanaries

end Aeneas.IrisWP
