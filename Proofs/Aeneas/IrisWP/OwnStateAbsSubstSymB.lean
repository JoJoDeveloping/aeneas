/-
  Wave-3A `substSymB` Renaming (`BackTree.swapSymB`, `InterpAbsBackSpec_swapSymB`, &
  `InterpAbsDag_substSymB_rename`) (`Aeneas.IrisWP.OwnStateAbsSubstSymB`, Stage B1 of `M47b`).

  Split out from `OwnStateAbsCombinators.lean` (`<= 3,500` LoC) for fast modular elaboration.
-/
import Proofs.Aeneas.IrisWP.OwnStateAbsCombinators

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section AbsBackCombinators

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

section SubstSymBSection

/-- Involutive `.proj` variable swap on `BackSlotKey` matching `SlotValMap.swapSym`. -/
def swapSymBSlotKey (σ_new σ_old : SymId) : BackSlotKey → BackSlotKey
  | .proj σ ρ => .proj (if σ == σ_new then σ_old else if σ == σ_old then σ_new else σ) ρ
  | k => k

/-- Paired `.proj` variable swap on `(BackSlotKey, SymTy)`. -/
def swapSymBPair (σ_new σ_old : SymId) (p : BackSlotKey × SymTy) : BackSlotKey × SymTy :=
  (swapSymBSlotKey σ_new σ_old p.1, p.2)

/-- Coercion-triple `.proj` variable swap for `scopedPreWrap`. -/
def swapSymBCoercion (σ_new σ_old : SymId) (c : BackSlotKey × SymTy × SymTy) :
    BackSlotKey × SymTy × SymTy :=
  (swapSymBSlotKey σ_new σ_old c.1, c.2)

/-- Bypass signature swap under `swapSymBSlotKey σ_new σ_old` / `swapSymBPair σ_new σ_old`. -/
def swapSymBBypassSig (σ_new σ_old : SymId) (b : BypassSig) : BypassSig :=
  b.map (swapSymBSlotKey σ_new σ_old) (swapSymBPair σ_new σ_old)

/-- Swapped `AbsDagMeta` under `swapSymBSlotKey σ_new σ_old`. -/
def AbsDagMeta.swapSymB (σ_new σ_old : SymId) (mt : AbsDagMeta) : AbsDagMeta where
  isDirect         := mt.isDirect
  firedSet         := mt.firedSet.map (swapSymBSlotKey σ_new σ_old)
  guardKeys        := mt.guardKeys.map (swapSymBSlotKey σ_new σ_old)
  cancelKeys       := mt.cancelKeys.map (swapSymBSlotKey σ_new σ_old)
  writtenKeys      := mt.writtenKeys.map (swapSymBSlotKey σ_new σ_old)
  wireIn           := mt.wireIn.map (swapSymBPair σ_new σ_old)
  wireOut          := mt.wireOut.map (swapSymBPair σ_new σ_old)
  bypassReqs       := mt.bypassReqs.map (swapSymBBypassSig σ_new σ_old)
  ownedBypasses    := mt.ownedBypasses.map (swapSymBBypassSig σ_new σ_old)
  guardInKeys      := mt.guardInKeys.map (swapSymBSlotKey σ_new σ_old)
  postOldOutPairs  := mt.postOldOutPairs.map (swapSymBPair σ_new σ_old)
  depSum           := mt.depSum.map (swapSymBPair σ_new σ_old)
  wireGroups       := mt.wireGroups.map (List.map (swapSymBPair σ_new σ_old))
  rawOwnedBypasses := mt.rawOwnedBypasses.map (swapSymBBypassSig σ_new σ_old)
  reservedBypasses := mt.reservedBypasses.map (swapSymBBypassSig σ_new σ_old)

theorem swapSymBSlotKey_involutive (σ₁ σ₂ : SymId) (k : BackSlotKey) :
    swapSymBSlotKey σ₁ σ₂ (swapSymBSlotKey σ₁ σ₂ k) = k := by
  cases k with
  | proj σ ρ =>
    dsimp only [swapSymBSlotKey]
    by_cases h1 : σ = σ₁
    · subst h1; by_cases h2 : σ = σ₂ <;> simp [h2]
    · by_cases h2 : σ = σ₂ <;> simp [h1, h2]
  | loan _ | loanInner _ _ | callWire _ _ _ => rfl

theorem swapSymBPair_involutive (σ₁ σ₂ : SymId) (p : BackSlotKey × SymTy) :
    swapSymBPair σ₁ σ₂ (swapSymBPair σ₁ σ₂ p) = p := by
  cases p; simp [swapSymBPair, swapSymBSlotKey_involutive]

theorem swapSymBCoercion_involutive (σ₁ σ₂ : SymId) (c : BackSlotKey × SymTy × SymTy) :
    swapSymBCoercion σ₁ σ₂ (swapSymBCoercion σ₁ σ₂ c) = c := by
  cases c; simp [swapSymBCoercion, swapSymBSlotKey_involutive]

theorem slotValMap_swapSym_apply {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (σ₁ σ₂ : SymId) (m : SlotValMap ctx) (k : BackSlotKey) :
    (m.swapSym σ₁ σ₂) k = m (swapSymBSlotKey σ₁ σ₂ k) := by
  cases k with
  | proj σ ρ =>
    dsimp only [SlotValMap.swapSym, swapSymBSlotKey]
    by_cases h1 : σ = σ₁
    · rw [h1]; simp
    · by_cases h2 : σ = σ₂
      · have hne : σ₂ ≠ σ₁ := by rw [← h2]; exact h1
        rw [h2]; simp [beq_false_of_ne hne]
      · simp [h1, h2]
  | loan _ | loanInner _ _ | callWire _ _ _ => rfl

theorem slotValMap_renameSym_eq_swapSym {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {σ_new σ_old : SymId} (m : SlotValMap ctx) (hfresh : ∀ r, m (.proj σ_new r) = none) :
    m.renameSym σ_new σ_old = m.swapSym σ_new σ_old := by
  by_cases heq : σ_new = σ_old
  · subst heq; funext k; cases k with
    | proj σ ρ =>
      dsimp only [SlotValMap.renameSym, SlotValMap.swapSym]
      by_cases hs : σ = σ_new <;> simp [hs]
    | loan _ | loanInner _ _ | callWire _ _ _ => simp [SlotValMap.renameSym, SlotValMap.swapSym]
  · funext k; cases k with
    | proj σ ρ =>
      dsimp only [SlotValMap.renameSym, SlotValMap.swapSym]
      rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h_new : σ = σ_new
      · subst h_new; simp
      · by_cases h_old : σ = σ_old
        · subst h_old; simp [beq_false_of_ne h_new, hfresh ρ]
        · simp [beq_false_of_ne h_new, beq_false_of_ne h_old]
    | loan _ | loanInner _ _ | callWire _ _ _ =>
      simp [SlotValMap.renameSym, SlotValMap.swapSym, beq_false_of_ne heq]

/-- Standalone `.proj` variable swap across all 7 constructors of `BackTree`. -/
noncomputable def BackTree.swapSymB {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (σ_new σ_old : SymId) : BackTree ctx GF → BackTree ctx GF
  | .leaf u =>
    .leaf
      { fn := fun m => do let m' ← u.fn (m.swapSym σ_new σ_old); pure (m'.swapSym σ_new σ_old)
        firedSet := u.firedSet.map (swapSymBSlotKey σ_new σ_old)
        internalKeys := u.internalKeys.map (swapSymBSlotKey σ_new σ_old)
        inKeys := u.inKeys.map (swapSymBPair σ_new σ_old)
        outKeys := u.outKeys.map (swapSymBPair σ_new σ_old)
        held := u.held, post := u.post }
  | .compose t₁ t₂ => .compose (t₁.swapSymB σ_new σ_old) (t₂.swapSymB σ_new σ_old)
  | .seq t₁ t₂ => .seq (t₁.swapSymB σ_new σ_old) (t₂.swapSymB σ_new σ_old)
  | .preWrap pre preNewIn preOldIn preFired preInternal t =>
    .preWrap
      (fun m => do let m' ← pre (m.swapSym σ_new σ_old); pure (m'.swapSym σ_new σ_old))
      (preNewIn.map (swapSymBPair σ_new σ_old)) (preOldIn.map (swapSymBPair σ_new σ_old))
      (preFired.map (swapSymBSlotKey σ_new σ_old)) (preInternal.map (swapSymBSlotKey σ_new σ_old))
      (t.swapSymB σ_new σ_old)
  | .postWrap t post postOldOut postNewOut postOverwrite postInternal =>
    .postWrap
      (t.swapSymB σ_new σ_old)
      (fun m => do let m' ← post (m.swapSym σ_new σ_old); pure (m'.swapSym σ_new σ_old))
      (postOldOut.map (swapSymBPair σ_new σ_old)) (postNewOut.map (swapSymBPair σ_new σ_old))
      (postOverwrite.map (swapSymBSlotKey σ_new σ_old)) (postInternal.map (swapSymBSlotKey σ_new σ_old))
  | .scopedPreWrap wrapFn coercions t =>
    .scopedPreWrap
      (fun m => do let m' ← wrapFn (m.swapSym σ_new σ_old); pure (m'.swapSym σ_new σ_old))
      (coercions.map (swapSymBCoercion σ_new σ_old))
      (t.swapSymB σ_new σ_old)
  | .bypass fn sig internalKeys =>
    .bypass
      (fun m => do let m' ← fn (m.swapSym σ_new σ_old); pure (m'.swapSym σ_new σ_old))
      (swapSymBBypassSig σ_new σ_old sig)
      (internalKeys.map (swapSymBSlotKey σ_new σ_old))

section SubstSymBProofs

variable {krate : Crate} {fd : FunDecl}
  {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
  {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
  {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}

/-- `BackTreePermSpec` instantiating `BackTree.perm` to `BackTree.swapSymB`. -/
noncomputable def BackTreePermSpec.ofSwapSymB (σ_new σ_old : SymId) :
    BackTreePermSpec env ctx bridge L L γt slotRes
      (fun k τ a => slotRes (swapSymBSlotKey σ_new σ_old k) τ a) where
  fk := swapSymBSlotKey σ_new σ_old
  fk_inv := swapSymBSlotKey_involutive σ_new σ_old
  fk_loan _ := rfl
  fp := swapSymBPair σ_new σ_old
  fp_fst _ := rfl
  fp_inv := swapSymBPair_involutive σ_new σ_old
  fc := swapSymBCoercion σ_new σ_old
  fc_fst _ := rfl
  fc_snd1 _ := rfl
  fc_snd2 _ := rfl
  fc_inv := swapSymBCoercion_involutive σ_new σ_old
  fm := SlotValMap.swapSym σ_new σ_old
  fm_apply := slotValMap_swapSym_apply σ_new σ_old
  hasKey_iff m p := by
    unfold SlotMapHasKey SlotValMap.getTyped?
    rw [slotValMap_swapSym_apply]
    rfl
  slotRes_iff m p := by
    rcases p with ⟨k, τ⟩
    have hm : (m.swapSym σ_new σ_old).getTyped? k τ =
        m.getTyped? (swapSymBSlotKey σ_new σ_old k) τ := by
      unfold SlotValMap.getTyped?; rw [slotValMap_swapSym_apply]
    have hpay : ∀ a, LoanMutSlotPayload env ctx bridge L γt slotRes k τ a =
        LoanMutSlotPayload env ctx bridge L γt
          (fun k' τ' a' => slotRes (swapSymBSlotKey σ_new σ_old k') τ' a')
          (swapSymBSlotKey σ_new σ_old k) τ a := fun a => by
      cases k with
      | loan _ | loanInner _ _ | callWire _ _ _ => dsimp only [LoanMutSlotPayload, swapSymBSlotKey]
      | proj σ ρ =>
        dsimp only [LoanMutSlotPayload, swapSymBSlotKey]
        have hswap := swapSymBSlotKey_involutive σ_new σ_old (.proj σ ρ)
        dsimp only [swapSymBSlotKey] at hswap
        rw [hswap]
    unfold SlotResEntry; dsimp only [swapSymBPair]; rw [hm]
    isplit <;> iintro ⟨%a, %hp, Hp⟩ <;> iexists a <;> isplitr
    · ipureintro; exact hp
    · rw [← hpay a]; iexact Hp
    · ipureintro; exact hp
    · rw [hpay a]; iexact Hp

theorem BackTree.swapSymB_eq_perm (σ_new σ_old : SymId) :
    ∀ t : BackTree ctx GF,
      t.swapSymB σ_new σ_old = t.perm (BackTreePermSpec.ofSwapSymB (env := env) (bridge := bridge)
        (L := L) (γt := γt) (slotRes := slotRes) σ_new σ_old)
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ => by
    simp only [BackTree.swapSymB, BackTree.perm, BackTree.mapSlotPerm,
      BackTree.swapSymB_eq_perm σ_new σ_old t₁, BackTree.swapSymB_eq_perm σ_new σ_old t₂]
  | .seq t₁ t₂ => by
    simp only [BackTree.swapSymB, BackTree.perm, BackTree.mapSlotPerm,
      BackTree.swapSymB_eq_perm σ_new σ_old t₁, BackTree.swapSymB_eq_perm σ_new σ_old t₂]
  | .preWrap _ _ _ _ _ t => by
    simp only [BackTree.swapSymB, BackTree.perm, BackTree.mapSlotPerm,
      BackTree.swapSymB_eq_perm σ_new σ_old t]
    rfl
  | .postWrap t _ _ _ _ _ => by
    simp only [BackTree.swapSymB, BackTree.perm, BackTree.mapSlotPerm,
      BackTree.swapSymB_eq_perm σ_new σ_old t]
    rfl
  | .scopedPreWrap _ _ t => by
    simp only [BackTree.swapSymB, BackTree.perm, BackTree.mapSlotPerm,
      BackTree.swapSymB_eq_perm σ_new σ_old t]
    rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem map_attach_substSymB (σ_new σ_old : SymId) (fs : List SymVal) :
    (fs.attach.map fun x => x.val.substSymB σ_new σ_old) = fs.map (SymVal.substSymB σ_new σ_old) := by
  induction fs with | nil => rfl | cons x xs ih => simp [List.attach_cons]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem substSymB_tuple (σ_new σ_old : SymId) (fs : List SymVal) :
    (SymVal.tuple fs).substSymB σ_new σ_old = .tuple (fs.map (SymVal.substSymB σ_new σ_old)) := by
  rw [SymVal.substSymB.eq_def]; dsimp only; congr 1
  induction fs with | nil => rfl | cons x xs ih => simp [List.attach_cons]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem substSymB_variant (σ_new σ_old : SymId) (tyId : TypeDeclId) (vid : VariantId)
    (disc : Int) (fs : List SymVal) :
    (SymVal.variant tyId vid disc fs).substSymB σ_new σ_old =
      .variant tyId vid disc (fs.map (SymVal.substSymB σ_new σ_old)) := by
  rw [SymVal.substSymB.eq_def]; dsimp only; congr 1
  induction fs with | nil => rfl | cons x xs ih => simp [List.attach_cons]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem substSymB_array (σ_new σ_old : SymId) (ty : SymTy) (es : List SymVal) :
    (SymVal.array ty es).substSymB σ_new σ_old =
      .array ty (es.map (SymVal.substSymB σ_new σ_old)) := by
  rw [SymVal.substSymB.eq_def]; dsimp only; congr 1
  induction es with | nil => rfl | cons x xs ih => simp [List.attach_cons]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem substSymB_slice (σ_new σ_old : SymId) (ty : SymTy) (es : List SymVal) :
    (SymVal.slice ty es).substSymB σ_new σ_old =
      .slice ty (es.map (SymVal.substSymB σ_new σ_old)) := by
  rw [SymVal.substSymB.eq_def]; dsimp only; congr 1
  induction es with | nil => rfl | cons x xs ih => simp [List.attach_cons]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem symVal_substSymB_ty? (σ_new σ_old : SymId) :
    ∀ v : SymVal, (v.substSymB σ_new σ_old).ty? = v.ty? := by
  have htuple_cons : ∀ (y : SymVal) (ys : List SymVal),
      (SymVal.tuple (y :: ys)).ty? =
        match y.ty?, (SymVal.tuple ys).ty? with
        | some t, some (.tuple ts) => some (.tuple (t :: ts))
        | _, _ => none := fun y ys => by
    have h1 : ∀ (o1 : Option SymTy) (o2 : Option (List SymTy)),
        Option.map SymTy.tuple (do return (← o1) :: (← o2)) =
          match o1, o2.map SymTy.tuple with
          | some t, some (.tuple ts) => some (.tuple (t :: ts))
          | _, _ => none := fun o1 o2 => by cases o1 <;> cases o2 <;> rfl
    rw [SymVal.ty?.eq_def (SymVal.tuple (y :: ys)), SymVal.ty?.eq_def (SymVal.tuple ys)]
    dsimp only; exact h1 y.ty? _
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | variant _ _ _ _ | array _ _ | slice _ _
  | boxDerefPtr _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp [SymVal.substSymB, SymVal.ty?]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [SymVal.substSymB, SymVal.ty?, ih]
  | tuple fields ih =>
    rw [substSymB_tuple]
    induction fields with
    | nil => rfl
    | cons y ys ihys =>
      simp only [List.map_cons]
      rw [htuple_cons, htuple_cons, ih y (.head _), ihys (fun f hf => ih f (.tail _ hf))]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem substSymB_list_false {σ : SymId} {fs : List SymVal}
    (h : (fs.attach.any fun ⟨f, _⟩ => f.containsSymB σ) = false) :
    ∀ f ∈ fs, f.containsSymB σ = false := fun f hf =>
  Bool.eq_false_iff.mpr ((List.any_eq_false.mp h) ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

mutual
  private theorem ownValLoanFracCore_allowSymB_false_symB_irrel
      (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ₁ Γ₂ : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        ownValLoanFracCore env L Γ Γ₁ S γt false F v_sym τ v_llbc =
          ownValLoanFracCore env L Γ Γ₂ S γt false F v_sym τ v_llbc
    | _, .bot _, _, _ | _, .loanMut _ _, _, _ | _, .ignored _, _, _ | _, .sym _ _, _, _ => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _, .symB _ _, _, _ => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      simp only [Bool.false_eq_true, ↓reduceDIte]
    | F, .loanShr ℓ snap, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases S.get? (L ℓ) with
      | none =>
        dsimp only; congr 1; funext u
        rw [ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F.atInner snap τ u]
      | some e =>
        dsimp only
        cases e.ownsSnap with
        | true => rfl
        | false =>
          rw [ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F.atInner snap τ e.valLlbc]
    | F, .bool b, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F (.bool b) base v_llbc
      | scalar s => cases s <;> rfl
      | _ => rfl
    | F, .int it n, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F (.int it n) base v_llbc
      | scalar s => cases s <;> rfl
      | _ => rfl
    | F, .char c, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F (.char c) base v_llbc
      | scalar s => cases s <;> rfl
      | _ => rfl
    | F, .fnDef fp, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F (.fnDef fp) base v_llbc
      | fnDef _ _ => rfl
      | _ => rfl
    | F, .boxDerefPtr bp it, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F (.boxDerefPtr bp it) base v_llbc
      | rawPtr _ _ => rfl
      | _ => rfl
    | F, .tuple fs, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F (.tuple fs) base v_llbc
      | tuple τs =>
        cases v_llbc with
        | tuple vs =>
          dsimp only; split
          · exact ownValLoanFracListCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F 0 fs τs vs
          · rfl
        | _ => rfl
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          dsimp only
          cases structFieldSymTys? env.krate id rs ts cs trs with
          | none => rfl
          | some fTys =>
            dsimp only; split
            · exact ownValLoanFracListCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F 0 fs fTys vs
            · rfl
        | _ => rfl
      | _ => rfl
    | F, .variant tyId vid disc fs, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F (.variant tyId vid disc fs) base v_llbc
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          dsimp only; split
          · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
            | none => rfl
            | some vTys =>
              dsimp only; split
              · exact ownValLoanFracListCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F 0 fs vTys vs
              · rfl
          · rfl
        | _ => rfl
      | _ => rfl
    | F, .array elemTy es, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F (.array elemTy es) base v_llbc
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          dsimp only; split
          · exact ownValLoanFracListCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F 0 es _ vs
          · rfl
        | _ => rfl
      | _ => rfl
    | F, .slice elemTy es, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F (.slice elemTy es) base v_llbc
      | slice elemTy' =>
        cases v_llbc with
        | slice vs =>
          dsimp only; split
          · exact ownValLoanFracListCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F 0 es _ vs
          · rfl
        | _ => rfl
      | _ => rfl
    | F, .box inner, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F (.box inner) base v_llbc
      | box innerTy =>
        cases v_llbc with
        | box _ inner_v => exact ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F.atInner inner innerTy inner_v
        | _ => rfl
      | _ => rfl
    | F, .borrowMut ℓ inner, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F (.borrowMut ℓ inner) base v_llbc
      | ref _ innerTy k =>
        cases k with
        | Shared => rfl
        | Mut =>
          dsimp only
          by_cases huns : isUnsizedTarget env innerTy = true
          · simp only [huns, ↓reduceIte]
            cases env.resolveSem? innerTy with
            | none => rfl
            | some I =>
              dsimp only
              congr 1; funext _; congr 1; funext _; congr 1; funext v_in
              rw [ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F.atInner inner innerTy v_in]
          · have huf : isUnsizedTarget env innerTy = false := Bool.eq_false_iff.mpr huns
            simp only [huf, Bool.false_eq_true, ↓reduceIte]
            cases v_llbc with
            | borrowMut _ v_in =>
              dsimp only
              rw [ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F.atInner inner innerTy v_in]
            | _ => rfl
      | _ => rfl
    | F, .borrowShr ℓ tb, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F (.borrowShr ℓ tb) base v_llbc
      | ref _ _ k => cases k <;> rfl
      | _ => rfl
    | F, .borrowRes ℓ tb, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F (.borrowRes ℓ tb) base v_llbc
      | ref _ _ k => cases k <;> rfl
      | _ => rfl
    | F, .borrowFake tb, τ, v_llbc => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ => exact ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F (.borrowFake tb) base v_llbc
      | ref _ _ _ => rfl
      | _ => rfl
  termination_by _ v_sym τ _ => (sizeOf v_sym, sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem ownValLoanFracListCore_allowSymB_false_symB_irrel
      (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ₁ Γ₂ : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        ownValLoanFracListCore env L Γ Γ₁ S γt false F k fs τs vs =
          ownValLoanFracListCore env L Γ Γ₂ S γt false F k fs τs vs
    | _, _, [], [], [] => by rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
    | F, k, f :: fs, t :: ts, v :: vs => by
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; dsimp only
      rw [ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt (F.atIdx k) f t v,
        ownValLoanFracListCore_allowSymB_false_symB_irrel env L Γ Γ₁ Γ₂ S γt F (k + 1) fs ts vs]
    | _, _, [], _ :: _, _ | _, _, [], [], _ :: _ | _, _, _ :: _, [], _ | _, _, _ :: _, _ :: _, [] => by
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
  termination_by _ _ fs τs _ => (sizeOf fs, sizeOf τs, 1)
  decreasing_by all_goals (simp_wf; apply Prod.Lex.left; omega)
end

private theorem substSymB_slice_match_iff (σ_new σ_old : SymId) (inner : SymVal) (N : Nat) :
    (match inner.substSymB σ_new σ_old with | .slice _ es => es.length = N | _ => False) ↔
    (match inner with | .slice _ es => es.length = N | _ => False) := by
  cases inner with
  | slice ty es => rw [substSymB_slice]; simp
  | _ => simp [SymVal.substSymB]

mutual
  private theorem ownValLoanFracCore_substSymB_aux
      (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB' : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (σ_new σ_old : SymId)
      (hΓ_new : Γ_symB'.get? σ_new = Γ_symB.get? σ_old)
      (hΓ_ne : ∀ σ, σ ≠ σ_new → Γ_symB'.get? σ = Γ_symB.get? σ) :
      ∀ (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        v_sym.containsSymB σ_new = false →
        ownValLoanFracCore env L Γ Γ_symB' S γt true F (v_sym.substSymB σ_new σ_old) τ v_llbc ⊣⊢@{IProp GF}
          ownValLoanFracCore env L Γ Γ_symB S γt true F v_sym τ v_llbc
    | _, .bot _, _, _, _ | _, .loanMut _ _, _, _, _ | _, .ignored _, _, _, _ | _, .sym _ _, _, _, _ => by
      rw [SymVal.substSymB.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _, .symB σ _, τ, v_llbc, hfr => by
      simp only [SymVal.containsSymB, beq_eq_false_iff_ne] at hfr
      rw [SymVal.substSymB.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      simp only [↓reduceDIte]
      have hget : Γ_symB'.get? (if σ == σ_old then σ_new else σ) = Γ_symB.get? σ := by
        by_cases hs : σ = σ_old
        · subst hs; simp [hΓ_new]
        · simp [beq_false_of_ne hs, hΓ_ne σ hfr.symm]
      rw [hget]
      cases Γ_symB.get? σ with
      | none => exact .rfl
      | some e =>
        dsimp only
        rw [ownValLoanFracCore_allowSymB_false_symB_irrel env L Γ Γ_symB' Γ_symB S γt e.fracMap e.valSym τ v_llbc]
        exact .rfl
    | F, .loanShr ℓ snap, τ, v_llbc, hfr => by
      rw [SymVal.substSymB.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      have hfr' : snap.containsSymB σ_new = false := by simpa [SymVal.containsSymB] using hfr
      cases S.get? (L ℓ) with
      | none =>
        dsimp only
        have ih := fun u => ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ_new hΓ_ne F.atInner snap τ u hfr'
        isplit <;> iintro ⟨%u, %hu, Hs⟩ <;> iexists u <;> (isplitr; · { ipureintro; exact hu })
        · iapply (ih u).mp; iexact Hs
        · iapply (ih u).mpr; iexact Hs
      | some e =>
        dsimp only
        cases e.ownsSnap with
        | true => exact .rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
            hΓ_new hΓ_ne F.atInner snap τ e.valLlbc hfr'
          isplit <;> iintro ⟨%hv, Hs⟩ <;> (isplitr; · { ipureintro; exact hv })
          · iapply ih.mp; iexact Hs
          · iapply ih.mpr; iexact Hs
    | F, .bool b, τ, v_llbc, hfr => by
      rw [SymVal.substSymB.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ_new hΓ_ne F (.bool b) base v_llbc hfr
        rw [SymVal.substSymB.eq_def] at ih; exact ih
      | scalar s => cases s <;> exact .rfl
      | _ => exact .rfl
    | F, .int it n, τ, v_llbc, hfr => by
      rw [SymVal.substSymB.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ_new hΓ_ne F (.int it n) base v_llbc hfr
        rw [SymVal.substSymB.eq_def] at ih; exact ih
      | scalar s => cases s <;> exact .rfl
      | _ => exact .rfl
    | F, .char c, τ, v_llbc, hfr => by
      rw [SymVal.substSymB.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ_new hΓ_ne F (.char c) base v_llbc hfr
        rw [SymVal.substSymB.eq_def] at ih; exact ih
      | scalar s => cases s <;> exact .rfl
      | _ => exact .rfl
    | F, .fnDef fp, τ, v_llbc, hfr => by
      rw [SymVal.substSymB.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ_new hΓ_ne F (.fnDef fp) base v_llbc hfr
        rw [SymVal.substSymB.eq_def] at ih; exact ih
      | _ => dsimp only; exact .rfl
    | F, .boxDerefPtr bp it, τ, v_llbc, hfr => by
      rw [SymVal.substSymB.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ_new hΓ_ne F (.boxDerefPtr bp it) base v_llbc hfr
        rw [SymVal.substSymB.eq_def] at ih; exact ih
      | _ => dsimp only; exact .rfl
    | F, .tuple fs, τ, v_llbc, hfr => by
      rw [substSymB_tuple, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ_new hΓ_ne F (.tuple fs) base v_llbc hfr
        rw [substSymB_tuple] at ih; exact ih
      | tuple τs =>
        cases v_llbc with
        | tuple vs =>
          dsimp only; simp only [List.length_map]; split
          · exact ownValLoanFracListCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
              hΓ_new hΓ_ne F 0 fs τs vs (substSymB_list_false (by simpa [SymVal.containsSymB] using hfr))
          · exact .rfl
        | _ => exact .rfl
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          dsimp only
          cases structFieldSymTys? env.krate id rs ts cs trs with
          | none => exact .rfl
          | some fTys =>
            dsimp only; simp only [List.length_map]; split
            · exact ownValLoanFracListCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
                hΓ_new hΓ_ne F 0 fs fTys vs (substSymB_list_false (by simpa [SymVal.containsSymB] using hfr))
            · exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | F, .variant tyId vid disc fs, τ, v_llbc, hfr => by
      rw [substSymB_variant, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ_new hΓ_ne F (.variant tyId vid disc fs) base v_llbc hfr
        rw [substSymB_variant] at ih; exact ih
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          dsimp only; split
          · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
            | none => exact .rfl
            | some vTys =>
              dsimp only; simp only [List.length_map]; split
              · exact ownValLoanFracListCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
                  hΓ_new hΓ_ne F 0 fs vTys vs (substSymB_list_false (by simpa [SymVal.containsSymB] using hfr))
              · exact .rfl
          · exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | F, .array elemTy es, τ, v_llbc, hfr => by
      rw [substSymB_array, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ_new hΓ_ne F (.array elemTy es) base v_llbc hfr
        rw [substSymB_array] at ih; exact ih
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          dsimp only; simp only [List.length_map]; split
          · exact ownValLoanFracListCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
              hΓ_new hΓ_ne F 0 es _ vs (substSymB_list_false (by simpa [SymVal.containsSymB] using hfr))
          · exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | F, .slice elemTy es, τ, v_llbc, hfr => by
      rw [substSymB_slice, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ_new hΓ_ne F (.slice elemTy es) base v_llbc hfr
        rw [substSymB_slice] at ih; exact ih
      | slice elemTy' =>
        cases v_llbc with
        | slice vs =>
          dsimp only; simp only [List.length_map]; split
          · exact ownValLoanFracListCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
              hΓ_new hΓ_ne F 0 es _ vs (substSymB_list_false (by simpa [SymVal.containsSymB] using hfr))
          · exact .rfl
        | _ => exact .rfl
      | _ => exact .rfl
    | F, .box inner, τ, v_llbc, hfr => by
      rw [SymVal.substSymB.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ_new hΓ_ne F (.box inner) base v_llbc hfr
        rw [SymVal.substSymB.eq_def] at ih; exact ih
      | box innerTy =>
        cases v_llbc with
        | box _ inner_v =>
          exact ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
            hΓ_new hΓ_ne F.atInner inner innerTy inner_v (by simpa [SymVal.containsSymB] using hfr)
        | _ => exact .rfl
      | _ => exact .rfl
    | F, .borrowMut ℓ inner, τ, v_llbc, hfr => by
      rw [SymVal.substSymB.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      have hfr' : inner.containsSymB σ_new = false := by simpa [SymVal.containsSymB] using hfr
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ_new hΓ_ne F (.borrowMut ℓ inner) base v_llbc hfr
        rw [SymVal.substSymB.eq_def] at ih; exact ih
      | ref _ innerTy k =>
        cases k with
        | Shared => exact .rfl
        | Mut =>
          dsimp only
          by_cases huns : isUnsizedTarget env innerTy = true
          · simp only [huns, ↓reduceIte]
            cases env.resolveSem? innerTy with
            | none => exact .rfl
            | some I =>
              dsimp only
              have ih := fun v_in => ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
                hΓ_new hΓ_ne F.atInner inner innerTy v_in hfr'
              isplit <;> iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hrec⟩ <;>
                iexists ℓ_w, p', v_in <;>
                (isplitr; · { ipureintro; exact hv }) <;> (isplitr; · iexact Ha)
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %hmeta, %hw, %hal, %hlen, %harrTy⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off
                    isplitr; · iexact Ht
                    isplitr; · iexact Hpm
                    ipureintro; exact ⟨hmeta, hw, hal, (substSymB_slice_match_iff σ_new σ_old inner N).mp hlen, harrTy⟩
                isplitl [Hpl]; · iexact Hpl
                iapply (ih v_in).mp; iexact Hrec
              · isplitl [Hdisj]
                · icases Hdisj with ⟨%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Ht, #Hpm, %hmeta, %hw, %hal, %hlen, %harrTy⟩⟩
                  · ileft; ipureintro; exact heq
                  · iright; iexists p_thin, N, arrMiniTy, id, off
                    isplitr; · iexact Ht
                    isplitr; · iexact Hpm
                    ipureintro; exact ⟨hmeta, hw, hal, (substSymB_slice_match_iff σ_new σ_old inner N).mpr hlen, harrTy⟩
                isplitl [Hpl]; · iexact Hpl
                iapply (ih v_in).mpr; iexact Hrec
          · have huf : isUnsizedTarget env innerTy = false := Bool.eq_false_iff.mpr huns
            simp only [huf, Bool.false_eq_true, ↓reduceIte]
            cases v_llbc with
            | borrowMut ℓ' v_in =>
              dsimp only
              have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
                hΓ_new hΓ_ne F.atInner inner innerTy v_in hfr'
              isplit <;> iintro ⟨%heq, Hrec⟩ <;> (isplitr; · { ipureintro; exact heq })
              · iapply ih.mp; iexact Hrec
              · iapply ih.mpr; iexact Hrec
            | _ => exact .rfl
      | _ => exact .rfl
    | F, .borrowShr ℓ tb, τ, v_llbc, hfr => by
      rw [SymVal.substSymB.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ_new hΓ_ne F (.borrowShr ℓ tb) base v_llbc hfr
        rw [SymVal.substSymB.eq_def] at ih; exact ih
      | ref _ _ k => cases k <;> exact .rfl
      | _ => exact .rfl
    | F, .borrowRes ℓ tb, τ, v_llbc, hfr => by
      rw [SymVal.substSymB.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ_new hΓ_ne F (.borrowRes ℓ tb) base v_llbc hfr
        rw [SymVal.substSymB.eq_def] at ih; exact ih
      | ref _ _ k => cases k <;> exact .rfl
      | _ => exact .rfl
    | F, .borrowFake tb, τ, v_llbc, hfr => by
      rw [SymVal.substSymB.eq_def, ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; dsimp only
      cases τ with
      | pattern base _ =>
        have ih := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
          hΓ_new hΓ_ne F (.borrowFake tb) base v_llbc hfr
        rw [SymVal.substSymB.eq_def] at ih; exact ih
      | ref _ _ _ => exact .rfl
      | _ => exact .rfl
  termination_by _ v_sym τ _ => (sizeOf v_sym, sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem ownValLoanFracListCore_substSymB_aux
      (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB' : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (σ_new σ_old : SymId)
      (hΓ_new : Γ_symB'.get? σ_new = Γ_symB.get? σ_old)
      (hΓ_ne : ∀ σ, σ ≠ σ_new → Γ_symB'.get? σ = Γ_symB.get? σ) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.containsSymB σ_new = false) →
        ownValLoanFracListCore env L Γ Γ_symB' S γt true F k (fs.map (SymVal.substSymB σ_new σ_old)) τs vs ⊣⊢@{IProp GF}
          ownValLoanFracListCore env L Γ Γ_symB S γt true F k fs τs vs
    | _, _, [], [], [], _ => by
      rw [List.map_nil, ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
    | F, k, f :: fs, t :: ts, v :: vs, hfr => by
      rw [List.map_cons, ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
      have ih_hd := ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
        hΓ_new hΓ_ne (F.atIdx k) f t v (hfr f (.head _))
      have ih_tl := ownValLoanFracListCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old
        hΓ_new hΓ_ne F (k + 1) fs ts vs (fun g hg => hfr g (.tail _ hg))
      isplit <;> iintro ⟨H1, H2⟩ <;> isplitl [H1]
      · iapply ih_hd.mp; iexact H1
      · iapply ih_tl.mp; iexact H2
      · iapply ih_hd.mpr; iexact H1
      · iapply ih_tl.mpr; iexact H2
    | _, _, [], _ :: _, _, _ | _, _, [], [], _ :: _, _
    | _, _, _ :: _, [], _, _ | _, _, _ :: _, _ :: _, [], _ => by
      simp only [List.map_nil, List.map_cons]
      rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
  termination_by _ _ fs τs _ => (sizeOf fs, sizeOf τs, 1)
  decreasing_by all_goals (simp_wf; apply Prod.Lex.left; omega)
end

theorem OwnValLoanFrac_substSymB_rename
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB' : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal) (σ_new σ_old : SymId)
    (hΓ_new : Γ_symB'.get? σ_new = Γ_symB.get? σ_old)
    (hΓ_ne : ∀ σ, σ ≠ σ_new → Γ_symB'.get? σ = Γ_symB.get? σ)
    (hfr : v_sym.containsSymB σ_new = false) :
    OwnValLoanFrac env L Γ Γ_symB' S γt F (v_sym.substSymB σ_new σ_old) τ v_llbc ⊣⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc := by
  unfold OwnValLoanFrac
  exact ownValLoanFracCore_substSymB_aux env L Γ Γ_symB Γ_symB' S γt σ_new σ_old hΓ_new hΓ_ne F v_sym τ v_llbc hfr

theorem InterpAbsEntryF_substSymB
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB' : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (e : AbsProjEntry) (f : AbsEntryFrac) (σ_new σ_old : SymId)
    (hΓ_new : Γ_symB'.get? σ_new = Γ_symB.get? σ_old)
    (hΓ_ne : ∀ σ, σ ≠ σ_new → Γ_symB'.get? σ = Γ_symB.get? σ)
    (hfresh : e.containsSymB σ_new = false) :
    InterpAbsEntryF env L Γ Γ_symB' S γt (e.substSymB σ_new σ_old) f ⊣⊢@{IProp GF}
      InterpAbsEntryF env L Γ Γ_symB S γt e f := by
  cases e with
  | loanMut _ _ | borrowShr _ _ | projLoans _ _ _ | symProj _ _ _ _ =>
    dsimp only [AbsProjEntry.substSymB, InterpAbsEntryF, InterpAbsEntry]; exact .rfl
  | projBorrows σ ty R =>
    simp only [AbsProjEntry.containsSymB, beq_eq_false_iff_ne] at hfresh
    have hget : Γ_symB'.get? (if σ == σ_old then σ_new else σ) = Γ_symB.get? σ := by
      by_cases hs : σ = σ_old
      · subst hs; simp [hΓ_new]
      · simp [beq_false_of_ne hs, hΓ_ne σ hfresh.symm]
    dsimp only [AbsProjEntry.substSymB, InterpAbsEntryF, InterpAbsEntry]
    rw [hget]; exact .rfl
  | borrowMut ℓ val =>
    dsimp only [AbsProjEntry.substSymB]
    by_cases hig : ∃ t, val = .ignored t
    · obtain ⟨t, rfl⟩ := hig
      simp only [SymVal.substSymB, InterpAbsEntryF]; exact .rfl
    · have hne_ig : ∀ t, val ≠ .ignored t := fun t h => hig ⟨t, h⟩
      have hne_sub : ∀ t, val.substSymB σ_new σ_old ≠ .ignored t := fun t heq => by
        cases val <;> simp [SymVal.substSymB] at heq
        exact hne_ig t (by cases heq; rfl)
      have hrw (val' : SymVal) (hne' : ∀ t, val' ≠ .ignored t) (ΓB : SymBValEnv) :
          InterpAbsEntryF env L Γ ΓB S γt (.borrowMut ℓ val') f =
            match f with
            | .sub F_in => iprop(∃ (τ_v : SymTy) (v_llbc : LLBCVal),
                OwnValLoanFrac env L Γ ΓB S γt F_in val' τ_v v_llbc)
            | _ => iprop(⌜False⌝) := by
        cases val' <;> try rfl
        exact absurd rfl (hne' _)
      rw [hrw (val.substSymB σ_new σ_old) hne_sub Γ_symB', hrw val hne_ig Γ_symB]
      have hfr_v : val.containsSymB σ_new = false := by simpa [AbsProjEntry.containsSymB] using hfresh
      cases f with
      | none | shr _ => exact .rfl
      | sub F_in =>
        isplit <;> iintro ⟨%τ_v, %v_llbc, H⟩ <;> iexists τ_v, v_llbc
        · iapply (OwnValLoanFrac_substSymB_rename env L Γ Γ_symB Γ_symB' S γt F_in val τ_v v_llbc
            σ_new σ_old hΓ_new hΓ_ne hfr_v).mp; iexact H
        · iapply (OwnValLoanFrac_substSymB_rename env L Γ Γ_symB Γ_symB' S γt F_in val τ_v v_llbc
            σ_new σ_old hΓ_new hΓ_ne hfr_v).mpr; iexact H
  | loanShr ℓ snap =>
    dsimp only [AbsProjEntry.substSymB, InterpAbsEntryF]
    have hfr_s : snap.containsSymB σ_new = false := by simpa [AbsProjEntry.containsSymB] using hfresh
    cases S.get? (L ℓ) with
    | none =>
      cases f with
      | none | shr _ => exact .rfl
      | sub F_in =>
        isplit <;> iintro ⟨%τ_s, %u_s, H⟩ <;> iexists τ_s, u_s
        · iapply (OwnValLoanFrac_substSymB_rename env L Γ Γ_symB Γ_symB' S γt F_in snap τ_s u_s
            σ_new σ_old hΓ_new hΓ_ne hfr_s).mp; iexact H
        · iapply (OwnValLoanFrac_substSymB_rename env L Γ Γ_symB Γ_symB' S γt F_in snap τ_s u_s
            σ_new σ_old hΓ_new hΓ_ne hfr_s).mpr; iexact H
    | some pin =>
      cases hos : pin.ownsSnap
      · simp only [hos, Bool.false_eq_true, ↓reduceIte]
        cases f with
        | none | shr _ => exact .rfl
        | sub F_in =>
          isplit <;> iintro ⟨%τ_s, H⟩ <;> iexists τ_s
          · iapply (OwnValLoanFrac_substSymB_rename env L Γ Γ_symB Γ_symB' S γt F_in snap τ_s pin.valLlbc
              σ_new σ_old hΓ_new hΓ_ne hfr_s).mp; iexact H
          · iapply (OwnValLoanFrac_substSymB_rename env L Γ Γ_symB Γ_symB' S γt F_in snap τ_s pin.valLlbc
              σ_new σ_old hΓ_new hΓ_ne hfr_s).mpr; iexact H
      · simp only [hos, ↓reduceIte]; exact .rfl

theorem InterpAbsEntriesF_substSymB
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB Γ_symB' : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (es : List AbsProjEntry) (fs : List AbsEntryFrac) (σ_new σ_old : SymId)
    (hΓ_new : Γ_symB'.get? σ_new = Γ_symB.get? σ_old)
    (hΓ_ne : ∀ σ, σ ≠ σ_new → Γ_symB'.get? σ = Γ_symB.get? σ)
    (hfresh : ∀ e ∈ es, e.containsSymB σ_new = false) :
    InterpAbsEntriesF env L Γ Γ_symB' S γt (es.map (AbsProjEntry.substSymB σ_new σ_old)) fs ⊣⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt es fs := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => simp only [List.map_nil]; exact .rfl
    | cons _ _ => simp only [List.map_nil]; unfold InterpAbsEntriesF; isplit <;> iintro ⟨%hl, _⟩ <;> simp at hl
  | cons e es ih =>
    cases fs with
    | nil => simp only [List.map_cons]; unfold InterpAbsEntriesF; isplit <;> iintro ⟨%hl, _⟩ <;> simp at hl
    | cons f fs =>
      simp only [List.map_cons]
      refine (InterpAbsEntriesF_cons ..).trans ?_
      refine BI.BiEntails.trans (BI.sep_congr
        (InterpAbsEntryF_substSymB env L Γ Γ_symB Γ_symB' S γt e f σ_new σ_old
          hΓ_new hΓ_ne (hfresh e (.head _)))
        (ih fs (fun g hg => hfresh g (.tail _ hg)))) ?_
      exact (InterpAbsEntriesF_cons ..).symm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem absInKeys_substSymB (A : RegionAbs) (σ_new σ_old : SymId)
    (hfr : ∀ e ∈ A.entries, e.containsSymB σ_new = false) :
    ∀ q, (absInKeys (A.substSymB σ_new σ_old)).count q =
      ((absInKeys A).map (swapSymBPair σ_new σ_old)).count q := by
  intro q; dsimp only [absInKeys, RegionAbs.substSymB]
  suffices aux : ∀ es : List AbsProjEntry, (∀ e ∈ es, e.containsSymB σ_new = false) →
      ((es.map (AbsProjEntry.substSymB σ_new σ_old)).flatMap absInKeysOfEntry).count q =
      ((es.flatMap absInKeysOfEntry).map (swapSymBPair σ_new σ_old)).count q from aux A.entries hfr
  intro es; induction es with
  | nil => intro _; rfl
  | cons e es ih =>
    intro hfr_es
    have hf_e := hfr_es e (.head _)
    have ih' := ih fun g hg => hfr_es g (.tail _ hg)
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.count_append] at ih' ⊢
    suffices h1 : (absInKeysOfEntry (e.substSymB σ_new σ_old)).count q =
        ((absInKeysOfEntry e).map (swapSymBPair σ_new σ_old)).count q by omega
    have hproj : ∀ (σ : SymId) (τ : SymTy) (rs : List RegionVar), σ ≠ σ_new →
        (rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s =>
          (.proj (if σ == σ_old then σ_new else σ) r, τ_s)) =
        (rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)).map
          (swapSymBPair σ_new σ_old) := fun σ τ rs hne => by
      induction rs with
      | nil => rfl
      | cons r rs ihr =>
        simp only [List.filterMap_cons]
        cases hgb : τ.giveBackSlotTy? [r] with
        | none => exact ihr
        | some τ_s =>
          simp only [Option.map_some, List.map_cons, swapSymBPair, swapSymBSlotKey, beq_false_of_ne hne,
            Bool.false_eq_true, ↓reduceIte, ihr]
    cases e with
    | loanMut ℓ τ => rfl
    | projLoans σ τ rs =>
      simp only [AbsProjEntry.containsSymB, beq_eq_false_iff_ne] at hf_e
      simp only [AbsProjEntry.substSymB, absInKeysOfEntry, hproj σ τ rs hf_e.symm]
    | symProj σ τ rs il =>
      simp only [AbsProjEntry.containsSymB, beq_eq_false_iff_ne] at hf_e
      cases il <;> simp only [AbsProjEntry.substSymB, absInKeysOfEntry, List.map_nil]
      rw [hproj σ τ rs hf_e.symm]
    | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projBorrows _ _ _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem absOutKeys_substSymB (A : RegionAbs) (σ_new σ_old : SymId)
    (hfr : ∀ e ∈ A.entries, e.containsSymB σ_new = false) :
    ∀ q, (absOutKeys (A.substSymB σ_new σ_old)).count q =
      ((absOutKeys A).map (swapSymBPair σ_new σ_old)).count q := by
  intro q; dsimp only [absOutKeys, RegionAbs.substSymB]
  suffices aux : ∀ es : List AbsProjEntry, (∀ e ∈ es, e.containsSymB σ_new = false) →
      ((es.map (AbsProjEntry.substSymB σ_new σ_old)).flatMap absOutKeysOfEntry).count q =
      ((es.flatMap absOutKeysOfEntry).map (swapSymBPair σ_new σ_old)).count q from aux A.entries hfr
  intro es; induction es with
  | nil => intro _; rfl
  | cons e es ih =>
    intro hfr_es
    have hf_e := hfr_es e (.head _)
    have ih' := ih fun g hg => hfr_es g (.tail _ hg)
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.count_append] at ih' ⊢
    suffices h1 : (absOutKeysOfEntry (e.substSymB σ_new σ_old)).count q =
        ((absOutKeysOfEntry e).map (swapSymBPair σ_new σ_old)).count q by omega
    have hproj : ∀ (σ : SymId) (τ : SymTy) (rs : List RegionVar), σ ≠ σ_new →
        (rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s =>
          (.proj (if σ == σ_old then σ_new else σ) r, τ_s)) =
        (rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)).map
          (swapSymBPair σ_new σ_old) := fun σ τ rs hne => by
      induction rs with
      | nil => rfl
      | cons r rs ihr =>
        simp only [List.filterMap_cons]
        cases hgb : τ.giveBackSlotTy? [r] with
        | none => exact ihr
        | some τ_s =>
          simp only [Option.map_some, List.map_cons, swapSymBPair, swapSymBSlotKey, beq_false_of_ne hne,
            Bool.false_eq_true, ↓reduceIte, ihr]
    cases e with
    | borrowMut ℓ v =>
      simp only [AbsProjEntry.substSymB, absOutKeysOfEntry]
      have hty : (v.substSymB σ_new σ_old).absBorrowMutPointeeTy? = v.absBorrowMutPointeeTy? := by
        have heq := symVal_substSymB_ty? σ_new σ_old v
        cases v <;> rw [SymVal.substSymB.eq_def] at heq ⊢ <;>
          simp only [SymVal.absBorrowMutPointeeTy?] <;> first | rfl | exact heq
      rw [hty]
      cases v.absBorrowMutPointeeTy? <;> rfl
    | projBorrows σ τ rs =>
      simp only [AbsProjEntry.containsSymB, beq_eq_false_iff_ne] at hf_e
      simp only [AbsProjEntry.substSymB, absOutKeysOfEntry, hproj σ τ rs hf_e.symm]
    | symProj σ τ rs il =>
      simp only [AbsProjEntry.containsSymB, beq_eq_false_iff_ne] at hf_e
      cases il <;> simp only [AbsProjEntry.substSymB, absOutKeysOfEntry, List.map_nil]
      rw [hproj σ τ rs hf_e.symm]
    | loanMut _ _ | loanShr _ _ | borrowShr _ _ | projLoans _ _ _ => rfl

/-- Rename `.symB` keys along `RegionAbs.substSymB σ_new σ_old` on a single `InterpAbsBackSpec`. -/
theorem InterpAbsBackSpec_swapSymB
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc}
    {isDirect : Bool} {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (σ_new σ_old : SymId)
    (hΓ_new : Γ_symB'.get? σ_new = Γ_symB.get? σ_old)
    (hΓ_ne : ∀ σ, σ ≠ σ_new → Γ_symB'.get? σ = Γ_symB.get? σ)
    (hfr_A : ∀ e ∈ A.entries, e.containsSymB σ_new = false) :
    let slotRes' : SlotResMap ctx GF := fun k τ a => slotRes (swapSymBSlotKey σ_new σ_old k) τ a
    let back' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m₀ => do let m' ← back (m₀.swapSym σ_new σ_old); pure (m'.swapSym σ_new σ_old)
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB' S γt slotRes' MSpecs
        isDirect (firedSet.map (swapSymBSlotKey σ_new σ_old))
        (guardKeys.map (swapSymBSlotKey σ_new σ_old))
        (cancelKeys.map (swapSymBSlotKey σ_new σ_old))
        (writtenKeys.map (swapSymBSlotKey σ_new σ_old))
        (wireIn.map (swapSymBPair σ_new σ_old))
        (wireOut.map (swapSymBPair σ_new σ_old))
        (bypassReqs.map (swapSymBBypassSig σ_new σ_old))
        (ownedBypasses.map (swapSymBBypassSig σ_new σ_old))
        (guardInKeys.map (swapSymBSlotKey σ_new σ_old))
        (postOldOutPairs.map (swapSymBPair σ_new σ_old))
        (depSum.map (swapSymBPair σ_new σ_old))
        (wireGroups.map (List.map (swapSymBPair σ_new σ_old)))
        (rawOwnedBypasses.map (swapSymBBypassSig σ_new σ_old))
        (reservedBypasses.map (swapSymBBypassSig σ_new σ_old))
        (m.swapSym σ_new σ_old) (A.substSymB σ_new σ_old) fs back' := by
  intro slotRes' back'
  let P := BackTreePermSpec.ofSwapSymB (env := env) (bridge := bridge) (L := L) (γt := γt)
    (slotRes := slotRes) σ_new σ_old
  iintro H
  icases (InterpAbsBackSpec_entries_len_eq env ctx bridge L Γ Γ_symB S γt slotRes MSpecs) $$ H with
    ⟨%hlen, H'⟩
  have hin : ∀ q, (absInKeys (A.substSymB σ_new σ_old) ++ wireIn.map (swapSymBPair σ_new σ_old)).count q =
      ((absInKeys A ++ wireIn).map P.fp).count q := fun q => by
    simp only [List.map_append, List.count_append]
    have := absInKeys_substSymB A σ_new σ_old hfr_A q
    exact by rw [this]; rfl
  have hout : ∀ q, (absOutKeys (A.substSymB σ_new σ_old) ++ wireOut.map (swapSymBPair σ_new σ_old)).count q =
      ((absOutKeys A ++ wireOut).map P.fp).count q := fun q => by
    simp only [List.map_append, List.count_append]
    have := absOutKeys_substSymB A σ_new σ_old hfr_A q
    exact by rw [this]; rfl
  have hEnt : InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB' S γt (A.substSymB σ_new σ_old).entries fs :=
    (InterpAbsEntriesF_substSymB env L Γ Γ_symB Γ_symB' S γt A.entries fs σ_new σ_old
      hΓ_new hΓ_ne hfr_A).2
  have hres := InterpAbsBackSpec_perm MSpecs P (isDirect := isDirect) (firedSet := firedSet)
    (guardKeys := guardKeys) (cancelKeys := cancelKeys) (writtenKeys := writtenKeys)
    (bypassReqs := bypassReqs) (ownedBypasses := ownedBypasses)
    (guardInKeys := guardInKeys) (postOldOutPairs := postOldOutPairs) (depSum := depSum)
    (wireGroups := wireGroups) (rawOwnedBypasses := rawOwnedBypasses)
    (reservedBypasses := reservedBypasses) (m := m) (A := A) (fs := fs)
    (back := back) (by simp [RegionAbs.substSymB, hlen]) hin hout hEnt
    (fun _ _ _ => ⟨rfl, rfl⟩)
  have hb_br : bypassReqs.map P.fb = bypassReqs.map (swapSymBBypassSig σ_new σ_old) := rfl
  have hb_ob : ownedBypasses.map P.fb = ownedBypasses.map (swapSymBBypassSig σ_new σ_old) := rfl
  have hb_rob : rawOwnedBypasses.map P.fb = rawOwnedBypasses.map (swapSymBBypassSig σ_new σ_old) := rfl
  have hb_resv : reservedBypasses.map P.fb = reservedBypasses.map (swapSymBBypassSig σ_new σ_old) := rfl
  have hfk_eq : ∀ ks : List BackSlotKey, ks.map P.fk = ks.map (swapSymBSlotKey σ_new σ_old) := fun _ => rfl
  have hfp_eq : ∀ ps : List (BackSlotKey × SymTy), ps.map P.fp = ps.map (swapSymBPair σ_new σ_old) := fun _ => rfl
  have hdep_eq : depSum.map P.fp = depSum.map (swapSymBPair σ_new σ_old) := rfl
  have hwg_eq : wireGroups.map (List.map P.fp) = wireGroups.map (List.map (swapSymBPair σ_new σ_old)) := rfl
  have hm_eq : P.fm m = m.swapSym σ_new σ_old := rfl
  have hback_eq : (fun m₀ => do let m' ← back (P.fm m₀); pure (P.fm m')) = back' := rfl
  rw [hb_br, hb_ob, hb_rob, hb_resv, hfk_eq, hfk_eq, hfk_eq, hfk_eq, hfk_eq, hfp_eq, hdep_eq, hwg_eq,
    hm_eq, hback_eq] at hres
  iapply hres; iexact H'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bigSepL_mono_mem_s {α : Type} (Φ Ψ : α → IProp GF) :
    ∀ xs : List α, (∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) →
      ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x)
  | [], _ => .rfl
  | x :: xs, h =>
    (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ => Φ)).1.trans
      ((BI.sep_mono (h x (.head _)) (bigSepL_mono_mem_s Φ Ψ xs fun y hy => h y (.tail _ hy))).trans
        (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ => Ψ)).2)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bigSepL_map_const_s {α β : Type} (f : α → β) (Φ : β → IProp GF) :
    ∀ xs : List α, ([∗list] x ∈ xs, Φ (f x)) ⊢@{IProp GF} ([∗list] y ∈ xs.map f, Φ y)
  | [] => .rfl
  | _ :: xs =>
    (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ x => Φ (f x))).1.trans
      ((BI.sep_mono .rfl (bigSepL_map_const_s f Φ xs)).trans
        (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ y => Φ y)).2)

/-- Whole-DAG `substSymB σ_new σ_old` renaming theorem: transforms `InterpAbsDag` along
    `Ω.substSymB σ_new σ_old`, `env_exec.renameSymBKey σ_new σ_old`, and updated `Γ_symB'`
    at fresh `σ_new`. -/
theorem InterpAbsDag_substSymB_rename
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc}
    {F_abs : AbsId → List AbsEntryFrac} {absMeta : AbsId → AbsDagMeta}
    {firedKeysAll unfiredReservedKeys : List BackSlotKey}
    {wireKeys : List (BackSlotKey × SymTy)}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (σ_new σ_old : SymId)
    (hΓ_new : Γ_symB'.get? σ_new = Γ_symB.get? σ_old)
    (hΓ_ne : ∀ σ, σ ≠ σ_new → Γ_symB'.get? σ = Γ_symB.get? σ)
    (hfresh_Ω : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsSymB σ_new = false)
    (hfresh_slots : ∀ r, env_exec.slots (.proj σ_new r) = none) :
    let slotRes' : SlotResMap ctx GF := fun k τ a => slotRes (swapSymBSlotKey σ_new σ_old k) τ a
    let absMeta' : AbsId → AbsDagMeta := fun id => (absMeta id).swapSymB σ_new σ_old
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB' S γt slotRes' F_abs absMeta'
        (firedKeysAll.map (swapSymBSlotKey σ_new σ_old))
        (unfiredReservedKeys.map (swapSymBSlotKey σ_new σ_old))
        (wireKeys.map (swapSymBPair σ_new σ_old))
        (Ω.substSymB σ_new σ_old) (env_exec.renameSymBKey σ_new σ_old) := by
  intro slotRes' absMeta'
  let P := BackTreePermSpec.ofSwapSymB (env := env) (bridge := bridge) (L := L) (γt := γt)
    (slotRes := slotRes) σ_new σ_old
  have hslots_eq : (env_exec.renameSymBKey σ_new σ_old).slots =
      env_exec.slots.swapSym σ_new σ_old :=
    slotValMap_renameSym_eq_swapSym env_exec.slots hfresh_slots
  have hfm_inv : (env_exec.slots.swapSym σ_new σ_old).swapSym σ_new σ_old = env_exec.slots :=
    P.fm_inv env_exec.slots
  unfold InterpAbsDag
  iintro ⟨%⟨hall, hdisj, hsub, hbyp⟩, Hwire, Hlist⟩
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hslots_eq]
      have hall' : SlotMapAllFired (P.fm (env_exec.slots.swapSym σ_new σ_old)) firedKeysAll := by
        simpa only [show P.fm (env_exec.slots.swapSym σ_new σ_old) = env_exec.slots from hfm_inv] using hall
      exact (P.allFired_map_fk_iff (env_exec.slots.swapSym σ_new σ_old) firedKeysAll).mpr hall'
    · rw [hslots_eq]
      have hdisj' : SlotMapDisjoint (P.fm (env_exec.slots.swapSym σ_new σ_old)) unfiredReservedKeys := by
        simpa only [show P.fm (env_exec.slots.swapSym σ_new σ_old) = env_exec.slots from hfm_inv] using hdisj
      exact (P.disjoint_map_fk_iff (env_exec.slots.swapSym σ_new σ_old) unfiredReservedKeys).mpr hdisj'
    · intro k hk
      simp only [allUnfiredReservedKeys, SymState.substSymB, List.flatMap_map, List.mem_flatMap] at hk
      rcases hk with ⟨A, hA, hkA⟩
      have hid : (A.substSymB σ_new σ_old).id = A.id := rfl
      simp only [hid, absMeta', AbsDagMeta.swapSymB, List.mem_append, List.mem_map] at hkA
      rw [List.mem_map]
      rcases hkA with ⟨k₀, hk₀, rfl⟩ | ⟨k₀, hk₀, rfl⟩
      · exact ⟨k₀, hsub k₀ (List.mem_flatMap.mpr ⟨A, hA, List.mem_append_left _ hk₀⟩), rfl⟩
      · exact ⟨k₀, hsub k₀ (List.mem_flatMap.mpr ⟨A, hA, List.mem_append_right _ hk₀⟩), rfl⟩
    · intro A hA b hb
      simp only [SymState.substSymB, List.mem_map] at hA
      rcases hA with ⟨A₀, hA₀, rfl⟩
      have hid : (A₀.substSymB σ_new σ_old).id = A₀.id := rfl
      simp only [hid, absMeta', AbsDagMeta.swapSymB, List.mem_map] at hb
      rcases hb with ⟨b₀, hb₀, rfl⟩
      rcases hbyp A₀ hA₀ b₀ hb₀ with hf | ⟨B, hB, hbo⟩
      · left; rw [hslots_eq]
        have hd' : b₀.DoneAt (P.fm (env_exec.slots.swapSym σ_new σ_old)) := by
          simpa only [show P.fm (env_exec.slots.swapSym σ_new σ_old) = env_exec.slots from hfm_inv] using hf
        exact (P.doneAt_perm_iff (env_exec.slots.swapSym σ_new σ_old) b₀).mpr hd'
      · right; refine ⟨B.substSymB σ_new σ_old,
          by simp only [SymState.substSymB]; exact List.mem_map.mpr ⟨B, hB, rfl⟩,
          by have hidB : (B.substSymB σ_new σ_old).id = B.id := rfl
             simp only [hidB, absMeta', AbsDagMeta.swapSymB, ← List.map_append]
             exact List.mem_map.mpr ⟨b₀, hbo, rfl⟩⟩
  isplitl [Hwire]
  · rw [hslots_eq]
    have hw_iff := (BackTreePermSpec.wireSlotBag_perm_iff P (env_exec.slots.swapSym σ_new σ_old) wireKeys).1
    have hfp : wireKeys.map P.fp = wireKeys.map (swapSymBPair σ_new σ_old) := rfl
    rw [show P.fm (env_exec.slots.swapSym σ_new σ_old) = env_exec.slots from hfm_inv, hfp] at hw_iff
    iapply hw_iff; iexact Hwire
  · simp only [SymState.substSymB]
    iapply (bigSepL_map_const_s (RegionAbs.substSymB σ_new σ_old)
      (fun B => let mt := absMeta' B.id
        InterpAbsBackSpec env ctx bridge L Γ Γ_symB' S γt slotRes' MSpecs
          mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
          mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
          mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
          (env_exec.renameSymBKey σ_new σ_old).slots B (F_abs B.id)
          ((env_exec.renameSymBKey σ_new σ_old).backs B.id)) Ω.abs)
    iapply (bigSepL_mono_mem_s
      (fun A => let mt := absMeta A.id
        InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
          mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
          mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
          mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
          env_exec.slots A (F_abs A.id) (env_exec.backs A.id))
      (fun A => let mt := absMeta' (A.substSymB σ_new σ_old).id
        InterpAbsBackSpec env ctx bridge L Γ Γ_symB' S γt slotRes' MSpecs
          mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
          mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
          mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
          (env_exec.renameSymBKey σ_new σ_old).slots
          (A.substSymB σ_new σ_old) (F_abs (A.substSymB σ_new σ_old).id)
          ((env_exec.renameSymBKey σ_new σ_old).backs (A.substSymB σ_new σ_old).id))
      Ω.abs fun A hA => by
        have hid : (A.substSymB σ_new σ_old).id = A.id := rfl
        simp only [hid, absMeta', AbsDagMeta.swapSymB]
        rw [hslots_eq]
        exact InterpAbsBackSpec_swapSymB MSpecs σ_new σ_old hΓ_new hΓ_ne (hfresh_Ω A hA))
    iexact Hlist

end SubstSymBProofs

end SubstSymBSection

/-! ## Section 5: Silent Kernel Sanity Canaries -/

section SilentCanaries

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

private example :
    (default : AbsDagMeta).swapSymB 0 1 = default := rfl

private example :
    swapSymBSlotKey 7 3 (swapSymBSlotKey 7 3 (.proj 7 .erased)) = .proj 7 .erased :=
  swapSymBSlotKey_involutive 7 3 (.proj 7 .erased)

private example
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB Γ_symB' : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (F_abs : AbsId → List AbsEntryFrac)
    (absMeta : AbsId → AbsDagMeta)
    (firedKeysAll unfiredReservedKeys : List BackSlotKey)
    (wireKeys : List (BackSlotKey × SymTy))
    (Ω : SymState) (env_exec : SymExecEnv ctx)
    (hΓ_new : Γ_symB'.get? 7 = Γ_symB.get? 3)
    (hΓ_ne : ∀ σ, σ ≠ 7 → Γ_symB'.get? σ = Γ_symB.get? σ)
    (hfresh_Ω : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.containsSymB 7 = false)
    (hfresh_slots : ∀ r, env_exec.slots (.proj 7 r) = none) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB' S γt
        (fun k τ a => slotRes (swapSymBSlotKey 7 3 k) τ a)
        F_abs (fun id => (absMeta id).swapSymB 7 3)
        (firedKeysAll.map (swapSymBSlotKey 7 3))
        (unfiredReservedKeys.map (swapSymBSlotKey 7 3))
        (wireKeys.map (swapSymBPair 7 3))
        (Ω.substSymB 7 3) (env_exec.renameSymBKey 7 3) :=
  InterpAbsDag_substSymB_rename MSpecs 7 3 hΓ_new hΓ_ne hfresh_Ω hfresh_slots

end SilentCanaries

end AbsBackCombinators

end Aeneas.IrisWP
