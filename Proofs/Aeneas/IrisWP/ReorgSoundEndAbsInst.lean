/-
  Concrete EndAbs Hook Discharges & Top-Level `ReorgFreezeLeafHandlers` / `ReorgWithEnv` Assembly
  (`Aeneas.IrisWP.ReorgSoundEndAbsInst`, Wave-3B Concrete `M51` + `M52` + `M48..M52` Glue, Zero Bundles).

  Discharges and internalizes all 3 EndAbs obligations of `ReorgSound` with **zero** unproved
  hypothesis bundles (`[P1-B111-1..5]`, `[P2-B111-1..2]`) and **zero** `hres_pat` assumption (Batch 115):
  1. **Section 1 (`EndAbsFlatAndFlatMutResolveInst`)**:
     - `hres_endAbsFlat_of_endable`: proves `hres_endAbsFlat` directly from `EndableFlatMutResolvable sc Ω`
       with zero `resolve_noBorrows` and zero `hres_pat` assumptions.
     - `endAbsDag_flatMutResolve_of_endableHook`: proves `EndAbsDagSideCond.flatMutResolve` directly
       from `EndableFlatMutResolvable sc Ω`.
     - `mkEndAbsFlatHandler_concrete_ext`: concrete `ReorgRemainingLeafHandlers.endAbsFlat_sound`.
  2. **Section 2 (`NestedOutHookBridges`)**:
     - `nestedInnerAddrPins_symB_eq_emp` & Mode-A `AnonValMutPayloads` constructors
       (`anonValMutPayloads_borrowMut_symB_{unsized,of_wand,retainPayload}`).
     - Mode-A / Mode-B `EndAbsNestedItemSpec` (`optApp : Option TyApp`) & inductive multi-item
       lifter `endAbsDagNestedOutHook_of_items` establishing `EndAbsDagNestedOutHook` with exact `0`
       net fraction delta.
     - Concrete per-item provers:
       - `endAbsNestedItem_of_zeroShrEntry` (Mode-A or Mode-B zero-shared-fraction `SymBValEntry`),
       - `endAbsNestedItem_of_unparkComplSym` (unparking `σ_park ∈ complSyms` with `0` net fraction delta),
       - `endAbsNestedItem_of_nestedShellModeB` (`[P1-2]`, `[P2-2]`: unpacking
         `srWit.loanResKind ℓ = .nestedShell ℓ_in ty_mr pt` into Mode-B `ownValNoAddrAppOpt` at
         `v_llbc = .borrowMut (L ℓ) (.borrowRes (L ℓ_in))` with real inner loan `ℓ_in`),
       - `endAbsNestedItem_of_mutRefSlotRes` (`[P1-3]`: Mode-A `.full` decomposition with explicit `ℓ_in`).
  3. **Section 3 (`ConcreteReorgEndAbsAssembly`)**:
     - `EndAbsExtPinStable`, `EndAbsExtPinStable.of_reorgExtPinStable`, & `EndAbsExtPinStable.endableOnly`,
     - Pure wire-disjointness theorems `endAbsDag_noCoParentOriginColl_of_crossOriginInj` and
       `endAbsDag_noImmutWire_of_wireExt` proved directly from `StateWF` (`uniqueBorrowMut`) +
       cross-abstraction `CharonWireCoherent`,
     - `mkEndAbsDagHandler_concrete_ext`, `mkEndAbsDagHandler_of_flatOutSyms_ext`,
       `mkEndAbsDagHandler_endableHook`, `mkReorgRemainingLeafHandlers_concrete_ext`,
       `mkReorgLeafHandlers_concrete_ext`, `mkReorgFreezeLeafHandlers_concrete_ext`,
       `reorgOneWithEnv_sound_concrete_ext`, and `reorgWithEnv_sound_concrete_ext`.
-/
import Proofs.Aeneas.IrisWP.ReorgSound


set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl TraitRef VariantDecl FieldDecl)
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

attribute [local simp] Rat.zero_add Rat.add_zero

/-! ## Section 1: Concrete `hres_endAbsFlat` & `flatMutResolve` from `EndableFlatMutResolvable` -/

section EndAbsFlatAndFlatMutResolveInst

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Concrete discharge of Obligation 1 (`hres_endAbsFlat`) directly from `EndableFlatMutResolvable sc Ω`
    (`0` `hres_pat` assumption, `[P1-B109-1, 2]` + Batch 115). -/
theorem hres_endAbsFlat_of_endable
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (hendable : ∀ Ω L S slotRes U edges ectx F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndableFlatMutResolvable sc Ω) :
    ∀ {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      ∀ p ∈ outSyms, Nonempty (sc.ctx.carrier p.2.2) →
        (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? p.2.2 = some H) ∧
        ((∃ e_sl, ovsStripPatternsCore p.2.2 = .slice e_sl) → isUnsizedTarget sc.env p.2.2 = true) :=
  endAbsFlat_hres_of_endableFlatMutResolvable sc extHook hendable

/-- Concrete discharge of `EndAbsDagSideCond.flatMutResolve` directly from `EndableFlatMutResolvable sc Ω`
    (`0` `hres_pat` assumption, `[P1-B109-1, 2]` + Batch 115). -/
theorem endAbsDag_flatMutResolve_of_endableHook
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hendable : EndableFlatMutResolvable sc Ω) :
    ∀ os ∈ outSyms, os.2.2.hasBorrows = false → Nonempty (sc.ctx.carrier os.2.2) →
      (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? os.2.2 = some H) ∧
      ((∃ e_sl, ovsStripPatternsCore os.2.2 = .slice e_sl) → isUnsizedTarget sc.env os.2.2 = true) :=
  endAbsDag_flatMutResolve_of_endable sc hA hcanEnd hrel hendable

/-- Concrete `ReorgRemainingLeafHandlers.endAbsFlat_sound` from `EndableFlatMutResolvable`
    (`extHook`-parameterized, `0` `hres_pat`). -/
theorem mkEndAbsFlatHandler_concrete_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (hendable : ∀ Ω L S slotRes U edges ectx F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndableFlatMutResolvable sc Ω)
    (hextPin_pres : ∀ {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet (F_abs' : AbsId → List AbsEntryFrac),
      (∀ id, shrReqs id = []) →
      (∀ B ∈ Ω'.abs, B.entries.length = (F_abs' B.id).length) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
          p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extHook Ω' L S slotRes U edges (ectx.clearAbs aid) F_abs' shrReqs extRet) :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A →
      Ω.UniqueAbsAt aid →
      A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (execEndAbsBack sc.ctx aid outSyms projLinks [] env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  mkEndAbsFlatHandler_of_endable_withExtPin sc extHook hendable hextPin_pres

end EndAbsFlatAndFlatMutResolveInst

/-! ## Section 2: Mode-A `AnonValMutPayloads` & Concrete `EndAbsDagNestedOutHook` Bridges -/

section NestedOutHookBridges

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Fresh `SymId` strictly greater than every symbol in `xs`. -/
def eaiFreshSym (xs : List SymId) : SymId :=
  xs.foldl Nat.max 0 + 1

private theorem eai_foldl_max_ge : ∀ (xs : List Nat) (init x : Nat),
    x ∈ xs → x ≤ xs.foldl Nat.max init
  | [], _, _, h => by cases h
  | y :: ys, init, x, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | htl
    · suffices hle : ∀ (zs : List Nat) (a : Nat), a ≤ zs.foldl Nat.max a from
        Nat.le_trans (Nat.le_max_right init x) (hle ys (Nat.max init x))
      intro zs; induction zs with
      | nil => intro a; exact Nat.le_refl a
      | cons z zs ih => intro a; exact Nat.le_trans (Nat.le_max_left a z) (ih (Nat.max a z))
    · exact eai_foldl_max_ge ys (Nat.max init y) x htl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem eaiFreshSym_not_mem (xs : List SymId) : eaiFreshSym xs ∉ xs := by
  intro hm
  have hle := eai_foldl_max_ge xs 0 (eaiFreshSym xs) hm
  unfold eaiFreshSym at hle; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
theorem nestedInnerAddrPinsStep_symB_fst (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ : LLBC.Loan)
    (nextIdx : RegionVar → Nat) (σ : SymId) (ty₀ : SymTy) :
    ∀ ty : SymTy,
      (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ nextIdx (.symB σ ty₀) ty).1 = iprop(emp)
  | .pattern τ_in _ => by
    rw [NestedInnerAddrPinsStep.eq_def]
    exact nestedInnerAddrPinsStep_symB_fst L io placePin ℓ nextIdx σ ty₀ τ_in
  | .ref _ _ rk => by cases rk <;> rw [NestedInnerAddrPinsStep.eq_def]
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _ | .box _
  | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => by
    rw [NestedInnerAddrPinsStep.eq_def]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] in
/-- `NestedInnerAddrPins` on `.symB σ ty₀` is `emp` for every `ty : SymTy`. -/
theorem nestedInnerAddrPins_symB_eq_emp (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (ℓ : LLBC.Loan)
    (nextIdx : RegionVar → Nat) (σ : SymId) (ty₀ ty : SymTy) :
    NestedInnerAddrPins (GF := GF) krate L io placePin ℓ nextIdx (.symB σ ty₀) ty = iprop(emp) :=
  nestedInnerAddrPinsStep_symB_fst L io placePin ℓ nextIdx σ ty₀ ty

/-- Mode-A unsized-branch `AnonValMutPayloads` constructor for `(.borrowMut ℓ (.mkSym σ ty))`
    when `ty.hasBorrows = true` and `isUnsizedTarget sc.env ty = true`. -/
theorem anonValMutPayloads_borrowMut_symB_unsized
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState) (env_base : SymExecEnv sc.ctx) (placePin : BackSlotKey → List MrPlace)
    (ℓ : LLBC.Loan) (σ : SymId) (ty : SymTy) (a_l1 : sc.ctx.carrier ty) (v_llbc : LLBCVal)
    (htb : ty.hasBorrows = true) (huns : isUnsizedTarget sc.env ty = true)
    (hval : env_base.vals σ ty = some a_l1)
    (hbr : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty a_l1) :
    iprop(emp) ⊢@{IProp GF}
      AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        Ω' env_base placePin (.borrowMut ℓ (.mkSym σ ty)) (.ref .erased ty .Mut) v_llbc := by
  have hmk : SymVal.mkSym σ ty = .symB σ ty := by simp [SymVal.mkSym, htb]
  rw [hmk, AnonValMutPayloads.eq_def]; dsimp only
  simp only [huns, ↓reduceIte]
  rw [nestedInnerAddrPins_symB_eq_emp]
  iintro _
  iexists a_l1
  isplitr
  · ipureintro
    have hev : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env_base.vals (.symB σ ty) ty a_l1 := by
      simpa using EvalSymVal.symB (krate := krate) (opaqueAdts := sc.opaqueAdts)
        (ctx := sc.ctx) (sglob := sc.sglobSig) (Ω := Ω') hval ((eqUpToErasedRegions_iff ty ty).mpr rfl) rfl
    exact ⟨hev, hbr⟩
  · itrivial

/-- Mode-A Branch-3 (`isUnsizedTarget sc.env ty = false`, `sc.env.resolve? ty = none`)
    `AnonValMutPayloads` constructor for `(.borrowMut ℓ (.mkSym σ ty))` from a recombination wand. -/
theorem anonValMutPayloads_borrowMut_symB_of_wand
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState) (env_base : SymExecEnv sc.ctx) (placePin : BackSlotKey → List MrPlace)
    (ℓ : LLBC.Loan) (σ : SymId) (ty : SymTy) (a_l1 : sc.ctx.carrier ty) (v_in : LLBCVal)
    (htb : ty.hasBorrows = true)
    (huns : isUnsizedTarget sc.env ty = false)
    (hres : sc.env.resolve? ty = none)
    (hval : env_base.vals σ ty = some a_l1)
    (hbr : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty a_l1) :
    (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
          (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
          (vals_symB' : SymValEnv sc.ctx) (F_w : BorShrFracMap),
        ⌜(∀ ℓ₀, (SymVal.symB σ ty).containsLoan ℓ₀ = true → L' ℓ₀ = L ℓ₀) ∧
         (∀ s τ₀, symValContainsSymTy s τ₀ (.symB σ ty) →
           OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' env_base.vals s τ₀) ∧
         (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b (.symB σ ty) → Γ_symB'.get? σ₀ = some e₀ →
           e₀.origTy = τ_b ∧
           (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
             OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' s τ₀) ∧
           ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
             env_base.vals σ₀ τ_b = some a_b ∧
             EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
               (SymState.empty.withGhostStaticLoans extShr) vals_symB' e₀.valSym τ_b a_b)⌝ -∗
        OwnValLoanFrac sc.env L' Γ' Γ_symB' S' γt F_w (.symB σ ty) ty v_in -∗
        LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan ℓ) ty a_l1 ∗
        OwnValShrOnly sc.env L' Γ_symB' S' γt F_w (.symB σ ty) ty) ⊢@{IProp GF}
      AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        Ω' env_base placePin (.borrowMut ℓ (.mkSym σ ty)) (.ref .erased ty .Mut)
        (.borrowMut (L ℓ) v_in) := by
  have hmk : SymVal.mkSym σ ty = .symB σ ty := by simp [SymVal.mkSym, htb]
  rw [hmk, AnonValMutPayloads.eq_def]; dsimp only
  simp only [huns, Bool.false_eq_true, ↓reduceIte, hres]
  rw [nestedInnerAddrPins_symB_eq_emp]
  iintro Hwand
  iexists a_l1
  isplitr
  · ipureintro
    have hev : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env_base.vals (.symB σ ty) ty a_l1 := by
      simpa using EvalSymVal.symB (krate := krate) (opaqueAdts := sc.opaqueAdts)
        (ctx := sc.ctx) (sglob := sc.sglobSig) (Ω := Ω') hval ((eqUpToErasedRegions_iff ty ty).mpr rfl) rfl
    exact ⟨hev, hbr⟩
  · isplitl [Hwand]; { iexact Hwand }; itrivial

/-- Mode-A Branch-3 `AnonValMutPayloads` constructor directly retaining `LoanMutSlotPayload`
    inside the deferred wand and converting `OwnValLoanFrac` to `OwnValShrOnly` via
    `OwnValLoanFrac_to_OwnValShrOnly`. -/
theorem anonValMutPayloads_borrowMut_symB_retainPayload
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState) (env_base : SymExecEnv sc.ctx) (placePin : BackSlotKey → List MrPlace)
    (ℓ : LLBC.Loan) (σ : SymId) (ty : SymTy) (a_l1 : sc.ctx.carrier ty) (v_in : LLBCVal)
    (htb : ty.hasBorrows = true)
    (huns : isUnsizedTarget sc.env ty = false)
    (hres : sc.env.resolve? ty = none)
    (hval : env_base.vals σ ty = some a_l1)
    (hbr : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty a_l1) :
    LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan ℓ) ty a_l1 ⊢@{IProp GF}
      AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
        Ω' env_base placePin (.borrowMut ℓ (.mkSym σ ty)) (.ref .erased ty .Mut)
        (.borrowMut (L ℓ) v_in) := by
  iintro Hpay
  iapply (anonValMutPayloads_borrowMut_symB_of_wand sc L γt slotRes U Ω' env_base placePin
    ℓ σ ty a_l1 v_in htb huns hres hval hbr)
  iintro %L' %Γ' %Γ_symB' %S' %_ %F_w %_ Hfrac
  isplitl [Hpay]; { iexact Hpay }
  iapply (OwnValLoanFrac_to_OwnValShrOnly sc.env L' Γ' Γ_symB' S' γt F_w (.symB σ ty) ty v_in)
  iexact Hfrac

/-! ### Valuation & Environment Monotonicity Helpers for Multi-Item `EndAbsDagNestedOutHook` -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eai_plug_containsSym :
    ∀ (C : SymValCtx) (w : SymVal) {σ : SymId},
      w.containsSym σ = true → (C.plug w).containsSym σ = true
  | .hole, _, _, h => h
  | .box C, w, _, h | .borrowMut _ C, w, _, h | .loanShr _ C, w, _, h => by
    simpa [SymValCtx.plug, SymVal.containsSym] using eai_plug_containsSym C w h
  | .tuple pre C post, w, _, h | .variant _ _ _ pre C post, w, _, h
  | .array _ pre C post, w, _, h | .slice _ pre C post, w, _, h => by
    simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach,
      _root_.true_and, Subtype.exists]
    exact ⟨C.plug w, by simp, eai_plug_containsSym C w h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eai_readTarget_containsSym_mem_allSyms
    {Ω_g : SymState} {t : SymReadTarget} {w : SymVal} {σ : SymId}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω_g = some w) (hc : w.containsSym σ = true) :
    σ ∈ Ω_g.allSyms := by
  cases t with
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
  | symHole h =>
    cases h with
    | localHole x C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hx : Ω_g.getLocal? x <;> simp only [hx] at hr <;> try contradiction
      rename_i st; cases st <;> simp only at hr <;> try contradiction
      rename_i vx
      rw [SymValCtx.extract?_eq_some_iff] at hr
      exact (mem_allSyms_iff_containsSym Ω_g σ).mpr
        (Or.inl ⟨x, vx, hx, hr ▸ eai_plug_containsSym C w hc⟩)
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω_g.getAnon? u <;> simp only [hu] at hr <;> try contradiction
      rename_i vu
      rw [SymValCtx.extract?_eq_some_iff] at hr
      exact (mem_allSyms_iff_containsSym Ω_g σ).mpr
        (Or.inr (Or.inl ⟨u, vu, hu, hr ▸ eai_plug_containsSym C w hc⟩))
  | absHole bid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω_g.findAbs? bid <;> simp only [hfa] at hr <;> try contradiction
    rename_i B; cases he : B.entries[idx]? <;> simp only [he] at hr <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hr
    rcases hr with ⟨v, hv, hex⟩
    have hB : B ∈ Ω_g.abs := dagEnd_findAbs?_mem hfa
    have he_mem : e ∈ B.entries := List.mem_of_getElem? he
    have hcv : v.containsSym σ = true :=
      (SymValCtx.extract?_eq_some_iff.mp hex) ▸ eai_plug_containsSym C w hc
    have hce : e.containsSym σ = true := by
      cases e <;> simp only [AbsProjEntry.val?, Option.some.injEq] at hv <;> try contradiction
      all_goals (subst hv; simpa [AbsProjEntry.containsSym, SymVal.containsSym] using hcv)
    exact (mem_allSyms_iff_containsSym Ω_g σ).mpr
      (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he_mem, hce⟩⟩))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Transport `EvalSymVal` on identical `Ω_g` from `vals₁` to `vals₂` whenever `vals₂` agrees
    with `vals₁` on `Ω_g.allSyms`, on symbols in `v`, and on `.stat`. -/
theorem eai_evalSymVal_vals_congr
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω_g : SymState}
    {vals₁ vals₂ : SymValEnv ctx}
    (hpres_Ω : ∀ s ∈ Ω_g.allSyms, vals₂ s = vals₁ s)
    (hpres_stat : vals₂.stat = vals₁.stat)
    {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}
    (hev : EvalSymVal krate opaqueAdts ctx sglobSig Ω_g vals₁ v τ a)
    (hpres_v : ∀ s, v.containsSym s = true → vals₂ s = vals₁ s) :
    EvalSymVal krate opaqueAdts ctx sglobSig Ω_g vals₂ v τ a := by
  refine EvalSymVal.rec
    (motive_1 := fun v τ a _ =>
      (∀ s, v.containsSym s = true → vals₂ s = vals₁ s) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω_g vals₂ v τ a)
    (motive_2 := fun vs el as' _ =>
      (∀ e ∈ vs, ∀ s, e.containsSym s = true → vals₂ s = vals₁ s) →
      EvalSymValList krate opaqueAdts ctx sglobSig Ω_g vals₂ vs el as')
    (motive_3 := fun vs τs tup _ =>
      (∀ v ∈ vs, ∀ s, v.containsSym s = true → vals₂ s = vals₁ s) →
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω_g vals₂ vs τs tup)
    (fun b _ => .bool b)
    (fun uty n u hu _ => .uint uty n u hu)
    (fun ity n i hi _ => .sint ity n i hi)
    (fun c _ => .char c)
    (fun hfp heq _ => .fnDef hfp heq)
    (fun hty heq _ => .boxDerefPtr hty heq)
    (fun hget heqTy heq hσ =>
      .sym ((congrFun (hσ _ (by simp [SymVal.containsSym])) _).trans hget) heqTy heq)
    (fun hget heqTy heq hσ =>
      .symB ((congrFun (hσ _ (by simp [SymVal.containsSym])) _).trans hget) heqTy heq)
    (fun hget heqTy heq hσ =>
      .symSliceAsArray ((congrFun (hσ _ (by simp [SymVal.containsSym])) _).trans hget) heqTy heq)
    (fun hget heqTy heq hσ =>
      .symBSliceAsArray ((congrFun (hσ _ (by simp [SymVal.containsSym])) _).trans hget) heqTy heq)
    (fun _ ih hσ => .box (ih (fun s hs => hσ s (by simpa [SymVal.containsSym] using hs))))
    (fun _ ih hσ => .borrowMut (ih (fun s hs => hσ s (by simpa [SymVal.containsSym] using hs))))
    (fun hf ht hr _ ih _ =>
      .borrowShrLocal hf ht hr (ih (fun s hs =>
        hpres_Ω s (eai_readTarget_containsSym_mem_allSyms ht hr (by simp [SymVal.containsSym, hs])))))
    (fun hf ht hr _ ih _ =>
      .borrowRes hf ht hr (ih (fun s hs =>
        hpres_Ω s (eai_readTarget_containsSym_mem_allSyms ht hr (by simp [SymVal.containsSym, hs])))))
    (fun hs hl hty heq _ => .borrowShrStatic hs hl hty heq)
    (fun hst hnot hget hty heq _ => .borrowShrDynStatic hst hnot (hpres_stat ▸ hget) hty heq)
    (fun _ ih hσ => .loanShr (ih (fun s hs => hσ s (by simp [SymVal.containsSym, hs]))))
    (fun hty hlen _ ih hσ => .array hty hlen (ih (fun e he s hs => hσ s (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨e, he, hs⟩))))
    (fun hty _ ih hσ => .slice hty (ih (fun e he s hs => hσ s (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨e, he, hs⟩))))
    (fun hty _ ih hσ => .arrayAsSlice hty (ih (fun e he s hs => hσ s (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨e, he, hs⟩))))
    (fun hty hlen _ ih hσ => .sliceAsArray hty hlen (ih (fun e he s hs => hσ s (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨e, he, hs⟩))))
    (fun _ heq ha ih hσ => .tuple (ih (fun e he s hs => hσ s (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨e, he, hs⟩))) heq ha)
    (fun _ heq ih hσ => .pattern (ih hσ) heq)
    (fun hfl _ hpk ih hσ => .structAdt hfl (ih (fun e he s hs => hσ s (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨e, he, hs⟩))) hpk)
    (fun hfl _ hpk ih hσ => .enumAdt hfl (ih (fun e he s hs => hσ s (by
      simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨e, he, hs⟩))) hpk)
    (fun elemTy _ => .nil elemTy)
    (fun _ _ ih1 ih2 hσ => .cons (ih1 (hσ _ (.head _))) (ih2 (fun g hg => hσ g (.tail _ hg))))
    (fun _ => .nil)
    (fun _ ih hσ => .single (ih (hσ _ (.head _))))
    (fun _ _ ih1 ih2 hσ => .cons (ih1 (hσ _ (.head _))) (ih2 (fun g hg => hσ g (.tail _ hg))))
    hev hpres_v

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Transport `SymBInnerCoherent` on identical `Ω_g` from `vals₁` to `vals₂` whenever `vals₂`
    agrees with `vals₁` on `Ω_g.allSyms`, on plain symbols in `snap`, and on `.stat`. -/
theorem eai_symBInnerCoherent_vals_congr
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω_g : SymState}
    {vals₁ vals₂ : SymValEnv ctx}
    (hpres_Ω : ∀ s ∈ Ω_g.allSyms, vals₂ s = vals₁ s)
    (hpres_stat : vals₂.stat = vals₁.stat) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      (∀ s, snap.containsPlainSym s = true → vals₂ s = vals₁ s) →
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω_g vals₁ snap v_sym τ →
      SymBInnerCoherent opaqueAdts ctx sglobSig Ω_g vals₂ snap v_sym τ := by
  have hlist :
      ∀ (xs : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ x ∈ xs, ∀ w t,
          (∀ s, x.containsPlainSym s = true → vals₂ s = vals₁ s) →
          SymBInnerCoherent opaqueAdts ctx sglobSig Ω_g vals₁ x w t →
          SymBInnerCoherent opaqueAdts ctx sglobSig Ω_g vals₂ x w t) →
        (∀ x ∈ xs, ∀ s, x.containsPlainSym s = true → vals₂ s = vals₁ s) →
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω_g vals₁ xs fs τs →
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω_g vals₂ xs fs τs := by
    intro xs; induction xs with
    | nil =>
      intro fs τs _ _ h
      cases fs <;> cases τs <;> rw [SymBInnerCoherentList.eq_def] at h ⊢ <;> exact h
    | cons x xs ihx =>
      intro fs τs hrec hxs h
      cases fs <;> cases τs <;> rw [SymBInnerCoherentList.eq_def] at h ⊢
      · exact h
      · exact h
      · exact h
      · exact ⟨hrec x (.head _) _ _ (hxs x (.head _)) h.1,
          ihx _ _ (fun z hz => hrec z (.tail _ hz)) (fun z hz => hxs z (.tail _ hz)) h.2⟩
  intro snap; induction snap using SymBInnerSnap.ind with
  | none => intro _ _ _ h; rw [SymBInnerCoherent.eq_def] at h ⊢; exact h
  | shr v_in _ sub _ _ _ ih =>
    intro _ τ hpres
    rw [SymBInnerCoherent.eq_def, SymBInnerCoherent.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | ref _ innerTy rk => cases rk with
      | Mut => exact id
      | Shared =>
        intro ⟨⟨a_in, hev⟩, hsub⟩
        have hev' := eai_evalSymVal_vals_congr hpres_Ω hpres_stat hev
          (fun s hc => hpres s (by rw [SymBInnerSnap.containsPlainSym.eq_def]; simp [hc]))
        exact ⟨⟨a_in, hev'⟩, ih v_in innerTy
          (fun s hc => hpres s (by rw [SymBInnerSnap.containsPlainSym.eq_def]; simp [hc])) hsub⟩
    | _ => exact id
  | fields ss ih =>
    intro v_sym τ hpres
    have hss : ∀ s₀ ∈ ss, ∀ s, s₀.containsPlainSym s = true → vals₂ s = vals₁ s :=
      fun s₀ hs₀ s hc => hpres s (by
        rw [SymBInnerSnap.containsPlainSym.eq_def, List.any_eq_true]
        exact ⟨⟨s₀, hs₀⟩, List.mem_attach _ _, hc⟩)
    rw [SymBInnerCoherent.eq_def, SymBInnerCoherent.eq_def]; dsimp only
    cases v_sym with
    | box inner =>
      cases ovsStripPatternsCore τ with
      | box innerTy =>
        dsimp only; cases ss with
        | nil => exact id
        | cons s r => cases r with | nil => exact ih s (.head _) inner innerTy (hss s (.head _)) | cons _ _ => exact id
      | _ => exact id
    | borrowMut _ inner =>
      cases ovsStripPatternsCore τ with
      | ref _ innerTy rk =>
        cases rk with
        | Shared => exact id
        | Mut =>
          dsimp only; cases ss with
          | nil => exact id
          | cons s r => cases r with | nil => exact ih s (.head _) inner innerTy (hss s (.head _)) | cons _ _ => exact id
      | _ => exact id
    | tuple fs =>
      cases ovsStripPatternsCore τ with
      | tuple τs => dsimp only; split; { exact hlist ss fs τs ih hss }; exact id
      | adt id' rs ts cs trs =>
        dsimp only; cases structFieldSymTys? krate id' rs ts cs trs with
        | none => exact id
        | some fTys => dsimp only; split; { exact hlist ss fs fTys ih hss }; exact id
      | _ => exact id
    | variant tyId vid disc fs =>
      cases ovsStripPatternsCore τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => exact id
          | some vTys => dsimp only; split; { exact hlist ss fs vTys ih hss }; exact id
        · exact id
      | _ => exact id
    | array _ es =>
      cases ovsStripPatternsCore τ with
      | array elemTy' _ => dsimp only; split; { exact hlist ss es _ ih hss }; exact id
      | _ => exact id
    | slice _ es =>
      cases ovsStripPatternsCore τ with
      | slice elemTy' | array elemTy' _ => dsimp only; split; { exact hlist ss es _ ih hss }; exact id
      | _ => exact id
    | _ => exact id

theorem eai_symBindingCoherent_congr
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc} {vals₁ vals₂ : SymValEnv ctx}
    {s : SymId} {τ₀ : SymTy}
    (hΓ : Γ₂.get? s = Γ₁.get? s) (hvals : vals₂ s = vals₁ s)
    (h : SymBindingCoherent env ctx bridge Γ₁ vals₁ s τ₀) :
    SymBindingCoherent env ctx bridge Γ₂ vals₂ s τ₀ := by
  have hbinds : ∀ {H : HiTyRel T GF Eff pc} {a : H.HiTy}, Γ₁.Binds s H a → Γ₂.Binds s H a :=
    fun ⟨b, hb, hH, hv⟩ => ⟨b, hΓ.trans hb, hH, hv⟩
  rcases h with ⟨H, hres, a_hi, a_l1, hb, hv, hrel⟩ |
      ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, hv1, hv2, hlen, hcast, hrel⟩
  · exact Or.inl ⟨H, hres, a_hi, a_l1, hbinds hb, (congrFun hvals τ₀).trans hv, hrel⟩
  · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hbinds hb,
      (congrFun hvals (.slice el)).trans hv1, (congrFun hvals (.array el len)).trans hv2,
      hlen, hcast, hrel⟩

/-! ### Per-Item `EndAbsNestedItemSpec` (Mode-A & Mode-B) & Inductive Multi-Item Lifter -/

/-- Composable single-item bridge for one borrow-bearing released entry `p = (ℓ, σ, ty)`
    (`ty.hasBorrows = true`) during `endAbsDag`, supporting both Mode-A (`optApp = none` →
    `AnonValMutPayloads`) and Mode-B (`optApp = some t_u` → `ownValNoAddrAppOpt`, `[P2-2]`). -/
def EndAbsNestedItemSpec
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState)
    (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (p : LLBC.Loan × SymId × SymTy) : Prop :=
  ∀ (Γ_acc : SymValTypedEnv T GF Eff pc) (Γ_symB_acc : SymBValEnv)
    (env_base : SymExecEnv sc.ctx) (valsB_acc : SymValEnv sc.ctx)
    (placePin : BackSlotKey → List MrPlace) (avoid_acc compl_acc : List SymId)
    (a_l1 : sc.ctx.carrier p.2.2),
    p.2.2.hasBorrows = true →
    p.2.1 ∉ compl_acc →
    env_base.vals p.2.1 p.2.2 = some a_l1 →
    SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.2.2 a_l1 →
    ⊢@{IProp GF} iprop(
    LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan p.1) p.2.2 a_l1 -∗
    ComplSymsTokBag sc.env.krate L Γ_symB_acc S γt compl_acc -∗
    |={⊤}=> ∃ (Γ_next : SymValTypedEnv T GF Eff pc)
      (valsB_next : SymValEnv sc.ctx) (v_llbc : LLBCVal) (optApp : Option TyApp)
      (compl_next : List SymId) (e : SymBValEntry),
      ⌜(∀ s ∈ avoid_acc, Γ_next.get? s = Γ_acc.get? s) ∧
       (∀ s ∈ avoid_acc, valsB_next s = valsB_acc s) ∧
       valsB_next.stat = valsB_acc.stat ∧
       (∀ σ' ∈ compl_next, σ' ∈ compl_acc) ∧
       e.origTy = p.2.2 ∧
       SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans)
         valsB_next e.inner e.valSym p.2.2 ∧
       EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans)
         valsB_next e.valSym p.2.2 a_l1 ∧
       (∀ s τ₀, (symValContainsSymTy s τ₀ e.valSym ∨ SymBInnerContainsSymTy s τ₀ e.inner) →
         SymBindingCoherent sc.env sc.ctx sc.bridge Γ_next valsB_next s τ₀) ∧
       (∀ ℓ₀, (e.valSym.containsBorrowShrRes ℓ₀ = true ∨ e.inner.containsLoanShr ℓ₀ = true ∨
           e.inner.containsBorrowShrRes ℓ₀ = true) → (S.get? (L ℓ₀)).isSome = true) ∧
       (∀ owns₀ L₀ ℓ_p, valResFracSum owns₀ L₀ e.fracMap ℓ_p e.valSym = 0) ∧
       (∀ owns₀ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r →
         valSymBShrFracSum owns₀ (Γ_symB_acc.insert p.2.1 e) L (L ℓ_r) (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) +
           complSymsShrFracSum sc.env.krate (Γ_symB_acc.insert p.2.1 e) L (L ℓ_r) compl_next =
         complSymsShrFracSum sc.env.krate Γ_symB_acc L (L ℓ_r) compl_acc) ∧
       (∀ owns₀ ℓ_v,
         (AbsHostedLoanShr Ω' ℓ_v ∨ (∃ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r ∧ ℓ_v ≠ ℓ_r ∧ L ℓ_v = L ℓ_r)) →
         valSymBShrFracSum owns₀ (Γ_symB_acc.insert p.2.1 e) id ℓ_v (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) +
           complSymsShrFracSum sc.env.krate (Γ_symB_acc.insert p.2.1 e) id ℓ_v compl_next =
         complSymsShrFracSum sc.env.krate Γ_symB_acc id ℓ_v compl_acc)⌝ ∗
      (match optApp with
       | none => AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
           Ω' env_base placePin (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_llbc
       | some t_u => iprop(⌜SymTyAppCompat sc.env (.ref .erased p.2.2 .Mut) t_u⌝ ∗
           ownValNoAddrAppOpt sc.env.hκ.toInstCtx γt t_u v_llbc)) ∗
      OwnValLoanFrac sc.env L Γ_next (Γ_symB_acc.insert p.2.1 e) S γt BorShrFracMap.empty
        (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_llbc ∗
      ComplSymsTokBag sc.env.krate L (Γ_symB_acc.insert p.2.1 e) S γt compl_next)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eai_valSymBShrFracSum_borrowMut_symB_congr
    (owns₀ : LLBC.Loan → Bool) {Γ₁ Γ₂ : SymBValEnv} (L₀ : LLBC.Loan → LLBC.Loan)
    (ℓ_phys ℓ : LLBC.Loan) (σ : SymId) (ty : SymTy) (htb : ty.hasBorrows = true)
    (hget : Γ₂.get? σ = Γ₁.get? σ) :
    valSymBShrFracSum owns₀ Γ₂ L₀ ℓ_phys (.borrowMut ℓ (.mkSym σ ty)) =
      valSymBShrFracSum owns₀ Γ₁ L₀ ℓ_phys (.borrowMut ℓ (.mkSym σ ty)) := by
  have hmk : SymVal.mkSym σ ty = .symB σ ty := by simp [SymVal.mkSym, htb]
  rw [hmk, valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
  rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
  rw [hget]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eai_complSymsShrFracSum_congr
    {Γ₁ Γ₂ : SymBValEnv} (L₀ : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (cs : List SymId) (hget : ∀ σ ∈ cs, Γ₂.get? σ = Γ₁.get? σ) :
    complSymsShrFracSum krate Γ₂ L₀ ℓ_phys cs =
      complSymsShrFracSum krate Γ₁ L₀ ℓ_phys cs := by
  unfold complSymsShrFracSum
  refine congrArg List.sum (List.map_congr_left fun σ hσ => ?_)
  rw [hget σ hσ]

private theorem eai_nested_items_loop
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState) (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (env_base : SymExecEnv sc.ctx) (placePin : BackSlotKey → List MrPlace) :
    ∀ (xs : List (LLBC.Loan × SymId × SymTy)),
      (∀ p ∈ xs, p.2.2.hasBorrows = true) →
      (xs.map (·.2.1)).Nodup →
      (xs.map Prod.fst).Nodup →
      (∀ p ∈ xs, EndAbsNestedItemSpec sc γt L S slotRes U Ω' extShrLoans p) →
      ∀ (Γ_acc : SymValTypedEnv T GF Eff pc) (Γ_symB_acc : SymBValEnv)
        (valsB_acc : SymValEnv sc.ctx) (avoid_acc compl_acc : List SymId),
        (∀ s ∈ (Ω'.withGhostStaticLoans extShrLoans).allSyms, s ∈ avoid_acc) →
        (∀ p ∈ xs, p.2.1 ∉ compl_acc) →
        ⊢@{IProp GF} iprop(
        ([∗list] p ∈ xs,
          ∃ a_l1 : sc.ctx.carrier p.2.2,
            ⌜env_base.vals p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.2.2 a_l1⌝ ∗
            LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan p.1) p.2.2 a_l1) -∗
        ComplSymsTokBag sc.env.krate L Γ_symB_acc S γt compl_acc -∗
        |={⊤}=> ∃ (Γ_ext : SymValTypedEnv T GF Eff pc) (Γ_symB_ext : SymBValEnv)
          (valsB_ext : SymValEnv sc.ctx) (llbc_nested : LLBC.Loan → LLBCVal)
          (nestedApp? : LLBC.Loan → Option TyApp) (complSyms' : List SymId),
          ⌜(∀ s ∈ avoid_acc, Γ_ext.get? s = Γ_acc.get? s) ∧
           (∀ s ∈ avoid_acc, valsB_ext s = valsB_acc s) ∧
           valsB_ext.stat = valsB_acc.stat ∧
           (∀ σ, (∀ p ∈ xs, p.2.1 ≠ σ) → Γ_symB_ext.get? σ = Γ_symB_acc.get? σ) ∧
           (∀ σ ∈ complSyms', σ ∈ compl_acc) ∧
           (∀ p ∈ xs,
             ∃ (e : SymBValEntry) (a_l1 : sc.ctx.carrier p.2.2),
               Γ_symB_ext.get? p.2.1 = some e ∧
               e.origTy = p.2.2 ∧
               SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans)
                 valsB_ext e.inner e.valSym p.2.2 ∧
               env_base.vals p.2.1 p.2.2 = some a_l1 ∧
               EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans)
                 valsB_ext e.valSym p.2.2 a_l1 ∧
               (∀ s τ₀, (symValContainsSymTy s τ₀ e.valSym ∨ SymBInnerContainsSymTy s τ₀ e.inner) →
                 SymBindingCoherent sc.env sc.ctx sc.bridge Γ_ext valsB_ext s τ₀) ∧
               (∀ ℓ₀, (e.valSym.containsBorrowShrRes ℓ₀ = true ∨ e.inner.containsLoanShr ℓ₀ = true ∨
                   e.inner.containsBorrowShrRes ℓ₀ = true) → (S.get? (L ℓ₀)).isSome = true) ∧
               (∀ owns₀ L₀ ℓ_p, valResFracSum owns₀ L₀ e.fracMap ℓ_p e.valSym = 0)) ∧
           (∀ owns₀ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r →
             (xs.map fun p =>
               valSymBShrFracSum owns₀ Γ_symB_ext L (L ℓ_r) (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum +
               complSymsShrFracSum sc.env.krate Γ_symB_ext L (L ℓ_r) complSyms' =
             complSymsShrFracSum sc.env.krate Γ_symB_acc L (L ℓ_r) compl_acc) ∧
           (∀ owns₀ ℓ_v,
             (AbsHostedLoanShr Ω' ℓ_v ∨ (∃ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r ∧ ℓ_v ≠ ℓ_r ∧ L ℓ_v = L ℓ_r)) →
             (xs.map fun p =>
               valSymBShrFracSum owns₀ Γ_symB_ext id ℓ_v (.borrowMut p.1 (.mkSym p.2.1 p.2.2))).sum +
               complSymsShrFracSum sc.env.krate Γ_symB_ext id ℓ_v complSyms' =
             complSymsShrFracSum sc.env.krate Γ_symB_acc id ℓ_v compl_acc)⌝ ∗
          ([∗list] p ∈ xs,
            match nestedApp? p.1 with
            | none => AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
                Ω' env_base placePin (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut)
                (llbc_nested p.1)
            | some t_u => iprop(⌜SymTyAppCompat sc.env (.ref .erased p.2.2 .Mut) t_u⌝ ∗
                ownValNoAddrAppOpt sc.env.hκ.toInstCtx γt t_u (llbc_nested p.1))) ∗
          ([∗list] p ∈ xs,
            OwnValLoanFrac sc.env L Γ_ext Γ_symB_ext S γt BorShrFracMap.empty
              (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) (llbc_nested p.1)) ∗
          ComplSymsTokBag sc.env.krate L Γ_symB_ext S γt complSyms')
  | [], _, _, _, _, Γ_acc, Γ_symB_acc, valsB_acc, _, compl_acc, _, _ => by
    iintro _ Hcomp
    imodintro
    iexists Γ_acc, Γ_symB_acc, valsB_acc, (fun _ => .unit), (fun _ => none), compl_acc
    isplitr
    · ipureintro
      exact ⟨(fun _ _ => rfl), (fun _ _ => rfl), rfl, (fun _ _ => rfl), (fun _ h => h),
        (fun _ h => by cases h), (fun _ _ _ => by simp), (fun _ _ _ => by simp)⟩
    · isplitr; { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
      isplitr; { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
      iexact Hcomp
  | p :: xs, htb_all, hnd_sym, hnd_loan, hitems, Γ_acc, Γ_symB_acc, valsB_acc, avoid_acc, compl_acc, hΩ_av, hcomp_disj => by
    rw [List.map_cons, List.nodup_cons] at hnd_sym hnd_loan
    iintro Hlist Hcomp
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hlist with
      ⟨⟨%a_l1, %⟨hval_p, hbr_p⟩, Hpay_p⟩, Hrest⟩
    have htb_p : p.2.2.hasBorrows = true := htb_all p (.head _)
    imod (hitems p (.head _) Γ_acc Γ_symB_acc env_base valsB_acc placePin avoid_acc compl_acc a_l1
        htb_p (hcomp_disj p (.head _)) hval_p hbr_p) $$ Hpay_p Hcomp with
      ⟨%Γ₁, %valsB₁, %v_p, %optApp_p, %compl₁, %e_p,
       %⟨hΓ₁_av, hvals₁_av, hstat₁, hcompl₁_sub, horig_p, hinn_p, hev_p, hcoh_p, hpin_p, hres_p, hsum_p_L, hsum_p_id⟩,
       Hanon_p, Hfrac_p, Hcomp₁⟩
    let Γ_symB₁ := Γ_symB_acc.insert p.2.1 e_p
    let avoid₁ := p.2.1 :: (avoid_acc ++ symsInVal e_p.valSym ++ dagSymsInInner e_p.inner)
    have hΩ_av₁ : ∀ s ∈ (Ω'.withGhostStaticLoans extShrLoans).allSyms, s ∈ avoid₁ :=
      fun s hs => .tail _ (List.mem_append_left _ (List.mem_append_left _ (hΩ_av s hs)))
    have hcomp_disj₁ : ∀ q ∈ xs, q.2.1 ∉ compl₁ :=
      fun q hq hm => hcomp_disj q (.tail _ hq) (hcompl₁_sub _ hm)
    imod (eai_nested_items_loop sc γt L S slotRes U Ω' extShrLoans env_base placePin xs
        (fun q hq => htb_all q (.tail _ hq)) hnd_sym.2 hnd_loan.2
        (fun q hq => hitems q (.tail _ hq)) Γ₁ Γ_symB₁ valsB₁ avoid₁ compl₁ hΩ_av₁ hcomp_disj₁)
        $$ Hrest Hcomp₁ with
      ⟨%Γ_ext, %Γ_symB_ext, %valsB_ext, %llbc_tl, %nestedApp_tl, %complSyms',
       %⟨hΓ_ext_av₁, hvals_ext_av₁, hstat_ext, hΓ_symB_tl, hcompl_ext_sub, hspec_tl, hsum_tl_L, hsum_tl_id⟩,
       Hanon_tl, Hfrac_tl, Hcomp'⟩
    let llbc_nested : LLBC.Loan → LLBCVal := fun ℓ => if ℓ = p.1 then v_p else llbc_tl ℓ
    let nestedApp? : LLBC.Loan → Option TyApp := fun ℓ => if ℓ = p.1 then optApp_p else nestedApp_tl ℓ
    have hllbc_p : llbc_nested p.1 = v_p := by simp [llbc_nested]
    have happ_p : nestedApp? p.1 = optApp_p := by simp [nestedApp?]
    have hllbc_tl : ∀ q ∈ xs, llbc_nested q.1 = llbc_tl q.1 ∧ nestedApp? q.1 = nestedApp_tl q.1 := fun q hq => by
      have hne : q.1 ≠ p.1 := fun heq => hnd_loan.1 (heq ▸ List.mem_map_of_mem hq)
      simp [llbc_nested, nestedApp?, hne]
    have hget_p : Γ_symB_ext.get? p.2.1 = some e_p := by
      have heq := hΓ_symB_tl p.2.1 fun q hq hqeq => hnd_sym.1 (hqeq ▸ List.mem_map_of_mem hq)
      exact heq.trans (SymBValEnv.get?_insert_self Γ_symB_acc p.2.1 e_p)
    have he_val_pres : ∀ s, e_p.valSym.containsSym s = true →
        Γ_ext.get? s = Γ₁.get? s ∧ valsB_ext s = valsB₁ s := fun s hs => by
      have hm : s ∈ avoid₁ :=
        .tail _ (List.mem_append_left _ (List.mem_append_right _ ((mem_symsInVal_iff s e_p.valSym).mpr hs)))
      exact ⟨hΓ_ext_av₁ s hm, hvals_ext_av₁ s hm⟩
    have he_inn_pres : ∀ s, e_p.inner.containsPlainSym s = true →
        Γ_ext.get? s = Γ₁.get? s ∧ valsB_ext s = valsB₁ s := fun s hs => by
      have hm : s ∈ avoid₁ :=
        .tail _ (List.mem_append_right _ (dag_mem_symsInInner_of_containsPlainSym hs))
      exact ⟨hΓ_ext_av₁ s hm, hvals_ext_av₁ s hm⟩
    have hpres_Ω_ext : ∀ s ∈ (Ω'.withGhostStaticLoans extShrLoans).allSyms, valsB_ext s = valsB₁ s :=
      fun s hs => hvals_ext_av₁ s (hΩ_av₁ s hs)
    imodintro
    iexists Γ_ext, Γ_symB_ext, valsB_ext, llbc_nested, nestedApp?, complSyms'
    isplitr
    · ipureintro
      refine ⟨?_, ?_, hstat_ext.trans hstat₁, ?_, fun σ' hσ' => hcompl₁_sub _ (hcompl_ext_sub _ hσ'), ?_, ?_, ?_⟩
      · intro s hs
        exact (hΓ_ext_av₁ s (.tail _ (List.mem_append_left _ (List.mem_append_left _ hs)))).trans (hΓ₁_av s hs)
      · intro s hs
        exact (hvals_ext_av₁ s (.tail _ (List.mem_append_left _ (List.mem_append_left _ hs)))).trans (hvals₁_av s hs)
      · intro σ hne
        have h1 := hΓ_symB_tl σ fun q hq => hne q (.tail _ hq)
        have h2 : Γ_symB₁.get? σ = Γ_symB_acc.get? σ :=
          SymBValEnv.get?_insert_ne Γ_symB_acc (Ne.symm (hne p (.head _))) e_p
        exact h1.trans h2
      · intro q hq
        rcases List.mem_cons.mp hq with hqp | hq_tl
        · subst q
          refine ⟨e_p, a_l1, hget_p, horig_p, ?_, hval_p, ?_, ?_, hpin_p, hres_p⟩
          · exact eai_symBInnerCoherent_vals_congr hpres_Ω_ext hstat_ext e_p.inner e_p.valSym p.2.2
              (fun s hs => (he_inn_pres s hs).2) hinn_p
          · exact eai_evalSymVal_vals_congr hpres_Ω_ext hstat_ext hev_p
              (fun s hs => (he_val_pres s hs).2)
          · intro s τ₀ hst
            rcases hst with hv | hi
            · have hp_s := he_val_pres s (ed_containsSym_of_symValContainsSymTy hv)
              exact eai_symBindingCoherent_congr hp_s.1 hp_s.2 (hcoh_p s τ₀ (Or.inl hv))
            · have hi' := (ed_symBInnerContainsSymTy_iff_containsPlainSymTy.mp hi)
              have hp_s := he_inn_pres s (SymBInnerSnap.containsPlainSym_of_ContainsPlainSymTy hi')
              exact eai_symBindingCoherent_congr hp_s.1 hp_s.2 (hcoh_p s τ₀ (Or.inr hi))
        · exact hspec_tl q hq_tl
      · intro owns₀ ℓ_r hhost
        simp only [List.map_cons, List.sum_cons]
        have heq_hd :
            valSymBShrFracSum owns₀ Γ_symB_ext L (L ℓ_r) (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) =
              valSymBShrFracSum owns₀ Γ_symB₁ L (L ℓ_r) (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) :=
          eai_valSymBShrFracSum_borrowMut_symB_congr owns₀ L (L ℓ_r) p.1 p.2.1 p.2.2 htb_p
            (hget_p.trans (SymBValEnv.get?_insert_self Γ_symB_acc p.2.1 e_p).symm)
        rw [heq_hd, Rat.add_assoc, hsum_tl_L owns₀ ℓ_r hhost, hsum_p_L owns₀ ℓ_r hhost]
      · intro owns₀ ℓ_v hhost
        simp only [List.map_cons, List.sum_cons]
        have heq_hd :
            valSymBShrFracSum owns₀ Γ_symB_ext id ℓ_v (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) =
              valSymBShrFracSum owns₀ Γ_symB₁ id ℓ_v (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) :=
          eai_valSymBShrFracSum_borrowMut_symB_congr owns₀ id ℓ_v p.1 p.2.1 p.2.2 htb_p
            (hget_p.trans (SymBValEnv.get?_insert_self Γ_symB_acc p.2.1 e_p).symm)
        rw [heq_hd, Rat.add_assoc, hsum_tl_id owns₀ ℓ_v hhost, hsum_p_id owns₀ ℓ_v hhost]
    · isplitl [Hanon_p Hanon_tl]
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Hanon_p]
        · rw [hllbc_p, happ_p]; iexact Hanon_p
        · iapply (BigSepL.bigSepL_mono fun {_} {q} hget => ?_) $$ Hanon_tl
          obtain ⟨h1, h2⟩ := hllbc_tl q (List.mem_of_getElem? hget)
          rw [h1, h2]
      · isplitl [Hfrac_p Hfrac_tl]
        · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [Hfrac_p]
          · rw [hllbc_p]
            have hmk : SymVal.mkSym p.2.1 p.2.2 = .symB p.2.1 p.2.2 := by simp [SymVal.mkSym, htb_p]
            rw [hmk]
            iapply (OwnValLoanFrac_congr_ctx sc.env
              (Γ₁ := Γ₁) (Γ₂ := Γ_ext) (Γ_symB₁ := Γ_symB₁) (Γ_symB₂ := Γ_symB_ext) γt
              (fun _ _ => rfl)
              (fun σ₀ hs => by
                simp only [SymVal.containsSym, beq_iff_eq] at hs; subst hs
                exact (hΓ_ext_av₁ p.2.1 (.head _)).symm)
              (fun σ₀ hs => by
                simp only [SymVal.containsSymB, beq_iff_eq] at hs; subst hs
                exact (SymBValEnv.get?_insert_self Γ_symB_acc p.2.1 e_p).trans hget_p.symm)
              (fun σ₀ e₀ hs hg₀ => by
                simp only [SymVal.containsSymB, beq_iff_eq] at hs; subst hs
                rw [SymBValEnv.get?_insert_self] at hg₀; cases hg₀
                exact ⟨fun _ _ => rfl,
                  fun s' hs' => hs'.elim (fun hv => (he_val_pres s' hv).1.symm)
                    (fun hi => (he_inn_pres s' hi).1.symm),
                  fun _ _ => rfl⟩)
              (fun _ _ => rfl)
              (fun _ _ => rfl)).1
            iexact Hfrac_p
          · iapply (BigSepL.bigSepL_mono fun {_} {q} hget => ?_) $$ Hfrac_tl
            rw [(hllbc_tl q (List.mem_of_getElem? hget)).1]
        · iexact Hcomp'

/-- Inductive multi-item lifter assembling `EndAbsDagNestedOutHook` from per-item
    `EndAbsNestedItemSpec` witnesses whenever `outSyms` has `Nodup` symbols and loans. -/
theorem endAbsDagNestedOutHook_of_items
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState) {outSyms : List (LLBC.Loan × SymId × SymTy)}
    (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare := ∅)
    (hnd_syms : (outSyms.map (·.2.1)).Nodup)
    (hnd_loans : (outSyms.map Prod.fst).Nodup)
    (hitems : ∀ p ∈ outSyms.filter (·.2.2.hasBorrows),
      EndAbsNestedItemSpec sc γt L S slotRes U Ω' extShrLoans p) :
    EndAbsDagNestedOutHook sc γt L S slotRes U Ω' outSyms extShrLoans := by
  intro Γ_base Γ_symB_base env_base valsB_base placePin avoidSyms complSyms hdisj
  let xs := outSyms.filter (·.2.2.hasBorrows)
  have hnd_xs_sym : (xs.map (·.2.1)).Nodup := hnd_syms.sublist (List.filter_sublist.map _)
  have hnd_xs_loan : (xs.map Prod.fst).Nodup := hnd_loans.sublist (List.filter_sublist.map _)
  let avoid₀ := avoidSyms ++ (Ω'.withGhostStaticLoans extShrLoans).allSyms
  iintro Hlist Hcomp
  imod (eai_nested_items_loop sc γt L S slotRes U Ω' extShrLoans env_base placePin xs
      (fun p hp => (List.mem_filter.mp hp).2) hnd_xs_sym hnd_xs_loan hitems
      Γ_base Γ_symB_base valsB_base avoid₀ complSyms
      (fun s hs => List.mem_append_right _ hs) hdisj) $$ Hlist Hcomp with
    ⟨%Γ_ext, %Γ_symB_ext, %valsB_ext, %llbc_nested, %nestedApp?, %complSyms',
     %⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, Ha, Hf, Hc⟩
  imodintro
  iexists Γ_ext, Γ_symB_ext, valsB_ext, llbc_nested, nestedApp?, complSyms'
  isplitr
  · ipureintro
    exact ⟨(fun s hs => h1 s (List.mem_append_left _ hs)),
      (fun s hs => h2 s (List.mem_append_left _ hs)), h3, h4, h5, h6, h7, h8⟩
  · isplitl [Ha]; { iexact Ha }
    isplitl [Hf]; { iexact Hf }
    iexact Hc

/-! ### Concrete Per-Item Provers (`zeroShrEntry`, `unparkComplSym`, `nestedShellModeB`, & `mutRefSlotRes`) -/

/-- Concrete per-item prover for any zero-shared-fraction `SymBValEntry` `e`
    (`valShrFracSum = 0`, `e.inner.shrFracSum = 0`) in either Mode A (`optApp = none`) or
    Mode B (`optApp = some t_u`), preserving `compl_acc` unchanged with exact `0` net fraction delta. -/
theorem endAbsNestedItem_of_zeroShrEntry
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState) (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (p : LLBC.Loan × SymId × SymTy)
    (hstep : ∀ (Γ_acc : SymValTypedEnv T GF Eff pc) (Γ_symB_acc : SymBValEnv)
      (env_base : SymExecEnv sc.ctx) (valsB_acc : SymValEnv sc.ctx)
      (placePin : BackSlotKey → List MrPlace) (avoid_acc : List SymId)
      (a_l1 : sc.ctx.carrier p.2.2),
      p.2.2.hasBorrows = true →
      env_base.vals p.2.1 p.2.2 = some a_l1 →
      SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p.2.2 a_l1 →
      ⊢@{IProp GF} iprop(
      LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan p.1) p.2.2 a_l1 -∗
      |={⊤}=> ∃ (Γ_next : SymValTypedEnv T GF Eff pc) (valsB_next : SymValEnv sc.ctx)
        (v_llbc : LLBCVal) (optApp : Option TyApp) (e : SymBValEntry),
        ⌜(∀ s ∈ avoid_acc, Γ_next.get? s = Γ_acc.get? s) ∧
         (∀ s ∈ avoid_acc, valsB_next s = valsB_acc s) ∧
         valsB_next.stat = valsB_acc.stat ∧
         e.origTy = p.2.2 ∧
         SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans)
           valsB_next e.inner e.valSym p.2.2 ∧
         EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans)
           valsB_next e.valSym p.2.2 a_l1 ∧
         (∀ s τ₀, (symValContainsSymTy s τ₀ e.valSym ∨ SymBInnerContainsSymTy s τ₀ e.inner) →
           SymBindingCoherent sc.env sc.ctx sc.bridge Γ_next valsB_next s τ₀) ∧
         (∀ ℓ₀, (e.valSym.containsBorrowShrRes ℓ₀ = true ∨ e.inner.containsLoanShr ℓ₀ = true ∨
             e.inner.containsBorrowShrRes ℓ₀ = true) → (S.get? (L ℓ₀)).isSome = true) ∧
         (∀ owns₀ L₀ ℓ_p, valResFracSum owns₀ L₀ e.fracMap ℓ_p e.valSym = 0) ∧
         (∀ owns₀ L₀ ℓ_p, valShrFracSum owns₀ L₀ e.fracMap ℓ_p e.valSym = 0 ∧
           e.inner.shrFracSum owns₀ L₀ ℓ_p = 0)⌝ ∗
        (match optApp with
         | none => AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig
             Ω' env_base placePin (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_llbc
         | some t_u => iprop(⌜SymTyAppCompat sc.env (.ref .erased p.2.2 .Mut) t_u⌝ ∗
             ownValNoAddrAppOpt sc.env.hκ.toInstCtx γt t_u v_llbc)) ∗
        OwnValLoanFrac sc.env L Γ_next (Γ_symB_acc.insert p.2.1 e) S γt BorShrFracMap.empty
          (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) (.ref .erased p.2.2 .Mut) v_llbc)) :
    EndAbsNestedItemSpec sc γt L S slotRes U Ω' extShrLoans p := by
  intro Γ_acc Γ_symB_acc env_base valsB_acc placePin avoid_acc compl_acc a_l1 htb hnin hval hbr
  iintro Hpay Hcomp
  imod (hstep Γ_acc Γ_symB_acc env_base valsB_acc placePin avoid_acc a_l1 htb hval hbr) $$ Hpay with
    ⟨%Γ_next, %valsB_next, %v_llbc, %optApp, %e,
     %⟨hΓ_av, hvals_av, hstat, horig, hinn, hev, hcoh, hpin, hres0, hshr0⟩, Hanon, Hfrac⟩
  let Γ_symB_next := Γ_symB_acc.insert p.2.1 e
  have hget_compl : ∀ σ' ∈ compl_acc, Γ_symB_next.get? σ' = Γ_symB_acc.get? σ' :=
    fun σ' hσ' => SymBValEnv.get?_insert_ne Γ_symB_acc (by rintro rfl; exact hnin hσ') e
  have hval_sum0 : ∀ owns₀ L₀ ℓ_p,
      valSymBShrFracSum owns₀ Γ_symB_next L₀ ℓ_p (.borrowMut p.1 (.mkSym p.2.1 p.2.2)) = 0 := by
    intro owns₀ L₀ ℓ_p
    have hmk : SymVal.mkSym p.2.1 p.2.2 = .symB p.2.1 p.2.2 := by simp [SymVal.mkSym, htb]
    rw [hmk, valSymBShrFracSum.eq_def]; dsimp only
    rw [valSymBShrFracSum.eq_def]; dsimp only
    rw [SymBValEnv.get?_insert_self]
    obtain ⟨h1, h2⟩ := hshr0 owns₀ L₀ ℓ_p
    simp [h1, h2]
  imodintro
  iexists Γ_next, valsB_next, v_llbc, optApp, compl_acc, e
  isplitr
  · ipureintro
    refine ⟨hΓ_av, hvals_av, hstat, (fun _ h => h), horig, hinn, hev, hcoh, hpin, hres0, ?_, ?_⟩
    · intro owns₀ ℓ_r _
      rw [hval_sum0, Rat.zero_add]
      exact eai_complSymsShrFracSum_congr L (L ℓ_r) compl_acc hget_compl
    · intro owns₀ ℓ_v _
      rw [hval_sum0, Rat.zero_add]
      exact eai_complSymsShrFracSum_congr id ℓ_v compl_acc hget_compl
  · isplitl [Hanon]; { iexact Hanon }
    isplitl [Hfrac]; { iexact Hfrac }
    iapply (ComplSymsTokBag_congr_env sc.env.krate γt compl_acc
      (fun σ' hσ' => (hget_compl σ' hσ').symm) (fun _ _ _ _ _ _ => ⟨rfl, rfl⟩)).1
    iexact Hcomp

/-- Concrete per-item prover unparking a borrow-bearing `SymBValEntry` `e` (including shared
    borrows `&'r T` with nonzero `.erased` fractions!) from `σ_park ∈ compl_acc`
    (`compl_acc = pre ++ σ_park :: post`, `compl_next = pre ++ post`), retaining
    `LoanMutSlotPayload` in Mode-A Branch 3 `AnonValMutPayloads` and proving exact `0`
    net fraction delta. -/
theorem endAbsNestedItem_of_unparkComplSym
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState) (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (p : LLBC.Loan × SymId × SymTy)
    (huns : isUnsizedTarget sc.env p.2.2 = false)
    (hres_none : sc.env.resolve? p.2.2 = none)
    (hunpark : ∀ (Γ_acc : SymValTypedEnv T GF Eff pc) (Γ_symB_acc : SymBValEnv)
      (valsB_acc : SymValEnv sc.ctx) (compl_acc : List SymId) (a_l1 : sc.ctx.carrier p.2.2),
      ∃ (pre post : List SymId) (σ_park : SymId) (e : SymBValEntry),
        compl_acc = pre ++ σ_park :: post ∧
        Γ_symB_acc.get? σ_park = some e ∧
        e.origTy = p.2.2 ∧
        SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans)
          valsB_acc e.inner e.valSym p.2.2 ∧
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans)
          valsB_acc e.valSym p.2.2 a_l1 ∧
        (∀ s τ₀, (symValContainsSymTy s τ₀ e.valSym ∨ SymBInnerContainsSymTy s τ₀ e.inner) →
          SymBindingCoherent sc.env sc.ctx sc.bridge Γ_acc valsB_acc s τ₀) ∧
        (∀ ℓ₀, (e.valSym.containsBorrowShrRes ℓ₀ = true ∨ e.inner.containsLoanShr ℓ₀ = true ∨
            e.inner.containsBorrowShrRes ℓ₀ = true) → (S.get? (L ℓ₀)).isSome = true) ∧
        (∀ owns₀ L₀ ℓ_p, valResFracSum owns₀ L₀ e.fracMap ℓ_p e.valSym = 0) ∧
        (∀ owns₀ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r →
          valShrFracSum owns₀ L e.fracMap (L ℓ_r) e.valSym + e.inner.shrFracSum owns₀ L (L ℓ_r) =
            typedValShrFracSum sc.env.krate L [.erased] e.fracMap (L ℓ_r) e.valSym e.origTy +
              symBInnerFracSum sc.env.krate L [.erased] (L ℓ_r) e) ∧
        (∀ owns₀ ℓ_v,
          (AbsHostedLoanShr Ω' ℓ_v ∨ (∃ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r ∧ ℓ_v ≠ ℓ_r ∧ L ℓ_v = L ℓ_r)) →
          valShrFracSum owns₀ id e.fracMap ℓ_v e.valSym + e.inner.shrFracSum owns₀ id ℓ_v =
            typedValShrFracSum sc.env.krate id [.erased] e.fracMap ℓ_v e.valSym e.origTy +
              symBInnerFracSum sc.env.krate id [.erased] ℓ_v e) ∧
        (ComplSymTokEntry sc.env.krate L Γ_symB_acc S γt σ_park ⊢@{IProp GF}
          |={⊤}=> ∃ v_in : LLBCVal,
            OwnValLoanFrac sc.env L Γ_acc (Γ_symB_acc.insert p.2.1 e) S γt e.fracMap e.valSym p.2.2 v_in ∗
            OwnSymBInner sc.env L Γ_acc (Γ_symB_acc.insert p.2.1 e) S γt e.inner e.valSym e.origTy)) :
    EndAbsNestedItemSpec sc γt L S slotRes U Ω' extShrLoans p := by
  intro Γ_acc Γ_symB_acc env_base valsB_acc placePin avoid_acc compl_acc a_l1 htb hnin hval hbr
  obtain ⟨pre, post, σ_park, e, hsplit, hg_park, horig, hinn, hev, hcoh, hpin, hres0, hsumL, hsumId, htok⟩ :=
    hunpark Γ_acc Γ_symB_acc valsB_acc compl_acc a_l1
  let Γ_symB_next := Γ_symB_acc.insert p.2.1 e
  let compl_next := pre ++ post
  have hcompl_sub : ∀ σ' ∈ compl_next, σ' ∈ compl_acc := fun σ' hσ' => by
    rw [hsplit]
    rcases List.mem_append.mp hσ' with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (.tail _ h2)
  have hget_next : ∀ σ' ∈ compl_next, Γ_symB_next.get? σ' = Γ_symB_acc.get? σ' :=
    fun σ' hσ' => SymBValEnv.get?_insert_ne Γ_symB_acc (by rintro rfl; exact hnin (hcompl_sub _ hσ')) e
  iintro Hpay Hcomp
  rw [hsplit]
  icases (ComplSymsTokBag_append sc.env.krate L Γ_symB_acc S γt pre (σ_park :: post)).1 $$ Hcomp with
    ⟨Hpre, Hcons⟩
  icases (ComplSymsTokBag_cons sc.env.krate L Γ_symB_acc S γt σ_park post).1 $$ Hcons with
    ⟨Hpark, Hpost⟩
  imod htok $$ Hpark with ⟨%v_in, Hval_in, Hinn_in⟩
  ihave Hcomp_acc := (ComplSymsTokBag_append sc.env.krate L Γ_symB_acc S γt pre post).2 $$ [Hpre Hpost]
  · iframe Hpre Hpost
  ihave Hanon := anonValMutPayloads_borrowMut_symB_retainPayload sc L γt slotRes U Ω' env_base placePin
    p.1 p.2.1 p.2.2 a_l1 v_in htb huns hres_none hval hbr $$ Hpay
  have hmk : SymVal.mkSym p.2.1 p.2.2 = .symB p.2.1 p.2.2 := by simp [SymVal.mkSym, htb]
  imodintro
  iexists Γ_acc, valsB_acc, (.borrowMut (L p.1) v_in), (none : Option TyApp), compl_next, e
  isplitr
  · ipureintro
    refine ⟨(fun _ _ => rfl), (fun _ _ => rfl), rfl,
      (fun σ' hσ' => hsplit ▸ hcompl_sub σ' hσ'), horig, hinn, hev, hcoh, hpin, hres0, ?_, ?_⟩
    · intro owns₀ ℓ_r hhost
      rw [hmk, valSymBShrFracSum.eq_def]; dsimp only
      rw [valSymBShrFracSum.eq_def]; dsimp only
      rw [SymBValEnv.get?_insert_self]; dsimp only
      rw [hsumL owns₀ ℓ_r hhost]
      rw [eai_complSymsShrFracSum_congr L (L ℓ_r) compl_next hget_next]
      unfold complSymsShrFracSum
      simp [compl_next, hg_park, List.map_append, List.sum_append, Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
    · intro owns₀ ℓ_v hhost
      rw [hmk, valSymBShrFracSum.eq_def]; dsimp only
      rw [valSymBShrFracSum.eq_def]; dsimp only
      rw [SymBValEnv.get?_insert_self]; dsimp only
      rw [hsumId owns₀ ℓ_v hhost]
      rw [eai_complSymsShrFracSum_congr id ℓ_v compl_next hget_next]
      unfold complSymsShrFracSum
      simp [compl_next, hg_park, List.map_append, List.sum_append, Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
  · isplitl [Hanon]; { dsimp only; iexact Hanon }
    isplitl [Hval_in Hinn_in]
    · rw [hmk]
      iapply (OwnValLoanFrac_borrowMut_sized_iff sc.env L Γ_acc Γ_symB_next S γt
        BorShrFracMap.empty p.1 (.symB p.2.1 p.2.2) .erased p.2.2 (.borrowMut (L p.1) v_in) huns).mpr
      iexists v_in
      isplitr; · ipureintro; rfl
      iapply (OwnValLoanFrac_symB_iff sc.env L Γ_acc Γ_symB_next S γt
        BorShrFracMap.empty.atInner p.2.1 p.2.2 p.2.2 v_in).mpr
      iexists e
      isplitr; · ipureintro; exact SymBValEnv.get?_insert_self Γ_symB_acc p.2.1 e
      isplitl [Hval_in]
      · iapply (OwnValLoanFrac_to_core_false sc.env L Γ_acc Γ_symB_next S γt e.fracMap e.valSym p.2.2 v_in e.noSymB)
        dsimp only [Γ_symB_next]; iexact Hval_in
      dsimp only [Γ_symB_next]; iexact Hinn_in
    · iapply (ComplSymsTokBag_congr_env sc.env.krate γt compl_next
        (fun σ' hσ' => (hget_next σ' hσ').symm) (fun _ _ _ _ _ _ => ⟨rfl, rfl⟩)).1
      iexact Hcomp_acc

/-! ### Flagship `CharonSlotResWit` Decomposition Prover for Nested `&'r mut U` -/

private theorem eai_ownNestedMutTargetValCore_mutRef_eq
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (ticket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (γt : LLBCThreadId) (ℓ_out : LLBC.Loan) (fuel' : Nat)
    {ρ_in : RegionVar} {innerU : SymTy} {H_U : HiTyRel T GF Eff pc}
    (hρ : ρ_in ≠ .erased) (hnb : innerU.hasBorrows = false)
    (hres_U : sc.env.resolve? innerU = some H_U)
    (a_l1 : sc.ctx.carrier (.ref ρ_in innerU .Mut))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (nextIdx : RegionVar → Nat) :
    ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool ticket γt ℓ_out
      (fuel' + 1) (.ref ρ_in innerU .Mut) a_l1 mv ty_mr nextIdx =
    let a_u : sc.ctx.carrier innerU := cast (sc.ctx.carrier_ref ρ_in innerU .Mut) a_l1
    iprop(∃ (p_inner : MrPlace) (v_inner : LLBCVal) (a_hi : H_U.HiTy),
      ⌜mv = .Ptr p_inner.ptr ∧
        ty_mr = .Ptr (.Ref .Mutable H_U.semInterp.resolvedTy.pointee) ∧
        p_inner.aligned = true ∧ sc.bridge.rel innerU H_U hres_U a_u a_hi⌝ ∗
      H_U.ownHiPlace γt p_inner a_hi v_inner ∗
      PlaceInboundsFor H_U p_inner ∗
      ticket ρ_in ℓ_out (nextIdx ρ_in) p_inner) := by
  rw [ownNestedMutTargetValCore.eq_def]; dsimp only
  have htb : (SymTy.ref ρ_in innerU .Mut).hasBorrows = true := by simp [SymTy.hasBorrows]
  simp only [htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hρ, hnb, Bool.not_false]
  split
  · rename_i H' h'
    have hEq : H' = H_U := Option.some.inj (h'.symm.trans hres_U)
    subst hEq; rfl
  · rename_i h'; rw [hres_U] at h'; cases h'

private theorem eai_evalSymVal_empty_mutRef_inv
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {Γ' : SymValTypedEnv T GF Eff pc} {vals_symB' : SymValEnv sc.ctx}
    {extShr : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {ρ_in : RegionVar} {innerU : SymTy} {v : SymVal}
    {a_l1 : sc.ctx.carrier (.ref ρ_in innerU .Mut)}
    (hns : v.hasNoSymB = true) (hnl : v.hasLoans = false)
    (hcoh : ∀ s τ₀, symValContainsSymTy s τ₀ v →
      OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' s τ₀)
    (hev : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
      (SymState.empty.withGhostStaticLoans extShr) vals_symB' v (.ref ρ_in innerU .Mut) a_l1) :
    ∃ (ℓ_in : LLBC.Loan) (w_in : SymVal),
      v = .borrowMut ℓ_in w_in ∧
      w_in.hasNoSymB = true ∧
      w_in.hasLoans = false ∧
      (∀ s τ₀, symValContainsSymTy s τ₀ w_in →
        OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' s τ₀) ∧
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        (SymState.empty.withGhostStaticLoans extShr) vals_symB' w_in innerU
        (cast (sc.ctx.carrier_ref ρ_in innerU .Mut) a_l1) := by
  cases hev with
  | @sym s' τ' _ _ _ heqTy _ =>
    exfalso
    have hτ' : ∃ ρ' inner' rk', τ' = .ref ρ' inner' rk' := by
      have heq := (eqUpToErasedRegions_iff τ' (.ref ρ_in innerU .Mut)).mp heqTy
      unfold EqUpToRegions SymTy.eraseAllRegions at heq
      cases τ' <;> simp [SymTy.substRegion] at heq
      exact ⟨_, _, _, rfl⟩
    rcases hτ' with ⟨ρ', inner', rk', rfl⟩
    rcases hcoh s' (.ref ρ' inner' rk') .sym with ⟨H, hres, _⟩ | ⟨_, _, _, _, _, _, _, hEq, _⟩
    · simp [HiTypeEnv.resolve?] at hres
    · cases hEq
  | symB _ _ _ => simp [SymVal.hasNoSymB] at hns
  | @borrowMut ℓ_in _ w_in _ a_in hinner =>
    refine ⟨ℓ_in, w_in, rfl,
      by simpa [SymVal.hasNoSymB] using hns,
      by simpa [SymVal.hasLoans] using hnl,
      fun s τ₀ hs => hcoh s τ₀ (.borrowMut hs), ?_⟩
    simpa using hinner
  | borrowRes hfind ht _ _ =>
    exfalso
    have hf0 := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff SymState.empty extShr _ ht).mp hfind
    simp [findLoanShr?, SymState.empty, SymState.getStaticLoan?, cntExtTreeMap_empty_toList] at hf0
  | loanShr _ => simp [SymVal.hasLoans] at hnl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eai_hasNoSymB_list_mem {fs : List SymVal}
    (h : (!(fs.attach.any fun ⟨f, _⟩ => !f.hasNoSymB)) = true) :
    ∀ f ∈ fs, f.hasNoSymB = true := by
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_attach, Bool.not_eq_false,
    true_implies] at h
  exact fun f hf => h ⟨f, hf⟩

private theorem eai_ownValShrOnlyCore_allowSymB_irrel
    (env : HiTypeEnv T GF Eff pc) (L' : LLBC.Loan → LLBC.Loan)
    (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      v.hasNoSymB = true →
      ownValShrOnlyCore env L' Γ_symB' S' γt false F v τ =
        ownValShrOnlyCore env L' Γ_symB' S' γt true F v τ := by
  have hlist : ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy),
      (∀ f ∈ fs, ∀ F' τ', ownValShrOnlyCore env L' Γ_symB' S' γt false F' f τ' =
        ownValShrOnlyCore env L' Γ_symB' S' γt true F' f τ') →
      ownValShrOnlyListCore env L' Γ_symB' S' γt false F k fs τs =
        ownValShrOnlyListCore env L' Γ_symB' S' γt true F k fs τs := by
    intro F k fs; induction fs generalizing k with
    | nil => intro τs _; cases τs <;> rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
    | cons f fs ih =>
      intro τs h; cases τs with
      | nil => rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]
      | cons t ts =>
        rw [ownValShrOnlyListCore.eq_def, ownValShrOnlyListCore.eq_def]; dsimp only
        rw [h f (.head _) (F.atIdx k) t, ih (k + 1) ts fun z hz => h z (.tail _ hz)]
  intro F v τ hns
  induction v using SymVal.ind generalizing F τ with
  | symB _ _ => simp [SymVal.hasNoSymB] at hns
  | loanShr ℓ snap ih =>
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    have ih' := ih F.atInner τ (by simpa [SymVal.hasNoSymB] using hns)
    cases S'.get? (L' ℓ) with
    | none => exact ih'
    | some e => dsimp only; split; { rfl }; exact ih'
  | box inner ih =>
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | box innerTy => exact ih F.atInner innerTy (by simpa [SymVal.hasNoSymB] using hns)
    | _ => rfl
  | borrowMut _ inner ih =>
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | ref _ innerTy rk => cases rk with
      | Shared => rfl
      | Mut => exact ih F.atInner innerTy (by simpa [SymVal.hasNoSymB] using hns)
    | _ => rfl
  | tuple fs ih =>
    have hfs : ∀ f ∈ fs, f.hasNoSymB = true :=
      eai_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hns)
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | tuple τs => exact hlist F 0 fs τs fun f hf F' τ' => ih f hf F' τ' (hfs f hf)
    | adt id rs ts cs trs =>
      dsimp only
      cases structFieldSymTys? env.krate id rs ts cs trs with
      | none => rfl
      | some fTys => exact hlist F 0 fs fTys fun f hf F' τ' => ih f hf F' τ' (hfs f hf)
    | _ => rfl
  | variant tyId vid disc fs ih =>
    have hfs : ∀ f ∈ fs, f.hasNoSymB = true :=
      eai_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hns)
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | adt tyId' rs ts cs trs =>
      dsimp only
      split
      · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
        | none => rfl
        | some vTys => exact hlist F 0 fs vTys fun f hf F' τ' => ih f hf F' τ' (hfs f hf)
      · rfl
    | _ => rfl
  | array _ es ih =>
    have hes : ∀ f ∈ es, f.hasNoSymB = true :=
      eai_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hns)
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | array elemTy' _ => exact hlist F 0 es _ fun f hf F' τ' => ih f hf F' τ' (hes f hf)
    | _ => rfl
  | slice _ es ih =>
    have hes : ∀ f ∈ es, f.hasNoSymB = true :=
      eai_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hns)
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases ovsStripPatternsCore τ with
    | slice elemTy' | array elemTy' _ => exact hlist F 0 es _ fun f hf F' τ' => ih f hf F' τ' (hes f hf)
    | _ => rfl
  | _ => rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]

private theorem eai_ownValShrOnlyCore_false_pattern
    (env : HiTypeEnv T GF Eff pc) (L' : LLBC.Loan → LLBC.Loan)
    (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (base : SymTy) (pat : _),
      v.hasNoSymB = true →
      ownValShrOnlyCore env L' Γ_symB' S' γt false F v (.pattern base pat) =
        ownValShrOnlyCore env L' Γ_symB' S' γt false F v base := by
  intro F v base pat hns
  induction v using SymVal.ind generalizing F with
  | symB _ _ => simp [SymVal.hasNoSymB] at hns
  | loanShr ℓ snap ih =>
    rw [ownValShrOnlyCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    have ih' := ih F.atInner (by simpa [SymVal.hasNoSymB] using hns)
    cases S'.get? (L' ℓ) with
    | none => exact ih'
    | some e => dsimp only; cases e.ownsSnap; { exact ih' }; rfl
  | _ =>
    (conv => lhs; rw [ownValShrOnlyCore.eq_def]; dsimp only)
    (try (conv => rhs; rw [ownValShrOnlyCore.eq_def]; dsimp only))
    try simp only [ovsStripPatternsCore]

private theorem eai_ownValLoanFracCore_false_to_shrOnlyCore
    (env : HiTypeEnv T GF Eff pc) (L' : LLBC.Loan → LLBC.Loan)
    (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv)
    (S' : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
      v.hasNoSymB = true →
      ownValLoanFracCore env L' Γ' Γ_symB' S' γt false F v τ v_llbc ⊢@{IProp GF}
        ownValShrOnlyCore env L' Γ_symB' S' γt false F v τ := by
  have hlist : ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
      (∀ f ∈ fs, ∀ F' t u,
        ownValLoanFracCore env L' Γ' Γ_symB' S' γt false F' f t u ⊢@{IProp GF}
          ownValShrOnlyCore env L' Γ_symB' S' γt false F' f t) →
      ownValLoanFracListCore env L' Γ' Γ_symB' S' γt false F k fs τs vs ⊢@{IProp GF}
        ownValShrOnlyListCore env L' Γ_symB' S' γt false F k fs τs := by
    intro F k fs; induction fs generalizing k with
    | nil =>
      intro τs vs _
      cases τs <;> cases vs
      · rw [ownValLoanFracListCore.eq_def, ownValShrOnlyListCore.eq_def]
      all_goals (rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf)
    | cons f fs ih =>
      intro τs vs h
      cases τs with
      | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
      | cons t ts =>
        cases vs with
        | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
        | cons v vs =>
          rw [ownValLoanFracListCore.eq_def, ownValShrOnlyListCore.eq_def]
          exact BI.sep_mono (h f (.head _) (F.atIdx k) t v)
            (ih (k + 1) ts vs fun z hz => h z (.tail _ hz))
  intro F v τ v_llbc hns
  induction v using SymVal.ind generalizing F τ v_llbc with
  | symB _ _ => simp [SymVal.hasNoSymB] at hns
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | ignored _ | sym _ _ | borrowFake _ =>
    rw [ownValShrOnlyCore.eq_def]; iintro _; itrivial
  | loanShr ℓ snap ih =>
    have hns' : snap.hasNoSymB = true := by simpa [SymVal.hasNoSymB] using hns
    rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only
    cases S'.get? (L' ℓ) with
    | none => iintro ⟨%u, _, H⟩; iapply (ih F.atInner τ u hns'); iexact H
    | some e =>
      dsimp only; cases e.ownsSnap
      · simp only [Bool.false_eq_true, ↓reduceIte]; iintro ⟨_, H⟩
        iapply (ih F.atInner τ e.valLlbc hns'); iexact H
      · simp only [↓reduceIte]; iintro _; itrivial
  | borrowShr ℓ tb =>
    induction τ generalizing v_llbc with
    | pattern base pat ihp =>
      rw [ownValLoanFracCore.eq_def, eai_ownValShrOnlyCore_false_pattern env L' Γ_symB' S' γt F _ base pat hns]
      exact ihp v_llbc
    | ref _ innerTy kd =>
      cases kd with
      | Mut => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      | Shared =>
        rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
        cases S'.get? (L' ℓ) with
        | none => iintro %hf; exact False.elim hf
        | some e =>
          dsimp only; by_cases huns : isUnsizedTarget env innerTy
          · simp only [huns, ↓reduceIte]; iintro ⟨%_, %q, %⟨_, hF⟩, _, Htok⟩; rw [hF]; iexact Htok
          · simp only [huns, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%q, %⟨_, hF⟩, Htok⟩; rw [hF]; iexact Htok
    | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | borrowRes ℓ tb =>
    induction τ generalizing v_llbc with
    | pattern base pat ihp =>
      rw [ownValLoanFracCore.eq_def, eai_ownValShrOnlyCore_false_pattern env L' Γ_symB' S' γt F _ base pat hns]
      exact ihp v_llbc
    | ref _ innerTy kd =>
      cases kd with
      | Shared => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      | Mut =>
        rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
        cases S'.get? (L' ℓ) with
        | none => iintro %hf; exact False.elim hf
        | some e =>
          dsimp only; by_cases huns : isUnsizedTarget env innerTy
          · simp only [huns, ↓reduceIte]; iintro ⟨%_, %q, %⟨_, hF⟩, _, Htok⟩; rw [hF]; iexact Htok
          · simp only [huns, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%q, %⟨_, hF⟩, Htok⟩; rw [hF]; iexact Htok
    | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | box inner ih =>
    have hns' : inner.hasNoSymB = true := by simpa [SymVal.hasNoSymB] using hns
    induction τ generalizing v_llbc with
    | pattern base pat ihp =>
      rw [ownValLoanFracCore.eq_def, eai_ownValShrOnlyCore_false_pattern env L' Γ_symB' S' γt F _ base pat hns]
      exact ihp v_llbc
    | box innerTy =>
      rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
      cases v_llbc with
      | box _ iv => exact ih F.atInner innerTy iv hns'
      | _ => iintro %hf; exact False.elim hf
    | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | borrowMut ℓ inner ih =>
    have hns' : inner.hasNoSymB = true := by simpa [SymVal.hasNoSymB] using hns
    induction τ generalizing v_llbc with
    | pattern base pat ihp =>
      rw [ownValLoanFracCore.eq_def, eai_ownValShrOnlyCore_false_pattern env L' Γ_symB' S' γt F _ base pat hns]
      exact ihp v_llbc
    | ref _ innerTy kd =>
      cases kd with
      | Shared => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      | Mut =>
        rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
        split
        · cases env.resolveSem? innerTy with
          | none => iintro %hf; exact False.elim hf
          | some _ =>
            dsimp only; iintro ⟨%_, %_, %v_in, _, _, _, _, Hrec⟩
            iapply (ih F.atInner innerTy v_in hns'); iexact Hrec
        · cases v_llbc with
          | borrowMut _ v_in =>
            dsimp only; iintro ⟨_, Hrec⟩; iapply (ih F.atInner innerTy v_in hns'); iexact Hrec
          | borrowRes _ =>
            dsimp only; simp only [Bool.not_false, ↓reduceDIte]
            cases env.resolveSem? innerTy with
            | none => iintro %hf; exact False.elim hf
            | some _ =>
              iintro ⟨%_, %v_in, _, _, _, Hrec⟩
              iapply (ih F.atInner innerTy v_in hns'); iexact Hrec
          | _ => iintro %hf; exact False.elim hf
    | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | tuple fs ih =>
    have hfs : ∀ f ∈ fs, f.hasNoSymB = true :=
      eai_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hns)
    induction τ generalizing v_llbc with
    | pattern base pat ihp =>
      rw [ownValLoanFracCore.eq_def, eai_ownValShrOnlyCore_false_pattern env L' Γ_symB' S' γt F _ base pat hns]
      exact ihp v_llbc
    | tuple τs =>
      rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
      cases v_llbc with
      | tuple vs =>
        dsimp only; split
        · exact hlist F 0 fs τs vs fun f hf F' t u => ih f hf F' t u (hfs f hf)
        · iintro %hf; exact False.elim hf
      | _ => iintro %hf; exact False.elim hf
    | adt id rs ts cs trs =>
      rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
      cases v_llbc with
      | tuple vs =>
        dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs with
        | none => iintro %hf; exact False.elim hf
        | some fTys =>
          dsimp only; split
          · exact hlist F 0 fs fTys vs fun f hf F' t u => ih f hf F' t u (hfs f hf)
          · iintro %hf; exact False.elim hf
      | _ => iintro %hf; exact False.elim hf
    | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | variant tyId vid disc fs ih =>
    have hfs : ∀ f ∈ fs, f.hasNoSymB = true :=
      eai_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hns)
    induction τ generalizing v_llbc with
    | pattern base pat ihp =>
      rw [ownValLoanFracCore.eq_def, eai_ownValShrOnlyCore_false_pattern env L' Γ_symB' S' γt F _ base pat hns]
      exact ihp v_llbc
    | adt tyId' rs ts cs trs =>
      rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
      cases v_llbc with
      | variant d' vs =>
        dsimp only; by_cases h1 : (tyId == tyId') = true
        · by_cases h2 : (disc == d') = true
          · simp only [h1, h2, Bool.and_self, ↓reduceIte]
            cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
            | none => iintro %hf; exact False.elim hf
            | some vTys =>
              dsimp only; split
              · exact hlist F 0 fs vTys vs fun f hf F' t u => ih f hf F' t u (hfs f hf)
              · iintro %hf; exact False.elim hf
          · simp only [h1, Bool.eq_false_iff.mpr h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            iintro %hf; exact False.elim hf
        · simp only [Bool.eq_false_iff.mpr h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          iintro %hf; exact False.elim hf
      | _ => iintro %hf; exact False.elim hf
    | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | array _ es ih =>
    have hes : ∀ f ∈ es, f.hasNoSymB = true :=
      eai_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hns)
    induction τ generalizing v_llbc with
    | pattern base pat ihp =>
      rw [ownValLoanFracCore.eq_def, eai_ownValShrOnlyCore_false_pattern env L' Γ_symB' S' γt F _ base pat hns]
      exact ihp v_llbc
    | array elemTy' _ =>
      rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
      cases v_llbc with
      | array vs =>
        dsimp only; split
        · exact hlist F 0 es _ vs fun f hf F' t u => ih f hf F' t u (hes f hf)
        · iintro %hf; exact False.elim hf
      | _ => iintro %hf; exact False.elim hf
    | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | slice _ es ih =>
    have hes : ∀ f ∈ es, f.hasNoSymB = true :=
      eai_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hns)
    induction τ generalizing v_llbc with
    | pattern base pat ihp =>
      rw [ownValLoanFracCore.eq_def, eai_ownValShrOnlyCore_false_pattern env L' Γ_symB' S' γt F _ base pat hns]
      exact ihp v_llbc
    | slice elemTy' =>
      rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
      cases v_llbc with
      | slice vs =>
        dsimp only; split
        · exact hlist F 0 es _ vs fun f hf F' t u => ih f hf F' t u (hes f hf)
        · iintro %hf; exact False.elim hf
      | _ => iintro %hf; exact False.elim hf
    | array elemTy' _ =>
      rw [ownValLoanFracCore.eq_def, ownValShrOnlyCore.eq_def]; dsimp only [ovsStripPatternsCore]
      cases v_llbc with
      | array vs =>
        dsimp only; split
        · exact hlist F 0 es _ vs fun f hf F' t u => ih f hf F' t u (hes f hf)
        · iintro %hf; exact False.elim hf
      | _ => iintro %hf; exact False.elim hf
    | _ => rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf

private theorem eai_ownSymBInner_to_shrOnlyCore
    (env : HiTypeEnv T GF Eff pc) (L' : LLBC.Loan → LLBC.Loan)
    (Γ' : SymValTypedEnv T GF Eff pc) (Γ_symB' : SymBValEnv)
    (S' : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      OwnSymBInner env L' Γ' Γ_symB' S' γt snap v_sym τ ⊢@{IProp GF}
        ownSymBInnerShrOnlyCore env L' Γ_symB' S' γt snap v_sym τ := by
  have hlist : ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
      (∀ s ∈ ss, ∀ w t,
        OwnSymBInner env L' Γ' Γ_symB' S' γt s w t ⊢@{IProp GF}
          ownSymBInnerShrOnlyCore env L' Γ_symB' S' γt s w t) →
      ss.length = fs.length → fs.length = τs.length →
      OwnSymBInnerList env L' Γ' Γ_symB' S' γt ss fs τs ⊢@{IProp GF}
        ownSymBInnerShrOnlyListCore env L' Γ_symB' S' γt ss fs τs := by
    intro ss; induction ss with
    | nil =>
      intro fs τs _ h1 h2; cases fs <;> cases τs <;> try simp at h1 h2
      rw [ownSymBInnerShrOnlyListCore.eq_def]
      exact (OwnSymBInnerList_nil_iff env L' Γ' Γ_symB' S' γt).1
    | cons s ss ih =>
      intro fs τs hrec h1 h2
      cases fs with
      | nil => simp at h1
      | cons f fs =>
        cases τs with
        | nil => simp at h2
        | cons t ts =>
          simp only [List.length_cons, Nat.succ.injEq] at h1 h2
          rw [ownSymBInnerShrOnlyListCore.eq_def]
          refine (OwnSymBInnerList_cons_iff env L' Γ' Γ_symB' S' γt s ss f fs t ts).1.trans ?_
          exact BI.sep_mono (hrec s (.head _) f t)
            (ih fs ts (fun z hz => hrec z (.tail _ hz)) h1 h2)
  have hstrip : ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      OwnSymBInner env L' Γ' Γ_symB' S' γt snap v_sym τ ⊢@{IProp GF}
        OwnSymBInner env L' Γ' Γ_symB' S' γt snap v_sym (ovsStripPatternsCore τ) := by
    intro snap v_sym τ
    induction τ with
    | pattern base pat ih =>
      exact (OwnSymBInner_pattern_iff env L' Γ' Γ_symB' S' γt snap v_sym base pat).1.trans ih
    | _ => exact .rfl
  intro snap; induction snap using SymBInnerSnap.ind with
  | none => intro _ _; rw [ownSymBInnerShrOnlyCore.eq_def]; iintro _; itrivial
  | shr v_in F_in sub hns hnl hcm ih =>
    intro v_sym τ
    rw [ownSymBInnerShrOnlyCore.eq_def]; dsimp only
    cases hst : ovsStripPatternsCore τ with
    | ref ρ innerTy rk => cases rk with
      | Mut => iintro _; itrivial
      | Shared =>
        refine (OwnSymBInner_shr_of_strip_iff env L' Γ' Γ_symB' S' γt v_in F_in sub hns hnl hcm v_sym hst).1.trans ?_
        iintro ⟨%u_in, H1, H2⟩
        isplitl [H1]
        · iapply (eai_ownValLoanFracCore_false_to_shrOnlyCore env L' Γ' Γ_symB' S' γt F_in v_in innerTy u_in hns)
          iexact H1
        · iapply ih; iexact H2
    | _ => iintro _; itrivial
  | fields ss ih =>
    intro v_sym τ
    refine (hstrip (.fields ss) v_sym τ).trans ?_
    rw [ownSymBInnerShrOnlyCore.eq_def]; dsimp only
    cases v_sym with
    | box inner =>
      cases ovsStripPatternsCore τ with
      | box innerTy =>
        dsimp only; cases ss with
        | nil => iintro _; itrivial
        | cons s r => cases r with
          | nil =>
            exact (OwnSymBInner_fields_box_iff env L' Γ' Γ_symB' S' γt s inner innerTy).1.trans
              (ih s (.head _) inner innerTy)
          | cons _ _ => iintro _; itrivial
      | _ => iintro _; itrivial
    | borrowMut ℓ_i inner =>
      cases ovsStripPatternsCore τ with
      | ref ρ innerTy rk => cases rk with
        | Shared => iintro _; itrivial
        | Mut =>
          dsimp only; cases ss with
          | nil => iintro _; itrivial
          | cons s r => cases r with
            | nil =>
              exact (OwnSymBInner_fields_borrowMut_iff env L' Γ' Γ_symB' S' γt s ℓ_i inner ρ innerTy).1.trans
                (ih s (.head _) inner innerTy)
            | cons _ _ => iintro _; itrivial
      | _ => iintro _; itrivial
    | tuple fs =>
      cases ovsStripPatternsCore τ with
      | tuple τs =>
        dsimp only
        by_cases hlen : (ss.length == fs.length && fs.length == τs.length) = true
        · simp only [hlen, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at hlen
          refine (OwnSymBInner_fields_tuple_iff env L' Γ' Γ_symB' S' γt ss fs τs).1.trans ?_
          iintro ⟨_, Hl⟩; iapply (hlist ss fs τs ih hlen.1 hlen.2); iexact Hl
        · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte]; iintro _; itrivial
      | adt id' rs ts cs trs =>
        dsimp only
        cases hstr : structFieldSymTys? env.krate id' rs ts cs trs with
        | none => iintro _; itrivial
        | some fTys =>
          dsimp only
          by_cases hlen : (ss.length == fs.length && fs.length == fTys.length) = true
          · simp only [hlen, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at hlen
            refine (OwnSymBInner_fields_struct_iff env L' Γ' Γ_symB' S' γt ss fs id' rs ts cs trs hstr).1.trans ?_
            iintro ⟨_, Hl⟩; iapply (hlist ss fs fTys ih hlen.1 hlen.2); iexact Hl
          · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte]; iintro _; itrivial
      | _ => iintro _; itrivial
    | variant tyId vid disc fs =>
      cases ovsStripPatternsCore τ with
      | adt tyId' rs ts cs trs =>
        dsimp only
        by_cases hid : (tyId == tyId') = true
        · simp only [hid, ↓reduceIte]; have rfl_id := beq_iff_eq.mp hid; subst rfl_id
          cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
          | none => iintro _; itrivial
          | some vTys =>
            dsimp only
            by_cases hlen : (ss.length == fs.length && fs.length == vTys.length) = true
            · simp only [hlen, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at hlen
              refine (OwnSymBInner_fields_variant_iff env L' Γ' Γ_symB' S' γt ss tyId vid disc fs rs ts cs trs hen).1.trans ?_
              iintro ⟨_, Hl⟩; iapply (hlist ss fs vTys ih hlen.1 hlen.2); iexact Hl
            · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte]; iintro _; itrivial
        · simp only [Bool.eq_false_iff.mpr hid, Bool.false_eq_true, ↓reduceIte]; iintro _; itrivial
      | _ => iintro _; itrivial
    | array el es =>
      cases ovsStripPatternsCore τ with
      | array elemTy' len =>
        dsimp only
        by_cases hlen : (ss.length == es.length) = true
        · simp only [hlen, ↓reduceIte]; have h1 := beq_iff_eq.mp hlen
          refine (OwnSymBInner_fields_array_iff env L' Γ' Γ_symB' S' γt ss el elemTy' es len).1.trans ?_
          iintro ⟨_, Hl⟩; iapply (hlist ss es _ ih h1 (List.length_replicate.symm)); iexact Hl
        · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte]; iintro _; itrivial
      | _ => iintro _; itrivial
    | slice el es =>
      cases ovsStripPatternsCore τ with
      | slice elemTy' =>
        dsimp only
        by_cases hlen : (ss.length == es.length) = true
        · simp only [hlen, ↓reduceIte]; have h1 := beq_iff_eq.mp hlen
          refine (OwnSymBInner_fields_slice_iff env L' Γ' Γ_symB' S' γt ss el elemTy' es).1.trans ?_
          iintro ⟨_, Hl⟩; iapply (hlist ss es _ ih h1 (List.length_replicate.symm)); iexact Hl
        · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte]; iintro _; itrivial
      | array elemTy' len =>
        dsimp only
        by_cases hlen : (ss.length == es.length) = true
        · simp only [hlen, ↓reduceIte]; have h1 := beq_iff_eq.mp hlen
          refine (OwnSymBInner_fields_slice_at_array_iff env L' Γ' Γ_symB' S' γt ss el elemTy' es len).1.trans ?_
          iintro ⟨_, Hl⟩; iapply (hlist ss es _ ih h1 (List.length_replicate.symm)); iexact Hl
        · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte]; iintro _; itrivial
      | _ => iintro _; itrivial
    | _ => iintro _; itrivial

/-- Flagship Mode-B `.nestedShell` per-item prover (`[P1-B111-2]`, `[P2-B111-2]`) for
    `p = (ℓ, σ, .ref ρ_in innerU .Mut)`:
    unpacks `srWit.loanResKind ℓ = .nestedShell ℓ_in ty_mr pt` (`((L ℓ) ↦addr p_out) ∗
    ((L ℓ_in) ↦addr p_in) ∗ live_place_pts p_out (.own 1) (.Ptr p_in.ptr) ty_mr`), recombines
    those 3 physical assertions directly into Mode-B `ownValNoAddrAppOpt` at
    `t_out = .poly id_out tyApps cArgs trArgs` and `v_llbc = .borrowMut (L ℓ) (.borrowRes (L ℓ_in))`
    via `evalTyAppPreds_poly_ownNoAddr_refMut` + `evalTyAppPreds_poly_ownPlace_refMut_borrowRes`,
    and binds `e.valSym := .borrowMut ℓ_in w_in` using the real inner loan `ℓ_in` (`0` dummy loan `0`
    and `0` inner `live_place_pts p_in` duplication!). -/
theorem endAbsNestedItem_of_nestedShellModeB
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState) (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (srWit : CharonSlotResWit sc.env sc.ctx sc.bridge L γt slotRes)
    {ℓ ℓ_in : LLBC.Loan} {σ : SymId} {ρ_in : RegionVar} {innerU : SymTy}
    {ty_mr : _root_.MiniRust.Ty} {pt : PointeeInfo}
    {id_out id_in id_leaf : PolyTyId} {tyApps : List TyApp}
    {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty_out rty_in : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (huns_ref : isUnsizedTarget sc.env (.ref ρ_in innerU .Mut) = false)
    (hkind : srWit.loanResKind ℓ = .nestedShell ℓ_in ty_mr pt)
    (hres_out : TyApp.resolve? T pc sc.env.hκ.toInstCtx (.poly id_out tyApps cArgs trArgs) = .ok rty_out)
    (hres_in : TyApp.resolve? T pc sc.env.hκ.toInstCtx (.poly id_in tyApps cArgs trArgs) = .ok rty_in)
    (hrl : TyApp.resolveList? T pc sc.env.hκ.toInstCtx tyApps true = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc sc.env.hκ.toInstCtx trArgs = .ok rTrs)
    (hgp_out : getPolyTy? pc.bundle id_out = .ok (.Ref .Mutable id_in))
    (hgp_in : getPolyTy? pc.bundle id_in = .ok (.Ref .Mutable id_leaf))
    (htymr : ty_mr = rty_in.ty)
    (hcomp_out : SymTyAppCompat sc.env (.ref .erased (.ref ρ_in innerU .Mut) .Mut)
      (.poly id_out tyApps cArgs trArgs))
    (hLeafWit : ∀ (Γ_acc : SymValTypedEnv T GF Eff pc) (Γ_symB_acc : SymBValEnv)
      (valsB_acc : SymValEnv sc.ctx) (avoid_acc : List SymId)
      (a_u : sc.ctx.carrier innerU),
      ∃ (Γ_next : SymValTypedEnv T GF Eff pc) (valsB_next : SymValEnv sc.ctx)
        (w_in : SymVal) (hns : w_in.hasNoSymB = true) (hnl : w_in.hasLoans = false)
        (hcm : (SymVal.borrowMut ℓ_in w_in).canMove = true),
        let e : SymBValEntry :=
          { valSym := .borrowMut ℓ_in w_in
            origTy := .ref ρ_in innerU .Mut
            fracMap := .empty
            noSymB := by simpa [SymVal.hasNoSymB] using hns
            noLoans := by simpa [SymVal.hasLoans] using hnl
            canMove := hcm
            inner := .none }
        (∀ s ∈ avoid_acc, Γ_next.get? s = Γ_acc.get? s) ∧
        (∀ s ∈ avoid_acc, valsB_next s = valsB_acc s) ∧
        valsB_next.stat = valsB_acc.stat ∧
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans extShrLoans)
          valsB_next w_in innerU a_u ∧
        (∀ s τ₀, symValContainsSymTy s τ₀ w_in →
          SymBindingCoherent sc.env sc.ctx sc.bridge Γ_next valsB_next s τ₀) ∧
        (∀ ℓ₀, w_in.containsBorrowShrRes ℓ₀ = true → (S.get? (L ℓ₀)).isSome = true) ∧
        (∀ owns₀ L₀ ℓ_p, valResFracSum owns₀ L₀ BorShrFracMap.empty ℓ_p w_in = 0) ∧
        (∀ owns₀ L₀ ℓ_p, valShrFracSum owns₀ L₀ BorShrFracMap.empty ℓ_p w_in = 0) ∧
        (⊢@{IProp GF} ownValLoanFracCore sc.env L Γ_next (Γ_symB_acc.insert σ e) S γt false
          BorShrFracMap.empty (.borrowMut ℓ_in w_in) (.ref ρ_in innerU .Mut)
          (.borrowRes (L ℓ_in)))) :
    EndAbsNestedItemSpec sc γt L S slotRes U Ω' extShrLoans (ℓ, σ, .ref ρ_in innerU .Mut) := by
  refine endAbsNestedItem_of_zeroShrEntry sc γt L S slotRes U Ω' extShrLoans
    (ℓ, σ, .ref ρ_in innerU .Mut) ?_
  intro Γ_acc Γ_symB_acc env_base valsB_acc _placePin avoid_acc a_l1 htb _hval _hbr
  dsimp only at a_l1 htb ⊢
  let ty := SymTy.ref ρ_in innerU .Mut
  have hres_ref : sc.env.resolve? ty = none := by simp [ty, HiTypeEnv.resolve?]
  have hnot_sl : ossIsSliceOrArray ty = false := rfl
  let a_u : sc.ctx.carrier innerU := cast (sc.ctx.carrier_ref ρ_in innerU .Mut) a_l1
  obtain ⟨Γ_next, valsB_next, w_in, hns_w, hnl_w, hcm_w,
      hΓ_av, hvals_av, hstat, hev_u, hcoh_w, hpin_w, hres0_w, hshr0_w, hfrac_in⟩ :=
    hLeafWit Γ_acc Γ_symB_acc valsB_acc avoid_acc a_u
  let e : SymBValEntry :=
    { valSym := .borrowMut ℓ_in w_in
      origTy := ty
      fracMap := .empty
      noSymB := by simpa [SymVal.hasNoSymB] using hns_w
      noLoans := by simpa [SymVal.hasLoans] using hnl_w
      canMove := hcm_w
      inner := .none }
  let Γ_symB_next := Γ_symB_acc.insert σ e
  let t_out : TyApp := .poly id_out tyApps cArgs trArgs
  let v_in_llbc : LLBCVal := .borrowRes (L ℓ_in)
  let v_llbc : LLBCVal := .borrowMut (L ℓ) v_in_llbc
  have hpay_eq : LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan ℓ) ty a_l1 =
      iprop(⌜True⌝ ∗ slotRes (.loan ℓ) ty a_l1) := by
    unfold LoanMutSlotPayload; dsimp only
    split <;> rename_i hres'
    · rw [hres_ref] at hres'; cases hres'
    · rfl
  have hsr_iff := srWit.loan_none_equiv ℓ ty a_l1 hres_ref hnot_sl
  rw [hkind] at hsr_iff; dsimp only [CharonLoanResKind.interp] at hsr_iff
  rw [hpay_eq]
  iintro ⟨%_, Hsr⟩
  icases hsr_iff.1 $$ Hsr with ⟨%p_out, %_, #Haddr_out, #_Hinb_out, %p_in, #Haddr_in, Hpts_out⟩
  imodintro
  iexists Γ_next, valsB_next, v_llbc, (some t_out), e
  isplitr
  · ipureintro
    refine ⟨hΓ_av, hvals_av, hstat, rfl, (by rw [SymBInnerCoherent.eq_def]; trivial), ?_, ?_, ?_, ?_, ?_⟩
    · have hev_bm := EvalSymVal.borrowMut (ℓ := ℓ_in) (ρ := ρ_in) hev_u
      have hcast_back : cast (sc.ctx.carrier_ref ρ_in innerU .Mut).symm a_u = a_l1 := by
        dsimp only [a_u]; simp
      rwa [hcast_back] at hev_bm
    · intro s τ₀ hst
      rcases hst with hv | hi
      · cases hv with | borrowMut hsub => exact hcoh_w s τ₀ hsub
      · dsimp only [e] at hi; rw [SymBInnerContainsSymTy.eq_def] at hi; exact False.elim hi
    · intro ℓ₀ h
      rcases h with h1 | h2 | h3
      · exact hpin_w ℓ₀ (by simpa [e, SymVal.containsBorrowShrRes] using h1)
      · dsimp only [e] at h2; rw [SymBInnerSnap.containsLoanShr.eq_def] at h2; cases h2
      · dsimp only [e] at h3; rw [SymBInnerSnap.containsBorrowShrRes.eq_def] at h3; cases h3
    · intro owns₀ L₀ ℓ_p
      rw [valResFracSum.eq_def]; dsimp only [e, BorShrFracMap.atInner]
      exact hres0_w owns₀ L₀ ℓ_p
    · intro owns₀ L₀ ℓ_p
      refine ⟨?_, by rw [SymBInnerSnap.shrFracSum.eq_def]⟩
      rw [valShrFracSum.eq_def]; dsimp only [e, BorShrFracMap.atInner]
      exact hshr0_w owns₀ L₀ ℓ_p
  · isplitl [Hpts_out]
    · dsimp only
      isplitr; · ipureintro; exact hcomp_out
      rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_out (by dsimp only [v_llbc]; intro h; cases h)]
      rw [evalTyAppPreds_poly_ownNoAddr_refMut sc.env.hκ.toInstCtx hres_out hrl htrs hgp_out
        γt (L ℓ) v_in_llbc]
      iexists p_out
      isplitr; · iexact Haddr_out
      rw [evalTyAppPreds_poly_ownPlace_refMut_borrowRes sc.env.hκ.toInstCtx hres_in hrl htrs hgp_in
        γt p_out (L ℓ_in)]
      iexists p_in
      rw [← htymr]
      iframe Hpts_out Haddr_in
    · have hmk : SymVal.mkSym σ ty = .symB σ ty := by dsimp only [ty]; simp [SymVal.mkSym, htb]
      rw [hmk]
      iapply (OwnValLoanFrac_borrowMut_sized_iff sc.env L Γ_next Γ_symB_next S γt
        BorShrFracMap.empty ℓ (.symB σ ty) .erased ty v_llbc huns_ref).mpr
      iexists v_in_llbc
      isplitr; · ipureintro; rfl
      iapply (OwnValLoanFrac_symB_of_get?_none_iff sc.env L Γ_next Γ_symB_next S γt
        BorShrFracMap.empty.atInner σ ty ty v_in_llbc
        (SymBValEnv.get?_insert_self Γ_symB_acc σ e) rfl).mpr
      iapply hfrac_in

/-- Mode-A `.full` `CharonSlotResWit` per-item prover for `p = (ℓ, σ, .ref ρ_in innerU .Mut)`
    parameterized by the real inner loan `ℓ_in : LLBC.Loan` (`[P1-B111-3]`: zero hardcoded dummy
    loan `0`!): unpacks `LoanMutSlotPayload` via `srWit.loan_none_equiv` →
    `OwnBorrowMutPointeePlace` → `ownNestedMutTargetValCore`, mints fresh
    `s_fresh = eaiFreshSym avoid_acc ∉ avoid_acc` in `Γ_ext` & `valsB_ext`, sends `H_U.ownRel`
    to `OwnValLoanFrac`, and recombines `H_U.ownRel ∗ H_U.semInterp.ownPlace` inside Mode-A Branch 3. -/
theorem endAbsNestedItem_of_mutRefSlotRes
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω' : SymState) (extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (srWit : CharonSlotResWit sc.env sc.ctx sc.bridge L γt slotRes)
    (ℓ_in : LLBC.Loan)
    {ℓ : LLBC.Loan} {σ : SymId} {ρ_in : RegionVar} {innerU : SymTy}
    {H_U : HiTyRel T GF Eff pc}
    (hρ : ρ_in ≠ .erased)
    (hnb_U : innerU.hasBorrows = false)
    (hres_U : sc.env.resolve? innerU = some H_U)
    (huns_U : isUnsizedTarget sc.env innerU = false)
    (huns_ref : isUnsizedTarget sc.env (.ref ρ_in innerU .Mut) = false)
    (hkind : srWit.loanResKind ℓ = .full (.ref ρ_in innerU .Mut))
    (hLeafToOwnRel : ∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
      (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc) (vals_symB' : SymValEnv sc.ctx)
      (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare) (F_in : BorShrFracMap)
      (w_in : SymVal) (v_in : LLBCVal) (a_u : sc.ctx.carrier innerU),
      w_in.hasNoSymB = true → w_in.hasLoans = false →
      (∀ s τ₀, symValContainsSymTy s τ₀ w_in →
        OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' s τ₀) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
        (SymState.empty.withGhostStaticLoans extShr) vals_symB' w_in innerU a_u →
      ownValLoanFracCore sc.env L' Γ' Γ_symB' S' γt false F_in w_in innerU v_in ⊢@{IProp GF}
        (∃ a_hi' : H_U.HiTy, ⌜sc.bridge.rel innerU H_U hres_U a_u a_hi'⌝ ∗ H_U.ownRel γt a_hi' v_in) ∗
        ownValShrOnlyCore sc.env L' Γ_symB' S' γt false F_in w_in innerU) :
    EndAbsNestedItemSpec sc γt L S slotRes U Ω' extShrLoans (ℓ, σ, .ref ρ_in innerU .Mut) := by
  refine endAbsNestedItem_of_zeroShrEntry sc γt L S slotRes U Ω' extShrLoans
    (ℓ, σ, .ref ρ_in innerU .Mut) ?_
  intro Γ_acc Γ_symB_acc env_base valsB_acc placePin avoid_acc a_l1 htb hval hbr
  dsimp only at a_l1 htb hval hbr ⊢
  let ty := SymTy.ref ρ_in innerU .Mut
  have hres_ref : sc.env.resolve? ty = none := by simp [ty, HiTypeEnv.resolve?]
  have hnot_sl : ossIsSliceOrArray ty = false := rfl
  have hpay_eq : LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan ℓ) ty a_l1 =
      iprop(⌜True⌝ ∗ slotRes (.loan ℓ) ty a_l1) := by
    unfold LoanMutSlotPayload; dsimp only
    split <;> rename_i hres'
    · rw [hres_ref] at hres'; cases hres'
    · rfl
  have hsr_iff := srWit.loan_none_equiv ℓ ty a_l1 hres_ref hnot_sl
  rw [hkind] at hsr_iff; dsimp only [CharonLoanResKind.interp] at hsr_iff
  unfold OwnBorrowMutPointeePlace at hsr_iff; dsimp only [ty] at hsr_iff
  simp only [↓reduceDIte, cast_eq] at hsr_iff
  rw [hpay_eq]
  iintro ⟨%_, Hsr⟩
  icases hsr_iff.1 $$ Hsr with ⟨%p_out, %mv_in, %ty_mr, %pt, %⟨hal_out, hlay_out⟩, #Haddr_out, Hpts_out, #Hinb_out, Hcore⟩
  rw [eai_ownNestedMutTargetValCore_mutRef_eq sc srWit.opaqueSpec (srWit.shrPoolOf (.loan ℓ))
      (srWit.loanTicketOf ℓ) γt (L ℓ) 31 hρ hnb_U hres_U a_l1 mv_in ty_mr (fun _ => 0)]
  dsimp only
  icases Hcore with ⟨%p_inner, %v_inner, %a_hi, %⟨hmv_eq, htymr_eq, hal_in, hrel_u⟩, Hhi_in, #Hinb_in, Htick⟩
  have hhi_eq : H_U.ownHiPlace γt p_inner a_hi v_inner =
      iprop(H_U.ownRel γt a_hi v_inner ∗ H_U.semInterp.ownPlace γt p_inner v_inner) := rfl
  rw [hhi_eq]
  icases Hhi_in with ⟨Hown_rel, Hpl_in⟩
  let a_u : sc.ctx.carrier innerU := cast (sc.ctx.carrier_ref ρ_in innerU .Mut) a_l1
  let s_fresh : SymId := eaiFreshSym avoid_acc
  have hs_nin : s_fresh ∉ avoid_acc := eaiFreshSym_not_mem avoid_acc
  let Γ_next := Γ_acc.insert s_fresh H_U a_hi
  let valsB_next := valsB_acc.insert s_fresh innerU a_u
  let e : SymBValEntry :=
    { valSym := .borrowMut ℓ_in (.sym s_fresh innerU)
      origTy := ty
      fracMap := .empty
      noSymB := by simp [SymVal.hasNoSymB]
      noLoans := by simp [SymVal.hasLoans]
      canMove := by simp [SymVal.canMove]
      inner := .none }
  let Γ_symB_next := Γ_symB_acc.insert σ e
  let v_in_llbc : LLBCVal := .borrowMut (L ℓ_in) v_inner
  let v_llbc : LLBCVal := .borrowMut (L ℓ) v_in_llbc
  imodintro
  iexists Γ_next, valsB_next, v_llbc, (none : Option TyApp), e
  isplitr
  · ipureintro
    refine ⟨?_, ?_, SymValEnv.insert_stat valsB_acc s_fresh innerU a_u, rfl,
      (by rw [SymBInnerCoherent.eq_def]; trivial), ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      exact SymValTypedEnv.get?_insert_ne Γ_acc (by rintro rfl; exact hs_nin hs) H_U a_hi
    · intro s hs
      funext τ'
      exact SymValEnv.insert_ne valsB_acc innerU τ' a_u (Or.inl (by rintro rfl; exact hs_nin hs))
    · have hget_s : valsB_next s_fresh innerU = some a_u :=
        SymValEnv.insert_self valsB_acc s_fresh innerU a_u
      have hev_u : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
          (Ω'.withGhostStaticLoans extShrLoans) valsB_next (.sym s_fresh innerU) innerU a_u := by
        simpa using EvalSymVal.sym (krate := krate) (opaqueAdts := sc.opaqueAdts)
          (ctx := sc.ctx) (sglob := sc.sglobSig) (Ω := Ω'.withGhostStaticLoans extShrLoans)
          hget_s ((eqUpToErasedRegions_iff innerU innerU).mpr rfl) rfl
      have hev_bm := EvalSymVal.borrowMut (ℓ := ℓ_in) (ρ := ρ_in) hev_u
      have hcast_back : cast (sc.ctx.carrier_ref ρ_in innerU .Mut).symm a_u = a_l1 := by
        dsimp only [a_u]; simp
      rwa [hcast_back] at hev_bm
    · intro s τ₀ hst
      rcases hst with hv | hi
      · cases hv with
        | borrowMut hsub =>
          cases hsub with
          | sym =>
            exact Or.inl ⟨H_U, hres_U, a_hi, a_u,
              SymValTypedEnv.binds_insert_self Γ_acc s_fresh H_U a_hi,
              SymValEnv.insert_self valsB_acc s_fresh innerU a_u, hrel_u⟩
      · dsimp only [e] at hi; rw [SymBInnerContainsSymTy.eq_def] at hi; exact False.elim hi
    · intro ℓ₀ h
      rcases h with h1 | h2 | h3
      · simp [e, SymVal.containsBorrowShrRes] at h1
      · dsimp only [e] at h2; rw [SymBInnerSnap.containsLoanShr.eq_def] at h2; cases h2
      · dsimp only [e] at h3; rw [SymBInnerSnap.containsBorrowShrRes.eq_def] at h3; cases h3
    · intro owns₀ L₀ ℓ_p
      rw [valResFracSum.eq_def]; dsimp only [e]
      rw [valResFracSum.eq_def]
    · intro owns₀ L₀ ℓ_p
      refine ⟨?_, by rw [SymBInnerSnap.shrFracSum.eq_def]⟩
      rw [valShrFracSum.eq_def]; dsimp only [e]
      rw [valShrFracSum.eq_def]
  · isplitl [Hpts_out Hpl_in Htick]
    · dsimp only
      iapply (anonValMutPayloads_borrowMut_symB_of_wand sc L γt slotRes U Ω' env_base placePin
        ℓ σ ty a_l1 v_in_llbc htb huns_ref hres_ref hval hbr)
      iintro %L' %Γ' %Γ_symB' %S' %vals_symB' %F_w %⟨_, _, hsymB_coh⟩ Hfrac'
      icases (OwnValLoanFrac_symB_iff sc.env L' Γ' Γ_symB' S' γt F_w σ ty ty v_in_llbc).1 $$ Hfrac' with
        ⟨%e₀, %hg₀, Hval₀, Hinn₀⟩
      obtain ⟨_, hcoh_e₀, a_b, extShr, hab_eq, heval₀⟩ :=
        hsymB_coh σ ty e₀ .symB hg₀
      have hab : a_b = a_l1 := Option.some.inj (hab_eq.symm.trans hval)
      subst a_b
      obtain ⟨ℓ_in', w_in, hvalSym_eq, hns_w, hnl_w, hcoh_w, hev_w⟩ :=
        eai_evalSymVal_empty_mutRef_inv sc e₀.noSymB e₀.noLoans hcoh_e₀ heval₀
      have hbm_step : ownValLoanFracCore sc.env L' Γ' Γ_symB' S' γt false e₀.fracMap e₀.valSym ty v_in_llbc ⊢@{IProp GF}
          ownValLoanFracCore sc.env L' Γ' Γ_symB' S' γt false e₀.fracMap.atInner w_in innerU v_inner := by
        rw [hvalSym_eq, ownValLoanFracCore.eq_def]
        dsimp only [ty, v_in_llbc]
        simp only [huns_U, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨_, H⟩; iexact H
      icases hbm_step $$ Hval₀ with Hval_w
      icases (hLeafToOwnRel L' Γ' Γ_symB' S' vals_symB' extShr e₀.fracMap.atInner w_in v_inner a_u
          hns_w hnl_w hcoh_w hev_w) $$ Hval_w with
        ⟨⟨%a_hi', %hrel_u', Hown_rel'⟩, Hshr_w⟩
      isplitl [Hpts_out Hpl_in Htick Hown_rel']
      · rw [hpay_eq]
        isplitr; · ipureintro; trivial
        iapply hsr_iff.2
        iexists p_out, mv_in, ty_mr, pt
        isplitr; · ipureintro; exact ⟨hal_out, hlay_out⟩
        isplitr; · iexact Haddr_out
        isplitl [Hpts_out]; · iexact Hpts_out
        isplitr; · iexact Hinb_out
        rw [eai_ownNestedMutTargetValCore_mutRef_eq sc srWit.opaqueSpec (srWit.shrPoolOf (.loan ℓ))
            (srWit.loanTicketOf ℓ) γt (L ℓ) 31 hρ hnb_U hres_U a_l1 mv_in ty_mr (fun _ => 0)]
        dsimp only
        iexists p_inner, v_inner, a_hi'
        isplitr; · ipureintro; exact ⟨hmv_eq, htymr_eq, hal_in, hrel_u'⟩
        isplitl [Hown_rel' Hpl_in]
        · unfold HiTyRel.ownHiPlace; iframe Hown_rel' Hpl_in
        isplitr; · iexact Hinb_in
        iexact Htick
      · have hshr_symB : OwnValShrOnly sc.env L' Γ_symB' S' γt F_w (.symB σ ty) ty =
            iprop(ownValShrOnlyCore sc.env L' Γ_symB' S' γt false e₀.fracMap.atInner w_in innerU ∗
              ownSymBInnerShrOnlyCore sc.env L' Γ_symB' S' γt e₀.inner e₀.valSym e₀.origTy) := by
          unfold OwnValShrOnly
          rw [ownValShrOnlyCore.eq_def]
          simp only [↓reduceDIte, hg₀]
          conv => lhs; arg 1; rw [hvalSym_eq, ownValShrOnlyCore.eq_def]
          rfl
        rw [hshr_symB]
        isplitl [Hshr_w]
        · iexact Hshr_w
        · iapply eai_ownSymBInner_to_shrOnlyCore; iexact Hinn₀
    · have hmk : SymVal.mkSym σ ty = .symB σ ty := by dsimp only [ty]; simp [SymVal.mkSym, htb]
      rw [hmk]
      iapply (OwnValLoanFrac_borrowMut_sized_iff sc.env L Γ_next Γ_symB_next S γt
        BorShrFracMap.empty ℓ (.symB σ ty) .erased ty v_llbc huns_ref).mpr
      iexists v_in_llbc
      isplitr; · ipureintro; rfl
      iapply (OwnValLoanFrac_symB_of_get?_none_iff sc.env L Γ_next Γ_symB_next S γt
        BorShrFracMap.empty.atInner σ ty ty v_in_llbc
        (SymBValEnv.get?_insert_self Γ_symB_acc σ e) rfl).mpr
      iapply (OwnValLoanFrac_to_core_false sc.env L Γ_next Γ_symB_next S γt
        BorShrFracMap.empty (.borrowMut ℓ_in (.sym s_fresh innerU)) ty v_in_llbc e.noSymB)
      iapply (OwnValLoanFrac_borrowMut_sized_iff sc.env L Γ_next Γ_symB_next S γt
        BorShrFracMap.empty ℓ_in (.sym s_fresh innerU) ρ_in innerU v_in_llbc huns_U).mpr
      iexists v_inner
      isplitr; · ipureintro; rfl
      iapply (OwnValLoanFrac_sym_iff sc.env L Γ_next Γ_symB_next S γt
        BorShrFracMap.empty.atInner s_fresh innerU innerU v_inner a_hi hres_U
        (SymValTypedEnv.binds_insert_self Γ_acc s_fresh H_U a_hi)).mpr
      iexact Hown_rel

end NestedOutHookBridges

/-! ## Section 3: Pure Wire-Disjointness Proofs & Top-Level Concrete `ReorgSound` Assembly -/

section ConcreteReorgEndAbsAssembly

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- External-pin hook obligations for `endAbsFlat` (`M51`) and `endAbsDag` (`M52`),
    synced 1-for-1 with `ReorgExtPinStable` (`[P1-B111-5]`, `[P2-B111-1]`). -/
structure EndAbsExtPinStable
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc) : Prop where
  endableFlatMut :
    ∀ Ω L S slotRes U edges ectx F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndableFlatMutResolvable sc Ω
  endAbsFlat :
    ∀ {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      (∀ C ∈ Ω.abs, aid ∉ C.parents) →
      ReleaseAbsEntriesSyms false aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet (F_abs' : AbsId → List AbsEntryFrac),
      (∀ id, shrReqs id = []) →
      (∀ B ∈ Ω'.abs, B.entries.length = (F_abs' B.id).length) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
          (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
        ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
          p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extHook Ω' L S slotRes U edges (ectx.clearAbs aid) F_abs' shrReqs extRet
  endAbsDag :
    ∀ (env_exec : SymExecEnv sc.ctx) {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet
        (slotRes' : SlotResMap sc.ctx GF) (edges' : List (HandoffEdge sc.ctx GF))
        (ectx' : EdgeResCtx sc.ctx GF) (F_abs' : AbsId → List AbsEntryFrac),
        let childIds := (Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id
        let Ω_fin := Ω_mid.removeParentAll aid
        (∀ id, shrReqs id = []) →
        slotRes' = dagEnd_slotRes' slotRes env_exec.innerOrigin outSyms →
        edges' = edges.filter (fun e => e.prodId != aid) →
        ectx' = dagEnd_ectx' ectx aid childIds env_exec.innerOrigin outSyms →
        (∀ B ∈ Ω_fin.abs, B.entries.length = (F_abs' B.id).length) →
        (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
          (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => !e.isActiveLoan) =
            (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => !e.isActiveLoan)) →
        (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
          (B.entries.zip (F_abs' B.id)).filter (fun (e, _) => e.isLoanShr) =
            (B₀.entries.zip (F_abs B₀.id)).filter (fun (e, _) => e.isLoanShr)) →
        (∀ B ∈ Ω_fin.abs, ∀ B₀ ∈ (Ω.removeAbs aid).abs, B.id = B₀.id →
          ∀ p ∈ B.entries.zip (F_abs' B.id), p.1.isActiveLoan = true →
            p ∈ B₀.entries.zip (F_abs B₀.id) ∨ p.2 = .none) →
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω_fin L S slotRes' U edges' ectx' F_abs' shrReqs extRet

/-- Project `EndAbsExtPinStable` directly from `ReorgExtPinStable` + `EndableFlatMutResolvable` (`[P2-B111-1]`). -/
theorem EndAbsExtPinStable.of_reorgExtPinStable
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (hStab : ReorgExtPinStable sc extHook)
    (hendable : ∀ Ω L S slotRes U edges ectx F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndableFlatMutResolvable sc Ω) :
    EndAbsExtPinStable sc extHook where
  endableFlatMut := hendable
  endAbsFlat := hStab.endAbsFlat
  endAbsDag := hStab.endAbsDag

/-- Minimal `CharonExtPinHook` asserting only `EndableFlatMutResolvable sc Ω`. -/
def endableOnlyExtPinHook (sc : CharonStateCtx T GF Eff pc krate fd) : CharonExtPinHook T GF sc :=
  fun Ω _ _ _ _ _ _ _ _ _ => EndableFlatMutResolvable sc Ω

/-- Concrete zero-assumption inhabitant of `EndAbsExtPinStable` on `endableOnlyExtPinHook sc`. -/
theorem EndAbsExtPinStable.endableOnly (sc : CharonStateCtx T GF Eff pc krate fd) :
    EndAbsExtPinStable sc (endableOnlyExtPinHook sc) where
  endableFlatMut _ _ _ _ _ _ _ _ _ _ _ h := h
  endAbsFlat _ _ _ _ _ hrel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hext := hext.pres_endAbsFlat hrel
  endAbsDag := by
    intros
    exact ‹EndableFlatMutResolvable sc _›.pres_endAbsDag ‹ReleaseAbsEntriesSyms true _ _ _ _ _ _›

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eai_abs_two_borrowMut_contra {Ω : SymState}
    (hwf : PartialStateWF krate Ω) {P A : RegionAbs} {ℓ : LLBC.Loan} {v₀ v₁ : SymVal}
    (hP : P ∈ Ω.abs) (hA : A ∈ Ω.abs) (hne : P ≠ A)
    (hm₀ : .borrowMut ℓ v₀ ∈ P.entries) (hm₁ : .borrowMut ℓ v₁ ∈ A.entries) : False := by
  have h1 : 1 ≤ P.countBorrowMut ℓ :=
    Nat.le_trans (by simp [AbsProjEntry.countBorrowMut])
      (ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countBorrowMut ℓ) hm₀)
  have h2 : 1 ≤ A.countBorrowMut ℓ :=
    Nat.le_trans (by simp [AbsProjEntry.countBorrowMut])
      (ProjCoverageWF.cntLe_sum_of_mem (f := AbsProjEntry.countBorrowMut ℓ) hm₁)
  have htwo := ProjCoverageWF.cntTwo_le_sum_of_mem_ne (f := RegionAbs.countBorrowMut ℓ) hP hA hne
  have hle1 := (hwf.uniqueBorrowMut ℓ).2.2.2.2.2.1
  unfold SymState.absCountBorrowMut at hle1; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem eai_same_abs_borrowMut_val_eq {Ω : SymState}
    (hwf : PartialStateWF krate Ω) {A : RegionAbs} (hA : A ∈ Ω.abs)
    {ℓ : LLBC.Loan} {v₀ v₁ : SymVal}
    (hm₀ : .borrowMut ℓ v₀ ∈ A.entries) (hm₁ : .borrowMut ℓ v₁ ∈ A.entries) : v₀ = v₁ := by
  have hnd_A : (mutBorrowsInAbs A).Nodup := by
    obtain ⟨pre, suf, heq⟩ := List.mem_iff_append.mp hA
    have hnd_all := (SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω).mp hwf.uniqueBorrowMut
    have hsub : (mutBorrowsInAbs A).Sublist Ω.allMutBorrows := by
      unfold SymState.allMutBorrows; refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      rw [heq, List.flatMap_append, List.flatMap_cons]
      exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    exact hsub.nodup hnd_all
  dsimp only [mutBorrowsInAbs] at hnd_A
  suffices aux : ∀ (es : List AbsProjEntry), (es.flatMap mutBorrowsInAbsEntry).Nodup →
      .borrowMut ℓ v₀ ∈ es → .borrowMut ℓ v₁ ∈ es → v₀ = v₁ from aux A.entries hnd_A hm₀ hm₁
  intro es; induction es with
  | nil => intro _ h; cases h
  | cons e rest ih =>
    intro hnd h0 h1
    rw [List.flatMap_cons] at hnd
    rcases List.mem_cons.mp h0 with rfl | h0_tl
    · rcases List.mem_cons.mp h1 with hEq | h1_tl
      · cases hEq; rfl
      · exfalso
        dsimp only [mutBorrowsInAbsEntry] at hnd
        rw [List.cons_append, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨.borrowMut ℓ v₁, h1_tl, .head _⟩))
    · rcases List.mem_cons.mp h1 with rfl | h1_tl
      · exfalso
        dsimp only [mutBorrowsInAbsEntry] at hnd
        rw [List.cons_append, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨.borrowMut ℓ v₀, h0_tl, .head _⟩))
      · exact ih (hnd.sublist (List.sublist_append_right _ _)) h0_tl h1_tl

/-- Scoped co-parent `.borrowMut` origin injectivity (`[P1-B138A-1]`): restricts cross-entry
    `io ℓ₁ ≠ io ℓ₂` strictly to entries of co-parents `A₁.id ∈ C.parents` and `A₂.id ∈ C.parents`
    (`A₂.canEndNow = true`) of a common active child `C ∈ Ω.abs` over a shared non-erased child
    region `r ∈ C.regions` where `(ty₁.giveBackSlotTy? [r]).isSome = true` and
    `ty₂.containsRegion r = true` (vacuously true on childless sequential reborrows). -/
def EndAbsCoParentOriginInj (Ω : SymState) (io : LLBC.Loan → LLBC.Loan) : Prop :=
  ∀ C ∈ Ω.abs,
    ∀ A₁ ∈ Ω.abs, A₁.id ∈ C.parents →
    ∀ ℓ₁ v₁ ty₁, .borrowMut ℓ₁ v₁ ∈ A₁.entries →
    v₁.absBorrowMutPointeeTy? = some ty₁ → ty₁.hasBorrows = true →
    ∀ A₂ ∈ Ω.abs, A₂.id ∈ C.parents → A₂.canEndNow = true →
    ∀ ℓ₂ v₂ ty₂, .borrowMut ℓ₂ v₂ ∈ A₂.entries →
    v₂.absBorrowMutPointeeTy? = some ty₂ → ty₂.hasBorrows = true →
    ∀ r ∈ C.regions, r ≠ .erased →
    (ty₁.giveBackSlotTy? [r]).isSome = true →
    ty₂.containsRegion r = true →
    ℓ₁ ≠ ℓ₂ → io ℓ₁ ≠ io ℓ₂

/-- Scoped `ectx.innerIn C.id` backing decomposition (`[P1-B138A-2]`): either backed by a parent
    `P.id ∈ C.parents` `.borrowMut` giving back `τ` at `[r]`, or backed by a non-endable parent
    `M.id ∈ C.parents` (`M.canEnd = false`) whose origin `o` is disjoint from any ready-to-end
    co-parent `A₀.id ∈ C.parents` (`A₀.canEndNow = true`) `.borrowMut` with
    `ty.giveBackSlotTy? [r] = none` (vacuously sparing childless reborrow abstractions). -/
def EndAbsInnerInWireExt {ctx : PolyTyCtx Eff krate fd}
    (Ω : SymState) (io : LLBC.Loan → LLBC.Loan) (ectx : EdgeResCtx ctx GF) : Prop :=
  ∀ C ∈ Ω.abs, ∀ o r τ, (o, r, τ) ∈ ectx.innerIn C.id →
    (∃ P ∈ Ω.abs, P.id ∈ C.parents ∧
      ∃ ℓ₀ v₀ ty₀, .borrowMut ℓ₀ v₀ ∈ P.entries ∧ v₀.absBorrowMutPointeeTy? = some ty₀ ∧
        ty₀.hasBorrows = true ∧ io ℓ₀ = o ∧ ty₀.giveBackSlotTy? [r] = some τ) ∨
    (∃ M ∈ Ω.abs, M.id ∈ C.parents ∧ M.canEnd = false ∧
      ∀ A₀ ∈ Ω.abs, A₀.id ∈ C.parents → A₀.canEndNow = true →
        ∀ ℓ v ty, .borrowMut ℓ v ∈ A₀.entries →
        v.absBorrowMutPointeeTy? = some ty → ty.hasBorrows = true →
        ty.containsRegion r = true → ty.giveBackSlotTy? [r] = none → io ℓ ≠ o)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Concrete discharge of `noCoParentOriginColl` directly from `PartialStateWF.uniqueBorrowMut`
    and scoped co-parent `EndAbsCoParentOriginInj` (`[P1-B111-4]`, `[P1-B138A-1]`). -/
theorem endAbsDag_noCoParentOriginColl_of_crossOriginInj
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {io : LLBC.Loan → LLBC.Loan}
    (hwf : PartialStateWF krate Ω)
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hcoparent_origin_inj : EndAbsCoParentOriginInj Ω io) :
    ∀ C ∈ Ω.abs, aid ∈ C.parents →
      ∀ P ∈ Ω.abs, P.id ∈ C.parents → P.id ≠ aid → P.canEnd = true →
      ∀ ℓ v₀ ty₀, .borrowMut ℓ v₀ ∈ P.entries →
      v₀.absBorrowMutPointeeTy? = some ty₀ → ty₀.hasBorrows = true →
      ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
      ∀ r ∈ C.regions, r ≠ .erased → os.2.2.containsRegion r = true →
      (ty₀.giveBackSlotTy? [r]).isSome = true →
      io ℓ ≠ io os.1 := by
  intro C hC haid_C P hP hP_C hP_ne _ ℓ v₀ ty₀ hbm₀ hpt₀ htb₀ os hos htb_os r hr hr_ne hcr hgb₀
  have hA_mem : A ∈ Ω.abs := dagEnd_findAbs?_mem hA
  have hA_id : A.id = aid := os_findAbs?_id hA
  have hA_C : A.id ∈ C.parents := hA_id.symm ▸ haid_C
  obtain ⟨v_os, hbm_os, hpt_os⟩ := releaseAbsEntriesSyms_outSyms_mem_entries hrel os hos
  have hPA_ne : P ≠ A := fun heq => hP_ne (heq ▸ hA_id)
  have hℓ_ne : ℓ ≠ os.1 := fun heq =>
    eai_abs_two_borrowMut_contra hwf hP hA_mem hPA_ne hbm₀ (heq ▸ hbm_os)
  exact hcoparent_origin_inj C hC P hP hP_C ℓ v₀ ty₀ hbm₀ hpt₀ htb₀
    A hA_mem hA_C hcanEnd os.1 v_os os.2.2 hbm_os hpt_os htb_os r hr hr_ne hgb₀ hcr hℓ_ne

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Concrete discharge of `noImmutWire` directly from `PartialStateWF.uniqueBorrowMut`,
    scoped co-parent `EndAbsCoParentOriginInj`, and scoped `EndAbsInnerInWireExt`
    (`[P1-B111-4]`, `[P1-B138A-1]`, `[P1-B138A-2]`). -/
theorem endAbsDag_noImmutWire_of_wireExt
    {ctx : PolyTyCtx Eff krate fd} {ectx : EdgeResCtx ctx GF}
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    {io : LLBC.Loan → LLBC.Loan}
    (hwf : PartialStateWF krate Ω)
    (hA : Ω.findAbs? aid = some A) (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid)
    (hcoparent_origin_inj : EndAbsCoParentOriginInj Ω io)
    (hinnerIn_ext : EndAbsInnerInWireExt Ω io ectx) :
    ∀ C ∈ Ω.abs, aid ∈ C.parents →
      ∀ os ∈ outSyms, os.2.2.hasBorrows = true →
      ∀ r ∈ C.regions, r ≠ .erased → os.2.2.containsRegion r = true →
      os.2.2.giveBackSlotTy? [r] = none →
      ∀ τ', (io os.1, r, τ') ∉ ectx.innerIn C.id := by
  intro C hC haid_C os hos htb_os r hr hr_ne hcr hgb_none τ' hmem_in
  have hA_mem : A ∈ Ω.abs := dagEnd_findAbs?_mem hA
  have hA_id : A.id = aid := os_findAbs?_id hA
  have hA_C : A.id ∈ C.parents := hA_id.symm ▸ haid_C
  obtain ⟨v_os, hbm_os, hpt_os⟩ := releaseAbsEntriesSyms_outSyms_mem_entries hrel os hos
  rcases hinnerIn_ext C hC (io os.1) r τ' hmem_in with
    ⟨P, hP, hP_C, ℓ₀, v₀, ty₀, hbm₀, hpt₀, htb₀, hio, hgb_some⟩ | ⟨_, _, _, _, hdisj⟩
  · by_cases hℓ : ℓ₀ = os.1
    · subst hℓ
      by_cases hPA : P = A
      · subst hPA
        have hv_eq := eai_same_abs_borrowMut_val_eq hwf hA_mem hbm₀ hbm_os
        subst hv_eq
        have hty_eq : ty₀ = os.2.2 := Option.some.inj (hpt₀.symm.trans hpt_os)
        subst hty_eq
        rw [hgb_none] at hgb_some; cases hgb_some
      · exact eai_abs_two_borrowMut_contra hwf hP hA_mem hPA hbm₀ hbm_os
    · have hgb_isSome : (ty₀.giveBackSlotTy? [r]).isSome = true := by simp [hgb_some]
      exact hcoparent_origin_inj C hC P hP hP_C ℓ₀ v₀ ty₀ hbm₀ hpt₀ htb₀
        A hA_mem hA_C hcanEnd os.1 v_os os.2.2 hbm_os hpt_os htb_os r hr hr_ne hgb_isSome hcr hℓ hio
  · exact hdisj A hA_mem hA_C hcanEnd os.1 v_os os.2.2 hbm_os hpt_os htb_os hcr hgb_none rfl

/-- Concrete `ReorgRemainingLeafHandlers.endAbsDag_sound` builder (`extHook`-parameterized,
    `0` `CharonEndAbsRuntimeInv` bundle, `0` `hres_pat`), assembling `noCoParentOriginColl`,
    `noImmutWire`, and `EndAbsDagNestedOutHook` directly from `endAbsDag_noCoParentOriginColl_of_crossOriginInj`,
    `endAbsDag_noImmutWire_of_wireExt`, and `endAbsDagNestedOutHook_of_items`. -/
theorem mkEndAbsDagHandler_concrete_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (hEndStab : EndAbsExtPinStable sc extHook)
    (hcoparent_origin_inj : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx) {Ω : SymState}
      (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      EndAbsCoParentOriginInj Ω env_exec.innerOrigin)
    (hinnerIn_ext : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx) {Ω : SymState}
      (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      EndAbsInnerInWireExt Ω env_exec.innerOrigin wit₀.ectx)
    (hitems : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
        (∀ p ∈ outSyms, p.2.1 ∉ wit₀.complSyms) →
        (∀ p ∈ outSyms, ∀ σ₀ e, wit₀.Γ_symB.get? σ₀ = some e →
          e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀) →
        StateWF krate sc.opaqueAdts sc.ext Ω →
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
          wit₀.Γ wit₀.Γ_symB wit₀.S wit₀.L env_exec wit₀.vals_symB wit₀.extShrLoans →
        ExtRootLoanMapInj sc.ext Ω sc.sglob wit₀.L →
        EdgeResCtxWF Ω wit₀.ectx →
        CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
        AllShrRefLoansPinned Ω wit₀.Γ_symB wit₀.S wit₀.L (wit₀.ledger.entries.map (·.snap)) wit₀.complSyms →
        UnsizeReadyInv sc.ctx wit₀.slotRes wit₀.L wit₀.U Ω →
        extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
        ∀ p ∈ outSyms.filter (·.2.2.hasBorrows),
          EndAbsNestedItemSpec sc γt wit₀.L wit₀.S wit₀.slotRes wit₀.U
            (Ω_mid.removeParentAll aid) wit₀.extShrLoans p) :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A →
      Ω.UniqueAbsAt aid →
      A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (execEndAbsBack sc.ctx aid outSyms projLinks
          ((Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id) env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr (Ω_mid.removeParentAll aid) env' extHook) :=
  mkEndAbsDagHandler_of_wit_withExtPin sc extHook
    (fun Ω L S sr U ed ec Fa sq er hwf hext A₀ hA₀ hc ℓ v ty hbm hpt hnb hne =>
      hEndStab.endableFlatMut Ω L S sr U ed ec Fa sq er hwf hext A₀ hA₀ hc ℓ v ty hbm hpt hnb hne)
    (fun γt env_exec {_ _ _ _ _ _} hA _ hc hrel wit₀ hwf _ _ hw hext =>
      endAbsDag_noImmutWire_of_wireExt hwf.partialWF hA hc hrel
        (hcoparent_origin_inj γt env_exec wit₀ hwf hw hext)
        (hinnerIn_ext γt env_exec wit₀ hwf hw hext))
    (fun γt env_exec {_ _ _ _ _ _} hA _ hc hrel wit₀ hwf _ _ hw hext =>
      endAbsDag_noCoParentOriginColl_of_crossOriginInj hwf.partialWF hA hc hrel
        (hcoparent_origin_inj γt env_exec wit₀ hwf hw hext))
    (fun γt env_exec {_ _ _ _ _ _} hA hu hc hrel wit₀ hcd hev hwf hcoh hinj hwfc hw hpin huns hext =>
      endAbsDagNestedOutHook_of_items sc γt wit₀.L wit₀.S wit₀.slotRes wit₀.U
        _ wit₀.extShrLoans
        (endAbsDag_outSyms_nodup hrel)
        (endAbsDag_outSyms_loans_nodup hwf.partialWF hA hrel)
        (hitems γt env_exec hA hu hc hrel wit₀ hcd hev hwf hcoh hinj hwfc hw hpin huns hext))
    hEndStab.endAbsDag

/-- Specialization of `mkEndAbsDagHandler_concrete_ext` when released `.borrowMut` entries of
    `endAbsDag` are borrow-free (`hasBorrows = false`), requiring **zero** wire extensions and
    supporting arbitrary `.projBorrows` shared fractions, `.borrowShr`, and DAG children. -/
theorem mkEndAbsDagHandler_of_flatOutSyms_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (hEndStab : EndAbsExtPinStable sc extHook)
    (hflat : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
        StateWF krate sc.opaqueAdts sc.ext Ω →
        extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
        ∀ os ∈ outSyms, os.2.2.hasBorrows = false) :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A →
      Ω.UniqueAbsAt aid →
      A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (execEndAbsBack sc.ctx aid outSyms projLinks
          ((Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id) env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr (Ω_mid.removeParentAll aid) env' extHook) :=
  mkEndAbsDagHandler_of_wit_withExtPin sc extHook
    (fun Ω L S sr U ed ec Fa sq er hwf hext A₀ hA₀ hc ℓ v ty hbm hpt hnb hne =>
      hEndStab.endableFlatMut Ω L S sr U ed ec Fa sq er hwf hext A₀ hA₀ hc ℓ v ty hbm hpt hnb hne)
    (fun γt env_exec {_ _ _ _ _ _} hA hu hc hr wit₀ hwf _ _ _ hext _ _ _ os hos htb => by
      rw [hflat γt env_exec hA hu hc hr wit₀ hwf hext os hos] at htb; cases htb)
    (fun γt env_exec {_ _ _ _ _ _} hA hu hc hr wit₀ hwf _ _ _ hext _ _ _ _ _ _ _ _ _ _ _ _ _ _ os hos htb => by
      rw [hflat γt env_exec hA hu hc hr wit₀ hwf hext os hos] at htb; cases htb)
    (fun γt env_exec {_ _ _ _ _ _} hA hu hc hr wit₀ _ _ hwf _ _ _ _ _ _ hext =>
      EndAbsDagNestedOutHook.of_flat sc γt wit₀.L wit₀.S wit₀.slotRes wit₀.U
        _ (hflat γt env_exec hA hu hc hr wit₀ hwf hext) wit₀.extShrLoans)
    hEndStab.endAbsDag

/-- Concrete `endAbsDag_sound` at `endableOnlyExtPinHook sc`, discharging `EndAbsExtPinStable`
    unconditionally via `EndAbsExtPinStable.endableOnly`. -/
theorem mkEndAbsDagHandler_endableHook
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hcoparent_origin_inj : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx) {Ω : SymState}
      (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      EndableFlatMutResolvable sc Ω →
      EndAbsCoParentOriginInj Ω env_exec.innerOrigin)
    (hinnerIn_ext : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx) {Ω : SymState}
      (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      EndableFlatMutResolvable sc Ω →
      EndAbsInnerInWireExt Ω env_exec.innerOrigin wit₀.ectx)
    (hitems : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
        (∀ p ∈ outSyms, p.2.1 ∉ wit₀.complSyms) →
        (∀ p ∈ outSyms, ∀ σ₀ e, wit₀.Γ_symB.get? σ₀ = some e →
          e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀) →
        StateWF krate sc.opaqueAdts sc.ext Ω →
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
          wit₀.Γ wit₀.Γ_symB wit₀.S wit₀.L env_exec wit₀.vals_symB wit₀.extShrLoans →
        ExtRootLoanMapInj sc.ext Ω sc.sglob wit₀.L →
        EdgeResCtxWF Ω wit₀.ectx →
        CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
        AllShrRefLoansPinned Ω wit₀.Γ_symB wit₀.S wit₀.L (wit₀.ledger.entries.map (·.snap)) wit₀.complSyms →
        UnsizeReadyInv sc.ctx wit₀.slotRes wit₀.L wit₀.U Ω →
        EndableFlatMutResolvable sc Ω →
        ∀ p ∈ outSyms.filter (·.2.2.hasBorrows),
          EndAbsNestedItemSpec sc γt wit₀.L wit₀.S wit₀.slotRes wit₀.U
            (Ω_mid.removeParentAll aid) wit₀.extShrLoans p) :
    ∀ (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
      (Ψ : SymExecEnv sc.ctx → IProp GF)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A →
      Ω.UniqueAbsAt aid →
      A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      CharonStateInterp sc γt γf fr Ω env_exec (endableOnlyExtPinHook sc) -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost
        (execEndAbsBack sc.ctx aid outSyms projLinks
          ((Ω.abs.filter (fun A_c => A_c.parents.contains aid)).map RegionAbs.id) env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
          CharonStateInterp sc γt γf fr (Ω_mid.removeParentAll aid) env' (endableOnlyExtPinHook sc)) :=
  mkEndAbsDagHandler_concrete_ext sc (endableOnlyExtPinHook sc) (EndAbsExtPinStable.endableOnly sc)
    hcoparent_origin_inj hinnerIn_ext hitems

/-- Concrete `ReorgRemainingLeafHandlers sc extHook` combining `ReorgExpandAdtLeafHandlers`,
    `mkEndAbsFlatHandler_concrete_ext`, and `mkEndAbsDagHandler_concrete_ext` (`0` bundles, `0` `hres_pat`). -/
noncomputable def mkReorgRemainingLeafHandlers_concrete_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (adt : ReorgExpandAdtLeafHandlers sc extHook)
    (hEndStab : EndAbsExtPinStable sc extHook)
    (hcoparent_origin_inj : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx) {Ω : SymState}
      (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      EndAbsCoParentOriginInj Ω env_exec.innerOrigin)
    (hinnerIn_ext : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx) {Ω : SymState}
      (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      EndAbsInnerInWireExt Ω env_exec.innerOrigin wit₀.ectx)
    (hitems : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
        (∀ p ∈ outSyms, p.2.1 ∉ wit₀.complSyms) →
        (∀ p ∈ outSyms, ∀ σ₀ e, wit₀.Γ_symB.get? σ₀ = some e →
          e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀) →
        StateWF krate sc.opaqueAdts sc.ext Ω →
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
          wit₀.Γ wit₀.Γ_symB wit₀.S wit₀.L env_exec wit₀.vals_symB wit₀.extShrLoans →
        ExtRootLoanMapInj sc.ext Ω sc.sglob wit₀.L →
        EdgeResCtxWF Ω wit₀.ectx →
        CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
        AllShrRefLoansPinned Ω wit₀.Γ_symB wit₀.S wit₀.L (wit₀.ledger.entries.map (·.snap)) wit₀.complSyms →
        UnsizeReadyInv sc.ctx wit₀.slotRes wit₀.L wit₀.U Ω →
        extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
        ∀ p ∈ outSyms.filter (·.2.2.hasBorrows),
          EndAbsNestedItemSpec sc γt wit₀.L wit₀.S wit₀.slotRes wit₀.U
            (Ω_mid.removeParentAll aid) wit₀.extShrLoans p) :
    ReorgRemainingLeafHandlers sc extHook where
  expandSymTuple_sound := adt.expandSymTuple_sound
  expandSymBTuple_sound := adt.expandSymBTuple_sound
  expandSymStruct_sound := adt.expandSymStruct_sound
  expandSymBStruct_sound := adt.expandSymBStruct_sound
  expandSymBox_sound := adt.expandSymBox_sound
  expandSymBBox_sound := adt.expandSymBBox_sound
  endAbsFlat_sound :=
    mkEndAbsFlatHandler_concrete_ext sc extHook hEndStab.endableFlatMut hEndStab.endAbsFlat
  endAbsDag_sound :=
    mkEndAbsDagHandler_concrete_ext sc extHook hEndStab hcoparent_origin_inj hinnerIn_ext hitems

/-- Flat-`outSyms` specialization of `mkReorgRemainingLeafHandlers_concrete_ext` (`[P2-B138A-1]`):
    requires **zero** co-parent wire hypotheses when released `.borrowMut` entries have `hasBorrows = false`. -/
noncomputable def mkReorgRemainingLeafHandlers_of_flatOutSyms_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (adt : ReorgExpandAdtLeafHandlers sc extHook)
    (hEndStab : EndAbsExtPinStable sc extHook)
    (hflat : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
        StateWF krate sc.opaqueAdts sc.ext Ω →
        extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
        ∀ os ∈ outSyms, os.2.2.hasBorrows = false) :
    ReorgRemainingLeafHandlers sc extHook where
  expandSymTuple_sound := adt.expandSymTuple_sound
  expandSymBTuple_sound := adt.expandSymBTuple_sound
  expandSymStruct_sound := adt.expandSymStruct_sound
  expandSymBStruct_sound := adt.expandSymBStruct_sound
  expandSymBox_sound := adt.expandSymBox_sound
  expandSymBBox_sound := adt.expandSymBBox_sound
  endAbsFlat_sound :=
    mkEndAbsFlatHandler_concrete_ext sc extHook hEndStab.endableFlatMut hEndStab.endAbsFlat
  endAbsDag_sound :=
    mkEndAbsDagHandler_of_flatOutSyms_ext sc extHook hEndStab hflat

/-- Concrete `extHook`-parameterized `ReorgLeafHandlers sc extHook` (`0` unproved bundles,
    `0` `hres_pat`, deriving `EndAbsExtPinStable` directly from `ReorgExtPinStable` + `hendable`). -/
noncomputable def mkReorgLeafHandlers_concrete_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (bHooks : BorrowsB3aHooks GF sc)
    (eHooks : ExpandRefB3aHooks GF sc)
    (spHooks : SplitPendingB3aHooks GF sc)
    (adtHooks : ExpandAdtB3aHooks GF sc)
    (hStab : ReorgExtPinStable sc extHook)
    (hendable : ∀ Ω L S slotRes U edges ectx F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndableFlatMutResolvable sc Ω)
    (hcoparent_origin_inj : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx) {Ω : SymState}
      (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      EndAbsCoParentOriginInj Ω env_exec.innerOrigin)
    (hinnerIn_ext : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx) {Ω : SymState}
      (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      EndAbsInnerInWireExt Ω env_exec.innerOrigin wit₀.ectx)
    (hitems : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
        (∀ p ∈ outSyms, p.2.1 ∉ wit₀.complSyms) →
        (∀ p ∈ outSyms, ∀ σ₀ e, wit₀.Γ_symB.get? σ₀ = some e →
          e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀) →
        StateWF krate sc.opaqueAdts sc.ext Ω →
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
          wit₀.Γ wit₀.Γ_symB wit₀.S wit₀.L env_exec wit₀.vals_symB wit₀.extShrLoans →
        ExtRootLoanMapInj sc.ext Ω sc.sglob wit₀.L →
        EdgeResCtxWF Ω wit₀.ectx →
        CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
        AllShrRefLoansPinned Ω wit₀.Γ_symB wit₀.S wit₀.L (wit₀.ledger.entries.map (·.snap)) wit₀.complSyms →
        UnsizeReadyInv sc.ctx wit₀.slotRes wit₀.L wit₀.U Ω →
        extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
        ∀ p ∈ outSyms.filter (·.2.2.hasBorrows),
          EndAbsNestedItemSpec sc γt wit₀.L wit₀.S wit₀.slotRes wit₀.U
            (Ω_mid.removeParentAll aid) wit₀.extShrLoans p) :
    ReorgLeafHandlers sc extHook :=
  mkReorgLeafHandlers_ofRemaining_ext sc bHooks eHooks spHooks
    (mkReorgRemainingLeafHandlers_concrete_ext sc
      (mkReorgExpandAdtLeafHandlers_ext sc extHook adtHooks hStab)
      (EndAbsExtPinStable.of_reorgExtPinStable sc hStab hendable)
      hcoparent_origin_inj hinnerIn_ext hitems)
    hStab

/-- Flat-`outSyms` specialization of `mkReorgLeafHandlers_concrete_ext` (`[P2-B138A-1]`):
    discharges `ReorgLeafHandlers` with **zero** co-parent wire hypotheses when released `.borrowMut`
    entries have `hasBorrows = false`. -/
noncomputable def mkReorgLeafHandlers_of_flatOutSyms_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (bHooks : BorrowsB3aHooks GF sc)
    (eHooks : ExpandRefB3aHooks GF sc)
    (spHooks : SplitPendingB3aHooks GF sc)
    (adtHooks : ExpandAdtB3aHooks GF sc)
    (hStab : ReorgExtPinStable sc extHook)
    (hendable : ∀ Ω L S slotRes U edges ectx F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndableFlatMutResolvable sc Ω)
    (hflat : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
        StateWF krate sc.opaqueAdts sc.ext Ω →
        extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
        ∀ os ∈ outSyms, os.2.2.hasBorrows = false) :
    ReorgLeafHandlers sc extHook :=
  mkReorgLeafHandlers_ofRemaining_ext sc bHooks eHooks spHooks
    (mkReorgRemainingLeafHandlers_of_flatOutSyms_ext sc
      (mkReorgExpandAdtLeafHandlers_ext sc extHook adtHooks hStab)
      (EndAbsExtPinStable.of_reorgExtPinStable sc hStab hendable)
      hflat)
    hStab

/-- Concrete `extHook`-parameterized `ReorgFreezeLeafHandlers sc extHook` (`0` unproved bundles). -/
noncomputable def mkReorgFreezeLeafHandlers_concrete_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (bHooks : BorrowsB3aHooks GF sc)
    (eHooks : ExpandRefB3aHooks GF sc)
    (spHooks : SplitPendingB3aHooks GF sc)
    (adtHooks : ExpandAdtB3aHooks GF sc)
    (hStab : ReorgExtPinStable sc extHook)
    (hendable : ∀ Ω L S slotRes U edges ectx F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndableFlatMutResolvable sc Ω)
    (hcoparent_origin_inj : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx) {Ω : SymState}
      (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      EndAbsCoParentOriginInj Ω env_exec.innerOrigin)
    (hinnerIn_ext : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx) {Ω : SymState}
      (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      EndAbsInnerInWireExt Ω env_exec.innerOrigin wit₀.ectx)
    (hitems : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
        (∀ p ∈ outSyms, p.2.1 ∉ wit₀.complSyms) →
        (∀ p ∈ outSyms, ∀ σ₀ e, wit₀.Γ_symB.get? σ₀ = some e →
          e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀) →
        StateWF krate sc.opaqueAdts sc.ext Ω →
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
          wit₀.Γ wit₀.Γ_symB wit₀.S wit₀.L env_exec wit₀.vals_symB wit₀.extShrLoans →
        ExtRootLoanMapInj sc.ext Ω sc.sglob wit₀.L →
        EdgeResCtxWF Ω wit₀.ectx →
        CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
        AllShrRefLoansPinned Ω wit₀.Γ_symB wit₀.S wit₀.L (wit₀.ledger.entries.map (·.snap)) wit₀.complSyms →
        UnsizeReadyInv sc.ctx wit₀.slotRes wit₀.L wit₀.U Ω →
        extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
        ∀ p ∈ outSyms.filter (·.2.2.hasBorrows),
          EndAbsNestedItemSpec sc γt wit₀.L wit₀.S wit₀.slotRes wit₀.U
            (Ω_mid.removeParentAll aid) wit₀.extShrLoans p) :
    ReorgFreezeLeafHandlers sc extHook :=
  { base := mkReorgLeafHandlers_concrete_ext sc bHooks eHooks spHooks adtHooks
      hStab hendable hcoparent_origin_inj hinnerIn_ext hitems }

/-- Flat-`outSyms` specialization of `mkReorgFreezeLeafHandlers_concrete_ext` (`[P2-B138A-1]`):
    discharges `ReorgFreezeLeafHandlers` with **zero** co-parent wire hypotheses when released
    `.borrowMut` entries have `hasBorrows = false`. -/
noncomputable def mkReorgFreezeLeafHandlers_of_flatOutSyms_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (bHooks : BorrowsB3aHooks GF sc)
    (eHooks : ExpandRefB3aHooks GF sc)
    (spHooks : SplitPendingB3aHooks GF sc)
    (adtHooks : ExpandAdtB3aHooks GF sc)
    (hStab : ReorgExtPinStable sc extHook)
    (hendable : ∀ Ω L S slotRes U edges ectx F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndableFlatMutResolvable sc Ω)
    (hflat : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
        StateWF krate sc.opaqueAdts sc.ext Ω →
        extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
        ∀ os ∈ outSyms, os.2.2.hasBorrows = false) :
    ReorgFreezeLeafHandlers sc extHook :=
  { base := mkReorgLeafHandlers_of_flatOutSyms_ext sc bHooks eHooks spHooks adtHooks
      hStab hendable hflat }

/-- Concrete `extHook`-parameterized `ReorgOneWithEnv` soundness (`0` unproved bundles). -/
theorem reorgOneWithEnv_sound_concrete_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (bHooks : BorrowsB3aHooks GF sc)
    (eHooks : ExpandRefB3aHooks GF sc)
    (spHooks : SplitPendingB3aHooks GF sc)
    (adtHooks : ExpandAdtB3aHooks GF sc)
    (hStab : ReorgExtPinStable sc extHook)
    (hendable : ∀ Ω L S slotRes U edges ectx F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndableFlatMutResolvable sc Ω)
    (hcoparent_origin_inj : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx) {Ω : SymState}
      (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      EndAbsCoParentOriginInj Ω env_exec.innerOrigin)
    (hinnerIn_ext : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx) {Ω : SymState}
      (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      EndAbsInnerInWireExt Ω env_exec.innerOrigin wit₀.ectx)
    (hitems : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
        (∀ p ∈ outSyms, p.2.1 ∉ wit₀.complSyms) →
        (∀ p ∈ outSyms, ∀ σ₀ e, wit₀.Γ_symB.get? σ₀ = some e →
          e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀) →
        StateWF krate sc.opaqueAdts sc.ext Ω →
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
          wit₀.Γ wit₀.Γ_symB wit₀.S wit₀.L env_exec wit₀.vals_symB wit₀.extShrLoans →
        ExtRootLoanMapInj sc.ext Ω sc.sglob wit₀.L →
        EdgeResCtxWF Ω wit₀.ectx →
        CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
        AllShrRefLoansPinned Ω wit₀.Γ_symB wit₀.S wit₀.L (wit₀.ledger.entries.map (·.snap)) wit₀.complSyms →
        UnsizeReadyInv sc.ctx wit₀.slotRes wit₀.L wit₀.U Ω →
        extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
        ∀ p ∈ outSyms.filter (·.2.2.hasBorrows),
          EndAbsNestedItemSpec sc γt wit₀.L wit₀.S wit₀.slotRes wit₀.U
            (Ω_mid.removeParentAll aid) wit₀.extShrLoans p)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  reorgOneWithEnv_sound sc
    (mkReorgLeafHandlers_concrete_ext sc bHooks eHooks spHooks adtHooks
      hStab hendable hcoparent_origin_inj hinnerIn_ext hitems)
    γt γf fr env_exec TermPost Ψ hstep

/-- Concrete `extHook`-parameterized `ReorgWithEnv` soundness (`0` unproved bundles). -/
theorem reorgWithEnv_sound_concrete_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {extHook : CharonExtPinHook T GF sc}
    (bHooks : BorrowsB3aHooks GF sc)
    (eHooks : ExpandRefB3aHooks GF sc)
    (spHooks : SplitPendingB3aHooks GF sc)
    (adtHooks : ExpandAdtB3aHooks GF sc)
    (hStab : ReorgExtPinStable sc extHook)
    (hendable : ∀ Ω L S slotRes U edges ectx F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      EndableFlatMutResolvable sc Ω)
    (hcoparent_origin_inj : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx) {Ω : SymState}
      (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      EndAbsCoParentOriginInj Ω env_exec.innerOrigin)
    (hinnerIn_ext : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx) {Ω : SymState}
      (wit₀ : CharonStateWit sc γt Ω env_exec),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
      extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      EndAbsInnerInWireExt Ω env_exec.innerOrigin wit₀.ectx)
    (hitems : ∀ (γt : LLBCThreadId) (env_exec : SymExecEnv sc.ctx)
      {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
      {outSyms : List (LLBC.Loan × SymId × SymTy)}
      {projLinks : List (AbsId × SymId × List RegionVar)},
      Ω.findAbs? aid = some A → Ω.UniqueAbsAt aid → A.canEndNow = true →
      ReleaseAbsEntriesSyms true aid (Ω.removeAbs aid) A.entries outSyms projLinks Ω_mid →
      ∀ (wit₀ : CharonStateWit sc γt Ω env_exec),
        (∀ p ∈ outSyms, p.2.1 ∉ wit₀.complSyms) →
        (∀ p ∈ outSyms, ∀ σ₀ e, wit₀.Γ_symB.get? σ₀ = some e →
          e.valSym.containsSym p.2.1 = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy p.2.1 τ₀) →
        StateWF krate sc.opaqueAdts sc.ext Ω →
        SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig Ω
          wit₀.Γ wit₀.Γ_symB wit₀.S wit₀.L env_exec wit₀.vals_symB wit₀.extShrLoans →
        ExtRootLoanMapInj sc.ext Ω sc.sglob wit₀.L →
        EdgeResCtxWF Ω wit₀.ectx →
        CharonWireCoherent Ω env_exec.innerOrigin wit₀.ectx →
        AllShrRefLoansPinned Ω wit₀.Γ_symB wit₀.S wit₀.L (wit₀.ledger.entries.map (·.snap)) wit₀.complSyms →
        UnsizeReadyInv sc.ctx wit₀.slotRes wit₀.L wit₀.U Ω →
        extHook Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
        ∀ p ∈ outSyms.filter (·.2.2.hasBorrows),
          EndAbsNestedItemSpec sc γt wit₀.L wit₀.S wit₀.slotRes wit₀.U
            (Ω_mid.removeParentAll aid) wit₀.extShrLoans p)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (TermPost : TerminationInfo → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hreorg : ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf) :
    ∀ (env_exec : SymExecEnv sc.ctx) (Ψ : SymExecEnv sc.ctx → IProp GF),
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ env' : SymExecEnv sc.ctx,
          ⌜Ω'.boxDerefPtrsAlive⌝ ∗
          Ψ env' ∗
          CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  reorgWithEnv_sound sc
    (mkReorgFreezeLeafHandlers_concrete_ext sc bHooks eHooks spHooks adtHooks
      hStab hendable hcoparent_origin_inj hinnerIn_ext hitems)
    γt γf fr TermPost hreorg

end ConcreteReorgEndAbsAssembly

end Aeneas.IrisWP
