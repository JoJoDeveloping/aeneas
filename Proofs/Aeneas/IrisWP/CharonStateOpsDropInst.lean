/-
  Phase-2 Concrete Instantiation of `DropPlaceOps` & `DropPlaceOpsHyp`
  (`Aeneas.IrisWP.CharonStateOpsDropInst`, Wave-3C `M61`).

  Target module path: `Proofs.Aeneas.IrisWP.CharonStateOpsDropInst`
  Imports:
  - `Proofs.Aeneas.IrisWP.CharonStateOpsPlaceStep` (`M57`/`M58` Phase-2 state/place/hole ops)
  - `Proofs.Aeneas.IrisWP.EvalPlaceAndOpSoundCore` (`CharonExtPinExprStable`)
  - `Proofs.Aeneas.IrisWP.StmtSoundDrop` (`M61` `CharonSimInvDrop`, `DropPlaceOpsHyp`, `DropStateRelSoundHyp`)

  Provides:
  - **Section 1**: `CharonSimInvDrop` ↔ `CharonSimInv` Bridges (`extPinHook`-aware), `SymVal.isPlain`
      Extraction from `ValWF`, `EvalSymVal` Totality on Plain Values, & 20-Conjunct `.localHole`
      `CharonStateInterpBody` Transport (`CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx`).
  - **Section 2**: Concrete Proofs of all 6 Phase-2 `DropPlaceOps` / `DropPlaceOpsHyp` Fields
      (`evalPlace_mention_sound`, `dropPlace_conditional_deinit`, `dropPlace_noop_deinit`,
      `dropPlace_noop_pure_deinit`, `dropPlace_glue_focus`, `shallowBoxDrop_exec`),
      `mkDropPlaceOps`, `mkDropPlaceOpsHyp`, & `csdi_dropStateRelSoundHyp` (zero ad-hoc hypotheses
      beyond `hwf : CharonFunStaticWf sc ctx` and `hstab : CharonExtPinExprStable sc extPinHook`).
  - **Section 3**: Silent Kernel Sanity Canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsPlaceStep
import Proofs.Aeneas.IrisWP.EvalPlaceAndOpSoundCore
import Proofs.Aeneas.IrisWP.StmtSoundDrop

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst
  PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg hiding TypePattern FnPtr
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `CharonSimInvDrop` Bridges, `SymVal` Plainness, & 20-Conjunct `.localHole` Transport -/

section DropInstHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Lift `CharonSimInvDrop` into 4-conjunct `CharonSimInv ... CharonExtPinInv.empty`
    under strict no-UB `hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝`. -/
theorem csdi_simInvDrop_to_simInv
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {extPinHook : CharonExtPinHook T GF sc} :
    CharonSimInvDrop sc ci fr Ω env_exec extPinHook ⊢@{IProp GF}
      CharonSimInv sc ci TermPost CharonExtPinInv.empty fr Ω env_exec extPinHook := by
  unfold CharonSimInv CharonExtPinInv.empty; dsimp only
  iintro Hdrop
  iapply (charonSimInvDrop_bridge_4conj sc ci TermPost (iprop(emp : IProp GF)) fr Ω env_exec extPinHook).mpr
  isplitr; · ipureintro; exact hNoUb
  isplitl [Hdrop]; · iexact Hdrop
  itrivial

/-- Project `CharonSimInv ... CharonExtPinInv.empty` down to `CharonSimInvDrop`. -/
theorem csdi_simInv_to_simInvDrop
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {extPinHook : CharonExtPinHook T GF sc} :
    CharonSimInv sc ci TermPost CharonExtPinInv.empty fr Ω env_exec extPinHook ⊢@{IProp GF}
      CharonSimInvDrop sc ci fr Ω env_exec extPinHook := by
  unfold CharonSimInv CharonExtPinInv.empty; dsimp only
  iintro Hsim
  icases (charonSimInvDrop_bridge_4conj sc ci TermPost (iprop(emp : IProp GF)) fr Ω env_exec extPinHook).mp
    $$ Hsim with ⟨_, Hdrop, _⟩
  iexact Hdrop

/-- Pure `.localHole x C` write preservation of `abs` and `staticLoans`: discharges
    `charonExtPinHook` invariance across every `.Drop` and `shallowBoxDrop` write (`M61`/`M64`). -/
theorem csdi_localHole_write_preserves_abs_static
    {Ω₁ Ω₂ : SymState} {x : LocalId} {C : SymValCtx} {v_new : SymVal}
    (hw : (SymHole.localHole x C).write? Ω₁ v_new = some Ω₂) :
    Ω₂.abs = Ω₁.abs ∧ Ω₂.staticLoans = Ω₁.staticLoans := by
  simp only [SymHole.write?] at hw
  cases hx : Ω₁.getLocal? x <;> simp [hx] at hw
  rename_i s; cases s <;> simp at hw
  rcases hw with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem csdi_extPin_of_abs_staticLoans_eq
    {sc : CharonStateCtx T GF Eff pc krate fd} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    {Ω₁ Ω₂ : SymState} (habs : Ω₂.abs = Ω₁.abs) (hstat : Ω₂.staticLoans = Ω₁.staticLoans)
    (L S sr U edges ectx F_abs shrReqs extShrRetired)
    (hp : extPinHook Ω₁ L S sr U edges ectx F_abs shrReqs extShrRetired) :
    extPinHook Ω₂ L S sr U edges ectx F_abs shrReqs extShrRetired :=
  hstab Ω₁ Ω₂ L L S S sr sr U U edges ectx F_abs shrReqs extShrRetired habs
    (fun _ _ hs => ⟨by simpa [SymState.getStaticLoan?, hstat] using hs, rfl⟩)
    (fun _ _ => rfl) (fun _ _ h => h) (fun _ _ => rfl) rfl hp

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Any `CharonExtPinHook T GF sc` that only inspects `Ω.abs` and `Ω.staticLoans` is automatically
    preserved by `.localHole` writes in `.Drop` and `shallowBoxDrop`. -/
theorem csdi_localHole_write_preserves_extPin
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hExtPinAbsStat : ∀ {Ω₁ Ω₂ : SymState},
      Ω₂.abs = Ω₁.abs → Ω₂.staticLoans = Ω₁.staticLoans →
      ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired,
        extPin Ω₁ L S slotRes U edges ectx F_abs shrReqs extShrRetired →
        extPin Ω₂ L S slotRes U edges ectx F_abs shrReqs extShrRetired)
    {Ω₁ Ω₂ : SymState} {x : LocalId} {C : SymValCtx} {v_new : SymVal}
    (hw : (SymHole.localHole x C).write? Ω₁ v_new = some Ω₂)
    (L S slotRes U edges ectx F_abs shrReqs extShrRetired) :
    extPin Ω₁ L S slotRes U edges ectx F_abs shrReqs extShrRetired →
    extPin Ω₂ L S slotRes U edges ectx F_abs shrReqs extShrRetired :=
  let ⟨habs, hst⟩ := csdi_localHole_write_preserves_abs_static hw
  hExtPinAbsStat habs hst L S slotRes U edges ectx F_abs shrReqs extShrRetired

/-- Any `.sym σ₀ τ₀` inside `v` read from `(SymHole.localHole x C).read? Ω = some v`
    yields `SymStateContainsEnvSymTy Ω σ₀ τ₀`. -/
theorem csdi_symStateContainsEnvSymTy_of_readLocal
    {Ω : SymState} {x : LocalId} {C : SymValCtx} {v : SymVal}
    (hr : (SymHole.localHole x C).read? Ω = some v)
    {σ₀ : SymId} {τ₀ : SymTy} (hc : symValContainsSymTy σ₀ τ₀ v) :
    SymStateContainsEnvSymTy Ω σ₀ τ₀ := by
  simp only [SymHole.read?] at hr
  cases hx : Ω.getLocal? x <;> simp only [hx] at hr <;> try contradiction
  rename_i sl; cases sl <;> simp only at hr <;> try contradiction
  rename_i vx
  rw [SymValCtx.extract?_eq_some_iff] at hr
  refine Or.inl ⟨x, vx, hx, ?_⟩
  rw [hr]
  clear hx hr
  induction C with
  | hole => exact hc
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    first | exact .box ih | exact .borrowMut ih | exact .loanShr ih
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    first | exact .tuple (by simp) ih | exact .variant (by simp) ih
          | exact .array (by simp) ih | exact .slice (by simp) ih

/-- Every `ValWF krate false v` value (outside `RegionAbs` entries) satisfies `v.hasIgnored = false`. -/
theorem csdi_valWF_hasIgnored_false :
    ∀ {v : SymVal}, ValWF krate false v → v.hasIgnored = false := by
  intro v hvwf
  induction v using SymVal.ind with
  | ignored _ => simp at hvwf
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _
  | sym _ _ | symB _ _ =>
    simp [SymVal.hasIgnored]
  | box inner ih =>
    simpa [SymVal.hasIgnored] using ih ((ValWF.box_iff _).mp hvwf)
  | borrowMut _ inner ih =>
    simpa [SymVal.hasIgnored] using ih ((ValWF.borrowMut_iff _ _).mp hvwf)
  | loanShr _ snap ih =>
    simpa [SymVal.hasIgnored] using ih ((ValWF.loanShr_iff _ _).mp hvwf).2
  | tuple fs ih =>
    have hfs := (ValWF.tuple_iff _).mp hvwf
    simp only [SymVal.hasIgnored, List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; simp [ih f hf (hfs f hf)]
  | variant tyId vid disc fs ih =>
    have hfs := ((ValWF.variant_iff tyId vid disc fs).mp hvwf).2
    simp only [SymVal.hasIgnored, List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; simp [ih f hf (hfs f hf)]
  | array elemTy fs ih =>
    have hfs := (ValWF.array_iff elemTy fs).mp hvwf
    simp only [SymVal.hasIgnored, List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; simp [ih f hf (hfs f hf)]
  | slice elemTy fs ih =>
    have hfs := (ValWF.slice_iff elemTy fs).mp hvwf
    simp only [SymVal.hasIgnored, List.any_eq_false, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; simp [ih f hf (hfs f hf)]

/-- Prove `v.isPlain = true` from `v.hasNoLoansOrBorrows = true`, `v.srHasNoBot = true`,
    `v.hasNoSymB = true`, and `v.hasIgnored = false`. -/
theorem csdi_isPlain_of_noLB_noBot_noSymB_noIgn :
    ∀ {v : SymVal},
      v.hasNoLoansOrBorrows = true →
      v.srHasNoBot = true →
      v.hasNoSymB = true →
      v.hasIgnored = false →
      v.isPlain = true := by
  intro v
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ =>
    intro _ _ _ _; rw [SymVal.isPlain]
  | bot _ => intro _ hnoBot _ _; simp [SymVal.srHasNoBot] at hnoBot
  | ignored _ => intro _ _ _ hnoIgn; simp [SymVal.hasIgnored] at hnoIgn
  | symB _ _ => intro _ _ hnoSymB _; simp [SymVal.hasNoSymB] at hnoSymB
  | loanMut _ _ | loanShr _ _ =>
    intro hnoLB _ _ _
    simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans] at hnoLB
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ =>
    intro hnoLB _ _ _
    simp [SymVal.hasNoLoansOrBorrows, SymVal.hasBorrows] at hnoLB
  | box inner ih =>
    intro hnoLB hnoBot hnoSymB hnoIgn
    rw [SymVal.isPlain]
    exact ih (by simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hnoLB)
      (by simpa [SymVal.srHasNoBot] using hnoBot)
      (by simpa [SymVal.hasNoSymB] using hnoSymB)
      (by simpa [SymVal.hasIgnored] using hnoIgn)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro hnoLB hnoBot hnoSymB hnoIgn
    have hnl : (SymVal.tuple fs).hasLoans = false := by
      simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hnoLB
      simpa [SymVal.hasLoans] using hnoLB.1
    have hnb : (SymVal.tuple fs).hasBorrows = false := by
      simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hnoLB
      simpa [SymVal.hasBorrows] using hnoLB.2
    rw [SymVal.isPlain]
    simp only [List.all_eq_true, List.mem_attach, true_implies]
    intro ⟨f, hf⟩
    have hf_nl : f.hasLoans = false := by
      simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies] at hnl
      exact Bool.eq_false_iff.mpr (hnl ⟨f, hf⟩)
    have hf_nb : f.hasBorrows = false := by
      simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hnb
      exact Bool.eq_false_iff.mpr (hnb ⟨f, hf⟩)
    have hf_bot : f.srHasNoBot = true := by
      simp only [SymVal.srHasNoBot, Bool.not_eq_true', List.any_eq_false, List.mem_attach,
        true_implies, Bool.not_eq_false] at hnoBot
      exact hnoBot ⟨f, hf⟩
    have hf_sb : f.hasNoSymB = true := by
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach,
        true_implies, Bool.not_eq_false] at hnoSymB
      exact hnoSymB ⟨f, hf⟩
    have hf_ign : f.hasIgnored = false := by
      simp only [SymVal.hasIgnored, List.any_eq_false, List.mem_attach, true_implies] at hnoIgn
      exact Bool.eq_false_iff.mpr (hnoIgn ⟨f, hf⟩)
    exact ih f hf (by simp [SymVal.hasNoLoansOrBorrows, hf_nl, hf_nb]) hf_bot hf_sb hf_ign

/-- Direct `v.isPlain = true` derivation from `ValWF krate false v`, `v.hasNoLoansOrBorrows = true`,
    and `v.srHasNoBot = true`. -/
theorem csdi_isPlain_of_valWF_noLB_noBot
    {v : SymVal} (hvwf : ValWF krate false v)
    (hnoLB : v.hasNoLoansOrBorrows = true) (hnoBot : v.srHasNoBot = true) :
    v.isPlain = true := by
  have hnb : v.hasBorrows = false := by
    simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hnoLB; exact hnoLB.2
  have hnoSymB : v.hasNoSymB = true :=
    (cspi_valWF_noBorrows_imp_hasNoSymB hvwf).resolve_right (by simp [hnb])
  exact csdi_isPlain_of_noLB_noBot_noSymB_noIgn hnoLB hnoBot hnoSymB (csdi_valWF_hasIgnored_false hvwf)

private theorem csdi_evalSymValList_of_forall {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ_l1 : SymValEnv ctx} {elemTy : SymTy} :
    ∀ es : List SymVal,
      (∀ e ∈ es, ∃ a : ctx.carrier elemTy, EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ_l1 e elemTy a) →
      ∃ as' : List (ctx.carrier elemTy), EvalSymValList krate opaqueAdts ctx sglobSig Ω Γ_l1 es elemTy as'
  | [], _ => ⟨[], .nil elemTy⟩
  | e :: es, h => by
    obtain ⟨a, ha⟩ := h e (.head _)
    obtain ⟨as', has'⟩ := csdi_evalSymValList_of_forall es (fun g hg => h g (.tail _ hg))
    exact ⟨a :: as', .cons ha has'⟩

private theorem csdi_evalSymValTuple_of_forall {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ_l1 : SymValEnv ctx} :
    ∀ (vs : List SymVal) (τs : List SymTy),
      vs.length = τs.length →
      (∀ p ∈ vs.zip τs, ∃ a : ctx.carrier p.2, EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ_l1 p.1 p.2 a) →
      ∃ tup : rightProdType (τs.map ctx.carrier), EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ_l1 vs τs tup
  | [], [], _, _ => ⟨(), .nil⟩
  | [v], [τ], _, h => by
    obtain ⟨a, ha⟩ := h (v, τ) (by simp)
    exact ⟨a, .single ha⟩
  | v₁ :: v₂ :: vs, τ₁ :: τ₂ :: τs, hlen, h => by
    have hlen' : (v₂ :: vs).length = (τ₂ :: τs).length := Nat.succ.inj hlen
    obtain ⟨a₁, ha₁⟩ := h (v₁, τ₁) (by simp)
    obtain ⟨tl, htl⟩ := csdi_evalSymValTuple_of_forall (v₂ :: vs) (τ₂ :: τs) hlen'
      (fun p hp => h p (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp))
    exact ⟨(a₁, tl), .cons ha₁ htl⟩
  | _ :: _, [], hlen, _ | [], _ :: _, hlen, _ => by simp at hlen

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem csdi_evalSymVal_total_of_plain_hole
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env₁ : SymExecEnv sc.ctx} {vals_symB : SymValEnv sc.ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω Γ Γ_symB S L env₁ vals_symB extShrLoans)
    {v : SymVal} {τ : SymTy}
    (hty : SymValTypedForEval krate sc.opaqueAdts sc.ctx env₁.vals v τ)
    (hpl : v.isPlain = true)
    (hSyms : ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω σ₀ τ₀) :
    ∃ a_l1 : sc.ctx.carrier τ,
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env₁.vals v τ a_l1 := by
  induction hty with
  | bool b => exact ⟨_, .bool b⟩
  | uint uty n h => obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h; exact ⟨_, .uint uty n u hu⟩
  | sint ity n h => obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h; exact ⟨_, .sint ity n i hi⟩
  | char c => exact ⟨_, .char c⟩
  | fnDef fp rs => exact ⟨_, .fnDef rfl (sc.ctx.carrier_fnDef fp rs)⟩
  | boxDerefPtr _ _ _ _ heq => exact ⟨_, .boxDerefPtr heq (sc.ctx.carrier_rawPtr _ _)⟩
  | @sym σ τ' τ₀ heq hcar =>
    rcases hcoh.symCoherent σ τ' (hSyms σ τ' .sym) with
      ⟨_, _, _, a_l1, _, hg, _⟩ | ⟨_, _, _, _, _, a_sl, _, rfl, _, hg, _, _, _, _⟩
    · exact ⟨cast (by rw [hcar]) a_l1, .sym hg heq hcar⟩
    · exact ⟨cast (by rw [hcar]) a_sl, .sym hg heq hcar⟩
  | @symSliceAsArray σ elemTy' elemTy len hbound heq hcar =>
    obtain ⟨a_arr, hga⟩ := Option.isSome_iff_exists.mp hbound
    exact ⟨cast (by rw [hcar]) a_arr, .symSliceAsArray hga heq hcar⟩
  | symB _ _ _ _ _ | symBSliceAsArray _ _ _ _ _ _ _
  | borrowMut _ | borrowShr _ _ _ _ | borrowRes _ _ _ _ | loanShr _ _ =>
    rw [SymVal.isPlain.eq_def] at hpl; simp at hpl
  | box _ ih =>
    rw [SymVal.isPlain] at hpl
    obtain ⟨a_in, ha_in⟩ := ih hpl (fun σ₀ τ₀ h => hSyms σ₀ τ₀ (.box h))
    exact ⟨_, .box ha_in⟩
  | array heq hlen _ ih =>
    rw [SymVal.isPlain] at hpl
    have hfs : ∀ (e : SymVal), e ∈ _ → e.isPlain = true := fun e he => by
      simp only [List.all_eq_true, List.mem_attach, true_implies] at hpl; exact hpl ⟨e, he⟩
    obtain ⟨as', has'⟩ := csdi_evalSymValList_of_forall _ fun e he =>
      ih e he (hfs e he) (fun σ₀ τ₀ h => hSyms σ₀ τ₀ (.array he h))
    exact ⟨_, .array heq hlen has'⟩
  | slice heq _ ih =>
    rw [SymVal.isPlain] at hpl
    have hfs : ∀ (e : SymVal), e ∈ _ → e.isPlain = true := fun e he => by
      simp only [List.all_eq_true, List.mem_attach, true_implies] at hpl; exact hpl ⟨e, he⟩
    obtain ⟨as', has'⟩ := csdi_evalSymValList_of_forall _ fun e he =>
      ih e he (hfs e he) (fun σ₀ τ₀ h => hSyms σ₀ τ₀ (.slice he h))
    exact ⟨_, .slice heq has'⟩
  | arrayAsSlice heq _ ih =>
    rw [SymVal.isPlain] at hpl
    have hfs : ∀ (e : SymVal), e ∈ _ → e.isPlain = true := fun e he => by
      simp only [List.all_eq_true, List.mem_attach, true_implies] at hpl; exact hpl ⟨e, he⟩
    obtain ⟨as', has'⟩ := csdi_evalSymValList_of_forall _ fun e he =>
      ih e he (hfs e he) (fun σ₀ τ₀ h => hSyms σ₀ τ₀ (.array he h))
    exact ⟨_, .arrayAsSlice heq has'⟩
  | sliceAsArray heq hlen _ ih =>
    rw [SymVal.isPlain] at hpl
    have hfs : ∀ (e : SymVal), e ∈ _ → e.isPlain = true := fun e he => by
      simp only [List.all_eq_true, List.mem_attach, true_implies] at hpl; exact hpl ⟨e, he⟩
    obtain ⟨as', has'⟩ := csdi_evalSymValList_of_forall _ fun e he =>
      ih e he (hfs e he) (fun σ₀ τ₀ h => hSyms σ₀ τ₀ (.slice he h))
    exact ⟨_, .sliceAsArray heq hlen has'⟩
  | @tuple vs τs hlen _ ih =>
    rw [SymVal.isPlain] at hpl
    have hfs : ∀ (e : SymVal), e ∈ vs → e.isPlain = true := fun e he => by
      simp only [List.all_eq_true, List.mem_attach, true_implies] at hpl; exact hpl ⟨e, he⟩
    obtain ⟨tup, htup⟩ := csdi_evalSymValTuple_of_forall vs τs hlen fun p hp =>
      have hm := (List.of_mem_zip hp).1
      ih p hp (hfs p.1 hm) (fun σ₀ τ₀ h => hSyms σ₀ τ₀ (.tuple hm h))
    exact ⟨_, .tuple htup (sc.ctx.carrier_tuple τs) rfl⟩
  | pattern _ ih =>
    obtain ⟨a, ha⟩ := ih hpl hSyms
    exact ⟨_, .pattern ha (sc.ctx.carrier_pattern _ _).symm⟩
  | @structAdt id rs ts cs trs vs fieldTys hfields hlen _ hpack ih =>
    rw [SymVal.isPlain] at hpl
    have hfs : ∀ (e : SymVal), e ∈ vs → e.isPlain = true := fun e he => by
      simp only [List.all_eq_true, List.mem_attach, true_implies] at hpl; exact hpl ⟨e, he⟩
    obtain ⟨tup, htup⟩ := csdi_evalSymValTuple_of_forall vs fieldTys hlen fun p hp =>
      have hm := (List.of_mem_zip hp).1
      ih p hp (hfs p.1 hm) (fun σ₀ τ₀ h => hSyms σ₀ τ₀ (.tuple hm h))
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hpack tup)
    exact ⟨a, .structAdt hfields htup ha⟩
  | @enumAdt id rs ts cs trs vid disc vs vd fieldTys hfields hlen _ hpack ih =>
    rw [SymVal.isPlain] at hpl
    have hfs : ∀ (e : SymVal), e ∈ vs → e.isPlain = true := fun e he => by
      simp only [List.all_eq_true, List.mem_attach, true_implies] at hpl; exact hpl ⟨e, he⟩
    obtain ⟨tup, htup⟩ := csdi_evalSymValTuple_of_forall vs fieldTys hlen fun p hp =>
      have hm := (List.of_mem_zip hp).1
      ih p hp (hfs p.1 hm) (fun σ₀ τ₀ h => hSyms σ₀ τ₀ (.variant hm h))
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hpack tup)
    exact ⟨a, .enumAdt hfields htup ha⟩

private theorem csdi_plug_noLB_containsLoan_eq {v_old v_new : SymVal}
    (hold : v_old.hasNoLoansOrBorrows = true) (hnew : v_new.hasNoLoansOrBorrows = true) :
    ∀ (C : SymValCtx) (ℓ : LLBC.Loan),
      (C.plug v_new).containsLoan ℓ = (C.plug v_old).containsLoan ℓ := by
  have hzero : ∀ (w : SymVal), w.hasLoans = false → w.hasBorrows = false →
      ∀ ℓ, w.containsLoan ℓ = false := by
    intro w; induction w using SymVal.ind with
    | loanMut _ _ | loanShr _ _ _ => intro hnl; simp [SymVal.hasLoans] at hnl
    | borrowMut _ _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ =>
      intro _ hnb; simp [SymVal.hasBorrows] at hnb
    | box _ ih =>
      intro hnl hnb ℓ
      simpa [SymVal.containsLoan] using ih (by simpa [SymVal.hasLoans] using hnl)
        (by simpa [SymVal.hasBorrows] using hnb) ℓ
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro hnl hnb ℓ
      simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies] at hnl
      simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hnb
      simp only [SymVal.containsLoan, List.any_eq_false, List.mem_attach, true_implies]
      intro ⟨f, hf⟩
      simp [ih f hf (Bool.eq_false_iff.mpr (hnl ⟨f, hf⟩)) (Bool.eq_false_iff.mpr (hnb ⟨f, hf⟩)) ℓ]
    | _ => intro _ _ _; simp [SymVal.containsLoan]
  simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hold hnew
  intro C ℓ; induction C with
  | hole => simp [SymValCtx.plug, hzero v_new hnew.1 hnew.2 ℓ, hzero v_old hold.1 hold.2 ℓ]
  | box _ ih => simpa [SymValCtx.plug, SymVal.containsLoan] using ih
  | borrowMut _ _ ih | loanShr _ _ ih => simp [SymValCtx.plug, SymVal.containsLoan, ih]
  | tuple pre C' post ih | variant _ _ _ pre C' post ih
  | array _ pre C' post ih | slice _ pre C' post ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [SymValCtx.plug, SymVal.containsLoan, List.any_eq_true, List.mem_attach,
      _root_.true_and, Subtype.exists, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨f, h1 | rfl | h2, hf⟩
      · exact ⟨f, Or.inl h1, hf⟩
      · exact ⟨C'.plug v_old, Or.inr (Or.inl rfl), ih ▸ hf⟩
      · exact ⟨f, Or.inr (Or.inr h2), hf⟩
    · rintro ⟨f, h1 | rfl | h2, hf⟩
      · exact ⟨f, Or.inl h1, hf⟩
      · exact ⟨C'.plug v_new, Or.inr (Or.inl rfl), ih.symm ▸ hf⟩
      · exact ⟨f, Or.inr (Or.inr h2), hf⟩

private theorem csdi_plug_list_preserves_loanShr_extract
    {v_src : SymVal} (v_dst : SymVal) {ℓ_root : LLBC.Loan} {snap : SymVal}
    {pre : List SymVal} {C_i : SymValCtx} {post : List SymVal}
    (ih : ∀ {C_e : SymValCtx}, C_e.extract? (C_i.plug v_src) = some (SymVal.loanShr ℓ_root snap) →
      ∃ C_e' : SymValCtx, C_e'.extract? (C_i.plug v_dst) = some (SymVal.loanShr ℓ_root snap))
    {p₀ q₀ : List SymVal} {C_sub : SymValCtx} {mid : SymVal}
    (hsp : matchListAround? p₀ (pre ++ C_i.plug v_src :: post) q₀ = some mid)
    (hex : C_sub.extract? mid = some (SymVal.loanShr ℓ_root snap)) :
    ∃ (p₁ q₁ : List SymVal) (C_sub' : SymValCtx) (mid' : SymVal),
      matchListAround? p₁ (pre ++ C_i.plug v_dst :: post) q₁ = some mid' ∧
      C_sub'.extract? mid' = some (SymVal.loanShr ℓ_root snap) := by
  have hfs_eq := matchListAround?_eq_some_iff.mp hsp
  by_cases hlt : p₀.length < pre.length
  · have hg := congrArg (·[p₀.length]?) hfs_eq
    rw [List.getElem?_append_left hlt, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, List.getElem?_eq_getElem hlt, Option.some.injEq] at hg
    have hpre_eq : pre = pre.take p₀.length ++ pre[p₀.length] :: pre.drop (p₀.length + 1) := by
      rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
    refine ⟨pre.take p₀.length, pre.drop (p₀.length + 1) ++ C_i.plug v_dst :: post, C_sub, mid, ?_, hex⟩
    have hsplit : pre ++ C_i.plug v_dst :: post =
        pre.take p₀.length ++ mid :: (pre.drop (p₀.length + 1) ++ C_i.plug v_dst :: post) := by
      conv => lhs; rw [hpre_eq]
      simp [hg, List.append_assoc]
    rw [hsplit, matchListAround?_plug]
  · by_cases heq_l : p₀.length = pre.length
    · obtain ⟨_, hcons⟩ := List.append_inj hfs_eq heq_l.symm
      injection hcons with hmid_eq _
      subst hmid_eq
      obtain ⟨C_b', h1⟩ := ih hex
      exact ⟨pre, post, C_b', C_i.plug v_dst, matchListAround?_plug _ _ _, h1⟩
    · have hgt : pre.length < p₀.length := by omega
      have hg := congrArg (·[p₀.length]?) hfs_eq
      rw [List.getElem?_append_right (Nat.le_of_lt hgt),
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hg
      obtain ⟨k, hk⟩ : ∃ k, p₀.length - pre.length = k + 1 := ⟨p₀.length - pre.length - 1, by omega⟩
      rw [hk, List.getElem?_cons_succ] at hg
      obtain ⟨hlt_post, hget_post⟩ := List.getElem?_eq_some_iff.mp hg
      have hpost_eq : post = post.take k ++ post[k] :: post.drop (k + 1) := by
        rw [← List.drop_eq_getElem_cons hlt_post, List.take_append_drop]
      refine ⟨pre ++ C_i.plug v_dst :: post.take k, post.drop (k + 1), C_sub, mid, ?_, hex⟩
      have hsplit : pre ++ C_i.plug v_dst :: post =
          (pre ++ C_i.plug v_dst :: post.take k) ++ mid :: post.drop (k + 1) := by
        conv => lhs; rw [hpost_eq]
        simp [hget_post, List.append_assoc]
      rw [hsplit, matchListAround?_plug]

private theorem csdi_plug_preserves_loanShr_extract {v_src : SymVal} (v_dst : SymVal)
    (hnl_src : v_src.hasLoans = false) (ℓ_root : LLBC.Loan) (snap : SymVal) :
    ∀ (C₀ : SymValCtx), C₀.insideLoanShr = false →
      ∀ {C_e : SymValCtx}, C_e.extract? (C₀.plug v_src) = some (SymVal.loanShr ℓ_root snap) →
        ∃ C_e' : SymValCtx, C_e'.extract? (C₀.plug v_dst) = some (SymVal.loanShr ℓ_root snap) := by
  intro C₀ hns₀; induction C₀ with
  | hole =>
    intro C_e he
    dsimp only [SymValCtx.plug] at he
    rw [SymValCtx.extract?_eq_some_iff] at he
    have hl : (C_e.plug (.loanShr ℓ_root snap)).hasLoans = true := by
      clear he
      induction C_e with
      | hole => simp [SymVal.hasLoans]
      | box _ ih | borrowMut _ _ ih => simpa [SymValCtx.plug, SymVal.hasLoans] using ih
      | loanShr _ _ _ => simp [SymValCtx.plug, SymVal.hasLoans]
      | tuple pre C' post ih | variant _ _ _ pre C' post ih
      | array _ pre C' post ih | slice _ pre C' post ih =>
        simp only [SymValCtx.plug, SymVal.hasLoans, List.any_eq_true, List.mem_attach,
          _root_.true_and, Subtype.exists]
        exact ⟨C'.plug (.loanShr ℓ_root snap), List.mem_append_right _ (.head _), ih⟩
    rw [← he, hnl_src] at hl; cases hl
  | loanShr _ _ _ => simp [SymValCtx.insideLoanShr] at hns₀
  | box C_i ih =>
    intro C_e he; cases C_e <;> simp [SymValCtx.plug, SymValCtx.extract?] at he
    obtain ⟨C_e', h1⟩ := ih (by simpa [SymValCtx.insideLoanShr] using hns₀) he
    exact ⟨.box C_e', by simp [SymValCtx.plug, SymValCtx.extract?, h1]⟩
  | borrowMut ℓ_m C_i ih =>
    intro C_e he; cases C_e <;> simp [SymValCtx.plug, SymValCtx.extract?] at he
    rename_i ℓ_e _
    rcases he with ⟨rfl, he⟩
    obtain ⟨C_e', h1⟩ := ih (by simpa [SymValCtx.insideLoanShr] using hns₀) he
    exact ⟨.borrowMut ℓ_e C_e', by simp [SymValCtx.plug, SymValCtx.extract?, h1]⟩
  | tuple pre C_i post ih =>
    intro C_e he; cases C_e <;> simp [SymValCtx.plug, SymValCtx.extract?, Option.bind_eq_some_iff] at he
    rcases he with ⟨mid, hsp, hex⟩
    obtain ⟨p₁, q₁, C_sub', _, hsp', hex'⟩ :=
      csdi_plug_list_preserves_loanShr_extract v_dst (ih (by simpa [SymValCtx.insideLoanShr] using hns₀)) hsp hex
    exact ⟨.tuple p₁ C_sub' q₁, by simp [SymValCtx.plug, SymValCtx.extract?, hsp', hex']⟩
  | variant tyId vid disc pre C_i post ih =>
    intro C_e he; cases C_e <;> simp [SymValCtx.plug, SymValCtx.extract?, Option.bind_eq_some_iff] at he
    rename_i tyId' vid' disc' _ _ _
    rcases he with ⟨⟨⟨rfl, rfl⟩, rfl⟩, mid, hsp, hex⟩
    obtain ⟨p₁, q₁, C_sub', _, hsp', hex'⟩ :=
      csdi_plug_list_preserves_loanShr_extract v_dst (ih (by simpa [SymValCtx.insideLoanShr] using hns₀)) hsp hex
    exact ⟨.variant tyId' vid' disc' p₁ C_sub' q₁, by simp [SymValCtx.plug, SymValCtx.extract?, hsp', hex']⟩
  | array elemTy pre C_i post ih =>
    intro C_e he; cases C_e <;> simp [SymValCtx.plug, SymValCtx.extract?, Option.bind_eq_some_iff] at he
    rename_i elemTy' _ _ _
    rcases he with ⟨rfl, mid, hsp, hex⟩
    obtain ⟨p₁, q₁, C_sub', _, hsp', hex'⟩ :=
      csdi_plug_list_preserves_loanShr_extract v_dst (ih (by simpa [SymValCtx.insideLoanShr] using hns₀)) hsp hex
    exact ⟨.array elemTy' p₁ C_sub' q₁, by simp [SymValCtx.plug, SymValCtx.extract?, hsp', hex']⟩
  | slice elemTy pre C_i post ih =>
    intro C_e he; cases C_e <;> simp [SymValCtx.plug, SymValCtx.extract?, Option.bind_eq_some_iff] at he
    rename_i elemTy' _ _ _
    rcases he with ⟨rfl, mid, hsp, hex⟩
    obtain ⟨p₁, q₁, C_sub', _, hsp', hex'⟩ :=
      csdi_plug_list_preserves_loanShr_extract v_dst (ih (by simpa [SymValCtx.insideLoanShr] using hns₀)) hsp hex
    exact ⟨.slice elemTy' p₁ C_sub' q₁, by simp [SymValCtx.plug, SymValCtx.extract?, hsp', hex']⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Transport all non-local/non-bdp components of the **20-conjunct** Phase-2 `CharonStateInterpBody`
    across a `.localHole x C` no-loan/no-symB write `Ω₁ → Ω₂`, supporting both single-step
    updates (`csdi_reassemble_stateInterp_localHole_noLB`) and two-step local-slot updates
    (`Ω_tmp → Ω₁ → Ω₂` in `csdi_shallowBoxDrop_exec`). -/
private theorem csdi_rest_step_localHole_noLB
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) {Ω₁ Ω₂ : SymState} (env_exec : SymExecEnv sc.ctx)
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB_free : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {anonTy? : LLBC.Unnamed → Option SymTy}
    {anonApp? : LLBC.Unnamed → Option TyApp}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs_free : AbsId → List AbsEntryFrac} {complSyms : List SymId}
    {llbcAnon : LLBC.Unnamed → LLBCVal} {slotRes : SlotResMap sc.ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx sc.ctx GF}
    {edges : List (HandoffEdge sc.ctx GF)} {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {placePin : BackSlotKey → List MrPlace}
    {callShrBag : CallShrWandsBag T GF Eff pc S L γt}
    {localShrSide : LocalShrSidecar T GF Eff pc sc.env γt}
    {absShrSide : AbsShrSidecar T GF Eff pc sc.env γt}
    {extShrRetired : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)}
    {extPinHook : CharonExtPinHook T GF sc}
    {x : LocalId} {C : SymValCtx} {v_old v_new : SymVal}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω₁)
    (hns : C.insideLoanShr = false)
    (hread : (SymHole.localHole x C).read? Ω₁ = some v_old)
    (holdLB : v_old.hasNoLoansOrBorrows = true)
    (hnewLB : v_new.hasNoLoansOrBorrows = true)
    (hnewSymB : v_new.hasNoSymB = true)
    (hwrite : (SymHole.localHole x C).write? Ω₁ v_new = some Ω₂)
    (hinj₁ : ExtRootLoanMapInj sc.ext Ω₁ sc.sglob L)
    (hwire₁ : CharonWireCoherent Ω₁ env_exec.innerOrigin ectx)
    (ledger₁ : LocalShrLoanLedger T GF Eff pc sc.env L Γ Γ_symB S γt Ω₁ F_loc F_anon F_abs complSyms)
    (absLedger₁ : AbsShrLoanLedger T GF Eff pc sc.env L Γ_symB S γt Ω₁ F_loc F_anon F_abs shrReqs complSyms callShrBag.cancelledFracSym)
    (statRes₁ : StaticShrLoanReserve T GF Eff pc sc.sglob S L γt (Ω₁.crateStaticView sc.sglobSig))
    (dynStatRes₁ : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig S L γt env_exec.vals Ω₁)
    (hpin₁ : AllShrRefLoansPinned Ω₁ Γ_symB S L (ledger₁.entries.map (·.snap)) complSyms)
    (huns₁ : UnsizeReadyInv sc.ctx slotRes L U Ω₁)
    (hqret₁ : ∀ e ∈ ledger₁.entries, e.q_ret.isSome = true)
    (hlocSide₁ : localShrSide.Covers ledger₁ (some callShrBag.addrPins))
    (habsSide₁ : absShrSide.Covers (absLedger₁.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some callShrBag.addrPins))
    (hfAbsFree₁ : CallShrWandsBag.fAbsFreeCoherent Ω₁ F_abs F_abs_free callShrBag)
    (hextP₁ : extPinHook Ω₁ L S slotRes U edges ectx F_abs shrReqs extShrRetired) :
    let F_loc₂ := fun y => if y = x then (F_loc x).plugCtx C BorShrFracMap.empty else F_loc y
    (ExtRootLoanMapInj sc.ext Ω₂ sc.sglob L ∧
      CharonWireCoherent Ω₂ env_exec.innerOrigin ectx ∧
      UnsizeReadyInv sc.ctx slotRes L U Ω₂ ∧
      CallShrWandsBag.fAbsFreeCoherent Ω₂ F_abs F_abs_free callShrBag ∧
      extPinHook Ω₂ L S slotRes U edges ectx F_abs shrReqs extShrRetired) ∧
    (OwnAnonSlots sc.env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω₁ -∗
      OwnAnonPolyVals sc.env γt anonTy? anonApp? llbcAnon Ω₁ -∗
      AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U
        sc.opaqueAdts sc.sglobSig anonTy? placePin Ω₁ env_exec anonApp? llbcAnon -∗
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L Γ Γ_symB S γt
        slotRes U ectx edges F_abs Ω₁ env_exec -∗
      InterpAbsShrDagEager sc.env L Γ Γ_symB_free S γt shrReqs F_abs_free Ω₁ -∗
      ledger₁.inv -∗ absLedger₁.inv -∗ statRes₁.inv -∗ dynStatRes₁.inv -∗
      ∃ (ledger₂ : LocalShrLoanLedger T GF Eff pc sc.env L Γ Γ_symB S γt Ω₂ F_loc₂ F_anon F_abs complSyms)
        (absLedger₂ : AbsShrLoanLedger T GF Eff pc sc.env L Γ_symB S γt Ω₂ F_loc₂ F_anon F_abs shrReqs complSyms callShrBag.cancelledFracSym)
        (statRes₂ : StaticShrLoanReserve T GF Eff pc sc.sglob S L γt (Ω₂.crateStaticView sc.sglobSig))
        (dynStatRes₂ : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sc.sglobSig S L γt env_exec.vals Ω₂),
        ⌜AllShrRefLoansPinned Ω₂ Γ_symB S L (ledger₂.entries.map (·.snap)) complSyms ∧
          (∀ e ∈ ledger₂.entries, e.q_ret.isSome = true) ∧
          localShrSide.Covers ledger₂ (some callShrBag.addrPins) ∧
          absShrSide.Covers (absLedger₂.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
            (some callShrBag.addrPins)⌝ ∗
        OwnAnonSlots sc.env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω₂ ∗
        OwnAnonPolyVals sc.env γt anonTy? anonApp? llbcAnon Ω₂ ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U
          sc.opaqueAdts sc.sglobSig anonTy? placePin Ω₂ env_exec anonApp? llbcAnon ∗
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs L Γ Γ_symB S γt
          slotRes U ectx edges F_abs Ω₂ env_exec ∗
        InterpAbsShrDagEager sc.env L Γ Γ_symB_free S γt shrReqs F_abs_free Ω₂ ∗
        ledger₂.inv ∗ absLedger₂.inv ∗ statRes₂.inv ∗ dynStatRes₂.inv) := by
  intro F_loc₂
  have hrd0 := hread
  have hwr0 := hwrite
  have hvwf_old : ValWF krate false v_old := PartialStateWF_read?_hole hwf₁.partialWF hread
  have holdLB_p : v_old.hasLoans = false ∧ v_old.hasBorrows = false := by
    simpa [SymVal.hasNoLoansOrBorrows] using holdLB
  have hnewLB_p : v_new.hasLoans = false ∧ v_new.hasBorrows = false := by
    simpa [SymVal.hasNoLoansOrBorrows] using hnewLB
  have holdSymB : v_old.hasNoSymB = true :=
    (cspi_valWF_noBorrows_imp_hasNoSymB hvwf_old).resolve_right (by simp [holdLB_p.2])
  have hx_eq : Ω₁.getLocal? x = some (.live (C.plug v_old)) ∧ Ω₂ = Ω₁.setLocal x (.live (C.plug v_new)) := by
    simp only [SymHole.read?, SymHole.write?] at hread hwrite
    cases hx : Ω₁.getLocal? x <;> simp [hx] at hread hwrite
    rename_i s; cases s <;> simp at hread hwrite
    rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    rcases hwrite with ⟨_, rfl⟩
    exact ⟨rfl, rfl⟩
  rcases hx_eq with ⟨hx₁, rfl⟩
  have hinv := cspi_plug_noLB_shr_invariance (ownsSnap := S.ownsSnapFn) (L := L) (Γ_symB := Γ_symB)
    C (F_loc x) hns holdLB holdSymB hnewLB hnewSymB
  have hinv_sym := fun ℓ_v => (cspi_plug_noLB_shr_invariance
    (ownsSnap := fun ℓ => S.ownsSnapFn (L ℓ)) (L := id) (Γ_symB := Γ_symB)
    C (F_loc x) hns holdLB holdSymB hnewLB hnewSymB).1 ℓ_v
  have hhost_shr_iff : ∀ ℓ,
      SymHoleHostedLoanShr (Ω₁.setLocal x (.live (C.plug v_new))) ℓ ↔ SymHoleHostedLoanShr Ω₁ ℓ := by
    intro ℓ; constructor <;> rintro ⟨⟨y, Cy⟩ | ⟨u, Cu⟩, sn, hr⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr
        obtain ⟨C₁, sn₁, h1⟩ := (hinv.2.2.2.2 ℓ).mp ⟨Cy, sn, hr⟩
        exact ⟨.localHole y C₁, sn₁, by simp [SymHole.read?, hx₁, h1]⟩
      · exact ⟨.localHole y Cy, sn, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] using hr⟩
    · exact ⟨.anonHole u Cu, sn, hr⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymHole.read?, hx₁] at hr
        obtain ⟨C₁, sn₁, h1⟩ := (hinv.2.2.2.2 ℓ).mpr ⟨Cy, sn, hr⟩
        exact ⟨.localHole y C₁, sn₁, by simp [SymHole.read?, SymState.getLocal?_setLocal_self, h1]⟩
      · exact ⟨.localHole y Cy, sn, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] using hr⟩
    · exact ⟨.anonHole u Cu, sn, hr⟩
  have hhost_mut_iff : ∀ ℓ,
      SymHoleHostedLoanMut (Ω₁.setLocal x (.live (C.plug v_new))) ℓ ↔ SymHoleHostedLoanMut Ω₁ ℓ := by
    intro ℓ; constructor <;> rintro ⟨⟨y, Cy⟩ | ⟨u, Cu⟩, ty_m, hr⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr
        obtain ⟨C₁, h1⟩ := cspi_hasLoanMutAt_iff_extract.mp ((hinv.2.2.2.1 ℓ ty_m).mp (cspi_hasLoanMutAt_iff_extract.mpr ⟨Cy, hr⟩))
        exact ⟨.localHole y C₁, ty_m, by simp [SymHole.read?, hx₁, h1]⟩
      · exact ⟨.localHole y Cy, ty_m, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] using hr⟩
    · exact ⟨.anonHole u Cu, ty_m, hr⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymHole.read?, hx₁] at hr
        obtain ⟨C₁, h1⟩ := cspi_hasLoanMutAt_iff_extract.mp ((hinv.2.2.2.1 ℓ ty_m).mpr (cspi_hasLoanMutAt_iff_extract.mpr ⟨Cy, hr⟩))
        exact ⟨.localHole y C₁, ty_m, by simp [SymHole.read?, SymState.getLocal?_setLocal_self, h1]⟩
      · exact ⟨.localHole y Cy, ty_m, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] using hr⟩
    · exact ⟨.anonHole u Cu, ty_m, hr⟩
  have hbm_sub : ∀ ℓ, (C.plug v_new).containsBorrowMut ℓ = true → (C.plug v_old).containsBorrowMut ℓ = true := by
    intro ℓ hc
    have hno_bm : ∀ w : SymVal, w.hasBorrows = false → w.containsBorrowMut ℓ = false := by
      intro w hw; induction w using SymVal.ind with
      | borrowMut _ _ _ => simp [SymVal.hasBorrows] at hw
      | box _ ih | loanShr _ _ ih => simpa [SymVal.containsBorrowMut] using ih (by simpa [SymVal.hasBorrows] using hw)
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies] at hw
        simp only [SymVal.containsBorrowMut, List.any_eq_false, List.mem_attach, true_implies]
        intro ⟨f, hf⟩; simp [ih f hf (Bool.eq_false_iff.mpr (hw ⟨f, hf⟩))]
      | _ => simp [SymVal.containsBorrowMut]
    have hn_bm := hno_bm v_new hnewLB_p.2
    suffices ∀ C₀ : SymValCtx, (C₀.plug v_new).containsBorrowMut ℓ = true →
        (C₀.plug v_old).containsBorrowMut ℓ = true from this C hc
    intro C₀ hc; induction C₀ with
    | hole => rw [SymValCtx.plug, hn_bm] at hc; cases hc
    | box _ ih | loanShr _ _ ih =>
      simpa [SymValCtx.plug, SymVal.containsBorrowMut] using ih (by simpa [SymValCtx.plug, SymVal.containsBorrowMut] using hc)
    | borrowMut ℓ' _ ih =>
      simp only [SymValCtx.plug, SymVal.containsBorrowMut, Bool.or_eq_true] at hc ⊢
      exact hc.imp_right ih
    | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
      simp only [SymValCtx.plug, SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and,
        Subtype.exists, List.mem_append, List.mem_cons] at hc ⊢
      rcases hc with ⟨f, h1 | rfl | h2, hcf⟩
      · exact ⟨f, Or.inl h1, hcf⟩
      · exact ⟨_, Or.inr (Or.inl rfl), ih hcf⟩
      · exact ⟨f, Or.inr (Or.inr h2), hcf⟩
  have hextMut_sub : ∀ ℓ,
      ExtMutInState sc.ext (Ω₁.setLocal x (.live (C.plug v_new))) ℓ →
      ExtMutInState sc.ext Ω₁ ℓ := by
    rintro ℓ ⟨hm, ⟨y, vy, hy, hvy⟩ | han | hab⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
        subst hy; exact ⟨hm, Or.inl ⟨y, C.plug v_old, hx₁, hbm_sub ℓ hvy⟩⟩
      · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy
        exact ⟨hm, Or.inl ⟨y, vy, hy, hvy⟩⟩
    · exact ⟨hm, Or.inr (Or.inl han)⟩
    · exact ⟨hm, Or.inr (Or.inr hab)⟩
  have hroot_sub : ∀ ℓ,
      IsExtPhysicalRootLoan sc.ext (Ω₁.setLocal x (.live (C.plug v_new))) sc.sglob ℓ →
      IsExtPhysicalRootLoan sc.ext Ω₁ sc.sglob ℓ := by
    rintro ℓ (hs | hst | hm | he)
    · exact Or.inl ((hhost_shr_iff ℓ).mp hs)
    · exact Or.inr (Or.inl hst)
    · exact Or.inr (Or.inr (Or.inl ((hhost_mut_iff ℓ).mp hm)))
    · exact Or.inr (Or.inr (Or.inr (hextMut_sub ℓ he)))
  have hinj₂ : ExtRootLoanMapInj sc.ext (Ω₁.setLocal x (.live (C.plug v_new))) sc.sglob L :=
    { staticId := hinj₁.staticId
      rootInj := fun ℓ₁ ℓ₂ h1 h2 heq => hinj₁.rootInj ℓ₁ ℓ₂ (hroot_sub ℓ₁ h1) (hroot_sub ℓ₂ h2) heq
      nonStaticDisj := fun ℓ hns₀ eg heg =>
        hinj₁.nonStaticDisj ℓ
          (hns₀.elim (fun h1 => Or.inl ((hhost_shr_iff ℓ).mp h1))
            (fun h23 => Or.inr (h23.imp (hhost_mut_iff ℓ).mp (hextMut_sub ℓ)))) eg heg
      symAbsPhysDisj := fun ℓ₁ ℓ₂ hs ha =>
        hinj₁.symAbsPhysDisj ℓ₁ ℓ₂ ((hhost_shr_iff ℓ₁).mp hs) ha }
  have hphys_eq : ∀ ℓ_phys,
      stateShrFracSumPhys S.ownsSnapFn sc.env.krate (Ω₁.setLocal x (.live (C.plug v_new)))
        Γ_symB L F_loc₂ F_anon F_abs ℓ_phys complSyms =
      stateShrFracSumPhys S.ownsSnapFn sc.env.krate Ω₁
        Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms := by
    intro ℓ_phys; unfold stateShrFracSumPhys; congr 1; congr 1; congr 1
    have hp1 := cspi_extTreeMap_insert_some_perm Ω₁.locals (.live (C.plug v_new)) hx₁
    have hp2 := cspi_extTreeMap_erase_cons_perm Ω₁.locals hx₁
    dsimp only [SymState.setLocal]
    rw [os_rat_perm_sum_eq (hp1.map _), os_rat_perm_sum_eq (hp2.map _)]
    simp only [List.map_cons, List.sum_cons, F_loc₂, ↓reduceIte, (hinv.1 ℓ_phys).1, (hinv.1 ℓ_phys).2.2]
    congr 1; refine os_rat_sum_eq (Ω₁.locals.erase x).toList _ _ fun ⟨y, s⟩ hm => ?_
    have hne : y ≠ x := fun heq => by
      subst heq; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
    simp [hne]
  have hsym_eq : ∀ ℓ_v,
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) sc.env.krate (Ω₁.setLocal x (.live (C.plug v_new)))
        Γ_symB F_loc₂ F_anon F_abs ℓ_v complSyms =
      stateShrFracSumSym (fun ℓ => S.ownsSnapFn (L ℓ)) sc.env.krate Ω₁
        Γ_symB F_loc F_anon F_abs ℓ_v complSyms := by
    intro ℓ_v; unfold stateShrFracSumSym stateShrFracSumPhys; congr 1; congr 1; congr 1
    have hp1 := cspi_extTreeMap_insert_some_perm Ω₁.locals (.live (C.plug v_new)) hx₁
    have hp2 := cspi_extTreeMap_erase_cons_perm Ω₁.locals hx₁
    dsimp only [SymState.setLocal]
    rw [os_rat_perm_sum_eq (hp1.map _), os_rat_perm_sum_eq (hp2.map _)]
    simp only [List.map_cons, List.sum_cons, F_loc₂, ↓reduceIte, (hinv_sym ℓ_v).1, (hinv_sym ℓ_v).2.2]
    congr 1; refine os_rat_sum_eq (Ω₁.locals.erase x).toList _ _ fun ⟨y, s⟩ hm => ?_
    have hne : y ≠ x := fun heq => by
      subst heq; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
    simp [hne]
  have hres_eq : ∀ ℓ_v,
      stateResOnlyFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) (Ω₁.setLocal x (.live (C.plug v_new)))
        id F_loc₂ F_anon F_abs ℓ_v =
      stateResOnlyFracSum (fun ℓ => S.ownsSnapFn (L ℓ)) Ω₁ id F_loc F_anon F_abs ℓ_v := by
    intro ℓ_v; unfold stateResOnlyFracSum; congr 1; congr 1
    have hp1 := cspi_extTreeMap_insert_some_perm Ω₁.locals (.live (C.plug v_new)) hx₁
    have hp2 := cspi_extTreeMap_erase_cons_perm Ω₁.locals hx₁
    dsimp only [SymState.setLocal]
    rw [os_rat_perm_sum_eq (hp1.map _), os_rat_perm_sum_eq (hp2.map _)]
    simp only [List.map_cons, List.sum_cons, F_loc₂, ↓reduceIte, (hinv_sym ℓ_v).2.1]
    congr 1; refine os_rat_sum_eq (Ω₁.locals.erase x).toList _ _ fun ⟨y, s⟩ hm => ?_
    have hne : y ≠ x := fun heq => by
      subst heq; rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm; simp at hm
    simp [hne]
  have hcontainShr_iff : ∀ ℓ_r,
      SymStateContainsBorrowShr (Ω₁.setLocal x (.live (C.plug v_new))) ℓ_r ↔ SymStateContainsBorrowShr Ω₁ ℓ_r := by
    intro ℓ_r; constructor <;> rintro (⟨y, vy, hy, hvy⟩ | han | hab)
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
        subst hy; exact Or.inl ⟨y, C.plug v_old, hx₁, ((hinv.2.1 ℓ_r).2.2).mp hvy⟩
      · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
    · exact Or.inr (Or.inl han)
    · exact Or.inr (Or.inr hab)
    · by_cases hyx : y = x
      · subst hyx; rw [hx₁] at hy; injection hy with h; injection h with h; subst h
        exact Or.inl ⟨y, C.plug v_new, SymState.getLocal?_setLocal_self _ _ _, ((hinv.2.1 ℓ_r).2.2).mpr hvy⟩
      · exact Or.inl ⟨y, vy, by simpa [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] using hy, hvy⟩
    · exact Or.inr (Or.inl han)
    · exact Or.inr (Or.inr hab)
  have hshadow_tr : ∀ ℓ_root ℓ_phys,
      RootShrShadowed sc.env.krate S.ownsSnapFn Ω₁ Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms →
      RootShrShadowed sc.env.krate S.ownsSnapFn (Ω₁.setLocal x (.live (C.plug v_new)))
        Γ_symB L F_loc₂ F_anon F_abs ℓ_root ℓ_phys complSyms := by
    intro ℓ_root ℓ_phys ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩
    refine ⟨⟨fun y vy hy => ?_, fun u vu hu => (ha u vu hu).imp_right (hcontainShr_iff ℓ_root).mpr,
        fun A hA => (hab A hA).imp_right (hcontainShr_iff ℓ_root).mpr,
        hcp.imp_right (hcontainShr_iff ℓ_root).mpr⟩,
      ⟨fun ℓ_v hne hL => by rw [hsym_eq ℓ_v]; exact (hs ℓ_v hne hL).imp_right (hcontainShr_iff ℓ_root).mpr,
       fun ℓ_v hne hL => by rw [hres_eq ℓ_v]; exact hr ℓ_v hne hL⟩⟩
    by_cases hyx : y = x
    · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
      subst hy
      have hz := hinv.1 ℓ_phys
      have h0 := (hl y (C.plug v_old) hx₁).imp_right (hcontainShr_iff ℓ_root).mpr
      simpa only [F_loc₂, ↓reduceIte, hz.1, hz.2.2] using h0
    · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy
      exact (hl y vy hy).imp_right (hcontainShr_iff ℓ_root).mpr
  have hwire₂ : CharonWireCoherent (Ω₁.setLocal x (.live (C.plug v_new))) env_exec.innerOrigin ectx :=
    CharonWireCoherent.perm (Ω₁ := Ω₁) (Ω₂ := Ω₁.setLocal x (.live (C.plug v_new))) List.Perm.rfl hwire₁
  have hloanMutAt_iff : ∀ ℓ ty_m,
      hasLoanMutAt (Ω₁.setLocal x (.live (C.plug v_new))) ℓ ty_m ↔ hasLoanMutAt Ω₁ ℓ ty_m := by
    intro ℓ ty_m; constructor <;> rintro (⟨y, vy, hy, hvy⟩ | han | hab)
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
        subst hy; exact Or.inl ⟨y, C.plug v_old, hx₁, (hinv.2.2.2.1 ℓ ty_m).mp hvy⟩
      · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
    · exact Or.inr (Or.inl han)
    · exact Or.inr (Or.inr hab)
    · by_cases hyx : y = x
      · subst hyx; rw [hx₁] at hy; injection hy with h; injection h with h; subst h
        exact Or.inl ⟨y, C.plug v_new, SymState.getLocal?_setLocal_self _ _ _, (hinv.2.2.2.1 ℓ ty_m).mpr hvy⟩
      · exact Or.inl ⟨y, vy, by simpa [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] using hy, hvy⟩
    · exact Or.inr (Or.inl han)
    · exact Or.inr (Or.inr hab)
  have hallLoans_sub : ∀ ℓ ∈ (Ω₁.setLocal x (.live (C.plug v_new))).allLoans, ℓ ∈ Ω₁.allLoans := by
    intro ℓ hm; rw [mem_allLoans_iff_containsLoan] at hm ⊢
    rcases hm with ⟨y, vy, hy, hvy⟩ | han | hab | hst
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
        subst hy; rw [csdi_plug_noLB_containsLoan_eq holdLB hnewLB C ℓ] at hvy
        exact Or.inl ⟨y, C.plug v_old, hx₁, hvy⟩
      · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
    · exact Or.inr (Or.inl han)
    · exact Or.inr (Or.inr (Or.inl hab))
    · exact Or.inr (Or.inr (Or.inr hst))
  have huns₂ : UnsizeReadyInv sc.ctx slotRes L U (Ω₁.setLocal x (.live (C.plug v_new))) :=
    ⟨fun ℓ e₁ e₂ len ⟨hm, ℓa, ea, la, hmL, hL⟩ =>
      huns₁.1 ℓ e₁ e₂ len ⟨hallLoans_sub ℓ hm, ℓa, ea, la, (hloanMutAt_iff ℓa _).mp hmL, hL⟩,
     fun ℓa ea la hmL => huns₁.2.1 ℓa ea la ((hloanMutAt_iff ℓa _).mp hmL),
     fun ℓ ea la n hmL => huns₁.2.2.1 ℓ ea la n ((hloanMutAt_iff ℓ _).mp hmL),
     fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ h1 h2 =>
      huns₁.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ ((hloanMutAt_iff ℓ₁ _).mp h1) ((hloanMutAt_iff ℓ₂ _).mp h2)⟩
  have hfind_tr : ∀ ℓ t₁ snap,
      findLoanShr? Ω₁ ℓ = some t₁ → t₁.isHoleTarget = true →
      t₁.read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t₂, findLoanShr? (Ω₁.setLocal x (.live (C.plug v_new))) ℓ = some t₂ ∧
        t₂.isHoleTarget = true ∧
        t₂.read? (Ω₁.setLocal x (.live (C.plug v_new))) = some (.loanShr ℓ snap) :=
    cspi_findLoanShr_preserves_snap_of_noLoans_write (h := .localHole x C) hns
      hrd0 holdLB_p.1 hnewLB_p.1 hwr0
  have hev_tr : ∀ {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env_exec.vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω₁.setLocal x (.live (C.plug v_new))) env_exec.vals v τ a :=
    cspi_evalSymVal_congr_loanShr_pres hfind_tr (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
  obtain ⟨ledger₂, hLedTrans, hsn_eq, hled_entries⟩ := cspi_localLedger_transport (Γ₂ := Γ)
    (Ω₂ := Ω₁.setLocal x (.live (C.plug v_new))) (F_loc₂ := F_loc₂) (F_anon₂ := F_anon) ledger₁
    (fun e _ =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, F_snap := e.F_snap
        ownSnapRel := e.ownSnapRel
        hosted := by
          rcases e.hosted with ⟨⟨y, Cy⟩ | ⟨w, Cw⟩, hr_r⟩
          · by_cases hyx : y = x
            · subst hyx; simp only [SymHole.read?, hx₁] at hr_r
              obtain ⟨Cy', h1⟩ := csdi_plug_preserves_loanShr_extract v_new holdLB_p.1 e.ℓ_root e.snap C hns hr_r
              exact ⟨.localHole y Cy', by simp [SymHole.read?, SymState.getLocal?_setLocal_self, h1]⟩
            · simp only [SymHole.read?] at hr_r
              exact ⟨.localHole y Cy, by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr_r⟩
          · exact ⟨.anonHole w Cw, hr_r⟩
        hL := e.hL, hS := e.hS
        hsum := by rw [hphys_eq e.ℓ_phys]; exact e.hsum
        hshadow := hshadow_tr e.ℓ_root e.ℓ_phys e.hshadow
        unshareWand := e.unshareWand
        ownSnapToFrac := e.ownSnapToFrac })
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun ℓ h => (hhost_shr_iff ℓ).mp h)
  obtain ⟨absLedger₂, hAbsTrans, habs_entries⟩ := absLedger₁.transport_congr_full
    (L₂ := L) (Γ_symB₂ := Γ_symB) (S₂ := S) (Ω₂ := Ω₁.setLocal x (.live (C.plug v_new)))
    (F_loc₂ := F_loc₂) (F_anon₂ := F_anon) (F_abs₂ := F_abs) (shrReqs₂ := shrReqs)
    (complSyms₂ := complSyms) (cancelledSym₂ := callShrBag.cancelledFracSym)
    (fun _ h => h) (fun e _ => e.hL) (fun e _ => e.hS) (fun e _ _ => e.hosted) (fun e _ => e.hq_tot)
    (fun e _ => congrArg (· + callShrBag.cancelledFracSym e.ℓ_root) (hsym_eq e.ℓ_root))
  have hpin₂ : AllShrRefLoansPinned (Ω₁.setLocal x (.live (C.plug v_new))) Γ_symB S L
      (ledger₂.entries.map (·.snap)) complSyms := by
    refine ⟨fun y vy hy ℓ hlr => ?_, hpin₁.2.1, hpin₁.2.2.1, fun σ e hc hg => ?_, hsn_eq ▸ hpin₁.2.2.2.2⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
        subst hy; rw [(hinv.2.1 ℓ).1, (hinv.2.1 ℓ).2.1] at hlr; exact hpin₁.1 y (C.plug v_old) hx₁ ℓ hlr
      · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy; exact hpin₁.1 y vy hy ℓ hlr
    · refine hpin₁.2.2.2.1 σ e (hc.imp_left fun hs => ?_) hg
      rcases hs with ⟨y, vy, hy, hvy⟩ | han | hab
      · by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
          subst hy; rw [hinv.2.2.1 σ] at hvy; exact Or.inl ⟨y, C.plug v_old, hx₁, hvy⟩
        · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
      · exact Or.inr (Or.inl han)
      · exact Or.inr (Or.inr hab)
  have hqret₂ : ∀ e ∈ ledger₂.entries, e.q_ret.isSome = true := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := hled_entries e' he'
    exact hqret₁ e he
  have hlocSide₂ : localShrSide.Covers ledger₂ (some callShrBag.addrPins) :=
    hlocSide₁.transport_ledger fun e' he' => by
      obtain ⟨e, he, rfl⟩ := hled_entries e' he'
      exact ⟨e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have habsSide₂ : absShrSide.Covers (absLedger₂.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some callShrBag.addrPins) := by
    refine ⟨fun p hp => ?_, habsSide₁.2⟩
    simp only [List.mem_map] at hp
    rcases hp with ⟨e', he', rfl⟩
    obtain ⟨e, he, h1, h2, h3, h4, _⟩ := habs_entries e' he'
    rw [h1, h2, h3, h4]
    exact habsSide₁.1 (e.aid, e.ℓ_root, e.ℓ_phys, e.pin) (List.mem_map_of_mem he)
  have hfAbsFree₂ : CallShrWandsBag.fAbsFreeCoherent (Ω₁.setLocal x (.live (C.plug v_new))) F_abs F_abs_free callShrBag := by
    have hwand_eq : ∀ ws, CallShrWandsBag.WandListWf (Ω₁.setLocal x (.live (C.plug v_new))) ws callShrBag.relays ↔
        CallShrWandsBag.WandListWf Ω₁ ws callShrBag.relays := fun ws => by
      induction ws with
      | nil => exact Iff.rfl
      | cons _ _ ih => unfold CallShrWandsBag.WandListWf; rw [ih]; rfl
    refine ⟨hfAbsFree₁.1, ⟨hfAbsFree₁.2.1.1, fun r hr =>
        ⟨fun hc => (hfAbsFree₁.2.1.2 r hr).1
          ((mem_allLoans_iff_containsLoan _ _).mp (hallLoans_sub r.ℓ_root ((mem_allLoans_iff_containsLoan _ _).mpr hc))),
         (hfAbsFree₁.2.1.2 r hr).2⟩⟩,
      hfAbsFree₁.2.2.1, (hwand_eq callShrBag.wands).mpr hfAbsFree₁.2.2.2⟩
  have hextP₂ : extPinHook (Ω₁.setLocal x (.live (C.plug v_new))) L S slotRes U edges ectx F_abs shrReqs extShrRetired :=
    csdi_extPin_of_abs_staticLoans_eq hstab (Ω₁ := Ω₁) (Ω₂ := Ω₁.setLocal x (.live (C.plug v_new)))
      rfl rfl L S slotRes U edges ectx F_abs shrReqs extShrRetired hextP₁
  let statRes₂ : StaticShrLoanReserve T GF Eff pc sc.sglob S L γt
      ((Ω₁.setLocal x (.live (C.plug v_new))).crateStaticView sc.sglobSig) :=
    { entries := statRes₁.entries
      nodupLoans := statRes₁.nodupLoans
      staticL := statRes₁.staticL
      inView := statRes₁.inView
      covers := fun ℓ ty h => statRes₁.covers ℓ ty h }
  refine ⟨⟨hinj₂, hwire₂, huns₂, hfAbsFree₂, hextP₂⟩, ?_⟩
  iintro Han Hpoly HanMut Hdag Hshr Hled Habs Hstat Hdyn
  obtain ⟨dynStatRes₂, hDynTrans⟩ := dynStatRes₁.transport_congr
    (vals₂ := env_exec.vals) (Ω₂ := Ω₁.setLocal x (.live (C.plug v_new))) (hstatUniq := dynStatRes₁.statUniq)
    (fun _ _ h _ => h) (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => e.hstat)
  iexists ledger₂, absLedger₂, statRes₂, dynStatRes₂
  isplitr; · ipureintro; exact ⟨hpin₂, hqret₂, hlocSide₂, habsSide₂⟩
  isplitl [Han]; · { irevert Han; unfold OwnAnonSlots; dsimp only [SymState.setLocal]; iintro Han; iexact Han }
  isplitl [Hpoly]; · { irevert Hpoly; unfold OwnAnonPolyVals; dsimp only [SymState.setLocal]; iintro Hpoly; iexact Hpoly }
  isplitl [HanMut]
  · iapply (AnonMutPayloads_congr_eval sc.env sc.ctx sc.bridge γt U sc.opaqueAdts sc.sglobSig anonTy?
      (fun _ _ => rfl) (fun _ _ _ => .rfl) (fun _ _ _ hev => hev_tr hev)
      (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl) rfl anonApp? llbcAnon)
    iexact HanMut
  isplitl [Hdag]
  · irevert Hdag; unfold InterpAbsDag; dsimp only [SymState.setLocal]
    iintro ⟨%⟨hwc_d, hwe_d, hEnv_d, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
    have hmut_d' : MutLoanSlotTyCoherent sc.env L U (Ω₁.setLocal x (.live (C.plug v_new))) :=
      fun A₁ hA₁ e₁ he₁ ℓ v he hv => by
        obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut_d A₁ hA₁ e₁ he₁ ℓ v he hv
        refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty ((hloanMutAt_iff ℓ ty).mp hty)⟩
        unfold loanMutEraseTyCompat at hcomp ⊢
        simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
        refine ⟨⟨fun ⟨y, sy⟩ hy => ?_, hcomp.1.2⟩, hcomp.2⟩
        have hy' := ((Ω₁.setLocal x (.live (C.plug v_new))).getLocal?_eq_some_iff_mem_toList y sy).mpr hy
        by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy'; subst hy'
          have hc0 := hcomp.1.1 (y, .live (C.plug v_old)) ((Ω₁.getLocal?_eq_some_iff_mem_toList y _).mp hx₁)
          dsimp only at hc0 ⊢
          exact (cspi_valLoanMutCompat_plug_noLoans holdLB_p.1 hnewLB_p.1 C).mpr hc0
        · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy'
          exact hcomp.1.1 (y, sy) ((Ω₁.getLocal?_eq_some_iff_mem_toList y sy).mp hy')
    have hno_symBTy : ∀ {σ τ} {w : SymVal}, w.hasNoSymB = true → ¬ symValContainsSymBTy σ τ w := by
      intro σ τ w hw hc; induction hc with
      | symB => simp [SymVal.hasNoSymB] at hw
      | box _ ih | borrowMut _ ih | loanShr _ ih => exact ih (by simpa [SymVal.hasNoSymB] using hw)
      | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
        simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies,
          Bool.not_eq_false] at hw
        exact ih (hw ⟨_, hm⟩)
    have hplug_symBTy : ∀ {σ τ} (C₀ : SymValCtx),
        symValContainsSymBTy σ τ (C₀.plug v_new) → symValContainsSymBTy σ τ (C₀.plug v_old) := by
      intro σ τ C₀ hc; induction C₀ with
      | hole => exact False.elim (hno_symBTy hnewSymB hc)
      | box _ ih => cases hc with | box h1 => exact .box (ih h1)
      | borrowMut _ _ ih => cases hc with | borrowMut h1 => exact .borrowMut (ih h1)
      | loanShr _ _ ih => cases hc with | loanShr h1 => exact .loanShr (ih h1)
      | tuple pre _ post ih =>
        cases hc with | tuple hm h1 =>
          rw [List.mem_append, List.mem_cons] at hm; rcases hm with hm1 | rfl | hm2
          · exact .tuple (List.mem_append_left _ hm1) h1
          · exact .tuple (List.mem_append_right _ (.head _)) (ih h1)
          · exact .tuple (List.mem_append_right _ (.tail _ hm2)) h1
      | variant _ _ _ pre _ post ih =>
        cases hc with | variant hm h1 =>
          rw [List.mem_append, List.mem_cons] at hm; rcases hm with hm1 | rfl | hm2
          · exact .variant (List.mem_append_left _ hm1) h1
          · exact .variant (List.mem_append_right _ (.head _)) (ih h1)
          · exact .variant (List.mem_append_right _ (.tail _ hm2)) h1
      | array _ pre _ post ih =>
        cases hc with | array hm h1 =>
          rw [List.mem_append, List.mem_cons] at hm; rcases hm with hm1 | rfl | hm2
          · exact .array (List.mem_append_left _ hm1) h1
          · exact .array (List.mem_append_right _ (.head _)) (ih h1)
          · exact .array (List.mem_append_right _ (.tail _ hm2)) h1
      | slice _ pre _ post ih =>
        cases hc with | slice hm h1 =>
          rw [List.mem_append, List.mem_cons] at hm; rcases hm with hm1 | rfl | hm2
          · exact .slice (List.mem_append_left _ hm1) h1
          · exact .slice (List.mem_append_right _ (.head _)) (ih h1)
          · exact .slice (List.mem_append_right _ (.tail _ hm2)) h1
    have hcoh_d' : ProjSlotTyCoherent (Ω₁.setLocal x (.live (C.plug v_new))) := fun σ r τ₁ τ₂ h1 h2 => by
      have hsub_p : ∀ τ, SymStateProjTyAt (Ω₁.setLocal x (.live (C.plug v_new))) σ r τ →
          SymStateProjTyAt Ω₁ σ r τ := by
        rintro τ (hab | ⟨⟨y, vy, hy, hvy⟩ | han | hab, hreg⟩)
        · exact Or.inl hab
        · by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
            subst hy; exact Or.inr ⟨Or.inl ⟨y, C.plug v_old, hx₁, hplug_symBTy C hvy⟩, hreg⟩
          · rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hyx)] at hy
            exact Or.inr ⟨Or.inl ⟨y, vy, hy, hvy⟩, hreg⟩
        · exact Or.inr ⟨Or.inr (Or.inl han), hreg⟩
        · exact Or.inr ⟨Or.inr (Or.inr hab), hreg⟩
      exact hcoh_d σ r τ₁ τ₂ (hsub_p τ₁ h1) (hsub_p τ₂ h2)
    isplitr
    · ipureintro
      exact ⟨hwc_d, hwe_d, hEnv_d, hcoh_d', hmut_d', hsr_d.mono_active hallLoans_sub, hfr_d,
        fun ℓ hm => hio_d ℓ (hallLoans_sub ℓ hm), hwu_d, hru_d⟩
    · iexact HdagL
  isplitl [Hshr]; · { irevert Hshr; unfold InterpAbsShrDagEager SymState.AbsIdFresh SymState.containsAbsId; dsimp only [SymState.setLocal]; iintro Hshr; iexact Hshr }
  isplitl [Hled]; · iapply hLedTrans; iexact Hled
  isplitl [Habs]; · iapply hAbsTrans; iexact Habs
  isplitl [Hstat]; · { irevert Hstat; unfold StaticShrLoanReserve.inv; dsimp only [statRes₂]; iintro Hstat; iexact Hstat }
  iapply hDynTrans; iexact Hdyn

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Single-step **20-conjunct** `CharonStateInterp` re-assembly across `(SymHole.localHole x C).write?`
    on no-loan/no-symB values, preserving Conjunct #20 (`CharonExtRetInv wit.callShrBag.relays
    wit.extShrRetired wit.ectx`) by `rfl`. -/
private theorem csdi_reassemble_stateInterp_localHole_noLB
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (γt : LLBCThreadId) (γf : GName) (fr' : StackFrame (BasicMem T))
    {Ω₁ Ω₂ : SymState} (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω₁ env_exec)
    {extPinHook : CharonExtPinHook T GF sc}
    {x : LocalId} {C : SymValCtx} {v_old v_new : SymVal}
    {llbcLoc' : LocalId → LLBCVal}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω₁)
    (hwf₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂)
    (hcoh₂ : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω₂ wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hleaf₂ : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω₂ wit.Γ wit.Γ_symB wit.vals_symB env_exec)
    (hns : C.insideLoanShr = false)
    (hread : (SymHole.localHole x C).read? Ω₁ = some v_old)
    (holdLB : v_old.hasNoLoansOrBorrows = true)
    (hnewLB : v_new.hasNoLoansOrBorrows = true)
    (hnewSymB : v_new.hasNoSymB = true)
    (hwrite : (SymHole.localHole x C).write? Ω₁ v_new = some Ω₂)
    (hinj₁ : ExtRootLoanMapInj sc.ext Ω₁ sc.sglob wit.L)
    (hwire₁ : CharonWireCoherent Ω₁ env_exec.innerOrigin wit.ectx)
    (hpin₁ : AllShrRefLoansPinned Ω₁ wit.Γ_symB wit.S wit.L (wit.ledger.entries.map (·.snap)) wit.complSyms)
    (huns₁ : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω₁)
    (hqret₁ : ∀ e ∈ wit.ledger.entries, e.q_ret.isSome = true)
    (hlocSide₁ : wit.localShrSide.Covers wit.ledger (some wit.callShrBag.addrPins))
    (habsSide₁ : wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins))
    (hsymBFree₁ : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free wit.callShrBag)
    (hfAbsFree₁ : CallShrWandsBag.fAbsFreeCoherent Ω₁ wit.F_abs wit.F_abs_free wit.callShrBag)
    (hextP₁ : extPinHook Ω₁ wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired) :
    let F_loc₂ := fun y => if y = x then (wit.F_loc x).plugCtx C BorShrFracMap.empty else wit.F_loc y
    sc.sglob.inv -∗
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr'
      sc.localTy? sc.localPty? sc.argCount F_loc₂ sc.dropRoot? llbcLoc' Ω₂ -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω₁ -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω₁ -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env_exec wit.anonApp? wit.llbcAnon -∗
    BoxDerefPtrCoherence sc.env fr' sc.localPty? llbcLoc' wit.llbcAnon Ω₂ -∗
    InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω₁ env_exec -∗
    InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt wit.shrReqs wit.F_abs_free Ω₁ -∗
    wit.callShrBag.inv -∗
    wit.ledger.inv -∗ wit.absLedger.inv -∗ wit.statRes.inv -∗ wit.dynStatRes.inv -∗
    ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S γt wit.complSyms -∗
    LoanPlaceBounds T wit.loanTy? -∗
    CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx -∗
    CharonStateInterp sc γt γf fr' Ω₂ env_exec extPinHook := by
  intro F_loc₂
  obtain ⟨⟨hinj₂, hwire₂, huns₂, hfAbsFree₂, hextP₂⟩, hstep⟩ :=
    csdi_rest_step_localHole_noLB γt env_exec hstab hwf₁ hns hread holdLB hnewLB hnewSymB hwrite
      hinj₁ hwire₁ wit.ledger wit.absLedger wit.statRes wit.dynStatRes
      hpin₁ huns₁ hqret₁ hlocSide₁ habsSide₁ hfAbsFree₁ hextP₁
  iintro #Hsglob Hloc Han Hpoly HanMut #Hbdp Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp #Hlb Hret
  icases hstep $$ Han Hpoly HanMut Hdag Hshr Hled Habs Hstat Hdyn with
    ⟨%ledger₂, %absLedger₂, %statRes₂, %dynStatRes₂, %⟨hpin₂, hqret₂, hlocSide₂, habsSide₂⟩,
      Han₂, Hpoly₂, HanMut₂, Hdag₂, Hshr₂, Hled₂, Habs₂, Hstat₂, Hdyn₂⟩
  let wit₂ : CharonStateWit sc γt Ω₂ env_exec :=
    { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB, S := wit.S
      anonTy? := wit.anonTy?, anonApp? := wit.anonApp?
      F_loc := F_loc₂, F_anon := wit.F_anon, F_abs := wit.F_abs
      complSyms := wit.complSyms, llbcLoc := llbcLoc', llbcAnon := wit.llbcAnon
      slotRes := wit.slotRes, U := wit.U, ectx := wit.ectx, edges := wit.edges
      shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?
      ledger := ledger₂
      callShrBag := wit.callShrBag, callShrBagRetPinned := wit.callShrBagRetPinned
      callShrBagParkedPinned := wit.callShrBagParkedPinned
      callShrSubpinsPinned := wit.callShrSubpinsPinned
      absLedger := absLedger₂, statRes := statRes₂
      dynStatRes := dynStatRes₂, extShrRetired := wit.extShrRetired
      localShrSide := wit.localShrSide, absShrSide := wit.absShrSide
      placePin := wit.placePin, slotResWit := wit.slotResWit
      Γ_symB_free := wit.Γ_symB_free, F_abs_free := wit.F_abs_free
      extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
  iapply (CharonStateInterp_intro wit₂)
  unfold CharonStateInterpBody
  isplitr; · ipureintro; exact hwf₂
  isplitr; · ipureintro; exact hcoh₂
  isplitr; · ipureintro; exact hinj₂
  isplitr
  · ipureintro
    exact ⟨hwire₂, hpin₂, huns₂, hleaf₂, hqret₂, hlocSide₂, habsSide₂, hsymBFree₁, hfAbsFree₂, hextP₂⟩
  iframe Hsglob Hloc Han₂ Hpoly₂ HanMut₂ Hbdp Hdag₂ Hshr₂ Hbag Hled₂ Habs₂ Hstat₂ Hdyn₂ Hcomp Hlb Hret

private theorem csdi_move_noLB_simInv_gen_lupd
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (fr : StackFrame (BasicMem T))
    {Ω_pl Ω' : SymState} (env₁ : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {h : SymHole} {v : SymVal} {τ : SymTy}
    (hmatch : symPlaceMatchesPlace pl sp = true)
    (hbnd : PlaceBoundsOk Ω_pl sp) (hres : ResolvePlace Ω_pl sp h)
    (hbox : noAliasedBoxDerefPtr Ω_pl sp = true ∨
      ∃ s, τ = .scalar s ∧ semValMatchesErasedTy krate sc.opaqueAdts v (.scalar s) = true)
    (hnotInShr : h.insideLoanShr = false)
    (hread : h.read? Ω_pl = some v) (hnoLoans : v.hasLoans = false) (hnoBor : v.hasBorrows = false)
    (hty : placeSymTy? krate sc.ctx.aliasFuel pl = some τ)
    (hwrite : h.write? Ω_pl (.bot τ) = some Ω') :
    CharonSimInv sc ci TermPost extPin fr Ω_pl env₁ extPinHook ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (CharonSimInv sc ci TermPost extPin fr Ω' env₁ extPinHook) := by
  have hisLoc : h.isLocal = true := ResolvePlace.isLocal hres
  cases h with
  | anonHole _ _ => simp [SymHole.isLocal] at hisLoc
  | localHole x C =>
    have hnsC : C.insideLoanShr = false := hnotInShr
    have holdLB : v.hasNoLoansOrBorrows = true := by
      simp [SymVal.hasNoLoansOrBorrows, hnoLoans, hnoBor]
    have hbotLB : (SymVal.bot τ).hasNoLoansOrBorrows = true := by
      simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]
    unfold CharonSimInv
    iintro ⟨%hNoUb, Hst, Hpool, Hext⟩
    icases (CharonStateInterp_unfold sc ci.γt ci.γf fr Ω_pl env₁ extPinHook).1 $$ Hst with ⟨%wit, Hbody⟩
    irevert Hbody; unfold CharonStateInterpBody
    iintro ⟨%hwf₁, %hcoh₁, %hinj₁,
      %⟨hwire₁, hpin₁, huns₁, hleaf₁, hqret₁, hlocSide₁, habsSide₁, hsymBFree₁, hfAbsFree₁, hextP₁⟩,
      #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, Hshr, Hbag,
      Hled, Habs, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
    have hwf₂ := cspi_stateWF_hole_write_bot hwf₁ hread holdLB hwrite
    have hbotSymB : (SymVal.bot τ).hasNoSymB = true := by simp [SymVal.hasNoSymB]
    have hbotNoSym : ∀ σ, (SymVal.bot τ).containsSym σ = false :=
      fun _ => by simp [SymVal.containsSym]
    have hcoh₂ := cspi_symEnvCoherence_after_plain_write (h := .localHole x C) hwf₁ hnsC hread holdLB hbotLB
      hbotNoSym hwrite hcoh₁
    have hleaf₂ := cspi_symBLeafCoherent_after_plain_write (sc := sc) (h := .localHole x C) hwf₁ hnsC hread holdLB hbotLB
      hbotNoSym hwrite hleaf₁
    ihave Hfoc := hwf.exprWf.localHole_focus_wf fr Ω_pl wit.L wit.Γ wit.Γ_symB wit.S
      wit.F_loc wit.llbcLoc wit.llbcAnon wit.loanTy?
      pl sp x C v τ ci.γt ci.γf ci.entryMask hwf₁ hmatch hbnd hres hbox hnsC hread hty
      $$ [Hloc]
    · iframe Hsglob Hloc Hbdp Hlb
    iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hfoc
      [Han Hpoly Hpool Hext HanonMut Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hret]
    iintro ⟨%p_mr, %t_sub, %rty_sub, %v_sub, %P_pl_ctx,
      %⟨hc_sub, htr_sub, hnc_sub, hres_sub, hsz_sub, _, _, hv_or⟩,
      #_Hinb, #_Hpin, HP_ctx, Hown_sub, _Hfrac_sub, Hclose_loc⟩
    ihave Huninit := cspi_ownPlace_to_uninit hwf.hFuel hwf.hDeinit ci.γt
      htr_sub hnc_sub hres_sub hsz_sub (hv_or hnoLoans) $$ Hown_sub
    ihave Hown_bot := (hwf.exprWf.compat_ownPlace_bot_iff hc_sub hres_sub hsz_sub ci.γt p_mr).mpr $$ Huninit
    ihave Hfrac_bot : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt
        BorShrFracMap.empty (.bot τ) τ .bot $$ []
    · iapply (OwnValLoanFrac_bot_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt BorShrFracMap.empty τ τ .bot).mpr
      ipureintro; rfl
    ihave Hclosed := Hclose_loc $$ %Ω' %(.bot τ) %(.bot) %wit.Γ %BorShrFracMap.empty [] HP_ctx Hown_bot Hfrac_bot
    · ipureintro
      exact ⟨hwrite, (fun _ h => by simp [boxDerefPtrPlacesInVal] at h), (fun _ _ h => by cases h),
        (fun _ _ _ hb => hb), (fun _ _ => rfl), (fun _ _ _ _ _ _ => rfl)⟩
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$
      [Han Hpoly Hpool Hext HanonMut Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hret] Hclosed
    iintro ⟨%llbcLoc₂, Hloc₂, #Hbdp₂⟩
    ihave Hst₂ := csdi_reassemble_stateInterp_localHole_noLB ci.γt ci.γf fr env₁ wit
      hstab hwf₁ hwf₂ hcoh₂ hleaf₂ hnsC hread holdLB hbotLB hbotSymB hwrite
      hinj₁ hwire₁ hpin₁ huns₁ hqret₁ hlocSide₁ habsSide₁ hsymBFree₁ hfAbsFree₁ hextP₁
      $$ Hsglob Hloc₂ Han Hpoly HanonMut Hbdp₂ Hdag Hshr Hbag Hled Habs Hstat Hdyn Hcomp Hlb Hret
    isplitr; · ipureintro; exact hNoUb
    iframe Hst₂ Hpool Hext

private theorem csdi_move_noLB_simInv_lupd
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (fr : StackFrame (BasicMem T))
    {Ω_pl Ω' : SymState} (env₁ : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {h : SymHole} {v : SymVal} {τ : SymTy}
    (hmatch : symPlaceMatchesPlace pl sp = true)
    (hbnd : PlaceBoundsOk Ω_pl sp) (hres : ResolvePlace Ω_pl sp h)
    (hbox : noAliasedBoxDerefPtr Ω_pl sp = true) (hnotInShr : h.insideLoanShr = false)
    (hread : h.read? Ω_pl = some v) (hnoLoans : v.hasLoans = false) (hnoBor : v.hasBorrows = false)
    (hty : placeSymTy? krate sc.ctx.aliasFuel pl = some τ)
    (hwrite : h.write? Ω_pl (.bot τ) = some Ω') :
    CharonSimInv sc ci TermPost extPin fr Ω_pl env₁ extPinHook ⊢@{IProp GF}
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (CharonSimInv sc ci TermPost extPin fr Ω' env₁ extPinHook) :=
  csdi_move_noLB_simInv_gen_lupd hwf hstab fr env₁ hmatch hbnd hres (Or.inl hbox) hnotInShr
    hread hnoLoans hnoBor hty hwrite

private theorem csdi_evalPlaceAndUsizeAtRange_simInv_itree_lupd
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF) {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (fr : StackFrame (BasicMem T)) :
    ∀ (n : Nat),
      (∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
         {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
         {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)},
        EvalPlaceExprAtRange krate sc.ctx sc.sglobSig sc.opaqueAdts n s₀ s₁ Ω pl sp Ω₁ it_pl →
        ∀ (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            (iprop(∃ env₁, Ψ env₁ ∗
              CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extPinHook))) ∧
      (∀ {s₀ s₁ : SymId} {Ωa Ωb : SymState} (env_a : SymExecEnv sc.ctx)
         {op : MiniRust.LLBC.Reg.Operand} {v_idx : SymVal} {τ : SymTy}
         {it_idx : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
           (SymExecEnv sc.ctx × sc.ctx.carrier τ)},
        EvalOperandAtRange krate sc.opaqueAdts sc.ctx sc.sglobSig n s₀ s₁
          Ωa op v_idx τ Ωb it_idx →
        τ = .scalar (.Integer (.Unsigned .Usize)) →
        ∀ (Ψ_op : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF),
          CharonSimInv sc ci TermPost extPin fr Ωa env_a extPinHook -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_idx env_a) Ψ_op -∗
          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            (iprop(∃ env_b a_b, Ψ_op (env_b, a_b) ∗
              CharonSimInv sc ci TermPost extPin fr Ωb env_b extPinHook))) := by
  intro n; induction n with
  | zero =>
    refine ⟨(by intro _ _ _ _ _ _ _ _ hp; exact False.elim hp), ?_⟩
    intro s₀ s₁ Ωa Ωb env_a op v_idx τ it_idx hop hτ Ψ_op
    cases hop with
    | copy _ hex | copyStatic hex | copyDynStatic hex | move _ hex => exact False.elim hex
    | constBool | constChar | constFn | constUnit | constRefGlobal | constStr | constSInt => cases hτ
    | constUInt _ uty m ty u _ =>
      iintro Hsim Hwp; rw [wpWith_pure]
      iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
      imod Hwp with Hψ; imodintro
      iexists env_a, (cast (sc.ctx.carrier_uint uty).symm u); iframe Hψ Hsim
  | succ n ih =>
    have hpl : ∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
        {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
        {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)},
        EvalPlaceExprAtRange krate sc.ctx sc.sglobSig sc.opaqueAdts (n + 1) s₀ s₁ Ω pl sp Ω₁ it_pl →
        ∀ (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            (iprop(∃ env₁, Ψ env₁ ∗
              CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extPinHook)) := by
      intro s₀ s₁ Ω Ω₁ env_exec pl sp it_pl hp Ψ
      induction hp generalizing env_exec Ψ with
      | «local» | global =>
        iintro Hsim Hwp; rw [wpWith_pure]
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        imod Hwp with Hψ; imodintro; iexists env_exec; iframe Hψ Hsim
      | deref _ _ _ _ _ ihp | field _ _ _ _ _ _ _ ihp | ptrMetadata _ _ _ _ _ ihp =>
        exact ihp env_exec Ψ
      | index _hbase hidx _hnat ihp =>
        rename_i it_idx
        iintro Hsim Hwp
        ihave Hwp1 := wpWith_bind_inv _ _ _ $$ Hwp
        ihave H1 := ihp env_exec
          (fun env₁ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let (env₂, _) ← it_idx env₁; pure env₂) Ψ) $$ Hsim Hwp1
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ H1
        iintro ⟨%env₁, Hwp2, Hsim₁⟩
        ihave Hwp2' := wpWith_bind_inv _ _ _ $$ Hwp2
        ihave H2 := ih.2 env₁ hidx rfl
          (fun (env₂, _) => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure env₂) Ψ) $$ Hsim₁ Hwp2'
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ H2
        iintro ⟨%env₂, %_, Hwp3, Hsim₂⟩
        dsimp only; rw [wpWith_pure]
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        imod Hwp3 with Hψ; imodintro
        iexists env₂; iframe Hψ Hsim₂
      | subslice _hbase hfrom hto _hf _ht ihp =>
        rename_i it_from it_to
        iintro Hsim Hwp
        ihave Hwp1 := wpWith_bind_inv _ _ _ $$ Hwp
        ihave H1 := ihp env_exec
          (fun env₁ => wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do let (env₂, _) ← it_from env₁; let (env₃, _) ← it_to env₂; pure env₃) Ψ) $$ Hsim Hwp1
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ H1
        iintro ⟨%env₁, Hwp2, Hsim₁⟩
        ihave Hwp2' := wpWith_bind_inv _ _ _ $$ Hwp2
        ihave H2 := ih.2 env₁ hfrom rfl
          (fun (env₂, _) => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let (env₃, _) ← it_to env₂; pure env₃) Ψ) $$ Hsim₁ Hwp2'
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ H2
        iintro ⟨%env₂, %_, Hwp3, Hsim₂⟩
        dsimp only
        ihave Hwp3' := wpWith_bind_inv _ _ _ $$ Hwp3
        ihave H3 := ih.2 env₂ hto rfl _ $$ Hsim₂ Hwp3'
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ H3
        iintro ⟨%env₃, %_, Hwp4, Hsim₃⟩
        dsimp only; rw [wpWith_pure]
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        imod Hwp4 with Hψ; imodintro
        iexists env₃; iframe Hψ Hsim₃
    refine ⟨hpl, ?_⟩
    intro s₀ s₁ Ωa Ωb env_a op v_idx τ it_idx hop hτ Ψ_op
    cases hop with
    | copy valOf hexpr _b _r _rd _tp _nl _nm _nb _ct hrefresh _hv =>
      rename_i upd
      obtain ⟨_, hfr_c, hnot_c, hstat_c⟩ := cspi_refreshCopyValRange_laws hrefresh
      iintro Hsim Hwp
      ihave Hwp1 := wpWith_bind_inv _ _ _ $$ Hwp
      ihave Hstep1 := hpl env_a hexpr _ $$ Hsim Hwp1
      iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hstep1
      iintro ⟨%env₁, Hwp2, Hsim₁⟩
      icases CharonSimInv_extract_noUb $$ Hsim₁ with ⟨%hNoUb, Hsim₁⟩
      cases hvo : valOf env₁ with
      | none =>
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        ihave Hub := wpWith_ub_elim_of_noUb (sc.MSpecs ci.γt) TermPost hNoUb _ Ψ_op $$ Hwp2
        imod Hub with %hf
        exact False.elim hf
      | some a_b =>
        rw [wpWith_pure]
        ihave Hsim_upd := CharonSimInv_withVals_on_allSyms
          (fun σ hσ τ₀ => hnot_c env₁.vals
            (fun hm => (hfr_c σ hm).1 ((mem_allSyms_iff_containsSym Ωb σ).mp hσ)) τ₀)
          (hstat_c env₁.vals) extPinHook $$ Hsim₁
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        imod Hwp2 with Hψ; imodintro
        iexists (env₁.withVals upd), a_b; iframe Hψ Hsim_upd
    | copyStatic hexpr _b _r _ht _sg _tp _ct hfresh _hb =>
      rename_i entry σ_new
      iintro Hsim Hwp
      ihave Hwp1 := wpWith_bind_inv _ _ _ $$ Hwp
      ihave Hstep1 := hpl env_a hexpr _ $$ Hsim Hwp1
      iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hstep1
      iintro ⟨%env₁, Hwp2, Hsim₁⟩
      rw [wpWith_pure]
      ihave Hsim_ins := CharonSimInv_insertVal_of_symFresh entry.layer1 hfresh extPinHook $$ Hsim₁
      iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
      imod Hwp2 with Hψ; imodintro
      iexists (env₁.insertVal σ_new entry.symTy entry.layer1), entry.layer1; iframe Hψ Hsim_ins
    | copyDynStatic hexpr _b _r _st _ng _tp _ct hfresh _hb =>
      rename_i ℓ_d σ_new
      iintro Hsim Hwp
      ihave Hwp1 := wpWith_bind_inv _ _ _ $$ Hwp
      ihave Hstep1 := hpl env_a hexpr _ $$ Hsim Hwp1
      iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hstep1
      iintro ⟨%env₁, Hwp2, Hsim₁⟩
      icases CharonSimInv_extract_noUb $$ Hsim₁ with ⟨%hNoUb, Hsim₁⟩
      cases hst : env₁.vals.stat ℓ_d τ with
      | none =>
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        ihave Hub := wpWith_ub_elim_of_noUb (sc.MSpecs ci.γt) TermPost hNoUb _ Ψ_op $$ Hwp2
        imod Hub with %hf
        exact False.elim hf
      | some a_b =>
        rw [wpWith_pure]
        ihave Hsim_ins := CharonSimInv_insertVal_of_symFresh a_b hfresh extPinHook $$ Hsim₁
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        imod Hwp2 with Hψ; imodintro
        iexists (env₁.insertVal σ_new τ a_b), a_b; iframe Hψ Hsim_ins
    | move valOf hexpr hbounds hres _hbox hnotInShr hread hnoLoans _ _ _ hty htym hwrite _ =>
      iintro Hsim Hwp
      ihave Hwp1 := wpWith_bind_inv _ _ _ $$ Hwp
      ihave Hstep1 := hpl env_a hexpr _ $$ Hsim Hwp1
      iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hstep1
      iintro ⟨%env₁, Hwp2, Hsim₁⟩
      icases CharonSimInv_extract_noUb $$ Hsim₁ with ⟨%hNoUb, Hsim₁⟩
      icases CharonSimInv_stateWF $$ Hsim₁ with ⟨%hwf₁, Hsim₁⟩
      cases hvo : valOf env₁ with
      | none =>
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        ihave Hub := wpWith_ub_elim_of_noUb (sc.MSpecs ci.γt) TermPost hNoUb _ Ψ_op $$ Hwp2
        imod Hub with %hf
        exact False.elim hf
      | some a_b =>
        rw [wpWith_pure]
        have hvwf : ValWF krate false v_idx := PartialStateWF_read?_hole hwf₁.partialWF hread
        have htym_u : semValMatchesErasedTy krate sc.opaqueAdts v_idx (.scalar (.Integer (.Unsigned .Usize))) = true :=
          hτ ▸ htym
        have htym_v : valMatchesErasedTy krate sc.opaqueAdts v_idx (.scalar (.Integer (.Unsigned .Usize))) = true := by
          cases v_idx <;> simpa [semValMatchesErasedTy] using htym_u
        have hsc := SymVal.scalar_valMatches_hasNoLoansOrBorrows hvwf hnoLoans htym_v
        ihave Hsim' := csdi_move_noLB_simInv_gen_lupd hwf hstab fr env₁
          (symPlaceMatchesPlace_of_evalPlaceAtRange hexpr)
          hbounds hres (Or.inr ⟨.Integer (.Unsigned .Usize), hτ, htym_u⟩)
          hnotInShr hread hnoLoans hsc.2 hty hwrite $$ Hsim₁
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hsim' [Hwp2]
        iintro Hsim_out
        iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
        imod Hwp2 with Hψ; imodintro
        iexists env₁, a_b; iframe Hψ Hsim_out
    | constBool | constChar | constFn | constUnit | constRefGlobal | constStr | constSInt => cases hτ
    | constUInt _ uty m ty u _ =>
      iintro Hsim Hwp; rw [wpWith_pure]
      iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask)
      imod Hwp with Hψ; imodintro
      iexists env_a, (cast (sc.ctx.carrier_uint uty).symm u); iframe Hψ Hsim

private theorem csdi_evalPlaceExpr_itree_lupd
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (fr : StackFrame (BasicMem T))
    {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        (iprop(∃ env₁, Ψ env₁ ∗ CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extPinHook)) := by
  obtain ⟨_, _, _, n, hn⟩ := hexpr
  exact (csdi_evalPlaceAndUsizeAtRange_simInv_itree_lupd hwf ci TermPost extPin hstab fr n).1 env_exec hn Ψ

end DropInstHelpers

/-! ## Section 2: Concrete `DropPlaceOps`, `DropPlaceOpsHyp`, & `DropStateRelSoundHyp` (`M61`) -/

section DropPlaceOpsImpl

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-- Concrete `DropStateRelSoundHyp` from any `StateRelWithEnv` soundness proof over `CharonSimInv`
    (`extPinHook`-polymorphic). -/
theorem csdi_dropStateRelSoundHyp
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPinHook : CharonExtPinHook T GF sc}
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (hypRel : ∀ (fr : StackFrame (BasicMem T)) (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
      (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)),
      StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
      ∀ (Φ : SymExecEnv sc.ctx → IProp GF),
        CharonSimInv sc ci TermPost CharonExtPinInv.empty fr Ω env_exec extPinHook -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env', Φ env' ∗ CharonSimInv sc ci TermPost CharonExtPinInv.empty fr Ω' env' extPinHook)) :
    DropStateRelSoundHyp sc ctx ci TermPost extPinHook := by
  intro Ω Ω' xf fr env_exec Φ hrel
  iintro Hdrop Hwp
  ihave Hsim := csdi_simInvDrop_to_simInv hNoUb fr Ω env_exec $$ Hdrop
  ihave Hupd := hypRel fr Ω Ω' env_exec xf hrel Φ $$ Hsim Hwp
  iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
  iintro ⟨%env', Hφ, Hsim'⟩
  iexists env'
  isplitl [Hφ]; · iexact Hφ
  iapply (csdi_simInv_to_simInvDrop fr Ω' env'); iexact Hsim'

/-- **1. `DropPlaceOps.evalPlace_mention_sound`**: lockstep `EvalPlaceExpr` + `PlaceInst` (`isAddrOf = false`). -/
theorem csdi_evalPlace_mention_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                  state := .Enabled, unwind_payloads := ci.up })
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace)
    (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbnd : PlaceBoundsOk Ω₁ sp)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
    (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace)
    (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
    (∀ env₁, Ψ env₁ -∗ CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extPinHook -∗ ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
    LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask th mmPlace Φ := by
  obtain ⟨s₀, s₁, _, hexpr_r⟩ := hexpr
  subst hth
  iintro Hsim Hwp Hcont
  ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extPinHook).mpr $$ Hsim
  iapply (hwf.exprWf.placeStep_lockstep_wf [] fr Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace false Φ Ψ
    (fun habs hstat => csdi_extPin_of_abs_staticLoans_eq hstab habs hstat)
    hpl_ast hexpr_r (fun _ _ _ _ hm => nomatch hm) hbnd hpl hpi) $$ HsimP Hwp
  iintro %env₁ %wit₁ %p_mr %ty_mr _ Hψ _ HsimP₁
  ihave HsimP₁' := CharonSimInvPendingAt.toPending wit₁ $$ HsimP₁
  ihave Hsim₁ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω₁ env₁ extPinHook).mp $$ HsimP₁'
  iapply Hcont $$ %env₁ Hψ Hsim₁ %p_mr %ty_mr

/-- **2. `DropPlaceOps.dropPlace_conditional_deinit`**: lockstep `EvalPlaceExpr` (`isAddrOf = false`)
    followed by `.bot`-overwriting deinit via `csdi_move_noLB_simInv_lupd`. -/
theorem csdi_dropPlace_conditional_deinit
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                  state := .Enabled, unwind_payloads := ci.up })
    (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_pl : SymHole)
    (v : SymVal) (ty : SymTy)
    (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbnd : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlace Ω₁ sp h_pl)
    (hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (hnotInShr : h_pl.insideLoanShr = false)
    (hread : h_pl.read? Ω₁ = some v) (hnoLB : v.hasNoLoansOrBorrows = true)
    (_hnotBot : v.isBot = false) (hty : placeSymTy? krate sc.ctx.aliasFuel pl = some ty)
    (hwrite : h_pl.write? Ω₁ (.bot ty) = some Ω₂)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
    (hpi : PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mPlace mmPlace)
    (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
    (∀ env₁, Ψ env₁ -∗ CharonSimInv sc ci TermPost extPin fr Ω₂ env₁ extPinHook -∗ ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
    LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask th mmPlace Φ := by
  have hmatch : symPlaceMatchesPlace pl sp = true := symPlaceMatchesPlace_of_evalPlaceExpr hexpr
  have hnl_nb : v.hasLoans = false ∧ v.hasBorrows = false := by
    simpa [SymVal.hasNoLoansOrBorrows] using hnoLB
  obtain ⟨s₀, s₁, _, hexpr_r⟩ := hexpr
  subst hth
  iintro Hsim Hwp Hcont
  ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extPinHook).mpr $$ Hsim
  iapply (LPlaceWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
    (F₂ := ci.entryMask)
    (Φ := fun _ _ => iprop(∃ env₁, Ψ env₁ ∗ CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extPinHook)))
    $$ [HsimP Hwp] [Hcont]
  · iapply (hwf.exprWf.placeStep_lockstep_wf [] fr Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace false _ Ψ
      (fun habs hstat => csdi_extPin_of_abs_staticLoans_eq hstab habs hstat)
      hpl_ast hexpr_r (fun _ _ _ _ hm => nomatch hm) hbnd hpl hpi) $$ HsimP Hwp
    iintro %env₁ %wit₁ %p_mr %ty_mr _ Hψ _ HsimP₁
    ihave HsimP₁' := CharonSimInvPendingAt.toPending wit₁ $$ HsimP₁
    ihave Hsim₁ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω₁ env₁ extPinHook).mp $$ HsimP₁'
    iexists env₁; iframe Hψ Hsim₁
  · iintro %p_mr %ty_mr ⟨%env₁, Hψ, Hsim₁⟩
    ihave Hupd := csdi_move_noLB_simInv_lupd hwf hstab fr env₁ hmatch hbnd hres hbox hnotInShr
      hread hnl_nb.1 hnl_nb.2 hty hwrite $$ Hsim₁
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hcont] Hupd
    iintro Hsim₂
    iapply Hcont $$ %env₁ Hψ Hsim₂ %p_mr %ty_mr

/-- **3. `DropPlaceOps.dropPlace_noop_deinit`**: lockstep `EvalPlaceExpr` (`isAddrOf = true`)
    followed by `.bot`-overwriting deinit via `csdi_move_noLB_simInv_lupd`. -/
theorem csdi_dropPlace_noop_deinit
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                  state := .Enabled, unwind_payloads := ci.up })
    (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_pl : SymHole)
    (v : SymVal) (ty : SymTy)
    (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr)
    (fnPtr : MiniRust.LLBC.Reg.FnPtr) (callee : PolyCallee) (resolvedCallee : ResolvedCallee)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbnd : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlace Ω₁ sp h_pl)
    (hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (hnotInShr : h_pl.insideLoanShr = false)
    (hread : h_pl.read? Ω₁ = some v) (hnoLB : v.hasNoLoansOrBorrows = true)
    (_hnotBot : v.isBot = false) (hty : placeSymTy? krate sc.ctx.aliasFuel pl = some ty)
    (hwrite : h_pl.write? Ω₁ (.bot ty) = some Ω₂)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
    (_hfn : FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee)
    (_hresC : resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee)
    (_hnoopC : dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok false)
    (hpi : PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace mmPlace)
    (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
    (∀ env₁, Ψ env₁ -∗ CharonSimInv sc ci TermPost extPin fr Ω₂ env₁ extPinHook -∗ ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
    LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask th mmPlace Φ := by
  have hmatch : symPlaceMatchesPlace pl sp = true := symPlaceMatchesPlace_of_evalPlaceExpr hexpr
  have hnl_nb : v.hasLoans = false ∧ v.hasBorrows = false := by
    simpa [SymVal.hasNoLoansOrBorrows] using hnoLB
  obtain ⟨s₀, s₁, _, hexpr_r⟩ := hexpr
  subst hth
  iintro Hsim Hwp Hcont
  ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extPinHook).mpr $$ Hsim
  iapply (LPlaceWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
    (F₂ := ci.entryMask)
    (Φ := fun _ _ => iprop(∃ env₁, Ψ env₁ ∗ CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extPinHook)))
    $$ [HsimP Hwp] [Hcont]
  · iapply (hwf.exprWf.placeStep_lockstep_wf [] fr Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace true _ Ψ
      (fun habs hstat => csdi_extPin_of_abs_staticLoans_eq hstab habs hstat)
      hpl_ast hexpr_r (fun _ _ _ _ hm => nomatch hm) hbnd hpl hpi) $$ HsimP Hwp
    iintro %env₁ %wit₁ %p_mr %ty_mr _ Hψ _ HsimP₁
    ihave HsimP₁' := CharonSimInvPendingAt.toPending wit₁ $$ HsimP₁
    ihave Hsim₁ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω₁ env₁ extPinHook).mp $$ HsimP₁'
    iexists env₁; iframe Hψ Hsim₁
  · iintro %p_mr %ty_mr ⟨%env₁, Hψ, Hsim₁⟩
    ihave Hupd := csdi_move_noLB_simInv_lupd hwf hstab fr env₁ hmatch hbnd hres hbox hnotInShr
      hread hnl_nb.1 hnl_nb.2 hty hwrite $$ Hsim₁
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hcont] Hupd
    iintro Hsim₂
    iapply Hcont $$ %env₁ Hψ Hsim₂ %p_mr %ty_mr

private theorem csdi_simInv_elim
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {env_exec : SymExecEnv sc.ctx} :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ⊢@{IProp GF}
      iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
        CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extPinHook ∗
        NaPool ci.γt (↑unsyncN) ∗
        extPin.pinInv) := .rfl

/-- **4. `DropPlaceOps.dropPlace_noop_pure_deinit`**: polymorphic pure-drop deinit (`[P1-1]`,
    `[P0-DROP-BOXPTR]`), extracting `(a_l1, a_hi)` with `EvalSymVal` + `sc.bridge.rel` before
    deinitializing `h_pl` to `.bot ty`. -/
theorem csdi_dropPlace_noop_pure_deinit
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                  state := .Enabled, unwind_payloads := ci.up })
    (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_pl : SymHole)
    (v : SymVal) (ty : SymTy)
    (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr)
    (fnPtr : MiniRust.LLBC.Reg.FnPtr) (callee : PolyCallee) (resolvedCallee : ResolvedCallee)
    (H : HiTyRel T GF Eff pc)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbnd : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlace Ω₁ sp h_pl)
    (hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (hnotInShr : h_pl.insideLoanShr = false)
    (hread : h_pl.read? Ω₁ = some v) (hnoLB : v.hasNoLoansOrBorrows = true)
    (_hnotBot : v.isBot = false) (hty : placeSymTy? krate sc.ctx.aliasFuel pl = some ty)
    (hsrNoBot : v.srHasNoBot = true)
    (hvalMatch : valMatchesErasedTy krate sc.opaqueAdts v ty = true)
    (hnoBoxPtr : (boxDerefPtrPlacesInVal v).isEmpty = true)
    (hwrite : h_pl.write? Ω₁ (.bot ty) = some Ω₂)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
    (_hfn : FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee)
    (_hresC : resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee)
    (_hnoopC : dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok false)
    (hpi : PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace mmPlace)
    (hresH : sc.env.resolve? ty = some H)
    (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
    (∀ env₁ (a_l1 : sc.ctx.carrier ty) (a_hi : H.HiTy),
      ⌜EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v ty a_l1 ∧
        sc.bridge.rel ty H hresH a_l1 a_hi⌝ -∗
      Ψ env₁ -∗
      CharonSimInv sc ci TermPost extPin fr Ω₂ env₁ extPinHook -∗
      ∀ p_mr ty_mr, Φ p_mr ty_mr) -∗
    LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask th mmPlace Φ := by
  have hisLoc : h_pl.isLocal = true := ResolvePlace.isLocal hres
  cases h_pl with
  | anonHole _ _ => simp [SymHole.isLocal] at hisLoc
  | localHole x C =>
    have hmatch : symPlaceMatchesPlace pl sp = true := symPlaceMatchesPlace_of_evalPlaceExpr hexpr
    have hnsC : C.insideLoanShr = false := hnotInShr
    have hnl : v.hasLoans = false := by
      simp only [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hnoLB; exact hnoLB.1
    obtain ⟨s₀, s₁, _, hexpr_r⟩ := hexpr
    subst hth
    iintro Hsim Hwp Hcont
    ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extPinHook).mpr $$ Hsim
    iapply (LPlaceWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (F₂ := ci.entryMask)
      (Φ := fun _ _ => iprop(∃ env₁, Ψ env₁ ∗ CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extPinHook)))
      $$ [HsimP Hwp] [Hcont]
    · iapply (hwf.exprWf.placeStep_lockstep_wf [] fr Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace true _ Ψ
        (fun habs hstat => csdi_extPin_of_abs_staticLoans_eq hstab habs hstat)
        hpl_ast hexpr_r (fun _ _ _ _ hm => nomatch hm) hbnd hpl hpi) $$ HsimP Hwp
      iintro %env₁ %wit₁ %p_mr %ty_mr _ Hψ _ HsimP₁
      ihave HsimP₁' := CharonSimInvPendingAt.toPending wit₁ $$ HsimP₁
      ihave Hsim₁ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω₁ env₁ extPinHook).mp $$ HsimP₁'
      iexists env₁; iframe Hψ Hsim₁
    · iintro %p_mr %ty_mr ⟨%env₁, Hψ, Hsim₁⟩
      icases csdi_simInv_elim $$ Hsim₁ with ⟨%hNoUb, Hst₁, Hpool₁, Hext₁⟩
      icases (CharonStateInterp_unfold sc ci.γt ci.γf fr Ω₁ env₁ extPinHook).1 $$ Hst₁ with ⟨%wit₁, Hbody₁⟩
      irevert Hbody₁; unfold CharonStateInterpBody
      iintro ⟨%hwf₁, %hcoh₁, %hinj₁,
        %⟨hwire₁, hpin₁, huns₁, hleaf₁, hqret₁, hlocSide₁, habsSide₁, hsymBFree₁, hfAbsFree₁, hextP₁⟩,
        #Hsglob, Hloc₁, Han₁, Hpoly₁, HanMut₁, #Hbdp₁, Hdag₁, Hshr₁, Hbag₁,
        Hled₁, Habs₁, Hstat₁, Hdyn₁, Hcomp₁, #Hlb₁, Hret₁⟩
      have hvPlain : v.isPlain = true :=
        csdi_isPlain_of_valWF_noLB_noBot (PartialStateWF_read?_hole hwf₁.partialWF hread) hnoLB hsrNoBot
      ihave Hfoc := hwf.exprWf.localHole_focus_wf fr Ω₁ wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S
        wit₁.F_loc wit₁.llbcLoc wit₁.llbcAnon wit₁.loanTy?
        pl sp x C v ty ci.γt ci.γf ci.entryMask
        hwf₁ hmatch hbnd hres (Or.inl hbox) hnsC hread hty $$ [Hloc₁]
      · iframe Hsglob Hloc₁ Hbdp₁ Hlb₁
      iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hfoc
        [Han₁ Hpoly₁ Hψ Hcont Hpool₁ Hext₁ HanMut₁ Hdag₁ Hshr₁ Hbag₁ Hled₁ Habs₁ Hstat₁ Hdyn₁ Hcomp₁ Hret₁]
      iintro ⟨%p_foc, %t_sub, %rty_sub, %v_sub, %P_pl_ctx,
        %⟨hc_sub, htr_sub, hnc_sub, hres_sub, hsz_sub, _, _, hv_or⟩,
        #_Hinb, #_Hpin, HP_ctx, Hown_sub, Hfrac_old, Hclose_loc⟩
      icases hwf.exprWf.ownVal_plain_typedForEval wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S
        env₁.vals ci.γt ((wit₁.F_loc x).atCtx C) hresH hc_sub hvPlain hsrNoBot hvalMatch
        $$ [Hown_sub Hfrac_old] with ⟨%hvTyped, Hown_sub, Hfrac_old⟩
      · iframe Hown_sub Hfrac_old
      have hSyms : ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω₁ σ₀ τ₀ :=
        fun _ _ hc => csdi_symStateContainsEnvSymTy_of_readLocal hread hc
      obtain ⟨a_l1, heval⟩ := csdi_evalSymVal_total_of_plain_hole hcoh₁ hvTyped hvPlain hSyms
      icases OwnValLoanFrac_evalSymVal_to_hiOwnRel sc.opaqueAdts sc.env sc.ctx sc.bridge hwf.adtCoh
        sc.sglob sc.sglobSig Ω₁ wit₁.Γ wit₁.Γ_symB wit₁.S wit₁.L env₁ ci.γt hcoh₁
        hwf.hiBridge.eraseRes hwf.hiBridge.eraseCoh hwf.hiBridge.patternTy
        hwf.hiBridge.tupResolves hwf.hiBridge.structResolves hwf.hiBridge.enumResolves
        heval hvPlain (List.isEmpty_iff.mp hnoBoxPtr) hSyms ((wit₁.F_loc x).atCtx C) v_sub hresH
        $$ Hfrac_old with ⟨%a_hi, %hrel_br, _HownRel⟩
      ihave Huninit := cspi_ownPlace_to_uninit hwf.hFuel hwf.hDeinit ci.γt
        htr_sub hnc_sub hres_sub hsz_sub (hv_or hnl) $$ Hown_sub
      ihave Hown_bot := (hwf.exprWf.compat_ownPlace_bot_iff hc_sub hres_sub hsz_sub ci.γt p_foc).mpr $$ Huninit
      ihave Hfrac_bot : OwnValLoanFrac sc.env wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S ci.γt
          BorShrFracMap.empty (.bot ty) ty .bot $$ []
      · iapply (OwnValLoanFrac_bot_iff sc.env wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S ci.γt BorShrFracMap.empty ty ty .bot).mpr
        ipureintro; rfl
      let hv_new : SymVal := .bot ty
      have hnewLB : hv_new.hasNoLoansOrBorrows = true := by
        simp [hv_new, SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]
      have hnewSymB : hv_new.hasNoSymB = true := by simp [hv_new, SymVal.hasNoSymB]
      have hnewNoSym : ∀ σ, hv_new.containsSym σ = false :=
        fun _ => by simp [hv_new, SymVal.containsSym]
      have hwf₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂ := cspi_stateWF_hole_write_bot hwf₁ hread hnoLB hwrite
      have hcoh₂ := cspi_symEnvCoherence_after_plain_write (h := .localHole x C) hwf₁ hnsC hread hnoLB hnewLB hnewNoSym hwrite hcoh₁
      have hleaf₂ := cspi_symBLeafCoherent_after_plain_write (sc := sc) (h := .localHole x C) hwf₁ hnsC hread hnoLB hnewLB hnewNoSym hwrite hleaf₁
      ihave Hcl := Hclose_loc $$ %Ω₂ %hv_new %.bot %wit₁.Γ %BorShrFracMap.empty [] HP_ctx Hown_bot Hfrac_bot
      · ipureintro
        exact ⟨hwrite, (fun _ hm => by simp [hv_new, boxDerefPtrPlacesInVal] at hm),
          (fun _ _ h => by cases h), (fun _ _ _ hb => hb), (fun _ _ => rfl), fun _ _ _ _ _ _ => rfl⟩
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$
        [Han₁ Hpoly₁ Hψ Hcont Hpool₁ Hext₁ HanMut₁ Hdag₁ Hshr₁ Hbag₁ Hled₁ Habs₁ Hstat₁ Hdyn₁ Hcomp₁ Hret₁] Hcl
      iintro ⟨%llbcLoc₂, Hloc₂, #Hbdp₂⟩
      ihave Hst₂ := csdi_reassemble_stateInterp_localHole_noLB ci.γt ci.γf fr env₁ wit₁
        hstab hwf₁ hwf₂ hcoh₂ hleaf₂ hnsC hread hnoLB hnewLB hnewSymB hwrite
        hinj₁ hwire₁ hpin₁ huns₁ hqret₁ hlocSide₁ habsSide₁ hsymBFree₁ hfAbsFree₁ hextP₁
        $$ Hsglob Hloc₂ Han₁ Hpoly₁ HanMut₁ Hbdp₂ Hdag₁ Hshr₁ Hbag₁ Hled₁ Habs₁ Hstat₁ Hdyn₁ Hcomp₁ Hlb₁ Hret₁
      ihave Hsim₂ := CharonSimInv_intro hNoUb $$ Hst₂ Hpool₁ Hext₁
      iapply Hcont $$ %env₁ %a_l1 %a_hi %⟨heval, hrel_br⟩ Hψ Hsim₂ %p_mr %ty_mr

/-- **5. `DropPlaceOps.dropPlace_glue_focus`**: lockstep `EvalPlaceExpr` (`isAddrOf = true`) lifted
    along `Thread.ExtendsLocals th th1`, focusing `H.ownHiPlace ∗ PlaceInboundsFor H ∗ NaPool` with
    restitutable `H.deinitPlace p_mr -∗ NaPool -∗ LUpd1 ... (CharonSimInv ... Ω₂ env₁ extPinHook)`. -/
theorem csdi_dropPlace_glue_focus
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (fr : StackFrame (BasicMem T)) (th th1 : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                  state := .Enabled, unwind_payloads := ci.up })
    (hext : Thread.ExtendsLocals th th1)
    (Ω Ω₁ Ω₂ : SymState) (env_exec : SymExecEnv sc.ctx)
    (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_pl : SymHole)
    (v : SymVal) (ty : SymTy) (pt : PolyTyId) (mk : PointerMetaKind)
    (fnPtr : MiniRust.LLBC.Reg.FnPtr) (callee : PolyCallee) (resolvedCallee : ResolvedCallee)
    (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (mPlace : PolyPlaceExpr) (argPlace : PlaceExpr)
    (H : HiTyRel T GF Eff pc)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl)
    (hbnd : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlace Ω₁ sp h_pl)
    (hbox : noAliasedBoxDerefPtr Ω₁ sp = true) (hnotInShr : h_pl.insideLoanShr = false)
    (hread : h_pl.read? Ω₁ = some v) (hnoLB : v.hasNoLoansOrBorrows = true)
    (_hnotBot : v.isBot = false) (hty : placeSymTy? krate sc.ctx.aliasFuel pl = some ty)
    (hsrNoBot : v.srHasNoBot = true)
    (hvalMatch : valMatchesErasedTy krate sc.opaqueAdts v ty = true)
    (hnoBoxPtr : (boxDerefPtrPlacesInVal v).isEmpty = true)
    (hwrite : h_pl.write? Ω₁ (.bot ty) = some Ω₂)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hpl : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace)
    (htyLow : TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase pt)
    (_hfn : FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fnPtr.erase callee)
    (_hresC : resolveCalleeFull? T pc.bundle ctx.κ.monoEnv callee = .ok resolvedCallee)
    (_hneedsC : dropCalleeNeedsDropTotal? T pc.bundle ctx.κ.monoEnv callee resolvedCallee = .ok true)
    (hpi : PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv true mPlace argPlace)
    (hmk : resolveMetaKind? T pc.bundle ctx.κ.monoEnv pt = .ok mk)
    (hresH : sc.env.resolve? ty = some H)
    (Φ : MrPlace → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
    (∀ env₁ p_mr ty_mr,
      Ψ env₁ -∗
      (∃ (a_l1 : sc.ctx.carrier ty) (a_hi : H.HiTy) (v_llbc : LLBCVal),
        ⌜EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v ty a_l1 ∧
          sc.bridge.rel ty H hresH a_l1 a_hi ∧
          PlaceMetaOkFor mk p_mr ∧
          p_mr.aligned = true ∧
          p_mr.ptr.thin_pointer.addr ≠ 0 ∧
          SpecInt.inBounds p_mr.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
          validRawPtrMeta pc.env mk p_mr.ptr.metadata⌝ ∗
        H.ownHiPlace ci.γt p_mr a_hi v_llbc ∗
        PlaceInboundsFor H p_mr ∗
        NaPool ci.γt (↑unsyncN) ∗
        (H.deinitPlace p_mr -∗ NaPool ci.γt (↑unsyncN) -∗
          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            (CharonSimInv sc ci TermPost extPin fr Ω₂ env₁ extPinHook))) -∗
      Φ p_mr ty_mr) -∗
    LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ⊤ ci.entryMask ci.entryMask th1 argPlace Φ := by
  have hisLoc : h_pl.isLocal = true := ResolvePlace.isLocal hres
  cases h_pl with
  | anonHole _ _ => simp [SymHole.isLocal] at hisLoc
  | localHole x C =>
    have hmatch : symPlaceMatchesPlace pl sp = true := symPlaceMatchesPlace_of_evalPlaceExpr hexpr
    have hnsC : C.insideLoanShr = false := hnotInShr
    by_cases hex_compat :
        ∃ (vw₀ : CharonPlaceValWit T GF Eff pc) (t₀ : TyApp) (rty₀ : ResolvedTy),
          SymTyAppCompat sc.env ty t₀ ∧ TyApp.resolve? T pc ctx.κ t₀ false 64 = .ok rty₀
    · obtain ⟨vw₀, t₀, rty₀, hc₀, hres₀⟩ := hex_compat
      have hlift := (hwf.exprWf.dropGluePlace_meta_ok (vw := vw₀) (fr := fr) (Ω₁ := Ω₁) (sp := sp)
        (p_mr := { ptr := ci.caller_ret_ptr.widen none, aligned := true })
        ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask
        hext hpl htyLow hpi hmk hresH hc₀ hres₀).1 Φ
      obtain ⟨s₀, s₁, _, hexpr_r⟩ := hexpr
      iintro Hsim Hwp Hcont
      iapply hlift
      subst hth
      ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extPinHook).mpr $$ Hsim
      iapply (LPlaceWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        (F₂ := ci.entryMask)
        (Φ := fun p_mr ty_mr => iprop(∃ env₁, ∃ (wit₁ : CharonStateWit sc ci.γt Ω₁ env₁),
          Ψ env₁ ∗
          hwf.exprWf.placeStepPin ⟨wit₁.L, wit₁.S, wit₁.llbcLoc, wit₁.llbcAnon⟩ fr Ω₁ pl sp p_mr ty_mr ∗
          CharonSimInvPendingAt sc ci TermPost extPin fr Ω₁ [] env₁ wit₁ extPinHook)))
        $$ [HsimP Hwp] [Hcont]
      · iapply (hwf.exprWf.placeStep_lockstep_wf [] fr Ω Ω₁ env_exec pl sp it_pl mPlace argPlace true _ Ψ
          (fun habs hstat => csdi_extPin_of_abs_staticLoans_eq hstab habs hstat)
          hpl_ast hexpr_r (fun _ _ _ _ hm => nomatch hm) hbnd hpl hpi) $$ HsimP Hwp
        dsimp only [List.map, pushPendingAnons, List.foldl, CharonStateWit.placeValWit]
        iintro %env₁ %wit₁ %p_mr %ty_mr _ Hψ #Hpin_step HsimP₁
        iexists env₁, wit₁; iframe Hψ Hpin_step HsimP₁
      · unfold CharonSimInvPendingAt CharonStateInterpBodyPending
        dsimp only [List.map, pushPendingAnons, List.foldl]
        iintro %p_mr %ty_mr ⟨%env₁, %wit₁, Hψ, #Hpin_step,
          ⟨%hNoUb, ⟨⟨%hwf₁, %hcoh₁, %hinj₁,
            %⟨hwire₁, hpin₁, huns₁, hleaf₁, hqret₁, hlocSide₁, habsSide₁, hsymBFree₁, hfAbsFree₁, hextP₁⟩,
            #Hsglob, Hloc₁, Han₁, Hpoly₁, HanMut₁, #Hbdp₁, Hdag₁, Hshr₁, Hbag₁,
            Hled₁, Habs₁, Hstat₁, Hdyn₁, Hcomp₁, #Hlb₁, Hret₁⟩, _Hpend⟩, Hpool₁, Hext₁⟩⟩
        have hvPlain : v.isPlain = true :=
          csdi_isPlain_of_valWF_noLB_noBot (PartialStateWF_read?_hole hwf₁.partialWF hread) hnoLB hsrNoBot
        ihave Hfoc := hwf.exprWf.localHole_focus_wf fr Ω₁ wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S
          wit₁.F_loc wit₁.llbcLoc wit₁.llbcAnon wit₁.loanTy?
          pl sp x C v ty ci.γt ci.γf ci.entryMask
          hwf₁ hmatch hbnd hres (Or.inl hbox) hnsC hread hty $$ [Hloc₁]
        · iframe Hsglob Hloc₁ Hbdp₁ Hlb₁
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$
          [Han₁ Hpoly₁ Hψ Hcont Hpool₁ Hext₁ HanMut₁ Hdag₁ Hshr₁ Hbag₁ Hled₁ Habs₁ Hstat₁ Hdyn₁ Hcomp₁ Hret₁] Hfoc
        iintro ⟨%p_foc, %t_sub, %rty_sub, %v_sub, %P_pl_ctx,
          %⟨hc_sub, _, _, hres_sub, hsz_sub, _, _, _⟩,
          #Hinb, #Hpin_foc, HP_ctx, Hown_sub, Hfrac_old, Hclose_loc⟩
        ihave %⟨hp_eq, _hty_eq⟩ := hwf.exprWf.placeStepPin_agree ⟨wit₁.L, wit₁.S, wit₁.llbcLoc, wit₁.llbcAnon⟩
          fr Ω₁ pl sp p_mr ty_mr p_foc rty_sub.ty
          $$ [Hpin_step Hpin_foc]
        · iframe Hpin_step Hpin_foc
        subst hp_eq
        icases (hwf.exprWf.dropGluePlace_meta_ok (vw := ⟨wit₁.L, wit₁.S, wit₁.llbcLoc, wit₁.llbcAnon⟩) (p_mr := p_mr)
          ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask
          hext hpl htyLow hpi hmk hresH hc_sub hres_sub).2 $$ [Hinb Hpin_foc] with
          ⟨%⟨hmetaOk, hal_p, hnz_p, hinb_p, hrawMeta⟩, #HinbH⟩
        · iframe Hinb Hpin_foc
        icases hwf.exprWf.ownVal_plain_typedForEval wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S
          env₁.vals ci.γt ((wit₁.F_loc x).atCtx C) hresH hc_sub hvPlain hsrNoBot hvalMatch
          $$ [Hown_sub Hfrac_old] with ⟨%hvTyped, Hown_sub, Hfrac_old⟩
        · iframe Hown_sub Hfrac_old
        have hSyms : ∀ σ₀ τ₀, symValContainsSymTy σ₀ τ₀ v → SymStateContainsEnvSymTy Ω₁ σ₀ τ₀ :=
          fun _ _ hc => csdi_symStateContainsEnvSymTy_of_readLocal hread hc
        obtain ⟨a_l1, heval⟩ := csdi_evalSymVal_total_of_plain_hole hcoh₁ hvTyped hvPlain hSyms
        icases OwnValLoanFrac_evalSymVal_to_hiOwnRel sc.opaqueAdts sc.env sc.ctx sc.bridge hwf.adtCoh
          sc.sglob sc.sglobSig Ω₁ wit₁.Γ wit₁.Γ_symB wit₁.S wit₁.L env₁ ci.γt hcoh₁
          hwf.hiBridge.eraseRes hwf.hiBridge.eraseCoh hwf.hiBridge.patternTy
          hwf.hiBridge.tupResolves hwf.hiBridge.structResolves hwf.hiBridge.enumResolves
          heval hvPlain (List.isEmpty_iff.mp hnoBoxPtr) hSyms ((wit₁.F_loc x).atCtx C) v_sub hresH
          $$ Hfrac_old with ⟨%a_hi, %hrel_br, HownRel⟩
        have hsz_H : H.semInterp.resolvedTy.pointee.layout.isSized = true := by
          obtain ⟨rty', hres', _, hpt_eq⟩ := (hwf.exprWf.compat_hiSem_eq hc_sub hresH).1
          have hr_eq : rty_sub = rty' := by rw [hres_sub] at hres'; injection hres'
          rw [← hpt_eq, ← hr_eq]; exact hsz_sub
        have ⟨hmkHi, hdeinit_to_own⟩ := hwf.exprWf.compat_ownPlace_to_ownHiPlace hc_sub hresH hsz_H
        ihave HownHi := hmkHi ci.γt p_mr a_hi v_sub $$ [HownRel Hown_sub]
        · iframe HownRel Hown_sub
        iapply Hcont $$ %env₁ %p_mr %ty_mr Hψ
        iexists a_l1, a_hi, v_sub
        isplitr
        · ipureintro
          exact ⟨heval, hrel_br, hmetaOk, hal_p, hnz_p, hinb_p, hrawMeta⟩
        isplitl [HownHi]; · iexact HownHi
        isplitr; · iexact HinbH
        isplitl [Hpool₁]; · iexact Hpool₁
        iintro Hdeinit Hpool₂
        ihave Hown_bot_sub := hdeinit_to_own ci.γt p_mr $$ Hdeinit
        ihave Hfrac_bot : OwnValLoanFrac sc.env wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S ci.γt
            BorShrFracMap.empty (.bot ty) ty .bot $$ []
        · iapply (OwnValLoanFrac_bot_iff sc.env wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S ci.γt BorShrFracMap.empty ty ty .bot).mpr
          ipureintro; rfl
        let hv_new : SymVal := .bot ty
        have hnewLB : hv_new.hasNoLoansOrBorrows = true := by
          simp [hv_new, SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]
        have hnewSymB : hv_new.hasNoSymB = true := by simp [hv_new, SymVal.hasNoSymB]
        have hnewNoSym : ∀ σ, hv_new.containsSym σ = false :=
          fun _ => by simp [hv_new, SymVal.containsSym]
        have hwf₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂ := cspi_stateWF_hole_write_bot hwf₁ hread hnoLB hwrite
        have hcoh₂ := cspi_symEnvCoherence_after_plain_write (h := .localHole x C) hwf₁ hnsC hread hnoLB hnewLB hnewNoSym hwrite hcoh₁
        have hleaf₂ := cspi_symBLeafCoherent_after_plain_write (sc := sc) (h := .localHole x C) hwf₁ hnsC hread hnoLB hnewLB hnewNoSym hwrite hleaf₁
        ihave Hcl := Hclose_loc $$ %Ω₂ %hv_new %.bot %wit₁.Γ %BorShrFracMap.empty [] HP_ctx Hown_bot_sub Hfrac_bot
        · ipureintro
          exact ⟨hwrite, (fun _ hm => by simp [hv_new, boxDerefPtrPlacesInVal] at hm),
            (fun _ _ h => by cases h), (fun _ _ _ hb => hb), (fun _ _ => rfl), fun _ _ _ _ _ _ => rfl⟩
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$
          [Han₁ Hpoly₁ Hpool₂ Hext₁ HanMut₁ Hdag₁ Hshr₁ Hbag₁ Hled₁ Habs₁ Hstat₁ Hdyn₁ Hcomp₁ Hret₁] Hcl
        iintro ⟨%llbcLoc₂, Hloc₂, #Hbdp₂⟩
        iapply (CharonSimInv_intro hNoUb) $$
          [Hloc₂ Han₁ Hpoly₁ HanMut₁ Hdag₁ Hshr₁ Hbag₁ Hled₁ Habs₁ Hstat₁ Hdyn₁ Hcomp₁ Hret₁] Hpool₂ Hext₁
        iapply (csdi_reassemble_stateInterp_localHole_noLB ci.γt ci.γf fr env₁ wit₁
          hstab hwf₁ hwf₂ hcoh₂ hleaf₂ hnsC hread hnoLB hnewLB hnewSymB hwrite
          hinj₁ hwire₁ hpin₁ huns₁ hqret₁ hlocSide₁ habsSide₁ hsymBFree₁ hfAbsFree₁ hextP₁)
          $$ Hsglob Hloc₂ Han₁ Hpoly₁ HanMut₁ Hbdp₂ Hdag₁ Hshr₁ Hbag₁ Hled₁ Habs₁ Hstat₁ Hdyn₁ Hcomp₁ Hlb₁ Hret₁
    · iintro Hsim Hwp _Hcont
      iapply (LPlaceWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        (F₁' := ci.entryMask) (R := iprop(⌜False⌝))) $$ [Hsim Hwp] []
      · ihave Hit := csdi_evalPlaceExpr_itree_lupd hwf hstab fr env_exec hexpr Ψ $$ Hsim Hwp
        iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hit
        unfold CharonSimInv
        iintro ⟨%env₁, _Hψ, ⟨_, Hst₁, _, _⟩⟩
        icases (CharonStateInterp_unfold sc ci.γt ci.γf fr Ω₁ env₁ extPinHook).1 $$ Hst₁ with ⟨%wit₁, Hbody₁⟩
        irevert Hbody₁; unfold CharonStateInterpBody
        iintro ⟨%hwf₁, _, _, _, #Hsglob, Hloc₁, _, _, _, #Hbdp₁, _, _, _, _, _, _, _, _, #Hlb₁, _⟩
        ihave Hfoc := hwf.exprWf.localHole_focus_wf fr Ω₁ wit₁.L wit₁.Γ wit₁.Γ_symB wit₁.S
          wit₁.F_loc wit₁.llbcLoc wit₁.llbcAnon wit₁.loanTy?
          pl sp x C v ty ci.γt ci.γf ci.entryMask
          hwf₁ hmatch hbnd hres (Or.inl hbox) hnsC hread hty $$ [Hloc₁]
        · iframe Hsglob Hloc₁ Hbdp₁ Hlb₁
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hfoc
        iintro ⟨%_, %t_sub, %rty_sub, %_, %_, %⟨hc_sub, _, _, hres_sub, _, _, _, _⟩, _⟩
        ipureintro
        exact hex_compat ⟨wit₁.placeValWit, t_sub, rty_sub, hc_sub, hres_sub⟩
      · iintro %hf
        exact False.elim hf

/-- **6. `DropPlaceOps.shallowBoxDrop_exec`**: Löb-guarded (`□ ▷ ∀ fnName ... lfn_spec` and
    `▷ LUpd1 (... ∃ env_exec ...)`, `[P1-11]`) 2-statement shallow `Box::drop` AST slice execution
    via `hwf.exprWf.shallowBoxDrop_ast_exec`. -/
theorem csdi_shallowBoxDrop_exec
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook)
    (callResolvesTo : FnOperand → FnName → Prop)
    (fr : StackFrame (BasicMem T))
    (Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState)
    (tmpPl bPl destPl : MiniRust.LLBC.Reg.Place) (c : MiniRust.LLBC.Reg.Call) (uw : MiniRust.LLBC.Reg.Block)
    (rest : List _root_.MiniRust.LLBC.Statement) (post : LAstPost T GF)
    (st : AstState T ctx ci (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest))
    (sp_b sp_dest : SymPlace) (tmpLoc : LocalId)
    (it_b it_tmp it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (h_b h_tmp h_dest : SymHole) (innerTy : SymTy) (v_tmp_old v_dest_old : SymVal)
    (Φ : SymExecEnv sc.ctx → IProp GF)
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (hdropCall : isShallowBoxDropCall krate c.func = true)
    (hargs : c.args = [.Move tmpPl])
    (hb_expr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω bPl sp_b Ω_b it_b)
    (hb_bounds : PlaceBoundsOk Ω_b sp_b) (hb_res : ResolvePlace Ω_b sp_b h_b)
    (hb_box : noAliasedBoxDerefPtr Ω_b sp_b = true) (hb_notInShr : h_b.insideLoanShr = false)
    (hb_ty : placeSymTy? krate sc.ctx.aliasFuel bPl = some (.box innerTy))
    (hb_read : h_b.read? Ω_b = some (.box (.bot innerTy)))
    (htmp_expr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_b tmpPl (.ofLocal tmpLoc) Ω_tmp it_tmp)
    (htmp_bounds : PlaceBoundsOk Ω_tmp (.ofLocal tmpLoc))
    (htmp_res : ResolvePlace Ω_tmp (.ofLocal tmpLoc) h_tmp)
    (htmp_box : noAliasedBoxDerefPtr Ω_tmp (.ofLocal tmpLoc) = true)
    (htmp_notInShr : h_tmp.insideLoanShr = false)
    (htmp_ty : ∃ ρ, placeSymTy? krate sc.ctx.aliasFuel tmpPl = some (.ref ρ (.box innerTy) .Mut))
    (htmp_read : h_tmp.read? Ω_tmp = some v_tmp_old)
    (htmp_noLB : v_tmp_old.hasNoLoansOrBorrows = true)
    (hw_b : h_b.write? Ω_tmp (.bot (.box innerTy)) = some Ω₁)
    (hw_tmp : h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) = some Ω₂)
    (hdest_expr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ destPl sp_dest Ω_destPre it_dest)
    (hdest_bounds : PlaceBoundsOk Ω_destPre sp_dest)
    (hdest_res : ResolvePlace Ω_destPre sp_dest h_dest)
    (hdest_box : noAliasedBoxDerefPtr Ω_destPre sp_dest = true)
    (hdest_notInShr : h_dest.insideLoanShr = false)
    (hdest_ty : placeSymTy? krate sc.ctx.aliasFuel destPl = some .unit)
    (hdest_read : h_dest.read? Ω_destPre = some v_dest_old)
    (hdest_noLB : v_dest_old.hasNoLoansOrBorrows = true)
    (hw_dest : h_dest.write? Ω_destPre (.tuple []) = some Ω₃) :
    (□ ▷ ∀ (fnName : FnName) (mfn_sh : Function) (H_box H_in : HiTyRel T GF Eff pc) (p_b : MrPlace),
      ⌜callResolvesTo c.func fnName ∧
        pc.env.prog.functions.get fnName = some mfn_sh ∧
        sc.env.resolve? (.box innerTy) = some H_box ∧
        sc.env.resolve? innerTy = some H_in⌝ -∗
      lfn_spec pc TermPost mfn_sh
        (shallowBoxDropFnSpec pc
          H_box.semInterp.resolvedTy.pointee
          H_box.semInterp.resolvedTy.ty
          H_in.semInterp.resolvedTy.ty
          p_b)) -∗
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      (iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extPinHook ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do let env₁ ← it_b env_exec; let env₂ ← it_tmp env₁; it_dest env₂) Φ ∗
        (∀ env₃ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Φ env₃ -∗
          CharonSimInv sc ci TermPost extPin fr' Ω₃ env₃ extPinHook -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st'))) -∗
    LAstWP ctx ci TermPost ci.entryMask
      (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest) post st := by
  have hb_loc : h_b.isLocal = true := ResolvePlace.isLocal hb_res
  have htmp_loc : h_tmp = .localHole tmpLoc .hole := ResolvePlace.ofLocal_eq htmp_res
  have hd_loc : h_dest.isLocal = true := ResolvePlace.isLocal hdest_res
  have htmp_eq : Ω_b = Ω_tmp := (EvalPlaceExpr.ofLocal_eq htmp_expr).symm
  subst htmp_loc
  cases h_b with
  | anonHole _ _ => simp [SymHole.isLocal] at hb_loc
  | localHole x_b C_b =>
    cases h_dest with
    | anonHole _ _ => simp [SymHole.isLocal] at hd_loc
    | localHole x_d C_d =>
      have hns_b : C_b.insideLoanShr = false := hb_notInShr
      have hns_d : C_d.insideLoanShr = false := hdest_notInShr
      have hread_b_tmp : (SymHole.localHole x_b C_b).read? Ω_tmp = some (.box (.bot innerTy)) :=
        htmp_eq ▸ hb_read
      iintro #Hspec Hlu
      iapply (hwf.exprWf.shallowBoxDrop_ast_exec callResolvesTo fr Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃
        tmpPl bPl destPl c uw rest post ci TermPost st sp_b sp_dest tmpLoc
        x_b C_b x_d C_d innerTy v_tmp_old v_dest_old
        hth hdropCall hargs hb_bounds hb_res hb_box hns_b hb_ty hb_read
        htmp_bounds htmp_res htmp_box htmp_ty htmp_read htmp_noLB hw_b hw_tmp
        hdest_bounds hdest_res hdest_box hns_d hdest_ty hdest_read hdest_noLB hw_dest)
        $$ Hspec [Hlu]
      inext
      iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hlu
      iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
      ihave Hwp_b := wpWith_bind_inv (it_b env_exec) (fun env₁ => do let env₂ ← it_tmp env₁; it_dest env₂) Φ $$ Hwp
      ihave Hit_b := csdi_evalPlaceExpr_itree_lupd hwf hstab fr env_exec hb_expr _ $$ Hsim Hwp_b
      iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hit_b [Hk]
      iintro ⟨%env₁, Hwp_tmp_dest, Hsim_b⟩
      icases CharonSimInv_stateWF $$ Hsim_b with ⟨%hwf_b, Hsim_b⟩
      ihave Hwp_tmp := wpWith_bind_inv (it_tmp env₁) it_dest Φ $$ Hwp_tmp_dest
      ihave Hit_tmp := csdi_evalPlaceExpr_itree_lupd hwf hstab fr env₁ htmp_expr _ $$ Hsim_b Hwp_tmp
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hk] Hit_tmp
      iintro ⟨%env₂, Hwp_dest, Hsim_tmp⟩
      icases csdi_simInv_elim $$ Hsim_tmp with ⟨%hNoUb, Hst_tmp, Hpool_tmp, Hext_tmp⟩
      icases (CharonStateInterp_unfold sc ci.γt ci.γf fr Ω_tmp env₂ extPinHook).1 $$ Hst_tmp with ⟨%wit, Hbody_tmp⟩
      irevert Hbody_tmp; unfold CharonStateInterpBody
      iintro ⟨%hwf_tmp, %hcoh_tmp, %hinj_tmp,
        %⟨hwire_tmp, hpin_tmp, huns_tmp, hleaf_tmp, hqret_tmp, hlocSide_tmp, habsSide_tmp,
          hsymBFree_tmp, hfAbsFree_tmp, hextP_tmp⟩,
        #Hsglob, Hloc_tmp, Han_tmp, Hpoly_tmp, HanMut_tmp, #Hbdp_tmp, Hdag_tmp, Hshr_tmp, Hbag_tmp,
        Hled_tmp, Habs_tmp, Hstat_tmp, Hdyn_tmp, Hcomp_tmp, #Hlb_tmp, Hret_tmp⟩
      let P_frame : IProp GF := iprop(
        extPin.pinInv ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S ci.γt wit.anonTy? wit.F_anon wit.llbcAnon Ω_tmp ∗
        OwnAnonPolyVals sc.env ci.γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω_tmp ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L ci.γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω_tmp env₂ wit.anonApp? wit.llbcAnon ∗
        InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S ci.γt
          wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω_tmp env₂ ∗
        InterpAbsShrDagEager sc.env wit.L wit.Γ wit.Γ_symB_free wit.S ci.γt wit.shrReqs wit.F_abs_free Ω_tmp ∗
        wit.callShrBag.inv ∗
        wit.ledger.inv ∗ wit.absLedger.inv ∗ wit.statRes.inv ∗ wit.dynStatRes.inv ∗
        ComplSymsTokBag sc.env.krate wit.L wit.Γ_symB wit.S ci.γt wit.complSyms ∗
        CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_dest env₂) Φ ∗
        (∀ env₃ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Φ env₃ -∗ CharonSimInv sc ci TermPost extPin fr' Ω₃ env₃ extPinHook -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st'))
      iexists wit.L, wit.Γ, wit.Γ_symB, wit.S, wit.F_loc, wit.llbcLoc, wit.llbcAnon, wit.loanTy?, P_frame
      isplitr; · ipureintro; exact ⟨hwf_b, hwf_tmp⟩
      isplitr; · iexact Hsglob
      isplitl [Hloc_tmp]; · iexact Hloc_tmp
      isplitr; · iexact Hbdp_tmp
      isplitr; · iexact Hlb_tmp
      isplitl [Hpool_tmp]; · iexact Hpool_tmp
      isplitl [Hext_tmp Han_tmp Hpoly_tmp HanMut_tmp Hdag_tmp Hshr_tmp Hbag_tmp
        Hled_tmp Habs_tmp Hstat_tmp Hdyn_tmp Hcomp_tmp Hret_tmp Hwp_dest Hk]
      · dsimp only [P_frame]
        iframe Hext_tmp Han_tmp Hpoly_tmp HanMut_tmp Hdag_tmp Hshr_tmp Hbag_tmp
          Hled_tmp Habs_tmp Hstat_tmp Hdyn_tmp Hcomp_tmp Hret_tmp Hwp_dest Hk
      · iintro %fr_mid %repl_b Hloc_mid #Hbdp_mid Hpool_mid HP_f
        icases HP_f with ⟨Hext_mid, Han_mid, Hpoly_mid, HanMut_mid, Hdag_mid, Hshr_mid, Hbag_mid,
          Hled_mid, Habs_mid, Hstat_mid, Hdyn_mid, Hcomp_mid, Hret_mid, Hwp_d, Hk_d⟩
        let hv_bot_box : SymVal := .bot (.box innerTy)
        let hv_box_old : SymVal := .box (.bot innerTy)
        have hbox_old_LB : hv_box_old.hasNoLoansOrBorrows = true := by
          simp [hv_box_old, SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]
        have hbot_box_LB : hv_bot_box.hasNoLoansOrBorrows = true := by
          simp [hv_bot_box, SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]
        have hbot_box_SymB : hv_bot_box.hasNoSymB = true := by
          simp [hv_bot_box, SymVal.hasNoSymB]
        have hbot_box_NoSym : ∀ σ, hv_bot_box.containsSym σ = false :=
          fun _ => by simp [hv_bot_box, SymVal.containsSym]
        have hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω₁ :=
          cspi_stateWF_hole_write_bot hwf_tmp hread_b_tmp hbox_old_LB hw_b
        have hcoh₁ := cspi_symEnvCoherence_after_plain_write (h := .localHole x_b C_b) hwf_tmp hns_b hread_b_tmp hbox_old_LB
          hbot_box_LB hbot_box_NoSym hw_b hcoh_tmp
        have hleaf₁ := cspi_symBLeafCoherent_after_plain_write (sc := sc) (h := .localHole x_b C_b) hwf_tmp hns_b hread_b_tmp hbox_old_LB
          hbot_box_LB hbot_box_NoSym hw_b hleaf_tmp
        have htmp_old_LB₁ :
            ∃ v1, (SymHole.localHole tmpLoc .hole).read? Ω₁ = some v1 ∧ v1.hasNoLoansOrBorrows = true := by
          have hplug_noLB : ∀ C₀ : SymValCtx,
              (C₀.plug (.box (.bot innerTy))).hasNoLoansOrBorrows = true →
              (C₀.plug (.bot (.box innerTy))).hasNoLoansOrBorrows = true := by
            intro C₀; induction C₀ with
            | hole => intro _; exact hbot_box_LB
            | box _ ih =>
              intro h; simpa [SymValCtx.plug, SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using
                ih (by simpa [SymValCtx.plug, SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using h)
            | borrowMut _ _ _ =>
              intro h; simp [SymValCtx.plug, SymVal.hasNoLoansOrBorrows, SymVal.hasBorrows] at h
            | loanShr _ _ _ =>
              intro h; simp [SymValCtx.plug, SymVal.hasNoLoansOrBorrows, SymVal.hasLoans] at h
            | tuple pre C' post ih | variant _ _ _ pre C' post ih
            | array _ pre C' post ih | slice _ pre C' post ih =>
              intro h
              simp only [SymValCtx.plug, SymVal.hasNoLoansOrBorrows, Bool.and_eq_true, Bool.not_eq_true',
                SymVal.hasLoans, SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies,
                Subtype.forall, List.mem_append, List.mem_cons, Bool.not_eq_true] at h ih ⊢
              have hc' := ih ⟨h.1 _ (Or.inr (Or.inl rfl)), h.2 _ (Or.inr (Or.inl rfl))⟩
              exact ⟨fun f hf => hf.elim (fun h1 => h.1 f (Or.inl h1))
                  (fun h2 => h2.elim (fun he => he ▸ hc'.1) (fun h3 => h.1 f (Or.inr (Or.inr h3)))),
                fun f hf => hf.elim (fun h1 => h.2 f (Or.inl h1))
                  (fun h2 => h2.elim (fun he => he ▸ hc'.2) (fun h3 => h.2 f (Or.inr (Or.inr h3))))⟩
          by_cases hxt : tmpLoc = x_b
          · subst hxt
            simp only [SymHole.read?, SymHole.write?] at hw_b hread_b_tmp htmp_read ⊢
            cases hx : Ω_tmp.getLocal? tmpLoc <;> simp [hx] at hw_b hread_b_tmp htmp_read
            rename_i s; cases s <;> simp at hw_b hread_b_tmp htmp_read
            have hr_b := SymValCtx.extract?_eq_some_iff.mp hread_b_tmp
            rcases hw_b with ⟨_, rfl⟩
            simp only [SymState.getLocal?_setLocal_self, SymValCtx.extract?, Option.some.injEq]
            refine ⟨_, rfl, hplug_noLB C_b ?_⟩
            rw [← htmp_read, hr_b] at htmp_noLB; exact htmp_noLB
          · refine ⟨v_tmp_old, ?_, htmp_noLB⟩
            simp only [SymHole.write?] at hw_b
            cases hx : Ω_tmp.getLocal? x_b <;> simp [hx] at hw_b
            rename_i s; cases s <;> simp at hw_b
            rcases hw_b with ⟨_, rfl⟩
            simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxt)] using htmp_read
        obtain ⟨v_tmp1, htmp_read_real, htmp_lb1⟩ := htmp_old_LB₁
        let hv_bot_ref : SymVal := .bot (.ref .erased (.box innerTy) .Mut)
        have hbot_ref_LB : hv_bot_ref.hasNoLoansOrBorrows = true := by
          simp [hv_bot_ref, SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]
        have hbot_ref_SymB : hv_bot_ref.hasNoSymB = true := by
          simp [hv_bot_ref, SymVal.hasNoSymB]
        have hbot_ref_NoSym : ∀ σ, hv_bot_ref.containsSym σ = false :=
          fun _ => by simp [hv_bot_ref, SymVal.containsSym]
        have hns_hole : SymValCtx.hole.insideLoanShr = false := by
          simp [SymValCtx.insideLoanShr]
        have hwf₂ : StateWF krate sc.opaqueAdts sc.ext Ω₂ :=
          cspi_stateWF_hole_write_bot hwf₁ htmp_read_real htmp_lb1 hw_tmp
        have hcoh₂ := cspi_symEnvCoherence_after_plain_write (h := .localHole tmpLoc .hole) hwf₁ htmp_notInShr htmp_read_real htmp_lb1
          hbot_ref_LB hbot_ref_NoSym hw_tmp hcoh₁
        have hleaf₂ := cspi_symBLeafCoherent_after_plain_write (sc := sc) (h := .localHole tmpLoc .hole) hwf₁ htmp_notInShr htmp_read_real htmp_lb1
          hbot_ref_LB hbot_ref_NoSym hw_tmp hleaf₁
        obtain ⟨⟨hinj₁, hwire₁, huns₁, hfAbsFree₁, hextP₁⟩, hstep₁⟩ :=
          csdi_rest_step_localHole_noLB ci.γt env₂ hstab hwf_tmp hns_b hread_b_tmp
            hbox_old_LB hbot_box_LB hbot_box_SymB hw_b hinj_tmp hwire_tmp
            wit.ledger wit.absLedger wit.statRes wit.dynStatRes
            hpin_tmp huns_tmp hqret_tmp hlocSide_tmp habsSide_tmp hfAbsFree_tmp hextP_tmp
        icases hstep₁ $$ Han_mid Hpoly_mid HanMut_mid Hdag_mid Hshr_mid Hled_mid Habs_mid Hstat_mid Hdyn_mid with
          ⟨%ledger₁, %absLedger₁, %statRes₁, %dynStatRes₁, %⟨hpin₁, hqret₁, hlocSide₁, habsSide₁⟩,
            Han₁, Hpoly₁, HanMut₁, Hdag₁, Hshr₁, Hled₁, Habs₁, Hstat₁, Hdyn₁⟩
        let F_loc₁ := fun y => if y = x_b then (wit.F_loc x_b).plugCtx C_b BorShrFracMap.empty else wit.F_loc y
        let llbcLoc₁ := fun y => if y = x_b then repl_b .bot else wit.llbcLoc y
        let F_loc₂ := fun y => if y = tmpLoc then BorShrFracMap.empty else F_loc₁ y
        let llbcLoc₂ := fun y => if y = tmpLoc then .bot else llbcLoc₁ y
        have hFloc₂_eq :
            (fun y => if y = tmpLoc then (F_loc₁ tmpLoc).plugCtx .hole BorShrFracMap.empty else F_loc₁ y) = F_loc₂ := by
          funext y; by_cases hy : y = tmpLoc <;>
            simp [F_loc₂, hy, BorShrFracMap.plugCtx, BorShrFracMap.plugPath, BorShrFracMap.empty]
        obtain ⟨⟨hinj₂, hwire₂, huns₂, hfAbsFree₂, hextP₂⟩, hstep₂⟩ :=
          csdi_rest_step_localHole_noLB (F_loc := F_loc₁) ci.γt env₂ hstab hwf₁ hns_hole htmp_read_real
            htmp_lb1 hbot_ref_LB hbot_ref_SymB hw_tmp hinj₁ hwire₁
            ledger₁ absLedger₁ statRes₁ dynStatRes₁
            hpin₁ huns₁ hqret₁ hlocSide₁ habsSide₁ hfAbsFree₁ hextP₁
        rw [hFloc₂_eq] at hstep₂
        icases hstep₂ $$ Han₁ Hpoly₁ HanMut₁ Hdag₁ Hshr₁ Hled₁ Habs₁ Hstat₁ Hdyn₁ with
          ⟨%ledger₂, %absLedger₂, %statRes₂, %dynStatRes₂, %⟨hpin₂, hqret₂, hlocSide₂, habsSide₂⟩,
            Han₂, Hpoly₂, HanMut₂, Hdag₂, Hshr₂, Hled₂, Habs₂, Hstat₂, Hdyn₂⟩
        let wit₂ : CharonStateWit sc ci.γt Ω₂ env₂ :=
          { L := wit.L, Γ := wit.Γ, Γ_symB := wit.Γ_symB, vals_symB := wit.vals_symB, S := wit.S
            anonTy? := wit.anonTy?, anonApp? := wit.anonApp?
            F_loc := F_loc₂, F_anon := wit.F_anon, F_abs := wit.F_abs
            complSyms := wit.complSyms, llbcLoc := llbcLoc₂, llbcAnon := wit.llbcAnon
            slotRes := wit.slotRes, U := wit.U, ectx := wit.ectx, edges := wit.edges
            shrReqs := wit.shrReqs, shrReqsNil := wit.shrReqsNil, loanTy? := wit.loanTy?
            ledger := ledger₂
            callShrBag := wit.callShrBag, callShrBagRetPinned := wit.callShrBagRetPinned
            callShrBagParkedPinned := wit.callShrBagParkedPinned
            callShrSubpinsPinned := wit.callShrSubpinsPinned
            absLedger := absLedger₂, statRes := statRes₂
            dynStatRes := dynStatRes₂, extShrRetired := wit.extShrRetired
            localShrSide := wit.localShrSide, absShrSide := wit.absShrSide
            placePin := wit.placePin, slotResWit := wit.slotResWit
            Γ_symB_free := wit.Γ_symB_free, F_abs_free := wit.F_abs_free
            extShrLoans := wit.extShrLoans, extShrLoansSub := wit.extShrLoansSub }
        ihave Hsim₂ : CharonSimInv sc ci TermPost extPin fr_mid Ω₂ env₂ extPinHook $$
            [Hloc_mid Han₂ Hpoly₂ HanMut₂ Hdag₂ Hshr₂ Hbag_mid Hled₂ Habs₂ Hstat₂ Hdyn₂
             Hcomp_mid Hret_mid Hpool_mid Hext_mid]
        · iapply (CharonSimInv_intro hNoUb) $$
            [Hloc_mid Han₂ Hpoly₂ HanMut₂ Hdag₂ Hshr₂ Hbag_mid Hled₂ Habs₂ Hstat₂ Hdyn₂ Hcomp_mid Hret_mid]
            Hpool_mid Hext_mid
          iapply (CharonStateInterp_intro wit₂)
          unfold CharonStateInterpBody
          isplitr; · ipureintro; exact hwf₂
          isplitr; · ipureintro; exact hcoh₂
          isplitr; · ipureintro; exact hinj₂
          isplitr
          · ipureintro
            exact ⟨hwire₂, hpin₂, huns₂, hleaf₂, hqret₂, hlocSide₂, habsSide₂, hsymBFree_tmp, hfAbsFree₂, hextP₂⟩
          dsimp only [wit₂]
          iframe Hsglob Hloc_mid Han₂ Hpoly₂ HanMut₂ Hbdp_mid Hdag₂ Hshr₂ Hbag_mid
            Hled₂ Habs₂ Hstat₂ Hdyn₂ Hcomp_mid Hlb_tmp Hret_mid
        ihave Hit_dest := csdi_evalPlaceExpr_itree_lupd hwf hstab fr_mid env₂ hdest_expr Φ $$ Hsim₂ Hwp_d
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hk_d] Hit_dest
        iintro ⟨%env₃, Hφ, Hsim_d⟩
        icases csdi_simInv_elim $$ Hsim_d with ⟨%hNoUb_d, Hst_d, Hpool_d, Hext_d⟩
        icases (CharonStateInterp_unfold sc ci.γt ci.γf fr_mid Ω_destPre env₃ extPinHook).1 $$ Hst_d
          with ⟨%wit_d, Hbody_d⟩
        irevert Hbody_d; unfold CharonStateInterpBody
        iintro ⟨%hwf_d, %hcoh_d, %hinj_d,
          %⟨hwire_d, hpin_d, huns_d, hleaf_d, hqret_d, hlocSide_d, habsSide_d,
            hsymBFree_d, hfAbsFree_d, hextP_d⟩,
          #Hsglob_d, Hloc_d, Han_d, Hpoly_d, HanMut_d, #Hbdp_d, Hdag_d, Hshr_d, Hbag_d,
          Hled_d, Habs_d, Hstat_d, Hdyn_d, Hcomp_d, #Hlb_d, Hret_d⟩
        let P_frame' : IProp GF := iprop(
          Φ env₃ ∗
          extPin.pinInv ∗
          (∀ env₃' (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜Thread.SameRuntime st.th st'.th ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                         state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            Φ env₃' -∗ CharonSimInv sc ci TermPost extPin fr' Ω₃ env₃' extPinHook -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st') ∗
          OwnAnonSlots sc.env wit_d.L wit_d.Γ wit_d.Γ_symB wit_d.S ci.γt wit_d.anonTy? wit_d.F_anon wit_d.llbcAnon Ω_destPre ∗
          OwnAnonPolyVals sc.env ci.γt wit_d.anonTy? wit_d.anonApp? wit_d.llbcAnon Ω_destPre ∗
          AnonMutPayloads sc.env sc.ctx sc.bridge wit_d.L ci.γt wit_d.slotRes wit_d.U
            sc.opaqueAdts sc.sglobSig wit_d.anonTy? wit_d.placePin Ω_destPre env₃ wit_d.anonApp? wit_d.llbcAnon ∗
          InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit_d.L wit_d.Γ wit_d.Γ_symB wit_d.S ci.γt
            wit_d.slotRes wit_d.U wit_d.ectx wit_d.edges wit_d.F_abs Ω_destPre env₃ ∗
          InterpAbsShrDagEager sc.env wit_d.L wit_d.Γ wit_d.Γ_symB_free wit_d.S ci.γt wit_d.shrReqs wit_d.F_abs_free Ω_destPre ∗
          wit_d.callShrBag.inv ∗
          wit_d.ledger.inv ∗ wit_d.absLedger.inv ∗ wit_d.statRes.inv ∗ wit_d.dynStatRes.inv ∗
          ComplSymsTokBag sc.env.krate wit_d.L wit_d.Γ_symB wit_d.S ci.γt wit_d.complSyms ∗
          CharonExtRetInv wit_d.callShrBag.relays wit_d.extShrRetired wit_d.ectx)
        iexists wit_d.L, wit_d.Γ, wit_d.Γ_symB, wit_d.S, wit_d.F_loc, wit_d.llbcLoc,
          wit_d.llbcAnon, wit_d.loanTy?, P_frame'
        isplitr; · ipureintro; exact hwf_d
        isplitl [Hloc_d]; · iexact Hloc_d
        isplitr; · iexact Hbdp_d
        isplitr; · iexact Hlb_d
        isplitl [Hpool_d]; · iexact Hpool_d
        isplitl [Hφ Hext_d Hk_d Han_d Hpoly_d HanMut_d Hdag_d Hshr_d Hbag_d
          Hled_d Habs_d Hstat_d Hdyn_d Hcomp_d Hret_d]
        · dsimp only [P_frame']
          iframe Hφ Hext_d Hk_d Han_d Hpoly_d HanMut_d Hdag_d Hshr_d Hbag_d
            Hled_d Habs_d Hstat_d Hdyn_d Hcomp_d Hret_d
        · iintro %fr' %st' %repl_d %hth' Hloc₃ #Hbdp₃ Hpool₃ HP_d
          icases HP_d with ⟨Hφ', Hext₃, Hk₃, Han_d', Hpoly_d', HanMut_d', Hdag_d', Hshr_d', Hbag_d',
            Hled_d', Habs_d', Hstat_d', Hdyn_d', Hcomp_d', Hret_d'⟩
          let hv_unit : SymVal := .tuple []
          have hunit_LB : hv_unit.hasNoLoansOrBorrows = true := by
            simp [hv_unit, SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]
          have hunit_SymB : hv_unit.hasNoSymB = true := by
            simp [hv_unit, SymVal.hasNoSymB]
          have hunit_NoSym : ∀ σ, hv_unit.containsSym σ = false :=
            fun _ => by simp [hv_unit, SymVal.containsSym]
          have hwf₃ : StateWF krate sc.opaqueAdts sc.ext Ω₃ :=
            (StateWFWithPending.push_copy (pending := []) (v := .tuple []) hwf_d
              ((ValWF.tuple_iff _).mpr fun _ hm => nomatch hm)
              (by simp [SymVal.hasLoans]) (by simp [SymVal.hasMutOrResBorrows])
              (fun σ ρ => by rw [symVal_countSymBRegion_tuple]; rfl)
              (by simp [symsInVal, collectInVal_tuple])
              (fun _ hm => by simp [symsInVal, collectInVal_tuple] at hm)
              (fun _ hm => by simp [shrBorrowsInVal, collectInVal_tuple] at hm)).hole_write_in
              hdest_read hdest_noLB (by simp [SymVal.isLoanShr]) hw_dest
          have hcoh₃ := cspi_symEnvCoherence_after_plain_write (h := .localHole x_d C_d) hwf_d hns_d hdest_read hdest_noLB
            hunit_LB hunit_NoSym hw_dest hcoh_d
          have hleaf₃ := cspi_symBLeafCoherent_after_plain_write (sc := sc) (h := .localHole x_d C_d) hwf_d hns_d hdest_read hdest_noLB
            hunit_LB hunit_NoSym hw_dest hleaf_d
          ihave Hst₃ := csdi_reassemble_stateInterp_localHole_noLB ci.γt ci.γf fr' env₃ wit_d
            hstab hwf_d hwf₃ hcoh₃ hleaf₃ hns_d hdest_read hdest_noLB hunit_LB hunit_SymB hw_dest
            hinj_d hwire_d hpin_d huns_d hqret_d hlocSide_d habsSide_d hsymBFree_d hfAbsFree_d hextP_d
            $$ Hsglob_d Hloc₃ Han_d' Hpoly_d' HanMut_d' Hbdp₃ Hdag_d' Hshr_d' Hbag_d'
               Hled_d' Habs_d' Hstat_d' Hdyn_d' Hcomp_d' Hlb_d Hret_d'
          ihave Hsim₃ := CharonSimInv_intro hNoUb_d $$ Hst₃ Hpool₃ Hext₃
          iapply Hk₃ $$ %env₃ %fr' %st' %hth' Hφ' Hsim₃

/-- Concrete constructor instantiating all 6 Phase-2 methods of
    `CharonStateOps.DropPlaceOps sc ctx ci TermPost extPin extPinHook`
    purely from `hwf : CharonFunStaticWf sc ctx` & `hstab : CharonExtPinExprStable sc extPinHook`. -/
noncomputable def mkDropPlaceOps
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook) :
    DropPlaceOps sc ctx ci TermPost extPin extPinHook where
  evalPlace_mention_sound := fun fr th hth Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace
      hexpr hbnd hpl_ast hpl hpi Φ Ψ =>
    csdi_evalPlace_mention_sound hwf hstab fr th hth Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace
      hexpr hbnd hpl_ast hpl hpi Φ Ψ
  dropPlace_conditional_deinit := fun fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
      it_pl mPlace mmPlace hexpr hbnd hres hbox hnotInShr hread hnoLB hnotBot hty hwrite
      hpl_ast hpl hpi Φ Ψ =>
    csdi_dropPlace_conditional_deinit hwf hstab fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
      it_pl mPlace mmPlace hexpr hbnd hres hbox hnotInShr hread hnoLB hnotBot hty hwrite
      hpl_ast hpl hpi Φ Ψ
  dropPlace_noop_deinit := fun fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
      it_pl mPlace mmPlace fnPtr callee resolvedCallee hexpr hbnd hres hbox hnotInShr
      hread hnoLB hnotBot hty hwrite hpl_ast hpl hfn hresC hnoopC hpi Φ Ψ =>
    csdi_dropPlace_noop_deinit hwf hstab fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
      it_pl mPlace mmPlace fnPtr callee resolvedCallee hexpr hbnd hres hbox hnotInShr
      hread hnoLB hnotBot hty hwrite hpl_ast hpl hfn hresC hnoopC hpi Φ Ψ
  dropPlace_noop_pure_deinit := fun fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
      it_pl mPlace mmPlace fnPtr callee resolvedCallee H hexpr hbnd hres hbox hnotInShr
      hread hnoLB hnotBot hty hsrNoBot hvalMatch hnoBoxPtr hwrite hpl_ast hpl hfn hresC hnoopC hpi hresH Φ Ψ =>
    csdi_dropPlace_noop_pure_deinit hwf hstab fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
      it_pl mPlace mmPlace fnPtr callee resolvedCallee H hexpr hbnd hres hbox hnotInShr
      hread hnoLB hnotBot hty hsrNoBot hvalMatch hnoBoxPtr hwrite hpl_ast hpl hfn hresC hnoopC hpi hresH Φ Ψ
  dropPlace_glue_focus := fun fr th th1 hth hext Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty pt mk
      fnPtr callee resolvedCallee it_pl mPlace argPlace H hexpr hbnd hres hbox hnotInShr
      hread hnoLB hnotBot hty hsrNoBot hvalMatch hnoBoxPtr hwrite hpl_ast hpl htyLow hfn hresC hneedsC
      hpi hmk hresH Φ Ψ =>
    csdi_dropPlace_glue_focus hwf hstab fr th th1 hth hext Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty pt mk
      fnPtr callee resolvedCallee it_pl mPlace argPlace H hexpr hbnd hres hbox hnotInShr
      hread hnoLB hnotBot hty hsrNoBot hvalMatch hnoBoxPtr hwrite hpl_ast hpl htyLow hfn hresC hneedsC
      hpi hmk hresH Φ Ψ
  shallowBoxDrop_exec := fun callResolvesTo fr Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃
      tmpPl bPl destPl c uw rest post st sp_b sp_dest tmpLoc it_b it_tmp it_dest h_b h_tmp h_dest
      innerTy v_tmp_old v_dest_old Φ hth hdropCall hargs hb_expr hb_bounds hb_res hb_box
      hb_notInShr hb_ty hb_read htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty
      htmp_read htmp_noLB hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr
      hdest_ty hdest_read hdest_noLB hw_dest =>
    csdi_shallowBoxDrop_exec hwf hstab callResolvesTo fr Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃
      tmpPl bPl destPl c uw rest post st sp_b sp_dest tmpLoc it_b it_tmp it_dest h_b h_tmp h_dest
      innerTy v_tmp_old v_dest_old Φ hth hdropCall hargs hb_expr hb_bounds hb_res hb_box
      hb_notInShr hb_ty hb_read htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty
      htmp_read htmp_noLB hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr
      hdest_ty hdest_read hdest_noLB hw_dest

/-- Concrete constructor instantiating all 6 Phase-2 methods of
    `StmtSoundDrop.DropPlaceOpsHyp sc ctx ci TermPost extPinHook` under `hNoUb`. -/
noncomputable def mkDropPlaceOpsHyp
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonFunStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    {extPinHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extPinHook) :
    DropPlaceOpsHyp sc ctx ci TermPost extPinHook where
  evalPlace_mention_sound := fun fr th hth Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace
      hexpr hbnd hpl_ast hpl hpi Φ Ψ => by
    iintro Hdrop Hwp Hcont
    ihave Hsim := csdi_simInvDrop_to_simInv hNoUb fr Ω env_exec $$ Hdrop
    iapply (csdi_evalPlace_mention_sound hwf hstab fr th hth Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace
      hexpr hbnd hpl_ast hpl hpi Φ Ψ) $$ Hsim Hwp
    iintro %env₁ Hψ Hsim₁ %p_mr %ty_mr
    ihave Hdrop₁ := csdi_simInv_to_simInvDrop fr Ω₁ env₁ $$ Hsim₁
    iapply Hcont $$ %env₁ Hψ Hdrop₁ %p_mr %ty_mr
  dropPlace_conditional_deinit := fun fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
      it_pl mPlace mmPlace hexpr hbnd hres hbox hnotInShr hread hnoLB hnotBot hty hwrite
      hpl_ast hpl hpi Φ Ψ => by
    iintro Hdrop Hwp Hcont
    ihave Hsim := csdi_simInvDrop_to_simInv hNoUb fr Ω env_exec $$ Hdrop
    iapply (csdi_dropPlace_conditional_deinit hwf hstab fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
      it_pl mPlace mmPlace hexpr hbnd hres hbox hnotInShr hread hnoLB hnotBot hty hwrite
      hpl_ast hpl hpi Φ Ψ) $$ Hsim Hwp
    iintro %env₁ Hψ Hsim₂ %p_mr %ty_mr
    ihave Hdrop₂ := csdi_simInv_to_simInvDrop fr Ω₂ env₁ $$ Hsim₂
    iapply Hcont $$ %env₁ Hψ Hdrop₂ %p_mr %ty_mr
  dropPlace_noop_deinit := fun fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
      it_pl mPlace mmPlace fnPtr callee resolvedCallee hexpr hbnd hres hbox hnotInShr
      hread hnoLB hnotBot hty hwrite hpl_ast hpl hfn hresC hnoopC hpi Φ Ψ => by
    iintro Hdrop Hwp Hcont
    ihave Hsim := csdi_simInvDrop_to_simInv hNoUb fr Ω env_exec $$ Hdrop
    iapply (csdi_dropPlace_noop_deinit hwf hstab fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
      it_pl mPlace mmPlace fnPtr callee resolvedCallee hexpr hbnd hres hbox hnotInShr
      hread hnoLB hnotBot hty hwrite hpl_ast hpl hfn hresC hnoopC hpi Φ Ψ) $$ Hsim Hwp
    iintro %env₁ Hψ Hsim₂ %p_mr %ty_mr
    ihave Hdrop₂ := csdi_simInv_to_simInvDrop fr Ω₂ env₁ $$ Hsim₂
    iapply Hcont $$ %env₁ Hψ Hdrop₂ %p_mr %ty_mr
  dropPlace_noop_pure_deinit := fun fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
      it_pl mPlace mmPlace fnPtr callee resolvedCallee H hexpr hbnd hres hbox hnotInShr
      hread hnoLB hnotBot hty hsrNoBot hvalMatch hnoBoxPtr hwrite hpl_ast hpl hfn hresC hnoopC hpi hresH Φ Ψ => by
    iintro Hdrop Hwp Hcont
    ihave Hsim := csdi_simInvDrop_to_simInv hNoUb fr Ω env_exec $$ Hdrop
    iapply (csdi_dropPlace_noop_pure_deinit hwf hstab fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty
      it_pl mPlace mmPlace fnPtr callee resolvedCallee H hexpr hbnd hres hbox hnotInShr
      hread hnoLB hnotBot hty hsrNoBot hvalMatch hnoBoxPtr hwrite hpl_ast hpl hfn hresC hnoopC hpi hresH Φ Ψ)
      $$ Hsim Hwp
    iintro %env₁ %a_l1 %a_hi %hrel Hψ Hsim₂ %p_mr %ty_mr
    ihave Hdrop₂ := csdi_simInv_to_simInvDrop fr Ω₂ env₁ $$ Hsim₂
    iapply Hcont $$ %env₁ %a_l1 %a_hi %hrel Hψ Hdrop₂ %p_mr %ty_mr
  dropPlace_glue_focus := fun fr th th1 hth hext Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty pt mk
      fnPtr callee resolvedCallee it_pl mPlace argPlace H hexpr hbnd hres hbox hnotInShr
      hread hnoLB hnotBot hty hsrNoBot hvalMatch hnoBoxPtr hwrite hpl_ast hpl htyLow hfn hresC hneedsC
      hpi hmk hresH Φ Ψ => by
    iintro Hdrop Hwp Hcont
    ihave Hsim := csdi_simInvDrop_to_simInv hNoUb fr Ω env_exec $$ Hdrop
    iapply (csdi_dropPlace_glue_focus hwf hstab fr th th1 hth hext Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty pt mk
      fnPtr callee resolvedCallee it_pl mPlace argPlace H hexpr hbnd hres hbox hnotInShr
      hread hnoLB hnotBot hty hsrNoBot hvalMatch hnoBoxPtr hwrite hpl_ast hpl htyLow hfn hresC hneedsC
      hpi hmk hresH Φ Ψ) $$ Hsim Hwp
    iintro %env₁ %p_mr %ty_mr Hψ ⟨%a_l1, %a_hi, %v_llbc, %hpure, HownHi, #HinbH, Hpool, Hclose⟩
    iapply Hcont $$ %env₁ %p_mr %ty_mr Hψ
    iexists a_l1, a_hi, v_llbc
    isplitr; · ipureintro; exact hpure
    isplitl [HownHi]; · iexact HownHi
    isplitr; · iexact HinbH
    isplitl [Hpool]; · iexact Hpool
    iintro Hdeinit Hpool₂
    ihave Hupd := Hclose $$ Hdeinit Hpool₂
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
    iintro Hsim₂
    iapply (csdi_simInv_to_simInvDrop fr Ω₂ env₁) $$ Hsim₂
  shallowBoxDrop_exec := fun callResolvesTo fr Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃
      tmpPl bPl destPl c uw rest post st sp_b sp_dest tmpLoc it_b it_tmp it_dest h_b h_tmp h_dest
      innerTy v_tmp_old v_dest_old Φ hth hdropCall hargs hb_expr hb_bounds hb_res hb_box
      hb_notInShr hb_ty hb_read htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty
      htmp_read htmp_noLB hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr
      hdest_ty hdest_read hdest_noLB hw_dest => by
    iintro #Hspec Hlu
    iapply (csdi_shallowBoxDrop_exec hwf hstab callResolvesTo fr Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃
      tmpPl bPl destPl c uw rest post st sp_b sp_dest tmpLoc it_b it_tmp it_dest h_b h_tmp h_dest
      innerTy v_tmp_old v_dest_old Φ hth hdropCall hargs hb_expr hb_bounds hb_res hb_box
      hb_notInShr hb_ty hb_read htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty
      htmp_read htmp_noLB hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr
      hdest_ty hdest_read hdest_noLB hw_dest) $$ Hspec [Hlu]
    inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hlu
    iintro ⟨%env_exec, Hdrop, Hwp, Hk⟩
    ihave Hsim := csdi_simInvDrop_to_simInv hNoUb fr Ω env_exec $$ Hdrop
    iexists env_exec
    isplitl [Hsim]; · iexact Hsim
    isplitl [Hwp]; · iexact Hwp
    iintro %env₃ %fr' %st' %hth' Hφ Hsim₃
    ihave Hdrop₃ := csdi_simInv_to_simInvDrop fr' Ω₃ env₃ $$ Hsim₃
    iapply Hk $$ %env₃ %fr' %st' %hth' Hφ Hdrop₃

end DropPlaceOpsImpl

/-! ## Section 3: Silent Kernel Sanity Canaries (`private example`) -/

section SanityCanaries

private noncomputable example : @csdi_localHole_write_preserves_extPin = @csdi_localHole_write_preserves_extPin := rfl

private noncomputable example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc SemCtx.empty)
    (hwf : CharonFunStaticWf sc ctx)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (extPinHook : CharonExtPinHook T GF sc)
    (hstab : CharonExtPinExprStable sc extPinHook) :
    DropPlaceOps sc ctx ci TermPost extPin extPinHook :=
  mkDropPlaceOps hwf ci TermPost extPin hstab

private noncomputable example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (ctx : AstFunCtx T GF pc SemCtx.empty)
    (hwf : CharonFunStaticWf sc ctx)
    (ci : AstCallerInfo T ctx) (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (extPinHook : CharonExtPinHook T GF sc)
    (hstab : CharonExtPinExprStable sc extPinHook)
    (hypRel : ∀ (fr : StackFrame (BasicMem T)) (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
      (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)),
      StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
      ∀ (Φ : SymExecEnv sc.ctx → IProp GF),
        CharonSimInv sc ci TermPost CharonExtPinInv.empty fr Ω env_exec extPinHook -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env', Φ env' ∗ CharonSimInv sc ci TermPost CharonExtPinInv.empty fr Ω' env' extPinHook)) :
    DropPlaceOpsHyp sc ctx ci TermPost extPinHook ×
      PLift (DropStateRelSoundHyp sc ctx ci TermPost extPinHook) :=
  (mkDropPlaceOpsHyp hwf hNoUb hstab, ⟨csdi_dropStateRelSoundHyp hNoUb hypRel⟩)

end SanityCanaries

end Aeneas.IrisWP
