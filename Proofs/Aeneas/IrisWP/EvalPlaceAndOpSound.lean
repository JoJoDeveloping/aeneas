/-
  Phase-2 Hardened Operand & Operand-List Evaluation Soundness
  (`Proofs.Aeneas.IrisWP.EvalPlaceAndOpSound`, Milestone `M57` Part 2).

  Target module path: `Proofs.Aeneas.IrisWP.EvalPlaceAndOpSound`
  Imports: `Proofs.Aeneas.IrisWP.EvalPlaceAndOpSoundCore`

  Upgrades all 12 `EvalOperandWithRange` constructors and left-to-right `EvalOperandsRange` /
  `EvalOperands` to the canonical Phase-2 `CharonStateInterpBody` and `CharonSimInvPending`
  (`PendingRuntimeMatch` inside `∃ wit` over `pushPendingAnons Ω (pending.map Prod.fst)`),
  resolving `[P1-EPO-1]`, `[P1-EPO-2]`, `[P2-EPO-1]`, `[P1-5]`, `[P1-Basic-4]`, `[P1-B1]`,
  `[P1-10]`, and `[P1-XMOD-1]` with zero `PlaceAndOpB3aHooks`, zero `*PendingDisj`/`*PendingOk`
  predicates, and complete kernel-checked proofs:

  - **Section 3**:
      - `.PtrMetadata` and `.Subslice` (`packedSubsliceInfoAny? = none`, `[P2-EPO-1]`)
        impossibility decoders for `ResolvePlace` and `ResolvePlaceRead`.
      - Pure scalar loan/borrow-freeness extractor `epo_evalOperandRange_scalar_noLoans_noBorrows`
        (reused across `evalOperand_bool_sound` and `EvalRvalSound*` scalar ops).
      - All 12 `EvalOperandWithRange` constructors over `[s₀, s₁)`:
        `evalOperand_copy_pending_sound`, `evalOperand_copyStatic_pending_sound`,
        `evalOperand_copyDynStatic_pending_sound` (`wit.dynStatRes` `[P1-EPO-2]`),
        `evalOperand_move_pending_sound` (general non-duplicable moves `[P1-EPO-1]`, `[P1-5]`),
        `evalOperand_constPure_pending_sound` (6 pure `ConstExpr` forms), and
        `evalOperand_constGlobal_pending_sound` (`.RefGlobal` & `.Str` `[P1-10]`).
      - Unified 12-constructor `evalOperandRange_pending_sound`, `evalOperand_sound` (`pending = []`),
        `evalOperand_bool_sound` (`SwitchInt`/`Assert` condition), and left-to-right
        `evalOperandsRange_pending_sound` / `evalOperands_sound` (`LValListWP`).
  - **Section 4**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.EvalPlaceAndOpSoundCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 3: All 12 `EvalOperandWithRange` Constructors, `evalOperand*`, & `evalOperands*` -/

section OperandAndOperandsSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

theorem epo_checkValueDeref_of_noSafePtrs_concretizes
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {γt : LLBCThreadId} {tid : ThreadId}
    {SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF}
    {t_app : TyApp} {rty : ResolvedTy} {v_llbc : LLBCVal} {mv : MrValue}
    (hres : TyApp.resolve? T pc ctx.κ t_app false 64 = .ok rty)
    (hnoSafe : rty.ty.hasNoSafePtrs = true) :
    iprop(concretizesApp ctx.κ t_app v_llbc mv 64 ∗
      (evalTyAppPreds ctx.κ t_app).ownNoAddr γt v_llbc ∗ emp) ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty.ty).run) @>
        langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤
        {{ fun () => iprop(concretizesApp ctx.κ t_app v_llbc mv 64 ∗
          (evalTyAppPreds ctx.κ t_app).ownNoAddr γt v_llbc ∗ emp) }} := by
  iintro ⟨#Hc, Hna, _⟩
  ihave #Hvv := concretizesApp_valid hwf.hFuel ctx.κ t_app hres $$ Hc
  ihave Hwp := iwp_checkValueDerefLang_of_noSafePtrs SpawnOblig _root_.MiniRust.Iris.NoErrPost tid pc.env mv rty.ty hnoSafe $$ Hvv
  iapply wpi_wand $$ Hwp
  iintro %u _; cases u
  isplitr
  · iexact Hc
  · isplitl [Hna]
    · iexact Hna
    · itrivial

/-! ### 3.1 `.PtrMetadata` / `.Subslice` Place-Projection Impossibility & Scalar Cleanliness -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem epo_evalPlaceAtRange_ptrMetadata_sp
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {n : Nat} {s₀ s₁ : SymId} {Ω Ω_pl : SymState} {pl base : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hp : EvalPlaceExprAtRange krate ctx sglobSig opaqueAdts n s₀ s₁ Ω pl sp Ω_pl it_pl)
    (hpm : pl.kind = .Projection base .PtrMetadata) :
    ∃ sp₀ : SymPlace, sp = sp₀.push .ptrMetadata := by
  cases n with
  | zero => exact False.elim hp
  | succ m =>
    dsimp only [EvalPlaceExprAtRange] at hp
    cases hp <;> simp at hpm
    exact ⟨_, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem epo_evalPlaceAtRange_subslice_sp
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {n : Nat} {s₀ s₁ : SymId} {Ω Ω_pl : SymState} {pl base : MiniRust.LLBC.Reg.Place}
    {fromOp toOp : MiniRust.LLBC.Reg.Operand} {fromEnd : Bool} {sp : SymPlace}
    {it_pl : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hp : EvalPlaceExprAtRange krate ctx sglobSig opaqueAdts n s₀ s₁ Ω pl sp Ω_pl it_pl)
    (hsub : pl.kind = .Projection base (.Subslice fromOp toOp fromEnd)) :
    ∃ (sp₀ : SymPlace) (f? t? : Option Nat), sp = sp₀.push (.subslice f? t? fromEnd) := by
  cases n with
  | zero => exact False.elim hp
  | succ m =>
    dsimp only [EvalPlaceExprAtRange] at hp
    cases hp <;> simp at hsub
    rcases hsub with ⟨_, _, _, rfl⟩
    exact ⟨_, _, _, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem epo_no_resolvePlace_ptrMetadata {Ω : SymState} {sp₀ : SymPlace} {h : SymHole}
    (hres : ResolvePlace Ω (sp₀.push .ptrMetadata) h) : False := by
  generalize hsp : sp₀.push .ptrMetadata = sp' at hres
  cases hres with
  | loc =>
    have := congrArg (fun p : SymPlace => p.proj.length) hsp
    simp [SymPlace.push, SymPlace.ofLocal] at this
  | fieldTuple | fieldVariant | indexArray | indexSlice | derefMut | derefBox | derefBoxPtr =>
    have := congrArg (fun p : SymPlace => p.proj.getLast?) hsp
    simp [SymPlace.push] at this

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem epo_no_resolvePlace_subslice {Ω : SymState} {sp₀ : SymPlace}
    {f? t? : Option Nat} {fe : Bool} {h : SymHole}
    (hres : ResolvePlace Ω (sp₀.push (.subslice f? t? fe)) h) : False := by
  generalize hsp : sp₀.push (.subslice f? t? fe) = sp' at hres
  cases hres with
  | loc =>
    have := congrArg (fun p : SymPlace => p.proj.length) hsp
    simp [SymPlace.push, SymPlace.ofLocal] at this
  | fieldTuple | fieldVariant | indexArray | indexSlice | derefMut | derefBox | derefBoxPtr =>
    have := congrArg (fun p : SymPlace => p.proj.getLast?) hsp
    simp [SymPlace.push] at this

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem epo_no_resolvePlaceRead_ptrMetadata {Ω : SymState} {sp₀ : SymPlace} {t : SymReadTarget}
    (hres : ResolvePlaceRead Ω (sp₀.push .ptrMetadata) t)
    (hok : t.isHoleTarget = true ∨ (∃ ℓ ty, t = .staticLoan ℓ ty []) ∨ (∃ gid, t = .global gid [])) :
    False := by
  generalize hsp : sp₀.push .ptrMetadata = sp' at hres
  cases hres with
  | loc =>
    have := congrArg (fun p : SymPlace => p.proj.length) hsp
    simp [SymPlace.push, SymPlace.ofLocal] at this
  | global =>
    have := congrArg (fun p : SymPlace => p.proj.length) hsp
    simp [SymPlace.push, SymPlace.ofGlobal] at this
  | fieldTuple | fieldVariant | indexArray | indexSlice
  | derefMut | derefBox | derefBoxPtr | derefShr =>
    have := congrArg (fun p : SymPlace => p.proj.getLast?) hsp
    simp [SymPlace.push] at this
  | projStaticLoan elem _ =>
    rcases hok with hh | ⟨_, _, heq⟩ | ⟨_, heq⟩
    · simp [SymReadTarget.isHoleTarget] at hh
    · simp at heq
    · cases heq
  | projGlobal elem _ =>
    rcases hok with hh | ⟨_, _, heq⟩ | ⟨_, heq⟩
    · simp [SymReadTarget.isHoleTarget] at hh
    · cases heq
    · simp at heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem epo_no_resolvePlaceRead_subslice {Ω : SymState} {sp₀ : SymPlace}
    {f? t? : Option Nat} {fe : Bool} {t : SymReadTarget}
    (hres : ResolvePlaceRead Ω (sp₀.push (.subslice f? t? fe)) t)
    (hok : t.isHoleTarget = true ∨ (∃ ℓ ty, t = .staticLoan ℓ ty []) ∨ (∃ gid, t = .global gid [])) :
    False := by
  generalize hsp : sp₀.push (.subslice f? t? fe) = sp' at hres
  cases hres with
  | loc =>
    have := congrArg (fun p : SymPlace => p.proj.length) hsp
    simp [SymPlace.push, SymPlace.ofLocal] at this
  | global =>
    have := congrArg (fun p : SymPlace => p.proj.length) hsp
    simp [SymPlace.push, SymPlace.ofGlobal] at this
  | fieldTuple | fieldVariant | indexArray | indexSlice
  | derefMut | derefBox | derefBoxPtr | derefShr =>
    have := congrArg (fun p : SymPlace => p.proj.getLast?) hsp
    simp [SymPlace.push] at this
  | projStaticLoan elem _ =>
    rcases hok with hh | ⟨_, _, heq⟩ | ⟨_, heq⟩
    · simp [SymReadTarget.isHoleTarget] at hh
    · simp at heq
    · cases heq
  | projGlobal elem _ =>
    rcases hok with hh | ⟨_, _, heq⟩ | ⟨_, heq⟩
    · simp [SymReadTarget.isHoleTarget] at hh
    · cases heq
    · simp at heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem epo_erase_not_ptrMetadata {pl : MiniRust.LLBC.Reg.Place}
    (hno : ∀ base, pl.kind ≠ .Projection base .PtrMetadata) :
    ∀ base_e, pl.erase.kind ≠ .Projection base_e .PtrMetadata := by
  intro base_e he
  rcases pl with ⟨pk, pty⟩
  cases pk with
  | Local _ | Global _ _ => cases he
  | Projection base elem =>
    cases elem <;> simp [Place.erase, erasePlace, erasePlaceKind, eraseProjectionElem] at he
    exact hno base rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem epo_packedSubsliceInfoAny_none_of_not_subslice
    (kr : TcbCrate) (pl : MiniRust.LLBC.Reg.Place)
    (hno : ∀ base f t fe, pl.kind ≠ .Projection base (.Subslice f t fe)) :
    packedSubsliceInfoAny? kr pl.erase = none := by
  unfold packedSubsliceInfoAny?
  rcases pl with ⟨pk, pty⟩
  cases pk with
  | Local _ | Global _ _ => rfl
  | Projection base elem =>
    cases elem with
    | Subslice f t fe => exact False.elim (hno base f t fe rfl)
    | _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem epo_readTargetVal_root_or_empty
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    {t : SymReadTarget} {v : SymVal} {τ : SymTy}
    (hr : ReadTargetVal krate opaqueAdts ctx sglobSig Ω t v τ) :
    t.isHoleTarget = true ∨ (∃ ℓ ty, t = .staticLoan ℓ ty []) ∨ (∃ gid, t = .global gid []) := by
  cases hr with
  | hole ht _ _ _ => exact Or.inl ht
  | staticLoan _ _ _ _ _ _ => exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  | globalBase _ _ _ => exact Or.inr (Or.inr ⟨_, rfl⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem epo_semValMatches_scalar_shape
    {opaqueAdts : List TypeDeclId} {v : SymVal} {s : ScalarTy}
    (hm : semValMatchesErasedTy krate opaqueAdts v (.scalar s) = true)
    (hnl : v.hasLoans = false) :
    v.hasBorrows = false ∨ ∃ σ s', v = .symB σ (.scalar s') := by
  have hm' : valMatchesErasedTy krate opaqueAdts v (.scalar s) 32 = true := by
    cases v <;> simpa [semValMatchesErasedTy] using hm
  cases v with
  | bool _ | int _ _ | char _ | bot _ | sym _ _ | ignored _ =>
    exact Or.inl (by simp [SymVal.hasBorrows])
  | loanMut _ _ | loanShr _ _ =>
    simp [SymVal.hasLoans] at hnl
  | symB σ t =>
    simp only [valMatchesErasedTy, eqErasedRegionsB, SymTy.substRegion] at hm'
    have hsub : t.substRegion (fun _ => .erased) = .scalar s := beq_iff_eq.mp hm'
    cases t <;> simp [SymTy.substRegion] at hsub
    exact Or.inr ⟨σ, _, congrArg (SymVal.symB σ) (congrArg SymTy.scalar hsub)⟩
  | fnDef _ | tuple _ | array _ _ | slice _ _ | box _ | boxDerefPtr _ _
  | borrowShr _ _ | borrowFake _ | borrowRes _ _ | borrowMut _ _ | variant _ _ _ _ =>
    simp [valMatchesErasedTy] at hm'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem epo_semValMatches_of_readTarget
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    {t : SymReadTarget} {v : SymVal} {τ : SymTy}
    (h : ReadTargetVal krate opaqueAdts ctx sglobSig Ω t v τ) :
    semValMatchesErasedTy krate opaqueAdts v τ = true := by
  cases h with
  | hole _ _ _ hty => exact hty
  | staticLoan _ _ _ _ hm _ | globalBase _ hm _ => exact semValMatchesErasedTy_of_valMatches hm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem epo_evalOperandRange_scalar_noLoans_noBorrows_aux
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op : MiniRust.LLBC.Reg.Operand} {v_op : SymVal}
    {τ_op : SymTy} {s : ScalarTy}
    {it_op : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ_op)}
    (hop : EvalOperandRange krate opaqueAdts ctx sglobSig s₀ s₁ Ω op v_op τ_op Ω₁ it_op)
    (hτ_s : τ_op = .scalar s)
    (hvwf : ValWF krate false v_op) :
    v_op.hasLoans = false ∧ v_op.hasBorrows = false := by
  obtain ⟨n, hn⟩ := hop
  cases hn with
  | copy _ _ _ _ hread _ hnoLoans _ _ _ href _ =>
    have hm := epo_semValMatches_of_readTarget hread
    subst hτ_s
    rcases epo_semValMatches_scalar_shape hm hnoLoans with hnb | ⟨_, _, hsymB⟩
    · cases href with
      | leafPlain _ _ => exact ⟨hnoLoans, hnb⟩
      | sym _ _ => exact ⟨by simp [SymVal.hasLoans], by simp [SymVal.hasBorrows]⟩
      | tuple _ | variant _ | array _ =>
        rw [semValMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def] at hm
        dsimp only at hm
        cases hm
    · rw [hsymB] at href
      cases href with
      | leafPlain _ hl => cases hl
  | copyStatic | copyDynStatic =>
    exact ⟨by simp [SymVal.hasLoans], by simp [SymVal.hasBorrows]⟩
  | move _ _ _ _ _ _ _ hnoLoans _ _ _ _ htym _ _ =>
    subst hτ_s
    rcases epo_semValMatches_scalar_shape htym hnoLoans with hnb | ⟨σ, s', rfl⟩
    · exact ⟨hnoLoans, hnb⟩
    · simp [ValWF, SymVal.wf, SymTy.hasBorrows] at hvwf
  | constBool | constUInt | constSInt | constChar =>
    exact ⟨by simp [SymVal.hasLoans], by simp [SymVal.hasBorrows]⟩
  | constFn | constUnit | constRefGlobal | constStr =>
    cases hτ_s

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
/-- Every `EvalOperandRange` producing `.scalar s` yields a loan-free, borrow-free `v_op`
    whenever `ValWF krate false v_op` holds (`SwitchInt`/`Assert`, `unaryScalar`, `binary*`). -/
theorem epo_evalOperandRange_scalar_noLoans_noBorrows
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op : MiniRust.LLBC.Reg.Operand} {v_op : SymVal} {s : ScalarTy}
    {it_op : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar s))}
    (hop : EvalOperandRange krate opaqueAdts ctx sglobSig s₀ s₁ Ω op v_op (.scalar s) Ω₁ it_op)
    (hvwf : ValWF krate false v_op) :
    v_op.hasLoans = false ∧ v_op.hasBorrows = false :=
  epo_evalOperandRange_scalar_noLoans_noBorrows_aux hop rfl hvwf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem epo_noAliasedBoxDerefPtr_pushPendingAnons
    {Ω : SymState} {vs : List SymVal} {sp : SymPlace}
    (hbox : noAliasedBoxDerefPtr Ω sp = true)
    (hvs : ∀ w ∈ vs, boxDerefPtrPlacesInVal w = []) :
    noAliasedBoxDerefPtr (pushPendingAnons Ω vs) sp = true := by
  have hsub : ∀ bp ∈ (pushPendingAnons Ω vs).allBoxDerefPtrPlaces, bp ∈ Ω.allBoxDerefPtrPlaces := by
    intro bp hbp
    simp only [SymState.allBoxDerefPtrPlaces, pushPendingAnons_locals, List.mem_append, List.mem_flatMap] at hbp ⊢
    rcases hbp with hloc | ⟨⟨u, w⟩, hmem_u, hbp_w⟩
    · exact Or.inl hloc
    · right
      have hget : (pushPendingAnons Ω vs).getAnon? u = some w :=
        ((pushPendingAnons Ω vs).getAnon?_eq_some_iff_mem_toList u w).mpr hmem_u
      rcases (pushPendingAnons_exists_anon_iff Ω vs w).mp ⟨u, hget⟩ with ⟨u₀, hu₀⟩ | hw
      · exact ⟨(u₀, w), (Ω.getAnon?_eq_some_iff_mem_toList u₀ w).mp hu₀, hbp_w⟩
      · rw [hvs w hw] at hbp_w; cases hbp_w
  simp only [noAliasedBoxDerefPtr, List.all_eq_true] at hbox ⊢
  intro bp hbp
  exact hbox bp (hsub bp hbp)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem epo_leafPlain_noBoxDerefPtr (v : SymVal)
    (hl : (match v with
      | .bool _ | .int _ _ | .char _ | .fnDef _
      | .borrowShr _ _ | .borrowFake _ => true
      | _ => false) = true) :
    boxDerefPtrPlacesInVal v = [] := by
  cases v <;> simp only at hl <;> try contradiction
  all_goals rw [boxDerefPtrPlacesInVal.eq_def]

mutual
  private theorem epo_refreshCopyValRange_noBoxDerefPtr {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
      {s₀ s₁ : SymId} {v v' : SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (h : RefreshCopyValRange krate ctx Ω s₀ s₁ v v' newSyms upd) :
      boxDerefPtrPlacesInVal v' = [] := by
    match h with
    | .leafPlain _ hl => exact epo_leafPlain_noBoxDerefPtr _ hl
    | .sym _ _ => rw [boxDerefPtrPlacesInVal.eq_def]
    | .tuple hl =>
      simpa [boxDerefPtrPlacesInVal, collectInVal_tuple] using epo_refreshCopyValListRange_noBoxDerefPtr hl
    | .variant hl =>
      simpa [boxDerefPtrPlacesInVal, collectInVal_variant] using epo_refreshCopyValListRange_noBoxDerefPtr hl
    | .array hl =>
      simpa [boxDerefPtrPlacesInVal, collectInVal_array] using epo_refreshCopyValListRange_noBoxDerefPtr hl

  private theorem epo_refreshCopyValListRange_noBoxDerefPtr {ctx : PolyTyCtx Eff krate fd} {Ω : SymState}
      {s₀ s₁ : SymId} {vs vs' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (h : RefreshCopyValListRange krate ctx Ω s₀ s₁ vs vs' newSyms upd) :
      vs'.flatMap boxDerefPtrPlacesInVal = [] := by
    match h with
    | .nil _ => rfl
    | .cons hhd htl =>
      simp [List.flatMap_cons, epo_refreshCopyValRange_noBoxDerefPtr hhd,
        epo_refreshCopyValListRange_noBoxDerefPtr htl]
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem epo_evalOperandRange_noBoxDerefPtr
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op : MiniRust.LLBC.Reg.Operand} {v_op : SymVal} {τ_op : SymTy}
    {it_op : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ_op)}
    (hop : EvalOperandRange krate opaqueAdts ctx sglobSig s₀ s₁ Ω op v_op τ_op Ω₁ it_op) :
    boxDerefPtrPlacesInVal v_op = [] := by
  obtain ⟨_, hn⟩ := hop
  cases hn with
  | copy _ _ _ _ _ _ _ _ _ _ href _ => exact epo_refreshCopyValRange_noBoxDerefPtr href
  | move _ _ _ _ _ _ _ _ _ _ hnoBoxPtr _ _ _ _ => exact List.isEmpty_iff.mp hnoBoxPtr
  | copyStatic | copyDynStatic | constBool | constUInt | constSInt
  | constChar | constFn | constRefGlobal | constStr =>
    rw [boxDerefPtrPlacesInVal.eq_def]
  | constUnit =>
    rw [boxDerefPtrPlacesInVal.eq_def]; rfl

/-- `[P2-EPO-1]` Pure `Bool`-operand symbolic shape invariant (`SwitchInt`/`Assert` scrutinees):
    whenever `τ_op = .scalar .Bool`, the evaluated symbolic value is either `.bool b` matching the
    runtime `Bool` carrier `a_out` or `.sym σ (.scalar .Bool)`. -/
def CharonEvalBoolShape (sc : CharonStateCtx T GF Eff pc krate fd)
    (v_op : SymVal) (τ_op : SymTy) (a_out : sc.ctx.carrier τ_op) : Prop :=
  ∀ (hs : τ_op = .scalar .Bool),
    v_op = .bool (cast sc.ctx.carrier_bool (cast (congrArg sc.ctx.carrier hs) a_out)) ∨
    ∃ σ, v_op = .sym σ (.scalar .Bool)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem epo_cast_symm_self {α β : Type} (h : α = β) (x : β) :
    cast h (cast h.symm x) = x := by
  subst h; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem epo_eqUpToErasedRegions_bool {τ' : SymTy}
    (h : τ'.eqUpToErasedRegions (.scalar .Bool) = true) : τ' = .scalar .Bool := by
  simp only [SymTy.eqUpToErasedRegions, SymTy.eraseAllRegions, beq_iff_eq] at h
  cases τ' <;> simp [SymTy.substRegion] at h
  subst h; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem epo_evalSymVal_bool_tri_aux
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {vals : SymValEnv ctx}
    {v : SymVal} {τ₀ : SymTy} {a : ctx.carrier τ₀}
    (hev : EvalSymVal krate opaqueAdts ctx sglobSig Ω vals v τ₀ a)
    (hτ_eq : τ₀ = .scalar .Bool) (hnl : v.hasLoans = false) :
    v = .bool (cast ctx.carrier_bool (cast (congrArg ctx.carrier hτ_eq) a)) ∨
    (∃ σ, v = .sym σ (.scalar .Bool)) ∨
    (∃ σ, v = .symB σ (.scalar .Bool)) := by
  cases hev with
  | bool b =>
    cases hτ_eq
    exact Or.inl (congrArg SymVal.bool (epo_cast_symm_self ctx.carrier_bool b).symm)
  | sym _ heqTy _ =>
    subst hτ_eq
    rcases epo_eqUpToErasedRegions_bool heqTy with rfl
    exact Or.inr (Or.inl ⟨_, rfl⟩)
  | symB _ heqTy _ =>
    subst hτ_eq
    rcases epo_eqUpToErasedRegions_bool heqTy with rfl
    exact Or.inr (Or.inr ⟨_, rfl⟩)
  | loanShr _ =>
    simp [SymVal.hasLoans] at hnl
  | _ =>
    cases hτ_eq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem epo_evalSymVal_bool_tri
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {vals : SymValEnv ctx}
    {v : SymVal} {a : ctx.carrier (.scalar .Bool)}
    (hev : EvalSymVal krate opaqueAdts ctx sglobSig Ω vals v (.scalar .Bool) a)
    (hnl : v.hasLoans = false) :
    v = .bool (cast ctx.carrier_bool a) ∨
    (∃ σ, v = .sym σ (.scalar .Bool)) ∨
    (∃ σ, v = .symB σ (.scalar .Bool)) :=
  epo_evalSymVal_bool_tri_aux hev rfl hnl

/-! ### 3.2 Per-Constructor Pending Soundness (`copy`, `copyStatic`, `copyDynStatic`, `move`, `const*`) -/

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem epo_lupd_elim_fupd {sem : SemCtx T GF pc}
    {κ : InstCtx T GF pc sem} {γt : LLBCThreadId} {γf : GName}
    {F : CoPset} {P Q : IProp GF} :
    (|={⊤}=> P) -∗ (P -∗ LUpd1 κ γt γf ⊤ F Q) -∗ LUpd1 κ γt γf ⊤ F Q := by
  unfold LUpd1 LUpd
  iintro >HP Hk Hfr Hpl
  iapply Hk $$ HP Hfr Hpl

private theorem epo_lval_load_own_or_shr_copy_wand {sem : SemCtx T GF pc}
    (hFuel : BundleFuelStable T pc.bundle) (hSemWf : SemCtxOwnValWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (F₁ F₂ : CoPset)
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) :
    LPlaceWP κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid ⊤ F₁ F₂ self source
      (fun p' ty' => iprop(∃ (t' : TyApp) (rty' : ResolvedTy) (v_sub : LLBCVal) (D : IProp GF),
        ⌜ty' = rty'.ty ∧
          TyApp.TraitRefsWf T pc.env.prog t' ∧
          TyAppNoCycleStubs t' ∧
          TyApp.resolve? T pc κ t' false 64 = .ok rty' ∧
          rty'.ty.Wf T pc.env.prog ∧
          rty'.pointee.layout.isSized = true ∧
          IsCopyApp κ t' ∧
          IsShrCopyApp κ t' rty' ∧
          v_sub.hasOuterLoan = false ∧ v_sub.hasNoBot = true ∧
          v_sub.hasNoOuterUnsafeCell = true ∧
          (rty'.pointee.freeze = true ∨ v_sub.hasNoOuterAdt = true) ∧
          (∀ mv, iprop(concretizesApp κ t' v_sub mv 64 ∗
              (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ D) ⊢
            WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
              langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤
              {{ fun () => iprop(concretizesApp κ t' v_sub mv 64 ∗
                (evalTyAppPreds κ t').ownNoAddr γt v_sub ∗ D) }})⌝ ∗
        D ∗
        (((evalTyAppPreds κ t').ownPlace γt p' v_sub ∗
            (∀ mv,
              val_valid T pc.env mv rty'.ty -∗
              (evalTyAppPreds κ t').ownPlace γt p' v_sub -∗
              concretizesApp κ t' v_sub mv 64 -∗
              (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗
              D -∗
              Φ mv rty'.ty)) ∨
         (∃ q : Qp,
            (evalTyAppPreds κ t').shrPlace γt q p' v_sub ∗
            (∀ mv,
              val_valid T pc.env mv rty'.ty -∗
              (evalTyAppPreds κ t').shrPlace γt q p' v_sub -∗
              concretizesApp κ t' v_sub mv 64 -∗
              (evalTyAppPreds κ t').ownNoAddr γt v_sub -∗
              D -∗
              Φ mv rty'.ty))))) -∗
    LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  iintro Hpl
  iapply (epo_lval_load_own_or_shr_copy hFuel hSemWf κ γt γf SpawnOblig TermPost tid self source Φ _ .rfl) $$ Hpl

private theorem epo_lval_copy_shr_wand {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (F₁ F₂ : CoPset)
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) :
    LPlaceWP κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid ⊤ F₁ F₂ self source
      (fun p' ty' => iprop(∃ (q : Qp) (t' : TyApp) (rty' : ResolvedTy) (v_sh : LLBCVal) (D : IProp GF),
        ⌜ty' = rty'.ty ∧
          rty'.ty.Wf T pc.env.prog ∧
          IsShrCopyApp κ t' rty' ∧
          (∀ mv, iprop(concretizesApp κ t' v_sh mv 64 ∗
              (evalTyAppPreds κ t').ownNoAddr γt v_sh ∗ NaPool γt F₂ ∗ D) ⊢
            WPi (embedLangStep tid (pc.env.checkValueDerefLang mv rty'.ty).run) @>
              langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤
              {{ fun () => iprop(concretizesApp κ t' v_sh mv 64 ∗
                (evalTyAppPreds κ t').ownNoAddr γt v_sh ∗ NaPool γt F₂ ∗ D) }})⌝ ∗
        (evalTyAppPreds κ t').shrPlace γt q p' v_sh ∗
        D ∗
        (∀ mv,
          (evalTyAppPreds κ t').shrPlace γt q p' v_sh -∗
          concretizesApp κ t' v_sh mv 64 -∗
          (evalTyAppPreds κ t').ownNoAddr γt v_sh -∗
          D -∗
          Φ mv rty'.ty))) -∗
    LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  iintro Hpl
  iapply (lval_copy_shr κ γt γf SpawnOblig TermPost tid self source Φ _ .rfl) $$ Hpl

private theorem epo_lval_load_live_move_wand {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (F₁ F₂ : CoPset)
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) :
    LPlaceWP κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid ⊤ F₁ F₂ self source
      (fun p' ty' => iprop(∃ (mv : MrValue) (D : IProp GF),
        ⌜ty'.Wf T pc.env.prog ∧
          (D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang mv ty').run) @>
            langH T SpawnOblig _root_.MiniRust.Iris.NoErrPost; ⊤ {{ fun () => D }})⌝ ∗
        live_place_pts T pc.env p' (.own 1) mv ty' ∗
        D ∗
        (live_place_pts_uninit T pc.env p' (.own 1) ty' -∗ D -∗ Φ mv ty'))) -∗
    LValWP κ γt γf SpawnOblig TermPost tid ⊤ F₁ F₂ self (.Load source) Φ := by
  iintro Hpl
  iapply (epo_lval_load_live_move κ γt γf SpawnOblig TermPost tid self source Φ _ .rfl) $$ Hpl

private theorem epo_lvalList_cons_wand {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (E F₁ F₂ F₃ : CoPset)
    (self : Thread (BasicMem T)) (mvExpr : ValueExpr) (mvsExpr : List ValueExpr)
    (Φ : List MrValue → IProp GF) :
    LValWP κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid E F₁ F₂ self mvExpr
      (fun val _ =>
        LValListWP κ γt γf SpawnOblig _root_.MiniRust.Iris.NoErrPost tid E F₂ F₃ self mvsExpr
          (fun vals => Φ (val :: vals))) -∗
    LValListWP κ γt γf SpawnOblig TermPost tid E F₁ F₃ self (mvExpr :: mvsExpr) Φ := by
  iintro H
  iapply (LValListWP_cons κ γt γf SpawnOblig TermPost tid self mvExpr mvsExpr Φ _ .rfl) $$ H

private theorem epo_simInvPending_elim
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {fr : StackFrame (BasicMem T)} {Ω : SymState} {pending : List (PendingEntry T)}
    {env : SymExecEnv sc.ctx} :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env extHook ⊢@{IProp GF}
      ⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      (∃ wit : CharonStateWit sc ci.γt (pushPendingAnons Ω (pending.map Prod.fst)) env,
        CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω (pending.map Prod.fst) env wit extHook ∗
        PendingRuntimeMatch sc ci TermPost wit.L wit.Γ wit.Γ_symB wit.S
          wit.anonTy? wit.anonApp? wit.F_anon wit.llbcAnon Ω pending) ∗
      NaPool ci.γt (↑unsyncN) ∗ extPin.pinInv :=
  .rfl

private theorem epo_simInvPending_singleton_body_elim
    {sc : CharonStateCtx T GF Eff pc krate fd} {sem : SemCtx T GF pc}
    {ctx : AstFunCtx T GF pc sem}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    {fr : StackFrame (BasicMem T)} {Ω : SymState}
    {v : SymVal} {τ : SymTy} {mv : MrValue} {ty_mr : _root_.MiniRust.Ty}
    {env : SymExecEnv sc.ctx} :
    CharonSimInvPending sc ci TermPost extPin fr Ω [(v, τ, mv, ty_mr)] env extHook ⊢@{IProp GF}
      ⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      (∃ wit : CharonStateWit sc ci.γt (pushPendingAnons Ω [v]) env,
        CharonStateInterpBodyPending sc ci.γt ci.γf fr Ω [v] env wit extHook) ∗
      NaPool ci.γt (↑unsyncN) ∗ extPin.pinInv := by
  have hm : ([(v, τ, mv, ty_mr)] : List (PendingEntry T)).map Prod.fst = [v] := rfl
  have h1 := epo_simInvPending_elim (sc := sc) (ci := ci) (TermPost := TermPost) (extPin := extPin)
    (extHook := extHook) (fr := fr) (Ω := Ω) (pending := [(v, τ, mv, ty_mr)]) (env := env)
  rw [hm] at h1
  iintro H
  icases h1 $$ H with ⟨%hNoUb, ⟨%wit, Hbody, _⟩, Hpool, Hext⟩
  isplitr; · ipureintro; exact hNoUb
  isplitl [Hbody]
  · iexists wit; iexact Hbody
  · iframe Hpool Hext

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem epo_transport_dynStatTok
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {S₁ S₂ : ShrLoanPin T GF Eff pc} {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    {vals : SymValEnv sc.ctx} {ℓ : LLBC.Loan} {ty : SymTy}
    (e : DynStaticShrLoanReserveEntry T GF sc.env sc.ctx sc.bridge S₁ L₁ γt vals ℓ ty)
    (hL : L₂ = L₁) (hS : S₂ = S₁) :
    (hS ▸ hL ▸ e : DynStaticShrLoanReserveEntry T GF sc.env sc.ctx sc.bridge S₂ L₂ γt vals ℓ ty).a_l1 = e.a_l1 ∧
    (hiLoanShrTok e.H γt e.q_res.half (L₁ ℓ) e.a_hi e.w_pin e.u_pin ⊢@{IProp GF}
      let e₂ : DynStaticShrLoanReserveEntry T GF sc.env sc.ctx sc.bridge S₂ L₂ γt vals ℓ ty := hS ▸ hL ▸ e
      hiLoanShrTok e₂.H γt e₂.q_res.half (L₂ ℓ) e₂.a_hi e₂.w_pin e₂.u_pin) := by
  subst hL hS; exact ⟨rfl, .rfl⟩

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem epo_wp_congr {R : Type} (MSpecs : MagicSpecs GF Eff)
    {TermPost : TerminationInfo → IProp GF}
    {t₁ t₂ : _root_.ITree.ITree (termE ⊕ₑ Eff) R} (heq : t₁ = t₂) (Ψ : R → IProp GF) :
    wpWith MSpecs ⊤ TermPost t₁ Ψ ⊢@{IProp GF} wpWith MSpecs ⊤ TermPost t₂ Ψ :=
  heq ▸ .rfl

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem epo_wp_congr_wand {R : Type} (MSpecs : MagicSpecs GF Eff)
    {TermPost : TerminationInfo → IProp GF}
    {t₁ t₂ : _root_.ITree.ITree (termE ⊕ₑ Eff) R} (Ψ : R → IProp GF) :
    ⌜t₁ = t₂⌝ -∗ wpWith MSpecs ⊤ TermPost t₁ Ψ -∗ wpWith MSpecs ⊤ TermPost t₂ Ψ := by
  iintro %heq H; subst heq; iexact H

/-- `EvalOperandWithRange.copy` pending soundness (`[P1-EPO-1]`, `[P1-B1]`, `[XM-EPO-1]`):
    evaluates `LPlaceWP mmPl` and `it_pl` in lockstep FIRST (emitting `placeStepPin`), then focuses
    `ownPlace` / `shrPlace` at `(p_mr, ty_mr)` with fraction halving and loads `mv`. -/
theorem evalOperand_copy_pending_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (pending : List (PendingEntry T))
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_pl : SymId} {Ω Ω_pl : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {t : SymReadTarget} {v v_copy : SymVal} {τ : SymTy} {newSyms : List SymId}
    {upd : SymValEnv sc.ctx → SymValEnv sc.ctx}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier τ))
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_pl Ω pl sp Ω_pl it_pl)
    (hfresh_pl : ∀ σ, s₀ ≤ σ → σ < s_pl → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false)
    (hbounds : PlaceBoundsOk Ω_pl sp)
    (hres : ResolvePlaceRead Ω_pl sp t)
    (hread : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_pl t v τ)
    (htyPl : ∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧ τ.eqUpToRegions ty_pl = true)
    (hnoLoans : v.hasLoans = false) (hnoMut : v.hasMutOrResBorrows = false)
    (hnoBot : v.hasNoBot = true) (hcopyTy : τ.isCopyable krate sc.opaqueAdts sc.ctx = true)
    (hrefresh : RefreshCopyVal krate sc.ctx Ω_pl v v_copy newSyms upd)
    (hfresh_pend : ∀ σ ∈ symsInVal v_copy, ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false)
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_pl env.vals v τ a)
    {mOp : PolyValueExpr} {mmOp : ValueExpr}
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Copy pl.erase) mOp)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            match valOf env₁ with
            | some a => pure (env₁.withVals upd, a)
            | none => Aeneas.ITree.ub "missing sym val") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω_pl (pending.map Prod.fst)) env_exec env_out ∧
          (∀ s (hs : τ = .scalar s), CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) a_out) mv ty_mr) ∧
          CharonEvalBoolShape sc v_copy τ a_out⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω_pl (pending ++ [(v_copy, τ, mv, ty_mr)]) env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ := by
  subst hth
  obtain ⟨n_pl, hexpr_at⟩ := hexpr
  have hok_t := epo_readTargetVal_root_or_empty hread
  have hno_pm : ∀ base, pl.kind ≠ .Projection base .PtrMetadata := fun base hpm => by
    obtain ⟨sp₀, hsp₀⟩ := epo_evalPlaceAtRange_ptrMetadata_sp hexpr_at hpm
    exact epo_no_resolvePlaceRead_ptrMetadata (hsp₀ ▸ hres) hok_t
  have hnot_pack : packedSubsliceInfoAny? ctx.krate pl.erase = none :=
    epo_packedSubsliceInfoAny_none_of_not_subslice ctx.krate pl fun base f t' fe hsub => by
      obtain ⟨sp₀, f?, t?, hsp₀⟩ := epo_evalPlaceAtRange_subslice_sp hexpr_at hsub
      exact epo_no_resolvePlaceRead_subslice (hsp₀ ▸ hres) hok_t
  obtain ⟨mPl, mmPl, rfl, rfl, hpl_l, hpi_l⟩ := hwf.operandLoad_inv pl.erase true mOp mmOp (epo_erase_not_ptrMetadata hno_pm) hnot_pack hop hvi
  have ⟨_, _, _, href_range⟩ := hrefresh
  iintro Hsim Hwp Hk
  ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
  let th₀ : Thread (BasicMem T) :=
    { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
  iapply (LValWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
    (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask)
    (Φ := fun mv ty_mr => LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (Φ mv ty_mr))) $$ [Hsim Hwp Hk]
  · iapply (epo_lval_load_own_or_shr_copy_wand hwf.hFuel hwf.hSemWf ctx.κ ci.γt ci.γf
      (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ci.entryMask ci.entryMask th₀ mmPl
      (fun mv ty_mr => LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (Φ mv ty_mr)))
    iapply (LPlaceWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask)
      (Φ := fun p_mr ty_mr => iprop(∃ env₁ wit₁,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω_pl (pending.map Prod.fst)) env_exec env₁⌝ ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (match valOf env₁ with
           | some a => pure (env₁.withVals upd, a)
           | none => Aeneas.ITree.ub "missing sym val") Ψ ∗
        hwf.placeStepPin wit₁.placeValWit fr (pushPendingAnons Ω_pl (pending.map Prod.fst)) pl sp p_mr ty_mr ∗
        CharonSimInvPendingAt sc ci TermPost extPin fr Ω_pl pending env₁ wit₁ extHook))) $$ [Hsim Hwp] [Hk]
    · iapply (hwf.placeStep_lockstep_p2 fr Ω Ω_pl pending env_exec pl sp it_pl mPl mmPl false
        _ _ hstab hpl_ast ⟨n_pl, hexpr_at⟩ hfresh_pl hbounds hpl_l hpi_l) $$ Hsim Hwp
      iintro %env₁ %wit₁ %p_mr %ty_mr %hagr₀₁ Hwp₁ #Hpin Hsim₁
      iexists env₁, wit₁
      isplitr; · ipureintro; exact hagr₀₁
      iframe Hwp₁ Hpin Hsim₁
    · iintro %p_mr %ty_mr ⟨%env₁, %wit₁, %hagr₀₁, Hwp₁, #Hpin, Hsim₁⟩
      unfold CharonSimInvPendingAt
      icases Hsim₁ with ⟨%hNoUb, ⟨Hbody₁, Hpend₁⟩, Hpool, Hext⟩
      cases hvo : valOf env₁ with
      | none =>
        dsimp only
        iapply (epo_lupd_ub_elim (sc.MSpecs ci.γt) hNoUb "missing sym val" Ψ); iexact Hwp₁
      | some a_out =>
        have heval_v : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_pl env₁.vals v τ a_out :=
          (hval env₁ a_out).mp hvo
        have hbshape : CharonEvalBoolShape sc v_copy τ a_out := fun hs => by
          have heval_b : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_pl env₁.vals v (.scalar .Bool)
              (cast (congrArg sc.ctx.carrier hs) a_out) := by
            subst hs; exact heval_v
          rcases epo_evalSymVal_bool_tri heval_b hnoLoans with hv_b | ⟨σ₀, hv_s⟩ | ⟨σ₀, hv_sb⟩
          · rw [hv_b] at href_range
            cases href_range with
            | leafPlain _ _ => exact Or.inl rfl
          · rw [hv_s] at href_range
            cases href_range with
            | sym _ _ => exact Or.inr ⟨_, rfl⟩
            | leafPlain _ hl => cases hl
          · rw [hv_sb] at href_range
            cases href_range with
            | leafPlain _ hl => cases hl
        dsimp only; rw [wpWith_pure]
        iapply epo_lupd_elim_fupd $$ Hwp₁
        iintro Hψ
        ihave Hsplit := hwf.copyTarget_split_p2 (ci := ci) (TermPost := TermPost)
          fr Ω_pl (pending.map Prod.fst) env₁ wit₁ extHook
          pl sp p_mr ty_mr t v v_copy τ newSyms upd a_out hstab hbounds hres hread htyPl
          hnoLoans hnoMut hnoBot hcopyTy hrefresh hfresh_pend heval_v $$ [Hpin Hbody₁]
        · iframe Hpin Hbody₁
        iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hpend₁ Hpool Hext Hψ Hk] Hsplit
        iintro ⟨%t_app, %rty, %v_sh, %R_pl,
          %⟨hty_eq, _hc_t, htr_t, hnc_t, hres_t, hsz_t, hwf_ty, hcopy_app, hshr_app,
            _hv_nb, hno_l, hnb_v, huc_v, hadt_v, _hnot_box, hagr₁₂, hscal, hDeref_r⟩,
          HR, Hbr⟩
        have hagr_tot : SymEnvValsAgreeOn (pushPendingAnons Ω_pl (pending.map Prod.fst)) env_exec (env₁.withVals upd) :=
          SymEnvValsAgreeOn_trans_sub hagr₀₁ hagr₁₂ (fun _ h => h) (fun _ h => h)
        have hsc_rel : ∀ mv, iprop(concretizesApp ctx.κ t_app v_sh mv 64) ⊢@{IProp GF}
            ⌜∀ s (hs : τ = .scalar s), CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) a_out) mv rty.ty⌝ := by
          intro mv; iintro #Hc0
          by_cases hex : ∃ s, τ = .scalar s
          · obtain ⟨s_k, hs_k⟩ := hex
            ihave %hr₀ := hscal s_k hs_k mv $$ Hc0
            ipureintro; intro s hs
            have rfl_s : s = s_k := by cases hs.symm.trans hs_k; rfl
            subst rfl_s; exact hr₀
          · ipureintro; intro s hs; exact False.elim (hex ⟨s, hs⟩)
        iexists t_app, rty, v_sh, R_pl
        isplitr
        · ipureintro
          exact ⟨hty_eq, htr_t, hnc_t, hres_t, hwf_ty, hsz_t, hcopy_app, hshr_app,
            hno_l, hnb_v, huc_v, hadt_v, hDeref_r⟩
        isplitl [HR]; · iexact HR
        icases Hbr with (⟨Hown, Hclose⟩ | ⟨%q_sh, Hshr, Hclose⟩)
        · ileft
          isplitl [Hown]; · iexact Hown
          iintro %mv #Hvv Hown' #Hc Hna2 HR'
          ihave %hsc := hsc_rel mv $$ Hc
          ihave Hcl := Hclose $$ %mv Hvv Hc HR' Hown' Hna2
          iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hpend₁ Hpool Hext Hψ Hk] Hcl
          iintro ⟨%wit₂, %hpres₂, Hbody₂, Hone₂⟩
          ihave Hsim₂ : CharonSimInvPending sc ci TermPost extPin fr Ω_pl
              (pending ++ [(v_copy, τ, mv, rty.ty)]) (env₁.withVals upd) extHook $$
              [Hbody₂ Hone₂ Hpend₁ Hpool Hext]
          · unfold CharonSimInvPending CharonStateInterpPending
            dsimp only
            isplitr; · ipureintro; exact hNoUb
            isplitr [Hpool Hext]
            · rw [show (pending ++ [(v_copy, τ, mv, rty.ty)]).map Prod.fst =
                  pending.map Prod.fst ++ [v_copy] by simp [List.map_append]]
              iexists wit₂; isplitl [Hbody₂]; · iexact Hbody₂
              iapply (PendingRuntimeMatch_append_singleton ci TermPost wit₂.L wit₂.Γ wit₂.Γ_symB wit₂.S
                wit₂.anonTy? wit₂.anonApp? wit₂.F_anon wit₂.llbcAnon Ω_pl pending v_copy τ mv rty.ty).2
              isplitl [Hpend₁]
              · iapply (PendingRuntimeMatch_mono_wit ci TermPost pending rfl hpres₂); iexact Hpend₁
              · iexact Hone₂
            · iframe Hpool Hext
          iapply Hk $$ %(env₁.withVals upd) %a_out %mv %rty.ty [] Hψ Hsim₂ Hvv
          ipureintro; exact ⟨hagr_tot, hsc, hbshape⟩
        · iright
          iexists q_sh
          isplitl [Hshr]; · iexact Hshr
          iintro %mv #Hvv Hshr' #Hc Hna2 HR'
          ihave %hsc := hsc_rel mv $$ Hc
          ihave Hcl := Hclose $$ %mv Hvv Hc HR' Hshr' Hna2
          iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hpend₁ Hpool Hext Hψ Hk] Hcl
          iintro ⟨%wit₂, %hpres₂, Hbody₂, Hone₂⟩
          ihave Hsim₂ : CharonSimInvPending sc ci TermPost extPin fr Ω_pl
              (pending ++ [(v_copy, τ, mv, rty.ty)]) (env₁.withVals upd) extHook $$
              [Hbody₂ Hone₂ Hpend₁ Hpool Hext]
          · unfold CharonSimInvPending CharonStateInterpPending
            dsimp only
            isplitr; · ipureintro; exact hNoUb
            isplitr [Hpool Hext]
            · rw [show (pending ++ [(v_copy, τ, mv, rty.ty)]).map Prod.fst =
                  pending.map Prod.fst ++ [v_copy] by simp [List.map_append]]
              iexists wit₂; isplitl [Hbody₂]; · iexact Hbody₂
              iapply (PendingRuntimeMatch_append_singleton ci TermPost wit₂.L wit₂.Γ wit₂.Γ_symB wit₂.S
                wit₂.anonTy? wit₂.anonApp? wit₂.F_anon wit₂.llbcAnon Ω_pl pending v_copy τ mv rty.ty).2
              isplitl [Hpend₁]
              · iapply (PendingRuntimeMatch_mono_wit ci TermPost pending rfl hpres₂); iexact Hpend₁
              · iexact Hone₂
            · iframe Hpool Hext
          iapply Hk $$ %(env₁.withVals upd) %a_out %mv %rty.ty [] Hψ Hsim₂ Hvv
          ipureintro; exact ⟨hagr_tot, hsc, hbshape⟩
  · iintro %mv %ty_mr Hupd; iexact Hupd

/-- `EvalOperandWithRange.copyStatic` pending soundness (`[P1-10]`, `[P1-B1]`, `[XM-EPO-1]`):
    evaluates `LPlaceWP mmPl` and `it_pl` in lockstep FIRST (emitting `placeStepPin`), then focuses
    `shrPlace` via `copyStatic_focus_p2` and pushes `.sym σ_new entry.symTy` in Mode B. -/
theorem evalOperand_copyStatic_pending_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (pending : List (PendingEntry T))
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_pl : SymId} {Ω Ω_pl : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {t : SymReadTarget} {gid : GlobalDeclId}
    {entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd sc.ctx} {σ_new : SymId}
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_pl Ω pl sp Ω_pl it_pl)
    (hfresh_pl : ∀ σ, s₀ ≤ σ → σ < s_pl → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false)
    (hbounds : PlaceBoundsOk Ω_pl sp)
    (hres : ResolvePlaceRead Ω_pl sp t)
    (ht : (t = .staticLoan entry.loanId entry.symTy [] ∧
            Ω_pl.getStaticLoan? entry.loanId = some entry.symTy) ∨ t = .global gid [])
    (hsglob : sc.sglobSig gid = some entry)
    (htyPl : ∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧
      entry.symTy.eqUpToRegions ty_pl = true)
    (hcopyTy : entry.symTy.isCopyable krate sc.opaqueAdts sc.ctx = true)
    (hfr_p : (pushPendingAnons Ω_pl (pending.map Prod.fst)).SymFresh σ_new)
    {mOp : PolyValueExpr} {mmOp : ValueExpr}
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Copy pl.erase) mOp)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier entry.symTy) → IProp GF) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            pure (env₁.insertVal σ_new entry.symTy entry.layer1, entry.layer1)) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω_pl (pending.map Prod.fst)) env_exec env_out ∧
          (∀ s (hs : entry.symTy = .scalar s),
            CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) a_out) mv ty_mr) ∧
          CharonEvalBoolShape sc (.sym σ_new entry.symTy) entry.symTy a_out⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω_pl
          (pending ++ [(.sym σ_new entry.symTy, entry.symTy, mv, ty_mr)]) env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ := by
  subst hth
  obtain ⟨n_pl, hexpr_at⟩ := hexpr
  have hok_t : t.isHoleTarget = true ∨ (∃ ℓ ty, t = .staticLoan ℓ ty []) ∨ (∃ g, t = .global g []) :=
    ht.elim (fun h1 => Or.inr (Or.inl ⟨_, _, h1.1⟩)) (fun h2 => Or.inr (Or.inr ⟨_, h2⟩))
  have hno_pm : ∀ base, pl.kind ≠ .Projection base .PtrMetadata := fun base hpm => by
    obtain ⟨sp₀, hsp₀⟩ := epo_evalPlaceAtRange_ptrMetadata_sp hexpr_at hpm
    exact epo_no_resolvePlaceRead_ptrMetadata (hsp₀ ▸ hres) hok_t
  have hnot_pack : packedSubsliceInfoAny? ctx.krate pl.erase = none :=
    epo_packedSubsliceInfoAny_none_of_not_subslice ctx.krate pl fun base f t' fe hsub => by
      obtain ⟨sp₀, f?, t?, hsp₀⟩ := epo_evalPlaceAtRange_subslice_sp hexpr_at hsub
      exact epo_no_resolvePlaceRead_subslice (hsp₀ ▸ hres) hok_t
  obtain ⟨mPl, mmPl, rfl, rfl, hpl_l, hpi_l⟩ := hwf.operandLoad_inv pl.erase true mOp mmOp (epo_erase_not_ptrMetadata hno_pm) hnot_pack hop hvi
  obtain ⟨eg₀, hresH, heg_mem, heg_loan, heg_ty, hrel_b⟩ := hwf.sglobSig_backed gid entry hsglob
  have hnoBor_t : entry.symTy.hasBorrows = false := hwf.sglobSig_noBorrows gid entry hsglob
  iintro Hsim Hwp Hk
  ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
  let th₀ : Thread (BasicMem T) :=
    { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
  iapply (LValWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
    (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask)
    (Φ := fun mv ty_mr => LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (Φ mv ty_mr))) $$ [Hsim Hwp Hk]
  · iapply (epo_lval_copy_shr_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ci.entryMask ci.entryMask th₀ mmPl
      (fun mv ty_mr => LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (Φ mv ty_mr)))
    iapply (LPlaceWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask)
      (Φ := fun p_mr ty_mr => iprop(∃ env₁ wit₁,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω_pl (pending.map Prod.fst)) env_exec env₁⌝ ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (pure (env₁.insertVal σ_new entry.symTy entry.layer1, entry.layer1)) Ψ ∗
        hwf.placeStepPin wit₁.placeValWit fr (pushPendingAnons Ω_pl (pending.map Prod.fst)) pl sp p_mr ty_mr ∗
        CharonSimInvPendingAt sc ci TermPost extPin fr Ω_pl pending env₁ wit₁ extHook))) $$ [Hsim Hwp] [Hk]
    · iapply (hwf.placeStep_lockstep_p2 fr Ω Ω_pl pending env_exec pl sp it_pl mPl mmPl false
        _ _ hstab hpl_ast ⟨n_pl, hexpr_at⟩ hfresh_pl hbounds hpl_l hpi_l) $$ Hsim Hwp
      iintro %env₁ %wit₁ %p_mr %ty_mr %hagr₀₁ Hwp₁ #Hpin Hsim₁
      iexists env₁, wit₁
      isplitr; · ipureintro; exact hagr₀₁
      iframe Hwp₁ Hpin Hsim₁
    · iintro %p_mr %ty_mr ⟨%env₁, %wit₁, %hagr₀₁, Hwp₁, #Hpin, Hsim₁⟩
      unfold CharonSimInvPendingAt
      icases Hsim₁ with ⟨%hNoUb, ⟨Hbody₁, Hpend₁⟩, Hpool, Hext⟩
      rw [wpWith_pure]
      iapply epo_lupd_elim_fupd $$ Hwp₁
      iintro Hψ
      ihave Hfoc := hwf.copyStatic_focus_p2 (ci := ci) (TermPost := TermPost)
        fr Ω_pl (pending.map Prod.fst) env₁ (F_upd := ci.entryMask) wit₁ extHook pl sp p_mr ty_mr
        t gid entry eg₀ hstab hbounds hres ht heg_mem heg_loan heg_ty hsglob htyPl hcopyTy hnoBor_t
        $$ [Hpin Hbody₁]
      · iframe Hpin Hbody₁
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hpend₁ Hpool Hext Hψ Hk] Hfoc
      iintro ⟨%q_read, %t_app, %rty, %u_pin, %R_pl, %wit₂,
        %⟨hty_eq, hpres₁₂, hc_t, htr_t, hnc_t, hres_t, hsz_t, hwf_ty, hshr_app,
          hu_nb, hno_l, hnb_v, huc_v, hadt_v, hnot_box, hscal, hDeref_r⟩,
        #HownRel, Hshr, HR, Hclose⟩
      ihave Hpend₂ := (PendingRuntimeMatch_mono_wit ci TermPost pending rfl hpres₁₂) $$ Hpend₁
      iexists q_read, t_app, rty, u_pin, R_pl
      isplitr
      · ipureintro; refine ⟨hty_eq, hwf_ty, hshr_app, fun mv => ?_⟩
        iintro ⟨Hc, Hna, Hp_e, HR0⟩
        ihave Hcd := hDeref_r mv $$ [Hc Hna HR0]
        · isplitl [Hc]; · iexact Hc
          iframe Hna HR0
        iapply wpi_wand $$ Hcd [Hp_e]
        iintro %u ⟨Hc', Hna', HR'⟩; cases u; iframe Hc' Hna' Hp_e HR'
      isplitl [Hshr]; · iexact Hshr
      isplitl [HR]; · iexact HR
      iintro %mv Hshr' #Hc Hna2 HR'
      ihave #Hvv := concretizesApp_valid hwf.hFuel ctx.κ t_app hres_t $$ Hc
      ihave Hcl := Hclose $$ %mv HR' Hshr'
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hpend₂ Hpool Hext Hψ Hk Hna2] Hcl
      iintro ⟨%D_deref, %hDeref_d, HD_d, Hbody₂⟩
      icases hwf.insertFreshSym_push_modeB_p2 ci.γt ci.γf fr Ω_pl (pending.map Prod.fst)
        env₁ wit₂ extHook σ_new entry.symTy entry.layer1 hresH eg₀.hiVal t_app u_pin
        hstab hfr_p hnoBor_t hrel_b hc_t hu_nb hnot_box
        $$ Hbody₂ HownRel Hna2 with ⟨%wit₃, %⟨hτ_u, ht_u, hl_u, hpres₂₃, hagr₁₂⟩, Hov₃, Hna₃, Hbody₃⟩
      ihave Hsim_out := CharonSimInvPending_snoc_of_wit hwf hNoUb wit₂ wit₃ rfl hpres₂₃
        hτ_u ht_u hl_u hc_t htr_t hnc_t hres_t hsz_t hwf_ty (by simp [SymVal.hasLoans])
        hu_nb hno_l hnb_v huc_v hadt_v (fun p_h v_in hb => False.elim (hnot_box p_h v_in hb)) hDeref_d
        $$ Hbody₃ Hpend₂ Hov₃ Hc Hna₃ Hvv HD_d Hpool Hext
      have hsc_rel : iprop(concretizesApp ctx.κ t_app u_pin mv 64) ⊢@{IProp GF}
          ⌜∀ s (hs : entry.symTy = .scalar s),
            CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) entry.layer1) mv rty.ty⌝ := by
        iintro #Hc0
        by_cases hex : ∃ s, entry.symTy = .scalar s
        · obtain ⟨s_k, hs_k⟩ := hex
          ihave %hr₀ := hscal hresH hrel_b s_k hs_k mv $$ Hc0
          ipureintro; intro s hs
          have rfl_s : s = s_k := by cases hs.symm.trans hs_k; rfl
          subst rfl_s; exact hr₀
        · ipureintro; intro s hs; exact False.elim (hex ⟨s, hs⟩)
      ihave %hsc := hsc_rel $$ Hc
      iapply Hk $$ %(env₁.insertVal σ_new entry.symTy entry.layer1) %entry.layer1 %mv %rty.ty [] Hψ Hsim_out Hvv
      ipureintro
      exact ⟨SymEnvValsAgreeOn_trans_sub hagr₀₁ hagr₁₂ (fun _ h => h) (fun _ h => h), hsc,
        fun hs => Or.inr ⟨σ_new, congrArg (SymVal.sym σ_new) hs⟩⟩
  · iintro %mv %ty_mr Hupd; iexact Hupd

/-- `[P1-EPO-2]` + `[XM-EPO-1]` `EvalOperandWithRange.copyDynStatic` pending soundness:
    evaluates `LPlaceWP mmPl` and `it_pl` in lockstep FIRST (emitting `placeStepPin`), then halves
    `dynStatRes` + focuses `shrPlace` at `(p_mr, ty_mr)` and pushes `.sym σ_new ty` in Mode B. -/
theorem evalOperand_copyDynStatic_pending_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (pending : List (PendingEntry T))
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_pl : SymId} {Ω Ω_pl : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {ℓ : LLBC.Loan} {ty : SymTy} {σ_new : SymId}
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_pl Ω pl sp Ω_pl it_pl)
    (hfresh_pl : ∀ σ, s₀ ≤ σ → σ < s_pl → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false)
    (hbounds : PlaceBoundsOk Ω_pl sp)
    (hres : ResolvePlaceRead Ω_pl sp (.staticLoan ℓ ty []))
    (hstat : Ω_pl.getStaticLoan? ℓ = some ty)
    (hnotGlob : ∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ)
    (htyPl : ∃ ty_pl, placeSymTy? krate sc.ctx.aliasFuel pl = some ty_pl ∧
      ty.eqUpToRegions ty_pl = true)
    (hcopyTy : ty.isCopyable krate sc.opaqueAdts sc.ctx = true)
    (hfr_p : (pushPendingAnons Ω_pl (pending.map Prod.fst)).SymFresh σ_new)
    {mOp : PolyValueExpr} {mmOp : ValueExpr}
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Copy pl.erase) mOp)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier ty) → IProp GF) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            match env₁.vals.stat ℓ ty with
            | some a => pure (env₁.insertVal σ_new ty a, a)
            | none => Aeneas.ITree.ub "missing dynStatic loan val") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω_pl (pending.map Prod.fst)) env_exec env_out ∧
          (∀ s (hs : ty = .scalar s),
            CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) a_out) mv ty_mr) ∧
          CharonEvalBoolShape sc (.sym σ_new ty) ty a_out⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω_pl
          (pending ++ [(.sym σ_new ty, ty, mv, ty_mr)]) env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ := by
  subst hth
  obtain ⟨n_pl, hexpr_at⟩ := hexpr
  have hok_t : (SymReadTarget.staticLoan ℓ ty []).isHoleTarget = true ∨
      (∃ ℓ' ty', SymReadTarget.staticLoan ℓ ty [] = .staticLoan ℓ' ty' []) ∨
      (∃ g, SymReadTarget.staticLoan ℓ ty [] = .global g []) :=
    Or.inr (Or.inl ⟨ℓ, ty, rfl⟩)
  have hno_pm : ∀ base, pl.kind ≠ .Projection base .PtrMetadata := fun base hpm => by
    obtain ⟨sp₀, hsp₀⟩ := epo_evalPlaceAtRange_ptrMetadata_sp hexpr_at hpm
    exact epo_no_resolvePlaceRead_ptrMetadata (hsp₀ ▸ hres) hok_t
  have hnot_pack : packedSubsliceInfoAny? ctx.krate pl.erase = none :=
    epo_packedSubsliceInfoAny_none_of_not_subslice ctx.krate pl fun base f t' fe hsub => by
      obtain ⟨sp₀, f?, t?, hsp₀⟩ := epo_evalPlaceAtRange_subslice_sp hexpr_at hsub
      exact epo_no_resolvePlaceRead_subslice (hsp₀ ▸ hres) hok_t
  obtain ⟨mPl, mmPl, rfl, rfl, hpl_l, hpi_l⟩ := hwf.operandLoad_inv pl.erase true mOp mmOp (epo_erase_not_ptrMetadata hno_pm) hnot_pack hop hvi
  have hstat_p : (pushPendingAnons Ω_pl (pending.map Prod.fst)).getStaticLoan? ℓ = some ty := by
    rw [pushPendingAnons_getStaticLoan?]; exact hstat
  iintro Hsim Hwp Hk
  ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
  let th₀ : Thread (BasicMem T) :=
    { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
  iapply (LValWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
    (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask)
    (Φ := fun mv ty_mr => LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (Φ mv ty_mr))) $$ [Hsim Hwp Hk]
  · iapply (epo_lval_copy_shr_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      ci.entryMask ci.entryMask th₀ mmPl
      (fun mv ty_mr => LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (Φ mv ty_mr)))
    iapply (LPlaceWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask)
      (Φ := fun p_mr ty_mr => iprop(∃ env₁ wit₁,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω_pl (pending.map Prod.fst)) env_exec env₁⌝ ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (match env₁.vals.stat ℓ ty with
           | some a => pure (env₁.insertVal σ_new ty a, a)
           | none => Aeneas.ITree.ub "missing dynStatic loan val") Ψ ∗
        hwf.placeStepPin wit₁.placeValWit fr (pushPendingAnons Ω_pl (pending.map Prod.fst)) pl sp p_mr ty_mr ∗
        CharonSimInvPendingAt sc ci TermPost extPin fr Ω_pl pending env₁ wit₁ extHook))) $$ [Hsim Hwp] [Hk]
    · iapply (hwf.placeStep_lockstep_p2 fr Ω Ω_pl pending env_exec pl sp it_pl mPl mmPl false
        _ _ hstab hpl_ast ⟨n_pl, hexpr_at⟩ hfresh_pl hbounds hpl_l hpi_l) $$ Hsim Hwp
      iintro %env₁ %wit₁ %p_mr %ty_mr %hagr₀₁ Hwp₁ #Hpin Hsim₁
      iexists env₁, wit₁
      isplitr; · ipureintro; exact hagr₀₁
      iframe Hwp₁ Hpin Hsim₁
    · iintro %p_mr %ty_mr ⟨%env₁, %wit₁, %hagr₀₁, Hwp₁, #Hpin, Hsim₁⟩
      unfold CharonSimInvPendingAt
      icases Hsim₁ with ⟨%hNoUb, ⟨Hbody₁, Hpend₁⟩, Hpool, Hext⟩
      icases PendingRuntimeMatch_allNoLoans $$ Hpend₁ with ⟨%hpend_nl, Hpend₁⟩
      icases hwf.dynStatRes_halve_keepAnons_p2 ci.γt ci.γf fr Ω_pl (pending.map Prod.fst)
        env₁ wit₁ extHook hstat_p hnotGlob $$ Hbody₁ with
        ⟨%e_dyn, %wit₂, %⟨hL₂, hS₂, hvw₂, hpres₁₂⟩, Htok, Hbody₂⟩
      rw [e_dyn.hstat]; dsimp only; rw [wpWith_pure]
      iapply epo_lupd_elim_fupd $$ Hwp₁
      iintro Hψ
      ihave Hpend₂ := (PendingRuntimeMatch_mono_wit ci TermPost pending rfl hpres₁₂) $$ Hpend₁
      let e_dyn₂ : DynStaticShrLoanReserveEntry T GF sc.env sc.ctx sc.bridge wit₂.S wit₂.L ci.γt env₁.vals ℓ ty :=
        hS₂ ▸ hL₂ ▸ e_dyn
      obtain ⟨he_eq, htok_ent⟩ := epo_transport_dynStatTok e_dyn hL₂ hS₂
      rw [← he_eq]
      ihave Htok₂ := htok_ent $$ Htok
      ihave Hpin₂ : hwf.placeStepPin wit₂.placeValWit fr (pushPendingAnons Ω_pl (pending.map Prod.fst)) pl sp p_mr ty_mr $$ []
      · rw [hvw₂]; iexact Hpin
      ihave Hfoc := hwf.copyDynStatic_focus_p2 (ci := ci) (TermPost := TermPost)
        fr Ω_pl (pending.map Prod.fst) env₁ (F_upd := ci.entryMask)
        wit₂ extHook pl sp p_mr ty_mr ℓ ty e_dyn₂ hpend_nl
        hbounds hres hstat_p htyPl hcopyTy $$ [Hpin₂ Hbody₂ Htok₂]
      · iframe Hpin₂ Hbody₂ Htok₂
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hpend₂ Hpool Hext Hψ Hk] Hfoc
      iintro ⟨%t_app, %rty, %R_pl,
        %⟨hty_eq, hc_t, htr_t, hnc_t, hres_t, hsz_t, hwf_ty, hshr_app, hnoBor_t,
          hu_nb, hno_l, hnb_v, huc_v, hadt_v, hnot_box, hscal, hDeref_r⟩,
        #HownRel, Hshr, HR, Hclose⟩
      iexists e_dyn₂.q_res.half, t_app, rty, e_dyn₂.u_pin, R_pl
      isplitr
      · ipureintro; refine ⟨hty_eq, hwf_ty, hshr_app, fun mv => ?_⟩
        iintro ⟨Hc, Hna, Hp_e, HR0⟩
        ihave Hcd := hDeref_r mv $$ [Hc Hna HR0]
        · isplitl [Hc]; · iexact Hc
          iframe Hna HR0
        iapply wpi_wand $$ Hcd [Hp_e]
        iintro %u ⟨Hc', Hna', HR'⟩; cases u; iframe Hc' Hna' Hp_e HR'
      isplitl [Hshr]; · iexact Hshr
      isplitl [HR]; · iexact HR
      iintro %mv _Hshr' #Hc Hna2 HR'
      ihave #Hvv := concretizesApp_valid hwf.hFuel ctx.κ t_app hres_t $$ Hc
      ihave Hcl := Hclose $$ %mv HR'
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hpend₂ Hpool Hext Hψ Hk Hna2] Hcl
      iintro ⟨%D_deref, %hDeref_d, HD_d, Hbody₂'⟩
      icases hwf.insertFreshSym_push_modeB_p2 ci.γt ci.γf fr Ω_pl (pending.map Prod.fst)
        env₁ wit₂ extHook σ_new ty e_dyn₂.a_l1 e_dyn₂.hres e_dyn₂.a_hi t_app e_dyn₂.u_pin
        hstab hfr_p hnoBor_t e_dyn₂.hrel hc_t hu_nb hnot_box
        $$ Hbody₂' HownRel Hna2 with ⟨%wit₃, %⟨hτ_u, ht_u, hl_u, hpres₂₃, hagr₁₂⟩, Hov₃, Hna₃, Hbody₃⟩
      ihave Hsim_out := CharonSimInvPending_snoc_of_wit hwf hNoUb wit₂ wit₃ rfl hpres₂₃
        hτ_u ht_u hl_u hc_t htr_t hnc_t hres_t hsz_t hwf_ty (by simp [SymVal.hasLoans])
        hu_nb hno_l hnb_v huc_v hadt_v (fun p_h v_in hb => False.elim (hnot_box p_h v_in hb)) hDeref_d
        $$ Hbody₃ Hpend₂ Hov₃ Hc Hna₃ Hvv HD_d Hpool Hext
      have hsc_rel : iprop(concretizesApp ctx.κ t_app e_dyn₂.u_pin mv 64) ⊢@{IProp GF}
          ⌜∀ s (hs : ty = .scalar s),
            CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) e_dyn₂.a_l1) mv rty.ty⌝ := by
        iintro #Hc0
        by_cases hex : ∃ s, ty = .scalar s
        · obtain ⟨s_k, hs_k⟩ := hex
          ihave %hr₀ := hscal s_k hs_k mv $$ Hc0
          ipureintro; intro s hs
          have rfl_s : s = s_k := by cases hs.symm.trans hs_k; rfl
          subst rfl_s; exact hr₀
        · ipureintro; intro s hs; exact False.elim (hex ⟨s, hs⟩)
      ihave %hsc := hsc_rel $$ Hc
      iapply Hk $$ %(env₁.insertVal σ_new ty e_dyn₂.a_l1) %e_dyn₂.a_l1 %mv %rty.ty [] Hψ Hsim_out Hvv
      ipureintro
      exact ⟨SymEnvValsAgreeOn_trans_sub hagr₀₁ hagr₁₂ (fun _ h => h) (fun _ h => h), hsc,
        fun hs => Or.inr ⟨σ_new, congrArg (SymVal.sym σ_new) hs⟩⟩
  · iintro %mv %ty_mr Hupd; iexact Hupd

/-- `[P1-EPO-1]`, `[P1-5]`, & `[XM-EPO-1]` `EvalOperandWithRange.move` pending soundness:
    evaluates `LPlaceWP mmPl` and `it_pl` in lockstep FIRST (emitting `placeStepPin`), then focuses
    `.localHole x C` at `(p_mr, ty_mr)`, moves `mv` out, deinitializes `ownPlace` to `.bot`, and
    repacks `v` into a Mode-B pending slot while writing `.bot τ` into `Ω'`. -/
theorem evalOperand_move_pending_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (pending : List (PendingEntry T))
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω_pl Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h : SymHole} {v : SymVal} {τ : SymTy}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier τ))
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω_pl it_pl)
    (hfresh_pl : ∀ σ, s₀ ≤ σ → σ < s₁ → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false)
    (hbounds : PlaceBoundsOk Ω_pl sp)
    (hres : ResolvePlace Ω_pl sp h)
    (hbox : noAliasedBoxDerefPtr (pushPendingAnons Ω_pl (pending.map Prod.fst)) sp = true ∨
      ∃ s, τ = .scalar s ∧ semValMatchesErasedTy krate sc.opaqueAdts v (.scalar s) = true)
    (hnotInShr : h.insideLoanShr = false)
    (hread : h.read? Ω_pl = some v)
    (hnoLoans : v.hasLoans = false) (hnoBot : v.srHasNoBot = true) (hnoIgn : v.hasIgnored = false)
    (_hnoBoxPtr : (boxDerefPtrPlacesInVal v).isEmpty = true)
    (hty : placeSymTy? krate sc.ctx.aliasFuel pl = some τ)
    (htym : semValMatchesErasedTy krate sc.opaqueAdts v τ = true)
    (hwrite : h.write? Ω_pl (.bot τ) = some Ω')
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_pl env.vals v τ a)
    {mOp : PolyValueExpr} {mmOp : ValueExpr}
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Move pl.erase) mOp)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            match valOf env₁ with
            | some a => pure (env₁, a)
            | none => Aeneas.ITree.ub "missing sym val") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω' (pending.map Prod.fst)) env_exec env_out ∧
          (∀ s (hs : τ = .scalar s),
            CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) a_out) mv ty_mr) ∧
          CharonEvalBoolShape sc v τ a_out⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' (pending ++ [(v, τ, mv, ty_mr)]) env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ := by
  subst hth
  cases h with
  | anonHole _ _ => have hl := epo_resolvePlace_hole_isLocal hres; simp [SymHole.isLocal] at hl
  | localHole x C =>
    have hmatch : symPlaceMatchesPlace pl sp = true := symPlaceMatchesPlace_of_evalPlaceRange hexpr
    obtain ⟨n_pl, hexpr_at⟩ := hexpr
    have hno_pm : ∀ base, pl.kind ≠ .Projection base .PtrMetadata := fun base hpm => by
      obtain ⟨sp₀, hsp₀⟩ := epo_evalPlaceAtRange_ptrMetadata_sp hexpr_at hpm
      exact epo_no_resolvePlace_ptrMetadata (hsp₀ ▸ hres)
    have hnot_pack : packedSubsliceInfoAny? ctx.krate pl.erase = none :=
      epo_packedSubsliceInfoAny_none_of_not_subslice ctx.krate pl fun base f t' fe hsub => by
        obtain ⟨sp₀, f?, t?, hsp₀⟩ := epo_evalPlaceAtRange_subslice_sp hexpr_at hsub
        exact epo_no_resolvePlace_subslice (hsp₀ ▸ hres)
    obtain ⟨mPl, mmPl, rfl, rfl, hpl_l, hpi_l⟩ := hwf.operandLoad_inv pl.erase false mOp mmOp (epo_erase_not_ptrMetadata hno_pm) hnot_pack hop hvi
    obtain ⟨han_w, _, _, _⟩ := localHole_write?_comm_pushPendingAnons hwrite (pending.map Prod.fst)
    have hsub_w := localHole_write_bot_allSyms_allLoans_sub hwrite (pending.map Prod.fst)
    iintro Hsim Hwp Hk
    ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
    let th₀ : Thread (BasicMem T) :=
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }
    iapply (LValWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask)
      (Φ := fun mv ty_mr => LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (Φ mv ty_mr))) $$ [Hsim Hwp Hk]
    · iapply (epo_lval_load_live_move_wand ctx.κ ci.γt ci.γf
        (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ci.entryMask ci.entryMask th₀ mmPl
        (fun mv ty_mr => LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (Φ mv ty_mr)))
      iapply (LPlaceWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask)
        (Φ := fun p_mr ty_mr => iprop(∃ env₁ wit₁,
          ⌜SymEnvValsAgreeOn (pushPendingAnons Ω_pl (pending.map Prod.fst)) env_exec env₁⌝ ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (match valOf env₁ with
             | some a => pure (env₁, a)
             | none => Aeneas.ITree.ub "missing sym val") Ψ ∗
          hwf.placeStepPin wit₁.placeValWit fr (pushPendingAnons Ω_pl (pending.map Prod.fst)) pl sp p_mr ty_mr ∗
          CharonSimInvPendingAt sc ci TermPost extPin fr Ω_pl pending env₁ wit₁ extHook))) $$ [Hsim Hwp] [Hk]
      · iapply (hwf.placeStep_lockstep_p2 fr Ω Ω_pl pending env_exec pl sp it_pl mPl mmPl false
          _ _ hstab hpl_ast ⟨n_pl, hexpr_at⟩ hfresh_pl hbounds hpl_l hpi_l) $$ Hsim Hwp
        iintro %env₁ %wit₁ %p_mr %ty_mr %hagr₀₁ Hwp₁ #Hpin Hsim₁
        iexists env₁, wit₁
        isplitr; · ipureintro; exact hagr₀₁
        iframe Hwp₁ Hpin Hsim₁
      · iintro %p_mr %ty_mr ⟨%env₁, %wit₁, %hagr₀₁, Hwp₁, #Hpin, Hsim₁⟩
        unfold CharonSimInvPendingAt
        icases Hsim₁ with ⟨%hNoUb, ⟨Hbody₁, Hpend₁⟩, Hpool, Hext⟩
        cases hvo : valOf env₁ with
        | none =>
          dsimp only
          iapply (epo_lupd_ub_elim (sc.MSpecs ci.γt) hNoUb "missing sym val" Ψ); iexact Hwp₁
        | some a_out =>
          have heval_v : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_pl env₁.vals v τ a_out :=
            (hval env₁ a_out).mp hvo
          dsimp only; rw [wpWith_pure]
          iapply epo_lupd_elim_fupd $$ Hwp₁
          iintro Hψ
          have hnotInShr' : C.insideLoanShr = false := hnotInShr
          ihave Hmv := hwf.moveHole_repack_p2 (ci := ci) (TermPost := TermPost)
            fr Ω_pl Ω' (pending.map Prod.fst) env₁ (F_upd := ci.entryMask)
            wit₁ extHook pl sp p_mr ty_mr x C v τ hstab hmatch hbounds hres hbox hnotInShr' hread
            hnoLoans hnoBot hnoIgn hty htym hwrite $$ [Hpin Hbody₁]
          · iframe Hpin Hbody₁
          iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hpend₁ Hpool Hext Hψ Hk] Hmv
          iintro ⟨%mv, %D, %⟨hwf_ty, hscal, hDeref⟩, #Hvv, Hpts, HD, Hclose⟩
          have hagr_tot : SymEnvValsAgreeOn (pushPendingAnons Ω' (pending.map Prod.fst)) env_exec env₁ :=
            SymEnvValsAgreeOn_mono_state hagr₀₁ hsub_w.1 hsub_w.2
          have hsc : ∀ s (hs : τ = .scalar s),
              CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) a_out) mv ty_mr := fun s hs => by
            have heval₀ : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_pl env₁.vals v (.scalar s)
                (cast (congrArg sc.ctx.carrier hs) a_out) := by subst hs; exact heval_v
            exact hscal s hs (cast (congrArg sc.ctx.carrier hs) a_out) heval₀
          iexists mv, D
          isplitr; · ipureintro; exact ⟨hwf_ty, hDeref⟩
          isplitl [Hpts]; · iexact Hpts
          isplitl [HD]; · iexact HD
          iintro Huninit HD'
          ihave Hcl := Hclose $$ Huninit HD'
          iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hpend₁ Hpool Hext Hψ Hk] Hcl
          iintro ⟨%wit₂, %hpres₂, Hbody₂, Hone₂⟩
          ihave Hsim₂ : CharonSimInvPending sc ci TermPost extPin fr Ω'
              (pending ++ [(v, τ, mv, ty_mr)]) env₁ extHook $$
              [Hbody₂ Hone₂ Hpend₁ Hpool Hext]
          · unfold CharonSimInvPending CharonStateInterpPending
            dsimp only
            isplitr; · ipureintro; exact hNoUb
            isplitr [Hpool Hext]
            · rw [show (pending ++ [(v, τ, mv, ty_mr)]).map Prod.fst =
                  pending.map Prod.fst ++ [v] by simp [List.map_append]]
              iexists wit₂; isplitl [Hbody₂]; · iexact Hbody₂
              iapply (PendingRuntimeMatch_append_singleton ci TermPost wit₂.L wit₂.Γ wit₂.Γ_symB wit₂.S
                wit₂.anonTy? wit₂.anonApp? wit₂.F_anon wit₂.llbcAnon Ω' pending v τ mv ty_mr).2
              isplitl [Hpend₁]
              · iapply (PendingRuntimeMatch_mono_wit ci TermPost pending han_w.symm hpres₂); iexact Hpend₁
              · iexact Hone₂
            · iframe Hpool Hext
          icases CharonSimInvPending_stateWF $$ Hsim₂ with ⟨%hwf_p₂, Hsim₂⟩
          have hbshape : CharonEvalBoolShape sc v τ a_out := fun hs => by
            have heval_b : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_pl env₁.vals v (.scalar .Bool)
                (cast (congrArg sc.ctx.carrier hs) a_out) := by
              subst hs; exact heval_v
            rcases epo_evalSymVal_bool_tri heval_b hnoLoans with hv_b | ⟨σ₀, hv_s⟩ | ⟨σ₀, hv_sb⟩
            · exact Or.inl hv_b
            · exact Or.inr ⟨σ₀, hv_s⟩
            · exfalso
              let Ω_pre := pushPendingAnons Ω' (pending.map Prod.fst)
              have heq_p : pushPendingAnons Ω' ((pending ++ [(v, τ, mv, ty_mr)]).map Prod.fst) =
                  pushPendingAnon Ω_pre v := by
                simp [Ω_pre, pushPendingAnons_append, pushPendingAnons_cons, pushPendingAnons_nil]
              unfold StateWFWithPending at hwf_p₂
              rw [heq_p] at hwf_p₂
              have hv_wf : ValWF krate false v :=
                hwf_p₂.partialWF.anonsWF Ω_pre.freshAnon v (SymState.getAnon?_setAnon_self Ω_pre Ω_pre.freshAnon v)
              rw [hv_sb] at hv_wf
              simp [ValWF, SymVal.wf, SymTy.hasBorrows] at hv_wf
          iapply Hk $$ %env₁ %a_out %mv %ty_mr [] Hψ Hsim₂ Hvv
          ipureintro; exact ⟨hagr_tot, hsc, hbshape⟩
    · iintro %mv %ty_mr Hupd; iexact Hupd

/-- Pure `ConstExpr` (`Bool`, `UInt`, `SInt`, `Char`, `FnDef`, `Unit`) pending soundness. -/
theorem evalOperand_constPure_pending_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (pending : List (PendingEntry T))
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {Ω : SymState} (env_exec : SymExecEnv sc.ctx)
    {c : MiniRust.LLBC.Reg.ConstExpr} {v : SymVal} {τ : SymTy} (a : sc.ctx.carrier τ)
    (hkind :
      (∃ b, c.kind = .Bool b ∧ v = .bool b ∧ τ = .scalar .Bool ∧ HEq a (cast sc.ctx.carrier_bool.symm b)) ∨
      (∃ (uty : UIntTy) (n : Int) (u : Aeneas.Std.UScalar 64 uty),
        c.kind = .Integer { ty := .Unsigned uty, value := n } ∧
        Aeneas.Std.UScalar.ofInt? 64 uty n = some u ∧
        v = .int (.Unsigned uty) n ∧ τ = .scalar (.Integer (.Unsigned uty)) ∧
        HEq a (cast (sc.ctx.carrier_uint uty).symm u)) ∨
      (∃ (ity : IntTy) (n : Int) (i : Aeneas.Std.IScalar 64 ity),
        c.kind = .Integer { ty := .Signed ity, value := n } ∧
        Aeneas.Std.IScalar.ofInt? 64 ity n = some i ∧
        v = .int (.Signed ity) n ∧ τ = .scalar (.Integer (.Signed ity)) ∧
        HEq a (cast (sc.ctx.carrier_int ity).symm i)) ∨
      (∃ ch, c.kind = .Char ch ∧ v = .char ch ∧ τ = .scalar .Char ∧ HEq a (cast sc.ctx.carrier_char.symm ch)) ∨
      (∃ (fp : FnPtr) (rs : List RegionVar) (heq : sc.ctx.carrier (.fnDef fp.erase rs) = Unit),
        c.kind = .FnDef fp ∧ v = .fnDef fp.erase ∧ τ = .fnDef fp.erase rs ∧ HEq a (cast heq.symm ())) ∨
      (c.kind = .Adt none [] ∧ v = .tuple [] ∧ τ = .unit ∧ HEq a (cast sc.ctx.carrier_unit.symm ())))
    {mOp : PolyValueExpr} {mmOp : ValueExpr}
    (hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const c.erase) mOp)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (env_exec, a)) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω (pending.map Prod.fst)) env_exec env_out ∧
          (∀ s (hs : τ = .scalar s),
            CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) a_out) mv ty_mr) ∧
          CharonEvalBoolShape sc v τ a_out⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω (pending ++ [(v, τ, mv, ty_mr)]) env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ := by
  subst hth
  iintro Hsim Hwp Hk
  icases CharonSimInvPending_stateWF $$ Hsim with ⟨%hwf_p, Hsim⟩
  have hwf_next : StateWF krate sc.opaqueAdts sc.ext
      (pushPendingAnons Ω (pending.map Prod.fst ++ [v])) := by
    have hv_clean : ValWF krate false v ∧ v.hasLoans = false ∧ v.hasMutOrResBorrows = false ∧
        (∀ σ ρ, v.countSymBRegion σ ρ = 0) ∧ symsInVal v = [] ∧ shrBorrowsInVal v = [] := by
      rcases hkind with ⟨_, _, rfl, _, _⟩ | ⟨_, _, _, _, _, rfl, _, _⟩ | ⟨_, _, _, _, _, rfl, _, _⟩ |
          ⟨_, _, rfl, _, _⟩ | ⟨_, _, _, _, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
      · exact ⟨by simp [ValWF, SymVal.wf], by simp [SymVal.hasLoans], by simp [SymVal.hasMutOrResBorrows],
          symVal_countSymBRegion_leaf _ trivial, symsInVal_leaf _ trivial, shrBorrowsInVal_leaf _ trivial⟩
      · exact ⟨by simp [ValWF, SymVal.wf], by simp [SymVal.hasLoans], by simp [SymVal.hasMutOrResBorrows],
          symVal_countSymBRegion_leaf _ trivial, symsInVal_leaf _ trivial, shrBorrowsInVal_leaf _ trivial⟩
      · exact ⟨by simp [ValWF, SymVal.wf], by simp [SymVal.hasLoans], by simp [SymVal.hasMutOrResBorrows],
          symVal_countSymBRegion_leaf _ trivial, symsInVal_leaf _ trivial, shrBorrowsInVal_leaf _ trivial⟩
      · exact ⟨by simp [ValWF, SymVal.wf], by simp [SymVal.hasLoans], by simp [SymVal.hasMutOrResBorrows],
          symVal_countSymBRegion_leaf _ trivial, symsInVal_leaf _ trivial, shrBorrowsInVal_leaf _ trivial⟩
      · exact ⟨by simp [ValWF, SymVal.wf], by simp [SymVal.hasLoans], by simp [SymVal.hasMutOrResBorrows],
          symVal_countSymBRegion_leaf _ trivial, symsInVal_leaf _ trivial, shrBorrowsInVal_leaf _ trivial⟩
      · exact ⟨by simp [ValWF, SymVal.wf], by simp [SymVal.hasLoans], by simp [SymVal.hasMutOrResBorrows],
          (fun σ ρ => by simp [symVal_countSymBRegion_tuple]),
          by simp [symsInVal, collectInVal_tuple], by simp [shrBorrowsInVal, collectInVal_tuple]⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv_clean
    exact hwf_p.push_copy h1 h2 h3 h4 (by rw [h5]; exact List.nodup_nil)
      (fun _ hm => by rw [h5] at hm; cases hm) (fun _ hm => by rw [h6] at hm; cases hm)
  icases epo_simInvPending_elim $$ Hsim with ⟨%hNoUb, ⟨%wit₀, Hbody₀, Hpend₀⟩, Hpool, Hext⟩
  rw [wpWith_pure]
  iapply (LValWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
  imod Hwp with Hψ
  imodintro
  obtain ⟨t_src, rty_src, v_llbc, mv,
    hc_t, htr_t, hnc_t, hres_t, hsz_t, hwf_ty, hnoSafe, hnl_v,
    hv_nb, hno_l, hnb_v, huc_v, hadt_v, hnot_box, hscal, hlval_wp, hpush⟩ :=
    hwf.constPure_push_p2 ci.γt ci.γf fr Ω (pending.map Prod.fst) env_exec
      wit₀ extHook c v τ a mOp mmOp hstab hwf_next hkind hop hvi
  icases hpush $$ Hbody₀ with ⟨#Hvv, #Hc, Hna, %wit₁, %⟨hτ_u, ht_u, hl_u, hpres₁⟩, Hov₁, Hbody₁⟩
  ihave Hsim_out := CharonSimInvPending_snoc_noSafePtrs hwf hNoUb wit₀ wit₁ rfl hpres₁
    hτ_u ht_u hl_u hc_t htr_t hnc_t hres_t hsz_t hwf_ty hnoSafe hnl_v
    hv_nb hno_l hnb_v huc_v hadt_v (fun p_h v_in hb => False.elim (hnot_box p_h v_in hb))
    $$ Hbody₁ Hpend₀ Hov₁ Hc Hna Hvv Hpool Hext
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
    (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask)
    (Φ := fun mv' ty' => iprop(⌜mv' = mv ∧ ty' = rty_src.ty⌝)))
    $$ [Hψ Hsim_out Hk] []
  · iintro %mv' %ty' %⟨hmv_eq, hty_eq⟩
    rw [hmv_eq, hty_eq]
    have hbshape : CharonEvalBoolShape sc v τ a := fun hs => by
      rcases hkind with ⟨b, _, hv, hτ, ha⟩ | ⟨_, _, _, _, _, _, hτ, _⟩ | ⟨_, _, _, _, _, _, hτ, _⟩ |
          ⟨_, _, _, hτ, _⟩ | ⟨_, _, _, _, _, hτ, _⟩ | ⟨_, _, hτ, _⟩
      · subst hv hτ
        cases hs
        rw [eq_of_heq ha]
        exact Or.inl (congrArg SymVal.bool (epo_cast_symm_self sc.ctx.carrier_bool b).symm)
      all_goals cases hs.symm.trans hτ
    iapply Hk $$ %env_exec %a %mv %rty_src.ty [] Hψ Hsim_out Hvv
    ipureintro; exact ⟨SymEnvValsAgreeOn_refl _ _, hscal, hbshape⟩
  · iapply (hlval_wp (threadWP pc.env TermPost) ci.tid ci.entryMask
      { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })

/-- `[P1-10]` Literal-global `ConstExpr` (`.RefGlobal` & `.Str`) pending soundness. -/
theorem evalOperand_constGlobal_pending_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (pending : List (PendingEntry T))
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {Ω : SymState} (env_exec : SymExecEnv sc.ctx)
    {c : MiniRust.LLBC.Reg.ConstExpr} {gid : GlobalDeclId}
    {entry : Aeneas.Sym.StaticGlobalEntry Eff krate fd sc.ctx}
    {v : SymVal} {τ : SymTy} (a : sc.ctx.carrier τ)
    (hsglob : sc.sglobSig gid = some entry)
    (hstat : Ω.getStaticLoan? entry.loanId = some entry.symTy)
    (hv_eq : v = .borrowShr entry.loanId entry.symTy)
    (hτ_eq : τ = .ref .erased entry.symTy .Shared)
    (hkind : (∃ gs, c.kind = .RefGlobal gid gs) ∨
      (∃ (s : String) (hty : entry.symTy = .slice (.scalar (.Integer (.Unsigned .U8)))),
        c.kind = .Str s ∧
        (cast (sc.ctx.carrier_slice (.scalar (.Integer (.Unsigned .U8))))
          (cast (congrArg sc.ctx.carrier hty) entry.layer1)).map
          (fun u => (cast (sc.ctx.carrier_uint .U8) u).val.toNat) =
          s.toUTF8.toList.map UInt8.toNat))
    {mOp : PolyValueExpr} {mmOp : ValueExpr}
    (hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle (.Const c.erase) mOp)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (env_exec, a)) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω (pending.map Prod.fst)) env_exec env_out ∧
          (∀ s (hs : τ = .scalar s),
            CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) a_out) mv ty_mr) ∧
          CharonEvalBoolShape sc v τ a_out⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω (pending ++ [(v, τ, mv, ty_mr)]) env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ := by
  subst hth hv_eq hτ_eq
  obtain ⟨eg₀, _, heg_mem, heg_loan, heg_ty, _⟩ := hwf.sglobSig_backed gid entry hsglob
  have hstat_p : (pushPendingAnons Ω (pending.map Prod.fst)).getStaticLoan? entry.loanId = some entry.symTy := by
    rw [pushPendingAnons_getStaticLoan?]; exact hstat
  iintro Hsim Hwp Hk
  icases CharonSimInvPending_stateWF $$ Hsim with ⟨%hwf_p, Hsim⟩
  have hwf_next : StateWF krate sc.opaqueAdts sc.ext
      (pushPendingAnons Ω (pending.map Prod.fst ++ [.borrowShr entry.loanId entry.symTy])) := by
    have hcon_shr : (pushPendingAnons Ω (pending.map Prod.fst)).containsLoanShr entry.loanId :=
      Or.inr (Or.inr (Or.inl (by simp [hstat_p])))
    exact hwf_p.push_copy
      (by simp [ValWF, SymVal.wf])
      (by simp [SymVal.hasLoans])
      (by simp [SymVal.hasMutOrResBorrows])
      (symVal_countSymBRegion_leaf _ trivial)
      (by rw [symsInVal_leaf _ trivial]; exact List.nodup_nil)
      (fun _ hm => by rw [symsInVal_leaf _ trivial] at hm; cases hm)
      (fun ℓ hm => by
        rw [shrBorrowsInVal_borrowShr, List.mem_singleton] at hm; subst hm
        exact ⟨hcon_shr, fun hl => hwf_p.countingWF.shrBacked.extShrDisjShr _ hl hcon_shr⟩)
  icases epo_simInvPending_elim $$ Hsim with ⟨%hNoUb, ⟨%wit₀, Hbody₀, Hpend₀⟩, Hpool, Hext⟩
  obtain ⟨t_ref, rty_ref, p_glob, hc_t, htr_t, hnc_t, hres_t, hsz_t, hwf_ty, hfrz, hDeref_g, hlval_wp, hpush⟩ :=
    hwf.constGlobal_push_p2 ci.γt ci.γf fr Ω (pending.map Prod.fst)
      env_exec wit₀ extHook c gid entry eg₀ mOp mmOp hstab heg_mem heg_loan heg_ty hsglob hstat_p hkind hop hvi
      hwf_next
  rw [wpWith_pure]
  iapply (LValWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
  imod Hwp with Hψ
  ihave Hpush := hpush $$ Hbody₀
  imod Hpush with ⟨#Hsglob, #Hvv, #Hc, Hna, %wit₁, %⟨hτ_u, ht_u, hl_u, hpres₁⟩, Hov₁, Hbody₁⟩
  imodintro
  have hDeref_ref : iprop(concretizesApp ctx.κ t_ref (.borrowShr eg₀.staticLoan) (.Ptr p_glob.ptr) 64 ∗
      (evalTyAppPreds ctx.κ t_ref).ownNoAddr ci.γt (.borrowShr eg₀.staticLoan) ∗ sc.sglob.inv) ⊢@{IProp GF}
    WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr p_glob.ptr) rty_ref.ty).run) @>
      langH T (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost; ⊤
      {{ fun () => iprop(concretizesApp ctx.κ t_ref (.borrowShr eg₀.staticLoan) (.Ptr p_glob.ptr) 64 ∗
        (evalTyAppPreds ctx.κ t_ref).ownNoAddr ci.γt (.borrowShr eg₀.staticLoan) ∗ sc.sglob.inv) }} := by
    iintro ⟨#Hc0, Hna0, #Hsg0⟩
    ihave Hwp_g := hDeref_g (threadWP pc.env TermPost) ci.tid $$ Hsg0
    iapply wpi_wand $$ Hwp_g
    iintro %u _; cases u
    isplitr
    · iexact Hc0
    · isplitl [Hna0]
      · iexact Hna0
      · iexact Hsg0
  ihave Hsim_out := CharonSimInvPending_snoc_of_wit hwf hNoUb wit₀ wit₁ rfl hpres₁
    hτ_u ht_u hl_u hc_t htr_t hnc_t hres_t hsz_t hwf_ty (by simp [SymVal.hasLoans])
    (by simp) (by simp [LLBCVal.hasOuterLoan]) (by simp [LLBCVal.hasNoBot])
    (by simp [LLBCVal.hasNoOuterUnsafeCell]) (Or.inl hfrz) (fun _ _ hb => by cases hb) hDeref_ref
    $$ Hbody₁ Hpend₀ Hov₁ Hc Hna Hvv Hsglob Hpool Hext
  ihave Hlval_g := hlval_wp (threadWP pc.env TermPost) ci.tid ci.entryMask
    { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } $$ Hsglob
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
    (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask)
    (Φ := fun mv' ty' => iprop(⌜mv' = .Ptr p_glob.ptr ∧ ty' = rty_ref.ty⌝)))
    $$ [Hψ Hsim_out Hk] Hlval_g
  iintro %mv' %ty' %⟨hmv_eq, hty_eq⟩
  rw [hmv_eq, hty_eq]
  iapply Hk $$ %env_exec %a %(.Ptr p_glob.ptr) %rty_ref.ty [] Hψ Hsim_out Hvv
  ipureintro
  exact ⟨SymEnvValsAgreeOn_refl _ _, (fun _ hs => by cases hs), (fun hs => by cases hs)⟩

/-! ### 3.3 Unified 12-Constructor `evalOperandRange_pending_sound`, `evalOperand_sound`, `evalOperand_bool_sound`, & `evalOperands*` -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
private theorem epo_disj_of_placeAtRange
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {vs : List SymVal}
    {n : Nat} {s₀ s_pl : SymId} {Ω Ω_pl : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hs₀ : (pushPendingAnons Ω vs).freshSym ≤ s₀)
    (_hexpr : EvalPlaceExprAtRange krate ctx sglobSig opaqueAdts n s₀ s_pl Ω pl sp Ω_pl it_pl) :
    ∀ σ, s₀ ≤ σ → σ < s_pl → ∀ w ∈ vs, w.containsSym σ = false :=
  fun _ hle _ => disj_pending_of_freshSym_le (Nat.le_trans hs₀ hle)

/-- Extended unified Layer-1 to Layer-3 soundness covering all **12** constructors of
    `EvalOperandWithRange` over `[s₀, s₁)` and `CharonSimInvPending`, additionally exposing
    `CharonEvalBoolShape sc v_op τ_op a_out` (`[P1-EPO-1]`, `[P1-EPO-2]`, `[P1-10]`, `[P1-B1]`, `[P2-EPO-1]`). -/
theorem evalOperandRange_pending_sound_ext
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (pending : List (PendingEntry T))
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {op : MiniRust.LLBC.Reg.Operand} {v_op : SymVal} {τ_op : SymTy}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_op)}
    (hs₀ : (pushPendingAnons Ω (pending.map Prod.fst)).freshSym ≤ s₀)
    (hop_eval : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω op v_op τ_op Ω' it_op)
    {mOp : PolyValueExpr} {mmOp : ValueExpr}
    (hop_ast : fdOperandAstWf krate fd sc.ctx.aliasFuel op = true)
    (hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ_op) → IProp GF)
    (hpend_box : (∀ w ∈ pending.map Prod.fst, boxDerefPtrPlacesInVal w = []) ∨ ∃ s, τ_op = .scalar s := by
      first | exact Or.inl (by intro _ h; cases h) | exact Or.inr ⟨_, rfl⟩) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_op env_exec) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω' (pending.map Prod.fst)) env_exec env_out ∧
          (pushPendingAnons Ω' (pending.map Prod.fst ++ [v_op])).freshSym ≤ s₁ ∧
          (∀ s (hs : τ_op = .scalar s),
            CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) a_out) mv ty_mr) ∧
          CharonEvalBoolShape sc v_op τ_op a_out⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' (pending ++ [(v_op, τ_op, mv, ty_mr)]) env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ := by
  have hs₁ : (pushPendingAnons Ω' (pending.map Prod.fst ++ [v_op])).freshSym ≤ s₁ :=
    evalOperandRange_freshSym_le hs₀ hop_eval
  obtain ⟨n, hn⟩ := hop_eval
  iintro Hsim Hwp Hk
  cases hn with
  | copy valOf hexpr hbounds hres hread htyPl hnoLoans hnoMut hnoBot hcopyTy hrefresh hval =>
    have hs_pl := evalPlaceExprRange_freshSym_le hs₀ ⟨n, hexpr⟩
    have hfresh_pl := epo_disj_of_placeAtRange hs₀ hexpr
    have href_ex : RefreshCopyVal krate sc.ctx _ _ v_op _ _ :=
      ⟨_, _, freshSym_base_le_of_pushed hs_pl, hrefresh⟩
    have hfresh_pend : ∀ σ ∈ symsInVal v_op, ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false := by
      obtain ⟨hsy_c, _, hb_c, _, _, _, _, _⟩ := refreshCopyValRange_props hrefresh
      intro σ hσ; rw [hsy_c] at hσ
      exact disj_pending_of_freshSym_le (Nat.le_trans hs_pl (hb_c σ hσ).2.1)
    iapply (evalOperand_copy_pending_sound hwf hstab pending fr th hth env_exec valOf ⟨n, hexpr⟩
      hfresh_pl hbounds hres hread htyPl hnoLoans hnoMut hnoBot hcopyTy href_ex hfresh_pend hval
      (by simpa [fdOperandAstWf] using hop_ast) hop hvi Φ Ψ) $$ Hsim [Hwp]
    · iapply (epo_wp_congr_wand (sc.MSpecs ci.γt) Ψ) $$ [] Hwp
      ipureintro; dsimp only; congr; funext env₁; cases valOf env₁ <;> rfl
    · iintro %e %a %m %t %⟨ha, hsc, hbsh⟩ Hψ Hs Hv; iapply Hk $$ %e %a %m %t [] Hψ Hs Hv; ipureintro; exact ⟨ha, hs₁, hsc, hbsh⟩
  | copyStatic hexpr hbounds hres ht hsglob htyPl hcopyTy _hfr hbounds_sym =>
    have hs_pl := evalPlaceExprRange_freshSym_le hs₀ ⟨n, hexpr⟩
    have hfresh_pl := epo_disj_of_placeAtRange hs₀ hexpr
    have hfr_p := symFresh_of_freshSym_le (Nat.le_trans hs_pl hbounds_sym.1)
    iapply (evalOperand_copyStatic_pending_sound hwf hstab pending fr th hth env_exec ⟨n, hexpr⟩
      hfresh_pl hbounds hres ht hsglob htyPl hcopyTy hfr_p
      (by simpa [fdOperandAstWf] using hop_ast) hop hvi Φ Ψ) $$ Hsim [Hwp]
    · iapply (epo_wp_congr_wand (sc.MSpecs ci.γt) Ψ) $$ [] Hwp
      ipureintro; rfl
    · iintro %e %a %m %t %⟨ha, hsc, hbsh⟩ Hψ Hs Hv; iapply Hk $$ %e %a %m %t [] Hψ Hs Hv; ipureintro; exact ⟨ha, hs₁, hsc, hbsh⟩
  | copyDynStatic hexpr hbounds hres hstat hnotGlob htyPl hcopyTy _hfr hbounds_sym =>
    have hs_pl := evalPlaceExprRange_freshSym_le hs₀ ⟨n, hexpr⟩
    have hfresh_pl := epo_disj_of_placeAtRange hs₀ hexpr
    have hfr_p := symFresh_of_freshSym_le (Nat.le_trans hs_pl hbounds_sym.1)
    iapply (evalOperand_copyDynStatic_pending_sound hwf hstab pending fr th hth env_exec ⟨n, hexpr⟩
      hfresh_pl hbounds hres hstat hnotGlob htyPl hcopyTy hfr_p
      (by simpa [fdOperandAstWf] using hop_ast) hop hvi Φ Ψ) $$ Hsim [Hwp]
    · iapply (epo_wp_congr_wand (sc.MSpecs ci.γt) Ψ) $$ [] Hwp
      ipureintro; dsimp only; congr; funext env₁; cases env₁.vals.stat _ τ_op <;> rfl
    · iintro %e %a %m %t %⟨ha, hsc, hbsh⟩ Hψ Hs Hv; iapply Hk $$ %e %a %m %t [] Hψ Hs Hv; ipureintro; exact ⟨ha, hs₁, hsc, hbsh⟩
  | move valOf hexpr hbounds hres hbox hnotInShr hread hnoLoans hnoBot hnoIgn hnoBoxPtr hty htym hwrite hval =>
    have hfresh_pl := epo_disj_of_placeAtRange hs₀ hexpr
    have hbox_p : noAliasedBoxDerefPtr (pushPendingAnons _ (pending.map Prod.fst)) _ = true ∨
        ∃ s, τ_op = .scalar s ∧ semValMatchesErasedTy krate sc.opaqueAdts v_op (.scalar s) = true :=
      match hpend_box with
      | .inl hpb => .inl (epo_noAliasedBoxDerefPtr_pushPendingAnons hbox hpb)
      | .inr ⟨s, hs⟩ => .inr ⟨s, hs, hs ▸ htym⟩
    iapply (evalOperand_move_pending_sound hwf hstab pending fr th hth env_exec valOf ⟨n, hexpr⟩
      hfresh_pl hbounds hres hbox_p hnotInShr hread hnoLoans hnoBot hnoIgn hnoBoxPtr hty htym hwrite hval
      (by simpa [fdOperandAstWf] using hop_ast) hop hvi Φ Ψ) $$ Hsim [Hwp]
    · iapply (epo_wp_congr_wand (sc.MSpecs ci.γt) Ψ) $$ [] Hwp
      ipureintro; dsimp only; congr; funext env₁; cases valOf env₁ <;> rfl
    · iintro %e %a %m %t %⟨ha, hsc, hbsh⟩ Hψ Hs Hv; iapply Hk $$ %e %a %m %t [] Hψ Hs Hv; ipureintro; exact ⟨ha, hs₁, hsc, hbsh⟩
  | constBool _ b ty _ =>
    iapply (evalOperand_constPure_pending_sound hwf hstab pending fr th hth env_exec _
      (Or.inl ⟨b, rfl, rfl, rfl, .rfl⟩) hop hvi Φ Ψ) $$ Hsim Hwp
    iintro %e %a %m %t %⟨ha, hsc, hbsh⟩ Hψ Hs Hv; iapply Hk $$ %e %a %m %t [] Hψ Hs Hv; ipureintro; exact ⟨ha, hs₁, hsc, hbsh⟩
  | constUInt _ uty m_i ty u hu =>
    iapply (evalOperand_constPure_pending_sound hwf hstab pending fr th hth env_exec _
      (Or.inr (Or.inl ⟨uty, m_i, u, rfl, hu, rfl, rfl, .rfl⟩)) hop hvi Φ Ψ) $$ Hsim Hwp
    iintro %e %a %m %t %⟨ha, hsc, hbsh⟩ Hψ Hs Hv; iapply Hk $$ %e %a %m %t [] Hψ Hs Hv; ipureintro; exact ⟨ha, hs₁, hsc, hbsh⟩
  | constSInt _ ity m_i ty i hi =>
    iapply (evalOperand_constPure_pending_sound hwf hstab pending fr th hth env_exec _
      (Or.inr (Or.inr (Or.inl ⟨ity, m_i, i, rfl, hi, rfl, rfl, .rfl⟩))) hop hvi Φ Ψ) $$ Hsim Hwp
    iintro %e %a %m %t %⟨ha, hsc, hbsh⟩ Hψ Hs Hv; iapply Hk $$ %e %a %m %t [] Hψ Hs Hv; ipureintro; exact ⟨ha, hs₁, hsc, hbsh⟩
  | constChar _ ch ty _ =>
    iapply (evalOperand_constPure_pending_sound hwf hstab pending fr th hth env_exec _
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨ch, rfl, rfl, rfl, .rfl⟩)))) hop hvi Φ Ψ) $$ Hsim Hwp
    iintro %e %a %m %t %⟨ha, hsc, hbsh⟩ Hψ Hs Hv; iapply Hk $$ %e %a %m %t [] Hψ Hs Hv; ipureintro; exact ⟨ha, hs₁, hsc, hbsh⟩
  | constFn _ fp ty rs heq =>
    iapply (evalOperand_constPure_pending_sound hwf hstab pending fr th hth env_exec _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨fp, rs, heq, rfl, rfl, rfl, .rfl⟩))))) hop hvi Φ Ψ) $$ Hsim Hwp
    iintro %e %a %m %t %⟨ha, hsc, hbsh⟩ Hψ Hs Hv; iapply Hk $$ %e %a %m %t [] Hψ Hs Hv; ipureintro; exact ⟨ha, hs₁, hsc, hbsh⟩
  | constUnit _ ty =>
    iapply (evalOperand_constPure_pending_sound hwf hstab pending fr th hth env_exec _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, .rfl⟩))))) hop hvi Φ Ψ) $$ Hsim Hwp
    iintro %e %a %m %t %⟨ha, hsc, hbsh⟩ Hψ Hs Hv; iapply Hk $$ %e %a %m %t [] Hψ Hs Hv; ipureintro; exact ⟨ha, hs₁, hsc, hbsh⟩
  | constRefGlobal _ gid gs ty entry hsglob hstat =>
    iapply (evalOperand_constGlobal_pending_sound hwf hstab pending fr th hth env_exec _
      hsglob hstat rfl rfl (Or.inl ⟨gs, rfl⟩) hop hvi Φ Ψ) $$ Hsim Hwp
    iintro %e %a %m %t %⟨ha, hsc, hbsh⟩ Hψ Hs Hv; iapply Hk $$ %e %a %m %t [] Hψ Hs Hv; ipureintro; exact ⟨ha, hs₁, hsc, hbsh⟩
  | constStr _ s ty ℓ_s hsglob hloan hty_s hstat hbytes =>
    iapply (evalOperand_constGlobal_pending_sound hwf hstab pending fr th hth env_exec _
      hsglob (by rw [hloan, hty_s]; exact hstat) (by rw [hloan, hty_s]) (by rw [hty_s])
      (Or.inr ⟨s, hty_s, rfl, hbytes⟩) hop hvi Φ Ψ) $$ Hsim Hwp
    iintro %e %a %m %t %⟨ha, hsc, hbsh⟩ Hψ Hs Hv; iapply Hk $$ %e %a %m %t [] Hψ Hs Hv; ipureintro; exact ⟨ha, hs₁, hsc, hbsh⟩

/-- Unified Layer-1 to Layer-3 soundness covering all **12** constructors of `EvalOperandWithRange`
    over `[s₀, s₁)` and `CharonSimInvPending` (`[P1-EPO-1]`, `[P1-EPO-2]`, `[P1-10]`, `[P1-B1]`). -/
theorem evalOperandRange_pending_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (pending : List (PendingEntry T))
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {op : MiniRust.LLBC.Reg.Operand} {v_op : SymVal} {τ_op : SymTy}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_op)}
    (hs₀ : (pushPendingAnons Ω (pending.map Prod.fst)).freshSym ≤ s₀)
    (hop_eval : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω op v_op τ_op Ω' it_op)
    {mOp : PolyValueExpr} {mmOp : ValueExpr}
    (hop_ast : fdOperandAstWf krate fd sc.ctx.aliasFuel op = true)
    (hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ_op) → IProp GF)
    (hpend_box : (∀ w ∈ pending.map Prod.fst, boxDerefPtrPlacesInVal w = []) ∨ ∃ s, τ_op = .scalar s := by
      first | exact Or.inl (by intro _ h; cases h) | exact Or.inr ⟨_, rfl⟩) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_op env_exec) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω' (pending.map Prod.fst)) env_exec env_out ∧
          (pushPendingAnons Ω' (pending.map Prod.fst ++ [v_op])).freshSym ≤ s₁ ∧
          ∀ s (hs : τ_op = .scalar s),
            CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) a_out) mv ty_mr⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' (pending ++ [(v_op, τ_op, mv, ty_mr)]) env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ := by
  iintro Hsim Hwp Hk
  iapply (evalOperandRange_pending_sound_ext hwf hstab pending fr th hth env_exec hs₀ hop_eval hop_ast hop hvi Φ Ψ hpend_box) $$ Hsim Hwp
  iintro %e %a %m %t %⟨ha, hs₁, hsc, _⟩ Hψ Hs Hv
  iapply Hk $$ %e %a %m %t [] Hψ Hs Hv
  ipureintro; exact ⟨ha, hs₁, hsc⟩

/-- Top-level `pending = []` `EvalOperand` soundness parking `[(v_op, τ_op, mv, ty_mr)]` in `CharonSimInvPending`. -/
theorem evalOperand_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {op : MiniRust.LLBC.Reg.Operand} {v_op : SymVal} {τ_op : SymTy}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ_op)}
    (hop_eval : EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω op v_op τ_op Ω' it_op)
    {mOp : PolyValueExpr} {mmOp : ValueExpr}
    (hop_ast : fdOperandAstWf krate fd sc.ctx.aliasFuel op = true)
    (hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ_op) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_op env_exec) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeOn Ω' env_exec env_out ∧
          ∀ s (hs : τ_op = .scalar s),
            CharonEvalScalarRel sc s (cast (congrArg sc.ctx.carrier hs) a_out) mv ty_mr⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' [(v_op, τ_op, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ := by
  obtain ⟨s₀, s₁, hs₀, hrange⟩ := hop_eval
  iintro Hsim Hwp Hk
  ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).2 $$ Hsim
  iapply (evalOperandRange_pending_sound hwf hstab [] fr th hth env_exec hs₀ hrange hop_ast hop hvi Φ Ψ) $$ HsimP Hwp
  iintro %env_out %a_out %mv %ty_mr %⟨hagr, _, hsc⟩ Hψ HsimP' #Hvv
  dsimp only [List.nil_append]
  iapply Hk $$ %env_out %a_out %mv %ty_mr [] Hψ HsimP' Hvv
  ipureintro; exact ⟨hagr, hsc⟩

/-- `[P2-EPO-1]` Shape-aware Boolean operand soundness for `SwitchInt` (`ControlLeafHyps.evalBool_scrut_sound`),
    exposing `v_c = .bool b ∨ ∃ σ, v_c = .sym σ (.scalar .Bool)` while dropping `[v_c]` back to `CharonSimInv`. -/
theorem evalOperand_bool_shape_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {op : MiniRust.LLBC.Reg.Operand} {v_c : SymVal}
    {it_c : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool))}
    {mOp : PolyValueExpr} {mmOp : ValueExpr}
    (hcond : EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω op v_c (.scalar .Bool) Ω₁ it_c)
    (hop_ast : fdOperandAstWf krate fd sc.ctx.aliasFuel op = true)
    (hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_c env_exec) Ψ -∗
      (∀ env₁ a_b (b : Bool),
        ⌜b = cast sc.ctx.carrier_bool a_b ∧
          (v_c = .bool b ∨ ∃ σ, v_c = .sym σ (.scalar .Bool))⌝ -∗
        Ψ (env₁, a_b) -∗
        CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
        Φ (.Bool b) .Bool) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ := by
  obtain ⟨s₀, s₁, hs₀, hrange⟩ := hcond
  iintro Hsim Hwp Hk
  ihave HsimP₀ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).2 $$ Hsim
  iapply (evalOperandRange_pending_sound_ext hwf hstab [] fr th hth env_exec hs₀ hrange hop_ast hop hvi Φ Ψ) $$ HsimP₀ Hwp
  iintro %env₁ %a_b %mv %ty_mr %⟨_, _, hsc, hbsh⟩ Hψ HsimP #_
  obtain ⟨rfl, rfl⟩ : mv = .Bool (cast sc.ctx.carrier_bool a_b) ∧ ty_mr = .Bool := hsc .Bool rfl
  have hb_shape : v_c = .bool (cast sc.ctx.carrier_bool a_b) ∨ ∃ σ, v_c = .sym σ (.scalar .Bool) :=
    hbsh rfl
  icases CharonSimInvPending_stateWF $$ HsimP with ⟨%hwfP, HsimP⟩
  dsimp only [List.nil_append, List.map_cons, List.map_nil] at hwfP ⊢
  have hv_wf : ValWF krate false v_c :=
    hwfP.partialWF.anonsWF Ω₁.freshAnon v_c
      (by simpa [pushPendingAnons, pushPendingAnon] using SymState.getAnon?_setAnon_self Ω₁ Ω₁.freshAnon v_c)
  obtain ⟨hnl_c, hnb_c⟩ := epo_evalOperandRange_scalar_noLoans_noBorrows hrange hv_wf
  have hwf₁ : StateWF krate sc.opaqueAdts sc.ext Ω₁ :=
    hwfP.drop_noBorrows (pre := []) hnl_c hnb_c
  icases epo_simInvPending_singleton_body_elim $$ HsimP with ⟨%hNoUb, ⟨%wit_p, Hbody_p⟩, Hpool, Hext⟩
  icases hwf.dropPlainScalarPending_p2 ci.γt ci.γf fr Ω₁ env₁ v_c wit_p extHook
    hstab hwf₁ hnl_c hnb_c $$ Hbody_p with ⟨%wit₀, Hbody₀⟩
  ihave Hsim₁ : CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook $$ [Hbody₀ Hpool Hext]
  · unfold CharonSimInv
    isplitr; · ipureintro; exact hNoUb
    isplitl [Hbody₀]; · iapply (CharonStateInterp_intro wit₀); iexact Hbody₀
    iframe Hpool Hext
  iapply Hk $$ %env₁ %a_b %(cast sc.ctx.carrier_bool a_b) [] Hψ Hsim₁
  ipureintro; exact ⟨rfl, hb_shape⟩

/-- Boolean operand soundness for `SwitchInt`/`Assert`, dropping `[v_c]` back to plain `CharonSimInv`. -/
theorem evalOperand_bool_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {op : MiniRust.LLBC.Reg.Operand} {v_c : SymVal}
    {it_c : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool))}
    {mOp : PolyValueExpr} {mmOp : ValueExpr}
    (hcond : EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω op v_c (.scalar .Bool) Ω₁ it_c)
    (hop_ast : fdOperandAstWf krate fd sc.ctx.aliasFuel op = true)
    (hop : OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_c env_exec) Ψ -∗
      (∀ env₁ a_b (b : Bool),
        ⌜b = cast sc.ctx.carrier_bool a_b⌝ -∗
        Ψ (env₁, a_b) -∗
        CharonSimInv sc ci TermPost extPin fr Ω₁ env₁ extHook -∗
        Φ (.Bool b) .Bool) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOp Φ := by
  iintro Hsim Hwp Hk
  iapply (evalOperand_bool_shape_sound hwf hstab fr th hth env_exec hcond hop_ast hop hvi Φ Ψ) $$ Hsim Hwp
  iintro %env₁ %a_b %b %⟨hb_eq, _⟩ Hψ Hsim₁
  iapply Hk $$ %env₁ %a_b %b [] Hψ Hsim₁
  ipureintro; exact hb_eq

theorem evalOperandRange_allSyms_allLoans_sub_pushed
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op : MiniRust.LLBC.Reg.Operand} {v : SymVal} {τ : SymTy}
    {it_op : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (hop : EvalOperandRange krate opaqueAdts ctx sglobSig s₀ s₁ Ω op v τ Ω₁ it_op) (vs : List SymVal) :
    (∀ σ ∈ (pushPendingAnons Ω₁ vs).allSyms, σ ∈ (pushPendingAnons Ω vs).allSyms) ∧
    (∀ ℓ ∈ (pushPendingAnons Ω₁ vs).allLoans, ℓ ∈ (pushPendingAnons Ω vs).allLoans) :=
  let ⟨n, hn⟩ := hop; (evalPlaceAndOpAtRange_allSyms_allLoans_sub vs n).2 hn

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem pushPendingAnons_allSyms_allLoans_mono_prefix (Ω : SymState) (vs₁ vs₂ : List SymVal) :
    (∀ σ ∈ (pushPendingAnons Ω vs₁).allSyms, σ ∈ (pushPendingAnons Ω (vs₁ ++ vs₂)).allSyms) ∧
    (∀ ℓ ∈ (pushPendingAnons Ω vs₁).allLoans, ℓ ∈ (pushPendingAnons Ω (vs₁ ++ vs₂)).allLoans) := by
  rw [pushPendingAnons_append]
  exact pushPendingAnons_allSyms_allLoans_sub_base (pushPendingAnons Ω vs₁) vs₂

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem epo_wpWith_cast_ty
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {TermPost : TerminationInfo → IProp GF} {γt : LLBCThreadId}
    {τ' τ : SymTy} (heq : sc.ctx.carrier τ' = sc.ctx.carrier τ)
    (it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ'))
    (env : SymExecEnv sc.ctx)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF) :
    wpWith (sc.MSpecs γt) ⊤ TermPost
      ((if h : τ' = τ then h ▸ it else fun env => do let (e, a) ← it env; pure (e, cast heq a)) env) Ψ ⊢@{IProp GF}
      wpWith (sc.MSpecs γt) ⊤ TermPost (it env) (fun p => iprop(|={⊤}=> Ψ (p.1, cast heq p.2))) := by
  split
  · rename_i h; cases h; exact wpWith_mono fun _ => fupd_intro
  · exact (wpWith_bind_inv _ _ _).trans (wpWith_mono fun _ => by dsimp only; rw [wpWith_pure])

private theorem evalOperandsRange_pending_sound_aux
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }) :
    ∀ {s₀ s₁ : SymId} {Ω Ω' : SymState} (pending : List (PendingEntry T)) (env_exec : SymExecEnv sc.ctx)
      {ops : List MiniRust.LLBC.Reg.Operand} {vs_op : List SymVal} {τs_op : List SymTy}
      {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
        (SymExecEnv sc.ctx × rightProdType (τs_op.map sc.ctx.carrier))}
      {mOps : List PolyValueExpr} {mmOps : List ValueExpr}
      (_hs₀ : (pushPendingAnons Ω (pending.map Prod.fst)).freshSym ≤ s₀)
      (_hops_eval : EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω ops vs_op τs_op Ω' it_ops)
      (_hops_ast : ops.all (fdOperandAstWf krate fd sc.ctx.aliasFuel) = true)
      (_hops : checkOperandListLowers ctx.krate ctx.ptrSize pc.bundle (ops.map MiniRust.LLBC.Reg.Operand.erase) mOps = true)
      (_hvis : ValueListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOps mmOps)
      (_hpend_box : ∀ w ∈ pending.map Prod.fst, boxDerefPtrPlacesInVal w = [])
      (Φ : List MrValue → IProp GF)
      (Ψ : (SymExecEnv sc.ctx × rightProdType (τs_op.map sc.ctx.carrier)) → IProp GF),
      CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_ops env_exec) Ψ -∗
        (∀ env_out tup_out (triples : List (PendingEntry T)),
          ⌜triples.map Prod.fst = vs_op ∧
            triples.map (fun e => e.2.1) = τs_op ∧
            triples.length = ops.length ∧
            SymEnvValsAgreeOn (pushPendingAnons Ω' (pending.map Prod.fst)) env_exec env_out ∧
            (pushPendingAnons Ω' (pending.map Prod.fst ++ vs_op)).freshSym ≤ s₁⌝ -∗
          Ψ (env_out, tup_out) -∗
          CharonSimInvPending sc ci TermPost extPin fr Ω' (pending ++ triples) env_out extHook -∗
          ([∗list] mv; ty_mr ∈ triples.map (fun e => e.2.2.1); triples.map (fun e => e.2.2.2),
            val_valid T pc.env mv ty_mr) -∗
          Φ (triples.map (fun e => e.2.2.1))) -∗
        LValListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask th mmOps Φ := by
  intro s₀ s₁ Ω Ω' pending env_exec ops vs_op τs_op it_ops mOps mmOps hs₀ hops_eval hops_ast hops hvis hpend_box Φ Ψ
  induction hops_eval generalizing pending env_exec mOps mmOps Φ with
  | nil hle _ =>
    cases mOps with
    | cons _ _ => simp [List.map_nil, checkOperandListLowers] at hops
    | nil =>
      cases hvis with
      | nil =>
        iintro Hsim Hwp Hk
        rw [wpWith_pure]
        iapply (LValListWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
        imod Hwp with Hψ
        imodintro
        iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask)
          (Φ := fun vals => iprop(⌜vals = []⌝))) $$ [Hsim Hψ Hk] []
        · iintro %vals %hvals
          subst hvals
          ihave Hsim' : CharonSimInvPending sc ci TermPost extPin fr _ (pending ++ []) env_exec extHook $$ [Hsim]
          · rw [List.append_nil]; iexact Hsim
          iapply (show Φ (([] : List (PendingEntry T)).map (fun e => e.2.2.1)) ⊢@{IProp GF} Φ [] from .rfl)
          iapply Hk $$ %env_exec %() %([]) [] Hψ Hsim' []
          · ipureintro; exact ⟨rfl, rfl, rfl, SymEnvValsAgreeOn_refl _ _, by simpa using Nat.le_trans hs₀ hle⟩
          · simp only [List.map_nil]
            iapply BigSepL2.bigSepL2_nil.2
            itrivial
        · iapply (LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            (E := ⊤) (F := ci.entryMask) th)
          itrivial
  | single hop_eval heqR heq =>
    rename_i s₀ s₁ Ω Ω₁ op v τ' τ it
    cases mOps with
    | nil => simp [List.map_cons, checkOperandListLowers] at hops
    | cons mOp mRest =>
      cases mRest with
      | cons _ _ => simp [List.map_cons, List.map_nil, checkOperandListLowers] at hops
      | nil =>
        simp only [List.map_cons, List.map_nil, checkOperandListLowers, Bool.and_true] at hops
        simp only [List.all_cons, List.all_nil, Bool.and_true] at hops_ast
        cases hvis with
        | cons _ _ mmOp mmRest hvi hnil =>
          cases hnil
          iintro Hsim Hwp Hk
          ihave Hwp_c := epo_wpWith_cast_ty heq it env_exec Ψ $$ Hwp
          iapply (epo_lvalList_cons_wand ctx.κ ci.γt ci.γf
            (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask ci.entryMask th mmOp [] Φ)
          iapply (evalOperandRange_pending_sound hwf hstab pending fr th hth env_exec hs₀ hop_eval
            hops_ast hops hvi _ _ (Or.inl hpend_box)) $$ Hsim Hwp_c
          iintro %env_out %a_out %mv %ty_mr %⟨hagr, hs₁, _⟩ Hψ_upd Hsim_out' #Hvv
          iapply (LValListWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
          imod Hψ_upd with Hψ
          imodintro
          ihave Hsim_out := CharonSimInvPending_transport_last_ty heqR $$ Hsim_out'
          iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask)
            (Φ := fun vals => iprop(⌜vals = []⌝))) $$ [Hψ Hsim_out Hk] []
          · iintro %vals %hvals
            subst hvals
            iapply (show Φ (([(v, τ, mv, ty_mr)] : List (PendingEntry T)).map (fun e => e.2.2.1)) ⊢@{IProp GF} Φ [mv] from .rfl)
            iapply Hk $$ %env_out %(cast heq a_out) %([(v, τ, mv, ty_mr)]) [] Hψ Hsim_out []
            · ipureintro; exact ⟨rfl, rfl, rfl, hagr, hs₁⟩
            · simp only [List.map_cons, List.map_nil]
              iapply BigSepL2.bigSepL2_singleton.2
              iexact Hvv
          · iapply (LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
              (E := ⊤) (F := ci.entryMask) th)
            itrivial
  | cons hop₁ hrest heqR heq ih =>
    rename_i s₀ s₁ s₂ Ω Ω₁ Ω₂ op₁ op₂ ops v₁ v₂ vs τ₁' τ₁ τ₂ τs it₁ it₂
    cases mOps with
    | nil => simp [List.map_cons, checkOperandListLowers] at hops
    | cons mOp₁ mRest =>
      simp only [List.map_cons, checkOperandListLowers, Bool.and_eq_true] at hops
      rcases hops with ⟨hm1, hmRest⟩
      rw [List.all_cons, Bool.and_eq_true] at hops_ast
      rcases hops_ast with ⟨ha1, haRest⟩
      cases hvis with
      | cons _ _ mmOp₁ mmRest hvi₁ hviRest =>
        iintro Hsim Hwp Hk
        ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
        ihave Hwp_c := epo_wpWith_cast_ty heq it₁ env_exec
          (fun p => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let (env₂, tl) ← it₂ p.1; pure (env₂, (p.2, tl))) Ψ) $$ Hwp
        iapply (epo_lvalList_cons_wand ctx.κ ci.γt ci.γf
          (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask ci.entryMask th mmOp₁ mmRest Φ)
        iapply (evalOperandRange_pending_sound hwf hstab pending fr th hth env_exec hs₀ hop₁
          ha1 hm1 hvi₁ _ _ (Or.inl hpend_box)) $$ Hsim Hwp_c
        iintro %env₁ %a₁' %mv₁ %ty₁ %⟨hagr₀₁, hs₁_mid, _⟩ Hwp₂_upd Hsim₁' #Hvv₁
        iapply (LValListWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
        imod Hwp₂_upd with Hwp₂
        imodintro
        ihave Hsim₁ := CharonSimInvPending_transport_last_ty heqR $$ Hsim₁'
        let a₁ : sc.ctx.carrier τ₁ := cast heq a₁'
        ihave Hwp₂ := wpWith_bind_inv _ _ _ $$ Hwp₂
        have hs₁_next : (pushPendingAnons Ω₁ ((pending ++ [(v₁, τ₁, mv₁, ty₁)]).map Prod.fst)).freshSym ≤ s₁ := by
          simpa [List.map_append] using hs₁_mid
        have hpend_box_next : ∀ w ∈ (pending ++ [(v₁, τ₁, mv₁, ty₁)]).map Prod.fst,
            boxDerefPtrPlacesInVal w = [] := by
          intro w hw
          rw [List.map_append] at hw
          rcases List.mem_append.mp hw with h1 | h2
          · exact hpend_box w h1
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
            subst h2
            exact epo_evalOperandRange_noBoxDerefPtr hop₁
        iapply (LValListWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
        iapply (ih (pending ++ [(v₁, τ₁, mv₁, ty₁)]) env₁
          hs₁_next haRest hmRest hviRest hpend_box_next (fun tl => iprop(|={⊤}=> Φ (mv₁ :: tl)))
          (fun (env₂, tl) => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (env₂, (a₁, tl))) Ψ)) $$ Hsim₁ Hwp₂
        iintro %env_out %tl_out %triples %⟨hmap_v, hmap_τ, hlen_t, hagr₁₂, hs₂_out⟩ Hwp_pure Hsim_out #Hvv_tl
        dsimp only; rw [wpWith_pure]
        imod Hwp_pure with Hψ
        imodintro
        ihave Hsim_fin : CharonSimInvPending sc ci TermPost extPin fr Ω₂
            (pending ++ ((v₁, τ₁, mv₁, ty₁) :: triples)) env_out extHook $$ [Hsim_out]
        · simp only [List.append_assoc, List.singleton_append]
          iexact Hsim_out
        have hagr_tot : SymEnvValsAgreeOn (pushPendingAnons Ω₂ (pending.map Prod.fst)) env_exec env_out := by
          have hsub_pfx := pushPendingAnons_allSyms_allLoans_mono_prefix Ω₂ (pending.map Prod.fst) [v₁]
          have hagr₁₂' : SymEnvValsAgreeOn (pushPendingAnons Ω₂ (pending.map Prod.fst)) env₁ env_out :=
            SymEnvValsAgreeOn_mono_state (by simpa [List.map_append] using hagr₁₂) hsub_pfx.1 hsub_pfx.2
          have hsub₁₂ : (∀ σ ∈ (pushPendingAnons Ω₂ (pending.map Prod.fst)).allSyms,
                σ ∈ (pushPendingAnons Ω₁ (pending.map Prod.fst)).allSyms) ∧
              (∀ ℓ ∈ (pushPendingAnons Ω₂ (pending.map Prod.fst)).allLoans,
                ℓ ∈ (pushPendingAnons Ω₁ (pending.map Prod.fst)).allLoans) := by
            suffices ∀ {s_a s_b Ω_a Ω_b ops_r vs_r τs_r it_r},
                EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s_a s_b Ω_a ops_r vs_r τs_r Ω_b it_r →
                (∀ σ ∈ (pushPendingAnons Ω_b (pending.map Prod.fst)).allSyms,
                  σ ∈ (pushPendingAnons Ω_a (pending.map Prod.fst)).allSyms) ∧
                (∀ ℓ ∈ (pushPendingAnons Ω_b (pending.map Prod.fst)).allLoans,
                  ℓ ∈ (pushPendingAnons Ω_a (pending.map Prod.fst)).allLoans) from
              this hrest
            intro _ _ _ _ _ _ _ _ hr
            induction hr with
            | nil => exact ⟨fun _ h => h, fun _ h => h⟩
            | single hop _ _ => exact evalOperandRange_allSyms_allLoans_sub_pushed hop _
            | cons hop _ _ _ ihr =>
              have h1 := evalOperandRange_allSyms_allLoans_sub_pushed hop (pending.map Prod.fst)
              exact ⟨fun σ h => h1.1 σ (ihr.1 σ h), fun ℓ h => h1.2 ℓ (ihr.2 ℓ h)⟩
          exact SymEnvValsAgreeOn_trans_sub hagr₀₁ hagr₁₂' hsub₁₂.1 hsub₁₂.2
        have hs₂_fin : (pushPendingAnons Ω₂ (pending.map Prod.fst ++ (v₁ :: v₂ :: vs))).freshSym ≤ s₂ := by
          simpa [List.map_append, List.append_assoc] using hs₂_out
        iapply (show Φ (((v₁, τ₁, mv₁, ty₁) :: triples).map (fun e => e.2.2.1)) ⊢@{IProp GF}
          Φ (mv₁ :: triples.map (fun e => e.2.2.1)) from .rfl)
        iapply Hk $$ %env_out %(a₁, tl_out) %((v₁, τ₁, mv₁, ty₁) :: triples) [] Hψ Hsim_fin []
        · ipureintro
          exact ⟨by simp [hmap_v], by simp [hmap_τ], by simp [hlen_t], hagr_tot, hs₂_fin⟩
        · simp only [List.map_cons]
          iapply BigSepL2.bigSepL2_cons.2
          isplitr
          · iexact Hvv₁
          · iexact Hvv_tl

/-- Left-to-right `EvalOperandsRange` pending soundness (`LValListWP` + `CharonSimInvPending`)
    over `[s₀, s₁)`, appending `triples` onto `pending` with zero `*PendingOk` predicates (`[P1-EPO-1]`). -/
theorem evalOperandsRange_pending_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω' : SymState} (pending : List (PendingEntry T)) (env_exec : SymExecEnv sc.ctx)
    {ops : List MiniRust.LLBC.Reg.Operand} {vs_op : List SymVal} {τs_op : List SymTy}
    {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × rightProdType (τs_op.map sc.ctx.carrier))}
    {mOps : List PolyValueExpr} {mmOps : List ValueExpr}
    (hs₀ : (pushPendingAnons Ω (pending.map Prod.fst)).freshSym ≤ s₀)
    (hops_eval : EvalOperandsRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω ops vs_op τs_op Ω' it_ops)
    (hops_ast : ops.all (fdOperandAstWf krate fd sc.ctx.aliasFuel) = true)
    (hops : checkOperandListLowers ctx.krate ctx.ptrSize pc.bundle (ops.map MiniRust.LLBC.Reg.Operand.erase) mOps = true)
    (hvis : ValueListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOps mmOps)
    (Φ : List MrValue → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × rightProdType (τs_op.map sc.ctx.carrier)) → IProp GF)
    (hpend_box : ∀ w ∈ pending.map Prod.fst, boxDerefPtrPlacesInVal w = [] := by intro _ h; cases h) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_ops env_exec) Ψ -∗
      (∀ env_out tup_out (triples : List (PendingEntry T)),
        ⌜triples.map Prod.fst = vs_op ∧
          triples.map (fun e => e.2.1) = τs_op ∧
          triples.length = ops.length ∧
          SymEnvValsAgreeOn (pushPendingAnons Ω' (pending.map Prod.fst)) env_exec env_out ∧
          (pushPendingAnons Ω' (pending.map Prod.fst ++ vs_op)).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, tup_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' (pending ++ triples) env_out extHook -∗
        ([∗list] mv; ty_mr ∈ triples.map (fun e => e.2.2.1); triples.map (fun e => e.2.2.2),
          val_valid T pc.env mv ty_mr) -∗
        Φ (triples.map (fun e => e.2.2.1))) -∗
      LValListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOps Φ :=
  evalOperandsRange_pending_sound_aux hwf hstab fr th hth pending env_exec hs₀ hops_eval hops_ast hops hvis hpend_box Φ Ψ

/-- Top-level `pending = []` `EvalOperands` soundness parking `triples` in `CharonSimInvPending`. -/
theorem evalOperands_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {ops : List MiniRust.LLBC.Reg.Operand} {vs_op : List SymVal} {τs_op : List SymTy}
    {it_ops : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × rightProdType (τs_op.map sc.ctx.carrier))}
    {mOps : List PolyValueExpr} {mmOps : List ValueExpr}
    (hops_eval : EvalOperands krate sc.opaqueAdts sc.ctx sc.sglobSig Ω ops vs_op τs_op Ω' it_ops)
    (hops_ast : ops.all (fdOperandAstWf krate fd sc.ctx.aliasFuel) = true)
    (hops : checkOperandListLowers ctx.krate ctx.ptrSize pc.bundle (ops.map MiniRust.LLBC.Reg.Operand.erase) mOps = true)
    (hvis : ValueListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOps mmOps)
    (Φ : List MrValue → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × rightProdType (τs_op.map sc.ctx.carrier)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_ops env_exec) Ψ -∗
      (∀ env_out tup_out (triples : List (PendingEntry T)),
        ⌜triples.map Prod.fst = vs_op ∧
          triples.map (fun e => e.2.1) = τs_op ∧
          triples.length = ops.length ∧
          SymEnvValsAgreeOn Ω' env_exec env_out⌝ -∗
        Ψ (env_out, tup_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' triples env_out extHook -∗
        ([∗list] mv; ty_mr ∈ triples.map (fun e => e.2.2.1); triples.map (fun e => e.2.2.2),
          val_valid T pc.env mv ty_mr) -∗
        Φ (triples.map (fun e => e.2.2.1))) -∗
      LValListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmOps Φ := by
  obtain ⟨s₀, s₁, hs₀, hrange⟩ := hops_eval
  iintro Hsim Hwp Hk
  ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).2 $$ Hsim
  iapply (evalOperandsRange_pending_sound hwf hstab fr th hth [] env_exec hs₀ hrange hops_ast hops hvis Φ Ψ) $$ HsimP Hwp
  iintro %env_out %tup_out %triples %⟨hm, hτm, hl, hagr, _⟩ Hψ HsimP' #Hvvs
  dsimp only [List.nil_append]
  iapply Hk $$ %env_out %tup_out %triples [] Hψ HsimP' Hvvs
  ipureintro; exact ⟨hm, hτm, hl, hagr⟩

private theorem epo_disj_of_pendingDisj {pending : List (PendingEntry T)} {s₀ s₁ : SymId}
    (hd : EvalPlaceRangePendingDisj pending s₀) :
    ∀ σ, s₀ ≤ σ → σ < s₁ → ∀ w ∈ pending.map Prod.fst, w.containsSym σ = false := by
  intro σ hle _ w hw
  rcases List.mem_map.mp hw with ⟨e, he, rfl⟩
  cases hc : e.1.containsSym σ
  · rfl
  · exact False.elim (Nat.not_lt.mpr hle (hd e he σ ((mem_symsInVal_iff σ e.1).mpr hc)))

/-- Assemble the canonical 7-field `PlaceOpOps` bundle (`CharonStateOps`) from `CharonEvalStaticWf`. -/
noncomputable def mkPlaceOpOps_of_evalStaticWf
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (extPin : CharonExtPinInv GF)
    (extPinHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (hstab : CharonExtPinExprStable sc extPinHook := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; exact h) :
    PlaceOpOps sc ctx ci TermPost extPin extPinHook where
  evalPlaceStepWP := by
    intro pending fr th hth Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace isAddrOf
      _ _ hexpr hfresh_range hbnd hpl_ast hpl hpi Φ Ψ
    iintro Hsim Hwp Hk
    iapply (evalPlace_pending_interval_sound hwf hstab pending fr th hth env_exec isAddrOf
      hexpr (epo_disj_of_pendingDisj hfresh_range) hbnd hpl_ast hpl hpi Φ Ψ) $$ Hsim Hwp
    iintro %env₁ %wit₁ %p_mr %ty_mr %_ Hψ #_ HsimAt₁
    ihave Hsim₁ := CharonSimInvPendingAt.toPending wit₁ $$ HsimAt₁
    iapply Hk $$ %env₁ %p_mr %ty_mr Hψ Hsim₁
  evalOperandCopyWP := by
    intro pending fr th hth Ω Ω_pl env_exec pl sp it_pl t v v_copy τ newSyms upd valOf
      mOp mmOp _ _ hexpr hfresh_pl hbounds hres hread htyPl hnoLoans hnoMut hnoBot hcopyTy
      hrefresh hfresh_pend hval hpl_ast hop hvi Φ Ψ
    iintro Hsim Hwp Hk
    ihave Hwp' := epo_wp_congr (sc.MSpecs ci.γt) rfl Ψ $$ Hwp
    iapply (evalOperand_copy_pending_sound hwf hstab pending fr th hth env_exec valOf hexpr
      hfresh_pl hbounds hres hread htyPl hnoLoans hnoMut hnoBot hcopyTy hrefresh hfresh_pend
      hval hpl_ast hop hvi Φ Ψ) $$ Hsim Hwp'
    iintro %env_out %a_out %mv %ty_mr %_ Hψ Hsim' #Hvv
    iapply Hk $$ %env_out %a_out %mv %ty_mr Hψ Hsim' Hvv
  evalOperandCopyStaticWP := by
    intro pending fr th hth Ω Ω_pl env_exec pl sp it_pl t gid entry σ_new
      mOp mmOp _ _ hexpr hfresh_pl hbounds hres ht hsglob htyPl hcopyTy hfresh hpl_ast hop hvi Φ Ψ
    iintro Hsim Hwp Hk
    ihave Hwp' := epo_wp_congr (sc.MSpecs ci.γt) rfl Ψ $$ Hwp
    iapply (evalOperand_copyStatic_pending_sound hwf hstab pending fr th hth env_exec hexpr
      hfresh_pl hbounds hres ht hsglob htyPl hcopyTy hfresh hpl_ast hop hvi Φ Ψ) $$ Hsim Hwp'
    iintro %env_out %a_out %mv %ty_mr %_ Hψ Hsim' #Hvv
    iapply Hk $$ %env_out %a_out %mv %ty_mr Hψ Hsim' Hvv
  evalOperandCopyDynStaticWP := by
    intro pending fr th hth Ω Ω_pl env_exec pl sp it_pl ℓ ty σ_new
      mOp mmOp _ _ hexpr hfresh_pl hbounds hres hstat hnotGlob htyPl hcopyTy hfresh hpl_ast hop hvi Φ Ψ
    iintro Hsim Hwp Hk
    ihave Hwp' := epo_wp_congr (sc.MSpecs ci.γt) rfl Ψ $$ Hwp
    iapply (evalOperand_copyDynStatic_pending_sound hwf hstab pending fr th hth env_exec hexpr
      hfresh_pl hbounds hres hstat hnotGlob htyPl hcopyTy hfresh hpl_ast hop hvi Φ Ψ) $$ Hsim Hwp'
    iintro %env_out %a_out %mv %ty_mr %_ Hψ Hsim' #Hvv
    iapply Hk $$ %env_out %a_out %mv %ty_mr Hψ Hsim' Hvv
  evalOperandMoveWP := by
    intro pending fr th hth Ω Ω_pl Ω' env_exec pl sp it_pl h v τ valOf
      mOp mmOp _ _ hexpr hfresh_pl hbounds hres hbox hnotInShr hread hnoLoans hnoBot hnoIgn
      hnoBoxPtr hty htym hwrite hval hpl_ast hop hvi Φ Ψ
    iintro Hsim Hwp Hk
    ihave Hwp' := epo_wp_congr (sc.MSpecs ci.γt) rfl Ψ $$ Hwp
    iapply (evalOperand_move_pending_sound hwf hstab pending fr th hth env_exec valOf hexpr
      hfresh_pl hbounds hres (Or.inl hbox) hnotInShr hread hnoLoans hnoBot hnoIgn hnoBoxPtr
      hty htym hwrite hval hpl_ast hop hvi Φ Ψ) $$ Hsim Hwp'
    iintro %env_out %a_out %mv %ty_mr %_ Hψ Hsim' #Hvv
    iapply Hk $$ %env_out %a_out %mv %ty_mr Hψ Hsim' Hvv
  evalOperandConstWP := by
    intro pending fr th hth Ω env_exec c v τ Ω₁ it_op mOp mmOp _ _ hconst hop hvi Φ Ψ
    iintro Hsim Hwp Hk
    cases hconst with
    | constBool _ b _ _ =>
      iapply (evalOperand_constPure_pending_sound hwf hstab pending fr th hth env_exec _
        (Or.inl ⟨b, rfl, rfl, rfl, .rfl⟩) hop hvi Φ Ψ) $$ Hsim Hwp
      iintro %e %a %m %t %_ Hψ Hs Hv; iapply Hk $$ %e %a %m %t Hψ Hs Hv
    | constUInt _ uty m_i _ u hu =>
      iapply (evalOperand_constPure_pending_sound hwf hstab pending fr th hth env_exec _
        (Or.inr (Or.inl ⟨uty, m_i, u, rfl, hu, rfl, rfl, .rfl⟩)) hop hvi Φ Ψ) $$ Hsim Hwp
      iintro %e %a %m %t %_ Hψ Hs Hv; iapply Hk $$ %e %a %m %t Hψ Hs Hv
    | constSInt _ ity m_i _ i hi =>
      iapply (evalOperand_constPure_pending_sound hwf hstab pending fr th hth env_exec _
        (Or.inr (Or.inr (Or.inl ⟨ity, m_i, i, rfl, hi, rfl, rfl, .rfl⟩))) hop hvi Φ Ψ) $$ Hsim Hwp
      iintro %e %a %m %t %_ Hψ Hs Hv; iapply Hk $$ %e %a %m %t Hψ Hs Hv
    | constChar _ ch _ _ =>
      iapply (evalOperand_constPure_pending_sound hwf hstab pending fr th hth env_exec _
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨ch, rfl, rfl, rfl, .rfl⟩)))) hop hvi Φ Ψ) $$ Hsim Hwp
      iintro %e %a %m %t %_ Hψ Hs Hv; iapply Hk $$ %e %a %m %t Hψ Hs Hv
    | constFn _ fp _ rs heq =>
      iapply (evalOperand_constPure_pending_sound hwf hstab pending fr th hth env_exec _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨fp, rs, heq, rfl, rfl, rfl, .rfl⟩))))) hop hvi Φ Ψ) $$ Hsim Hwp
      iintro %e %a %m %t %_ Hψ Hs Hv; iapply Hk $$ %e %a %m %t Hψ Hs Hv
    | constUnit _ _ =>
      iapply (evalOperand_constPure_pending_sound hwf hstab pending fr th hth env_exec _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, .rfl⟩))))) hop hvi Φ Ψ) $$ Hsim Hwp
      iintro %e %a %m %t %_ Hψ Hs Hv; iapply Hk $$ %e %a %m %t Hψ Hs Hv
    | constRefGlobal _ gid gs _ entry hsglob hstat =>
      iapply (evalOperand_constGlobal_pending_sound hwf hstab pending fr th hth env_exec _
        hsglob hstat rfl rfl (Or.inl ⟨gs, rfl⟩) hop hvi Φ Ψ) $$ Hsim Hwp
      iintro %e %a %m %t %_ Hψ Hs Hv; iapply Hk $$ %e %a %m %t Hψ Hs Hv
    | constStr _ s _ ℓ_s hsglob hloan hty_s hstat hbytes =>
      iapply (evalOperand_constGlobal_pending_sound hwf hstab pending fr th hth env_exec _
        hsglob (by rw [hloan, hty_s]; exact hstat) (by rw [hloan, hty_s]) (by rw [hty_s])
        (Or.inr ⟨s, hty_s, rfl, hbytes⟩) hop hvi Φ Ψ) $$ Hsim Hwp
      iintro %e %a %m %t %_ Hψ Hs Hv; iapply Hk $$ %e %a %m %t Hψ Hs Hv
  evalOperandBoolWP fr th hth Ω Ω₁ env_exec op v_c it_c mOp mmOp hcond hop_ast hop hvi Φ Ψ :=
    evalOperand_bool_sound hwf hstab fr th hth env_exec hcond hop_ast hop hvi Φ Ψ
  evalDestPreWP fr th hth _Ω _Ω₁ _Ω₂ env_exec _dest _rv _v_new _τ_new _sp _h_dest _it_rv _it_pl
      hrv hexpr hbnd hres hbox _mDest _mmDest hdest_ast hpl hpi Φ :=
    evalDestPre_sound hwf hstab fr th hth env_exec hrv hexpr hbnd hres hbox hdest_ast hpl hpi Φ

end OperandAndOperandsSound

/-! ## Section 4: Silent Kernel Sanity Canaries -/

section OperandSanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl} : True := by
  let _ := @evalOperand_copy_pending_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalOperandRange_pending_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalOperand_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalOperand_bool_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalOperands_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @mkPlaceOpOps_of_evalStaticWf T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  trivial

end OperandSanityCanaries

end Aeneas.IrisWP
