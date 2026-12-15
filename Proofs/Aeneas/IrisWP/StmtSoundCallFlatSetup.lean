/-
  Phase-2 Wave-3C Flat Function Call Setup & Pure Helpers (`Aeneas.IrisWP.StmtSoundCallFlatSetup`,
  Milestone `M62` Part 3a).

  Companion module importing `StmtSoundCallFlatPush` and imported by `StmtSoundCallFlat`, keeping
  every Phase-2 `StmtSoundCallFlat*` module cleanly `≤ 3,350` LoC (`0` `sorry`s, `0` banned tokens):
  - `call_registerCallBacks_flat`, `call_mem_allLoans_of_callArg`,
  - `call_stateFracSums_congr_LS`, `call_stateFracSums_zero_of_all_ne`,
    `call_stateShrAndRes_zero_of_not_allLoans`,
  - `call_evalOperands_nonStat_sub`, `call_flat_bindProjOutput_ne_and_stat`,
  - `call_wandListWf_pushAbsList`, & `call_sglob_loanId_ne_of_sglob_ne`.
-/
import Proofs.Aeneas.IrisWP.StmtSoundCallFlatPush
import Proofs.Aeneas.Sym.StateWF.SymEvalStmtsWF

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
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

/-! ## Section 4: Flat-Call Registration, Fraction Conservation, & Preserved-State Helpers -/

section Stage7FlatSetup

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

mutual
  theorem call_callArgToAbs_projMutSlotTys_nil {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry},
        τ.isFlatArgTy = true →
        CallArgToAbs krate opaqueAdts Ω_in τ v A P →
        (∀ ρ, τ.projMutSlotTysAt ρ = []) ∧ (∀ ρ, callProjMutKeysAt ρ τ v = [])
    | _, _, _, _, _, .plain hnb _ _ => ⟨fun ρ => (slotTys_eq_empty_of_hasBorrows_false _ hnb).2 ρ |>.2.1, fun ρ => by
        cases ‹SymTy› <;> cases ‹SymVal› <;> simp [callProjMutKeysAt] at * <;> try rfl
        have hp := (slotTys_eq_empty_of_hasBorrows_false _ hnb).2 ρ |>.2.1
        rw [SymTy.projMutSlotTysAt.eq_def] at hp; simp [Option.toList] at hp
        split at hp <;> simp_all [callProjMutKeysAt]⟩
    | _, _, _, _, _, .sharedStatic _ _ | _, _, _, _, _, .shared _ _ _ | _, _, _, _, _, .«mut» _ _ _ _ =>
      ⟨fun _ => by rw [SymTy.projMutSlotTysAt.eq_def], fun _ => rfl⟩
    | _, _, _, _, hfl, .box _ hi =>
      let ih := call_callArgToAbs_projMutSlotTys_nil (SymTy.isFlatArgTy_box hfl) hi
      ⟨fun ρ => by rw [SymTy.projMutSlotTysAt.eq_def]; exact ih.1 ρ,
       fun ρ => by rw [callProjMutKeysAt.eq_def]; exact ih.2 ρ⟩
    | _, _, _, _, hfl, .pattern _ hi =>
      let ih := call_callArgToAbs_projMutSlotTys_nil (SymTy.isFlatArgTy_pattern hfl) hi
      ⟨fun ρ => by rw [SymTy.projMutSlotTysAt.eq_def]; exact ih.1 ρ,
       fun ρ => by rw [callProjMutKeysAt.eq_def]; exact ih.2 ρ⟩
    | _, _, _, _, hfl, .tuple hl => call_callArgsToAbs_projMutSlotTys_nil (SymTy.isFlatArgTy_tuple hfl) hl
    | _, _, _, _, hfl, .sharedUnfold _ hbor _ _ _ _ _ _ => by
      rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
    | _, _, _, _, hfl, .refMutNestedSym _ hbor _ _ _ _ _ => by
      rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
    | _, _, _, _, hfl, .symProj hbor _ hhead _ _ => by
      cases ‹SymTy› <;> simp_all [SymTy.isSymProjHeadDag, SymTy.isFlatArgTy]
  termination_by τ _ _ _ _ _ => (sizeOf τ, 0)

  theorem call_callArgsToAbs_projMutSlotTys_nil {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry},
        (∀ t ∈ τs, t.isFlatArgTy = true) →
        CallArgsToAbs krate opaqueAdts Ω_in τs vs A P →
        (∀ ρ, ((SymTy.tuple τs).projMutSlotTysAt ρ = [])) ∧
        (∀ ρ, (τs.zip vs).flatMap (fun (t, v) => callProjMutKeysAt ρ t v) = [])
    | _, _, _, _, _, .nil => ⟨fun _ => by rw [SymTy.projMutSlotTysAt.eq_def]; rfl, fun _ => rfl⟩
    | _, _, _, _, hfl, .cons hhd htl =>
      let ih1 := call_callArgToAbs_projMutSlotTys_nil (hfl _ (.head _)) hhd
      let ih2 := call_callArgsToAbs_projMutSlotTys_nil (fun t ht => hfl t (.tail _ ht)) htl
      ⟨fun ρ => by
        rw [SymTy.projMutSlotTysAt.eq_def]; dsimp only
        have h2 := ih2.1 ρ; rw [SymTy.projMutSlotTysAt.eq_def] at h2; dsimp only at h2
        simp [ih1.1 ρ, h2],
       fun ρ => by simp [ih1.2 ρ, ih2.2 ρ]⟩
  termination_by τs _ _ _ _ _ => (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; try omega
end

theorem call_callArgsToAbs_inputs_projMutSlotTys_nil {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω_in : SymState}
    {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry}
    (hfl : ∀ t ∈ τs, t.isFlatArgTy = true)
    (h : CallArgsToAbs krate opaqueAdts Ω_in τs vs A P) (ρ : RegionVar) :
    τs.flatMap (SymTy.projMutSlotTysAt ρ) = [] := by
  have h1 := (call_callArgsToAbs_projMutSlotTys_nil hfl h).1 ρ
  rw [SymTy.projMutSlotTysAt.eq_def] at h1
  clear h hfl
  induction τs with | nil => rfl | cons t ts ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.map_map, Function.comp_def, List.append_eq_nil_iff] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

theorem call_projOutputDag_projMutSlotTys_nil {Ω : SymState} {env : HiTypeEnv T GF Eff pc}
    (hook : ProjRetCompoundHook T GF env Ω) :
    ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
      hook.allowed τ →
      ProjOutputDag Ω τ v A P S → ∀ ρ, τ.projMutSlotTysAt ρ = []
  | _, _, _, _, _, _, .symbolic hnb _, ρ => (slotTys_eq_empty_of_hasBorrows_false _ hnb).2 ρ |>.2.1
  | _, _, _, _, _, _, .sharedStatic _ _, _ | _, _, _, _, _, _, .shared _ _ _ _, _ | _, _, _, _, _, _, .«mut» _ _ _ _, _ => by
    rw [SymTy.projMutSlotTysAt.eq_def]
  | _, _, _, _, _, ha, .box _ hi, ρ => by
    rw [SymTy.projMutSlotTysAt.eq_def]; exact call_projOutputDag_projMutSlotTys_nil hook (hook.allowed_box ha) hi ρ
  | _, _, _, _, _, ha, .pattern _ hi, ρ => by
    rw [SymTy.projMutSlotTysAt.eq_def]; exact call_projOutputDag_projMutSlotTys_nil hook (hook.allowed_pattern ha) hi ρ
  | _, _, _, _, _, ha, .tuple hl, ρ => by
    rw [SymTy.projMutSlotTysAt.eq_def]; dsimp only
    have hat := hook.allowed_tuple ha
    clear ha
    induction hl with
    | nil => rfl
    | cons hhd _ _ _ ih =>
      simp only [List.attach_cons, List.flatMap_cons, List.map_map, Function.comp_def, List.append_eq_nil_iff]
      exact ⟨call_projOutputDag_projMutSlotTys_nil hook (hat _ (.head _)) hhd ρ,
        by simpa using ih (fun t ht => hat t (.tail _ ht))⟩
  | _, _, _, _, _, ha, .sharedUnfold hne hbor _ _ _ _, _ => False.elim (hook.onSharedUnfold hne hbor ha)
  | _, _, _, _, _, ha, .refMutNested hne hbor _ _ _ _ _ _, _ => False.elim (hook.onRefMutNested hne hbor ha)
  | _, _, _, _, _, ha, .symProj hbor hflat hhead _ _, _ => False.elim (hook.onSymProj hbor hflat hhead ha)

theorem call_hasMutBorrowIn_false_directMutSlotTys_nil (regs : List RegionVar) {ρ : RegionVar} (hρ : ρ ∈ regs) :
    ∀ (τ : SymTy), τ.hasMutBorrowIn regs = false → τ.directMutSlotTysAt ρ = []
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .never, _
  | .array _ _, _ | .slice _, _ | .ref _ _ .Shared, _ | .adt _ _ _ _ _, _ | .traitType _ _, _ => fun _ => by
    try (rw [SymTy.directMutSlotTysAt.eq_def])
  | .box inner, h | .pattern inner _, h => by
    rw [SymTy.directMutSlotTysAt.eq_def]; rw [SymTy.hasMutBorrowIn.eq_def] at h
    exact call_hasMutBorrowIn_false_directMutSlotTys_nil regs hρ inner h
  | .ref ρ' inner .Mut, h => by
    rw [SymTy.directMutSlotTysAt.eq_def]; rw [SymTy.hasMutBorrowIn.eq_def] at h
    simp only [Bool.or_eq_false_iff] at h
    have hne : ρ' ≠ ρ := fun heq => by subst heq; simp [List.contains_iff_mem.mpr hρ] at h
    simp [beq_false_of_ne hne]
  | .tuple elems, h => by
    rw [SymTy.directMutSlotTysAt.eq_def]; rw [SymTy.hasMutBorrowIn.eq_def] at h
    simp only [List.any_eq_false, List.mem_attach, _root_.true_and, Subtype.exists, Bool.not_eq_true] at h
    rw [List.flatMap_eq_nil_iff]; rintro ⟨e, he⟩ _
    exact call_hasMutBorrowIn_false_directMutSlotTys_nil regs hρ e (h e he)
termination_by τ => sizeOf τ

theorem call_registerCallBacksAux_backs_other {ctx : PolyTyCtx Eff krate fd}
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (argVals : List SymVal) (v_ret : SymVal) (hni : info.sig.nestedInnerRegions = []) :
    ∀ (regs : List RegionVar)
      (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)))
      (env : SymExecEnv ctx) (aid : AbsId),
      (∀ ρ ∈ regs, (lookupDagAbsId? mainPairs ρ).getD 0 ≠ aid) →
      (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out (some argVals) (some v_ret) regs backs env).backs aid = env.backs aid
  | [], _, env, _, _ => rfl
  | [ρ], br, env, aid, hne => by
    dsimp only [registerCallBacksAux]
    cases hlk : lookupDagAbsId? mainPairs ρ with
    | none => rfl
    | some id_m =>
      have hne_id : id_m ≠ aid := by have h := hne ρ (.head _); rwa [hlk] at h
      have hnf : info.sig.nestedInnerRegions.contains ρ = false := by rw [hni]; rfl
      simp only [hnf, Bool.false_eq_true, ↓reduceDIte, SymExecEnv.insertBack, beq_false_of_ne hne_id.symm, Bool.false_eq_true, ↓reduceIte]
  | ρ₁ :: ρ₂ :: rest, (br₁, tl), env, aid, hne => by
    dsimp only [registerCallBacksAux]
    have ih2 := call_registerCallBacksAux_backs_other info mainPairs pipePairs A_in P_in A_out P_out argVals v_ret hni
      (ρ₂ :: rest) tl _ aid (fun r hr => hne r (.tail _ hr))
    have ih1 := call_registerCallBacksAux_backs_other info mainPairs pipePairs A_in P_in A_out P_out argVals v_ret hni
      [ρ₁] br₁ env aid (fun r hr => hne r (by simp at hr; subst hr; exact .head _))
    exact ih2.trans ih1
termination_by regs _ _ _ => regs.length

theorem call_registerCallBacks_flat {env : HiTypeEnv T GF Eff pc}
    {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {TermPost : TerminationInfo → IProp GF}
    {info : InferredSigSlots} {binds : AeneasCallBinds T GF Eff pc ctx info}
    {retCur : CallBindCursor T GF Eff pc} {wirePreds : DagWirePreds T GF Eff pc ctx}
    {γt : LLBCThreadId} (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (argVals : List SymVal) (v_ret : SymVal)
    (hni : info.sig.nestedInnerRegions = [])
    (hrem_edge : ∀ r_short r_long, info.remEdgeSlotTysFor r_short r_long = [])
    (hproj_in : ∀ ρ, callProjMutKeysAt ρ info.sig.output v_ret = [])
    (hproj_out : ∀ ρ, (info.sig.inputs.zip argVals).flatMap (fun (t, v) => callProjMutKeysAt ρ t v) = [])
    (hkeys_in : ∀ ρ, callDirectMutKeysAt ρ info.sig.output v_ret = ((A_out ρ).flatMap absInKeysOfEntry).map Prod.fst)
    (hkeys_out : ∀ ρ, (info.sig.inputs.zip argVals).flatMap (fun (t, v) => callDirectMutKeysAt ρ t v) = ((A_in ρ).flatMap absOutKeysOfEntry).map Prod.fst) :
    ∀ (regs : List RegionVar)
      (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)))
      (env_in : SymExecEnv ctx),
      regs.Nodup → (∀ ρ ∈ regs, (lookupDagAbsId? mainPairs ρ).isSome = true) →
      (∀ ρ₁ ∈ regs, ∀ ρ₂ ∈ regs, (lookupDagAbsId? mainPairs ρ₁).getD 0 = (lookupDagAbsId? mainPairs ρ₂).getD 0 → ρ₁ = ρ₂) →
      let env_out := registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out (some argVals) (some v_ret) regs backs env_in
      BackTupleSpecAux env ctx bridge OpaqueBorrowAdtSpec.empty MSpecs TermPost binds retCur wirePreds γt regs backs ⊢@{IProp GF}
        [∗list] ρ ∈ regs, ∃ cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap,
          ⌜env_out.backs ((lookupDagAbsId? mainPairs ρ).getD 0) =
            makeCallBack ctx (((A_out ρ).flatMap absInKeysOfEntry).map Prod.fst)
              (((A_in ρ).flatMap absOutKeysOfEntry).map Prod.fst) (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) cl⌝ ∗
          MainBackClosureSpec env ctx bridge OpaqueBorrowAdtSpec.empty MSpecs TermPost binds retCur wirePreds γt ρ cl
  | [], _, _, _, _, _ => by
    dsimp only; rw [BackTupleSpecAux.eq_def]
    iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | [ρ], br, env_in, _, hsome, _ => by
    dsimp only; conv => lhs; rw [BackTupleSpecAux.eq_def]
    have hnf : info.sig.nestedInnerRegions.contains ρ = false := by rw [hni]; rfl
    simp only [hnf, Bool.false_eq_true, ↓reduceDIte]
    obtain ⟨id_m, hlk⟩ := Option.isSome_iff_exists.mp (hsome ρ (.head _))
    let cl := cast (by dsimp only [List.map, rightProdType, BackRegionClosure]; exact ite_eq_right_of_eq_false _ _ (eq_false hnf)) br
    have heq_b : (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out (some argVals) (some v_ret) [ρ] br env_in).backs
        ((lookupDagAbsId? mainPairs ρ).getD 0) =
        makeCallBack ctx (((A_out ρ).flatMap absInKeysOfEntry).map Prod.fst)
          (((A_in ρ).flatMap absOutKeysOfEntry).map Prod.fst) (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) cl := by
      dsimp only [registerCallBacksAux]; rw [hlk]; dsimp only [Option.getD]
      have houtl1 : ((outlivesChildrenFor info.sig ρ).flatMap fun r_short =>
          match lookupDagAbsId? mainPairs r_short with
          | some id_s => (List.range (info.remEdgeSlotTysFor r_short ρ).length).map (BackSlotKey.edge id_s id_m)
          | none => []) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro r_short _
        cases lookupDagAbsId? mainPairs r_short <;> simp [hrem_edge]
      have houtl2 : ((info.sig.activeRegions.filter fun r_long => (outlivesChildrenFor info.sig r_long).contains ρ).flatMap fun r_long =>
          match lookupDagAbsId? mainPairs r_long with
          | some id_l => (List.range (info.remEdgeSlotTysFor ρ r_long).length).map (BackSlotKey.edge id_m id_l)
          | none => []) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro r_long _
        cases lookupDagAbsId? mainPairs r_long <;> simp [hrem_edge]
      simp only [hni, List.contains_nil, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true, ↓reduceDIte,
        hproj_in ρ, hproj_out ρ, hkeys_in ρ, hkeys_out ρ, houtl1, houtl2, List.filter_nil, List.flatMap_nil,
        List.append_nil, SymExecEnv.insertBack, beq_self_eq_true, cl]
    iintro Hspec; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
    iexists cl; isplitr
    · ipureintro; exact heq_b
    · iexact Hspec
  | ρ₁ :: ρ₂ :: rest, (br₁, tl), env_in, hnd, hsome, hinj => by
    rw [List.nodup_cons] at hnd
    have hs1 : ∀ r ∈ [ρ₁], (lookupDagAbsId? mainPairs r).isSome = true := fun r hr => by
      simp at hr; subst hr; exact hsome ρ₁ (.head _)
    have hs2 : ∀ r ∈ ρ₂ :: rest, (lookupDagAbsId? mainPairs r).isSome = true := fun r hr => hsome r (.tail _ hr)
    have hi1 : ∀ r₁ ∈ [ρ₁], ∀ r₂ ∈ [ρ₁], (lookupDagAbsId? mainPairs r₁).getD 0 = (lookupDagAbsId? mainPairs r₂).getD 0 → r₁ = r₂ := by
      intro r₁ hr1 r₂ hr2 _; simp at hr1 hr2; rw [hr1, hr2]
    have hi2 : ∀ r₁ ∈ ρ₂ :: rest, ∀ r₂ ∈ ρ₂ :: rest, (lookupDagAbsId? mainPairs r₁).getD 0 = (lookupDagAbsId? mainPairs r₂).getD 0 → r₁ = r₂ :=
      fun r₁ hr1 r₂ hr2 => hinj r₁ (.tail _ hr1) r₂ (.tail _ hr2)
    let env₁ := registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out (some argVals) (some v_ret) [ρ₁] br₁ env_in
    have ih1 := call_registerCallBacks_flat mainPairs pipePairs A_in P_in A_out P_out argVals v_ret
      hni hrem_edge hproj_in hproj_out hkeys_in hkeys_out [ρ₁] br₁ env_in (List.nodup_singleton _) hs1 hi1
    have ih2 := call_registerCallBacks_flat mainPairs pipePairs A_in P_in A_out P_out argVals v_ret
      hni hrem_edge hproj_in hproj_out hkeys_in hkeys_out (ρ₂ :: rest) tl env₁ hnd.2 hs2 hi2
    have hother1 : (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out (some argVals) (some v_ret)
          (ρ₂ :: rest) tl env₁).backs ((lookupDagAbsId? mainPairs ρ₁).getD 0) =
        env₁.backs ((lookupDagAbsId? mainPairs ρ₁).getD 0) :=
      call_registerCallBacksAux_backs_other info mainPairs pipePairs A_in P_in A_out P_out argVals v_ret hni
        (ρ₂ :: rest) tl env₁ _ fun r hr heq => hnd.1 ((hinj r (.tail _ hr) ρ₁ (.head _) heq) ▸ hr)
    dsimp only; conv => lhs; rw [BackTupleSpecAux.eq_def]
    iintro ⟨H1, H2⟩
    ihave R1' := ih1 $$ H1
    ihave R1 := (BigSepL.bigSepL_singleton (PROP := IProp GF)).1 $$ R1'
    ihave R2 := ih2 $$ H2
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [R1]
    · icases R1 with ⟨%cl1, %hcl1, Hm1⟩
      iexists cl1; isplitr
      · ipureintro; exact hother1.trans hcl1
      · iexact Hm1
    · iexact R2
termination_by regs _ _ _ _ _ => regs.length

theorem call_interpAbsLoanShrIn_pending {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} :
    ∀ {xs : List (PendingRetAbsShr T GF Eff pc L S γt)},
      (∀ x ∈ xs, L x.ℓ_root = x.ℓ_phys ∧ S.get? x.ℓ_phys = some x.pin) →
      InterpAbsLoanShrIn S L γt (xs.map fun x => (x.ℓ_root, (1 : Qp))) ⊢@{IProp GF}
        [∗list] x ∈ xs, x.pin.tokOf γt 1 x.ℓ_phys
  | [], _ => by simp [InterpAbsLoanShrIn_nil]
  | x :: xs, hx => by
    simp only [List.map_cons]
    refine (InterpAbsLoanShrIn_cons S L γt (x.ℓ_root, (1 : Qp)) _).1.trans ?_
    refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    have hhd := hx x (.head _)
    rw [hhd.1, hhd.2]
    exact BI.sep_mono .rfl (call_interpAbsLoanShrIn_pending fun y hy => hx y (.tail _ hy))

private theorem call_mem_mutBorrows_of_callArgMutLoans :
    ∀ {τ : SymTy} {v : SymVal} {ℓ : LLBC.Loan} {τ_b : SymTy},
      (ℓ, τ_b) ∈ callArgMutLoans τ v → ℓ ∈ mutBorrowsInVal v
  | .ref _ _ .Mut, .borrowMut ℓ' _, _, _, h => by
    simp only [callArgMutLoans, List.mem_singleton, Prod.mk.injEq] at h
    rw [h.1, mutBorrowsInVal_borrowMut]; exact List.mem_cons_self
  | .pattern base _, v, _, _, h => call_mem_mutBorrows_of_callArgMutLoans h
  | .box base, .box v, ℓ, τ_b, h => by
    have ih := call_mem_mutBorrows_of_callArgMutLoans (τ := base) (v := v) h
    rw [mutBorrowsInVal_box]; exact ih
  | .tuple ts, .tuple vs, ℓ, τ_b, h => by
    dsimp only [callArgMutLoans] at h; rw [List.mem_flatMap] at h
    rcases h with ⟨⟨t', v'⟩, hp, hm⟩
    have hmem := List.of_mem_zip hp
    have : sizeOf t' < sizeOf (SymTy.tuple ts) := SymTy.mem_tuple_sizeOf_lt hmem.1
    have ih := call_mem_mutBorrows_of_callArgMutLoans (τ := t') (v := v') hm
    rw [mutBorrowsInVal_tuple, List.mem_flatMap]; exact ⟨v', hmem.2, ih⟩
  | .scalar _, _, _, _, h | .array _ _, _, _, _, h | .slice _, _, _, _, h | .adt _ _ _ _ _, _, _, _, h
  | .rawPtr _ _, _, _, _, h | .fnDef _ _, _, _, _, h | .fnPtr _ _, _, _, _, h | .typeVar _, _, _, _, h
  | .traitType _ _, _, _, _, h | .never, _, _, _, h | .ref _ _ .Shared, _, _, _, h
  | .box _, .bool _, _, _, h | .box _, .int _ _, _, _, h | .box _, .char _, _, _, h
  | .box _, .fnDef _, _, _, h | .box _, .boxDerefPtr _ _, _, _, h | .box _, .bot _, _, _, h
  | .box _, .loanMut _ _, _, _, h | .box _, .loanShr _ _, _, _, h | .box _, .borrowMut _ _, _, _, h
  | .box _, .borrowShr _ _, _, _, h | .box _, .borrowRes _ _, _, _, h | .box _, .borrowFake _, _, _, h
  | .box _, .sym _ _, _, _, h | .box _, .symB _ _, _, _, h | .box _, .ignored _, _, _, h
  | .box _, .tuple _, _, _, h | .box _, .variant _ _ _ _, _, _, h | .box _, .array _ _, _, _, h
  | .box _, .slice _, _, _, h
  | .tuple _, .bool _, _, _, h | .tuple _, .int _ _, _, _, h | .tuple _, .char _, _, _, h
  | .tuple _, .fnDef _, _, _, h | .tuple _, .boxDerefPtr _ _, _, _, h | .tuple _, .bot _, _, _, h
  | .tuple _, .loanMut _ _, _, _, h | .tuple _, .loanShr _ _, _, _, h | .tuple _, .borrowMut _ _, _, _, h
  | .tuple _, .borrowShr _ _, _, _, h | .tuple _, .borrowRes _ _, _, _, h | .tuple _, .borrowFake _, _, _, h
  | .tuple _, .sym _ _, _, _, h | .tuple _, .symB _ _, _, _, h | .tuple _, .ignored _, _, _, h
  | .tuple _, .box _, _, _, h | .tuple _, .variant _ _ _ _, _, _, h | .tuple _, .array _ _, _, _, h
  | .tuple _, .slice _, _, _, h
  | .ref _ _ .Mut, .bool _, _, _, h | .ref _ _ .Mut, .int _ _, _, _, h | .ref _ _ .Mut, .char _, _, _, h
  | .ref _ _ .Mut, .fnDef _, _, _, h | .ref _ _ .Mut, .boxDerefPtr _ _, _, _, h | .ref _ _ .Mut, .bot _, _, _, h
  | .ref _ _ .Mut, .loanMut _ _, _, _, h | .ref _ _ .Mut, .loanShr _ _, _, _, h | .ref _ _ .Mut, .borrowShr _ _, _, _, h
  | .ref _ _ .Mut, .borrowRes _ _, _, _, h | .ref _ _ .Mut, .borrowFake _, _, _, h | .ref _ _ .Mut, .sym _ _, _, _, h
  | .ref _ _ .Mut, .symB _ _, _, _, h | .ref _ _ .Mut, .ignored _, _, _, h | .ref _ _ .Mut, .box _, _, _, h
  | .ref _ _ .Mut, .tuple _, _, _, h | .ref _ _ .Mut, .variant _ _ _ _, _, _, h | .ref _ _ .Mut, .array _ _, _, _, h
  | .ref _ _ .Mut, .slice _, _, _, h => by simp [callArgMutLoans] at h
termination_by τ _ _ _ => sizeOf τ

private theorem call_mem_mutBorrows_of_callArgMutLoansList
    {τs : List SymTy} {vs : List SymVal} {ℓ : LLBC.Loan} {τ_b : SymTy}
    (h : (ℓ, τ_b) ∈ callArgMutLoansList τs vs) : ∃ v ∈ vs, ℓ ∈ mutBorrowsInVal v := by
  dsimp only [callArgMutLoansList] at h; rw [List.mem_flatMap] at h
  rcases h with ⟨⟨t, v⟩, hp, hm⟩
  exact ⟨v, (List.of_mem_zip hp).2, call_mem_mutBorrows_of_callArgMutLoans hm⟩

mutual
  private theorem call_containsBorrowShr_of_callArg {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry},
        τ.isFlatArgTy = true →
        CallArgToAbs krate opaqueAdts Ω_in τ v A P →
        ∀ ρ ℓ τ_b, .borrowShr ℓ τ_b ∈ A ρ → symValContainsBorrowShrLeaf ℓ v
    | _, _, _, _, _, .plain _ _ _, _, _, _, h => by cases h
    | _, _, _, _, _, .sharedStatic _ _, _, _, _, h => by cases h
    | _, _, _, _, _, .shared _ _ _, ρ, ℓ, τ_b, h => by
      dsimp only at h; split at h <;> simp at h; subst h; exact .borrowShr
    | _, _, _, _, _, .«mut» _ _ _ _, _, _, _, h => by
      dsimp only at h; split at h <;> simp at h
    | _, _, _, _, hfl, .box _ hi, ρ, ℓ, τ_b, h =>
      .box (call_containsBorrowShr_of_callArg (SymTy.isFlatArgTy_box hfl) hi ρ ℓ τ_b h)
    | _, _, _, _, hfl, .pattern _ hi, ρ, ℓ, τ_b, h =>
      call_containsBorrowShr_of_callArg (SymTy.isFlatArgTy_pattern hfl) hi ρ ℓ τ_b h
    | _, _, _, _, hfl, .tuple hl, ρ, ℓ, τ_b, h => by
      obtain ⟨v₀, hv₀, hs⟩ := call_containsBorrowShr_of_callArgs (SymTy.isFlatArgTy_tuple hfl) hl ρ ℓ τ_b h
      exact .tuple hv₀ hs
    | _, _, _, _, hfl, .sharedUnfold _ hbor _ _ _ _ _ _, _, _, _, _ => by
      rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
    | _, _, _, _, hfl, .refMutNestedSym _ hbor _ _ _ _ _, _, _, _, _ => by
      rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
    | _, _, _, _, hfl, .symProj hbor _ hhead _ _, _, _, _, _ => by
      cases ‹SymTy› <;> simp_all [SymTy.isSymProjHeadDag, SymTy.isFlatArgTy]
  termination_by τ _ _ _ _ => (sizeOf τ, 0)

  private theorem call_containsBorrowShr_of_callArgs {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry},
        (∀ t ∈ τs, t.isFlatArgTy = true) →
        CallArgsToAbs krate opaqueAdts Ω_in τs vs A P →
        ∀ ρ ℓ τ_b, .borrowShr ℓ τ_b ∈ A ρ → ∃ v ∈ vs, symValContainsBorrowShrLeaf ℓ v
    | _, _, _, _, _, .nil, _, _, _, h => by cases h
    | _, _, _, _, hfl, .cons hhd htl, ρ, ℓ, τ_b, h => by
      rcases List.mem_append.mp h with h1 | h2
      · exact ⟨_, .head _, call_containsBorrowShr_of_callArg (hfl _ (.head _)) hhd ρ ℓ τ_b h1⟩
      · obtain ⟨v, hv, hs⟩ := call_containsBorrowShr_of_callArgs (fun t ht => hfl t (.tail _ ht)) htl ρ ℓ τ_b h2
        exact ⟨v, .tail _ hv, hs⟩
  termination_by τs _ _ _ _ => (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; try omega
end

private theorem call_symValContainsBorrowShrLeaf_to_contains {ℓ : LLBC.Loan} :
    ∀ {v : SymVal}, symValContainsBorrowShrLeaf ℓ v →
      ℓ ∈ shrBorrowsInVal v ∧ v.containsBorrowShrRes ℓ = true
  | _, .borrowShr => ⟨by rw [shrBorrowsInVal_leaf _ trivial]; exact List.mem_cons_self, by simp [SymVal.containsBorrowShrRes]⟩
  | _, .box h =>
    let ih := call_symValContainsBorrowShrLeaf_to_contains h
    ⟨by rw [shrBorrowsInVal_box]; exact ih.1, by simpa [SymVal.containsBorrowShrRes] using ih.2⟩
  | _, .borrowMut h =>
    let ih := call_symValContainsBorrowShrLeaf_to_contains h
    ⟨by rw [shrBorrowsInVal_borrowMut]; exact ih.1, by simpa [SymVal.containsBorrowShrRes] using ih.2⟩
  | _, .loanShr h =>
    let ih := call_symValContainsBorrowShrLeaf_to_contains h
    ⟨by rw [shrBorrowsInVal_loanShr]; exact ih.1, by simpa [SymVal.containsBorrowShrRes] using ih.2⟩
  | _, .tuple hm h =>
    let ih := call_symValContainsBorrowShrLeaf_to_contains h
    ⟨by rw [shrBorrowsInVal_tuple, List.mem_flatMap]; exact ⟨_, hm, ih.1⟩,
     by simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, hm, ih.2⟩⟩
  | _, .variant hm h =>
    let ih := call_symValContainsBorrowShrLeaf_to_contains h
    ⟨by rw [shrBorrowsInVal_variant, List.mem_flatMap]; exact ⟨_, hm, ih.1⟩,
     by simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, hm, ih.2⟩⟩
  | _, .array hm h =>
    let ih := call_symValContainsBorrowShrLeaf_to_contains h
    ⟨by rw [shrBorrowsInVal_array, List.mem_flatMap]; exact ⟨_, hm, ih.1⟩,
     by simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, hm, ih.2⟩⟩
  | _, .slice hm h =>
    let ih := call_symValContainsBorrowShrLeaf_to_contains h
    ⟨by rw [shrBorrowsInVal_slice, List.mem_flatMap]; exact ⟨_, hm, ih.1⟩,
     by simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
        exact ⟨_, hm, ih.2⟩⟩

theorem call_mem_allLoans_of_argMut {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω_args : SymState} {τs : List SymTy} {argVals : List SymVal}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω_args argVals)
    (hnoLoans : ∀ v ∈ argVals, v.hasLoans = false)
    {ℓ' : LLBC.Loan} {τ : SymTy} (hcm : (ℓ', τ) ∈ callArgMutLoansList τs argVals) :
    ℓ' ∈ Ω_args.allLoans := by
  let Ω_p := pushPendingAnons Ω_args argVals
  obtain ⟨v, hv, hmb⟩ := call_mem_mutBorrows_of_callArgMutLoansList hcm
  obtain ⟨xs_a, hxs_perm, hxs_map⟩ := pushPendingAnons_anons_perm argVals Ω_args
  have hpos_mb : 0 < Ω_p.allMutBorrows.count ℓ' := by
    have hfm : ℓ' ∈ Ω_p.anons.toList.flatMap (fun p => mutBorrowsInVal p.2) := by
      have hp := (cntPerm_flatMap hxs_perm (fun p : LLBC.Unnamed × SymVal => mutBorrowsInVal p.2)).symm
      apply hp.mem_iff.mp; rw [List.flatMap_append]; refine List.mem_append_left _ ?_
      have hfm_m := (cntPerm_flatMap hxs_map mutBorrowsInVal).symm.mem_iff.mpr (List.mem_flatMap.mpr ⟨v, hv, hmb⟩)
      suffices haux : ∀ (xs : List (LLBC.Unnamed × SymVal)),
          ℓ' ∈ (xs.map Prod.snd).flatMap mutBorrowsInVal →
          ℓ' ∈ xs.flatMap (fun p => mutBorrowsInVal p.2) from haux xs_a hfm_m
      intro xs; induction xs with | nil => intro hx; cases hx | cons p ps ih =>
        intro hx
        simp only [List.map_cons, List.flatMap_cons, List.mem_append] at hx ⊢
        rcases hx with h1 | h2; exact Or.inl h1; exact Or.inr (ih h2)
    exact List.count_pos_iff.mpr (List.mem_append_left _ (List.mem_append_right _ hfm))
  by_cases hext : ℓ' ∈ ext.mutLoans
  · obtain ⟨A, hA, _, hbm⟩ := hwf.countingWF.mutCons.extMutInNonEndAbs ℓ' hext
    rw [RegionAbs.containsBorrowMut, List.any_eq_true] at hbm; obtain ⟨e, he_a, hce⟩ := hbm
    exact (mem_allLoans_iff_containsLoan Ω_args ℓ').mpr (Or.inr (Or.inr (Or.inr ⟨A, by simpa [Ω_p, pushPendingAnons_abs] using hA,
      List.any_eq_true.mpr ⟨e, he_a, call_containsLoan_of_containsBorrowMut hce⟩⟩)))
  · have hpos_ml : 0 < Ω_p.allMutLoans.count ℓ' := by
      have heq := hwf.countingWF.mutCons.countEq ℓ'; dsimp only [mutBorrowCount, mutLoanCount] at heq
      have h0 : (if ℓ' ∈ ext.mutLoans then 1 else 0) = 0 := if_neg hext; omega
    rcases (mem_allMutLoans_iff_containsLoanMut Ω_p ℓ').mp (List.count_pos_iff.mp hpos_ml) with
      ⟨x, w, hx, hcw⟩ | ⟨u, w, hu, hcw⟩ | ⟨A, hA, hcA⟩
    · exact (mem_allLoans_iff_containsLoan Ω_args ℓ').mpr (Or.inl ⟨x, w, by simpa [Ω_p, pushPendingAnons_locals] using hx,
        SymVal.containsLoan_of_containsLoanMut hcw⟩)
    · have hm_an : (u, w) ∈ Ω_p.anons.toList := (Ω_p.getAnon?_eq_some_iff_mem_toList u w).mp hu
      rcases hxs_perm.mem_iff.mp hm_an with h_new | h_old
      · have hfl := hnoLoans w (hxs_map.mem_iff.mp (List.mem_map_of_mem h_new))
        have hf_lm : w.containsLoanMut ℓ' = false := by
          suffices haux : ∀ (v_w : SymVal), v_w.hasLoans = false → v_w.containsLoanMut ℓ' = false from haux w hfl
          intro v_w hfl'; induction v_w using SymVal.ind with
          | loanMut _ _ => simp [SymVal.hasLoans] at hfl'
          | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [SymVal.hasLoans] at hfl'; simpa [SymVal.containsLoanMut] using ih hfl'
          | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
            rw [SymVal.hasLoans, List.any_eq_false] at hfl'; rw [SymVal.containsLoanMut, List.any_eq_false]
            rintro ⟨f, hf⟩ _; have hb : f.hasLoans = false := Bool.eq_false_iff.mpr fun ht => hfl' ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
            simp [ih f hf hb]
          | _ => simp [SymVal.containsLoanMut]
        rw [hf_lm] at hcw; cases hcw
      · exact (mem_allLoans_iff_containsLoan Ω_args ℓ').mpr (Or.inr (Or.inl ⟨u, w,
          (Ω_args.getAnon?_eq_some_iff_mem_toList u w).mpr h_old, SymVal.containsLoan_of_containsLoanMut hcw⟩))
    · obtain ⟨e, he_a, hce⟩ := List.any_eq_true.mp hcA
      exact (mem_allLoans_iff_containsLoan Ω_args ℓ').mpr (Or.inr (Or.inr (Or.inr ⟨A, by simpa [Ω_p, pushPendingAnons_abs] using hA,
        List.any_eq_true.mpr ⟨e, he_a, by
          cases e <;> simp only [AbsProjEntry.containsLoanMut, AbsProjEntry.containsLoan] at hce ⊢ <;>
            first | exact hce | exact SymVal.containsLoan_of_containsLoanMut hce⟩⟩)))

theorem call_mem_allLoans_of_callArg {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω_args : SymState} {τs : List SymTy} {argVals : List SymVal}
    {A_in P_in : RegionVar → List AbsProjEntry}
    (hfl : ∀ t ∈ τs, t.isFlatArgTy = true)
    (hwf : StateWFWithPending krate opaqueAdts ext Ω_args argVals)
    (hnoLoans : ∀ v ∈ argVals, v.hasLoans = false)
    (hargs : CallArgsToAbs krate opaqueAdts Ω_args τs argVals A_in P_in)
    (hmut_cm : ∀ ρ e, e ∈ A_in ρ → ∀ ℓ v_b, e = .borrowMut ℓ v_b →
      ∃ τ_b, v_b = .ignored τ_b ∧ (ℓ, τ_b) ∈ callArgMutLoansList τs argVals)
    {ρ : RegionVar} {e : AbsProjEntry} (he : e ∈ A_in ρ)
    (hflat : (∃ ℓ τ, e = .borrowShr ℓ τ) ∨ (∃ ℓ τ, e = .borrowMut ℓ (.ignored τ)))
    {ℓ : LLBC.Loan} (hcl : e.containsLoan ℓ = true) :
    ℓ ∈ Ω_args.allLoans := by
  let Ω_p := pushPendingAnons Ω_args argVals
  rcases hflat with ⟨ℓ', τ, rfl⟩ | ⟨ℓ', τ, rfl⟩
  · simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hcl; subst hcl
    obtain ⟨v, hv, hs⟩ := call_containsBorrowShr_of_callArgs hfl hargs ρ ℓ' τ he
    have hsb := call_symValContainsBorrowShrLeaf_to_contains hs
    obtain ⟨xs_a, hxs_perm, hxs_map⟩ := pushPendingAnons_anons_perm argVals Ω_args
    have hbor_res : Ω_p.containsBorrowShrRes ℓ' := by
      have hv_map : v ∈ xs_a.map Prod.snd := hxs_map.symm.subset hv
      obtain ⟨⟨u₀, _⟩, hm_u₀, rfl⟩ := List.mem_map.mp hv_map
      exact Or.inr (Or.inl ⟨u₀, v, (Ω_p.getAnon?_eq_some_iff_mem_toList u₀ _).mpr
        (hxs_perm.symm.subset (List.mem_append_left _ hm_u₀)), hsb.2⟩)
    rcases hwf.countingWF.shrBacked.backed ℓ' hbor_res with
      (⟨x, w, hx, hcw⟩ | ⟨u, w, hu, hcw⟩ | hst | ⟨A, hA, hcA⟩) | hl_ext
    · exact (mem_allLoans_iff_containsLoan Ω_args ℓ').mpr (Or.inl ⟨x, w, by simpa [Ω_p, pushPendingAnons_locals] using hx,
        SymVal.containsLoan_of_containsLoanShr hcw⟩)
    · have hm_an : (u, w) ∈ Ω_p.anons.toList := (Ω_p.getAnon?_eq_some_iff_mem_toList u w).mp hu
      rcases hxs_perm.mem_iff.mp hm_an with h_new | h_old
      · have hfl := hnoLoans w (hxs_map.mem_iff.mp (List.mem_map_of_mem h_new))
        have hf_ls : w.containsLoanShr ℓ' = false := by
          suffices haux : ∀ (v_w : SymVal), v_w.hasLoans = false → v_w.containsLoanShr ℓ' = false from haux w hfl
          intro v_w hfl'; induction v_w using SymVal.ind with
          | loanShr _ _ => simp [SymVal.hasLoans] at hfl'
          | box _ ih | borrowMut _ _ ih => simp [SymVal.hasLoans] at hfl'; simpa [SymVal.containsLoanShr] using ih hfl'
          | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
            rw [SymVal.hasLoans, List.any_eq_false] at hfl'; rw [SymVal.containsLoanShr, List.any_eq_false]
            rintro ⟨f, hf⟩ _; have hb : f.hasLoans = false := Bool.eq_false_iff.mpr fun ht => hfl' ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
            simp [ih f hf hb]
          | _ => simp [SymVal.containsLoanShr]
        rw [hf_ls] at hcw; cases hcw
      · exact (mem_allLoans_iff_containsLoan Ω_args ℓ').mpr (Or.inr (Or.inl ⟨u, w,
          (Ω_args.getAnon?_eq_some_iff_mem_toList u w).mpr h_old, SymVal.containsLoan_of_containsLoanShr hcw⟩))
    · exact (mem_allLoans_iff_containsLoan Ω_args ℓ').mpr (Or.inr (Or.inr (Or.inl (by
        simpa [Ω_p, SymState.getStaticLoan?, pushPendingAnons_staticLoans] using hst))))
    · obtain ⟨e, he_a, hce⟩ := List.any_eq_true.mp hcA
      exact (mem_allLoans_iff_containsLoan Ω_args ℓ').mpr (Or.inr (Or.inr (Or.inr ⟨A, by simpa [Ω_p, pushPendingAnons_abs] using hA,
        List.any_eq_true.mpr ⟨e, he_a, by
          cases e <;> simp only [AbsProjEntry.containsLoanShr, AbsProjEntry.containsLoan] at hce ⊢ <;>
            first | exact hce | exact SymVal.containsLoan_of_containsLoanShr hce⟩⟩)))
    · obtain ⟨A, hA, _, hbm⟩ := hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ' hl_ext
      exact (mem_allLoans_iff_containsLoan Ω_args ℓ').mpr (Or.inr (Or.inr (Or.inr ⟨A, by simpa [Ω_p, pushPendingAnons_abs] using hA,
        List.any_eq_true.mpr (by
          obtain ⟨e, he_a, hce⟩ := List.any_eq_true.mp hbm; refine ⟨e, he_a, ?_⟩
          cases e <;> simp only [AbsProjEntry.containsBorrowShrRes, AbsProjEntry.containsLoan] at hce ⊢ <;>
            first | exact hce | exact SymVal.containsLoan_of_containsBorrowShrRes hce)⟩)))
  · simp only [AbsProjEntry.containsLoan, beq_iff_eq, SymVal.containsLoan_leaf _ trivial, Bool.or_false] at hcl; subst hcl
    obtain ⟨τ_b, hinj, hcm⟩ := hmut_cm ρ (.borrowMut ℓ' (.ignored τ)) he ℓ' (.ignored τ) rfl
    cases hinj; exact call_mem_allLoans_of_argMut hwf hnoLoans hcm

theorem call_containsSym_of_containsSymB := @callPush_containsSym_of_containsSymB

theorem call_absEntry_containsSym_of_containsSymB {e : AbsProjEntry} {σ : SymId}
    (h : e.containsSymB σ = true) : e.containsSym σ = true := by
  cases e with
  | borrowMut _ v | loanShr _ v =>
    simpa [AbsProjEntry.containsSym, AbsProjEntry.containsSymB] using callPush_containsSym_of_containsSymB h
  | loanMut _ _ | borrowShr _ _ => simp [AbsProjEntry.containsSymB] at h
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    simpa [AbsProjEntry.containsSym, AbsProjEntry.containsSymB] using h

theorem call_stateFracSums_congr_LS {krate : Crate}
    (o₁ o₂ : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
    (Ω : SymState) (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (complSyms : List SymId)
    (ho : ∀ ℓ ∈ Ω.allLoans, o₁ ℓ = o₂ ℓ ∧ o₁ (L₁ ℓ) = o₂ (L₂ ℓ))
    (hL : ∀ ℓ ∈ Ω.allLoans, L₁ ℓ = L₂ ℓ)
    (hsb : ∀ σ entry, (σ ∈ Ω.allSyms ∨ σ ∈ complSyms) → Γ_symB.get? σ = some entry →
      (∀ ℓ, entry.valSym.containsLoan ℓ = true → ℓ ∈ Ω.allLoans) ∧
      (∀ ℓ, entry.inner.containsLoan ℓ = true → ℓ ∈ Ω.allLoans)) :
    (∀ ℓ_p,
      stateShrFracSumPhys o₁ krate Ω Γ_symB L₁ F_loc F_anon F_abs ℓ_p complSyms =
      stateShrFracSumPhys o₂ krate Ω Γ_symB L₂ F_loc F_anon F_abs ℓ_p complSyms) ∧
    (∀ ℓ_v,
      stateShrFracSumSym (fun ℓ => o₁ (L₁ ℓ)) krate Ω Γ_symB F_loc F_anon F_abs ℓ_v complSyms =
      stateShrFracSumSym (fun ℓ => o₂ (L₂ ℓ)) krate Ω Γ_symB F_loc F_anon F_abs ℓ_v complSyms) ∧
    (∀ ℓ_v,
      stateResOnlyFracSum o₁ Ω id F_loc F_anon F_abs ℓ_v =
      stateResOnlyFracSum o₂ Ω id F_loc F_anon F_abs ℓ_v) := by
  have hmem_loc_l : ∀ x v, (x, .live v) ∈ Ω.locals.toList → ∀ ℓ, v.containsLoan ℓ = true → ℓ ∈ Ω.allLoans :=
    fun x v hx ℓ hl => (mem_allLoans_iff_containsLoan Ω ℓ).mpr
      (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hx, hl⟩)
  have hmem_an_l : ∀ u v, (u, v) ∈ Ω.anons.toList → ∀ ℓ, v.containsLoan ℓ = true → ℓ ∈ Ω.allLoans :=
    fun u v hu ℓ hl => (mem_allLoans_iff_containsLoan Ω ℓ).mpr
      (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hu, hl⟩))
  have hmem_abs_l : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ, e.containsLoan ℓ = true → ℓ ∈ Ω.allLoans :=
    fun A hA e he ℓ hl => (mem_allLoans_iff_containsLoan Ω ℓ).mpr
      (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hl⟩⟩)))
  have hmem_loc_s : ∀ x v, (x, .live v) ∈ Ω.locals.toList → ∀ σ, v.containsSym σ = true → σ ∈ Ω.allSyms :=
    fun x v hx σ hs => (mem_allSyms_iff_containsSym Ω σ).mpr
      (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hx, hs⟩)
  have hmem_an_s : ∀ u v, (u, v) ∈ Ω.anons.toList → ∀ σ, v.containsSym σ = true → σ ∈ Ω.allSyms :=
    fun u v hu σ hs => (mem_allSyms_iff_containsSym Ω σ).mpr
      (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hu, hs⟩))
  have hmem_abs_s : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ, e.containsSym σ = true → σ ∈ Ω.allSyms :=
    fun A hA e he σ hs => (mem_allSyms_iff_containsSym Ω σ).mpr
      (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hs⟩⟩))
  have hsb_phys : ∀ σ entry, (σ ∈ Ω.allSyms ∨ σ ∈ complSyms) → Γ_symB.get? σ = some entry →
      (∀ ℓ, entry.valSym.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) ∧
      (∀ ℓ, entry.valSym.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) ∧
      (∀ ℓ, entry.inner.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) ∧
      (∀ ℓ, entry.inner.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) := fun σ entry hσ hg =>
    let hh := hsb σ entry hσ hg
    ⟨fun ℓ h1 => (ho ℓ (hh.1 ℓ (SymVal.containsLoan_of_containsLoanShr h1))).2,
     fun ℓ h1 => hL ℓ (hh.1 ℓ (SymVal.containsLoan_of_containsBorrowShrRes h1)),
     fun ℓ h1 => (ho ℓ (hh.2 ℓ (SymBInnerSnap.containsLoan_of_containsLoanShr h1))).2,
     fun ℓ h1 => hL ℓ (hh.2 ℓ (SymBInnerSnap.containsLoan_of_containsBorrowShrRes h1))⟩
  have hsb_sym : ∀ σ entry, (σ ∈ Ω.allSyms ∨ σ ∈ complSyms) → Γ_symB.get? σ = some entry →
      (∀ ℓ, entry.valSym.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) ∧
      (∀ ℓ, entry.valSym.containsBorrowShrRes ℓ = true → id ℓ = id ℓ) ∧
      (∀ ℓ, entry.inner.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) ∧
      (∀ ℓ, entry.inner.containsBorrowShrRes ℓ = true → id ℓ = id ℓ) := fun σ entry hσ hg =>
    let hh := hsb σ entry hσ hg
    ⟨fun ℓ h1 => (ho ℓ (hh.1 ℓ (SymVal.containsLoan_of_containsLoanShr h1))).2,
     fun _ _ => rfl,
     fun ℓ h1 => (ho ℓ (hh.2 ℓ (SymBInnerSnap.containsLoan_of_containsLoanShr h1))).2,
     fun _ _ => rfl⟩
  refine ⟨fun ℓ_p => ?_, fun ℓ_v => ?_, fun ℓ_v => ?_⟩
  · unfold stateShrFracSumPhys
    congr 1
    · congr 1
      · congr 1
        · apply List.map_congr_left; rintro ⟨x, s⟩ hx
          cases s with | dead _ => rfl | live v =>
          dsimp only
          have hl : ∀ ℓ, v.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := hmem_loc_l x v hx
          have hs : ∀ σ, v.containsSymB σ = true → σ ∈ Ω.allSyms := fun σ h => hmem_loc_s x v hx σ (call_containsSym_of_containsSymB h)
          rw [call_valShrFracSum_congr o₁ o₂ L₁ L₂ ℓ_p (F_loc x) v
              (fun ℓ h => (ho ℓ (hl ℓ (SymVal.containsLoan_of_containsLoanShr h))).2)
              (fun ℓ h => hL ℓ (hl ℓ (SymVal.containsLoan_of_containsBorrowShrRes h))),
            call_valSymBShrFracSum_congr o₁ o₂ Γ_symB L₁ L₂ ℓ_p v
              (fun ℓ h => (ho ℓ (hl ℓ (SymVal.containsLoan_of_containsLoanShr h))).2)
              (fun σ e h hg => hsb_phys σ e (Or.inl (hs σ h)) hg)]
        · apply List.map_congr_left; rintro ⟨u, v⟩ hu
          dsimp only
          have hl : ∀ ℓ, v.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := hmem_an_l u v hu
          have hs : ∀ σ, v.containsSymB σ = true → σ ∈ Ω.allSyms := fun σ h => hmem_an_s u v hu σ (call_containsSym_of_containsSymB h)
          rw [call_valShrFracSum_congr o₁ o₂ L₁ L₂ ℓ_p (F_anon u) v
              (fun ℓ h => (ho ℓ (hl ℓ (SymVal.containsLoan_of_containsLoanShr h))).2)
              (fun ℓ h => hL ℓ (hl ℓ (SymVal.containsLoan_of_containsBorrowShrRes h))),
            call_valSymBShrFracSum_congr o₁ o₂ Γ_symB L₁ L₂ ℓ_p v
              (fun ℓ h => (ho ℓ (hl ℓ (SymVal.containsLoan_of_containsLoanShr h))).2)
              (fun σ e h hg => hsb_phys σ e (Or.inl (hs σ h)) hg)]
      · apply List.map_congr_left; intro A hA
        have hc := call_absEntries_congr_LS (krate := krate) o₁ o₂ Γ_symB L₁ L₂ ℓ_p A.entries (F_abs A.id)
          (fun e he ℓ h => (ho ℓ (hmem_abs_l A hA e he ℓ (AbsProjEntry.containsLoan_of_containsLoanShr h))).2)
          (fun e he ℓ h => hL ℓ (hmem_abs_l A hA e he ℓ (AbsProjEntry.containsLoan_of_containsBorrowShrRes h)))
          (fun e he σ entry hs hg =>
            let hh := hsb σ entry (Or.inl (hmem_abs_s A hA e he σ (call_containsSym_of_ovsAbsEntryContainsSymB hs))) hg
            ⟨fun ℓ h1 => hL ℓ (hh.1 ℓ h1), fun ℓ h1 => hL ℓ (hh.2 ℓ h1)⟩)
          (fun e he σ entry hs hg => hsb_phys σ entry (Or.inl (hmem_abs_s A hA e he σ (call_absEntry_containsSym_of_containsSymB hs))) hg)
        rw [hc.1, hc.2.1, hc.2.2.1]
    · unfold complSymsShrFracSum; congr 1
      apply List.map_congr_left; intro σ hσ
      cases hg : Γ_symB.get? σ with
      | none => rfl
      | some entry =>
        have hh := hsb σ entry (Or.inr hσ) hg
        rw [(call_typedValShrFracSum_congr_or_zero krate L₁ L₂ ℓ_p [.erased] entry.fracMap entry.valSym entry.origTy).1
            (fun ℓ h => hL ℓ (hh.1 ℓ h)),
          (call_symBInnerFracSum_congr_or_zero krate L₁ L₂ [.erased] ℓ_p entry).1
            (fun ℓ h => hL ℓ (hh.2 ℓ h))]
  · unfold stateShrFracSumSym stateShrFracSumPhys
    congr 1
    · congr 1
      · congr 1
        · apply List.map_congr_left; rintro ⟨x, s⟩ hx
          cases s with | dead _ => rfl | live v =>
          dsimp only
          have hl : ∀ ℓ, v.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := hmem_loc_l x v hx
          have hs : ∀ σ, v.containsSymB σ = true → σ ∈ Ω.allSyms := fun σ h => hmem_loc_s x v hx σ (call_containsSym_of_containsSymB h)
          rw [call_valShrFracSum_congr (fun ℓ => o₁ (L₁ ℓ)) (fun ℓ => o₂ (L₂ ℓ)) id id ℓ_v (F_loc x) v
              (fun ℓ h => (ho ℓ (hl ℓ (SymVal.containsLoan_of_containsLoanShr h))).2) (fun _ _ => rfl),
            call_valSymBShrFracSum_congr (fun ℓ => o₁ (L₁ ℓ)) (fun ℓ => o₂ (L₂ ℓ)) Γ_symB id id ℓ_v v
              (fun ℓ h => (ho ℓ (hl ℓ (SymVal.containsLoan_of_containsLoanShr h))).2)
              (fun σ e h hg => hsb_sym σ e (Or.inl (hs σ h)) hg)]
        · apply List.map_congr_left; rintro ⟨u, v⟩ hu
          dsimp only
          have hl : ∀ ℓ, v.containsLoan ℓ = true → ℓ ∈ Ω.allLoans := hmem_an_l u v hu
          have hs : ∀ σ, v.containsSymB σ = true → σ ∈ Ω.allSyms := fun σ h => hmem_an_s u v hu σ (call_containsSym_of_containsSymB h)
          rw [call_valShrFracSum_congr (fun ℓ => o₁ (L₁ ℓ)) (fun ℓ => o₂ (L₂ ℓ)) id id ℓ_v (F_anon u) v
              (fun ℓ h => (ho ℓ (hl ℓ (SymVal.containsLoan_of_containsLoanShr h))).2) (fun _ _ => rfl),
            call_valSymBShrFracSum_congr (fun ℓ => o₁ (L₁ ℓ)) (fun ℓ => o₂ (L₂ ℓ)) Γ_symB id id ℓ_v v
              (fun ℓ h => (ho ℓ (hl ℓ (SymVal.containsLoan_of_containsLoanShr h))).2)
              (fun σ e h hg => hsb_sym σ e (Or.inl (hs σ h)) hg)]
      · apply List.map_congr_left; intro A hA
        have hc := call_absEntries_congr_LS (krate := krate) (fun ℓ => o₁ (L₁ ℓ)) (fun ℓ => o₂ (L₂ ℓ))
          Γ_symB id id ℓ_v A.entries (F_abs A.id)
          (fun e he ℓ h => (ho ℓ (hmem_abs_l A hA e he ℓ (AbsProjEntry.containsLoan_of_containsLoanShr h))).2)
          (fun _ _ _ _ => rfl)
          (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
          (fun e he σ entry hs hg => hsb_sym σ entry (Or.inl (hmem_abs_s A hA e he σ (call_absEntry_containsSym_of_containsSymB hs))) hg)
        rw [hc.1, hc.2.1, hc.2.2.1]
  · unfold stateResOnlyFracSum
    congr 1
    · congr 1
      · apply List.map_congr_left; rintro ⟨x, s⟩ hx
        cases s with | dead _ => rfl | live v =>
        exact call_valResFracSum_congr_L o₁ o₂ id id ℓ_v (F_loc x) v
          (fun ℓ h => (ho ℓ (hmem_loc_l x v hx ℓ (SymVal.containsLoan_of_containsLoanShr h))).1) (fun _ _ => rfl)
      · apply List.map_congr_left; rintro ⟨u, v⟩ hu
        exact call_valResFracSum_congr_L o₁ o₂ id id ℓ_v (F_anon u) v
          (fun ℓ h => (ho ℓ (hmem_an_l u v hu ℓ (SymVal.containsLoan_of_containsLoanShr h))).1) (fun _ _ => rfl)
    · apply List.map_congr_left; intro A hA
      exact (call_absEntries_congr_LS (krate := krate) o₁ o₂ Γ_symB id id ℓ_v A.entries (F_abs A.id)
        (fun e he ℓ h => (ho ℓ (hmem_abs_l A hA e he ℓ (AbsProjEntry.containsLoan_of_containsLoanShr h))).1)
        (fun _ _ _ _ => rfl)
        (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
        (fun e he σ entry hs hg =>
          let hh := hsb σ entry (Or.inl (hmem_abs_s A hA e he σ (call_absEntry_containsSym_of_containsSymB hs))) hg
          ⟨fun ℓ h1 => (ho ℓ (hh.1 ℓ (SymVal.containsLoan_of_containsLoanShr h1))).1, fun _ _ => rfl,
           fun ℓ h1 => (ho ℓ (hh.2 ℓ (SymBInnerSnap.containsLoan_of_containsLoanShr h1))).1, fun _ _ => rfl⟩)).2.2.2

theorem call_stateFracSums_zero_of_all_ne {krate : Crate}
    (o : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (Ω : SymState) (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (complSyms : List SymId) (ℓ_phys : LLBC.Loan)
    (hne : ∀ ℓ ∈ Ω.allLoans, L ℓ ≠ ℓ_phys)
    (hsb : ∀ σ entry, (σ ∈ Ω.allSyms ∨ σ ∈ complSyms) → Γ_symB.get? σ = some entry →
      (∀ ℓ, entry.valSym.containsLoan ℓ = true → ℓ ∈ Ω.allLoans) ∧
      (∀ ℓ, entry.inner.containsLoan ℓ = true → ℓ ∈ Ω.allLoans)) :
    stateShrFracSumPhys o krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms = 0 := by
  unfold stateShrFracSumPhys complSymsShrFracSum
  have h1 : (Ω.locals.toList.map fun (x, s) => match s with
      | .dead _ => (0 : Rat) | .live v => valShrFracSum o L (F_loc x) ℓ_phys v + valSymBShrFracSum o Γ_symB L ℓ_phys v).sum = 0 :=
    call_rat_sum_map_zero _ _ fun ⟨x, s⟩ hx => by
      cases s with | dead _ => rfl | live v =>
      have hl : ∀ ℓ, v.containsLoan ℓ = true → L ℓ ≠ ℓ_phys := fun ℓ h =>
        hne ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hx, h⟩))
      have hs : ∀ σ entry, v.containsSymB σ = true → Γ_symB.get? σ = some entry →
          (∀ ℓ, entry.valSym.containsLoan ℓ = true → L ℓ ≠ ℓ_phys) ∧
          (∀ ℓ, entry.inner.containsLoan ℓ = true → L ℓ ≠ ℓ_phys) := fun σ entry h hg =>
        let hh := hsb σ entry (Or.inl ((mem_allSyms_iff_containsSym Ω σ).mpr
          (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hx, call_containsSym_of_containsSymB h⟩))) hg
        ⟨fun ℓ h1 => hne ℓ (hh.1 ℓ h1), fun ℓ h1 => hne ℓ (hh.2 ℓ h1)⟩
      rw [call_valShrFracSum_zero_of_all_ne o L ℓ_phys (F_loc x) v hl,
          call_valSymBShrFracSum_zero_of_all_ne o Γ_symB L ℓ_phys v hs, Rat.add_zero]
  have h2 : (Ω.anons.toList.map fun (u, v) =>
      valShrFracSum o L (F_anon u) ℓ_phys v + valSymBShrFracSum o Γ_symB L ℓ_phys v).sum = 0 :=
    call_rat_sum_map_zero _ _ fun ⟨u, v⟩ hu => by
      have hl : ∀ ℓ, v.containsLoan ℓ = true → L ℓ ≠ ℓ_phys := fun ℓ h =>
        hne ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hu, h⟩)))
      have hs : ∀ σ entry, v.containsSymB σ = true → Γ_symB.get? σ = some entry →
          (∀ ℓ, entry.valSym.containsLoan ℓ = true → L ℓ ≠ ℓ_phys) ∧
          (∀ ℓ, entry.inner.containsLoan ℓ = true → L ℓ ≠ ℓ_phys) := fun σ entry h hg =>
        let hh := hsb σ entry (Or.inl ((mem_allSyms_iff_containsSym Ω σ).mpr
          (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hu, call_containsSym_of_containsSymB h⟩)))) hg
        ⟨fun ℓ h1 => hne ℓ (hh.1 ℓ h1), fun ℓ h1 => hne ℓ (hh.2 ℓ h1)⟩
      rw [call_valShrFracSum_zero_of_all_ne o L ℓ_phys (F_anon u) v hl,
          call_valSymBShrFracSum_zero_of_all_ne o Γ_symB L ℓ_phys v hs, Rat.add_zero]
  have h3 : (Ω.abs.map fun A =>
      absEntriesShrFracSum o L A.entries (F_abs A.id) ℓ_phys +
        absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys A.entries +
        absEntriesSymBShrFracSum o Γ_symB L A.entries (F_abs A.id) ℓ_phys).sum = 0 :=
    call_rat_sum_map_zero _ _ fun A hA => by
      have hz := call_absEntries_zero_of_all_ne (krate := krate) o Γ_symB L ℓ_phys A.entries (F_abs A.id)
        (fun e he ℓ h => hne ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, h⟩⟩)))))
        (fun e he σ entry hs hg =>
          let hh := hsb σ entry (Or.inl ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, call_containsSym_of_ovsAbsEntryContainsSymB hs⟩⟩)))) hg
          ⟨fun ℓ h1 => hne ℓ (hh.1 ℓ h1), fun ℓ h1 => hne ℓ (hh.2 ℓ h1)⟩)
        (fun e he σ entry hs hg =>
          let hh := hsb σ entry (Or.inl ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, call_absEntry_containsSym_of_containsSymB hs⟩⟩)))) hg
          ⟨fun ℓ h1 => hne ℓ (hh.1 ℓ h1), fun ℓ h1 => hne ℓ (hh.2 ℓ h1)⟩)
      rw [hz.1, hz.2.1, hz.2.2.1, Rat.add_zero, Rat.add_zero]
  have h4 : (complSyms.map fun σ => match Γ_symB.get? σ with
      | some e => typedValShrFracSum krate L [.erased] e.fracMap ℓ_phys e.valSym e.origTy +
          symBInnerFracSum krate L [.erased] ℓ_phys e
      | none => (0 : Rat)).sum = 0 :=
    call_rat_sum_map_zero _ _ fun σ hσ => by
      cases hg : Γ_symB.get? σ with
      | none => rfl
      | some entry =>
        have hh := hsb σ entry (Or.inr hσ) hg
        rw [(call_typedValShrFracSum_congr_or_zero krate L L ℓ_phys [.erased] entry.fracMap entry.valSym entry.origTy).2
            (fun ℓ h => hne ℓ (hh.1 ℓ h)),
          (call_symBInnerFracSum_congr_or_zero krate L L [.erased] ℓ_phys entry).2
            (fun ℓ h => hne ℓ (hh.2 ℓ h)), Rat.add_zero]
  rw [h1, h2, h3, h4, Rat.add_zero, Rat.add_zero, Rat.add_zero]

theorem call_callArgListShrFracSum_congr (o₁ o₂ : LLBC.Loan → Bool)
    (L₁ L₂ : LLBC.Loan → LLBC.Loan) (getF : Nat → BorShrFracMap) (ℓ_phys : LLBC.Loan) :
    ∀ (k : Nat) (vs : List SymVal),
      (∀ v ∈ vs, ∀ ℓ, v.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
      (∀ v ∈ vs, ∀ ℓ, v.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) →
      callArgListShrFracSum o₁ L₁ getF k vs ℓ_phys = callArgListShrFracSum o₂ L₂ getF k vs ℓ_phys
  | _, [], _, _ => rfl
  | k, v :: vs, ho, hL => by
    simp only [callArgListShrFracSum]
    rw [call_valShrFracSum_congr o₁ o₂ L₁ L₂ ℓ_phys (getF k) v (ho v (.head _)) (hL v (.head _)),
        call_callArgListShrFracSum_congr o₁ o₂ L₁ L₂ getF ℓ_phys (k + 1) vs
          (fun u hu => ho u (.tail _ hu)) (fun u hu => hL u (.tail _ hu))]

theorem call_stateShrAndRes_zero_of_not_allLoans {krate : Crate}
    (o : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (Ω : SymState) (As : List RegionAbs)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (complSyms : List SymId) (ℓ_v : LLBC.Loan)
    (hne_Ω : ℓ_v ∉ Ω.allLoans)
    (hsb : ∀ σ entry, (σ ∈ Ω.allSyms ∨ σ ∈ complSyms) → Γ_symB.get? σ = some entry →
      (∀ ℓ, entry.valSym.containsLoan ℓ = true → ℓ ∈ Ω.allLoans) ∧
      (∀ ℓ, entry.inner.containsLoan ℓ = true → ℓ ∈ Ω.allLoans))
    (hAs : ∀ A ∈ As, ∃ es_in es_out fs_in fs_out,
      A.entries = es_in ++ es_out ∧ F_abs A.id = fs_in ++ fs_out ∧ es_in.length = fs_in.length ∧
      (∀ e ∈ es_in, ∀ ℓ, e.containsLoan ℓ = true → ℓ ∈ Ω.allLoans) ∧
      (∀ e ∈ es_in, ∀ σ, ovsAbsEntryContainsSymB e σ = false ∧ e.containsSymB σ = false) ∧
      (∀ e ∈ es_out, (∃ ℓ ty, e = .loanMut ℓ ty) ∨ (∃ ℓ σ τ, e = .loanShr ℓ (.sym σ τ)))) :
    stateShrFracSumSym (fun ℓ => o (L ℓ)) krate (Ω.pushAbsList As) Γ_symB F_loc F_anon F_abs ℓ_v complSyms = 0 ∧
    stateResOnlyFracSum o (Ω.pushAbsList As) id F_loc F_anon F_abs ℓ_v = 0 := by
  have hne : ∀ ℓ ∈ Ω.allLoans, id ℓ ≠ ℓ_v := fun ℓ hm he => hne_Ω (he ▸ hm)
  have hΩ_sym0 := call_stateFracSums_zero_of_all_ne (krate := krate) (fun ℓ => o (L ℓ)) Γ_symB id Ω
    F_loc F_anon F_abs complSyms ℓ_v hne hsb
  have hΩ_res0 : stateResOnlyFracSum o Ω id F_loc F_anon F_abs ℓ_v = 0 := by
    unfold stateResOnlyFracSum
    have hr1 : (Ω.locals.toList.map fun p => match p.2 with
        | .dead _ => (0 : Rat) | .live v => valResFracSum o id (F_loc p.1) ℓ_v v).sum = 0 :=
      call_rat_sum_map_zero _ _ fun ⟨x, s⟩ hx => by
        cases s with | dead _ => rfl | live v =>
        exact call_valResFracSum_zero_of_all_ne o id ℓ_v (F_loc x) v fun ℓ h =>
          hne ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hx, h⟩))
    have hr2 : (Ω.anons.toList.map fun p => valResFracSum o id (F_anon p.1) ℓ_v p.2).sum = 0 :=
      call_rat_sum_map_zero _ _ fun ⟨u, v⟩ hu =>
        call_valResFracSum_zero_of_all_ne o id ℓ_v (F_anon u) v fun ℓ h =>
          hne ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hu, h⟩)))
    have hr3 : (Ω.abs.map fun A => absEntriesResFracSum o id A.entries (F_abs A.id) ℓ_v).sum = 0 :=
      call_rat_sum_map_zero _ _ fun A hA =>
        (call_absEntries_zero_of_all_ne (krate := krate) o Γ_symB id ℓ_v A.entries (F_abs A.id)
          (fun e he ℓ h => hne ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, h⟩⟩)))))
          (fun e he σ entry hs hg =>
            let hh := hsb σ entry (Or.inl ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, call_containsSym_of_ovsAbsEntryContainsSymB hs⟩⟩)))) hg
            ⟨fun ℓ h1 => hne ℓ (hh.1 ℓ h1), fun ℓ h1 => hne ℓ (hh.2 ℓ h1)⟩)
          (fun e he σ entry hs hg =>
            let hh := hsb σ entry (Or.inl ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, call_absEntry_containsSym_of_containsSymB hs⟩⟩)))) hg
            ⟨fun ℓ h1 => hne ℓ (hh.1 ℓ h1), fun ℓ h1 => hne ℓ (hh.2 ℓ h1)⟩)).2.2.2
    rw [hr1, hr2, hr3, Rat.add_zero, Rat.add_zero]
  have hAs_sym0 : (As.map fun A =>
      absEntriesShrFracSum (fun ℓ => o (L ℓ)) id A.entries (F_abs A.id) ℓ_v +
        absProjBorrowsShrFracSum krate Γ_symB id ℓ_v A.entries +
        absEntriesSymBShrFracSum (fun ℓ => o (L ℓ)) Γ_symB id A.entries (F_abs A.id) ℓ_v).sum = 0 :=
    call_rat_sum_map_zero _ _ fun A hA => by
      obtain ⟨es_in, es_out, fs_in, fs_out, hAe, hFe, hle, hl_in, hns_in, hout⟩ := hAs A hA
      have hap := call_absEntries_append (krate := krate) (fun ℓ => o (L ℓ)) Γ_symB id ℓ_v es_in es_out fs_in fs_out hle
      have hz_in := call_absEntries_zero_of_all_ne (krate := krate) (fun ℓ => o (L ℓ)) Γ_symB id ℓ_v es_in fs_in
        (fun e he ℓ h => hne ℓ (hl_in e he ℓ h))
        (fun e he σ _ hs _ => by have h0 := (hns_in e he σ).1; rw [h0] at hs; cases hs)
        (fun e he σ _ hs _ => by have h0 := (hns_in e he σ).2; rw [h0] at hs; cases hs)
      have hz_out := call_absEntries_zero_of_out (krate := krate) (fun ℓ => o (L ℓ)) Γ_symB id ℓ_v es_out fs_out hout
      rw [hAe, hFe, hap.1, hap.2.1, hap.2.2.1, hz_in.1, hz_in.2.1, hz_in.2.2.1,
        hz_out.1, hz_out.2.1, hz_out.2.2.1, Rat.add_zero, Rat.add_zero, Rat.add_zero]
  have hAs_res0 : (As.map fun A => absEntriesResFracSum o id A.entries (F_abs A.id) ℓ_v).sum = 0 :=
    call_rat_sum_map_zero _ _ fun A hA => by
      obtain ⟨es_in, es_out, fs_in, fs_out, hAe, hFe, hle, hl_in, hns_in, hout⟩ := hAs A hA
      have hap := call_absEntries_append (krate := krate) o Γ_symB id ℓ_v es_in es_out fs_in fs_out hle
      have hz_in := call_absEntries_zero_of_all_ne (krate := krate) o Γ_symB id ℓ_v es_in fs_in
        (fun e he ℓ h => hne ℓ (hl_in e he ℓ h))
        (fun e he σ _ hs _ => by have h0 := (hns_in e he σ).1; rw [h0] at hs; cases hs)
        (fun e he σ _ hs _ => by have h0 := (hns_in e he σ).2; rw [h0] at hs; cases hs)
      have hz_out := call_absEntries_zero_of_out (krate := krate) o Γ_symB id ℓ_v es_out fs_out hout
      rw [hAe, hFe, hap.2.2.2, hz_in.2.2.2, hz_out.2.2.2, Rat.add_zero]
  refine ⟨?_, ?_⟩
  · unfold stateShrFracSumSym stateShrFracSumPhys
    simp only [SymState.pushAbsList, List.map_append, List.sum_append]
    unfold stateShrFracSumPhys at hΩ_sym0
    have hEq1 : (((Ω.locals.toList.map fun p => match p.2 with
        | .dead _ => (0 : Rat) | .live v => valShrFracSum (fun ℓ => o (L ℓ)) id (F_loc p.1) ℓ_v v + valSymBShrFracSum (fun ℓ => o (L ℓ)) Γ_symB id ℓ_v v).sum +
        (Ω.anons.toList.map fun p => valShrFracSum (fun ℓ => o (L ℓ)) id (F_anon p.1) ℓ_v p.2 + valSymBShrFracSum (fun ℓ => o (L ℓ)) Γ_symB id ℓ_v p.2).sum) +
        ((Ω.abs.map fun A => absEntriesShrFracSum (fun ℓ => o (L ℓ)) id A.entries (F_abs A.id) ℓ_v +
          absProjBorrowsShrFracSum krate Γ_symB id ℓ_v A.entries + absEntriesSymBShrFracSum (fun ℓ => o (L ℓ)) Γ_symB id A.entries (F_abs A.id) ℓ_v).sum +
          (As.map fun A => absEntriesShrFracSum (fun ℓ => o (L ℓ)) id A.entries (F_abs A.id) ℓ_v +
          absProjBorrowsShrFracSum krate Γ_symB id ℓ_v A.entries + absEntriesSymBShrFracSum (fun ℓ => o (L ℓ)) Γ_symB id A.entries (F_abs A.id) ℓ_v).sum) +
        complSymsShrFracSum krate Γ_symB id ℓ_v complSyms) =
      (((Ω.locals.toList.map fun p => match p.2 with
        | .dead _ => (0 : Rat) | .live v => valShrFracSum (fun ℓ => o (L ℓ)) id (F_loc p.1) ℓ_v v + valSymBShrFracSum (fun ℓ => o (L ℓ)) Γ_symB id ℓ_v v).sum +
        (Ω.anons.toList.map fun p => valShrFracSum (fun ℓ => o (L ℓ)) id (F_anon p.1) ℓ_v p.2 + valSymBShrFracSum (fun ℓ => o (L ℓ)) Γ_symB id ℓ_v p.2).sum) +
        (Ω.abs.map fun A => absEntriesShrFracSum (fun ℓ => o (L ℓ)) id A.entries (F_abs A.id) ℓ_v +
          absProjBorrowsShrFracSum krate Γ_symB id ℓ_v A.entries + absEntriesSymBShrFracSum (fun ℓ => o (L ℓ)) Γ_symB id A.entries (F_abs A.id) ℓ_v).sum +
        complSymsShrFracSum krate Γ_symB id ℓ_v complSyms) +
        (As.map fun A => absEntriesShrFracSum (fun ℓ => o (L ℓ)) id A.entries (F_abs A.id) ℓ_v +
          absProjBorrowsShrFracSum krate Γ_symB id ℓ_v A.entries + absEntriesSymBShrFracSum (fun ℓ => o (L ℓ)) Γ_symB id A.entries (F_abs A.id) ℓ_v).sum := by
      grind
    rw [hEq1, hΩ_sym0, hAs_sym0, Rat.add_zero]
  · unfold stateResOnlyFracSum
    simp only [SymState.pushAbsList, List.map_append, List.sum_append]
    unfold stateResOnlyFracSum at hΩ_res0
    have hEq2 : ((Ω.locals.toList.map fun p => match p.2 with
        | .dead _ => (0 : Rat) | .live v => valResFracSum o id (F_loc p.1) ℓ_v v).sum +
        (Ω.anons.toList.map fun p => valResFracSum o id (F_anon p.1) ℓ_v p.2).sum +
        ((Ω.abs.map fun A => absEntriesResFracSum o id A.entries (F_abs A.id) ℓ_v).sum +
         (As.map fun A => absEntriesResFracSum o id A.entries (F_abs A.id) ℓ_v).sum)) =
      ((Ω.locals.toList.map fun p => match p.2 with
        | .dead _ => (0 : Rat) | .live v => valResFracSum o id (F_loc p.1) ℓ_v v).sum +
        (Ω.anons.toList.map fun p => valResFracSum o id (F_anon p.1) ℓ_v p.2).sum +
        (Ω.abs.map fun A => absEntriesResFracSum o id A.entries (F_abs A.id) ℓ_v).sum) +
        (As.map fun A => absEntriesResFracSum o id A.entries (F_abs A.id) ℓ_v).sum := by
      grind
    rw [hEq2, hΩ_res0, hAs_res0, Rat.add_zero]

mutual
  theorem call_callArgToAbs_regs_in_allRegions {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry},
        τ.isFlatArgTy = true →
        CallArgToAbs krate opaqueAdts Ω_in τ v A P →
        ∀ ρ, A ρ ≠ [] → ρ ∈ τ.allRegions ∧ ρ ≠ .erased
    | _, _, _, _, _, .plain _ _ _, _, h => False.elim (h rfl)
    | _, _, _, _, _, .sharedStatic _ _, _, h => False.elim (h rfl)
    | .ref ρ₀ τ₀ .Shared, _, _, _, _, .shared hne _ _, ρ, h => by
      have hr : ρ = ρ₀ := by by_cases heq : ρ = ρ₀; exact heq; exfalso; apply h; simp [beq_false_of_ne heq]
      subst hr; exact ⟨by rw [SymTy.allRegions.eq_def]; exact .head _, hne⟩
    | .ref ρ₀ τ₀ .Mut, _, _, _, _, .«mut» hne _ _ _, ρ, h => by
      have hr : ρ = ρ₀ := by by_cases heq : ρ = ρ₀; exact heq; exfalso; apply h; simp [beq_false_of_ne heq]
      subst hr; exact ⟨by rw [SymTy.allRegions.eq_def]; exact .head _, hne⟩
    | _, _, _, _, hfl, .box _ hi, ρ, h => by
      have ih := call_callArgToAbs_regs_in_allRegions (SymTy.isFlatArgTy_box hfl) hi ρ h
      exact ⟨by rw [SymTy.allRegions.eq_def]; exact ih.1, ih.2⟩
    | _, _, _, _, hfl, .pattern _ hi, ρ, h => by
      have ih := call_callArgToAbs_regs_in_allRegions (SymTy.isFlatArgTy_pattern hfl) hi ρ h
      exact ⟨by rw [SymTy.allRegions.eq_def]; exact ih.1, ih.2⟩
    | _, _, _, _, hfl, .tuple hl, ρ, h => by
      have ih := call_callArgsToAbs_regs_in_allRegions (SymTy.isFlatArgTy_tuple hfl) hl ρ h
      refine ⟨?_, ih.2⟩
      rw [SymTy.allRegions.eq_def]; dsimp only
      obtain ⟨t, ht, hrt⟩ := List.mem_flatMap.mp ih.1
      exact List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, hrt⟩
    | _, _, _, _, hfl, .sharedUnfold _ hbor _ _ _ _ _ _, _, _ => by
      rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
    | _, _, _, _, hfl, .refMutNestedSym _ hbor _ _ _ _ _, _, _ => by
      rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
    | _, _, _, _, hfl, .symProj hbor _ hhead _ _, _, _ => by
      cases ‹SymTy› <;> simp_all [SymTy.isSymProjHeadDag, SymTy.isFlatArgTy]
  termination_by τ _ _ _ _ => (sizeOf τ, 0)

  theorem call_callArgsToAbs_regs_in_allRegions {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry},
        (∀ t ∈ τs, t.isFlatArgTy = true) →
        CallArgsToAbs krate opaqueAdts Ω_in τs vs A P →
        ∀ ρ, A ρ ≠ [] → ρ ∈ τs.flatMap SymTy.allRegions ∧ ρ ≠ .erased
    | _, _, _, _, _, .nil, _, h => False.elim (h rfl)
    | _, _, _, _, hfl, .cons (Ah := Ah) (At := At) hhd htl, ρ, h => by
      by_cases h1 : Ah ρ = []
      · have h2 : At ρ ≠ [] := fun hb => h (by simp [h1, hb])
        have ih := call_callArgsToAbs_regs_in_allRegions (fun t ht => hfl t (.tail _ ht)) htl ρ h2
        exact ⟨List.mem_append_right _ ih.1, ih.2⟩
      · have ih := call_callArgToAbs_regs_in_allRegions (hfl _ (.head _)) hhd ρ h1
        exact ⟨List.mem_append_left _ ih.1, ih.2⟩
  termination_by τs _ _ _ _ => (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; try omega
end

mutual
  theorem call_projOutputDag_regs_in_allRegions {Ω : SymState} {env : HiTypeEnv T GF Eff pc}
      (hook : ProjRetCompoundHook T GF env Ω) :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
        hook.allowed τ →
        ProjOutputDag Ω τ v A P S →
        ∀ ρ, A ρ ≠ [] → ρ ∈ τ.allRegions ∧ ρ ≠ .erased
    | _, _, _, _, _, _, .symbolic _ _, _, h => False.elim (h rfl)
    | _, _, _, _, _, _, .sharedStatic _ _, _, h => False.elim (h rfl)
    | .ref ρ₀ τ₀ .Shared, _, _, _, _, _, .shared hne _ _ _, ρ, h => by
      have hr : ρ = ρ₀ := by by_cases heq : ρ = ρ₀; exact heq; exfalso; apply h; simp [beq_false_of_ne heq]
      subst hr; exact ⟨by rw [SymTy.allRegions.eq_def]; exact .head _, hne⟩
    | .ref ρ₀ τ₀ .Mut, _, _, _, _, _, .«mut» hne _ _ _, ρ, h => by
      have hr : ρ = ρ₀ := by by_cases heq : ρ = ρ₀; exact heq; exfalso; apply h; simp [beq_false_of_ne heq]
      subst hr; exact ⟨by rw [SymTy.allRegions.eq_def]; exact .head _, hne⟩
    | _, _, _, _, _, ha, .box _ hi, ρ, h => by
      have ih := call_projOutputDag_regs_in_allRegions hook (hook.allowed_box ha) hi ρ h
      exact ⟨by rw [SymTy.allRegions.eq_def]; exact ih.1, ih.2⟩
    | _, _, _, _, _, ha, .pattern _ hi, ρ, h => by
      have ih := call_projOutputDag_regs_in_allRegions hook (hook.allowed_pattern ha) hi ρ h
      exact ⟨by rw [SymTy.allRegions.eq_def]; exact ih.1, ih.2⟩
    | _, _, _, _, _, ha, .tuple hl, ρ, h => by
      have ih := call_projOutputDagList_regs_in_allRegions hook (hook.allowed_tuple ha) hl ρ h
      refine ⟨?_, ih.2⟩
      rw [SymTy.allRegions.eq_def]; dsimp only
      obtain ⟨t, ht, hrt⟩ := List.mem_flatMap.mp ih.1
      exact List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, hrt⟩
    | _, _, _, _, _, ha, .sharedUnfold hne hbor _ _ _ _, _, _ => False.elim (hook.onSharedUnfold hne hbor ha)
    | _, _, _, _, _, ha, .refMutNested hne hbor _ _ _ _ _ _, _, _ => False.elim (hook.onRefMutNested hne hbor ha)
    | _, _, _, _, _, ha, .symProj hbor hflat hhead _ _, _, _ => False.elim (hook.onSymProj hbor hflat hhead ha)
  termination_by τ _ _ _ _ _ _ => (sizeOf τ, 0)

  theorem call_projOutputDagList_regs_in_allRegions {Ω : SymState} {env : HiTypeEnv T GF Eff pc}
      (hook : ProjRetCompoundHook T GF env Ω) :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
        (∀ t ∈ τs, hook.allowed t) →
        ProjOutputDagList Ω τs vs A P S →
        ∀ ρ, A ρ ≠ [] → ρ ∈ τs.flatMap SymTy.allRegions ∧ ρ ≠ .erased
    | _, _, _, _, _, _, .nil, _, h => False.elim (h rfl)
    | _, _, _, _, _, ha, .cons (A_head := A_head) (A_tail := A_tail) hhd htl _ _, ρ, h => by
      by_cases h1 : A_head ρ = []
      · have h2 : A_tail ρ ≠ [] := fun hb => h (by simp [h1, hb])
        have ih := call_projOutputDagList_regs_in_allRegions hook (fun t ht => ha t (.tail _ ht)) htl ρ h2
        exact ⟨List.mem_append_right _ ih.1, ih.2⟩
      · have ih := call_projOutputDag_regs_in_allRegions hook (ha _ (.head _)) hhd ρ h1
        exact ⟨List.mem_append_left _ ih.1, ih.2⟩
  termination_by τs _ _ _ _ _ _ => (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; try omega
end

theorem call_erasedShrBorrowLoans_in_allLoans {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω_args : SymState} {τs : List SymTy} {argVals : List SymVal}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω_args argVals)
    (hnoLoans : ∀ v ∈ argVals, v.hasLoans = false)
    {ℓ : LLBC.Loan} (hℓ : ℓ ∈ erasedShrBorrowLoansList τs argVals) :
    ℓ ∈ Ω_args.allLoans := by
  have hleaf : ∀ (τ : SymTy) (v : SymVal), ℓ ∈ erasedShrBorrowLoans τ v → symValContainsBorrowShrLeaf ℓ v := by
    intro τ; induction τ using SymTy.ind generalizing v with
    | ref ρ inner k =>
      cases k with
      | Mut => intro v h; simp [erasedShrBorrowLoans] at h
      | Shared =>
        cases ρ <;> cases v <;> simp [erasedShrBorrowLoans]
        intro h; subst h; exact .borrowShr
    | box base ih =>
      intro v h; cases v <;> simp [erasedShrBorrowLoans] at h
      exact .box (ih _ h)
    | pattern base _ ih =>
      intro v h; simp only [erasedShrBorrowLoans] at h; exact ih _ h
    | tuple ts ih =>
      intro v h; cases v <;> simp only [erasedShrBorrowLoans] at h
      rw [List.mem_flatMap] at h; rcases h with ⟨⟨t', v'⟩, hp, hm⟩
      have hzp := List.of_mem_zip hp
      exact .tuple hzp.2 (ih t' hzp.1 _ hm)
    | _ => intro v h; simp [erasedShrBorrowLoans] at h
  dsimp only [erasedShrBorrowLoansList] at hℓ
  rw [List.mem_flatMap] at hℓ; rcases hℓ with ⟨⟨t, v⟩, hp, hm⟩
  have hsb := call_symValContainsBorrowShrLeaf_to_contains (hleaf t v hm)
  have hv := (List.of_mem_zip hp).2
  let Ω_p := pushPendingAnons Ω_args argVals
  obtain ⟨xs_a, hxs_perm, hxs_map⟩ := pushPendingAnons_anons_perm argVals Ω_args
  have hbor_res : Ω_p.containsBorrowShrRes ℓ := by
    have hv_map : v ∈ xs_a.map Prod.snd := hxs_map.symm.subset hv
    obtain ⟨⟨u₀, _⟩, hm_u₀, rfl⟩ := List.mem_map.mp hv_map
    exact Or.inr (Or.inl ⟨u₀, v, (Ω_p.getAnon?_eq_some_iff_mem_toList u₀ _).mpr
      (hxs_perm.symm.subset (List.mem_append_left _ hm_u₀)), hsb.2⟩)
  rcases hwf.countingWF.shrBacked.backed ℓ hbor_res with
    (⟨x, w, hx, hcw⟩ | ⟨u, w, hu, hcw⟩ | hst | ⟨A, hA, hcA⟩) | hl_ext
  · exact (mem_allLoans_iff_containsLoan Ω_args ℓ).mpr (Or.inl ⟨x, w, by simpa [Ω_p, pushPendingAnons_locals] using hx,
      SymVal.containsLoan_of_containsLoanShr hcw⟩)
  · have hm_an : (u, w) ∈ Ω_p.anons.toList := (Ω_p.getAnon?_eq_some_iff_mem_toList u w).mp hu
    rcases hxs_perm.mem_iff.mp hm_an with h_new | h_old
    · have hfl := hnoLoans w (hxs_map.mem_iff.mp (List.mem_map_of_mem h_new))
      have hf_ls : w.containsLoanShr ℓ = false := by
        suffices haux : ∀ (v_w : SymVal), v_w.hasLoans = false → v_w.containsLoanShr ℓ = false from haux w hfl
        intro v_w hfl'; induction v_w using SymVal.ind with
        | loanShr _ _ => simp [SymVal.hasLoans] at hfl'
        | box _ ih | borrowMut _ _ ih => simp [SymVal.hasLoans] at hfl'; simpa [SymVal.containsLoanShr] using ih hfl'
        | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
          rw [SymVal.hasLoans, List.any_eq_false] at hfl'; rw [SymVal.containsLoanShr, List.any_eq_false]
          rintro ⟨f, hf⟩ _; have hb : f.hasLoans = false := Bool.eq_false_iff.mpr fun ht => hfl' ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
          simp [ih f hf hb]
        | _ => simp [SymVal.containsLoanShr]
      rw [hf_ls] at hcw; cases hcw
    · exact (mem_allLoans_iff_containsLoan Ω_args ℓ).mpr (Or.inr (Or.inl ⟨u, w,
        (Ω_args.getAnon?_eq_some_iff_mem_toList u w).mpr h_old, SymVal.containsLoan_of_containsLoanShr hcw⟩))
  · exact (mem_allLoans_iff_containsLoan Ω_args ℓ).mpr (Or.inr (Or.inr (Or.inl (by
      simpa [Ω_p, SymState.getStaticLoan?, pushPendingAnons_staticLoans] using hst))))
  · obtain ⟨e, he_a, hce⟩ := List.any_eq_true.mp hcA
    exact (mem_allLoans_iff_containsLoan Ω_args ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, by simpa [Ω_p, pushPendingAnons_abs] using hA,
      List.any_eq_true.mpr ⟨e, he_a, by
        cases e <;> simp only [AbsProjEntry.containsLoanShr, AbsProjEntry.containsLoan] at hce ⊢ <;>
          first | exact hce | exact SymVal.containsLoan_of_containsLoanShr hce⟩⟩)))
  · obtain ⟨A, hA, _, hbm⟩ := hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ hl_ext
    exact (mem_allLoans_iff_containsLoan Ω_args ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, by simpa [Ω_p, pushPendingAnons_abs] using hA,
      List.any_eq_true.mpr (by
        obtain ⟨e, he_a, hce⟩ := List.any_eq_true.mp hbm; refine ⟨e, he_a, ?_⟩
        cases e <;> simp only [AbsProjEntry.containsBorrowShrRes, AbsProjEntry.containsLoan] at hce ⊢ <;>
          first | exact hce | exact SymVal.containsLoan_of_containsBorrowShrRes hce)⟩)))

theorem call_callArgsToAbs_flat_entries
    {krate : Crate} {opaqueAdts : List TypeDeclId} {Ω_in : SymState} :
    ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry},
      τ.isFlatArgTy = true → CallArgToAbs krate opaqueAdts Ω_in τ v A P →
      ∀ ρ e, e ∈ A ρ → (∃ ℓ ty, e = .borrowShr ℓ ty) ∨ (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty))
  | _, _, _, _, _, .plain _ _ _, _, _, h => by cases h
  | _, _, _, _, _, .sharedStatic _ _, _, _, h => by cases h
  | _, _, _, _, _, .shared _ _ _, _, _, h => by
    dsimp only at h; split at h <;> simp at h; subst h; left; exact ⟨_, _, rfl⟩
  | _, _, _, _, _, .«mut» _ _ _ _, _, _, h => by
    dsimp only at h; split at h <;> simp at h; subst h; right; exact ⟨_, _, rfl⟩
  | _, _, _, _, hfl, .box _ hi, ρ, e, h => call_callArgsToAbs_flat_entries (SymTy.isFlatArgTy_box hfl) hi ρ e h
  | _, _, _, _, hfl, .pattern _ hi, ρ, e, h => call_callArgsToAbs_flat_entries (SymTy.isFlatArgTy_pattern hfl) hi ρ e h
  | _, _, _, _, hfl, .tuple hl, ρ, e, h =>
    have hat := SymTy.isFlatArgTy_tuple hfl
    by clear hfl; induction hl with
      | nil => cases h
      | cons hhd _ ih =>
        rcases List.mem_append.mp h with h1 | h2
        · exact call_callArgsToAbs_flat_entries (hat _ (.head _)) hhd ρ e h1
        · exact ih (fun t ht => hat t (.tail _ ht)) h2
  | _, _, _, _, hfl, .sharedUnfold _ hbor _ _ _ _ _ _, _, _, _ => by
    rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
  | _, _, _, _, hfl, .refMutNestedSym _ hbor _ _ _ _ _, _, _, _ => by
    rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
  | _, _, _, _, hfl, .symProj hbor _ hhead _ _, _, _, _ => by
    cases ‹SymTy› <;> simp_all [SymTy.isSymProjHeadDag, SymTy.isFlatArgTy]

theorem call_callArgsToAbsList_flat_entries
    {krate : Crate} {opaqueAdts : List TypeDeclId} {Ω_in : SymState} :
    ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry},
      (∀ t ∈ τs, t.isFlatArgTy = true) → CallArgsToAbs krate opaqueAdts Ω_in τs vs A P →
      ∀ ρ e, e ∈ A ρ → (∃ ℓ ty, e = .borrowShr ℓ ty) ∨ (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty))
  | _, _, _, _, _, .nil, _, _, h => by cases h
  | _, _, _, _, hfl, .cons hhd htl, ρ, e, h =>
    (List.mem_append.mp h).elim
      (call_callArgsToAbs_flat_entries (hfl _ (.head _)) hhd ρ e)
      (call_callArgsToAbsList_flat_entries (fun t ht => hfl t (.tail _ ht)) htl ρ e)

theorem call_wireSlotBag_congr_loan_slotRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) {slotRes₁ slotRes₂ : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    (ks : List (BackSlotKey × SymTy)) (m : SlotValMap ctx)
    (hL : ∀ p ∈ ks, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ)
    (hSR : ∀ p ∈ ks, ∀ ℓ, p.1 = .loan ℓ → slotRes₁ (.loan ℓ) = slotRes₂ (.loan ℓ)) :
    WireSlotBag env ctx bridge L₁ γt slotRes₁ U ks m ⊢@{IProp GF}
      WireSlotBag env ctx bridge L₂ γt slotRes₂ U ks m := by
  induction ks with
  | nil => exact .rfl
  | cons p ks ih =>
    refine (WireSlotBag_cons env ctx bridge L₁ γt slotRes₁ p ks m).1.trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L₂ γt slotRes₂ p ks m).2
    refine BI.sep_mono ?_ (ih (fun q hq => hL q (.tail _ hq)) (fun q hq => hSR q (.tail _ hq)))
    cases hk : p.1 with
    | loan ℓ =>
      have heq_pay : ∀ a_l1 : ctx.carrier p.2,
          LoanMutSlotPayload env ctx bridge L₁ γt slotRes₁ U (.loan ℓ) p.2 a_l1 =
          LoanMutSlotPayload env ctx bridge L₂ γt slotRes₂ U (.loan ℓ) p.2 a_l1 := fun a_l1 => by
        dsimp only [LoanMutSlotPayload]
        split
        · simp only [hL p (.head _) ℓ hk]
        · rw [hL p (.head _) ℓ hk, hSR p (.head _) ℓ hk]
      unfold SlotResEntry; simp only [hk, heq_pay]; exact .rfl
    | _ =>
      have heq_pay : ∀ a_l1 : ctx.carrier p.2,
          LoanMutSlotPayload env ctx bridge L₁ γt slotRes₁ U p.1 p.2 a_l1 =
          LoanMutSlotPayload env ctx bridge L₂ γt slotRes₂ U p.1 p.2 a_l1 := fun a_l1 => by
        cases hk <;> rfl
      unfold SlotResEntry; simp only [heq_pay]; exact .rfl

theorem call_dagAppendDedupLoanShr_eq_append (xs ys : List AbsProjEntry)
    (hno : ∀ ℓ sn, .loanShr ℓ sn ∉ xs) :
    dagAppendDedupLoanShr xs ys = xs ++ ys := by
  dsimp only [dagAppendDedupLoanShr]
  congr 1; rw [List.filter_eq_self]; intro e _
  cases e with
  | loanShr ℓ sn =>
    simp only [Bool.not_eq_true', Bool.decide_eq_false]
    exact hno ℓ sn
  | _ => rfl

theorem call_findSome_loanShr_unique :
    ∀ {xs : List AbsProjEntry} {ℓ : LLBC.Loan} {sn : SymVal},
      (xs.flatMap shrLoansInAbsEntry).Nodup → .loanShr ℓ sn ∈ xs →
      xs.findSome? (fun | .loanShr ℓ' s => if ℓ' == ℓ then some s else none | _ => none) = some sn
  | [], _, _, _, hm => by cases hm
  | e :: xs, ℓ, sn, hnd, hm => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hm with rfl | htl
    · simp [List.findSome?_cons]
    · have hc := call_findSome_loanShr_unique hnd.2.1 htl
      cases e with
      | loanShr ℓ' s' =>
        have hm_tl : ℓ ∈ xs.flatMap shrLoansInAbsEntry :=
          List.mem_flatMap.mpr ⟨.loanShr ℓ sn, htl, by simp [shrLoansInAbsEntry]⟩
        have hne : ℓ' ≠ ℓ := fun heq => hnd.2.2 ℓ' (by simp [shrLoansInAbsEntry]) ℓ hm_tl heq
        simp [List.findSome?_cons, beq_false_of_ne hne, hc]
      | _ => simpa [List.findSome?_cons] using hc

private theorem call_hasBorrows_of_containsBorrowShrRes {ℓ : LLBC.Loan}
    (w : SymVal) (hr : w.containsBorrowShrRes ℓ = true) : w.hasBorrows = true := by
  induction w using SymVal.ind with
  | borrowShr | borrowRes => simp [SymVal.hasBorrows]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [SymVal.containsBorrowShrRes] at hr; simp [SymVal.hasBorrows, ih hr]
  | tuple _ ih | variant _ _ _ _ ih | array _ _ ih | slice _ _ ih =>
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists] at hr
    simp only [SymVal.hasBorrows, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    rcases hr with ⟨f, hf, hcf⟩; exact ⟨f, hf, ih f hf hcf⟩
  | _ => simp [SymVal.containsBorrowShrRes] at hr

mutual
  theorem call_callArgToAbs_symValContainsBorrowShrLeaf {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {ℓ : LLBC.Loan},
        τ.isFlatArgTy = true → CallArgToAbs krate opaqueAdts Ω_in τ v A P →
        symValContainsBorrowShrLeaf ℓ v →
        ℓ ∈ erasedShrBorrowLoans τ v ∨ ∃ ρ ty, .borrowShr ℓ ty ∈ A ρ
    | _, _, _, _, _, _, .plain _ hnoLB _, hl => by
      have hbr := call_hasBorrows_of_containsBorrowShrRes _ (call_symValContainsBorrowShrLeaf_to_contains hl).2
      rw [(call_hasNoLoansOrBorrows_split hnoLB).2] at hbr; cases hbr
    | _, _, _, _, _, _, .sharedStatic _ _, .borrowShr => Or.inl (by simp [erasedShrBorrowLoans])
    | .ref ρ τ₀ .Shared, _, _, _, ℓ, _, .shared _ _ _, .borrowShr =>
      Or.inr ⟨ρ, τ₀, by simp⟩
    | _, _, _, _, _, _, .«mut» _ _ hclean _, .borrowMut h => by
      have hbr := call_hasBorrows_of_containsBorrowShrRes _ (call_symValContainsBorrowShrLeaf_to_contains h).2
      rw [hclean.2] at hbr; cases hbr
    | _, _, _, _, _, hfl, .box _ hi, .box hl =>
      (call_callArgToAbs_symValContainsBorrowShrLeaf (SymTy.isFlatArgTy_box hfl) hi hl).imp
        (fun h => by simpa [erasedShrBorrowLoans] using h) id
    | _, _, _, _, _, hfl, .pattern _ hi, hl =>
      (call_callArgToAbs_symValContainsBorrowShrLeaf (SymTy.isFlatArgTy_pattern hfl) hi hl).imp
        (fun h => by simpa [erasedShrBorrowLoans] using h) id
    | _, _, _, _, _, hfl, .tuple hl_abs, .tuple hv hs =>
      call_callArgsToAbs_symValContainsBorrowShrLeaf (SymTy.isFlatArgTy_tuple hfl) hl_abs hv hs
    | _, _, _, _, _, hfl, .sharedUnfold _ hbor _ _ _ _ _ _, _ => by
      rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
    | _, _, _, _, _, hfl, .refMutNestedSym _ hbor _ _ _ _ _, _ => by
      rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
    | _, _, _, _, _, hfl, .symProj hbor _ hhead _ _, _ => by
      cases ‹SymTy› <;> simp_all [SymTy.isSymProjHeadDag, SymTy.isFlatArgTy]
  termination_by τ _ _ _ _ _ => (sizeOf τ, 0)

  theorem call_callArgsToAbs_symValContainsBorrowShrLeaf {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry} {ℓ : LLBC.Loan} {v₀ : SymVal},
        (∀ t ∈ τs, t.isFlatArgTy = true) → CallArgsToAbs krate opaqueAdts Ω_in τs vs A P →
        v₀ ∈ vs → symValContainsBorrowShrLeaf ℓ v₀ →
        ℓ ∈ erasedShrBorrowLoansList τs vs ∨ ∃ ρ ty, .borrowShr ℓ ty ∈ A ρ
    | _, _, _, _, _, _, _, .nil, hm => by cases hm
    | _, _, _, _, _, _, hfl, .cons hhd htl, hm, hleaf => by
      rcases List.mem_cons.mp hm with rfl | hm_tl
      · exact (call_callArgToAbs_symValContainsBorrowShrLeaf (hfl _ (.head _)) hhd hleaf).imp
          (fun h => by simp [erasedShrBorrowLoansList, h]) (fun ⟨ρ, ty, h⟩ => ⟨ρ, ty, by simp [h]⟩)
      · exact (call_callArgsToAbs_symValContainsBorrowShrLeaf (fun t ht => hfl t (.tail _ ht)) htl hm_tl hleaf).imp
          (fun h => by simp [erasedShrBorrowLoansList, h]) (fun ⟨ρ, ty, h⟩ => ⟨ρ, ty, by simp [h]⟩)
  termination_by τs _ _ _ _ _ _ => (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; try omega
end

theorem call_interpAbsEntriesF_congr_LS
    (env : HiTypeEnv T GF Eff pc) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc} (Γ_symB : SymBValEnv)
    {S₁ S₂ : ShrLoanPin T GF Eff pc} (γt : LLBCThreadId)
    (es : List AbsProjEntry) (fs : List AbsEntryFrac)
    (hflat : ∀ e ∈ es, (∃ ℓ ty, e = .borrowShr ℓ ty) ∨ (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty)))
    (hLS : ∀ e ∈ es, ∀ ℓ, e.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ ∧ S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) :
    InterpAbsEntriesF env L₁ Γ₁ Γ_symB S₁ γt es fs ⊢@{IProp GF}
      InterpAbsEntriesF env L₂ Γ₂ Γ_symB S₂ γt es fs := by
  have hns : ∀ e ∈ es, ∀ σ, ovsAbsEntryContainsSymB e σ = false := fun e he σ => by
    rcases hflat e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  refine (InterpAbsEntriesF_congr_ctx env γt fs
    (fun e he ℓ h => (hLS e he ℓ h).1)
    (fun e he σ h => by
      exfalso; rcases hflat e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [AbsProjEntry.containsSym] at h)
    (fun e he σ h => by rw [hns e he σ] at h; cases h)
    (fun e he σ _ h => by rw [hns e he σ] at h; cases h)
    (fun e he σ _ _ _ h => by rw [hns e he σ] at h; cases h)
    (fun e he ℓ hlr => by
      rcases hflat e he with ⟨ℓ', ty, rfl⟩ | ⟨ℓ', ty, rfl⟩
      · have hcl : (AbsProjEntry.borrowShr ℓ' ty).containsLoan ℓ = true := by
          rcases hlr with h1 | h2
          · simp [AbsProjEntry.containsLoanShr] at h1
          · simpa [AbsProjEntry.containsBorrowShrRes, AbsProjEntry.containsLoan] using h2
        exact (hLS (.borrowShr ℓ' ty) he ℓ hcl).2
      · rcases hlr with h1 | h2 <;>
          simp [AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes,
            SymVal.containsLoanShr, SymVal.containsBorrowShrRes] at h1 h2)).1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem rat_add5_reassoc (a b c d e : Rat) : ((a + b) + (c + d)) + e = ((a + b) + c + e) + d := by
  grind

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem rat_add4_reassoc (a b c d : Rat) : a + b + (c + d) = (a + b + c) + d := by
  grind

/-! ### Non-Static Root-Loan Preservation across `EvalOperands` -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_symVal_containsLoanMut_false_of_hasLoans_false {ℓ : LLBC.Loan} :
    ∀ {v : SymVal}, v.hasLoans = false → v.containsLoanMut ℓ = false
  | .loanMut _ _, h => by simp [SymVal.hasLoans] at h
  | .box _ , h | .borrowMut _ _, h | .loanShr _ _, h => by
    simp only [SymVal.hasLoans] at h
    try (simpa [SymVal.containsLoanMut] using call_symVal_containsLoanMut_false_of_hasLoans_false h)
  | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
    rw [SymVal.hasLoans, List.any_eq_false] at h
    rw [SymVal.containsLoanMut, List.any_eq_false]
    rintro ⟨f, hf⟩ _; exact call_symVal_containsLoanMut_false_of_hasLoans_false
      (Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) ht)
  | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _ | .bot _, _
  | .borrowShr _ _, _ | .borrowRes _ _, _ | .borrowFake _, _ | .sym _ _, _ | .symB _ _, _ | .ignored _, _ => by
    simp [SymVal.containsLoanMut]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_symVal_containsLoanMut_plug_loanMut {ℓ : LLBC.Loan} {ty : SymTy} :
    ∀ (C : SymValCtx), (C.plug (.loanMut ℓ ty)).containsLoanMut ℓ = true
  | .hole => by simp [SymValCtx.plug, SymVal.containsLoanMut]
  | .box C | .borrowMut _ C | .loanShr _ C => by
    simpa [SymValCtx.plug, SymVal.containsLoanMut] using call_symVal_containsLoanMut_plug_loanMut C
  | .tuple pre C post | .variant _ _ _ pre C post | .array _ pre C post | .slice _ pre C post => by
    simp only [SymValCtx.plug, SymVal.containsLoanMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨C.plug (.loanMut ℓ ty), by simp, call_symVal_containsLoanMut_plug_loanMut C⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_setup_list_plug_subst {w : SymVal} {pre pre' post post' : List SymVal}
    {C₁ C₁' : SymValCtx} {v₁ v₂ : SymVal}
    (ih : C₁'.plug w = C₁.plug v₁ → ∃ C₁'' : SymValCtx, C₁''.plug w = C₁.plug v₂)
    (hlist : pre' ++ C₁'.plug w :: post' = pre ++ C₁.plug v₁ :: post) :
    ∃ (pre'' : List SymVal) (C₁'' : SymValCtx) (post'' : List SymVal),
      pre'' ++ C₁''.plug w :: post'' = pre ++ C₁.plug v₂ :: post := by
  rcases Nat.lt_trichotomy pre'.length pre.length with hlt | heql | _
  · obtain ⟨⟨pre'', x, mid⟩, hs⟩ := Option.isSome_iff_exists.mp (ovs_splitListAt?_isSome_of_lt pre pre'.length hlt)
    obtain ⟨rfl, hlen⟩ := splitListAt?_eq_some_iff.mp hs
    have hlist' : pre' ++ C₁'.plug w :: post' = pre'' ++ x :: (mid ++ C₁.plug v₁ :: post) := by
      simpa [List.append_assoc] using hlist
    obtain ⟨rfl, hmid, _⟩ := append_cons_inj_of_length_eq hlen.symm hlist'
    exact ⟨pre', C₁', mid ++ C₁.plug v₂ :: post, by simp [List.append_assoc, hmid]⟩
  · obtain ⟨_, hm, _⟩ := append_cons_inj_of_length_eq heql hlist
    obtain ⟨C₁'', h''⟩ := ih hm
    exact ⟨pre, C₁'', post, by simp [h'']⟩
  · have hs' := congrArg List.length hlist
    have hk : pre'.length - pre.length - 1 < post.length := by simp at hs'; omega
    obtain ⟨⟨mid, x, post''⟩, hs⟩ := Option.isSome_iff_exists.mp (ovs_splitListAt?_isSome_of_lt post _ hk)
    obtain ⟨rfl, hlen⟩ := splitListAt?_eq_some_iff.mp hs
    have hlist' : pre' ++ C₁'.plug w :: post' = (pre ++ C₁.plug v₁ :: mid) ++ x :: post'' := by
      simpa [List.append_assoc] using hlist
    obtain ⟨_, hmid, rfl⟩ := append_cons_inj_of_length_eq (by simp [hlen]; omega) hlist'
    exact ⟨pre ++ C₁.plug v₂ :: mid, C₁', post', by simp [List.append_assoc, hmid]⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_symValCtx_plug_loanMut_subst
    {ℓ : LLBC.Loan} {ty : SymTy} (v₁ v₂ : SymVal)
    (h1 : v₁.containsLoanMut ℓ = false) :
    ∀ (C C' : SymValCtx), C'.plug (.loanMut ℓ ty) = C.plug v₁ →
      ∃ C'' : SymValCtx, C''.plug (.loanMut ℓ ty) = C.plug v₂ := by
  intro C; induction C with
  | hole =>
    intro C' heq; exfalso
    have hcm := call_symVal_containsLoanMut_plug_loanMut (ℓ := ℓ) (ty := ty) C'
    rw [heq] at hcm; simp only [SymValCtx.plug] at hcm; rw [h1] at hcm; cases hcm
  | box C₁ ih =>
    intro C' heq; cases C' with
    | box C₁' =>
      obtain ⟨C₁'', h''⟩ := ih C₁' (SymVal.box.inj heq)
      exact ⟨.box C₁'', by simp [SymValCtx.plug, h'']⟩
    | _ => cases heq
  | borrowMut ℓ' C₁ ih =>
    intro C' heq; cases C' with
    | borrowMut ℓ'' C₁' =>
      injection heq with rfl h_in
      obtain ⟨C₁'', h''⟩ := ih C₁' h_in
      exact ⟨.borrowMut ℓ' C₁'', by simp [SymValCtx.plug, h'']⟩
    | _ => cases heq
  | loanShr ℓ' C₁ ih =>
    intro C' heq; cases C' with
    | loanShr ℓ'' C₁' =>
      injection heq with rfl h_in
      obtain ⟨C₁'', h''⟩ := ih C₁' h_in
      exact ⟨.loanShr ℓ' C₁'', by simp [SymValCtx.plug, h'']⟩
    | _ => cases heq
  | tuple pre C₁ post ih =>
    intro C' heq; cases C' with
    | tuple pre' C₁' post' =>
      obtain ⟨p, c, q, hq⟩ := call_setup_list_plug_subst (ih C₁') (SymVal.tuple.inj heq)
      exact ⟨.tuple p c q, by simp [SymValCtx.plug, hq]⟩
    | _ => cases heq
  | variant tyId vid disc pre C₁ post ih =>
    intro C' heq; cases C' with
    | variant tyId' vid' disc' pre' C₁' post' =>
      injection heq with rfl rfl rfl hlist
      obtain ⟨p, c, q, hq⟩ := call_setup_list_plug_subst (ih C₁') hlist
      exact ⟨.variant tyId vid disc p c q, by simp [SymValCtx.plug, hq]⟩
    | _ => cases heq
  | array elemTy pre C₁ post ih =>
    intro C' heq; cases C' with
    | array elemTy' pre' C₁' post' =>
      injection heq with rfl hlist
      obtain ⟨p, c, q, hq⟩ := call_setup_list_plug_subst (ih C₁') hlist
      exact ⟨.array elemTy p c q, by simp [SymValCtx.plug, hq]⟩
    | _ => cases heq
  | slice elemTy pre C₁ post ih =>
    intro C' heq; cases C' with
    | slice elemTy' pre' C₁' post' =>
      injection heq with rfl hlist
      obtain ⟨p, c, q, hq⟩ := call_setup_list_plug_subst (ih C₁') hlist
      exact ⟨.slice elemTy p c q, by simp [SymValCtx.plug, hq]⟩
    | _ => cases heq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_symVal_containsBorrowMut_plug_bot {ℓ : LLBC.Loan} {τ : SymTy} {v : SymVal} :
    ∀ (C : SymValCtx), (C.plug (.bot τ)).containsBorrowMut ℓ = true → (C.plug v).containsBorrowMut ℓ = true
  | .hole, h => by simp [SymValCtx.plug, SymVal.containsBorrowMut] at h
  | .box C₁, h => by
    simpa [SymValCtx.plug, SymVal.containsBorrowMut] using
      call_symVal_containsBorrowMut_plug_bot C₁ (by simpa [SymValCtx.plug, SymVal.containsBorrowMut] using h)
  | .loanShr _ C₁, h => by
    simpa [SymValCtx.plug, SymVal.containsBorrowMut] using
      call_symVal_containsBorrowMut_plug_bot C₁ (by simpa [SymValCtx.plug, SymVal.containsBorrowMut] using h)
  | .borrowMut ℓ' C₁, h => by
    simp only [SymValCtx.plug, SymVal.containsBorrowMut, Bool.or_eq_true] at h ⊢
    exact h.imp id (call_symVal_containsBorrowMut_plug_bot C₁)
  | .tuple pre C₁ post, h | .variant _ _ _ pre C₁ post, h | .array _ pre C₁ post, h | .slice _ pre C₁ post, h => by
    simp only [SymValCtx.plug, SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and,
      Subtype.exists, List.mem_append, List.mem_cons] at h ⊢
    rcases h with ⟨w, hw | rfl | hw, hcw⟩
    · exact ⟨w, Or.inl hw, hcw⟩
    · exact ⟨C₁.plug v, Or.inr (Or.inl rfl), call_symVal_containsBorrowMut_plug_bot C₁ hcw⟩
    · exact ⟨w, Or.inr (Or.inr hw), hcw⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_symHole_write?_bot_root {ext : ExtSigEnv} {Ω Ω' : SymState}
    {h_w : SymHole} {v : SymVal} {τ : SymTy}
    (hr : h_w.read? Ω = some v) (hnl : v.hasLoans = false) (hw : h_w.write? Ω (.bot τ) = some Ω') :
    (∀ ℓ, SymHoleHostedLoanMut Ω' ℓ ↔ SymHoleHostedLoanMut Ω ℓ) ∧
    (∀ ℓ, ExtMutInState ext Ω' ℓ → ExtMutInState ext Ω ℓ) := by
  have hmut_iff : ∀ ℓ, SymHoleHostedLoanMut Ω' ℓ ↔ SymHoleHostedLoanMut Ω ℓ := fun ℓ => by
    constructor
    · rintro ⟨h', ty, hr'⟩
      cases h_w with
      | localHole x C =>
        have hloc' : Ω'.getLocal? x = some (.live (C.plug (.bot τ))) := by
          have := SymHole.read?_write?_same hw; simp only [SymHole.read?] at this
          cases hg : Ω'.getLocal? x <;> simp [hg] at this; rename_i sl; cases sl <;> simp at this
          rw [SymValCtx.extract?_eq_some_iff] at this; simp [this]
        have hloc : Ω.getLocal? x = some (.live (C.plug v)) := by
          simp only [SymHole.read?] at hr
          cases hg : Ω.getLocal? x <;> simp [hg] at hr; rename_i sl; cases sl <;> simp at hr
          rw [SymValCtx.extract?_eq_some_iff] at hr; simp [hr]
        cases h' with
        | anonHole u C' =>
          rw [SymHole.read?_write?_anon_of_local hw] at hr'; exact ⟨.anonHole u C', ty, hr'⟩
        | localHole y C' =>
          by_cases hy : x = y
          · subst hy
            simp only [SymHole.read?, hloc'] at hr'
            rw [SymValCtx.extract?_eq_some_iff] at hr'
            obtain ⟨C'', h''⟩ := call_symValCtx_plug_loanMut_subst (.bot τ) v
              (by simp [SymVal.containsLoanMut]) C C' hr'.symm
            refine ⟨.localHole x C'', ty, ?_⟩
            simp [SymHole.read?, hloc, ← h'', SymValCtx.extract?_plug]
          · rw [SymHole.read?_write?_ne_local hy hw] at hr'; exact ⟨.localHole y C', ty, hr'⟩
      | anonHole u C =>
        have han' : Ω'.getAnon? u = some (C.plug (.bot τ)) := by
          have := SymHole.read?_write?_same hw; simp only [SymHole.read?] at this
          cases hg : Ω'.getAnon? u <;> simp [hg] at this
          rw [SymValCtx.extract?_eq_some_iff] at this; simp [this]
        have han : Ω.getAnon? u = some (C.plug v) := by
          simp only [SymHole.read?] at hr
          cases hg : Ω.getAnon? u <;> simp [hg] at hr
          rw [SymValCtx.extract?_eq_some_iff] at hr; simp [hr]
        cases h' with
        | localHole y C' =>
          rw [SymHole.read?_write?_local_of_anon hw] at hr'; exact ⟨.localHole y C', ty, hr'⟩
        | anonHole u' C' =>
          by_cases hu : u = u'
          · subst hu
            simp only [SymHole.read?, han'] at hr'
            rw [SymValCtx.extract?_eq_some_iff] at hr'
            obtain ⟨C'', h''⟩ := call_symValCtx_plug_loanMut_subst (.bot τ) v
              (by simp [SymVal.containsLoanMut]) C C' hr'.symm
            refine ⟨.anonHole u C'', ty, ?_⟩
            simp [SymHole.read?, han, ← h'', SymValCtx.extract?_plug]
          · rw [SymHole.read?_write?_ne_anon hu hw] at hr'; exact ⟨.anonHole u' C', ty, hr'⟩
    · rintro ⟨h', ty, hr'⟩
      cases h_w with
      | localHole x C =>
        have hloc' : Ω'.getLocal? x = some (.live (C.plug (.bot τ))) := by
          have := SymHole.read?_write?_same hw; simp only [SymHole.read?] at this
          cases hg : Ω'.getLocal? x <;> simp [hg] at this; rename_i sl; cases sl <;> simp at this
          rw [SymValCtx.extract?_eq_some_iff] at this; simp [this]
        have hloc : Ω.getLocal? x = some (.live (C.plug v)) := by
          simp only [SymHole.read?] at hr
          cases hg : Ω.getLocal? x <;> simp [hg] at hr; rename_i sl; cases sl <;> simp at hr
          rw [SymValCtx.extract?_eq_some_iff] at hr; simp [hr]
        cases h' with
        | anonHole u C' =>
          rw [← SymHole.read?_write?_anon_of_local hw] at hr'; exact ⟨.anonHole u C', ty, hr'⟩
        | localHole y C' =>
          by_cases hy : x = y
          · subst hy
            simp only [SymHole.read?, hloc] at hr'
            rw [SymValCtx.extract?_eq_some_iff] at hr'
            obtain ⟨C'', h''⟩ := call_symValCtx_plug_loanMut_subst v (.bot τ)
              (call_symVal_containsLoanMut_false_of_hasLoans_false hnl) C C' hr'.symm
            refine ⟨.localHole x C'', ty, ?_⟩
            simp [SymHole.read?, hloc', ← h'', SymValCtx.extract?_plug]
          · rw [← SymHole.read?_write?_ne_local hy hw] at hr'; exact ⟨.localHole y C', ty, hr'⟩
      | anonHole u C =>
        have han' : Ω'.getAnon? u = some (C.plug (.bot τ)) := by
          have := SymHole.read?_write?_same hw; simp only [SymHole.read?] at this
          cases hg : Ω'.getAnon? u <;> simp [hg] at this
          rw [SymValCtx.extract?_eq_some_iff] at this; simp [this]
        have han : Ω.getAnon? u = some (C.plug v) := by
          simp only [SymHole.read?] at hr
          cases hg : Ω.getAnon? u <;> simp [hg] at hr
          rw [SymValCtx.extract?_eq_some_iff] at hr; simp [hr]
        cases h' with
        | localHole y C' =>
          rw [← SymHole.read?_write?_local_of_anon hw] at hr'; exact ⟨.localHole y C', ty, hr'⟩
        | anonHole u' C' =>
          by_cases hu : u = u'
          · subst hu
            simp only [SymHole.read?, han] at hr'
            rw [SymValCtx.extract?_eq_some_iff] at hr'
            obtain ⟨C'', h''⟩ := call_symValCtx_plug_loanMut_subst v (.bot τ)
              (call_symVal_containsLoanMut_false_of_hasLoans_false hnl) C C' hr'.symm
            refine ⟨.anonHole u C'', ty, ?_⟩
            simp [SymHole.read?, han', ← h'', SymValCtx.extract?_plug]
          · rw [← SymHole.read?_write?_ne_anon hu hw] at hr'; exact ⟨.anonHole u' C', ty, hr'⟩
  refine ⟨hmut_iff, fun ℓ ⟨hext, hbm⟩ => ⟨hext, ?_⟩⟩
  have habs := SymHole.write?_abs_eq hw
  cases h_w with
  | localHole x C =>
    have hloc' : Ω'.getLocal? x = some (.live (C.plug (.bot τ))) := by
      have := SymHole.read?_write?_same hw; simp only [SymHole.read?] at this
      cases hg : Ω'.getLocal? x <;> simp [hg] at this; rename_i sl; cases sl <;> simp at this
      rw [SymValCtx.extract?_eq_some_iff] at this; simp [this]
    have hloc : Ω.getLocal? x = some (.live (C.plug v)) := by
      simp only [SymHole.read?] at hr
      cases hg : Ω.getLocal? x <;> simp [hg] at hr; rename_i sl; cases sl <;> simp at hr
      rw [SymValCtx.extract?_eq_some_iff] at hr; simp [hr]
    rcases hbm with ⟨y, w', hy, hcw⟩ | ⟨u, w', hu, hcw⟩ | ⟨A, hA, hcA⟩
    · by_cases hyx : x = y
      · subst hyx; rw [hloc'] at hy; injection hy with hl; injection hl with hweq; subst hweq
        exact Or.inl ⟨x, C.plug v, hloc, call_symVal_containsBorrowMut_plug_bot C hcw⟩
      · have hy0 : Ω.getLocal? y = some (.live w') := by
          simp only [SymHole.write?] at hw
          cases hg : Ω.getLocal? x <;> simp [hg] at hw; rename_i sl; cases sl <;> simp at hw
          split at hw <;> try contradiction
          injection hw with heq; subst heq; simpa [SymState.getLocal?_setLocal_ne Ω _ hyx] using hy
        exact Or.inl ⟨y, w', hy0, hcw⟩
    · have hu0 : Ω.getAnon? u = some w' := by
        simp only [SymHole.write?] at hw
        cases hg : Ω.getLocal? x <;> simp [hg] at hw; rename_i sl; cases sl <;> simp at hw
        split at hw <;> try contradiction
        injection hw with heq; subst heq; exact hu
      exact Or.inr (Or.inl ⟨u, w', hu0, hcw⟩)
    · exact Or.inr (Or.inr ⟨A, habs ▸ hA, hcA⟩)
  | anonHole u C =>
    have han' : Ω'.getAnon? u = some (C.plug (.bot τ)) := by
      have := SymHole.read?_write?_same hw; simp only [SymHole.read?] at this
      cases hg : Ω'.getAnon? u <;> simp [hg] at this
      rw [SymValCtx.extract?_eq_some_iff] at this; simp [this]
    have han : Ω.getAnon? u = some (C.plug v) := by
      simp only [SymHole.read?] at hr
      cases hg : Ω.getAnon? u <;> simp [hg] at hr
      rw [SymValCtx.extract?_eq_some_iff] at hr; simp [hr]
    rcases hbm with ⟨y, w', hy, hcw⟩ | ⟨u', w', hu', hcw⟩ | ⟨A, hA, hcA⟩
    · have hy0 : Ω.getLocal? y = some (.live w') := by
        simp only [SymHole.write?] at hw
        cases hg : Ω.getAnon? u <;> simp [hg] at hw
        split at hw <;> try contradiction
        injection hw with heq; subst heq; exact hy
      exact Or.inl ⟨y, w', hy0, hcw⟩
    · by_cases huu : u = u'
      · subst huu; rw [han'] at hu'; injection hu' with heq; subst heq
        exact Or.inr (Or.inl ⟨u, C.plug v, han, call_symVal_containsBorrowMut_plug_bot C hcw⟩)
      · have hu0 : Ω.getAnon? u' = some w' := by
          simp only [SymHole.write?] at hw
          cases hg : Ω.getAnon? u <;> simp [hg] at hw
          split at hw <;> try contradiction
          injection hw with heq; subst heq; simpa [SymState.getAnon?_setAnon_ne Ω _ huu] using hu'
        exact Or.inr (Or.inl ⟨u', w', hu0, hcw⟩)
    · exact Or.inr (Or.inr ⟨A, habs ▸ hA, hcA⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_evalPlaceExprAtRange_nonStat_sub
    {ext : ExtSigEnv} {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} :
    ∀ (n : Nat) {s₀ s₁ : SymId} {Ω : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {Ω' : SymState} {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)},
      EvalPlaceExprAtRange krate ctx sglob opaqueAdts n s₀ s₁ Ω pl sp Ω' it →
      (∀ ℓ, SymHoleHostedLoanMut Ω' ℓ ↔ SymHoleHostedLoanMut Ω ℓ) ∧
      (∀ ℓ, ExtMutInState ext Ω' ℓ → ExtMutInState ext Ω ℓ)
  | 0, _, _, _, _, _, _, _, h => False.elim h
  | n + 1, s₀, s₁, Ω, pl, sp, Ω', it, h => by
    have hOp : ∀ {a b : SymId} {Ω₁ : SymState} {op : Operand} {v : SymVal} {τ : SymTy} {Ω₂ : SymState}
        {it' : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)},
        EvalOperandWithRange krate opaqueAdts ctx sglob
          (EvalPlaceExprAtRange krate ctx sglob opaqueAdts n) a b Ω₁ op v τ Ω₂ it' →
        (∀ ℓ, SymHoleHostedLoanMut Ω₂ ℓ ↔ SymHoleHostedLoanMut Ω₁ ℓ) ∧
        (∀ ℓ, ExtMutInState ext Ω₂ ℓ → ExtMutInState ext Ω₁ ℓ) := by
      intro a b Ω₁ op v τ Ω₂ it' ho
      cases ho with
      | copy _ hex | copyStatic hex | copyDynStatic hex =>
        exact call_evalPlaceExprAtRange_nonStat_sub n hex
      | move _ hex _ _ _ _ hr hnl _ _ _ _ _ hw _ =>
        have h1 := call_evalPlaceExprAtRange_nonStat_sub n hex
        have h2 := call_symHole_write?_bot_root (ext := ext) hr hnl hw
        exact ⟨fun ℓ => (h2.1 ℓ).trans (h1.1 ℓ), fun ℓ hℓ => h1.2 ℓ (h2.2 ℓ hℓ)⟩
      | constBool | constUInt | constSInt | constChar | constFn | constUnit | constRefGlobal | constStr =>
        exact ⟨fun _ => Iff.rfl, fun _ h => h⟩
    induction h with
    | «local» | global => exact ⟨fun _ => Iff.rfl, fun _ h => h⟩
    | deref _ _ _ _ _ ih | field _ _ _ _ _ _ _ ih | ptrMetadata _ _ _ _ _ ih => exact ih
    | index _ hidx _ ih =>
      have h1 := hOp hidx
      exact ⟨fun ℓ => (h1.1 ℓ).trans (ih.1 ℓ), fun ℓ hℓ => ih.2 ℓ (h1.2 ℓ hℓ)⟩
    | subslice _ hf ht _ _ ih =>
      have h1 := hOp hf; have h2 := hOp ht
      exact ⟨fun ℓ => (h2.1 ℓ).trans ((h1.1 ℓ).trans (ih.1 ℓ)), fun ℓ hℓ => ih.2 ℓ (h1.2 ℓ (h2.2 ℓ hℓ))⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem call_evalOperandRange_nonStat_sub
    {ext : ExtSigEnv} {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω_in Ω_out : SymState} {op : Operand} {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω_in op v τ Ω_out it) :
    (∀ ℓ, SymHoleHostedLoanMut Ω_out ℓ ↔ SymHoleHostedLoanMut Ω_in ℓ) ∧
    (∀ ℓ, ExtMutInState ext Ω_out ℓ → ExtMutInState ext Ω_in ℓ) := by
  rcases hop with ⟨n, ho⟩
  cases ho with
  | copy _ hex | copyStatic hex | copyDynStatic hex =>
    exact call_evalPlaceExprAtRange_nonStat_sub n hex
  | move _ hex _ _ _ _ hr hnl _ _ _ _ _ hw _ =>
    have h1 := call_evalPlaceExprAtRange_nonStat_sub n hex
    have h2 := call_symHole_write?_bot_root (ext := ext) hr hnl hw
    exact ⟨fun ℓ => (h2.1 ℓ).trans (h1.1 ℓ), fun ℓ hℓ => h1.2 ℓ (h2.2 ℓ hℓ)⟩
  | constBool | constUInt | constSInt | constChar | constFn | constUnit | constRefGlobal | constStr =>
    exact ⟨fun _ => Iff.rfl, fun _ h => h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem call_evalOperands_nonStat_sub
    {ext : ExtSigEnv} {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω_in Ω_out : SymState} {ops : List Operand} {vs : List SymVal} {τs : List SymTy}
    {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
    (hargs : EvalOperands krate opaqueAdts ctx sglob Ω_in ops vs τs Ω_out it) :
    (∀ ℓ, SymHoleHostedLoanMut Ω_out ℓ ↔ SymHoleHostedLoanMut Ω_in ℓ) ∧
    (∀ ℓ, ExtMutInState ext Ω_out ℓ → ExtMutInState ext Ω_in ℓ) := by
  rcases hargs with ⟨_, _, hle, hr⟩; clear hle
  induction hr with
  | nil => exact ⟨fun _ => Iff.rfl, fun _ h => h⟩
  | single hop => exact call_evalOperandRange_nonStat_sub hop
  | cons hop _ ih =>
    have h1 := call_evalOperandRange_nonStat_sub (ext := ext) hop
    exact ⟨fun ℓ => (ih.1 ℓ).trans (h1.1 ℓ), fun ℓ hℓ => h1.2 ℓ (ih.2 ℓ hℓ)⟩


/-! ### Stage 7 Helpers & Orchestration (`pushCallAbsFlat`) -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem call_symVal_containsLoanShr_false_of_hasLoans_false {ℓ : LLBC.Loan} :
    ∀ {v : SymVal}, v.hasLoans = false → v.containsLoanShr ℓ = false
  | .loanShr _ _, h => by simp [SymVal.hasLoans] at h
  | .box _, h | .borrowMut _ _, h => by
    simp only [SymVal.hasLoans] at h
    simpa [SymVal.containsLoanShr] using call_symVal_containsLoanShr_false_of_hasLoans_false h
  | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
    rw [SymVal.hasLoans, List.any_eq_false] at h
    rw [SymVal.containsLoanShr, List.any_eq_false]
    rintro ⟨f, hf⟩ _; exact call_symVal_containsLoanShr_false_of_hasLoans_false
      (Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) ht)
  | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _ | .bot _, _
  | .loanMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _ | .borrowFake _, _
  | .sym _ _, _ | .symB _ _, _ | .ignored _, _ => by
    simp [SymVal.containsLoanShr]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem call_plug_containsSymB {σ : SymId} :
    ∀ (C : SymValCtx) (w : SymVal), w.containsSymB σ = true → (C.plug w).containsSymB σ = true
  | .hole, _, h => h
  | .box C', w, h | .borrowMut _ C', w, h | .loanShr _ C', w, h => by
    simpa [SymValCtx.plug, SymVal.containsSymB] using call_plug_containsSymB C' w h
  | .tuple _ C' _, w, h | .variant _ _ _ _ C' _, w, h
  | .array _ _ C' _, w, h | .slice _ _ C' _, w, h => by
    rw [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true]
    exact ⟨⟨C'.plug w, by simp⟩, List.mem_attach _ _, call_plug_containsSymB C' w h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem call_symHole_containsSymB_of_read? {Ω : SymState} {h : SymHole} {w : SymVal} {σ : SymId}
    (hr : h.read? Ω = some w) (hc : w.containsSymB σ = true) : Ω.containsSymB σ := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr
    cases hx : Ω.getLocal? x <;> simp [hx] at hr
    rename_i sl; cases sl <;> simp at hr; rename_i v₀
    rw [SymValCtx.extract?_eq_some_iff] at hr
    exact Or.inl ⟨x, v₀, hx, hr ▸ call_plug_containsSymB C w hc⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hr
    cases hu : Ω.getAnon? u <;> simp [hu] at hr
    rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hr
    exact Or.inr (Or.inl ⟨u, v₀, hu, hr ▸ call_plug_containsSymB C w hc⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem call_plug_containsSym {σ : SymId} :
    ∀ (C : SymValCtx) (w : SymVal), w.containsSym σ = true → (C.plug w).containsSym σ = true
  | .hole, _, h => h
  | .box C', w, h | .borrowMut _ C', w, h | .loanShr _ C', w, h => by
    simpa [SymValCtx.plug, SymVal.containsSym] using call_plug_containsSym C' w h
  | .tuple _ C' _, w, h | .variant _ _ _ _ C' _, w, h
  | .array _ _ C' _, w, h | .slice _ _ C' _, w, h => by
    rw [SymValCtx.plug, SymVal.containsSym, List.any_eq_true]
    exact ⟨⟨C'.plug w, by simp⟩, List.mem_attach _ _, call_plug_containsSym C' w h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem call_findLoanShr?_containsSym_mem_allSyms
    {Ω : SymState} {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal} {σ : SymId}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some (.loanShr ℓ snap))
    (hcs : snap.containsSym σ = true) : σ ∈ Ω.allSyms := by
  rw [mem_allSyms_iff_containsSym]
  cases t with
  | symHole h =>
    cases h with
    | localHole x C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hx : Ω.getLocal? x <;> simp [hx] at hr
      rename_i sl; cases sl <;> simp at hr; rename_i v₀
      rw [SymValCtx.extract?_eq_some_iff] at hr
      exact Or.inl ⟨x, v₀, hx, hr ▸ call_plug_containsSym C (.loanShr ℓ snap) (by simpa [SymVal.containsSym] using hcs)⟩
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp [hu] at hr
      rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hr
      exact Or.inr (Or.inl ⟨u, v₀, hu, hr ▸ call_plug_containsSym C (.loanShr ℓ snap) (by simpa [SymVal.containsSym] using hcs)⟩)
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases ha : Ω.findAbs? aid <;> simp [ha] at hr
    rename_i A; cases he : A.entries[idx]? <;> simp [he] at hr
    rename_i e; cases hv : e.val? <;> simp [hv] at hr
    rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hr
    have hA_m : A ∈ Ω.abs := List.mem_of_find?_eq_some ha
    have he_m : e ∈ A.entries := List.mem_of_getElem? he
    have hvs : v₀.containsSym σ = true := hr ▸ call_plug_containsSym C (.loanShr ℓ snap) (by simpa [SymVal.containsSym] using hcs)
    have hes : e.containsSym σ = true := by
      cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> simpa [AbsProjEntry.containsSym] using hvs
    exact Or.inr (Or.inr ⟨A, hA_m, List.any_eq_true.mpr ⟨e, he_m, hes⟩⟩)
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

mutual
  theorem call_symValContainsBorrowShrTy_of_callArg {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry},
        τ.isFlatArgTy = true →
        CallArgToAbs krate opaqueAdts Ω_in τ v A P →
        ∀ ρ ℓ ty_b, .borrowShr ℓ ty_b ∈ A ρ → symValContainsBorrowShrTy ℓ ty_b v
    | _, _, _, _, _, .plain _ _ _, _, _, _, h => by cases h
    | _, _, _, _, _, .sharedStatic _ _, _, _, _, h => by cases h
    | _, _, _, _, _, .shared _ _ _, ρ, ℓ, ty_b, h => by
      dsimp only at h; split at h <;> simp at h; rcases h with ⟨rfl, rfl⟩; exact .borrowShr
    | _, _, _, _, _, .«mut» _ _ _ _, _, _, _, h => by
      dsimp only at h; split at h <;> simp at h
    | _, _, _, _, hfl, .box _ hi, ρ, ℓ, ty_b, h =>
      .box (call_symValContainsBorrowShrTy_of_callArg (SymTy.isFlatArgTy_box hfl) hi ρ ℓ ty_b h)
    | _, _, _, _, hfl, .pattern _ hi, ρ, ℓ, ty_b, h =>
      call_symValContainsBorrowShrTy_of_callArg (SymTy.isFlatArgTy_pattern hfl) hi ρ ℓ ty_b h
    | _, _, _, _, hfl, .tuple hl, ρ, ℓ, ty_b, h => by
      obtain ⟨v₀, hv₀, hs⟩ := call_callArgsToAbs_symValContainsBorrowShrTy (SymTy.isFlatArgTy_tuple hfl) hl ρ ℓ ty_b h
      exact .tuple hv₀ hs
    | _, _, _, _, hfl, .sharedUnfold _ hbor _ _ _ _ _ _, _, _, _, _ => by
      rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
    | _, _, _, _, hfl, .refMutNestedSym _ hbor _ _ _ _ _, _, _, _, _ => by
      rw [SymTy.isFlatArgTy.eq_def] at hfl; simp [hbor] at hfl
    | _, _, _, _, hfl, .symProj hbor _ hhead _ _, _, _, _, _ => by
      cases ‹SymTy› <;> simp_all [SymTy.isSymProjHeadDag, SymTy.isFlatArgTy]
  termination_by τ _ _ _ _ => (sizeOf τ, 0)

  theorem call_callArgsToAbs_symValContainsBorrowShrTy {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω_in : SymState} :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry},
        (∀ t ∈ τs, t.isFlatArgTy = true) →
        CallArgsToAbs krate opaqueAdts Ω_in τs vs A P →
        ∀ ρ ℓ ty_b, .borrowShr ℓ ty_b ∈ A ρ → ∃ v ∈ vs, symValContainsBorrowShrTy ℓ ty_b v
    | _, _, _, _, _, .nil, _, _, _, h => by cases h
    | _, _, _, _, hfl, .cons hhd htl, ρ, ℓ, ty_b, h => by
      rcases List.mem_append.mp h with h1 | h2
      · exact ⟨_, .head _, call_symValContainsBorrowShrTy_of_callArg (hfl _ (.head _)) hhd ρ ℓ ty_b h1⟩
      · obtain ⟨v, hv, hs⟩ := call_callArgsToAbs_symValContainsBorrowShrTy (fun t ht => hfl t (.tail _ ht)) htl ρ ℓ ty_b h2
        exact ⟨v, .tail _ hv, hs⟩
  termination_by τs _ _ _ _ => (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; try omega
end

mutual
  theorem call_flat_bindProjOutput_ne_and_stat {ctx : PolyTyCtx Eff krate fd}
      {mainPairs : List (RegionVar × AbsId)} {A_top : RegionVar → List AbsProjEntry}
      {Ω : SymState} {env : HiTypeEnv T GF Eff pc} (hook : ProjRetCompoundHook T GF env Ω) :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
        hook.allowed τ → ProjOutputDag Ω τ v A P S → S = [] →
        (∀ ρ ℓ sn, .loanShr ℓ sn ∈ A ρ →
          (A_top ρ).findSome? (fun | .loanShr ℓ' s => if ℓ' == ℓ then some s else none | _ => none) = some sn) →
        ∀ (a : ctx.carrier τ) (Γ : SymValEnv ctx),
          (∀ σ, v.containsSym σ = false → (∀ ρ e, e ∈ A ρ → e.containsSym σ = false) →
            ∀ τ', bindProjOutput ctx mainPairs A_top τ v a Γ σ τ' = Γ σ τ') ∧
          (∀ ℓ ty, (bindProjOutput ctx mainPairs A_top τ v a Γ).stat ℓ ty = Γ.stat ℓ ty)
    | _, _, _, _, _, _, .symbolic (σ := σ₀) _ _, _, _, a, Γ =>
      ⟨fun σ hv _ τ' => SymValEnv.insert_ne Γ _ τ' a (Or.inl fun h => by subst h; simp [SymVal.containsSym] at hv),
       fun _ _ => rfl⟩
    | _, _, _, _, _, _, .sharedStatic _ _, hS, _, _, _ => by cases hS
    | _, _, _, _, _, _, .shared hne _ _ _, _, hAm, a, Γ => by
      dsimp only [bindProjOutput]; rw [beq_false_of_ne hne, hAm _ _ _ (by simp)]
      exact ⟨fun σ _ hA τ' => SymValEnv.insert_ne Γ _ τ' _ (Or.inl fun h => by
        subst h; have h1 := hA _ (.loanShr _ (.sym σ _)) (by simp)
        simp [AbsProjEntry.containsSym, SymVal.containsSym] at h1), fun _ _ => rfl⟩
    | _, _, _, _, _, _, .«mut» _ _ _ _, _, _, a, Γ =>
      ⟨fun σ hv _ τ' => SymValEnv.insert_ne Γ _ τ' _ (Or.inl fun h => by subst h; simp [SymVal.containsSym] at hv),
       fun _ _ => rfl⟩
    | _, _, _, _, _, ha, .box _ hi, hS, hAm, a, Γ => by
      have ih := call_flat_bindProjOutput_ne_and_stat hook (hook.allowed_box ha) hi hS hAm _ Γ
      exact ⟨fun σ hv hA τ' => ih.1 σ (by simpa [SymVal.containsSym] using hv) hA τ', ih.2⟩
    | _, _, _, _, _, ha, .pattern _ hi, hS, hAm, a, Γ =>
      call_flat_bindProjOutput_ne_and_stat hook (hook.allowed_pattern ha) hi hS hAm _ Γ
    | _, _, _, _, _, ha, .tuple hl, hS, hAm, a, Γ => by
      have ih := call_flat_bindProjOutputList_ne_and_stat hook (hook.allowed_tuple ha) hl hS hAm _ Γ
      refine ⟨fun σ hv hA τ' => ih.1 σ (fun u hu => ?_) hA τ', ih.2⟩
      rw [SymVal.containsSym, List.any_eq_false] at hv
      exact Bool.eq_false_iff.mpr fun ht => hv ⟨u, hu⟩ (List.mem_attach _ _) ht
    | _, _, _, _, _, ha, .sharedUnfold hne hbor _ _ _ _, _, _, _, _ => False.elim (hook.onSharedUnfold hne hbor ha)
    | _, _, _, _, _, ha, .refMutNested hne hbor _ _ _ _ _ _, _, _, _, _ => False.elim (hook.onRefMutNested hne hbor ha)
    | _, _, _, _, _, ha, .symProj hbor hflat hhead _ _, _, _, _, _ => False.elim (hook.onSymProj hbor hflat hhead ha)
  termination_by τ _ _ _ _ _ => (sizeOf τ, 0)

  theorem call_flat_bindProjOutputList_ne_and_stat {ctx : PolyTyCtx Eff krate fd}
      {mainPairs : List (RegionVar × AbsId)} {A_top : RegionVar → List AbsProjEntry}
      {Ω : SymState} {env : HiTypeEnv T GF Eff pc} (hook : ProjRetCompoundHook T GF env Ω) :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
        (∀ t ∈ τs, hook.allowed t) → ProjOutputDagList Ω τs vs A P S → S = [] →
        (∀ ρ ℓ sn, .loanShr ℓ sn ∈ A ρ →
          (A_top ρ).findSome? (fun | .loanShr ℓ' s => if ℓ' == ℓ then some s else none | _ => none) = some sn) →
        ∀ (as_l1 : List (Σ t : SymTy, ctx.carrier t)) (Γ : SymValEnv ctx),
          (∀ σ, (∀ u ∈ vs, u.containsSym σ = false) → (∀ ρ e, e ∈ A ρ → e.containsSym σ = false) →
            ∀ τ', bindProjOutput.bindProjOutputList ctx mainPairs A_top τs vs as_l1 Γ σ τ' = Γ σ τ') ∧
          (∀ ℓ ty, (bindProjOutput.bindProjOutputList ctx mainPairs A_top τs vs as_l1 Γ).stat ℓ ty = Γ.stat ℓ ty)
    | _, _, _, _, _, _, .nil, _, _, as_l1, Γ => by cases as_l1 <;> exact ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
    | t₀ :: ts₀, _, _, _, _, ha, .cons hhd htl _ _, hS, hAm, as_l1, Γ => by
      have hsp := List.append_eq_nil_iff.mp hS
      cases as_l1 with
      | nil => exact ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
      | cons hd as' =>
        rcases hd with ⟨τ₁, a₁⟩
        dsimp only [bindProjOutput.bindProjOutputList]
        have ihtl := call_flat_bindProjOutputList_ne_and_stat hook (fun t ht => ha t (.tail _ ht)) htl hsp.2
          (fun ρ ℓ sn hm => hAm ρ ℓ sn (by simp [hm])) as' Γ
        by_cases hτ : τ₁ = t₀
        · subst hτ
          have ihhd := call_flat_bindProjOutput_ne_and_stat hook (ha _ (.head _)) hhd hsp.1
            (fun ρ ℓ sn hm => hAm ρ ℓ sn (by simp [hm])) a₁ _
          refine ⟨fun σ hv hA τ' => ?_, fun ℓ ty => ?_⟩
          · rw [dif_pos rfl, ihhd.1 σ (hv _ (.head _)) (fun ρ e he => hA ρ e (by simp [he])) τ',
              ihtl.1 σ (fun u hu => hv u (.tail _ hu)) (fun ρ e he => hA ρ e (by simp [he])) τ']
          · rw [dif_pos rfl, ihhd.2 ℓ ty, ihtl.2 ℓ ty]
        · exact ⟨fun σ hv hA τ' => by rw [dif_neg hτ]; exact ihtl.1 σ (fun u hu => hv u (.tail _ hu)) (fun ρ e he => hA ρ e (by simp [he])) τ',
            fun ℓ ty => by rw [dif_neg hτ]; exact ihtl.2 ℓ ty⟩
  termination_by τs _ _ _ _ _ => (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; try omega
end

theorem call_wandListWf_pushAbsList
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω : SymState} {As : List RegionAbs}
    {ws : List (CallShrRegionWand T GF Eff pc S L γt)}
    {relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)}
    (hwf : CallShrWandsBag.WandListWf Ω ws relays) :
    CallShrWandsBag.WandListWf (Ω.pushAbsList As) ws relays := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, fun q hq hc => ?_,
      hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1, fun p hp hnc => ?_, ih hwf.2.2.2.2.2.2.2.2⟩
    · refine ⟨(hwf.2.2.2.2.1 q hq hc).1.imp (fun ⟨A, hA, hrest⟩ =>
        ⟨A, by simp [SymState.pushAbsList, hA], hrest⟩) id, (hwf.2.2.2.2.1 q hq hc).2⟩
    · exact (hwf.2.2.2.2.2.2.2.1 p hp hnc).imp (fun ⟨A, hA, hrest⟩ =>
        ⟨A, by simp [SymState.pushAbsList, hA], hrest⟩) id

theorem call_sglob_loanId_ne_of_sglob_ne
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {opaqueAdts : List TypeDeclId} {sglob : StaticGlobalEnv T GF Eff pc}
    {sglobSig : StaticGlobalSig Eff krate fd sc.ctx} {Ω : SymState}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {env_exec : SymExecEnv sc.ctx} {vals_symB : SymValEnv sc.ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hcoh : SymEnvCoherence opaqueAdts sc.env sc.ctx sc.bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    {ℓ_v : LLBC.Loan} (hns : ∀ eg ∈ sglob.entries, L ℓ_v ≠ eg.staticLoan) :
    ∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ_v := by
  intro gid entry hsg heq
  obtain ⟨eg, _, hlk, hl_eq, hL_eg, _⟩ := hcoh.sglobCoherent gid entry hsg
  have heg : eg ∈ sglob.entries := sglob.lookup?_mem hlk
  have hL_eq : L ℓ_v = eg.staticLoan := by rw [← heq, hl_eq, hL_eg]
  exact hns eg heg hL_eq

end Stage7FlatSetup

end Aeneas.IrisWP
