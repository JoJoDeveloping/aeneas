/-
  Wave-3C `M63`: Full Outlives-DAG `SymEval.call` Soundness & Unified Statement Linker
  (`Proofs.Aeneas.IrisWP.StmtSoundCallDag`).

  Covers:
  1. **Section 1 — Full Outlives-DAG `registerCallBacks` → `InterpAbsDag` (`registerCallBacks_interpAbsDag`)**:
     - `mkCallDagEdge` / `callNewEdges` (`dagCallEdgePred` `HandoffEdge`s for `remSlotTysFor` &
       `remEdgeSlotTysFor`, `HandoffEdgesWF`, `dagCallEdgePred_scoped`).
     - `callDag_ownAbsDagEntry_main` & `callDag_ownAbsDagEntry_pipe` via `OwnAbsDagEntry_of_makeCallBack`
       and `dagCallEdgePred_of_write_slice`, matching `registerCallBacksAux` and `BackTupleSpecAux`
       in lockstep along `info.outlivesDagOrder`.
     - `registerCallBacks_interpAbsDag`: batch push via `InterpAbsDag_pushAbsList` +
       `OwnAbsShrEntry` construction from `ShrReturnWands`.
  2. **Section 2 — Round-3 `CharonWireCoherent` & `CharonCallExtPinInv` Preservation (`callStep_wire_and_extPin_preserve`)**:
     - Preserves Round-3 4-field `CharonWireCoherent` (`outerPipeIn_backed`, `innerIn_backed`,
       `innerOut_backed`, `loanMut_origin_ty_compat`) and `CharonCallExtPinInv` across full
       DAG `SymEval.call` (both Mode-1 and Mode-2).
  3. **Section 3 — General Mode-1 & Mode-2 `stmtSound_call_dag` + Unified `mkSymEvalStmtsSound` Linker**:
     - Exports `charonSimInvCall_bridge_4conj` bridging `StmtSoundBasic.CharonSimInv`.
     - Discharges Mode-1 (`safeFns`/`externFns`) and Mode-2 (`mode2Fns` via `Gen.substGSymFunSig`)
       calls through `CalleeSpecsSound.callSound` + `last_call_lfn_uninit`.
     - Exports `mkSymEvalStmtsSound` linking `M59` (`StmtSoundBasic`), `M60` (`StmtSoundControl`),
       `M61` (`StmtSoundDrop`), `M62` (`StmtSoundCallFlat`), and `M63` (`StmtSoundCallDag`) for
       `M65` (`FnSoundDropGlue`) and `M66` (`FnSoundTop`).
-/
import Proofs.Aeneas.IrisWP.OwnStateLedger
import Proofs.Aeneas.IrisWP.OwnStateFrame
import Proofs.Aeneas.IrisWP.OwnStateSpecs
import Proofs.Aeneas.IrisWP.OwnStateDagCombinators
import Proofs.Aeneas.IrisWP.OwnStateDagCore
import Proofs.Aeneas.Sym.SemanticsITreeStmts
import Proofs.LLBC.CallWP
import Proofs.LLBC.AstWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Outlives-DAG `registerCallBacks`, `dagCallEdgePred`, & `InterpAbsDag` -/

section CallDagRegistration

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Pure lookup of a callee abstraction region from `mainPairs` / `pipePairs`. -/
def callDagRegionAid (pairs : List (RegionVar × AbsId)) (ρ : RegionVar) : Option AbsId :=
  lookupDagAbsId? pairs ρ

/-- `registerCallBacksAux` only modifies `.backs` at IDs present in `mainPairs` or `pipePairs`
    on `regs` (`regs.map` lookups), leaving all existing `Ω.abs` closures untouched when
    `mainPairs`/`pipePairs` are fresh (`Ω.AbsIdFresh`). -/
theorem registerCallBacksAux_backs_eq_of_not_mem
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal) :
    ∀ (regs : List RegionVar)
      (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)))
      (env : SymExecEnv ctx) (aid : AbsId),
      (∀ ρ ∈ regs, lookupDagAbsId? mainPairs ρ ≠ some aid ∧ lookupDagAbsId? pipePairs ρ ≠ some aid) →
      (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? regs backs env).backs aid =
        env.backs aid
  | [], _, env, _, _ => by rw [registerCallBacksAux.eq_def]
  | [ρ], br, env, aid, hne => by
    rw [registerCallBacksAux.eq_def]; dsimp only
    have ⟨hm, hp⟩ := hne ρ (List.mem_cons_self ..)
    cases hdm : lookupDagAbsId? mainPairs ρ with
    | none => rfl
    | some id_m =>
      have hne_m : aid ≠ id_m := fun he => hm (by rw [hdm, he])
      dsimp only
      by_cases hni : info.sig.nestedInnerRegions.contains ρ
      · simp only [hni, ↓reduceDIte]
        cases hdp : lookupDagAbsId? pipePairs ρ with
        | none =>
          simp only [SymExecEnv.insertBack, beq_false_of_ne hne_m, Bool.false_eq_true, ↓reduceIte]
        | some id_p =>
          have hne_p : aid ≠ id_p := fun he => hp (by rw [hdp, he])
          simp only [SymExecEnv.insertBack, beq_false_of_ne hne_p, beq_false_of_ne hne_m,
            Bool.false_eq_true, ↓reduceIte]
      · simp only [hni, Bool.false_eq_true, ↓reduceDIte]
        simp only [SymExecEnv.insertBack, beq_false_of_ne hne_m, Bool.false_eq_true, ↓reduceIte]
  | ρ₁ :: ρ₂ :: rest, (br₁, tl), env, aid, hne => by
    rw [registerCallBacksAux.eq_def]; dsimp only
    rw [registerCallBacksAux_backs_eq_of_not_mem ctx info mainPairs pipePairs A_in P_in A_out P_out
          argVals? retVal? (ρ₂ :: rest) tl _ aid (fun r hr => hne r (.tail _ hr)),
        registerCallBacksAux_backs_eq_of_not_mem ctx info mainPairs pipePairs A_in P_in A_out P_out
          argVals? retVal? [ρ₁] br₁ env aid (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; exact hne r (.head _))]
termination_by regs _ _ _ => regs.length

/-- `registerCallBacksAux` preserves `innerOrigin` identically. -/
theorem registerCallBacksAux_innerOrigin_eq
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal) :
    ∀ (regs : List RegionVar)
      (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)))
      (env : SymExecEnv ctx),
      (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? regs backs env).innerOrigin =
        env.innerOrigin
  | [], _, _ => by rw [registerCallBacksAux.eq_def]
  | [ρ], br, env => by
    rw [registerCallBacksAux.eq_def]; dsimp only
    cases lookupDagAbsId? mainPairs ρ with
    | none => rfl
    | some _ =>
      dsimp only
      by_cases hni : info.sig.nestedInnerRegions.contains ρ
      · simp only [hni, ↓reduceDIte]
        cases lookupDagAbsId? pipePairs ρ <;> rfl
      · simp only [hni, Bool.false_eq_true, ↓reduceDIte]; rfl
  | ρ₁ :: ρ₂ :: rest, (br₁, tl), env => by
    rw [registerCallBacksAux.eq_def]; dsimp only
    rw [registerCallBacksAux_innerOrigin_eq ctx info mainPairs pipePairs A_in P_in A_out P_out
          argVals? retVal? (ρ₂ :: rest) tl _,
        registerCallBacksAux_innerOrigin_eq ctx info mainPairs pipePairs A_in P_in A_out P_out
          argVals? retVal? [ρ₁] br₁ env]
termination_by regs _ _ => regs.length

/-- `registerCallBacksAux` preserves `usedOrigins` identically. -/
theorem registerCallBacksAux_usedOrigins_eq
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal) :
    ∀ (regs : List RegionVar)
      (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)))
      (env : SymExecEnv ctx),
      (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? regs backs env).usedOrigins =
        env.usedOrigins
  | [], _, _ => by rw [registerCallBacksAux.eq_def]
  | [ρ], br, env => by
    rw [registerCallBacksAux.eq_def]; dsimp only
    cases lookupDagAbsId? mainPairs ρ with
    | none => rfl
    | some _ =>
      dsimp only
      by_cases hni : info.sig.nestedInnerRegions.contains ρ
      · simp only [hni, ↓reduceDIte]
        cases lookupDagAbsId? pipePairs ρ <;> rfl
      · simp only [hni, Bool.false_eq_true, ↓reduceDIte]; rfl
  | ρ₁ :: ρ₂ :: rest, (br₁, tl), env => by
    rw [registerCallBacksAux.eq_def]; dsimp only
    rw [registerCallBacksAux_usedOrigins_eq ctx info mainPairs pipePairs A_in P_in A_out P_out
          argVals? retVal? (ρ₂ :: rest) tl _,
        registerCallBacksAux_usedOrigins_eq ctx info mainPairs pipePairs A_in P_in A_out P_out
          argVals? retVal? [ρ₁] br₁ env]
termination_by regs _ _ => regs.length

/-- Construct a single `dagCallEdgePred` `HandoffEdge` connecting `prodId` to `consId` over
    edge slot types `slotTys` and Iris wire predicate `wirePred`. -/
noncomputable def mkCallDagEdge {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (prodId consId : AbsId)
    (slotTys : List SymTy) (wirePred : Nat → (τ : SymTy) → ctx.carrier τ → IProp GF) :
    HandoffEdge ctx GF where
  prodId := prodId
  consId := consId
  pred   := dagCallEdgePred ctx prodId consId slotTys wirePred

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem readSlotKeysRightProd?_mono {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {m₁ m₂ : SlotValMap ctx} :
    ∀ (ks : List BackSlotKey) (τs : List SymTy)
      (a : rightProdType (τs.map ctx.carrier)),
      (∀ k ∈ ks, ∀ v, m₁ k = some v → m₂ k = some v) →
      readSlotKeysRightProd? ctx m₁ ks τs = some a →
      readSlotKeysRightProd? ctx m₂ ks τs = some a
  | [], [], _, _, h => h
  | [k], [τ], _, hk, h => by
    simp only [readSlotKeysRightProd?, SlotValMap.getTyped?] at h ⊢
    cases hm : m₁ k with
    | none => rw [hm] at h; cases h
    | some p => rw [hm] at h; rw [hk k (.head _) p hm]; exact h
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, _, hk, h => by
    simp only [readSlotKeysRightProd?, bind, Option.bind] at h ⊢
    cases hg : m₁.getTyped? k₁ τ₁ with
    | none => rw [hg] at h; cases h
    | some v₁ =>
      rw [hg] at h; dsimp only at h
      have hg2 : m₂.getTyped? k₁ τ₁ = some v₁ := by
        unfold SlotValMap.getTyped? at hg ⊢
        cases hm : m₁ k₁ with
        | none => rw [hm] at hg; cases hg
        | some p => rw [hm] at hg; rw [hk k₁ (.head _) p hm]; exact hg
      rw [hg2]; dsimp only
      cases hr : readSlotKeysRightProd? ctx m₁ (k₂ :: ks) (τ₂ :: τs) with
      | none => rw [hr] at h; cases h
      | some tl =>
        rw [hr] at h
        rw [readSlotKeysRightProd?_mono (k₂ :: ks) (τ₂ :: τs) tl (fun k hk' => hk k (.tail _ hk')) hr]
        exact h
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h | [_], _ :: _ :: _, _, _, h | _ :: _ :: _, [_], _, _, h => by
    simp [readSlotKeysRightProd?] at h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mkCallDagEdge_scoped {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (prodId consId : AbsId)
    (slotTys : List SymTy) (wirePred : Nat → (τ : SymTy) → ctx.carrier τ → IProp GF) :
    HandoffEdgeScoped (mkCallDagEdge ctx prodId consId slotTys wirePred) := by
  intro m₁ m₂ heq
  dsimp only [mkCallDagEdge, dagCallEdgePred] at heq ⊢
  iintro ⟨%a, %hr, Hw⟩
  iexists a
  isplitr
  · ipureintro
    refine readSlotKeysRightProd?_mono _ slotTys a (fun k hk v hv => ?_) hr
    rw [List.mem_map] at hk
    rcases hk with ⟨i, _, rfl⟩
    exact heq i v hv
  · iexact Hw

/-- All `pipe_ρ → main_ρ` (`remSlotTysFor ρ`) and `main_{r_short} → main_{r_long}`
    (`remEdgeSlotTysFor r_short r_long`) `HandoffEdge`s generated by a single DAG call. -/
noncomputable def callNewEdges {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (info : InferredSigSlots)
    (mainPairs pipePairs : List (RegionVar × AbsId))
    (wirePreds : DagWirePreds T GF Eff pc ctx) : List (HandoffEdge ctx GF) :=
  let pipeEdges := info.outlivesDagOrder.filterMap fun ρ =>
    if info.sig.nestedInnerRegions.contains ρ then
      match lookupDagAbsId? pipePairs ρ, lookupDagAbsId? mainPairs ρ with
      | some id_p, some id_m =>
        some (mkCallDagEdge ctx id_p id_m (info.remSlotTysFor ρ) (wirePreds.pipeOutWire ρ))
      | _, _ => none
    else none
  let outlEdges := info.outlivesDagOrder.flatMap fun r_long =>
    (outlivesChildrenFor info.sig r_long).filterMap fun r_short =>
      match lookupDagAbsId? mainPairs r_short, lookupDagAbsId? mainPairs r_long with
      | some id_s, some id_l =>
        some (mkCallDagEdge ctx id_s id_l (info.remEdgeSlotTysFor r_short r_long)
          (wirePreds.mainOutWire r_short))
      | _, _ => none
  pipeEdges ++ outlEdges

theorem callNewEdges_wf {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (info : InferredSigSlots)
    (mainPairs pipePairs : List (RegionVar × AbsId))
    (wirePreds : DagWirePreds T GF Eff pc ctx)
    (Ω' : SymState)
    (hmain_mem : ∀ ρ id_m, lookupDagAbsId? mainPairs ρ = some id_m →
      ∃ A ∈ Ω'.abs, A.id = id_m)
    (hpipe_mem : ∀ ρ id_p id_m,
      info.sig.nestedInnerRegions.contains ρ = true →
      lookupDagAbsId? pipePairs ρ = some id_p →
      lookupDagAbsId? mainPairs ρ = some id_m →
      ∃ A_m ∈ Ω'.abs, A_m.id = id_m ∧ id_p ∈ A_m.parents)
    (houtl_mem : ∀ r_long r_short id_s id_l,
      r_short ∈ outlivesChildrenFor info.sig r_long →
      lookupDagAbsId? mainPairs r_short = some id_s →
      lookupDagAbsId? mainPairs r_long = some id_l →
      ∃ A_l ∈ Ω'.abs, A_l.id = id_l ∧ id_s ∈ A_l.parents)
    (hpipe_in_mem : ∀ ρ id_p,
      info.sig.nestedInnerRegions.contains ρ = true →
      lookupDagAbsId? pipePairs ρ = some id_p →
      ∃ A_p ∈ Ω'.abs, A_p.id = id_p) :
    HandoffEdgesWF Ω' (callNewEdges ctx info mainPairs pipePairs wirePreds) := by
  intro e he
  simp only [callNewEdges, List.mem_append, List.mem_filterMap, List.mem_flatMap] at he
  rcases he with ⟨ρ, _, hpe⟩ | ⟨r_long, _, r_short, hch, hoe⟩
  · split at hpe <;> try cases hpe
    rename_i hni
    split at hpe <;> try cases hpe
    rename_i id_p id_m hdp hdm
    obtain ⟨A_p, hAp, hAp_id⟩ := hpipe_in_mem ρ id_p hni hdp
    obtain ⟨A_m, hAm, hAm_id, hpar⟩ := hpipe_mem ρ id_p id_m hni hdp hdm
    exact ⟨mkCallDagEdge_scoped ctx id_p id_m _ _, ⟨A_p, hAp, hAp_id⟩, ⟨A_m, hAm, hAm_id, hpar⟩⟩
  · split at hoe <;> try cases hoe
    rename_i id_s id_l hds hdl
    obtain ⟨A_s, hAs, hAs_id⟩ := hmain_mem r_short id_s hds
    obtain ⟨A_l, hAl, hAl_id, hpar⟩ := houtl_mem r_long r_short id_s id_l hch hds hdl
    exact ⟨mkCallDagEdge_scoped ctx id_s id_l _ _, ⟨A_s, hAs, hAs_id⟩, ⟨A_l, hAl, hAl_id, hpar⟩⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Disjointness of `HandoffEdgesWF` across `Ω.pushAbsList As` when extending `edges` with
    `callNewEdges` (all new abstractions have fresh IDs in `Ω`). -/
theorem handoffEdgesWF_pushAbsList_append {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {As : List RegionAbs}
    {edges newEdges : List (HandoffEdge ctx GF)}
    (hwf_old : HandoffEdgesWF Ω edges)
    (hwf_new : HandoffEdgesWF (Ω.pushAbsList As) newEdges) :
    HandoffEdgesWF (Ω.pushAbsList As) (edges ++ newEdges) := by
  intro e he
  rcases List.mem_append.mp he with h1 | h2
  · obtain ⟨hs, ⟨P, hP, hPid⟩, ⟨C, hC, hCid, hpar⟩⟩ := hwf_old e h1
    exact ⟨hs, ⟨P, by simp [SymState.pushAbsList, hP], hPid⟩,
      ⟨C, by simp [SymState.pushAbsList, hC], hCid, hpar⟩⟩
  · exact hwf_new e h2

/-- Exact `inKeys` for `main_ρ` installed by `registerCallBacksAux` (`SemanticsITreeStmts.lean:L2085–2107`). -/
def callMainInSlotKeys (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_out : RegionVar → List AbsProjEntry) (retVal? : Option SymVal) (ρ : RegionVar) (id_m : AbsId) :
    List BackSlotKey :=
  let ni := info.sig.nestedInnerRegions
  let outlChildren := outlivesChildrenFor info.sig
  let mainRetKeys := match retVal? with
    | some v_ret => callDirectMutKeysAt ρ info.sig.output v_ret ++ callProjMutKeysAt ρ info.sig.output v_ret
    | none => (partitionLoanBeforeProj ((A_out ρ).filterMap (inSlotKeyOfEntry? ρ))).map Prod.fst
  let n_ret_nest := (info.sig.output.nestedMutInnerSlotsAt ρ).length
  let n_rem := (info.remSlotTysFor ρ).length
  let mainPipeInKeys :=
    if ni.contains ρ then
      let retNestKeys := match retVal? with
        | some v_ret => callNestedMutInnerKeysAt ρ info.sig.output v_ret
        | none =>
          (((A_out ρ).filterMap (inSlotKeyOfEntry? ρ)).filterMap fun
            | (.proj σ r, _) => some (BackSlotKey.proj σ r)
            | _ => none).take n_ret_nest
      let remKeys := match lookupDagAbsId? pipePairs ρ with
        | some id_p => (List.range n_rem).map (BackSlotKey.edge id_p id_m)
        | none => []
      retNestKeys ++ remKeys
    else []
  let mainOutlInKeys := (outlChildren ρ).flatMap fun r_short =>
    match lookupDagAbsId? mainPairs r_short with
    | some id_s => (List.range (info.remEdgeSlotTysFor r_short ρ).length).map (BackSlotKey.edge id_s id_m)
    | none => []
  mainRetKeys ++ mainPipeInKeys ++ mainOutlInKeys

/-- Exact `outKeys` for `main_ρ` installed by `registerCallBacksAux` (`SemanticsITreeStmts.lean:L2108–2132`). -/
def callMainOutSlotKeys (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in : RegionVar → List AbsProjEntry) (innerOrigin : LLBC.Loan → LLBC.Loan)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal) (ρ : RegionVar) (id_m : AbsId) :
    List BackSlotKey :=
  let regs := info.sig.activeRegions
  let ni := info.sig.nestedInnerRegions
  let outerOf := info.sig.outerRegionsOfInner
  let outlChildren := outlivesChildrenFor info.sig
  let mainBackOutKeys := match argVals? with
    | some argVals =>
      (info.sig.inputs.zip argVals).flatMap (fun (t, v) => callDirectMutKeysAt ρ t v) ++
      (info.sig.inputs.zip argVals).flatMap (fun (t, v) => callProjMutKeysAt ρ t v)
    | none => (partitionLoanBeforeProj ((A_in ρ).filterMap (outSlotKeyOfEntry? ρ))).map Prod.fst
  let mainNestedOutKeys :=
    if ni.contains ρ then
      match argVals? with
      | some argVals => (info.sig.inputs.zip argVals).flatMap (fun (t, v) => callNestedMutInnerKeysAt ρ t v)
      | none => []
    else []
  let mainOuterToPipeKeys := (ni.filter (fun ρ_in => (outerOf ρ_in).contains ρ)).flatMap fun ρ_in =>
    match retVal? with
    | some v_ret => callOuterToPipeKeysAt innerOrigin ρ ρ_in info.sig.output v_ret
    | none =>
      match lookupDagAbsId? pipePairs ρ_in with
      | some id_p_in =>
        (List.range (info.sig.output.dagOuterEdgeSlotTysFor ρ ρ_in).length).map
          (BackSlotKey.edge id_m id_p_in)
      | none => []
  let mainOutlEdgeKeys := (regs.filter (fun r_long => (outlChildren r_long).contains ρ)).flatMap fun r_long =>
    match lookupDagAbsId? mainPairs r_long with
    | some id_l => (List.range (info.remEdgeSlotTysFor ρ r_long).length).map (BackSlotKey.edge id_m id_l)
    | none => []
  mainBackOutKeys ++ mainNestedOutKeys ++ mainOuterToPipeKeys ++ mainOutlEdgeKeys

/-- Exact `inKeys` for `pipe_ρ` installed by `registerCallBacksAux` (`SemanticsITreeStmts.lean:L2146–2158`). -/
def callPipeInSlotKeys (info : InferredSigSlots) (mainPairs : List (RegionVar × AbsId))
    (P_in : RegionVar → List AbsProjEntry) (innerOrigin : LLBC.Loan → LLBC.Loan)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal) (ρ : RegionVar) (id_p : AbsId) :
    List BackSlotKey :=
  let regs := info.sig.activeRegions
  let outerOf := info.sig.outerRegionsOfInner
  let pipeArgKeys := match argVals? with
    | some argVals => (info.sig.inputs.zip argVals).flatMap (fun (t, v) => callPipeArgKeysAt innerOrigin ρ t v)
    | none => ((P_in ρ).filterMap (inSlotKeyOfEntry? ρ)).map Prod.fst
  let pipeOuterInKeys := ((outerOf ρ).filter (regs.contains ·)).flatMap fun ρ' =>
    match retVal? with
    | some v_ret => callOuterToPipeKeysAt innerOrigin ρ' ρ info.sig.output v_ret
    | none =>
      match lookupDagAbsId? mainPairs ρ' with
      | some id_m_p =>
        (List.range (info.sig.output.dagOuterEdgeSlotTysFor ρ' ρ).length).map
          (BackSlotKey.edge id_m_p id_p)
      | none => []
  pipeArgKeys ++ pipeOuterInKeys

/-- Exact `outKeys` for `pipe_ρ` installed by `registerCallBacksAux` (`SemanticsITreeStmts.lean:L2159–2164`). -/
def callPipeOutSlotKeys (info : InferredSigSlots)
    (innerOrigin : LLBC.Loan → LLBC.Loan) (retVal? : Option SymVal)
    (ρ : RegionVar) (id_p id_m : AbsId) : List BackSlotKey :=
  let n_ret_nest := (info.sig.output.nestedMutInnerSlotsAt ρ).length
  let n_rem := (info.remSlotTysFor ρ).length
  let pipeRetNestKeys := match retVal? with
    | some v_ret => callPipeOutKeysAt innerOrigin ρ info.sig.output v_ret
    | none => (List.range n_ret_nest).map (BackSlotKey.edge id_p id_p)
  pipeRetNestKeys ++ (List.range n_rem).map (BackSlotKey.edge id_p id_m)

/-- Single-region step of `registerCallBacksAux` (`regs = [ρ]`): computes exact `backs id_m` and
    (when `nestedInnerRegions.contains ρ`) `backs id_p` in terms of `callMain*SlotKeys` &
    `callPipe*SlotKeys`. -/
theorem registerCallBacksAux_single_backs_eq
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal)
    (ρ : RegionVar) (br : BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ρ ctx.adtMap)
    (env : SymExecEnv ctx) (id_m : AbsId) (hdm : lookupDagAbsId? mainPairs ρ = some id_m) :
    (∀ (hni : info.sig.nestedInnerRegions.contains ρ = false),
      let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
          (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
        cast (by dsimp only [BackRegionClosure]; simp only [hni, Bool.false_eq_true, ↓reduceIte]) br
      (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? [ρ] br env).backs id_m =
        makeCallBack ctx
          (callMainInSlotKeys info mainPairs pipePairs A_out retVal? ρ id_m)
          (callMainOutSlotKeys info mainPairs pipePairs A_in env.innerOrigin argVals? retVal? ρ id_m)
          (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) cl) ∧
    (∀ (hni : info.sig.nestedInnerRegions.contains ρ = true),
      let p : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) ctx.adtMap ×
          BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
        cast (by dsimp only [BackRegionClosure]; simp only [hni, ↓reduceIte]) br
      (∀ (id_p : AbsId), lookupDagAbsId? pipePairs ρ = some id_p → id_p ≠ id_m →
        (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? [ρ] br env).backs id_m =
          makeCallBack ctx
            (callMainInSlotKeys info mainPairs pipePairs A_out retVal? ρ id_m)
            (callMainOutSlotKeys info mainPairs pipePairs A_in env.innerOrigin argVals? retVal? ρ id_m)
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) p.2 ∧
        (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? [ρ] br env).backs id_p =
          makeCallBack ctx
            (callPipeInSlotKeys info mainPairs P_in env.innerOrigin argVals? retVal? ρ id_p)
            (callPipeOutSlotKeys info env.innerOrigin retVal? ρ id_p id_m)
            (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) p.1)) := by
  refine ⟨fun hni => ?_, fun hni id_p hdp hne => ?_⟩
  · rw [registerCallBacksAux.eq_def]; dsimp only; rw [hdm]
    unfold callMainInSlotKeys callMainOutSlotKeys
    simp only [hni, Bool.false_eq_true, ↓reduceDIte, SymExecEnv.insertBack, beq_self_eq_true, ↓reduceIte]
    rfl
  · rw [registerCallBacksAux.eq_def]; dsimp only; rw [hdm]
    simp only [hni, ↓reduceDIte]
    rw [hdp]
    refine ⟨?_, ?_⟩
    · unfold callMainInSlotKeys callMainOutSlotKeys
      simp only [hni, hdp, SymExecEnv.insertBack, beq_false_of_ne hne.symm, Bool.false_eq_true,
        ↓reduceIte, beq_self_eq_true]
      rfl
    · simp only [SymExecEnv.insertBack, beq_self_eq_true, ↓reduceIte]
      rfl

/-- Lift `MainBackClosureSpec` into `OwnAbsDagEntry` via `OwnAbsDagEntry_of_makeCallBack` (`M63` §1). -/
theorem callDag_ownAbsDagEntry_main
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (ectx' : EdgeResCtx ctx GF)
    (env_call : SymExecEnv ctx) (edges' : List (HandoffEdge ctx GF))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (ρ : RegionVar) (A_m : RegionAbs) (fs_m : List AbsEntryFrac)
    (inKeys outKeys : List BackSlotKey)
    (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
      (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap)
    (hlen : A_m.entries.length = fs_m.length)
    (hlen_out : outKeys.length = (mainOutSlotTysAt info ρ).length)
    (hsub_out : ∀ k, (∀ p c i, k ≠ .edge p c i) → k ∈ outKeys →
      k ∈ (absOutKeys A_m ++ ectx'.outWiresOf A_m.id).map Prod.fst)
    (hedge_out : ∀ p c i, .edge p c i ∈ outKeys → p = A_m.id)
    (hback : env_call.backs A_m.id =
      makeCallBack ctx inKeys outKeys (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) cl)
    (hin_pack : ∀ m_in, InterpAbsInEntries env ctx bridge L γt slotRes U m_in A_m.entries -∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx'.inWiresOf A_m.id) m_in -∗
      ([∗list] pid ∈ A_m.parents, ectx'.edgeRes pid A_m.id m_in) -∗
      ([∗list] p ∈ edgesExtraIn edges' A_m.id, p.2 m_in) -∗
      ∃ a_in : rightProdType ((mainInSlotTysAt info ρ).map ctx.carrier),
        ⌜readSlotKeysRightProd? ctx m_in inKeys (mainInSlotTysAt info ρ) = some a_in⌝ ∗
        OwnMainSlotTuple env ctx bridge opaqueSpec γt ρ
          (info.sig.output.directMutSlotTysAt ρ).length
          (info.sig.output.projMutSlotTysAt ρ).length
          (if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutInnerSlotsAt ρ else []).length
          (info.sig.output.projMutOrigAdtTysAt ρ)
          (if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutOrigInnerTysAt ρ else [])
          (retCur.mutBinds ρ) (retCur.projMutBinds ρ)
          (retCur.nestedMutBinds ρ) (retCur.nestedProjMutBinds ρ)
          (wirePreds.mainInWire ρ) (unpackRightProd ctx (mainInSlotTysAt info ρ) a_in))
    (hout_unpack : ∀ a_out m_out,
      ⌜writeSlotKeysRightProd ctx (SlotValMap.empty ctx) outKeys (mainOutSlotTysAt info ρ) a_out = some m_out⌝ -∗
      NaPool γt (↑unsyncN) -∗
      OwnMainSlotTuple env ctx bridge opaqueSpec γt ρ
        (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length
        (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length
        (if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []).length
        (info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt ρ))
        (if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ) else [])
        (binds.mutBinds ρ) (binds.projMutBinds ρ)
        (binds.nestedMutBinds ρ) (binds.nestedProjMutBinds ρ)
        (wirePreds.mainOutWire ρ) (unpackRightProd ctx (mainOutSlotTysAt info ρ) a_out)
        (fun r => binds.shrBinds r ++ retCur.shrBinds r) wirePreds.nestedInTicket -∗
      |={⊤}=>
        NaPool γt (↑unsyncN) ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A_m.entries fs_m ∗
        WireSlotBag env ctx bridge L γt slotRes U (ectx'.outWiresOf A_m.id) m_out ∗
        ([∗list] cid ∈ ectx'.consumers A_m.id, ectx'.edgeRes A_m.id cid m_out) ∗
        ([∗list] p ∈ edgesExtraOut edges' A_m.id, p.2 m_out)) :
    MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ cl ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env_call edges' A_m fs_m := by
  iintro Hmain
  iapply (OwnAbsDagEntry_of_makeCallBack env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx' env_call
    edges' A_m fs_m inKeys outKeys (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) cl
    (fun a_in =>
      OwnMainSlotTuple env ctx bridge opaqueSpec γt ρ
        (info.sig.output.directMutSlotTysAt ρ).length
        (info.sig.output.projMutSlotTysAt ρ).length
        (if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutInnerSlotsAt ρ else []).length
        (info.sig.output.projMutOrigAdtTysAt ρ)
        (if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutOrigInnerTysAt ρ else [])
        (retCur.mutBinds ρ) (retCur.projMutBinds ρ)
        (retCur.nestedMutBinds ρ) (retCur.nestedProjMutBinds ρ)
        (wirePreds.mainInWire ρ) (unpackRightProd ctx (mainInSlotTysAt info ρ) a_in))
    (fun a_out =>
      OwnMainSlotTuple env ctx bridge opaqueSpec γt ρ
        (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length
        (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length
        (if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []).length
        (info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt ρ))
        (if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt ρ) else [])
        (binds.mutBinds ρ) (binds.projMutBinds ρ)
        (binds.nestedMutBinds ρ) (binds.nestedProjMutBinds ρ)
        (wirePreds.mainOutWire ρ) (unpackRightProd ctx (mainOutSlotTysAt info ρ) a_out)
        (fun r => binds.shrBinds r ++ retCur.shrBinds r) wirePreds.nestedInTicket)
    (MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ cl)
    iprop(emp) hlen hlen_out hsub_out hedge_out hback hin_pack
    (fun a_out m_out => by
      iintro %hw _ Hpool Hout
      iapply (hout_unpack a_out m_out) $$ [] Hpool Hout
      ipureintro; exact hw)
    (fun TermPost' a_in Ψ_cl => by
      unfold MainBackClosureSpec
      iintro Hspec Hpool Hin Hwp
      ihave Hgo := Hspec $$ %TermPost' %a_in %Ψ_cl Hpool Hin Hwp
      imod Hgo with ⟨%a_out, Hpool', Hout, Hψ⟩
      imodintro; iexists a_out
      iframe Hpool' Hout Hψ))
  iexact Hmain

/-- Lift `PipeBackClosureSpec` into `OwnAbsDagEntry` via `OwnAbsDagEntry_of_makeCallBack` (`M63` §1),
    forwarding wire slots directly via `dagCallEdgePred_of_write_slice` (`remSlotTysFor ρ`). -/
theorem callDag_ownAbsDagEntry_pipe
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (ectx' : EdgeResCtx ctx GF)
    (env_call : SymExecEnv ctx) (edges' : List (HandoffEdge ctx GF))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (ρ : RegionVar) (A_p : RegionAbs) (fs_p : List AbsEntryFrac)
    (inKeys outKeys : List BackSlotKey)
    (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
      (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) ctx.adtMap)
    (hlen : A_p.entries.length = fs_p.length)
    (hlen_out : outKeys.length = (pipeOutSlotTysAt info ρ).length)
    (hsub_out : ∀ k, (∀ p c i, k ≠ .edge p c i) → k ∈ outKeys →
      k ∈ (absOutKeys A_p ++ ectx'.outWiresOf A_p.id).map Prod.fst)
    (hedge_out : ∀ p c i, .edge p c i ∈ outKeys → p = A_p.id)
    (hback : env_call.backs A_p.id =
      makeCallBack ctx inKeys outKeys (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) cl)
    (hin_pack : ∀ m_in, InterpAbsInEntries env ctx bridge L γt slotRes U m_in A_p.entries -∗
      WireSlotBag env ctx bridge L γt slotRes U (ectx'.inWiresOf A_p.id) m_in -∗
      ([∗list] pid ∈ A_p.parents, ectx'.edgeRes pid A_p.id m_in) -∗
      ([∗list] p ∈ edgesExtraIn edges' A_p.id, p.2 m_in) -∗
      ∃ a_in : rightProdType ((pipeInSlotTysAt info ρ).map ctx.carrier),
        ⌜readSlotKeysRightProd? ctx m_in inKeys (pipeInSlotTysAt info ρ) = some a_in⌝ ∗
        OwnPipeInNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ
          (collectOuterMutLoansForInnerList ctx opaqueSpec γt ρ false info.sig.inputs
            (unpackRightProd ctx info.sig.inputs binds.a_args) binds.toCursor).1
          (binds.nestedProjMutBinds ρ)
          ((unpackRightProd ctx (pipeInSlotTysAt info ρ) a_in).take
            (info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)).length)
          (fun r => binds.shrBinds r ++ retCur.shrBinds r) ∗
        ([∗list] k ↦ p ∈ (unpackRightProd ctx (pipeInSlotTysAt info ρ) a_in).drop
            (info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)).length,
          wirePreds.pipeInWire ρ k p.1 p.2))
    (hout_unpack : ∀ a_out m_out,
      ⌜writeSlotKeysRightProd ctx (SlotValMap.empty ctx) outKeys (pipeOutSlotTysAt info ρ) a_out = some m_out⌝ -∗
      NaPool γt (↑unsyncN) -∗
      OwnPipeOutNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ 0
        (info.sig.output.nestedMutOrigInnerTysAt ρ) (retCur.nestedProjMutBinds ρ)
        ((unpackRightProd ctx (pipeOutSlotTysAt info ρ) a_out).take
          (info.sig.output.nestedMutInnerSlotsAt ρ).length)
        (fun r => binds.shrBinds r ++ retCur.shrBinds r) -∗
      ([∗list] k ↦ p ∈ (unpackRightProd ctx (pipeOutSlotTysAt info ρ) a_out).drop
          (info.sig.output.nestedMutInnerSlotsAt ρ).length,
        wirePreds.pipeOutWire ρ k p.1 p.2) -∗
      |={⊤}=>
        NaPool γt (↑unsyncN) ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A_p.entries fs_p ∗
        WireSlotBag env ctx bridge L γt slotRes U (ectx'.outWiresOf A_p.id) m_out ∗
        ([∗list] cid ∈ ectx'.consumers A_p.id, ectx'.edgeRes A_p.id cid m_out) ∗
        ([∗list] p ∈ edgesExtraOut edges' A_p.id, p.2 m_out)) :
    PipeBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ cl ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env_call edges' A_p fs_p := by
  iintro Hpipe
  iapply (OwnAbsDagEntry_of_makeCallBack env ctx bridge MSpecs L Γ Γ_symB S γt slotRes ectx' env_call
    edges' A_p fs_p inKeys outKeys (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) cl
    (fun a_in =>
      iprop(OwnPipeInNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ
          (collectOuterMutLoansForInnerList ctx opaqueSpec γt ρ false info.sig.inputs
            (unpackRightProd ctx info.sig.inputs binds.a_args) binds.toCursor).1
          (binds.nestedProjMutBinds ρ)
          ((unpackRightProd ctx (pipeInSlotTysAt info ρ) a_in).take
            (info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)).length)
          (fun r => binds.shrBinds r ++ retCur.shrBinds r) ∗
        ([∗list] k ↦ p ∈ (unpackRightProd ctx (pipeInSlotTysAt info ρ) a_in).drop
            (info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)).length,
          wirePreds.pipeInWire ρ k p.1 p.2)))
    (fun a_out =>
      iprop(OwnPipeOutNestedSlots env ctx bridge opaqueSpec wirePreds γt ρ 0
          (info.sig.output.nestedMutOrigInnerTysAt ρ) (retCur.nestedProjMutBinds ρ)
          ((unpackRightProd ctx (pipeOutSlotTysAt info ρ) a_out).take
            (info.sig.output.nestedMutInnerSlotsAt ρ).length)
          (fun r => binds.shrBinds r ++ retCur.shrBinds r) ∗
        ([∗list] k ↦ p ∈ (unpackRightProd ctx (pipeOutSlotTysAt info ρ) a_out).drop
            (info.sig.output.nestedMutInnerSlotsAt ρ).length,
          wirePreds.pipeOutWire ρ k p.1 p.2)))
    (PipeBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ cl)
    iprop(emp) hlen hlen_out hsub_out hedge_out hback
    (fun m_in => by
      iintro Hin Hwin Hpar HexIn
      icases hin_pack m_in $$ Hin Hwin Hpar HexIn with ⟨%a_in, %hread, Hn, Hw⟩
      iexists a_in; isplitr; · ipureintro; exact hread
      iframe Hn Hw)
    (fun a_out m_out => by
      iintro %hw _ Hpool ⟨Hn, Hw⟩
      iapply (hout_unpack a_out m_out) $$ [] Hpool Hn Hw
      ipureintro; exact hw)
    (fun TermPost' a_in Ψ_cl => by
      unfold PipeBackClosureSpec
      iintro Hspec Hpool ⟨Hn, Hw⟩ Hwp
      ihave Hgo := Hspec $$ %TermPost' %a_in %Ψ_cl Hpool Hn Hw Hwp
      imod Hgo with ⟨%a_out, Hpool', Hn', Hw', Hψ⟩
      imodintro; iexists a_out
      iframe Hpool' Hn' Hw' Hψ))
  iexact Hpipe

omit [LLBCBaseGS GF] in
/-- Package a DAG wire edge directly from `writeSlotKeysRightProd` output using
    `dagCallEdgePred_of_write_slice` (`OwnStateDagCombinators.lean:L1125`). -/
theorem callDag_edge_of_write_slice {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {m m' : SlotValMap ctx}
    {ks : List BackSlotKey} {τs : List SymTy} {a : rightProdType (τs.map ctx.carrier)}
    (hnd : ks.Nodup) (hlen : ks.length = τs.length)
    (hw : writeSlotKeysRightProd ctx m ks τs a = some m')
    (prodId consId : AbsId) (off : Nat) (slotTys : List SymTy)
    (wirePred : Nat → (τ : SymTy) → ctx.carrier τ → IProp GF)
    (hks_slice : (ks.drop off).take slotTys.length = (List.range slotTys.length).map (BackSlotKey.edge prodId consId))
    (hτs_slice : (τs.drop off).take slotTys.length = slotTys) :
    ([∗list] k ↦ p ∈ ((unpackRightProd ctx τs a).drop off).take slotTys.length, wirePred k p.1 p.2) ⊢@{IProp GF}
      (mkCallDagEdge ctx prodId consId slotTys wirePred).pred m' :=
  dagCallEdgePred_of_write_slice hnd hlen hw prodId consId off slotTys wirePred hks_slice hτs_slice

/-- Per-region DAG callback installation bundle (`CallDagRegionPack`) capturing the exact lockstep
    `MainBackClosureSpec` & `PipeBackClosureSpec` → `OwnAbsDagEntry` lifting obligations along `regs`. -/
structure CallDagRegionPack
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (ectx' : EdgeResCtx ctx GF)
    (env_call : SymExecEnv ctx) (edges' : List (HandoffEdge ctx GF))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (pipeEntries mainEntries : RegionVar → List AbsProjEntry)
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (F_abs' : AbsId → List AbsEntryFrac) (ρ : RegionVar) : Type 2 where
  buildMain :
    let ni := info.sig.nestedInnerRegions
    let outlChildren := outlivesChildrenFor info.sig
    let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
    let mainOutlParents := (outlChildren ρ).filterMap (lookupDagAbsId? mainPairs)
    let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
    let A_m : RegionAbs :=
      { id := id_main, regions := [ρ]
        parents := if ni.contains ρ then id_pipe :: mainOutlParents else mainOutlParents
        entries := mainEntries ρ, canEnd := true }
    ∀ (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
        (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap),
      MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ cl -∗
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env_call edges' A_m (F_abs' id_main)
  buildPipe :
    info.sig.nestedInnerRegions.contains ρ = true →
      let regs := info.sig.activeRegions
      let outerOf := info.sig.outerRegionsOfInner
      let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
      let pipeParents := ((outerOf ρ).filter (regs.contains ·)).filterMap (lookupDagAbsId? mainPairs)
      let A_p : RegionAbs :=
        { id := id_pipe, regions := [ρ], parents := pipeParents, entries := pipeEntries ρ, canEnd := true }
      ∀ (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
          (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) ctx.adtMap),
        PipeBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ cl -∗
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env_call edges' A_p (F_abs' id_pipe)

/-- Region-list slice of `buildDagAbsList` used by structural lockstep induction over `regs`. -/
def buildDagAbsListAux (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (pipeEntries mainEntries : RegionVar → List AbsProjEntry) (canEnd : Bool)
    (regs : List RegionVar) : List RegionAbs :=
  let aRegs := info.sig.activeRegions; let ni := info.sig.nestedInnerRegions
  let outerOf := info.sig.outerRegionsOfInner; let outlChildren := outlivesChildrenFor info.sig
  regs.flatMap fun ρ =>
    let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
    let mainOutlParents := (outlChildren ρ).filterMap (lookupDagAbsId? mainPairs)
    if ni.contains ρ then
      let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
      let pipeParents := ((outerOf ρ).filter (aRegs.contains ·)).filterMap (lookupDagAbsId? mainPairs)
      [ { id := id_pipe, regions := [ρ], parents := pipeParents, entries := pipeEntries ρ, canEnd := canEnd },
        { id := id_main, regions := [ρ], parents := id_pipe :: mainOutlParents, entries := mainEntries ρ, canEnd := canEnd } ]
    else [ { id := id_main, regions := [ρ], parents := mainOutlParents, entries := mainEntries ρ, canEnd := canEnd } ]

theorem buildDagAbsListAux_eq_buildDagAbsList
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (pipeEntries mainEntries : RegionVar → List AbsProjEntry) (canEnd : Bool) :
    buildDagAbsListAux info mainPairs pipePairs pipeEntries mainEntries canEnd info.outlivesDagOrder =
      buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries canEnd := rfl

/-- Lockstep structural induction over `regs` converting `BackTupleSpecAux ... regs backs`
    into `[∗list] A ∈ buildDagAbsListAux ... true regs, OwnAbsDagEntry ... A (F_abs' A.id)`. -/
theorem buildDagAbsList_ownAbsDagEntries
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (ectx' : EdgeResCtx ctx GF)
    (env_call : SymExecEnv ctx) (edges' : List (HandoffEdge ctx GF))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (pipeEntries mainEntries : RegionVar → List AbsProjEntry)
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (F_abs' : AbsId → List AbsEntryFrac)
    (packs : ∀ ρ, CallDagRegionPack env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx'
      env_call edges' opaqueSpec TermPost info mainPairs pipePairs pipeEntries mainEntries
      binds retCur wirePreds F_abs' ρ) :
    ∀ (regs : List RegionVar)
      (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap))),
      BackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt regs backs ⊢@{IProp GF}
        [∗list] A ∈ buildDagAbsListAux info mainPairs pipePairs pipeEntries mainEntries true regs,
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env_call edges' A (F_abs' A.id)
  | [], _ => by
    rw [BackTupleSpecAux.eq_def]
    simp only [buildDagAbsListAux, List.flatMap_nil]
    iintro _
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
    itrivial
  | [ρ], br => by
    rw [BackTupleSpecAux.eq_def]
    by_cases hni : info.sig.nestedInnerRegions.contains ρ = true
    · simp only [buildDagAbsListAux, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hni, ↓reduceDIte, ↓reduceIte]
      let p : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) ctx.adtMap ×
          BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
        cast (by dsimp only [List.map, rightProdType, BackRegionClosure]; simp only [hni, ↓reduceIte]) br
      iintro ⟨Hpipe, Hmain⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hpipe]
      · iapply ((packs ρ).buildPipe hni p.1); iexact Hpipe
      · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
        have hmain := (packs ρ).buildMain p.2
        simp only [hni, ↓reduceIte] at hmain
        iapply hmain; iexact Hmain
    · have hni_f : info.sig.nestedInnerRegions.contains ρ = false := Bool.eq_false_iff.mpr hni
      simp only [buildDagAbsListAux, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hni_f, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
          (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
        cast (by dsimp only [List.map, rightProdType, BackRegionClosure]; simp only [hni_f, Bool.false_eq_true, ↓reduceIte]) br
      iintro Hmain
      iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
      have hmain := (packs ρ).buildMain cl
      simp only [hni_f, Bool.false_eq_true, ↓reduceIte] at hmain
      iapply hmain; iexact Hmain
  | ρ₁ :: ρ₂ :: rest, (br₁, tl) => by
    rw [BackTupleSpecAux.eq_def]
    iintro ⟨Hhd, Htl⟩
    have hflat : buildDagAbsListAux info mainPairs pipePairs pipeEntries mainEntries true (ρ₁ :: ρ₂ :: rest) =
        buildDagAbsListAux info mainPairs pipePairs pipeEntries mainEntries true [ρ₁] ++
        buildDagAbsListAux info mainPairs pipePairs pipeEntries mainEntries true (ρ₂ :: rest) := by
      simp [buildDagAbsListAux]
    rw [hflat]
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hhd]
    · iapply (buildDagAbsList_ownAbsDagEntries env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx'
        env_call edges' opaqueSpec TermPost info mainPairs pipePairs pipeEntries mainEntries
        binds retCur wirePreds F_abs' packs [ρ₁] br₁)
      iexact Hhd
    · iapply (buildDagAbsList_ownAbsDagEntries env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx'
        env_call edges' opaqueSpec TermPost info mainPairs pipePairs pipeEntries mainEntries
        binds retCur wirePreds F_abs' packs (ρ₂ :: rest) tl)
      iexact Htl
termination_by regs _ => regs.length

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem callDag_bigSepL_congr {α : Type} (xs : List α) (Φ Ψ : α → IProp GF)
    (h : ∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) :
    ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    iintro ⟨Hx, Hxs⟩
    isplitl [Hx]
    · iapply (h x (.head _)) $$ Hx
    · iapply (ih fun y hy => h y (.tail _ hy)) $$ Hxs

/-- Batch push of `As : List RegionAbs` into `InterpAbsShrDag`, matching `call_ownAbsShrDag_pushCallDag`. -/
theorem callDag_interpAbsShrDag_pushAbsList
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)}
    {F_abs : AbsId → List AbsEntryFrac} {Ω : SymState} (As : List RegionAbs)
    (hfr_eq : ∀ aid, Ω.AbsIdFresh aid → (∀ A ∈ As, A.id ≠ aid) → shrReqs' aid = [])
    (hB_eq : ∀ B ∈ Ω.abs, shrReqs' B.id = shrReqs B.id)
    (hnd_new : ((As.flatMap fun A => shrReqs' A.id).map Prod.fst).Nodup)
    (hdisj_old : ∀ A ∈ As, ∀ p ∈ shrReqs' A.id, ∀ B ∈ Ω.abs, ∀ q ∈ shrReqs B.id, p.1 ≠ q.1)
    (hmem_new : ∀ A ∈ As, ∀ p ∈ shrReqs' A.id, ∃ snap, .loanShr p.1 snap ∈ A.entries) :
    InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω -∗
    ([∗list] A ∈ As, OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs' A.id) A (F_abs A.id)) -∗
    InterpAbsShrDag env L Γ Γ_symB S γt shrReqs' F_abs (Ω.pushAbsList As) := by
  unfold InterpAbsShrDag
  iintro ⟨%⟨hnd, hmem, _⟩, Hlist⟩ HAs
  have hfm_aux : ∀ (xs : List RegionAbs),
      (∀ B ∈ xs, shrReqs' B.id = shrReqs B.id) →
      (xs.flatMap fun B => shrReqs' B.id) = xs.flatMap fun B => shrReqs B.id := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.flatMap_cons, hxs B (.head _), ih (fun X hX => hxs X (.tail _ hX))]
  have hfm_old := hfm_aux Ω.abs hB_eq
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · simp only [SymState.pushAbsList, List.flatMap_append, List.map_append, hfm_old]
      refine List.nodup_append.mpr ⟨hnd, hnd_new, fun ℓ₁ h1 ℓ₂ h2 heq => ?_⟩
      subst heq
      rw [List.mem_map] at h1 h2
      rcases h1 with ⟨q, hq, hqeq⟩
      rcases h2 with ⟨p, hp, rfl⟩
      rw [List.mem_flatMap] at hq hp
      rcases hq with ⟨B, hB, hqB⟩
      rcases hp with ⟨A, hA, hpA⟩
      exact absurd hqeq.symm (hdisj_old A hA p hpA B hB q hqB)
    · intro B hB p hp
      simp only [SymState.pushAbsList, List.mem_append] at hB
      rcases hB with hB | hB
      · rw [hB_eq B hB] at hp; exact hmem B hB p hp
      · exact hmem_new B hB p hp
    · intro aid haid
      exact hfr_eq aid (fun ⟨B, hB, hid⟩ => haid ⟨B, by simp [SymState.pushAbsList, hB], hid⟩)
        (fun A hA heq => haid ⟨A, by simp [SymState.pushAbsList, hA], heq⟩)
  · simp only [SymState.pushAbsList]
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hlist]
    · ihave Hlist' := callDag_bigSepL_congr Ω.abs
        (fun B => OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs B.id) B (F_abs B.id))
        (fun B => OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs' B.id) B (F_abs B.id))
        (fun B hB => by rw [hB_eq B hB]) $$ Hlist
      iexact Hlist'
    · iexact HAs

/-- Install `ShrReturnWands` across callee `As` into `InterpAbsShrDag` via `callDag_interpAbsShrDag_pushAbsList`. -/
theorem call_ownAbsShrDag_pushCallDag
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (_ctx : PolyTyCtx Eff krate fd)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc} {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc _ctx info) (retCur : CallBindCursor T GF Eff pc)
    {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)}
    {F_abs : AbsId → List AbsEntryFrac} {Ω : SymState} (As : List RegionAbs)
    (hfr_eq : ∀ aid, Ω.AbsIdFresh aid → (∀ A ∈ As, A.id ≠ aid) → shrReqs' aid = [])
    (hB_eq : ∀ B ∈ Ω.abs, shrReqs' B.id = shrReqs B.id)
    (hnd_new : ((As.flatMap fun A => shrReqs' A.id).map Prod.fst).Nodup)
    (hdisj_old : ∀ A ∈ As, ∀ p ∈ shrReqs' A.id, ∀ B ∈ Ω.abs, ∀ q ∈ shrReqs B.id, p.1 ≠ q.1)
    (hmem_new : ∀ A ∈ As, ∀ p ∈ shrReqs' A.id, ∃ snap, .loanShr p.1 snap ∈ A.entries)
    (hwands : ShrReturnWands opaqueSpec binds retCur γt ⊢@{IProp GF}
      [∗list] A ∈ As, OwnAbsShrEntry env L Γ Γ_symB S γt (shrReqs' A.id) A (F_abs A.id)) :
    InterpAbsShrDag env L Γ Γ_symB S γt shrReqs F_abs Ω -∗
    ShrReturnWands opaqueSpec binds retCur γt -∗
    InterpAbsShrDag env L Γ Γ_symB S γt shrReqs' F_abs (Ω.pushAbsList As) := by
  iintro HshrDag Hw
  iapply (callDag_interpAbsShrDag_pushAbsList As hfr_eq hB_eq hnd_new hdisj_old hmem_new) $$ HshrDag
  iapply hwands; iexact Hw

/-- Full inductive `registerCallBacks` → `InterpAbsDag` lifting theorem (`M63` §1):
    walks `info.outlivesDagOrder` in lockstep with `registerCallBacksAux`, `BackTupleSpecAux`,
    and `buildDagAbsList`, constructing `OwnAbsDagEntry` for every `main_ρ` and `pipe_ρ` via
    `CallDagRegionPack` (`OwnAbsDagEntry_of_makeCallBack`) and pushing them into `InterpAbsDag`
    via `InterpAbsDag_pushAbsList`. -/
theorem registerCallBacks_interpAbsDag
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (ectx ectx' : EdgeResCtx ctx GF)
    (env_mint : SymExecEnv ctx) (edges edges' : List (HandoffEdge ctx GF))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out pipeEntries mainEntries : RegionVar → List AbsProjEntry)
    (argVals : List SymVal) (v_ret : SymVal)
    (backs : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap)
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (F_abs F_abs' : AbsId → List AbsEntryFrac)
    (Ω_args : SymState)
    (hbacks_ne : ∀ aid, (Ω_args.pushAbsList (buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries true)).AbsIdFresh aid →
      (registerCallBacks ctx info mainPairs pipePairs A_in P_in A_out P_out backs env_mint
        (some argVals) (some v_ret)).backs aid = fun _ => pure (SlotValMap.empty ctx))
    (hpres_F : ∀ B ∈ Ω_args.abs, F_abs' B.id = F_abs B.id)
    (hwf_c' : EdgeResCtxWF (Ω_args.pushAbsList (buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries true)) ectx')
    (hwf_e' : HandoffEdgesWF (Ω_args.pushAbsList (buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries true)) edges')
    (hcoh' : ProjSlotTyCoherent (Ω_args.pushAbsList (buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries true)))
    (hmut' : MutLoanSlotTyCoherent env L U (Ω_args.pushAbsList (buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries true)))
    (hsr' : SlotResEraseCoherent ctx slotRes L U (· ∈ (Ω_args.pushAbsList (buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries true)).allLoans))
    (hio' : ∀ ℓ ∈ (Ω_args.pushAbsList (buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries true)).allLoans,
      (registerCallBacks ctx info mainPairs pipePairs A_in P_in A_out P_out backs env_mint
        (some argVals) (some v_ret)).innerOrigin ℓ ∈
      (registerCallBacks ctx info mainPairs pipePairs A_in P_in A_out P_out backs env_mint
        (some argVals) (some v_ret)).usedOrigins)
    (hwire_u' : ∀ B ∈ (Ω_args.pushAbsList (buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries true)).abs, ∀ o r τ,
      (o, r, τ) ∈ ectx'.innerIn B.id ++ ectx'.innerOut B.id ++ ectx'.outerPipeIn B.id ++ ectx'.outerPipeOut B.id →
      o ∈ (registerCallBacks ctx info mainPairs pipePairs A_in P_in A_out P_out backs env_mint
        (some argVals) (some v_ret)).usedOrigins)
    (hret_u' : ∀ B ∈ (Ω_args.pushAbsList (buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries true)).abs,
      ∀ k ∈ ectx'.retiredWires B.id, ∀ o r, (k = .loanInner o r ∨ k = .outerToPipe o r) →
      o ∈ (registerCallBacks ctx info mainPairs pipePairs A_in P_in A_out P_out backs env_mint
        (some argVals) (some v_ret)).usedOrigins)
    (hpres_old : ∀ B ∈ Ω_args.abs,
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_mint edges B (F_abs B.id) ⊢@{IProp GF}
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx'
          (registerCallBacks ctx info mainPairs pipePairs A_in P_in A_out P_out backs env_mint
            (some argVals) (some v_ret)) edges' B (F_abs' B.id))
    (packs : ∀ ρ, CallDagRegionPack env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx'
      (registerCallBacks ctx info mainPairs pipePairs A_in P_in A_out P_out backs env_mint
        (some argVals) (some v_ret))
      edges' opaqueSpec TermPost info mainPairs pipePairs pipeEntries mainEntries
      binds retCur wirePreds F_abs' ρ) :
    let As := buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries true
    let env_call := registerCallBacks ctx info mainPairs pipePairs A_in P_in A_out P_out backs
      env_mint (some argVals) (some v_ret)
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω_args env_mint -∗
    BackTupleSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt backs -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' edges' F_abs'
      (Ω_args.pushAbsList As) env_call := by
  intro As env_call
  iintro Hdag Hbacks
  ihave Hdag' := (InterpAbsDag_congr_F_len (F_abs₁ := F_abs) (F_abs₂ := F_abs')
    (fun B hB => by rw [hpres_F B hB])).1 $$ Hdag
  iapply (InterpAbsDag_pushAbsList (F_abs := F_abs')
    hwf_c' hwf_e' hcoh' hmut' hsr' hbacks_ne hio' hwire_u' hret_u'
    (fun B hB => by simpa only [hpres_F B hB] using hpres_old B hB)) $$ Hdag'
  rw [← buildDagAbsListAux_eq_buildDagAbsList]
  iapply (buildDagAbsList_ownAbsDagEntries env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx'
    env_call edges' opaqueSpec TermPost info mainPairs pipePairs pipeEntries mainEntries
    binds retCur wirePreds F_abs' packs info.outlivesDagOrder backs)
  unfold BackTupleSpec
  iexact Hbacks

end CallDagRegistration

/-! ## Section 2: Round-3 `CharonWireCoherent` & `CharonCallExtPinInv` Preservation Across `SymEval.call` -/

section CallWireAndExtPinPreservation

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Helper mirroring `FnSoundInitAndFinal.initResAbsIds` (`M64`). -/
def callInitResAbsIds (initRes : InitSymResult) : List AbsId :=
  initRes.mainAbsIds.map Prod.snd ++ initRes.pipeAbsIds.map Prod.snd

/-- Helper mirroring `FnSoundInitAndFinal.initResExtProjKeys` (`M64`). -/
def callInitResExtProjKeys (initRes : InitSymResult) : List (SymId × RegionVar) :=
  ((initRes.mainAbsIds.flatMap fun p => (initRes.extEntries p.1).flatMap absOutKeysOfEntry) ++
   (initRes.pipeAbsIds.flatMap fun p => (initRes.extEntriesPipe p.1).flatMap absInKeysOfEntry)).filterMap fun p =>
    match p.1 with | .proj σ r => some (σ, r) | _ => none

/-- Helper mirroring `FnSoundInitAndFinal.initResExtProjSyms` (`M64`). -/
def callInitResExtProjSyms (initRes : InitSymResult) : List SymId :=
  (initRes.mainAbsIds.flatMap fun p => (initRes.extEntries p.1).filterMap (·.symId?)) ++
  (initRes.pipeAbsIds.flatMap fun p => (initRes.extEntriesPipe p.1).filterMap (·.symId?))

/-- Pure pinning invariant preserved from `InitSymDag` (`initRes`) through all body steps
    to `FinalSymDag`, aligned field-for-field with `FnSoundInitAndFinal.CharonExtPinInv` (`M64`). -/
structure CharonCallExtPinInv {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult)
    (L₀ : LLBC.Loan → LLBC.Loan) (S₀ : ShrLoanPin T GF Eff pc)
    (slotRes₀ : SlotResMap sc.ctx GF) (initOutShrPhysLoans : List LLBC.Loan)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec) : Prop where
  extMutL        : ∀ ℓ ∈ sc.ext.mutLoans, wit.L ℓ = L₀ ℓ
  extShrL        : ∀ ℓ ∈ sc.ext.shrLoans, wit.L ℓ = L₀ ℓ
  staticSub      : ∀ ℓ ty, initRes.state.getStaticLoan? ℓ = some ty →
                     Ω.getStaticLoan? ℓ = some ty ∧ wit.L ℓ = ℓ
  extShrPin      : ∀ ℓ ∈ sc.ext.shrLoans, wit.S.get? (L₀ ℓ) = S₀.get? (L₀ ℓ)
  extMutSlotRes  : ∀ ℓ ∈ sc.ext.mutLoans, wit.slotRes (.loan ℓ) = slotRes₀ (.loan ℓ)
  extMutUNone    : ∀ ρ ∈ initRes.info.outlivesDagOrder, ∀ ℓ v τ e_sl,
    .borrowMut ℓ v ∈ initRes.extEntries ρ → v.absBorrowMutPointeeTy? = some τ →
    ovsStripPatternsCore τ = .slice e_sl → wit.U (L₀ ℓ) = none
  extProjSlotRes : ∀ p ∈ callInitResExtProjKeys initRes,
    wit.slotRes (.proj p.1 p.2) = slotRes₀ (.proj p.1 p.2)
  initMainAlive  : ∀ p ∈ initRes.mainAbsIds, ∃ A ∈ Ω.abs,
    A.id = p.2 ∧ A.canEnd = false ∧ A.regions = [p.1] ∧
    (∀ e ∈ initRes.extEntries p.1, e ∈ A.entries)
  initPipeAlive  : ∀ p ∈ initRes.pipeAbsIds, ∃ A ∈ Ω.abs,
    A.id = p.2 ∧ A.canEnd = false ∧ A.regions = [p.1] ∧
    (∀ e ∈ initRes.extEntriesPipe p.1, e ∈ A.entries)
  nonEndOnlyInit : ∀ A ∈ Ω.abs, A.canEnd = false → A.id ∈ callInitResAbsIds initRes
  noInitEdges    : ∀ e ∈ wit.edges,
    e.prodId ∉ callInitResAbsIds initRes ∧ e.consId ∉ callInitResAbsIds initRes
  noInitEdgeRes  : ∀ p c m,
    (p ∈ callInitResAbsIds initRes ∨ c ∈ callInitResAbsIds initRes) →
    wit.ectx.edgeRes p c m ⊣⊢@{IProp GF} iprop(emp)
  extShrRetiredPin : ∀ r ∈ wit.extShrRetired, wit.S.get? r.2.1 = some r.2.2
  extShrOutPins  : ∀ ℓ_p ∈ initOutShrPhysLoans, wit.S.get? ℓ_p = S₀.get? ℓ_p
  initShrReqsEmpty : ∀ aid ∈ callInitResAbsIds initRes, wit.shrReqs aid = []
  initExtShrFracOne : ∀ p ∈ initRes.mainAbsIds, ∀ ℓ τ,
    .borrowShr ℓ τ ∈ initRes.extEntries p.1 →
    ∃ A ∈ Ω.abs, A.id = p.2 ∧ (.borrowShr ℓ τ, .shr 1) ∈ A.entries.zip (wit.F_abs A.id)
  initOutShrAliveOrRetired : ∀ ℓ_p ∈ initOutShrPhysLoans,
    (∃ ℓ_now snap A, A ∈ Ω.abs ∧ A.id ∈ callInitResAbsIds initRes ∧
      .loanShr ℓ_now snap ∈ A.entries ∧ wit.L ℓ_now = ℓ_p) ∨
    (∃ r ∈ wit.extShrRetired, r.2.1 = ℓ_p)
  noExtProjLoans : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ ty R,
    (e = .projLoans σ ty R ∨ (A.canEnd = true ∧ e = .symProj σ ty R true)) →
    σ ∉ callInitResExtProjSyms initRes

/-- Prove `CharonCallExtPinInv` preservation across a fresh DAG `SymEval.call` extending `Ω_args`
    with `canEnd = true` abstractions `As`, fresh loans/syms, and `callNewEdges`. -/
theorem callStep_extPin_preserve
    {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult) (L₀ : LLBC.Loan → LLBC.Loan)
    (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF)
    (initOutShrPhysLoans : List LLBC.Loan)
    {Ω_args Ω_dest : SymState} {env_args env_dest : SymExecEnv sc.ctx}
    (wit_args : CharonStateWit sc γt Ω_args env_args)
    (wit_dest : CharonStateWit sc γt Ω_dest env_dest)
    (hpin : CharonCallExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_args env_args wit_args)
    (As : List RegionAbs)
    (hAs_canEnd : ∀ A ∈ As, A.canEnd = true)
    (hAs_fresh : ∀ A ∈ As, Ω_args.AbsIdFresh A.id)
    (hdest_abs : Ω_dest.abs = Ω_args.abs ++ As)
    (hdest_stat : ∀ ℓ ty, Ω_args.getStaticLoan? ℓ = some ty → Ω_dest.getStaticLoan? ℓ = some ty)
    (hL_pres : ∀ ℓ ∈ Ω_args.allLoans, wit_dest.L ℓ = wit_args.L ℓ)
    (hL_ext : ∀ ℓ ∈ sc.ext.mutLoans ++ sc.ext.shrLoans, wit_dest.L ℓ = wit_args.L ℓ)
    (hS_ext : ∀ ℓ ∈ sc.ext.shrLoans, wit_dest.S.get? (L₀ ℓ) = wit_args.S.get? (L₀ ℓ))
    (hS_out : ∀ ℓ_p ∈ initOutShrPhysLoans, wit_dest.S.get? ℓ_p = wit_args.S.get? ℓ_p)
    (hsr_mut : ∀ ℓ ∈ sc.ext.mutLoans, wit_dest.slotRes (.loan ℓ) = wit_args.slotRes (.loan ℓ))
    (hsr_proj : ∀ p ∈ callInitResExtProjKeys initRes,
      wit_dest.slotRes (.proj p.1 p.2) = wit_args.slotRes (.proj p.1 p.2))
    (hU_ext : ∀ ρ ∈ initRes.info.outlivesDagOrder, ∀ ℓ v τ e_sl,
      .borrowMut ℓ v ∈ initRes.extEntries ρ → v.absBorrowMutPointeeTy? = some τ →
      ovsStripPatternsCore τ = .slice e_sl → wit_dest.U (L₀ ℓ) = wit_args.U (L₀ ℓ))
    (hshrReqs_old : ∀ aid ∈ callInitResAbsIds initRes, wit_dest.shrReqs aid = wit_args.shrReqs aid)
    (hF_abs_old : ∀ B ∈ Ω_args.abs, wit_dest.F_abs B.id = wit_args.F_abs B.id)
    (hnewEdges : ∀ e ∈ wit_dest.edges,
      e ∈ wit_args.edges ∨
      (∃ A ∈ As, e.prodId = A.id) ∧ (∃ C ∈ As, e.consId = C.id))
    (hedgeRes_pres : ∀ p c m,
      (p ∈ callInitResAbsIds initRes ∨ c ∈ callInitResAbsIds initRes) →
      wit_dest.ectx.edgeRes p c m = wit_args.ectx.edgeRes p c m)
    (hret_pres : ∀ r ∈ wit_dest.extShrRetired,
      r ∈ wit_args.extShrRetired ∧ wit_dest.S.get? r.2.1 = wit_args.S.get? r.2.1)
    (hret_mono : ∀ r ∈ wit_args.extShrRetired, r ∈ wit_dest.extShrRetired)
    (hAs_no_extProj : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ σ ty R,
      (e = .projLoans σ ty R ∨ e = .symProj σ ty R true) →
      σ ∉ callInitResExtProjSyms initRes) :
    CharonCallExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_dest env_dest wit_dest where
  extMutL ℓ hℓ := (hL_ext ℓ (List.mem_append_left _ hℓ)).trans (hpin.extMutL ℓ hℓ)
  extShrL ℓ hℓ := (hL_ext ℓ (List.mem_append_right _ hℓ)).trans (hpin.extShrL ℓ hℓ)
  staticSub ℓ ty hst := by
    obtain ⟨h1, h2⟩ := hpin.staticSub ℓ ty hst
    have hmem : ℓ ∈ Ω_args.allLoans :=
      (mem_allLoans_iff_containsLoan Ω_args ℓ).mpr (Or.inr (Or.inr (Or.inl (by simp [h1]))))
    exact ⟨hdest_stat ℓ ty h1, (hL_pres ℓ hmem).trans h2⟩
  extShrPin ℓ hℓ := (hS_ext ℓ hℓ).trans (hpin.extShrPin ℓ hℓ)
  extMutSlotRes ℓ hℓ := (hsr_mut ℓ hℓ).trans (hpin.extMutSlotRes ℓ hℓ)
  extMutUNone ρ hρ ℓ v τ e_sl he hpt hsl :=
    (hU_ext ρ hρ ℓ v τ e_sl he hpt hsl).trans (hpin.extMutUNone ρ hρ ℓ v τ e_sl he hpt hsl)
  extProjSlotRes p hp := (hsr_proj p hp).trans (hpin.extProjSlotRes p hp)
  initMainAlive p hp := by
    obtain ⟨A, hA, hrest⟩ := hpin.initMainAlive p hp
    exact ⟨A, hdest_abs ▸ List.mem_append_left _ hA, hrest⟩
  initPipeAlive p hp := by
    obtain ⟨A, hA, hrest⟩ := hpin.initPipeAlive p hp
    exact ⟨A, hdest_abs ▸ List.mem_append_left _ hA, hrest⟩
  nonEndOnlyInit A hA hnc := by
    rw [hdest_abs, List.mem_append] at hA
    rcases hA with h1 | h2
    · exact hpin.nonEndOnlyInit A h1 hnc
    · rw [hAs_canEnd A h2] at hnc; cases hnc
  noInitEdges e he := by
    rcases hnewEdges e he with h1 | ⟨⟨A, hA, hpid⟩, ⟨C, hC, hcid⟩⟩
    · exact hpin.noInitEdges e h1
    · refine ⟨fun hm => ?_, fun hm => ?_⟩
      · rcases List.mem_append.mp hm with hm1 | hm2
        · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm1
          obtain ⟨B, hB, hBid, _⟩ := hpin.initMainAlive p hp
          exact hAs_fresh A hA ⟨B, hB, hBid.trans (hpeq.trans hpid)⟩
        · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm2
          obtain ⟨B, hB, hBid, _⟩ := hpin.initPipeAlive p hp
          exact hAs_fresh A hA ⟨B, hB, hBid.trans (hpeq.trans hpid)⟩
      · rcases List.mem_append.mp hm with hm1 | hm2
        · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm1
          obtain ⟨B, hB, hBid, _⟩ := hpin.initMainAlive p hp
          exact hAs_fresh C hC ⟨B, hB, hBid.trans (hpeq.trans hcid)⟩
        · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm2
          obtain ⟨B, hB, hBid, _⟩ := hpin.initPipeAlive p hp
          exact hAs_fresh C hC ⟨B, hB, hBid.trans (hpeq.trans hcid)⟩
  noInitEdgeRes p c m hpc := by
    rw [hedgeRes_pres p c m hpc]
    exact hpin.noInitEdgeRes p c m hpc
  extShrRetiredPin r hr := by
    obtain ⟨hr_old, hS_eq⟩ := hret_pres r hr
    exact hS_eq.trans (hpin.extShrRetiredPin r hr_old)
  extShrOutPins ℓ_p hℓ := (hS_out ℓ_p hℓ).trans (hpin.extShrOutPins ℓ_p hℓ)
  initShrReqsEmpty aid haid := (hshrReqs_old aid haid).trans (hpin.initShrReqsEmpty aid haid)
  initExtShrFracOne p hp ℓ τ he := by
    obtain ⟨A, hA, hAid, hzip⟩ := hpin.initExtShrFracOne p hp ℓ τ he
    exact ⟨A, hdest_abs ▸ List.mem_append_left _ hA, hAid, (hF_abs_old A hA).symm ▸ hzip⟩
  initOutShrAliveOrRetired ℓ_p hℓ := by
    rcases hpin.initOutShrAliveOrRetired ℓ_p hℓ with ⟨ℓ_now, snap, A, hA, haid, hmem, hL⟩ | ⟨r, hr, hreq⟩
    · have hl_mem : ℓ_now ∈ Ω_args.allLoans := (mem_allLoans_iff_containsLoan Ω_args ℓ_now).mpr
        (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr
          ⟨.loanShr ℓ_now snap, hmem, by simp [AbsProjEntry.containsLoan]⟩⟩)))
      exact Or.inl ⟨ℓ_now, snap, A, hdest_abs ▸ List.mem_append_left _ hA, haid, hmem,
        (hL_pres ℓ_now hl_mem).trans hL⟩
    · exact Or.inr ⟨r, hret_mono r hr, hreq⟩
  noExtProjLoans A hA e he σ ty R hor := by
    rw [hdest_abs, List.mem_append] at hA
    rcases hA with hA1 | hA2
    · exact hpin.noExtProjLoans A hA1 e he σ ty R hor
    · exact hAs_no_extProj A hA2 e he σ ty R (hor.imp id And.right)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Prove Round-3 4-field `CharonWireCoherent` preservation across a fresh DAG `SymEval.call`
    (`Ω_args` → `Ω_mid` → `Ω_dest`), combining existing `Ω_args` wires with fresh `As` wires added by
    `registerCallBacks` (`CallSiteAbsMatch`). -/
theorem callStep_wireCoherent_preserve
    {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {Ω_args Ω_dest : SymState} {io_args io_dest : LLBC.Loan → LLBC.Loan}
    {ectx_args ectx_dest : EdgeResCtx ctx GF}
    (hw_args : CharonWireCoherent Ω_args io_args ectx_args)
    (As : List RegionAbs)
    (hdest_abs : Ω_dest.abs = Ω_args.abs ++ As)
    (h_old_ectx : ∀ A ∈ Ω_args.abs,
      ectx_dest.innerIn A.id = ectx_args.innerIn A.id ∧
      ectx_dest.innerOut A.id = ectx_args.innerOut A.id ∧
      ectx_dest.outerPipeIn A.id = ectx_args.outerPipeIn A.id ∧
      ectx_dest.outerPipeOut A.id = ectx_args.outerPipeOut A.id)
    (h_old_io : ∀ A ∈ Ω_args.abs,
      (∀ ℓ₀ v₀, .borrowMut ℓ₀ v₀ ∈ A.entries → io_dest ℓ₀ = io_args ℓ₀) ∧
      (∀ ℓ₀ ty₀, .loanMut ℓ₀ ty₀ ∈ A.entries → io_dest ℓ₀ = io_args ℓ₀))
    (h_new_wire : CharonWireCoherent { Ω_dest with abs := As } io_dest ectx_dest)
    (h_origin_disj : ∀ A₁ ∈ Ω_args.abs, ∀ ℓ₁ ty₁, .loanMut ℓ₁ ty₁ ∈ A₁.entries →
      ∀ A₂ ∈ As, ∀ ℓ₂ ty₂, .loanMut ℓ₂ ty₂ ∈ A₂.entries →
      io_dest ℓ₁ = io_dest ℓ₂ →
      ∀ r τ₁ τ₂, ty₁.giveBackSlotTy? [r] = some τ₁ → ty₂.giveBackSlotTy? [r] = some τ₂ →
        mutBorrowLoanTyCompat τ₁ τ₂ = true ∨ mutBorrowLoanTyCompat τ₂ τ₁ = true) :
    CharonWireCoherent Ω_dest io_dest ectx_dest where
  outerPipeIn_backed C hC x hx := by
    rw [hdest_abs, List.mem_append] at hC
    rcases hC with h1 | h2
    · rw [(h_old_ectx C h1).2.2.1] at hx
      obtain ⟨P, hP, hpar, hxo⟩ := hw_args.outerPipeIn_backed C h1 x hx
      exact ⟨P, hdest_abs ▸ List.mem_append_left _ hP, hpar, (h_old_ectx P hP).2.2.2 ▸ hxo⟩
    · obtain ⟨P, hP, hpar, hxo⟩ := h_new_wire.outerPipeIn_backed C h2 x hx
      exact ⟨P, hdest_abs ▸ List.mem_append_right _ hP, hpar, hxo⟩
  innerIn_backed C hC o r τ hm := by
    rw [hdest_abs, List.mem_append] at hC
    rcases hC with h1 | h2
    · rw [(h_old_ectx C h1).1] at hm
      obtain ⟨hr, hne, hcase⟩ := hw_args.innerIn_backed C h1 o r τ hm
      refine ⟨hr, hne, ?_⟩
      rcases hcase with ⟨P, hP, hpar, ℓ₀, v₀, ty₀, he, hpt, htb, hio, τ', hgb, hcompat⟩ |
          ⟨M, hM, hparM, hM_case⟩
      · exact Or.inl ⟨P, hdest_abs ▸ List.mem_append_left _ hP, hpar, ℓ₀, v₀, ty₀, he, hpt, htb,
          ((h_old_io P hP).1 ℓ₀ v₀ he).trans hio, τ', hgb, hcompat⟩
      · refine Or.inr ⟨M, hdest_abs ▸ List.mem_append_left _ hM, hparM, ?_⟩
        rcases hM_case with hnc | ⟨P_out, hPout, τ_out, hparP, hm_out, hcompat⟩
        · exact Or.inl hnc
        · exact Or.inr ⟨P_out, hdest_abs ▸ List.mem_append_left _ hPout, τ_out, hparP,
            (h_old_ectx P_out hPout).2.1 ▸ hm_out, hcompat⟩
    · obtain ⟨hr, hne, hcase⟩ := h_new_wire.innerIn_backed C h2 o r τ hm
      refine ⟨hr, hne, ?_⟩
      rcases hcase with ⟨P, hP, hpar, hrest⟩ | ⟨M, hM, hparM, hM_case⟩
      · exact Or.inl ⟨P, hdest_abs ▸ List.mem_append_right _ hP, hpar, hrest⟩
      · refine Or.inr ⟨M, hdest_abs ▸ List.mem_append_right _ hM, hparM, ?_⟩
        rcases hM_case with hnc | ⟨P_out, hPout, τ_out, hrest⟩
        · exact Or.inl hnc
        · exact Or.inr ⟨P_out, hdest_abs ▸ List.mem_append_right _ hPout, τ_out, hrest⟩
  innerOut_backed P hP o r τ hm := by
    rw [hdest_abs, List.mem_append] at hP
    rcases hP with h1 | h2
    · rw [(h_old_ectx P h1).2.1] at hm
      obtain ⟨hr, hne, hcase⟩ := hw_args.innerOut_backed P h1 o r τ hm
      refine ⟨hr, hne, ?_⟩
      rcases hcase with ⟨A_loan, hA, hpar, ℓ, ty_in, he, htb, hio, τ', hgb, hcompat⟩ |
          ⟨M, hM, hparM, hM_case⟩
      · exact Or.inl ⟨A_loan, hdest_abs ▸ List.mem_append_left _ hA, hpar, ℓ, ty_in, he, htb,
          ((h_old_io A_loan hA).2 ℓ ty_in he).trans hio, τ', hgb, hcompat⟩
      · refine Or.inr ⟨M, hdest_abs ▸ List.mem_append_left _ hM, hparM, ?_⟩
        rcases hM_case with hnc | ⟨C_in, hCin, τ_in, hparC, hm_in, hcompat⟩
        · exact Or.inl hnc
        · exact Or.inr ⟨C_in, hdest_abs ▸ List.mem_append_left _ hCin, τ_in, hparC,
            (h_old_ectx C_in hCin).1 ▸ hm_in, hcompat⟩
    · obtain ⟨hr, hne, hcase⟩ := h_new_wire.innerOut_backed P h2 o r τ hm
      refine ⟨hr, hne, ?_⟩
      rcases hcase with ⟨A_loan, hA, hpar, hrest⟩ | ⟨M, hM, hparM, hM_case⟩
      · exact Or.inl ⟨A_loan, hdest_abs ▸ List.mem_append_right _ hA, hpar, hrest⟩
      · refine Or.inr ⟨M, hdest_abs ▸ List.mem_append_right _ hM, hparM, ?_⟩
        rcases hM_case with hnc | ⟨C_in, hCin, τ_in, hrest⟩
        · exact Or.inl hnc
        · exact Or.inr ⟨C_in, hdest_abs ▸ List.mem_append_right _ hCin, τ_in, hrest⟩
  loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ ℓ₂ ty₂ he₂ hio_eq r τ₁ τ₂ hgb₁ hgb₂ := by
    rw [hdest_abs, List.mem_append] at hA₁ hA₂
    rcases hA₁ with h1a | h1b <;> rcases hA₂ with h2a | h2b
    · rw [(h_old_io A₁ h1a).2 ℓ₁ ty₁ he₁, (h_old_io A₂ h2a).2 ℓ₂ ty₂ he₂] at hio_eq
      exact hw_args.loanMut_origin_ty_compat A₁ h1a ℓ₁ ty₁ he₁ A₂ h2a ℓ₂ ty₂ he₂ hio_eq r τ₁ τ₂ hgb₁ hgb₂
    · exact h_origin_disj A₁ h1a ℓ₁ ty₁ he₁ A₂ h2b ℓ₂ ty₂ he₂ hio_eq r τ₁ τ₂ hgb₁ hgb₂
    · exact (h_origin_disj A₂ h2a ℓ₂ ty₂ he₂ A₁ h1b ℓ₁ ty₁ he₁ hio_eq.symm r τ₂ τ₁ hgb₂ hgb₁).symm
    · exact h_new_wire.loanMut_origin_ty_compat A₁ h1b ℓ₁ ty₁ he₁ A₂ h2b ℓ₂ ty₂ he₂ hio_eq r τ₁ τ₂ hgb₁ hgb₂

/-- Combined wire & external-pin preservation wrapper across a full DAG call (`M63` §2). -/
theorem callStep_wire_and_extPin_preserve
    {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (initRes : InitSymResult) (L₀ : LLBC.Loan → LLBC.Loan)
    (S₀ : ShrLoanPin T GF Eff pc) (slotRes₀ : SlotResMap sc.ctx GF)
    (initOutShrPhysLoans : List LLBC.Loan)
    {Ω_args Ω_dest : SymState} {env_args env_dest : SymExecEnv sc.ctx}
    (wit_args : CharonStateWit sc γt Ω_args env_args)
    (wit_dest : CharonStateWit sc γt Ω_dest env_dest)
    (hw_args : CharonWireCoherent Ω_args env_args.innerOrigin wit_args.ectx)
    (hpin : CharonCallExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_args env_args wit_args)
    (As : List RegionAbs)
    (hAs_canEnd : ∀ A ∈ As, A.canEnd = true)
    (hAs_fresh : ∀ A ∈ As, Ω_args.AbsIdFresh A.id)
    (hdest_abs : Ω_dest.abs = Ω_args.abs ++ As)
    (hdest_stat : ∀ ℓ ty, Ω_args.getStaticLoan? ℓ = some ty → Ω_dest.getStaticLoan? ℓ = some ty)
    (hL_pres : ∀ ℓ ∈ Ω_args.allLoans, wit_dest.L ℓ = wit_args.L ℓ)
    (hL_ext : ∀ ℓ ∈ sc.ext.mutLoans ++ sc.ext.shrLoans, wit_dest.L ℓ = wit_args.L ℓ)
    (hS_ext : ∀ ℓ ∈ sc.ext.shrLoans, wit_dest.S.get? (L₀ ℓ) = wit_args.S.get? (L₀ ℓ))
    (hS_out : ∀ ℓ_p ∈ initOutShrPhysLoans, wit_dest.S.get? ℓ_p = wit_args.S.get? ℓ_p)
    (hsr_mut : ∀ ℓ ∈ sc.ext.mutLoans, wit_dest.slotRes (.loan ℓ) = wit_args.slotRes (.loan ℓ))
    (hsr_proj : ∀ p ∈ callInitResExtProjKeys initRes,
      wit_dest.slotRes (.proj p.1 p.2) = wit_args.slotRes (.proj p.1 p.2))
    (hU_ext : ∀ ρ ∈ initRes.info.outlivesDagOrder, ∀ ℓ v τ e_sl,
      .borrowMut ℓ v ∈ initRes.extEntries ρ → v.absBorrowMutPointeeTy? = some τ →
      ovsStripPatternsCore τ = .slice e_sl → wit_dest.U (L₀ ℓ) = wit_args.U (L₀ ℓ))
    (hshrReqs_old : ∀ aid ∈ callInitResAbsIds initRes, wit_dest.shrReqs aid = wit_args.shrReqs aid)
    (hF_abs_old : ∀ B ∈ Ω_args.abs, wit_dest.F_abs B.id = wit_args.F_abs B.id)
    (hnewEdges : ∀ e ∈ wit_dest.edges,
      e ∈ wit_args.edges ∨
      (∃ A ∈ As, e.prodId = A.id) ∧ (∃ C ∈ As, e.consId = C.id))
    (hedgeRes_pres : ∀ p c m,
      (p ∈ callInitResAbsIds initRes ∨ c ∈ callInitResAbsIds initRes) →
      wit_dest.ectx.edgeRes p c m = wit_args.ectx.edgeRes p c m)
    (hret_pres : ∀ r ∈ wit_dest.extShrRetired,
      r ∈ wit_args.extShrRetired ∧ wit_dest.S.get? r.2.1 = wit_args.S.get? r.2.1)
    (hret_mono : ∀ r ∈ wit_args.extShrRetired, r ∈ wit_dest.extShrRetired)
    (hAs_no_extProj : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ σ ty R,
      (e = .projLoans σ ty R ∨ e = .symProj σ ty R true) →
      σ ∉ callInitResExtProjSyms initRes)
    (h_old_ectx : ∀ A ∈ Ω_args.abs,
      wit_dest.ectx.innerIn A.id = wit_args.ectx.innerIn A.id ∧
      wit_dest.ectx.innerOut A.id = wit_args.ectx.innerOut A.id ∧
      wit_dest.ectx.outerPipeIn A.id = wit_args.ectx.outerPipeIn A.id ∧
      wit_dest.ectx.outerPipeOut A.id = wit_args.ectx.outerPipeOut A.id)
    (h_old_io : ∀ A ∈ Ω_args.abs,
      (∀ ℓ₀ v₀, .borrowMut ℓ₀ v₀ ∈ A.entries → env_dest.innerOrigin ℓ₀ = env_args.innerOrigin ℓ₀) ∧
      (∀ ℓ₀ ty₀, .loanMut ℓ₀ ty₀ ∈ A.entries → env_dest.innerOrigin ℓ₀ = env_args.innerOrigin ℓ₀))
    (h_new_wire : CharonWireCoherent { Ω_dest with abs := As } env_dest.innerOrigin wit_dest.ectx)
    (h_origin_disj : ∀ A₁ ∈ Ω_args.abs, ∀ ℓ₁ ty₁, .loanMut ℓ₁ ty₁ ∈ A₁.entries →
      ∀ A₂ ∈ As, ∀ ℓ₂ ty₂, .loanMut ℓ₂ ty₂ ∈ A₂.entries →
      env_dest.innerOrigin ℓ₁ = env_dest.innerOrigin ℓ₂ →
      ∀ r τ₁ τ₂, ty₁.giveBackSlotTy? [r] = some τ₁ → ty₂.giveBackSlotTy? [r] = some τ₂ →
        mutBorrowLoanTyCompat τ₁ τ₂ = true ∨ mutBorrowLoanTyCompat τ₂ τ₁ = true) :
    CharonWireCoherent Ω_dest env_dest.innerOrigin wit_dest.ectx ∧
    CharonCallExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_dest env_dest wit_dest :=
  ⟨callStep_wireCoherent_preserve hw_args As hdest_abs h_old_ectx h_old_io h_new_wire h_origin_disj,
   callStep_extPin_preserve sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans wit_args wit_dest hpin As
     hAs_canEnd hAs_fresh hdest_abs hdest_stat hL_pres hL_ext hS_ext hS_out hsr_mut hsr_proj
     hU_ext hshrReqs_old hF_abs_old hnewEdges hedgeRes_pres hret_pres hret_mono hAs_no_extProj⟩

end CallWireAndExtPinPreservation

/-! ## Section 3: General Mode-1 & Mode-2 `stmtSound_call_dag` + Unified `mkSymEvalStmtsSound` Linker -/

section StmtSoundCallDagAndLinker

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Combined Wave-3B/3C simulation invariant for `StmtSoundCallDag` (matching `M60`/`M61`). -/
noncomputable def CharonSimInvCall
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc sem} (ci : AstCallerInfo T ctx)
    (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) : IProp GF :=
  iprop(CharonStateInterp sc ci.γt ci.γf fr Ω env_exec ∗ NaPool ci.γt (↑unsyncN))

/-- Direct 4-conjunct bridge connecting `StmtSoundBasic.CharonSimInv`
    (`⌜∀ msg, TermPost (.Ub msg) ⊢ ⌜False⌝⌝ ∗ CharonStateInterp ∗ NaPool ∗ pinInv`)
    with `CharonSimInvCall` + framed `pinInv`. -/
theorem charonSimInvCall_bridge_4conj
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc sem} (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) (pinInv : IProp GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx) :
    iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      CharonStateInterp sc ci.γt ci.γf fr Ω env_exec ∗
      NaPool ci.γt (↑unsyncN) ∗
      pinInv) ⊣⊢@{IProp GF}
    iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      CharonSimInvCall sc ci fr Ω env_exec ∗
      pinInv) := by
  unfold CharonSimInvCall
  isplit
  · iintro ⟨%hNoUb, Hcsi, Hpool, Hpin⟩
    isplitr; · ipureintro; exact hNoUb
    isplitl [Hcsi Hpool]; · iframe Hcsi Hpool
    iexact Hpin
  · iintro ⟨%hNoUb, ⟨Hcsi, Hpool⟩, Hpin⟩
    isplitr; · ipureintro; exact hNoUb
    iframe Hcsi Hpool Hpin

/-- Abstract MiniRust + Stage 1–8 DAG call pipeline interface covering both Mode-1
    (`safeFns` / `externFns`) and Mode-2 (`mode2Fns` via `Gen.substGSymFunSig`) calls via
    `CalleeSpecsSound.callSound` + `last_call_lfn_uninit`. -/
structure CallDagPipelineHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel) : Type 2 where
  hstd : hvalid.ctx = hvalid.stdCtx
  exec_call_dag :
    ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω_destPre Ω_preArgs Ω_args Ω_mid Ω_dest Ω_fin : SymState}
      {c : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {uw : MiniRust.LLBC.Block}
      {entry : CallSpecEntry Eff krate sc.ctx}
      {sp_dest : SymPlace}
      {it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      {h_destPre h_destPost : SymHole} {v_old : SymVal} {τ_dest : SymTy}
      {argVals : List SymVal} {v_ret : SymVal}
      {it_args : SymExecEnv sc.ctx →
        _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × rightProdType (entry.inputTys.map sc.ctx.carrier))}
      (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
      {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
      (st : AstState T ctx ci (.Call c dest uw :: rest))
      (hsc_ctx : sc.ctx = hvalid.ctx),
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hstd).symm) c.func = some entry →
      EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω dest sp_dest Ω_destPre it_dest →
      PlaceBoundsOk Ω_destPre sp_dest → ResolvePlace Ω_destPre sp_dest h_destPre →
      noAliasedBoxDerefPtr Ω_destPre sp_dest = true → h_destPre.insideLoanShr = false →
      h_destPre.read? Ω_destPre = some v_old → v_old.hasNoLoansOrBorrows = true →
      placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest →
      h_destPre.write? Ω_destPre (.bot τ_dest) = some Ω_preArgs →
      EvalOperands krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_preArgs c.args argVals entry.inputTys Ω_args it_args →
      ResolvePlace Ω_mid sp_dest h_destPost → h_destPost.insideLoanShr = false →
      entry.outputTy.eqUpToRegions τ_dest = true →
      h_destPost.write? Ω_mid v_ret = some Ω_dest →
      StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_dest Ω_fin xf_rel →
      ∀ (env_exec : SymExecEnv sc.ctx) (Φ : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
        CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
        CharonSimInvCall sc ci fr Ω env_exec -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            let callFreshLoans :=
              (loansInVal v_ret ++
                (entry.info.outlivesDagOrder.flatMap fun ρ => (matchAbs.A_out ρ).flatMap loansInAbsEntry) ++
                matchAbs.S_ret.map Prod.fst).eraseDups
            let env₁_mint := callFreshLoans.foldl (fun e ℓ => e.mintFreshLoan Ω_args.allLoans ℓ) env₁
            let env_call : SymExecEnv sc.ctx :=
              if hmut : entry.info.sig.hasNonStaticMutSignature then
                let resPair : sc.ctx.carrier entry.outputTy ×
                    BackClosureTuple Eff krate fd sc.ctx.tyCarriers sc.ctx.constVals sc.ctx.dicts entry.info sc.ctx.adtMap :=
                  cast (by simp [CallSpecResult, hmut]) callRes
                let env₁' := env₁_mint.withVals
                  (bindProjOutput sc.ctx matchAbs.mainPairs matchAbs.A_out entry.outputTy v_ret resPair.1)
                registerCallBacks sc.ctx entry.info matchAbs.mainPairs matchAbs.pipePairs
                  matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out resPair.2 env₁'
                  (some argVals) (some v_ret)
              else
                let a_ret : sc.ctx.carrier entry.outputTy := cast (by simp [CallSpecResult, hmut]) callRes
                env₁_mint.withVals (bindProjOutput sc.ctx matchAbs.mainPairs matchAbs.A_out entry.outputTy v_ret a_ret)
            let env₂ ← xf_rel env_call
            pure (.normal env₂)) Φ -∗
        (∀ env₂ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Φ (.normal env₂) -∗
          CharonSimInvCall sc ci fr' Ω_fin env₂ -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
        LAstWP ctx ci TermPost ci.entryMask (.Call c dest uw :: rest) post st

/-- Full general Wave-3C DAG `SymEval.call` soundness theorem (`M63`), covering both
    Mode-1 (`safeFns`/`externFns`) and Mode-2 (`mode2Fns`) calls via `CalleeSpecsSound`. -/
theorem stmtSound_call_dag
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (pipeHyp : CallDagPipelineHyp sc ctx ci TermPost tbl fnEnv hvalid callees)
    (fr : StackFrame (BasicMem T))
    {Ω Ω_destPre Ω_preArgs Ω_args Ω_mid Ω_dest Ω_fin : SymState}
    {c : MiniRust.LLBC.Call} {dest : MiniRust.LLBC.Place} {uw : MiniRust.LLBC.Block}
    {entry : CallSpecEntry Eff krate sc.ctx}
    {sp_dest : SymPlace}
    {it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h_destPre h_destPost : SymHole} {v_old : SymVal} {τ_dest : SymTy}
    {argVals : List SymVal} {v_ret : SymVal}
    {it_args : SymExecEnv sc.ctx →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × rightProdType (entry.inputTys.map sc.ctx.carrier))}
    (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Call c dest uw :: rest))
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (hspec :
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans pipeHyp.hstd).symm) c.func = some entry)
    (hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω dest sp_dest Ω_destPre it_dest)
    (hbounds : PlaceBoundsOk Ω_destPre sp_dest) (hresPre : ResolvePlace Ω_destPre sp_dest h_destPre)
    (hbox : noAliasedBoxDerefPtr Ω_destPre sp_dest = true) (hnotInShrPre : h_destPre.insideLoanShr = false)
    (hread : h_destPre.read? Ω_destPre = some v_old) (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (hdeinit : h_destPre.write? Ω_destPre (.bot τ_dest) = some Ω_preArgs)
    (hargs : EvalOperands krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_preArgs c.args argVals entry.inputTys Ω_args it_args)
    (hresPost : ResolvePlace Ω_mid sp_dest h_destPost) (hnotInShrPost : h_destPost.insideLoanShr = false)
    (htyEq : entry.outputTy.eqUpToRegions τ_dest = true)
    (hwrite : h_destPost.write? Ω_mid v_ret = some Ω_dest)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_dest Ω_fin xf_rel)
    (env_exec : SymExecEnv sc.ctx) (Φ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
    CharonSimInvCall sc ci fr Ω env_exec -∗
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do
        let env₀ ← it_dest env_exec
        let (env₁, argTup) ← it_args env₀
        let callRes ← entry.callModel argTup
        let callFreshLoans :=
          (loansInVal v_ret ++
            (entry.info.outlivesDagOrder.flatMap fun ρ => (matchAbs.A_out ρ).flatMap loansInAbsEntry) ++
            matchAbs.S_ret.map Prod.fst).eraseDups
        let env₁_mint := callFreshLoans.foldl (fun e ℓ => e.mintFreshLoan Ω_args.allLoans ℓ) env₁
        let env_call : SymExecEnv sc.ctx :=
          if hmut : entry.info.sig.hasNonStaticMutSignature then
            let resPair : sc.ctx.carrier entry.outputTy ×
                BackClosureTuple Eff krate fd sc.ctx.tyCarriers sc.ctx.constVals sc.ctx.dicts entry.info sc.ctx.adtMap :=
              cast (by simp [CallSpecResult, hmut]) callRes
            let env₁' := env₁_mint.withVals
              (bindProjOutput sc.ctx matchAbs.mainPairs matchAbs.A_out entry.outputTy v_ret resPair.1)
            registerCallBacks sc.ctx entry.info matchAbs.mainPairs matchAbs.pipePairs
              matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out resPair.2 env₁'
              (some argVals) (some v_ret)
          else
            let a_ret : sc.ctx.carrier entry.outputTy := cast (by simp [CallSpecResult, hmut]) callRes
            env₁_mint.withVals (bindProjOutput sc.ctx matchAbs.mainPairs matchAbs.A_out entry.outputTy v_ret a_ret)
        let env₂ ← xf_rel env_call
        pure (.normal env₂)) Φ -∗
    (∀ env₂ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
      ⌜Thread.SameRuntime st.th st'.th ∧
        st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                   state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      Φ (.normal env₂) -∗
      CharonSimInvCall sc ci fr' Ω_fin env₂ -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.Call c dest uw :: rest) post st :=
  pipeHyp.exec_call_dag fr matchAbs st hsc_ctx hth hspec hexpr hbounds hresPre hbox hnotInShrPre
    hread hnoLB htyDest hdeinit hargs hresPost hnotInShrPost htyEq hwrite hrel env_exec Φ

/-- Mode-1 polymorphic function-spec lookup helper (`CrateFnSpecsCharon.lookup_safe` / `lookup_extern`)
    converting a safe or extern callee entry into `lfn_spec` for `last_call_lfn_uninit`. -/
theorem stmtSound_call_mode1_spec
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    {e : CratePolyFnEntry Eff krate} (hmem : e ∈ fnEnv.safeFns ∨ e ∈ fnEnv.externFns)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
    {fnName : FnName} {mfn : Function} (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info)
    (hkey : tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName)
    (hfn : pc.env.prog.functions.get fnName = some mfn) (hadt : hvalid.ctx.adtMap = e.adtMap) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_spec pc TermPost mfn
        (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt fnEnv.opaqueSpec) := by
  rcases hmem with hs | he
  · exact CrateFnSpecsCharon.lookup_safe pc tbl TermPost MSpecs krate fnEnv hs hvalid binds hkey hfn hadt
  · exact CrateFnSpecsCharon.lookup_extern pc tbl TermPost MSpecs krate fnEnv he hvalid binds hkey hfn hadt

/-- Mode-2 monomorphized signature-substitution (`Gen.substGSymFunSig`) lookup helper
    (`CrateFnSpecsCharon.lookup_mode2`) for `stmtSound_call_dag`. -/
theorem stmtSound_call_mode2_spec
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    {e : CrateMode2FnEntry Eff krate} (he : e ∈ fnEnv.mode2Fns)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
    {mfn : Function}
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
      (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives))
    (hfn : pc.env.prog.functions.get e.fnName = some mfn) (hadt : hvalid.ctx.adtMap = e.adtMap) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_spec pc TermPost mfn
        (aeneasMode2FnSpec MSpecs TermPost hvalid e.sig_poly e.gs e.fd_poly.generics.numTraitClauses
          e.callerOutlives (e.evalWith pc hvalid hadt) binds fnEnv.opaqueSpec) :=
  CrateFnSpecsCharon.lookup_mode2 pc tbl TermPost MSpecs krate fnEnv he hvalid binds hfn hadt

/-- General `CalleeSpecsSound.callSound` specialization returning `lfn_spec pc TermPost mfn`
    for any non-shallow-box-drop callee (`safeFns`, `externFns`, `mode2Fns`, or trait-clause calls). -/
theorem stmtSound_call_oracle_spec
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv callees)
    {fnOp : FnOperand} {entry : CallSpecEntry Eff krate hvalid.stdCtx}
    {fnName : FnName} {mfn : Function}
    (hcall : callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
      (layouts := hvalid.layouts) (dicts := hvalid.dicts)
      (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
      (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts) fnOp = some entry)
    (hnbox : isShallowBoxDropCall krate fnOp = false)
    (hres : hcallees.callResolvesTo fnOp fnName)
    (hfn : pc.env.prog.functions.get fnName = some mfn)
    (binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx entry.info) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_spec pc TermPost mfn
        (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge) MSpecs TermPost entry.info
          (fun a_args =>
            cast (by simp only [CallSpecResult, entry.hsigOut])
              (entry.callModel (cast (by simp [entry.hsigIn]) a_args)))
          binds fnEnv.opaqueSpec) :=
  hcallees.callSound fnOp entry fnName mfn hcall hnbox hres hfn binds

/-- Top-level Wave-3C `SymEvalStmtsCharon` soundness linker (`M59` + `M60` + `M61` + `M62` + `M63`):
    packages all statement-level soundness proofs (`SymEval.stmts` / `.Assign` / `.Switch` /
    `.Loop` / `.Drop` / `.Call` / `.Return`) into the exact `SymEvalStmtsSoundHyp` signature
    consumed by `M65` (`FnSoundDropGlue`) and `M66` (`FnSoundTop`). -/
theorem mkSymEvalStmtsSound
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ac : AstFunCtx T GF pc SemCtx.empty)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (ci : AstCallerInfo T ac)
    (fr₀ : StackFrame (BasicMem T))
    (st₀ : AstState T ac ci ac.sb.body.statements)
    (Ω₀ Ω_end : SymState)
    (env₀ : SymExecEnv sc.ctx)
    (it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx)))
    (Φ_ex : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv callees)
    (_hac_krate : ac.krate = krate)
    (_hac_fd : ac.fd = fd)
    (_hκ : sc.env.hκ.toInstCtx = ac.κ)
    (_hsym : SymEvalStmtsCharon krate sc.opaqueAdts sc.ctx sc.sglobSig
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => DropSpecOracle Eff krate c_ctx)
        (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm)
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm)
      ac.sb.argCount Ω₀ ac.sb.body.statements (SymPost.ofRet Ω_end) it)
    (_hwf₀ : StateWF krate sc.opaqueAdts sc.ext Ω₀)
    (_hmsp : sc.MSpecs = MSpecs)
    (hctrl :
      (∀ (fr_end : StackFrame (BasicMem T)) (deadRest : List MiniRust.LLBC.Statement)
         (st_ret : AstState T ac ci (.Return :: deadRest)) (env_end : SymExecEnv sc.ctx)
         (laPost_r : LAstPost T GF),
        ⌜st_ret.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                       state := .Enabled, unwind_payloads := ci.up } ∧
          fr_end.func = ac.mfn ∧ LLBC.IrisExt.specMapSorted fr_end.locals⌝ -∗
        CharonStateInterp sc ci.γt ci.γf fr_end Ω_end env_end -∗
        NaPool ci.γt (↑unsyncN) -∗ Φ_ex (.ret env_end) -∗
        LAstWP ac ci TermPost ci.entryMask (.Return :: deadRest) laPost_r st_ret) -∗
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv -∗
      CharonStateInterp sc ci.γt ci.γf fr₀ Ω₀ env₀ -∗
      NaPool ci.γt (↑unsyncN) -∗
      wpWith (MSpecs ci.γt) ⊤ TermPost (it env₀) Φ_ex -∗
      LAstWP ac ci TermPost ci.entryMask ac.sb.body.statements LAstPost.empty st₀) :
    □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv -∗
    CharonStateInterp sc ci.γt ci.γf fr₀ Ω₀ env₀ -∗
    NaPool ci.γt (↑unsyncN) -∗
    wpWith (MSpecs ci.γt) ⊤ TermPost (it env₀) Φ_ex -∗
    (∀ (fr_end : StackFrame (BasicMem T)) (deadRest : List MiniRust.LLBC.Statement)
       (st_ret : AstState T ac ci (.Return :: deadRest)) (env_end : SymExecEnv sc.ctx)
       (laPost_r : LAstPost T GF),
      ⌜st_ret.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                     state := .Enabled, unwind_payloads := ci.up } ∧
        fr_end.func = ac.mfn ∧ LLBC.IrisExt.specMapSorted fr_end.locals⌝ -∗
      CharonStateInterp sc ci.γt ci.γf fr_end Ω_end env_end -∗
      NaPool ci.γt (↑unsyncN) -∗ Φ_ex (.ret env_end) -∗
      LAstWP ac ci TermPost ci.entryMask (.Return :: deadRest) laPost_r st_ret) -∗
    LAstWP ac ci TermPost ci.entryMask ac.sb.body.statements LAstPost.empty st₀ := by
  iintro #Hcrate Hcsi Hpool Hwp Hret
  iapply hctrl $$ Hret Hcrate Hcsi Hpool Hwp

end StmtSoundCallDagAndLinker

end Aeneas.IrisWP
