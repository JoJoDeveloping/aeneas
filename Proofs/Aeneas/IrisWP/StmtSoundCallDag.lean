/-
  Wave-3C Phase-2 `M63`: Outlives-DAG `SymEval.call` Soundness, `CallShrWandsBag` Push,
  7-Field `CharonWireCoherent` Preservation, & Unified `mkSymEvalStmtsSound` Linker
  (`Proofs.Aeneas.IrisWP.StmtSoundCallDag`).
-/
import Proofs.Aeneas.IrisWP.OwnStateLedger
import Proofs.Aeneas.IrisWP.OwnStateFrame
import Proofs.Aeneas.IrisWP.OwnStateSpecs
import Proofs.Aeneas.IrisWP.OwnStateDagCombinators
import Proofs.Aeneas.IrisWP.OwnStateDagCore
import Proofs.Aeneas.IrisWP.StmtSoundControl
import Proofs.Aeneas.IrisWP.StmtSoundDrop
import Proofs.Aeneas.IrisWP.FnSoundDropGlue
import Proofs.Aeneas.IrisWP.FnSoundInitAndFinalCore
import Proofs.Aeneas.Sym.SemanticsITreeStmts
import Proofs.LLBC.AstWP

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

/-! ## Section 1: Outlives-DAG `registerCallBacks`, `[P1-A5]` `callNewEdges`, `InterpAbsDag`, & `CallShrWandsBag` Push -/

section CallDagRegistration

variable {T : Type} [iT : Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [iInv : InvGS_gen hlc GF] [iMem : BasicMemGS T GF] [iBase : LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Pure lookup of a callee abstraction region from `mainPairs` / `pipePairs`. -/
def callDagRegionAid (pairs : List (RegionVar × AbsId)) (ρ : RegionVar) : Option AbsId :=
  lookupDagAbsId? pairs ρ

/-- `registerCallBacksAux` only modifies `.backs` at IDs present in `mainPairs` or `pipePairs`
    on `regs`, leaving all existing `Ω.abs` closures untouched when `mainPairs`/`pipePairs` are fresh. -/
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

/-- `[P1-A5]` Base offset inside `s_wire` (`outerChildSlotTysAt info r_short`) occupied by
    `mainOuterToPipeKeys` before the outlives consumer edges `(r_short, r_long)` begin. -/
def mainOutlWireBaseOffset (info : InferredSigSlots) (r_short : RegionVar) : Nat :=
  let ni := info.sig.nestedInnerRegions
  let outerOf := info.sig.outerRegionsOfInner
  ((ni.filter (fun ρ_in => (outerOf ρ_in).contains r_short)).flatMap
    (fun ρ_in => info.sig.output.dagOuterEdgeSlotTysFor r_short ρ_in)).length

/-- `[P1-A5]` Accumulate outlives `HandoffEdge`s for a fixed `r_short` across `longRegs`
    (`regs.filter (fun r_long => (outlChildren r_long).contains r_short)`), threading cumulative
    wire offset `off_out` inside `s_wire` (`(fun k => wirePreds.mainOutWire r_short (off_out + k))`). -/
noncomputable def mkCallOutlEdgesForShort {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (info : InferredSigSlots)
    (mainPairs : List (RegionVar × AbsId))
    (wirePreds : DagWirePreds T GF Eff pc ctx)
    (r_short : RegionVar) : Nat → List RegionVar → List (HandoffEdge ctx GF)
  | _, [] => []
  | off_out, r_long :: rest =>
    let slotTys := info.remEdgeSlotTysFor r_short r_long
    let tl := mkCallOutlEdgesForShort ctx info mainPairs wirePreds r_short (off_out + slotTys.length) rest
    match lookupDagAbsId? mainPairs r_short, lookupDagAbsId? mainPairs r_long with
    | some id_s, some id_l =>
      mkCallDagEdge ctx id_s id_l slotTys (fun k => wirePreds.mainOutWire r_short (off_out + k)) :: tl
    | _, _ => tl

private theorem mem_mkCallOutlEdgesForShort {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {info : InferredSigSlots}
    {mainPairs : List (RegionVar × AbsId)}
    {wirePreds : DagWirePreds T GF Eff pc ctx}
    {r_short : RegionVar} :
    ∀ {off_out : Nat} {longRegs : List RegionVar} {e : HandoffEdge ctx GF},
      e ∈ mkCallOutlEdgesForShort ctx info mainPairs wirePreds r_short off_out longRegs →
      ∃ r_long ∈ longRegs, ∃ off id_s id_l,
        lookupDagAbsId? mainPairs r_short = some id_s ∧
        lookupDagAbsId? mainPairs r_long = some id_l ∧
        e = mkCallDagEdge ctx id_s id_l (info.remEdgeSlotTysFor r_short r_long)
              (fun k => wirePreds.mainOutWire r_short (off + k))
  | _, [], _, h => by cases h
  | off_out, r_long :: rest, e, h => by
    simp only [mkCallOutlEdgesForShort] at h
    cases hds : lookupDagAbsId? mainPairs r_short with
    | none =>
      simp only [hds] at h
      obtain ⟨rl, hrl, off, id_s, id_l, hs, hl, he⟩ := mem_mkCallOutlEdgesForShort h
      rw [hds] at hs; cases hs
    | some id_s =>
      cases hdl : lookupDagAbsId? mainPairs r_long with
      | none =>
        simp only [hds, hdl] at h
        obtain ⟨rl, hrl, off, id_s', id_l', hs, hl, he⟩ := mem_mkCallOutlEdgesForShort h
        exact ⟨rl, .tail _ hrl, off, id_s', id_l', hds ▸ hs, hl, he⟩
      | some id_l =>
        simp only [hds, hdl, List.mem_cons] at h
        rcases h with rfl | htl
        · exact ⟨r_long, .head _, off_out, id_s, id_l, rfl, hdl, rfl⟩
        · obtain ⟨rl, hrl, off, id_s', id_l', hs, hl, he⟩ := mem_mkCallOutlEdgesForShort htl
          exact ⟨rl, .tail _ hrl, off, id_s', id_l', hds ▸ hs, hl, he⟩

/-- `[P1-A5]` All `pipe_ρ → main_ρ` (`remSlotTysFor ρ`) and offset-shifted `main_{r_short} → main_{r_long}`
    (`remEdgeSlotTysFor r_short r_long` at `off_out + k`) `HandoffEdge`s generated by a single DAG call. -/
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
  let outlChildren := outlivesChildrenFor info.sig
  let outlEdges := info.outlivesDagOrder.flatMap fun r_short =>
    mkCallOutlEdgesForShort ctx info mainPairs wirePreds r_short
      (mainOutlWireBaseOffset info r_short)
      (info.sig.activeRegions.filter (fun r_long => (outlChildren r_long).contains r_short))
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
  rcases he with ⟨ρ, _, hpe⟩ | ⟨r_short, _, hoe⟩
  · split at hpe <;> try cases hpe
    rename_i hni
    split at hpe <;> try cases hpe
    rename_i id_p id_m hdp hdm
    obtain ⟨A_p, hAp, hAp_id⟩ := hpipe_in_mem ρ id_p hni hdp
    obtain ⟨A_m, hAm, hAm_id, hpar⟩ := hpipe_mem ρ id_p id_m hni hdp hdm
    exact ⟨mkCallDagEdge_scoped ctx id_p id_m _ _, ⟨A_p, hAp, hAp_id⟩, ⟨A_m, hAm, hAm_id, hpar⟩⟩
  · obtain ⟨r_long, hrl_filt, off, id_s, id_l, hds, hdl, rfl⟩ := mem_mkCallOutlEdgesForShort hoe
    have hch : r_short ∈ outlivesChildrenFor info.sig r_long :=
      List.contains_iff_mem.mp (List.mem_filter.mp hrl_filt).2
    obtain ⟨A_s, hAs, hAs_id⟩ := hmain_mem r_short id_s hds
    obtain ⟨A_l, hAl, hAl_id, hpar⟩ := houtl_mem r_long r_short id_s id_l hch hds hdl
    exact ⟨mkCallDagEdge_scoped ctx id_s id_l _ _, ⟨A_s, hAs, hAs_id⟩, ⟨A_l, hAl, hAl_id, hpar⟩⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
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

/-- Exact `inKeys` for `main_ρ` installed by `registerCallBacksAux`. -/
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

/-- Exact `outKeys` for `main_ρ` installed by `registerCallBacksAux`. -/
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

/-- Exact `inKeys` for `pipe_ρ` installed by `registerCallBacksAux`. -/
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

/-- Exact `outKeys` for `pipe_ρ` installed by `registerCallBacksAux`. -/
def callPipeOutSlotKeys (info : InferredSigSlots)
    (innerOrigin : LLBC.Loan → LLBC.Loan) (retVal? : Option SymVal)
    (ρ : RegionVar) (id_p id_m : AbsId) : List BackSlotKey :=
  let n_ret_nest := (info.sig.output.nestedMutInnerSlotsAt ρ).length
  let n_rem := (info.remSlotTysFor ρ).length
  let pipeRetNestKeys := match retVal? with
    | some v_ret => callPipeOutKeysAt innerOrigin ρ info.sig.output v_ret
    | none => (List.range n_ret_nest).map (BackSlotKey.edge id_p id_p)
  pipeRetNestKeys ++ (List.range n_rem).map (BackSlotKey.edge id_p id_m)

/-- Single-region step of `registerCallBacksAux` (`regs = [ρ]`). -/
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

/-- Lift `PipeBackClosureSpec` into `OwnAbsDagEntry` via `OwnAbsDagEntry_of_makeCallBack` (`M63` §1). -/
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
    `dagCallEdgePred_of_write_slice`. -/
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

omit [LLBCBaseGS GF] in
/-- `[P1-A5]` Package an offset-shifted outlives wire slice `(s_wire.drop off_out).take slotTys.length`
    (where `s_wire = (unpackRightProd ctx τs a).drop off_base` in `OwnMainSlotTuple`) directly into
    `(mkCallDagEdge ctx prodId consId slotTys (fun k => wirePred (off_out + k))).pred m'`. -/
theorem callDag_outlEdge_of_s_wire_slice {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {m m' : SlotValMap ctx}
    {ks : List BackSlotKey} {τs : List SymTy} {a : rightProdType (τs.map ctx.carrier)}
    (hnd : ks.Nodup) (hlen : ks.length = τs.length)
    (hw : writeSlotKeysRightProd ctx m ks τs a = some m')
    (prodId consId : AbsId) (off_base off_out : Nat) (slotTys : List SymTy)
    (wirePred : Nat → (τ : SymTy) → ctx.carrier τ → IProp GF)
    (hks_slice : (ks.drop (off_base + off_out)).take slotTys.length =
      (List.range slotTys.length).map (BackSlotKey.edge prodId consId))
    (hτs_slice : (τs.drop (off_base + off_out)).take slotTys.length = slotTys) :
    let s_wire := (unpackRightProd ctx τs a).drop off_base
    ([∗list] k ↦ p ∈ (s_wire.drop off_out).take slotTys.length, wirePred (off_out + k) p.1 p.2) ⊢@{IProp GF}
      (mkCallDagEdge ctx prodId consId slotTys (fun k => wirePred (off_out + k))).pred m' := by
  intro s_wire
  have hdrop : s_wire.drop off_out = (unpackRightProd ctx τs a).drop (off_base + off_out) := by
    dsimp only [s_wire]; rw [List.drop_drop]
  rw [hdrop]
  exact callDag_edge_of_write_slice hnd hlen hw prodId consId (off_base + off_out) slotTys
    (fun k => wirePred (off_out + k)) hks_slice hτs_slice

/-- Per-region DAG callback installation bundle (`CallDagRegionPack`). -/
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
    (A_in P_in A_out pipeEntries mainEntries : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal)
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (F_abs' : AbsId → List AbsEntryFrac) (ρ : RegionVar) : Type 2 where
  mainRes : IProp GF := iprop(emp)
  pipeRes : IProp GF := iprop(emp)
  buildMain :
    ρ ∈ info.outlivesDagOrder →
      let ni := info.sig.nestedInnerRegions
      let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
      let mainOutlParents := (outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? mainPairs)
      let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
      let A_m : RegionAbs :=
        { id := id_main, regions := [ρ]
          parents := if ni.contains ρ then id_pipe :: mainOutlParents else mainOutlParents
          entries := mainEntries ρ, canEnd := true }
      ∀ (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
          (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap),
        env_call.backs id_main =
          makeCallBack ctx
            (callMainInSlotKeys info mainPairs pipePairs A_out retVal? ρ id_main)
            (callMainOutSlotKeys info mainPairs pipePairs A_in env_call.innerOrigin argVals? retVal? ρ id_main)
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) cl →
        mainRes -∗
        MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ cl -∗
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env_call edges' A_m (F_abs' id_main)
  buildPipe :
    ρ ∈ info.outlivesDagOrder →
      info.sig.nestedInnerRegions.contains ρ = true →
        let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
        let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
        let pipeParents := ((info.sig.outerRegionsOfInner ρ).filter (info.sig.activeRegions.contains ·)).filterMap
          (lookupDagAbsId? mainPairs)
        let A_p : RegionAbs :=
          { id := id_pipe, regions := [ρ], parents := pipeParents, entries := pipeEntries ρ, canEnd := true }
        ∀ (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) ctx.adtMap),
          env_call.backs id_pipe =
            makeCallBack ctx
              (callPipeInSlotKeys info mainPairs P_in env_call.innerOrigin argVals? retVal? ρ id_pipe)
              (callPipeOutSlotKeys info env_call.innerOrigin retVal? ρ id_pipe id_main)
              (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) cl →
          pipeRes -∗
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

/-- Pure callback-table agreement along `regs` between `env_call.backs` and `backs`. -/
def CallBacksInstalledOn
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal)
    (env_call : SymExecEnv ctx) :
    (regs : List RegionVar) →
    rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)) → Prop
  | [], _ => True
  | [ρ], br =>
    let id_m := (lookupDagAbsId? mainPairs ρ).getD 0
    if hni : info.sig.nestedInnerRegions.contains ρ = true then
      let id_p := (lookupDagAbsId? pipePairs ρ).getD 0
      let p : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) ctx.adtMap ×
          BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
        cast (by dsimp only [List.map, rightProdType, BackRegionClosure]; simp only [hni, ↓reduceIte]) br
      env_call.backs id_m = makeCallBack ctx
        (callMainInSlotKeys info mainPairs pipePairs A_out retVal? ρ id_m)
        (callMainOutSlotKeys info mainPairs pipePairs A_in env_call.innerOrigin argVals? retVal? ρ id_m)
        (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) p.2 ∧
      env_call.backs id_p = makeCallBack ctx
        (callPipeInSlotKeys info mainPairs P_in env_call.innerOrigin argVals? retVal? ρ id_p)
        (callPipeOutSlotKeys info env_call.innerOrigin retVal? ρ id_p id_m)
        (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) p.1
    else
      have hni_f : info.sig.nestedInnerRegions.contains ρ = false := Bool.eq_false_iff.mpr hni
      let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
          (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
        cast (by dsimp only [List.map, rightProdType, BackRegionClosure]; simp only [hni_f, Bool.false_eq_true, ↓reduceIte]) br
      env_call.backs id_m = makeCallBack ctx
        (callMainInSlotKeys info mainPairs pipePairs A_out retVal? ρ id_m)
        (callMainOutSlotKeys info mainPairs pipePairs A_in env_call.innerOrigin argVals? retVal? ρ id_m)
        (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) cl
  | ρ₁ :: ρ₂ :: rest, (br₁, tl) =>
    CallBacksInstalledOn ctx info mainPairs pipePairs A_in P_in A_out argVals? retVal? env_call [ρ₁] br₁ ∧
    CallBacksInstalledOn ctx info mainPairs pipePairs A_in P_in A_out argVals? retVal? env_call (ρ₂ :: rest) tl
termination_by regs _ => regs.length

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
    (A_in P_in A_out pipeEntries mainEntries : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal)
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (F_abs' : AbsId → List AbsEntryFrac)
    (packs : ∀ ρ, CallDagRegionPack env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx'
      env_call edges' opaqueSpec TermPost info mainPairs pipePairs A_in P_in A_out pipeEntries mainEntries
      argVals? retVal? binds retCur wirePreds F_abs' ρ) :
    ∀ (regs : List RegionVar) (_hsub : ∀ ρ ∈ regs, ρ ∈ info.outlivesDagOrder)
      (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap))),
      CallBacksInstalledOn ctx info mainPairs pipePairs A_in P_in A_out argVals? retVal? env_call regs backs →
      ([∗list] ρ ∈ regs,
        iprop((packs ρ).mainRes ∗
          if info.sig.nestedInnerRegions.contains ρ then (packs ρ).pipeRes else emp)) -∗
      BackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt regs backs -∗
        [∗list] A ∈ buildDagAbsListAux info mainPairs pipePairs pipeEntries mainEntries true regs,
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env_call edges' A (F_abs' A.id)
  | [], _, _, _ => by
    rw [BackTupleSpecAux.eq_def]; simp only [buildDagAbsListAux, List.flatMap_nil]
    iintro _ _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | [ρ], hsub, br, hinst => by
    rw [BackTupleSpecAux.eq_def, CallBacksInstalledOn.eq_def] at *
    have hρ : ρ ∈ info.outlivesDagOrder := hsub ρ (.head _)
    by_cases hni : info.sig.nestedInnerRegions.contains ρ = true
    · simp only [hni, ↓reduceDIte] at hinst
      simp only [buildDagAbsListAux, List.flatMap_cons, List.flatMap_nil, List.append_nil, hni, ↓reduceDIte, ↓reduceIte]
      let p : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) ctx.adtMap ×
          BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
        cast (by dsimp only [List.map, rightProdType, BackRegionClosure]; simp only [hni, ↓reduceIte]) br
      iintro Hres ⟨Hpipe, Hmain⟩
      icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).mp $$ Hres with ⟨Hmr, Hpr0⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hpr0 Hpipe]
      · ihave Hpr : (packs ρ).pipeRes $$ [Hpr0]
        · simp only [hni, ↓reduceIte]; iexact Hpr0
        iapply ((packs ρ).buildPipe hρ hni p.1 hinst.2) $$ Hpr Hpipe
      · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
        have hmain := (packs ρ).buildMain hρ p.2 hinst.1
        simp only [hni, ↓reduceIte] at hmain
        iapply hmain $$ Hmr Hmain
    · simp only [hni] at hinst
      have hni_f : info.sig.nestedInnerRegions.contains ρ = false := Bool.eq_false_iff.mpr hni
      simp only [buildDagAbsListAux, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hni_f, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
          (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
        cast (by dsimp only [List.map, rightProdType, BackRegionClosure]; simp only [hni_f, Bool.false_eq_true, ↓reduceIte]) br
      iintro Hres Hmain
      icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).mp $$ Hres with ⟨Hmr, _⟩
      iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
      have hmain := (packs ρ).buildMain hρ cl hinst
      simp only [hni_f, Bool.false_eq_true, ↓reduceIte] at hmain
      iapply hmain $$ Hmr Hmain
  | r1 :: r2 :: rs, hsub, (br₁, tl), hinst => by
    rw [BackTupleSpecAux.eq_def, CallBacksInstalledOn.eq_def] at *
    iintro Hres ⟨Hhd, Htl⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hres with ⟨Hres1, Hrest⟩
    have hflat : buildDagAbsListAux info mainPairs pipePairs pipeEntries mainEntries true (r1 :: r2 :: rs) =
        buildDagAbsListAux info mainPairs pipePairs pipeEntries mainEntries true [r1] ++
        buildDagAbsListAux info mainPairs pipePairs pipeEntries mainEntries true (r2 :: rs) := by
      simp [buildDagAbsListAux]
    rw [hflat]
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hres1 Hhd]
    · iapply (buildDagAbsList_ownAbsDagEntries env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx'
        env_call edges' opaqueSpec TermPost info mainPairs pipePairs A_in P_in A_out pipeEntries mainEntries
        argVals? retVal? binds retCur wirePreds F_abs' packs [r1]
        (fun r hr => by rw [List.mem_singleton] at hr; rw [hr]; exact hsub r1 (.head _))
        br₁ hinst.1) $$ [Hres1] Hhd
      iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; iexact Hres1
    · iapply (buildDagAbsList_ownAbsDagEntries env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx'
        env_call edges' opaqueSpec TermPost info mainPairs pipePairs A_in P_in A_out pipeEntries mainEntries
        argVals? retVal? binds retCur wirePreds F_abs' packs (r2 :: rs)
        (fun r hr => hsub r (.tail _ hr)) tl hinst.2) $$ Hrest Htl
termination_by regs _ _ _ => regs.length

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

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem callDag_list_perm_filter_not {α : Type} (p : α → Bool) :
    ∀ xs : List α, xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => .nil
  | x :: xs => by
    have ih := callDag_list_perm_filter_not p xs
    cases hp : p x with
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons x
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons x).trans List.perm_middle.symm

/-- Build `OwnAbsShrEntryEager ... [] A fs` directly from unwrapped `InterpAbsEntriesF`
    (since all pushed call abstractions keep `wit.shrReqs A.id = []` while `ShrReturnWands`
    live inside `wit.callShrBag.wands`). -/
theorem ownAbsShrEntryEager_of_interpAbsEntriesF_nil
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB_free : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (A : RegionAbs) (fs : List AbsEntryFrac) :
    InterpAbsEntriesF env L Γ Γ_symB_free S γt A.entries fs ⊢@{IProp GF}
      OwnAbsShrEntryEager env L Γ Γ_symB_free S γt [] A fs := by
  have hp : (A.entries.zip fs).Perm
      ((A.entries.zip fs).filter (fun p => p.1.isLoanShr) ++
       (A.entries.zip fs).filter (fun p => !p.1.isLoanShr)) :=
    callDag_list_perm_filter_not (fun p => p.1.isLoanShr) (A.entries.zip fs)
  unfold InterpAbsEntriesF OwnAbsShrEntryEager
  iintro ⟨%hl, Hall⟩
  icases (BigSepL.bigSepL_perm (PROP := IProp GF) hp).1 $$ Hall with Hsplit
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hsplit with ⟨Hl, Hnl⟩
  isplitr; · ipureintro; exact hl
  iframe Hl Hnl

/-- Phase-2 batch push of fresh call abstractions `As` into `InterpAbsShrDagEager` keeping
    `shrReqs` unchanged (`wit.shrReqs A.id = []` for all `A ∈ As`). -/
theorem callDag_interpAbsShrDagEager_pushAbsList
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB_free : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {F_abs_free F_abs_free' : AbsId → List AbsEntryFrac} {Ω : SymState} (As : List RegionAbs)
    (hAs_fresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
    (hF_old : ∀ B ∈ Ω.abs, F_abs_free' B.id = F_abs_free B.id) :
    InterpAbsShrDagEager env L Γ Γ_symB_free S γt shrReqs F_abs_free Ω -∗
    ([∗list] A ∈ As, OwnAbsShrEntryEager env L Γ Γ_symB_free S γt [] A (F_abs_free' A.id)) -∗
    InterpAbsShrDagEager env L Γ Γ_symB_free S γt shrReqs F_abs_free' (Ω.pushAbsList As) := by
  unfold InterpAbsShrDagEager
  iintro ⟨%⟨hnd, hmem, hfr⟩, Hlist⟩ HAs
  have hfm_new : (As.flatMap fun A => shrReqs A.id) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨A, hA, hxA⟩
    rw [hfr A.id (hAs_fresh A hA)] at hxA
    cases hxA
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_⟩
    · simp only [SymState.pushAbsList, List.flatMap_append, hfm_new, List.append_nil]
      exact hnd
    · intro B hB p hp
      simp only [SymState.pushAbsList, List.mem_append] at hB
      rcases hB with hB | hB
      · exact hmem B hB p hp
      · rw [hfr B.id (hAs_fresh B hB)] at hp; cases hp
    · intro aid haid
      exact hfr aid (fun ⟨B, hB, hid⟩ => haid ⟨B, by simp [SymState.pushAbsList, hB], hid⟩)
  · simp only [SymState.pushAbsList]
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hlist]
    · iapply (callDag_bigSepL_congr Ω.abs
        (fun B => OwnAbsShrEntryEager env L Γ Γ_symB_free S γt (shrReqs B.id) B (F_abs_free B.id))
        (fun B => OwnAbsShrEntryEager env L Γ Γ_symB_free S γt (shrReqs B.id) B (F_abs_free' B.id))
        (fun B hB => by rw [hF_old B hB])) $$ Hlist
    · iapply (callDag_bigSepL_congr As
        (fun A => OwnAbsShrEntryEager env L Γ Γ_symB_free S γt [] A (F_abs_free' A.id))
        (fun A => OwnAbsShrEntryEager env L Γ Γ_symB_free S γt (shrReqs A.id) A (F_abs_free' A.id))
        (fun A hA => by rw [hfr A.id (hAs_fresh A hA)])) $$ HAs

private abbrev CallShrRegionWandProp
    (S : ShrLoanPin T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (retLoans : List (LLBC.Loan × Qp)) (parkedIn : List CallParkedBorrow) (held : IProp GF) : Prop :=
  held -∗
  NaPool γt (↑unsyncN) -∗
  InterpAbsLoanShrIn S L γt retLoans -∗
  |={⊤}=> NaPool γt (↑unsyncN) ∗
    InterpAbsLoanShrIn S L γt (parkedIn.map fun p => (p.ℓ_in, p.q_in))

/-- Construct a `CallShrRegionWand` at call push (`ownerAid`, `retCollected := []`, `hinTokens := .rfl`)
    ready to be installed into `wit.callShrBag.wands`. -/
noncomputable def mkCallShrRegionWand
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (ownerAid : AbsId)
    (retLoans : List (LLBC.Loan × Qp))
    (parkedIn : List CallParkedBorrow)
    (held : IProp GF)
    (wand : @CallShrRegionWandProp T iT GF hlc iInv iMem iBase Eff pc S L γt retLoans parkedIn held) :
    CallShrRegionWand T GF Eff pc S L γt := by
  refine @CallShrRegionWand.mk T iT GF hlc iInv iMem iBase Eff pc S L γt ownerAid retLoans [] parkedIn held
    (InterpAbsLoanShrIn S L γt (parkedIn.map fun p => (p.ℓ_in, p.q_in))) ?_ ?_
  · exact wand
  · iintro H; iexact H

theorem mkCallShrRegionWand_inv
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (ownerAid : AbsId)
    (retLoans : List (LLBC.Loan × Qp))
    (parkedIn : List CallParkedBorrow)
    (held : IProp GF)
    (wand : @CallShrRegionWandProp T iT GF hlc iInv iMem iBase Eff pc S L γt retLoans parkedIn held) :
    held ⊢@{IProp GF}
      @CallShrRegionWand.inv T iT GF hlc iInv iMem iBase Eff pc S L γt
        (@mkCallShrRegionWand T iT GF hlc iInv iMem iBase Eff pc S L γt ownerAid retLoans parkedIn held wand) := by
  unfold CallShrRegionWand.inv mkCallShrRegionWand; dsimp only
  rw [InterpAbsLoanShrIn_nil]
  iintro Hheld; iframe Hheld

/-- Batch-install `newWands` (derived from callee `ShrReturnWands`) into `CallShrWandsBag`,
    preserving `inv`, `cancelledFracSym`, and `symBFreeCoherent`. -/
theorem call_callShrWandsBag_pushList
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt)
    (newWands : List (CallShrRegionWand T GF Eff pc S L γt)) :
    let bag' : CallShrWandsBag T GF Eff pc S L γt := { bag with wands := newWands ++ bag.wands }
    (([∗list] w ∈ newWands, w.inv) ∗ bag.inv ⊣⊢@{IProp GF} bag'.inv) ∧
    ((∀ w ∈ newWands, ∀ p ∈ w.parkedIn, p.isCancelled = false) →
      ∀ ℓ_root, bag'.cancelledFracSym ℓ_root = bag.cancelledFracSym ℓ_root) ∧
    (∀ Γ_symB Γ_symB_free,
      CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag →
      CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag') := by
  refine ⟨?_, fun hnc ℓ_root => ?_, fun _ _ hsb => hsb⟩
  · unfold CallShrWandsBag.inv; dsimp only
    isplit
    · iintro ⟨Hnew, Hold, Hrel⟩
      isplitr [Hrel]
      · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hnew Hold
      · iexact Hrel
    · iintro ⟨Hall, Hrel⟩
      icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hall with ⟨Hnew, Hold⟩
      iframe Hnew Hold Hrel
  · unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs; dsimp only
    rw [List.flatMap_append, List.sum_append]
    suffices h0 : (newWands.flatMap fun w => w.parkedIn.map fun p =>
        if p.isCancelled && (p.ℓ_in == ℓ_root) then p.q_in.val else (0 : Rat)).sum = 0 by
      rw [h0, Rat.zero_add]
    have hps : ∀ (ps : List CallParkedBorrow), (∀ p ∈ ps, p.isCancelled = false) →
        (ps.map fun p => if p.isCancelled && (p.ℓ_in == ℓ_root) then p.q_in.val else (0 : Rat)).sum = 0 := by
      intro ps hps0
      induction ps with
      | nil => rfl
      | cons p ps ihp =>
        simp only [List.map_cons, List.sum_cons, hps0 p (.head _), Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, ihp (fun q hq => hps0 q (.tail _ hq)), Rat.zero_add]
    induction newWands with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.flatMap_cons, List.sum_append, ih (fun z hz => hnc z (.tail _ hz)), Rat.add_zero]
      exact hps w.parkedIn (hnc w (.head _))

/-- Full inductive `registerCallBacks` → `InterpAbsDag` lifting theorem (`M63` §1). -/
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
    (hinst_backs : CallBacksInstalledOn ctx info mainPairs pipePairs A_in P_in A_out
      (some argVals) (some v_ret)
      (registerCallBacks ctx info mainPairs pipePairs A_in P_in A_out P_out backs env_mint
        (some argVals) (some v_ret)) info.outlivesDagOrder backs)
    (packs : ∀ ρ, CallDagRegionPack env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx'
      (registerCallBacks ctx info mainPairs pipePairs A_in P_in A_out P_out backs env_mint
        (some argVals) (some v_ret))
      edges' opaqueSpec TermPost info mainPairs pipePairs A_in P_in A_out pipeEntries mainEntries
      (some argVals) (some v_ret) binds retCur wirePreds F_abs' ρ) :
    let As := buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries true
    let env_call := registerCallBacks ctx info mainPairs pipePairs A_in P_in A_out P_out backs
      env_mint (some argVals) (some v_ret)
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω_args env_mint -∗
    ([∗list] ρ ∈ info.outlivesDagOrder,
      iprop((packs ρ).mainRes ∗
        if info.sig.nestedInnerRegions.contains ρ then (packs ρ).pipeRes else emp)) -∗
    BackTupleSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt backs -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' edges' F_abs'
      (Ω_args.pushAbsList As) env_call := by
  intro As env_call
  iintro Hdag Hres Hbacks
  ihave Hdag' := (InterpAbsDag_congr_F_len (F_abs₁ := F_abs) (F_abs₂ := F_abs')
    (fun B hB => by rw [hpres_F B hB])).1 $$ Hdag
  iapply (InterpAbsDag_pushAbsList (F_abs := F_abs')
    hwf_c' hwf_e' hcoh' hmut' hsr' hbacks_ne hio' hwire_u' hret_u'
    (fun B hB => by simpa only [hpres_F B hB] using hpres_old B hB)) $$ Hdag'
  rw [← buildDagAbsListAux_eq_buildDagAbsList]
  iapply (buildDagAbsList_ownAbsDagEntries env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx'
    env_call edges' opaqueSpec TermPost info mainPairs pipePairs A_in P_in A_out pipeEntries mainEntries
    (some argVals) (some v_ret) binds retCur wirePreds F_abs' packs info.outlivesDagOrder
    (fun _ h => h) backs hinst_backs) $$ Hres
  unfold BackTupleSpec
  iexact Hbacks

end CallDagRegistration

/-! ## Section 2: Phase-2 7-Field `CharonWireCoherent` & `CharonCallExtPinInv` Preservation Across `SymEval.call` -/

section CallWireAndExtPinPreservation

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Alias for `FnSoundInitAndFinalCore.initResAbsIds` (`M64`). -/
abbrev callInitResAbsIds (initRes : InitSymResult) : List AbsId :=
  initResAbsIds initRes

/-- Alias for `FnSoundInitAndFinalCore.initResExtProjKeys` (`M64`). -/
abbrev callInitResExtProjKeys (initRes : InitSymResult) : List (SymId × RegionVar) :=
  initResExtProjKeys initRes

/-- Alias for `FnSoundInitAndFinalCore.initResExtProjSyms` (`M64`). -/
abbrev callInitResExtProjSyms (initRes : InitSymResult) : List SymId :=
  initResExtProjSyms initRes

/-- Unified 25-field Phase-2 raw-hook pinning invariant (`FnSoundInitAndFinalCore.CharonExtPinInvData`). -/
abbrev CharonCallExtPinInvData {krate : Crate} {fd : FunDecl} :=
  @CharonExtPinInvData T _ GF hlc _ _ _ Eff pc krate fd

/-- Unified single-witness `CharonExtPinHook` (`FnSoundInitAndFinalCore.charonExtPinHook`). -/
abbrev charonCallExtPinHook {krate : Crate} {fd : FunDecl} :=
  @charonExtPinHook T _ GF hlc _ _ _ Eff pc krate fd

/-- Unified witness-indexed 25-field pinning invariant (`FnSoundInitAndFinalCore.CharonFnExtPinInv`). -/
abbrev CharonCallExtPinInv {krate : Crate} {fd : FunDecl} :=
  @CharonFnExtPinInv T _ GF hlc _ _ _ Eff pc krate fd

/-- Prove 25-field `CharonFnExtPinInv` (`CharonCallExtPinInv`) preservation across a fresh DAG
    `SymEval.call` extending `Ω_args` with `canEnd = true` abstractions `As`, fresh loans/syms,
    and `callNewEdges`, delegating directly to `CharonExtPinInvData.step_core`. -/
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
    (hsr_proj : ∀ p ∈ initResExtProjKeys initRes, ExtProjKeyFixed initRes p →
      wit_dest.slotRes (.proj p.1 p.2) = wit_args.slotRes (.proj p.1 p.2))
    (hU_ext : ∀ ρ ∈ initRes.info.outlivesDagOrder, ∀ ℓ v τ e_sl,
      .borrowMut ℓ v ∈ initRes.extEntries ρ → v.absBorrowMutPointeeTy? = some τ →
      ovsStripPatternsCore τ = .slice e_sl → wit_dest.U (L₀ ℓ) = wit_args.U (L₀ ℓ))
    (hshrReqs_old : ∀ aid ∈ initResAbsIds initRes, wit_dest.shrReqs aid = wit_args.shrReqs aid)
    (hF_abs_old : ∀ B ∈ Ω_args.abs, wit_dest.F_abs B.id = wit_args.F_abs B.id)
    (hnewEdges : ∀ e ∈ wit_dest.edges,
      e ∈ wit_args.edges ∨
      (∃ A ∈ As, e.prodId = A.id) ∧ (∃ C ∈ As, e.consId = C.id))
    (hedgeRes_pres : ∀ p c m,
      (p ∈ initResAbsIds initRes ∨ c ∈ initResAbsIds initRes) →
      wit_dest.ectx.edgeRes p c m ⊣⊢@{IProp GF} wit_args.ectx.edgeRes p c m)
    (hret_pres : ∀ r ∈ wit_dest.extShrRetired,
      r ∈ wit_args.extShrRetired ∧ wit_dest.S.get? r.2.1 = wit_args.S.get? r.2.1)
    (hret_mono : ∀ r ∈ wit_args.extShrRetired, r ∈ wit_dest.extShrRetired)
    (hAs_no_extProj : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ σ ty R,
      (e = .projLoans σ ty R ∨ ∃ b, A.canEnd = true ∧ e = .symProj σ ty R b) →
      σ ∉ initResExtProjSyms initRes) :
    CharonCallExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_dest env_dest wit_dest :=
  hpin.step_core
    (fun ℓ hℓ => hL_ext ℓ (List.mem_append_left _ hℓ))
    (fun ℓ hℓ => hL_ext ℓ (List.mem_append_right _ hℓ))
    (fun ℓ ty hst => by
      obtain ⟨h1, h2⟩ := hpin.staticSub ℓ ty hst
      have hmem : ℓ ∈ Ω_args.allLoans :=
        (mem_allLoans_iff_containsLoan Ω_args ℓ).mpr (Or.inr (Or.inr (Or.inl (by simp [h1]))))
      exact ⟨hdest_stat ℓ ty h1, (hL_pres ℓ hmem).trans h2⟩)
    hS_ext hsr_mut
    (fun ρ hρ ℓ v τ e_sl he hpt hsl =>
      (hU_ext ρ hρ ℓ v τ e_sl he hpt hsl).trans (hpin.extMutUNone ρ hρ ℓ v τ e_sl he hpt hsl))
    hsr_proj
    (fun p hp => let ⟨A, hA, hr⟩ := hpin.initMainAlive p hp; ⟨A, hdest_abs ▸ List.mem_append_left _ hA, hr⟩)
    (fun p hp => let ⟨A, hA, hr⟩ := hpin.initPipeAlive p hp; ⟨A, hdest_abs ▸ List.mem_append_left _ hA, hr⟩)
    (fun A hA hnc => by
      rw [hdest_abs, List.mem_append] at hA
      rcases hA with h1 | h2
      · exact hpin.nonEndOnlyInit A h1 hnc
      · rw [hAs_canEnd A h2] at hnc; cases hnc)
    (fun A hA hnc => by
      have hA' : A ∈ (Ω_args.pushAbsList As).abs := by simpa [SymState.pushAbsList, ← hdest_abs] using hA
      rcases List.mem_append.mp hA' with h1 | h2
      · exact (fn_uniqueAbsAt_of_map_id_eq (congrArg (List.map RegionAbs.id) hdest_abs)).mpr
          (fn_uniqueAbsAt_pushAbsList_of_fresh (hpin.nonEndAbsUnique A h1 hnc) ⟨A, h1, rfl⟩ hAs_fresh)
      · rw [hAs_canEnd A h2] at hnc; cases hnc)
    (fun e he => by
      rcases hnewEdges e he with h1 | ⟨⟨A, hA, hpid⟩, ⟨C, hC, hcid⟩⟩
      · exact hpin.noInitEdges e h1
      · exact ⟨hpin.not_mem_initRes_of_fresh (hpid ▸ hAs_fresh A hA),
               hpin.not_mem_initRes_of_fresh (hcid ▸ hAs_fresh C hC)⟩)
    hedgeRes_pres
    (fun r hr => let ⟨hr_old, hSeq⟩ := hret_pres r hr; hSeq.trans (hpin.extShrRetiredPin r hr_old))
    (fun aid ha => (hshrReqs_old aid ha).trans (hpin.initShrReqsEmpty aid ha))
    (fun p hp ℓ τ he => let ⟨A, hA, hAid, hzip⟩ := hpin.initExtShrFracOne p hp ℓ τ he
      ⟨A, hdest_abs ▸ List.mem_append_left _ hA, hAid, (hF_abs_old A hA).symm ▸ hzip⟩)
    (fun ℓ_p hℓ => by
      rcases hpin.initOutShrAliveOrRetired ℓ_p hℓ with
        ⟨ℓ_now, snap, A, hA, haid, hmem, hL, hSp, hSome⟩ | ⟨r, hr, hreq, hq1, hSp⟩
      · have hl_mem : ℓ_now ∈ Ω_args.allLoans := (mem_allLoans_iff_containsLoan Ω_args ℓ_now).mpr
          (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr
            ⟨.loanShr ℓ_now snap, hmem, by simp [AbsProjEntry.containsLoan]⟩⟩)))
        have hSeq := hS_out ℓ_p hℓ
        exact Or.inl ⟨ℓ_now, snap, A, hdest_abs ▸ List.mem_append_left _ hA, haid, hmem,
          (hL_pres ℓ_now hl_mem).trans hL, hSeq.trans hSp, hSeq.symm ▸ hSome⟩
      · exact Or.inr ⟨r, hret_mono r hr, hreq, hq1, (hS_out ℓ_p hℓ).trans hSp⟩)
    (fun A hA e he σ ty R hor => by
      rw [hdest_abs, List.mem_append] at hA
      rcases hA with hA1 | hA2
      · exact hpin.noExtProjLoans A hA1 e he σ ty R hor
      · exact hAs_no_extProj A hA2 e he σ ty R hor)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Prove Phase-2 7-field `CharonWireCoherent` preservation across a fresh DAG `SymEval.call`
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
    (h_no_cross_child : ∀ A ∈ Ω_args.abs, ∀ C ∈ As, A.id ∉ C.parents)
    (h_no_old_child : ∀ A ∈ As, ∀ C ∈ Ω_args.abs, A.id ∉ C.parents)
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
      rcases hcase with ⟨P, hP, hpar, ℓ₀, v₀, ty₀, he, hpt, htb, hio, hgb⟩ |
          ⟨M, hM, hparM, hnc⟩
      · exact Or.inl ⟨P, hdest_abs ▸ List.mem_append_left _ hP, hpar, ℓ₀, v₀, ty₀, he, hpt, htb,
          ((h_old_io P hP).1 ℓ₀ v₀ he).trans hio, hgb⟩
      · exact Or.inr ⟨M, hdest_abs ▸ List.mem_append_left _ hM, hparM, hnc⟩
    · obtain ⟨hr, hne, hcase⟩ := h_new_wire.innerIn_backed C h2 o r τ hm
      refine ⟨hr, hne, ?_⟩
      rcases hcase with ⟨P, hP, hpar, hrest⟩ | ⟨M, hM, hparM, hnc⟩
      · exact Or.inl ⟨P, hdest_abs ▸ List.mem_append_right _ hP, hpar, hrest⟩
      · exact Or.inr ⟨M, hdest_abs ▸ List.mem_append_right _ hM, hparM, hnc⟩
  innerOut_backed P hP o r τ hm := by
    rw [hdest_abs, List.mem_append] at hP
    rcases hP with h1 | h2
    · rw [(h_old_ectx P h1).2.1] at hm
      obtain ⟨hr, hne, hcase⟩ := hw_args.innerOut_backed P h1 o r τ hm
      refine ⟨hr, hne, ?_⟩
      rcases hcase with ⟨A_loan, hA, hpar, ℓ, ty_in, he, htb, hio, hgb⟩ |
          ⟨M, hM, hparM, hnc⟩
      · exact Or.inl ⟨A_loan, hdest_abs ▸ List.mem_append_left _ hA, hpar, ℓ, ty_in, he, htb,
          ((h_old_io A_loan hA).2 ℓ ty_in he).trans hio, hgb⟩
      · exact Or.inr ⟨M, hdest_abs ▸ List.mem_append_left _ hM, hparM, hnc⟩
    · obtain ⟨hr, hne, hcase⟩ := h_new_wire.innerOut_backed P h2 o r τ hm
      refine ⟨hr, hne, ?_⟩
      rcases hcase with ⟨A_loan, hA, hpar, hrest⟩ | ⟨M, hM, hparM, hnc⟩
      · exact Or.inl ⟨A_loan, hdest_abs ▸ List.mem_append_right _ hA, hpar, hrest⟩
      · exact Or.inr ⟨M, hdest_abs ▸ List.mem_append_right _ hM, hparM, hnc⟩
  loanMut_origin_ty_compat A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ ℓ₂ ty₂ he₂ hio_eq r τ₁ τ₂ hgb₁ hgb₂ := by
    rw [hdest_abs, List.mem_append] at hA₁ hA₂
    rcases hA₁ with h1a | h1b <;> rcases hA₂ with h2a | h2b
    · rw [(h_old_io A₁ h1a).2 ℓ₁ ty₁ he₁, (h_old_io A₂ h2a).2 ℓ₂ ty₂ he₂] at hio_eq
      exact hw_args.loanMut_origin_ty_compat A₁ h1a ℓ₁ ty₁ he₁ A₂ h2a ℓ₂ ty₂ he₂ hio_eq r τ₁ τ₂ hgb₁ hgb₂
    · exact h_origin_disj A₁ h1a ℓ₁ ty₁ he₁ A₂ h2b ℓ₂ ty₂ he₂ hio_eq r τ₁ τ₂ hgb₁ hgb₂
    · exact (h_origin_disj A₂ h2a ℓ₂ ty₂ he₂ A₁ h1b ℓ₁ ty₁ he₁ hio_eq.symm r τ₂ τ₁ hgb₂ hgb₁).symm
    · exact h_new_wire.loanMut_origin_ty_compat A₁ h1b ℓ₁ ty₁ he₁ A₂ h2b ℓ₂ ty₂ he₂ hio_eq r τ₁ τ₂ hgb₁ hgb₂
  borrowMut_origin_inj A hA hcan ℓ₁ v₁ ty₁ he₁ hp₁ hb₁ ℓ₂ v₂ ty₂ he₂ hp₂ hb₂ hne := by
    rw [hdest_abs, List.mem_append] at hA
    rcases hA with h1 | h2
    · rw [(h_old_io A h1).1 ℓ₁ v₁ he₁, (h_old_io A h1).1 ℓ₂ v₂ he₂]
      exact hw_args.borrowMut_origin_inj A h1 hcan ℓ₁ v₁ ty₁ he₁ hp₁ hb₁ ℓ₂ v₂ ty₂ he₂ hp₂ hb₂ hne
    · exact h_new_wire.borrowMut_origin_inj A h2 hcan ℓ₁ v₁ ty₁ he₁ hp₁ hb₁ ℓ₂ v₂ ty₂ he₂ hp₂ hb₂ hne
  innerOut_unsplit_complete_exact A_outer hA ℓ ty_in he hb r τ hr hcr hgb hchild := by
    rcases hchild with ⟨P₀, hP₀, hpar₀, hr₀⟩
    rw [hdest_abs, List.mem_append] at hA hP₀
    rcases hA with hA1 | hA2
    · rcases hP₀ with hP₀1 | hP₀2
      · obtain ⟨P_t, hPt, hpar_t, hr_t, hm_t, hex_t⟩ :=
          hw_args.innerOut_unsplit_complete_exact A_outer hA1 ℓ ty_in he hb r τ hr hcr hgb ⟨P₀, hP₀1, hpar₀, hr₀⟩
        have hio_eq := (h_old_io A_outer hA1).2 ℓ ty_in he
        have hect_eq := (h_old_ectx P_t hPt).2.1
        refine ⟨P_t, hdest_abs ▸ List.mem_append_left _ hPt, hpar_t, hr_t, ?_, fun τ₀ hm₀ => ?_⟩
        · rw [hect_eq, hio_eq]; exact hm_t
        · rw [hect_eq, hio_eq] at hm₀; exact hex_t τ₀ hm₀
      · exact False.elim (h_no_cross_child A_outer hA1 P₀ hP₀2 hpar₀)
    · rcases hP₀ with hP₀1 | hP₀2
      · exact False.elim (h_no_old_child A_outer hA2 P₀ hP₀1 hpar₀)
      · obtain ⟨P_t, hPt, hpar_t, hr_t, hm_t, hex_t⟩ :=
          h_new_wire.innerOut_unsplit_complete_exact A_outer hA2 ℓ ty_in he hb r τ hr hcr hgb ⟨P₀, hP₀2, hpar₀, hr₀⟩
        exact ⟨P_t, hdest_abs ▸ List.mem_append_right _ hPt, hpar_t, hr_t, hm_t, hex_t⟩
  innerIn_unreleased_complete_exact P hP hcan ℓ v₀ ty₀ he hp₀ hb r τ hr hcr hgb hchild := by
    rcases hchild with ⟨C₀, hC₀, hpar₀, hr₀⟩
    rw [hdest_abs, List.mem_append] at hP hC₀
    rcases hP with hP1 | hP2
    · rcases hC₀ with hC₀1 | hC₀2
      · obtain ⟨C_t, hCt, hpar_t, hr_t, hm_t, hex_t⟩ :=
          hw_args.innerIn_unreleased_complete_exact P hP1 hcan ℓ v₀ ty₀ he hp₀ hb r τ hr hcr hgb ⟨C₀, hC₀1, hpar₀, hr₀⟩
        have hio_eq := (h_old_io P hP1).1 ℓ v₀ he
        have hect_eq := (h_old_ectx C_t hCt).1
        refine ⟨C_t, hdest_abs ▸ List.mem_append_left _ hCt, hpar_t, hr_t, ?_, fun τ₀ hm₀ => ?_⟩
        · rw [hect_eq, hio_eq]; exact hm_t
        · rw [hect_eq, hio_eq] at hm₀; exact hex_t τ₀ hm₀
      · exact False.elim (h_no_cross_child P hP1 C₀ hC₀2 hpar₀)
    · rcases hC₀ with hC₀1 | hC₀2
      · exact False.elim (h_no_old_child P hP2 C₀ hC₀1 hpar₀)
      · obtain ⟨C_t, hCt, hpar_t, hr_t, hm_t, hex_t⟩ :=
          h_new_wire.innerIn_unreleased_complete_exact P hP2 hcan ℓ v₀ ty₀ he hp₀ hb r τ hr hcr hgb ⟨C₀, hC₀2, hpar₀, hr₀⟩
        exact ⟨C_t, hdest_abs ▸ List.mem_append_right _ hCt, hpar_t, hr_t, hm_t, hex_t⟩

/-- Combined Phase-2 7-field wire & external-pin preservation wrapper across a full DAG call (`M63` §2). -/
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
    (hsr_proj : ∀ p ∈ initResExtProjKeys initRes, ExtProjKeyFixed initRes p →
      wit_dest.slotRes (.proj p.1 p.2) = wit_args.slotRes (.proj p.1 p.2))
    (hU_ext : ∀ ρ ∈ initRes.info.outlivesDagOrder, ∀ ℓ v τ e_sl,
      .borrowMut ℓ v ∈ initRes.extEntries ρ → v.absBorrowMutPointeeTy? = some τ →
      ovsStripPatternsCore τ = .slice e_sl → wit_dest.U (L₀ ℓ) = wit_args.U (L₀ ℓ))
    (hshrReqs_old : ∀ aid ∈ initResAbsIds initRes, wit_dest.shrReqs aid = wit_args.shrReqs aid)
    (hF_abs_old : ∀ B ∈ Ω_args.abs, wit_dest.F_abs B.id = wit_args.F_abs B.id)
    (hnewEdges : ∀ e ∈ wit_dest.edges,
      e ∈ wit_args.edges ∨
      (∃ A ∈ As, e.prodId = A.id) ∧ (∃ C ∈ As, e.consId = C.id))
    (hedgeRes_pres : ∀ p c m,
      (p ∈ initResAbsIds initRes ∨ c ∈ initResAbsIds initRes) →
      wit_dest.ectx.edgeRes p c m ⊣⊢@{IProp GF} wit_args.ectx.edgeRes p c m)
    (hret_pres : ∀ r ∈ wit_dest.extShrRetired,
      r ∈ wit_args.extShrRetired ∧ wit_dest.S.get? r.2.1 = wit_args.S.get? r.2.1)
    (hret_mono : ∀ r ∈ wit_args.extShrRetired, r ∈ wit_dest.extShrRetired)
    (hAs_no_extProj : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ σ ty R,
      (e = .projLoans σ ty R ∨ ∃ b, A.canEnd = true ∧ e = .symProj σ ty R b) →
      σ ∉ initResExtProjSyms initRes)
    (h_old_ectx : ∀ A ∈ Ω_args.abs,
      wit_dest.ectx.innerIn A.id = wit_args.ectx.innerIn A.id ∧
      wit_dest.ectx.innerOut A.id = wit_args.ectx.innerOut A.id ∧
      wit_dest.ectx.outerPipeIn A.id = wit_args.ectx.outerPipeIn A.id ∧
      wit_dest.ectx.outerPipeOut A.id = wit_args.ectx.outerPipeOut A.id)
    (h_old_io : ∀ A ∈ Ω_args.abs,
      (∀ ℓ₀ v₀, .borrowMut ℓ₀ v₀ ∈ A.entries → env_dest.innerOrigin ℓ₀ = env_args.innerOrigin ℓ₀) ∧
      (∀ ℓ₀ ty₀, .loanMut ℓ₀ ty₀ ∈ A.entries → env_dest.innerOrigin ℓ₀ = env_args.innerOrigin ℓ₀))
    (h_new_wire : CharonWireCoherent { Ω_dest with abs := As } env_dest.innerOrigin wit_dest.ectx)
    (h_no_cross_child : ∀ A ∈ Ω_args.abs, ∀ C ∈ As, A.id ∉ C.parents)
    (h_no_old_child : ∀ A ∈ As, ∀ C ∈ Ω_args.abs, A.id ∉ C.parents)
    (h_origin_disj : ∀ A₁ ∈ Ω_args.abs, ∀ ℓ₁ ty₁, .loanMut ℓ₁ ty₁ ∈ A₁.entries →
      ∀ A₂ ∈ As, ∀ ℓ₂ ty₂, .loanMut ℓ₂ ty₂ ∈ A₂.entries →
      env_dest.innerOrigin ℓ₁ = env_dest.innerOrigin ℓ₂ →
      ∀ r τ₁ τ₂, ty₁.giveBackSlotTy? [r] = some τ₁ → ty₂.giveBackSlotTy? [r] = some τ₂ →
        mutBorrowLoanTyCompat τ₁ τ₂ = true ∨ mutBorrowLoanTyCompat τ₂ τ₁ = true) :
    CharonWireCoherent Ω_dest env_dest.innerOrigin wit_dest.ectx ∧
    CharonCallExtPinInv sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans Ω_dest env_dest wit_dest :=
  ⟨callStep_wireCoherent_preserve hw_args As hdest_abs h_old_ectx h_old_io h_new_wire
     h_no_cross_child h_no_old_child h_origin_disj,
   callStep_extPin_preserve sc γt initRes L₀ S₀ slotRes₀ initOutShrPhysLoans wit_args wit_dest hpin As
     hAs_canEnd hAs_fresh hdest_abs hdest_stat hL_pres hL_ext hS_ext hS_out hsr_mut hsr_proj
     hU_ext hshrReqs_old hF_abs_old hnewEdges hedgeRes_pres hret_pres hret_mono hAs_no_extProj⟩

end CallWireAndExtPinPreservation

/-! ## Section 3: Decomposed Stage 1–8 `stmtSound_call_dag`, Mode-1/2 Helpers, & `mkSymEvalStmtsSound` -/

section StmtSoundCallDagAndLinker

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Combined Phase-2 Wave-3C call simulation invariant (`CharonSimInvCtrl`, carrying strict
    `hNoUb`, `CharonLocalDomInv Ω fr`, `CharonStateInterp ... extPin`, and `NaPool`). -/
noncomputable abbrev CharonSimInvCall
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc sem} (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : IProp GF :=
  CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin

/-- Direct 4-conjunct bridge connecting `CharonStateInterp` + `NaPool` + `pinInv` with `CharonSimInvCall`. -/
theorem charonSimInvCall_bridge_4conj
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ctx : AstFunCtx T GF pc sem} (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF) (pinInv : IProp GF)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗
      ⌜CharonLocalDomInv Ω fr⌝ ∗
      CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extPin ∗
      NaPool ci.γt (↑unsyncN) ∗
      pinInv) ⊣⊢@{IProp GF}
    iprop(CharonSimInvCall sc ci TermPost fr Ω env_exec extPin ∗ pinInv) :=
  charonSimInvCtrl_bridge_4conj sc ci TermPost pinInv fr Ω env_exec extPin

/-- CPS existential wrapper around `aeneasSigFnSpec` allowing `binds : AeneasCallBinds` to be chosen
    after `LPlaceWP`, `it_dest`, `LArgListWP`, and `it_args` evaluate inside `last_call_lfn_uninit`,
    while fixing a single `LFnSpec GF` prior to opening `▷ LUpd1`. -/
noncomputable def aeneasCallContFnSpec
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots)
    (f_itree :
      rightProdType (info.sig.inputs.map ctx.carrier) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
        else ctx.carrier info.sig.output))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (Q_post : LLBCThreadId → MrValue → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(∃ binds : AeneasCallBinds T GF Eff pc ctx info,
    (aeneasSigFnSpec env ctx bridge MSpecs TermPost info f_itree binds opaqueSpec).Pre γt args ∗
    (∀ rv : MrValue,
      (aeneasSigFnSpec env ctx bridge MSpecs TermPost info f_itree binds opaqueSpec).Post γt rv -∗
      Q_post γt rv))
  Post γt rv := Q_post γt rv

/-- Lift universally quantified `lfn_spec` over `aeneasSigFnSpec` (`CalleeSpecsSound.callSound`)
    into `lfn_spec` for `aeneasCallContFnSpec`. -/
theorem aeneasCallContFnSpec_lfn_spec
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots)
    (f_itree :
      rightProdType (info.sig.inputs.map ctx.carrier) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
        else ctx.carrier info.sig.output))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (Q_post : LLBCThreadId → MrValue → IProp GF) (mfn : Function) :
    (∀ binds : AeneasCallBinds T GF Eff pc ctx info,
      lfn_spec pc TermPost mfn
        (aeneasSigFnSpec env ctx bridge MSpecs TermPost info f_itree binds opaqueSpec)) ⊢@{IProp GF}
    lfn_spec pc TermPost mfn
      (aeneasCallContFnSpec env ctx bridge MSpecs TermPost info f_itree opaqueSpec Q_post) := by
  unfold lfn_spec lfn_wp live_fn_wp aeneasCallContFnSpec
  iintro #Hall
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%binds, Hpre_c, Hwand_Q⟩, Hpool_F⟩
    Hret Hargs Hdst Hcont
  iapply Hall $$ %binds %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre_c Hpool_F] Hret Hargs Hdst [Hwand_Q Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre_c]; · iexact Hpre_c
    iexact Hpool_F
  · iintro %rv %cth %hjmp ⟨Hpost_c, Hpool_F'⟩ Hpts
    ihave HQ := Hwand_Q $$ %rv Hpost_c
    iapply Hcont $$ [] [HQ Hpool_F'] Hpts
    · ipureintro; exact hjmp
    · isplitl [HQ]; · iexact HQ
      iexact Hpool_F'

/-- `[P2-A2]` Mode-1 polymorphic function-spec lookup helper (`CrateFnSpecsCharon.lookup_safe` /
    `lookup_extern`) threading `(hinst : fnEnv.instValid hvalid)`. -/
theorem stmtSound_call_mode1_spec
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    {e : CratePolyFnEntry Eff krate} (hmem : e ∈ fnEnv.safeFns ∨ e ∈ fnEnv.externFns)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
    (hinst : fnEnv.instValid hvalid)
    {fnName : FnName} {mfn : Function} (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info)
    (hkey : tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName)
    (hfn : pc.env.prog.functions.get fnName = some mfn) (hadt : hvalid.ctx.adtMap = e.adtMap) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_spec pc TermPost mfn
        (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt fnEnv.opaqueSpec) := by
  rcases hmem with hs | he
  · exact CrateFnSpecsCharon.lookup_safe pc tbl TermPost MSpecs krate fnEnv hs hvalid hinst binds hkey hfn hadt
  · exact CrateFnSpecsCharon.lookup_extern pc tbl TermPost MSpecs krate fnEnv he hvalid hinst binds hkey hfn hadt

/-- `[P2-A2]` Mode-2 monomorphized signature-substitution (`Gen.substGSymFunSig`) lookup helper
    (`CrateFnSpecsCharon.lookup_mode2`) threading `(hinst : fnEnv.instValid hvalid)`. -/
theorem stmtSound_call_mode2_spec
    (tbl : MonoTables) (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    {e : CrateMode2FnEntry Eff krate} (he : e ∈ fnEnv.mode2Fns)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
    (hinst : fnEnv.instValid hvalid)
    {mfn : Function}
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
      (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives))
    (hfn : pc.env.prog.functions.get e.fnName = some mfn) (hadt : hvalid.ctx.adtMap = e.adtMap) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      lfn_spec pc TermPost mfn
        (aeneasMode2FnSpec MSpecs TermPost hvalid e.sig_poly e.gs e.fd_poly.generics.numTraitClauses
          e.callerOutlives (e.evalWith pc hvalid hadt) binds fnEnv.opaqueSpec) :=
  CrateFnSpecsCharon.lookup_mode2 pc tbl TermPost MSpecs krate fnEnv he hvalid hinst binds hfn hadt

/-- `[P2-A2]` General `CalleeSpecsSound.callSound` specialization returning `lfn_spec pc TermPost mfn`
    for any non-shallow-box-drop callee (`safeFns`, `externFns`, `mode2Fns`, or trait-clause calls),
    threading `(hinst : fnEnv.instValid hvalid)`. -/
theorem stmtSound_call_oracle_spec
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost MSpecs hvalid fnEnv callees)
    (hinst : fnEnv.instValid hvalid)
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
  hcallees.callSound fnOp entry fnName mfn hinst hcall hnbox hres hfn binds

/-! ### `PolyTyCtx` Transport Helpers (`sc.ctx` ↔ `hvalid.stdCtx`) -/

def callSpecEntryToStd {krate : Crate} {fd : FunDecl}
    {c_std c_sc : PolyTyCtx Eff krate fd} (hc : c_sc = c_std)
    (entry : CallSpecEntry Eff krate c_sc) : CallSpecEntry Eff krate c_std :=
  hc ▸ entry

theorem callSpecEntryToStd_oracle {krate : Crate} {fd : FunDecl}
    {c_std c_sc : PolyTyCtx Eff krate fd} (hc : c_sc = c_std)
    (o_std : CallSpecOracle Eff krate c_std) (fnOp : FnOperand)
    (entry : CallSpecEntry Eff krate c_sc)
    (h : (@Eq.rec (PolyTyCtx Eff krate fd) c_std (fun c _ => CallSpecOracle Eff krate c)
      o_std c_sc hc.symm) fnOp = some entry) :
    o_std fnOp = some (callSpecEntryToStd hc entry) := by
  subst hc; exact h

def callSpecEntryArgToStd {krate : Crate} {fd : FunDecl}
    {c_std c_sc : PolyTyCtx Eff krate fd} (hc : c_sc = c_std)
    (entry : CallSpecEntry Eff krate c_sc)
    (argTup : rightProdType (entry.inputTys.map c_sc.carrier)) :
    rightProdType ((callSpecEntryToStd hc entry).info.sig.inputs.map c_std.carrier) :=
  cast (by subst hc; dsimp [callSpecEntryToStd]; rw [entry.hsigIn]) argTup

def callSpecEntryResFromStd {krate : Crate} {fd : FunDecl}
    {c_std c_sc : PolyTyCtx Eff krate fd} (hc : c_sc = c_std)
    (entry : CallSpecEntry Eff krate c_sc)
    (res_std :
      if (callSpecEntryToStd hc entry).info.sig.hasNonStaticMutSignature then
        c_std.carrier (callSpecEntryToStd hc entry).info.sig.output ×
        BackClosureTuple Eff krate fd c_std.tyCarriers c_std.constVals c_std.dicts
          (callSpecEntryToStd hc entry).info c_std.adtMap
      else c_std.carrier (callSpecEntryToStd hc entry).info.sig.output) :
    CallSpecResult Eff krate c_sc entry.info entry.outputTy :=
  cast (by subst hc; dsimp [callSpecEntryToStd, CallSpecResult]; rw [entry.hsigOut]; rfl) res_std

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
theorem wpWith_callSpecEntry_toStd {krate : Crate} {fd : FunDecl}
    {c_std c_sc : PolyTyCtx Eff krate fd} (hc : c_sc = c_std)
    (M : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (entry : CallSpecEntry Eff krate c_sc)
    (argTup : rightProdType (entry.inputTys.map c_sc.carrier))
    (Ψ : CallSpecResult Eff krate c_sc entry.info entry.outputTy → IProp GF) :
    let e_std := callSpecEntryToStd hc entry
    wpWith M ⊤ TermPost (entry.callModel argTup) Ψ ⊢@{IProp GF}
      wpWith M ⊤ TermPost
        (cast (by dsimp only [CallSpecResult, e_std]; rw [← (callSpecEntryToStd hc entry).hsigOut])
          (e_std.callModel (cast (by dsimp only [e_std]; rw [(callSpecEntryToStd hc entry).hsigIn])
            (callSpecEntryArgToStd hc entry argTup))))
        (fun res_std => Ψ (callSpecEntryResFromStd hc entry res_std)) := by
  subst hc
  rcases entry with ⟨info, isDag, inputTys, outputTy, hsigIn, hsigOut, callModel⟩
  dsimp only [callSpecEntryToStd, callSpecEntryArgToStd, callSpecEntryResFromStd] at *
  subst hsigIn hsigOut
  exact .rfl

/-- Concrete post-call environment update executed by `SymEval.call` once `callRes` returns. -/
noncomputable def applyCallPostEnv {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {opaqueAdts : List TypeDeclId}
    {Ω_args Ω_mid : SymState} {entry : CallSpecEntry Eff krate ctx}
    {argVals : List SymVal} {v_ret : SymVal}
    (matchAbs : CallSiteAbsMatch krate opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
    (env₁ : SymExecEnv ctx)
    (callRes : CallSpecResult Eff krate ctx entry.info entry.outputTy) :
    SymExecEnv ctx :=
  let callFreshLoans :=
    (loansInVal v_ret ++
      (entry.info.outlivesDagOrder.flatMap fun ρ => (matchAbs.A_out ρ).flatMap loansInAbsEntry) ++
      matchAbs.S_ret.map Prod.fst).eraseDups
  let env₁_mint := callFreshLoans.foldl (fun e ℓ => e.mintFreshLoan Ω_args.allLoans ℓ) env₁
  if hmut : entry.info.sig.hasNonStaticMutSignature then
    let resPair : ctx.carrier entry.outputTy ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts entry.info ctx.adtMap :=
      cast (by simp [CallSpecResult, hmut]) callRes
    let env₁' := env₁_mint.withVals
      (bindProjOutput ctx matchAbs.mainPairs matchAbs.A_out entry.outputTy v_ret resPair.1)
    registerCallBacks ctx entry.info matchAbs.mainPairs matchAbs.pipePairs
      matchAbs.A_in matchAbs.P_in matchAbs.A_out matchAbs.P_out resPair.2 env₁'
      (some argVals) (some v_ret)
  else
    let a_ret : ctx.carrier entry.outputTy := cast (by simp [CallSpecResult, hmut]) callRes
    env₁_mint.withVals (bindProjOutput ctx matchAbs.mainPairs matchAbs.A_out entry.outputTy v_ret a_ret)

/-- Positive rational tag injection `LLBC.Loan → Qp` (`ℓ ↦ (ℓ + 1) · 1`) used to park
    the dynamically resolved destination `loanAddrTok` tag across `last_call_lfn_uninit`. -/
private def callDag_qpOfLoan (ℓ : LLBC.Loan) : Qp :=
  qpMulNat (ℓ + 1) (Nat.succ_pos ℓ) 1

private theorem callDag_qpOfLoan_inj {ℓ₁ ℓ₂ : LLBC.Loan}
    (h : callDag_qpOfLoan ℓ₁ = callDag_qpOfLoan ℓ₂) : ℓ₁ = ℓ₂ := by
  have hv : (callDag_qpOfLoan ℓ₁).val = (callDag_qpOfLoan ℓ₂).val := congrArg Subtype.val h
  have hone : (1 : Qp).val = 1 := rfl
  simp only [callDag_qpOfLoan, qpMulNat_val, hone, Rat.mul_one] at hv
  have hnat : ℓ₁ + 1 = ℓ₂ + 1 := by exact_mod_cast hv
  exact Nat.succ.inj hnat

/-- Concrete unpacked regular `.Call` step via `AstWP.last_call_lfn_uninit` + `aeneasCallContFnSpec_lfn_spec`
    + `LPlaceWP_lupd_l` + `pcellPark` / `loanAddrTok` destination agreement, stripping `▷` cleanly
    on both `□ ▷ ∀ fnName mfn binds, lfn_spec ...` and `▷ LUpd1 ...` (`[P1-Dag-1]`). -/
theorem mkExecCallCore_regular_unpacked
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    {extPin : CharonExtPinHook T GF sc}
    (fr : StackFrame (BasicMem T))
    {Ω Ω_destPre Ω_preArgs Ω_args Ω_mid Ω_dest : SymState}
    {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place} {uw : MiniRust.LLBC.Reg.Block}
    {entry : CallSpecEntry Eff krate sc.ctx}
    {sp_dest : SymPlace}
    {it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h_destPre h_destPost : SymHole} {v_old : SymVal} {τ_dest : SymTy}
    {argVals : List SymVal} {v_ret : SymVal}
    {it_args : SymExecEnv sc.ctx →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × rightProdType (entry.inputTys.map sc.ctx.carrier))}
    (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
    {rest : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Call c.erase dest.erase uw.erase :: rest))
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (_hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                      state := .Enabled, unwind_payloads := ci.up })
    (hnot_packed : placePackedMinAlignAny? ctx.krate dest.erase = none)
    (fp : MiniRust.LLBC.Reg.FnPtr) (hfunc_eq : c.func = .Regular fp)
    (hdir : RegularDirectCall ctx fp.erase)
    (hfn_dom : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hlower_res : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee →
      CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      hcallees.callResolvesTo c.func fnName)
    (_hexpr : EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω dest sp_dest Ω_destPre it_dest)
    (_hbounds : PlaceBoundsOk Ω_destPre sp_dest) (_hresPre : ResolvePlace Ω_destPre sp_dest h_destPre)
    (_hbox : noAliasedBoxDerefPtr Ω_destPre sp_dest = true) (_hnotInShrPre : h_destPre.insideLoanShr = false)
    (_hread : h_destPre.read? Ω_destPre = some v_old) (_hnoLB : v_old.hasNoLoansOrBorrows = true)
    (_htyDest : placeSymTy? krate sc.ctx.aliasFuel dest = some τ_dest)
    (_hdeinit : h_destPre.write? Ω_destPre (.bot τ_dest) = some Ω_preArgs)
    (_hargs : EvalOperands krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_preArgs c.args argVals entry.inputTys Ω_args it_args)
    (_hresPost : ResolvePlace Ω_mid sp_dest h_destPost) (_hnotInShrPost : h_destPost.insideLoanShr = false)
    (_htyEq : entry.outputTy.eqUpToRegions τ_dest = true)
    (_hwrite : h_destPost.write? Ω_mid v_ret = some Ω_dest)
    (Ψ_call : SymExecEnv sc.ctx → IProp GF)
    (hPreAndPost :
      let hc := hsc_ctx.trans hcallees.hstd
      let e_std := callSpecEntryToStd hc entry
      let f_std := fun a_args =>
        cast (by simp only [CallSpecResult, e_std.hsigOut])
          (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
      ∀ (callee : PolyCallee) (cc : CallingConvention)
        (cargs : List PolyArgumentExpr) (mDest : PolyPlaceExpr)
        (fnName : FnName) (callee_fn : Function)
        (mArgs : List ArgumentExpr) (mmDest : PlaceExpr)
        (env_exec : SymExecEnv sc.ctx),
        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee ∧
          checkCallRegularAbi ctx.krate fp.erase cc = true ∧
          CallArgsLowers ctx.krate ctx.ptrSize pc.bundle c.erase.args cargs ∧
          PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest ∧
          CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) ∧
          pc.env.prog.functions.get fnName = some callee_fn ∧
          ListRel (ArgInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv) cargs mArgs ∧
          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest mmDest →
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call -∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
          ci.tid ⊤ ci.entryMask ci.entryMask st.th mmDest
          (fun ret_place ret_ty => iprop(
            ⌜ret_place.aligned = true ∧ ret_place.ptr.metadata = none⌝ ∗
            live_place_pts_uninit T pc.env ret_place (.own 1) ret_ty ∗
            LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask st.th mArgs
              (fun evalArgs => iprop(∃ callee_ret_ty,
                ⌜Function.Wf T callee_fn pc.env.prog ∧
                  Function.localsValidSize T callee_fn = true ∧
                  cc = callee_fn.calling_convention ∧
                  callee_fn.locals.get callee_fn.ret = some callee_ret_ty ∧
                  checkAbiCompatibility ret_ty callee_ret_ty = .ret true ∧
                  callee_fn.args.length = evalArgs.length ∧
                  (∀ loc cval cty, (loc, cval, cty) ∈ callee_fn.args.zip evalArgs →
                    ∃ aty, callee_fn.locals.get loc = some aty ∧
                      checkAbiCompatibility cty aty = .ret true ∧
                      cty.Wf T pc.env.prog)⌝ ∗
                listSep (fun (v, ty) => val_valid T pc.env v ty) evalArgs ∗
                ∃ binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info,
                  (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                    sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Pre ci.γt evalArgs ∗
                  (∀ (ret_val : MrValue) (mDest' : PolyPlaceExpr) (callee_ret_ty' : _root_.MiniRust.Ty),
                    (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
                      sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec).Post ci.γt ret_val -∗
                    ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest' ∧
                      ∃ callee' fnName' callee_fn',
                        FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee' ∧
                        CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee' (some fnName') ∧
                        pc.env.prog.functions.get fnName' = some callee_fn' ∧
                        Function.Wf T callee_fn' pc.env.prog ∧
                        callee_fn'.locals.get callee_fn'.ret = some callee_ret_ty'⌝ -∗
                    live_place_pts T pc.env ret_place (.own 1) ret_val callee_ret_ty' -∗
                    ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
                        ⌜Thread.SameRuntime st.th thV ∧
                          PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestV⌝ -∗
                        LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
                          ci.tid ⊤ ci.entryMask ci.entryMask thV (.Validate mmDestV false)
                          (fun th2 => iprop(⌜th2 = thV⌝ ∗
                            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                              LAstWP ctx ci TermPost ci.entryMask rest post st'))) ∧
                      (∀ lid lty,
                        ⌜mDest' = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
                          (!tyHasSafePtr lty) = true⌝ -∗
                        ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                          LAstWP ctx ci TermPost ci.entryMask rest post st')))))))) :
    let hc := hsc_ctx.trans hcallees.hstd
    let e_std := callSpecEntryToStd hc entry
    let f_std := fun a_args =>
      cast (by simp only [CallSpecResult, e_std.hsigOut])
        (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
    (□ ▷ ∀ (fnName : FnName) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info),
      ⌜hcallees.callResolvesTo c.func fnName ∧
        pc.env.prog.functions.get fnName = some mfn⌝ -∗
      lfn_spec pc TermPost mfn
        (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
          sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec)) -∗
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do
            let env₀ ← it_dest env_exec
            let (env₁, argTup) ← it_args env₀
            let callRes ← entry.callModel argTup
            pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
        (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Ψ_call env_call -∗
          CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) post st := by
  intro hc e_std f_std
  have hfunc_er : c.erase.func = .Regular fp.erase := by
    simp [MiniRust.LLBC.Reg.Call.erase, hfunc_eq, MiniRust.LLBC.Reg.FnOperand.erase]
  iintro #Hspec_fam Hlu
  iapply (last_fupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
  imod (pcell_alloc (GF := GF) ([] : List _root_.LLBC.ByteVal)) with ⟨%cid, _, _, Hpark0⟩
  imodintro
  let Q_post : LLBCThreadId → MrValue → IProp GF := fun _ ret_val =>
    iprop(∃ ℓ_tag : LLBC.Loan,
      pcellPark cid (1 : Qp).half (callDag_qpOfLoan ℓ_tag) ∗
      (∀ (mDest' : PolyPlaceExpr) (ret_place' : MrPlace) (callee_ret_ty' : _root_.MiniRust.Ty),
        (ℓ_tag ↦addr ret_place') -∗
        ⌜PlaceLowers ctx.krate ctx.ptrSize pc.bundle dest.erase mDest' ∧
          ∃ callee' fnName' callee_fn',
            FnPtrLowers ctx.krate ctx.ptrSize pc.bundle fp.erase callee' ∧
            CalleeInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee' (some fnName') ∧
            pc.env.prog.functions.get fnName' = some callee_fn' ∧
            Function.Wf T callee_fn' pc.env.prog ∧
            callee_fn'.locals.get callee_fn'.ret = some callee_ret_ty'⌝ -∗
        live_place_pts T pc.env ret_place' (.own 1) ret_val callee_ret_ty' -∗
        ((∀ (thV : Thread (BasicMem T)) (mmDestV : PlaceExpr),
            ⌜Thread.SameRuntime st.th thV ∧
              PlaceInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mDest' mmDestV⌝ -∗
            LStmtWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost
              ci.tid ⊤ ci.entryMask ci.entryMask thV (.Validate mmDestV false)
              (fun th2 => iprop(⌜th2 = thV⌝ ∗
                ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
                  LAstWP ctx ci TermPost ci.entryMask rest post st'))) ∧
          (∀ lid lty,
            ⌜mDest' = .Local lid ∧ ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧
              (!tyHasSafePtr lty) = true⌝ -∗
            ∀ st' : AstState T ctx ci rest, ⌜Thread.SameRuntime st.th st'.th⌝ -∗
              LAstWP ctx ci TermPost ci.entryMask rest post st'))))
  let contSpec : LFnSpec GF :=
    aeneasCallContFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
      sc.MSpecs TermPost e_std.info f_std fnEnv.opaqueSpec Q_post
  iapply (last_call_lfn_uninit (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask)
    hnot_packed fp.erase hfunc_er hdir hfn_dom contSpec
    iprop((∀ (fnName : FnName) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info),
      ⌜hcallees.callResolvesTo c.func fnName ∧
        pc.env.prog.functions.get fnName = some mfn⌝ -∗
      lfn_spec pc TermPost mfn
        (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
          sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec)) ∗
      pcellPark cid 1 1 ∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonSimInvCall sc ci TermPost fr Ω env_exec extPin ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (do
              let env₀ ← it_dest env_exec
              let (env₁, argTup) ← it_args env₀
              let callRes ← entry.callModel argTup
              pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
          (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
            ⌜Thread.SameRuntime st.th st'.th ∧
              st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                         state := .Enabled, unwind_payloads := ci.up }⌝ -∗
            Ψ_call env_call -∗
            CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st'))))
  · iintro ⟨#Hspec_now, Hpark_init, Hupd⟩
    iintro %callee %cc %cargs %mDest %fnName %callee_fn %mArgs %mmDest
      %⟨hfn_low, habi, hargs_low, hdest_low, hcal_inst, hfn_get, hargs_inst, hdest_inst⟩
    have hres_fn : hcallees.callResolvesTo c.func fnName := hlower_res callee fnName hfn_low hcal_inst
    isplitr [Hpark_init Hupd]
    · iapply (aeneasCallContFnSpec_lfn_spec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
        sc.MSpecs TermPost e_std.info f_std fnEnv.opaqueSpec Q_post callee_fn)
      iintro %binds
      iapply Hspec_now $$ %fnName %callee_fn %binds []
      ipureintro; exact ⟨hres_fn, hfn_get⟩
    · iapply (LPlaceWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
        _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hupd
      iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
      ihave Hpl := hPreAndPost callee cc cargs mDest fnName callee_fn mArgs mmDest env_exec
        ⟨hfn_low, habi, hargs_low, hdest_low, hcal_inst, hfn_get, hargs_inst, hdest_inst⟩
        $$ Hsim Hwp Hk
      iapply (LPlaceWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
        _root_.MiniRust.Iris.NoErrPost ci.tid)
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
        _root_.MiniRust.Iris.NoErrPost ci.tid) $$ [Hpark_init] Hpl
      iintro %ret_place %ret_ty ⟨%hal, Hpts_u, Harg_wp⟩
      imod (loanAddrTok_alloc (GF := GF) ret_place) with ⟨%ℓ_tag, #Htag⟩
      imod (pcellPark_update (GF := GF) (cid := cid) (q_old := 1) (q_new := callDag_qpOfLoan ℓ_tag))
        $$ Hpark_init with ⟨Hpark1, Hpark2⟩
      imodintro
      isplitr; · ipureintro; exact hal
      isplitl [Hpts_u]; · iexact Hpts_u
      iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid)
        $$ [Hpark1 Hpark2] Harg_wp
      iintro %evalArgs ⟨%callee_ret_ty, %hfn_wf, Hvals, %binds, Hpre_b, Hpost_w⟩
      iexists callee_ret_ty
      isplitr; · ipureintro; exact hfn_wf
      isplitl [Hvals]; · iexact Hvals
      isplitl [Hpark1 Hpre_b Hpost_w]
      · dsimp only [contSpec, aeneasCallContFnSpec]
        iexists binds
        isplitl [Hpre_b]; · iexact Hpre_b
        iintro %rv Hpost_b
        dsimp only [Q_post]
        iexists ℓ_tag
        isplitl [Hpark1]; · iexact Hpark1
        iintro %mDest' %ret_place' %callee_ret_ty' #Htag' %hpure' Hpts'
        ihave %hpl_eq := loanAddrTok_agree_wand $$ Htag' Htag
        subst hpl_eq
        iapply Hpost_w $$ %rv %mDest' %callee_ret_ty' Hpost_b [] Hpts'
        ipureintro; exact hpure'
      · dsimp only [contSpec, aeneasCallContFnSpec, Q_post]
        iintro %ret_val ⟨%ℓ_tag', Hpark1', HQw⟩ Hpts
        icases pcellPark_agree $$ Hpark1' Hpark2 with %hqp_eq
        have htag_eq : ℓ_tag' = ℓ_tag := callDag_qpOfLoan_inj hqp_eq
        subst htag_eq
        iapply HQw $$ %mDest %ret_place %callee_ret_ty Htag [] Hpts
        ipureintro
        exact ⟨hdest_low, callee, fnName, callee_fn, hfn_low, hcal_inst, hfn_get,
          hfn_wf.1, hfn_wf.2.2.2.1⟩
  · inext
    isplitr [Hpark0 Hlu]; · iexact Hspec_fam
    isplitl [Hpark0]; · iexact Hpark0
    iexact Hlu


omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Monadic 3-bind split helper turning the right-associated `SymEval.call` `do`-block into
    `(do let env₀ ← it_dest env; let (env₁, argTup) ← it_args env₀; let callRes ← callModel argTup; pure (f env₁ callRes))`
    followed by `k` inside `wpWith`. -/
private theorem callDag_wpWith_split3
    (MSpecs : MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {A B C D E : Type}
    (t₁ : _root_.ITree.ITree (termE ⊕ₑ Eff) A)
    (t₂ : A → _root_.ITree.ITree (termE ⊕ₑ Eff) (B × C))
    (t₃ : C → _root_.ITree.ITree (termE ⊕ₑ Eff) D)
    (f : B → D → B)
    (k : B → _root_.ITree.ITree (termE ⊕ₑ Eff) E)
    (Φ : E → IProp GF) :
    wpWith MSpecs ⊤ TermPost
      (do
        let a₀ ← t₁
        let (b, c) ← t₂ a₀
        let d ← t₃ c
        k (f b d)) Φ ⊢@{IProp GF}
    wpWith MSpecs ⊤ TermPost
      (do
        let a₀ ← t₁
        let (b, c) ← t₂ a₀
        let d ← t₃ c
        pure (f b d))
      (fun b_out => wpWith MSpecs ⊤ TermPost (k b_out) Φ) := by
  iintro H0
  ihave H1 := wpWith_bind_inv t₁ _ Φ $$ H0
  iapply wpWith_bind
  iapply (wpWith_wand (MSpecs := MSpecs) (TermPost := TermPost)) $$ [] H1
  iintro %a₀ H2
  ihave H3 := wpWith_bind_inv (t₂ a₀) _ Φ $$ H2
  iapply wpWith_bind
  iapply (wpWith_wand (MSpecs := MSpecs) (TermPost := TermPost)) $$ [] H3
  iintro %bc H4
  rcases bc with ⟨b, c⟩
  ihave H5 := wpWith_bind_inv (t₃ c) _ Φ $$ H4
  iapply wpWith_bind
  iapply (wpWith_wand (MSpecs := MSpecs) (TermPost := TermPost)) $$ [] H5
  iintro %d Hk
  rw [wpWith_pure]
  imodintro; iexact Hk

/-- Pure computable AST well-formedness check for a `.Call c dest uw` statement (`dest` place AST
    well-formedness + `c.args` operand AST well-formedness). -/
def fdCallAstWf (krate : Crate) (fd : FunDecl) (aliasFuel : Nat)
    (c : MiniRust.LLBC.Reg.Call) (dest : MiniRust.LLBC.Reg.Place) : Bool :=
  fdPlaceAstWf krate fd aliasFuel dest && c.args.all (fdOperandAstWf krate fd aliasFuel)

/-- Decomposed Stage 1–8 `SymEval.call` operational soundness bundle (`[P1-Dag-1]`, `[P2-A2]`):
    - `hinst`: active callee environment instantiation validity (`fnEnv.instValid hvalid`),
    - `hnbox_of_callOracle`: every `callOracle`-resolved callee is non-`isShallowBoxDropCall`,
    - `stateRel_sound`: Stage 8 `StateRelWithEnv` soundness (`Ω_dest → Ω_fin`),
    - `exec_call_core`: Stages 1–7 (`Ω → Ω_dest` & `applyCallPostEnv`), consuming the concrete
      `□ ▷` `aeneasSigFnSpec` family derived from `CrateFnSpecsCharon` (instantiated on direct
      calls via `mkExecCallCore_regular_unpacked`). -/
structure CallDagStageOps
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Type 2 where
  hinst : fnEnv.instValid hvalid
  hnbox_of_callOracle :
    ∀ (fnOp : FnOperand) (entry : CallSpecEntry Eff krate hvalid.stdCtx),
      callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        fnOp = some entry →
      isShallowBoxDropCall krate fnOp = false
  stateRel_sound :
    ∀ {Ω_d Ω_f : SymState}
      {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
      (Ψ : SymExecEnv sc.ctx → IProp GF),
      StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_d Ω_f xf →
      CharonSimInvCall sc ci TermPost fr Ω_d env_exec extPin -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Ψ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env', Ψ env' ∗ CharonSimInvCall sc ci TermPost fr Ω_f env' extPin)
  exec_call_core :
    ∀ (fr : StackFrame (BasicMem T))
      {Ω Ω_destPre Ω_preArgs Ω_args Ω_mid Ω_dest : SymState}
      {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place} {uw : MiniRust.LLBC.Reg.Block}
      {entry : CallSpecEntry Eff krate sc.ctx}
      {sp_dest : SymPlace}
      {it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      {h_destPre h_destPost : SymHole} {v_old : SymVal} {τ_dest : SymTy}
      {argVals : List SymVal} {v_ret : SymVal}
      {it_args : SymExecEnv sc.ctx →
        _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × rightProdType (entry.inputTys.map sc.ctx.carrier))}
      (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
      {rest : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
      (st : AstState T ctx ci (.Call c.erase dest.erase uw.erase :: rest))
      (hsc_ctx : sc.ctx = hvalid.ctx),
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry →
      isShallowBoxDropCall krate c.func = false →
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
      fdCallAstWf krate fd sc.ctx.aliasFuel c dest = true →
      ∀ (Ψ_call : SymExecEnv sc.ctx → IProp GF),
        let hc := hsc_ctx.trans hcallees.hstd
        let e_std := callSpecEntryToStd hc entry
        let f_std := fun a_args =>
          cast (by simp only [CallSpecResult, e_std.hsigOut])
            (e_std.callModel (cast (by simp [e_std.hsigIn]) a_args))
        (□ ▷ ∀ (fnName : FnName) (mfn : Function)
            (binds : AeneasCallBinds T GF Eff pc hvalid.stdCtx e_std.info),
          ⌜hcallees.callResolvesTo c.func fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          lfn_spec pc TermPost mfn
            (aeneasSigFnSpec hvalid.env hvalid.stdCtx (hcallees.hstd ▸ hvalid.bridge)
              sc.MSpecs TermPost e_std.info f_std binds fnEnv.opaqueSpec)) -∗
        ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env_exec : SymExecEnv sc.ctx,
            CharonSimInvCall sc ci TermPost fr Ω env_exec extPin ∗
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost
              (do
                let env₀ ← it_dest env_exec
                let (env₁, argTup) ← it_args env₀
                let callRes ← entry.callModel argTup
                pure (applyCallPostEnv sc.ctx matchAbs env₁ callRes)) Ψ_call ∗
            (∀ env_call (fr_post : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
              ⌜Thread.SameRuntime st.th st'.th ∧
                st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_post],
                           state := .Enabled, unwind_payloads := ci.up }⌝ -∗
              Ψ_call env_call -∗
              CharonSimInvCall sc ci TermPost fr_post Ω_dest env_call extPin -∗
              LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
        LAstWP ctx ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) post st

/-- Loop-header / Löb-guarded (`□ ▷ CrateFnSpecsCharon` + `▷ LUpd1`) full outlives-DAG
    `SymEval.call` soundness theorem (`[P1-Dag-1]`, `[P2-A2]`):
    1. Derives the `□ ▷` `aeneasSigFnSpec` family for `c.func` from `□ ▷ CrateFnSpecsCharon` via
       `stmtSound_call_oracle_spec` (`hcallees.callSound` + `stageOps.hinst` + `callSpecEntryToStd_oracle`).
    2. Splits the `SymEval.call` `do`-block into Stages 1–7 (`applyCallPostEnv`) followed by
       Stage 8 (`xf_rel` + `pure (.normal env₂)`).
    3. Executes `stageOps.exec_call_core` (`Ω → Ω_dest`) and composes `stageOps.stateRel_sound`
       (`StateRelWithEnv ... Ω_dest Ω_fin xf_rel`) inside `last_lupd` + `last_fupd`. -/
theorem stmtSound_call_dag_hdr
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    {extPin : CharonExtPinHook T GF sc}
    (stageOps : CallDagStageOps sc ctx ci TermPost tbl fnEnv hvalid callees hcallees extPin)
    (fr : StackFrame (BasicMem T))
    {Ω Ω_destPre Ω_preArgs Ω_args Ω_mid Ω_dest Ω_fin : SymState}
    {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place} {uw : MiniRust.LLBC.Reg.Block}
    {entry : CallSpecEntry Eff krate sc.ctx}
    {sp_dest : SymPlace}
    {it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h_destPre h_destPost : SymHole} {v_old : SymVal} {τ_dest : SymTy}
    {argVals : List SymVal} {v_ret : SymVal}
    {it_args : SymExecEnv sc.ctx →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × rightProdType (entry.inputTys.map sc.ctx.carrier))}
    (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {rest : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Call c.erase dest.erase uw.erase :: rest))
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (hspec :
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry)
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
    (hcallAst : fdCallAstWf krate fd sc.ctx.aliasFuel c dest = true)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_dest Ω_fin xf_rel)
    (Φ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    □ ▷ CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvCall sc ci TermPost fr Ω env_exec extPin ∗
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
            pure (.normal env₂)) Φ ∗
        (∀ env₂ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Φ (.normal env₂) -∗
          CharonSimInvCall sc ci TermPost fr' Ω_fin env₂ extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) post st := by
  let hc : sc.ctx = hvalid.stdCtx := hsc_ctx.trans hcallees.hstd
  let e_std : CallSpecEntry Eff krate hvalid.stdCtx := callSpecEntryToStd hc entry
  have horacle_std :
      callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
        (layouts := hvalid.layouts) (dicts := hvalid.dicts)
        (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
        c.func = some e_std :=
    callSpecEntryToStd_oracle hc _ c.func entry hspec
  have hnbox : isShallowBoxDropCall krate c.func = false :=
    stageOps.hnbox_of_callOracle c.func e_std horacle_std
  let Ψ_call : SymExecEnv sc.ctx → IProp GF := fun env_call =>
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (do let env₂ ← xf_rel env_call; pure (.normal env₂)) Φ
  iintro #Hcrate Hlu
  iapply (stageOps.exec_call_core fr matchAbs st hsc_ctx hth hspec hnbox hexpr hbounds hresPre hbox
    hnotInShrPre hread hnoLB htyDest hdeinit hargs hresPost hnotInShrPost htyEq hwrite hcallAst Ψ_call)
  · imodintro
    inext
    iintro %fnName %mfn %binds %⟨hres, hfn⟩
    iapply (stmtSound_call_oracle_spec tbl TermPost sc.MSpecs hvalid fnEnv callees hcallees
      stageOps.hinst horacle_std hnbox hres hfn binds)
    iexact Hcrate
  · inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hlu
    iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
    iexists env_exec
    isplitl [Hsim]; · iexact Hsim
    isplitl [Hwp]
    · iapply (callDag_wpWith_split3 (sc.MSpecs ci.γt) TermPost
        (it_dest env_exec) it_args entry.callModel (applyCallPostEnv sc.ctx matchAbs)
        (fun env_call => do let env₂ ← xf_rel env_call; pure (.normal env₂)) Φ)
      dsimp only [applyCallPostEnv]
      iexact Hwp
    · iintro %env_call %fr_post %st' %⟨hsame, hth'⟩ Hwp_rel Hsim_dest
      ihave Hwp_rel_b := wpWith_bind_inv (xf_rel env_call) (fun env₂ => pure (.normal env₂)) Φ $$ Hwp_rel
      iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        $$ [Hsim_dest Hwp_rel_b]
      · iapply (stageOps.stateRel_sound fr_post env_call _ hrel) $$ Hsim_dest Hwp_rel_b
      · iintro ⟨%env₂, Hwp_pure, Hsim_fin⟩
        rw [wpWith_pure]
        iapply (last_fupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        imod Hwp_pure with Hφ
        imodintro
        iapply Hk $$ %env₂ %fr_post %st' [] Hφ Hsim_fin
        ipureintro; exact ⟨hsame, hth'⟩

/-- Direct (non-`▷ LUpd1`) full outlives-DAG `SymEval.call` soundness theorem (`M63`),
    specializing `stmtSound_call_dag_hdr` via `BI.later_intro` + `LUpd_intro`. -/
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
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    {extPin : CharonExtPinHook T GF sc}
    (stageOps : CallDagStageOps sc ctx ci TermPost tbl fnEnv hvalid callees hcallees extPin)
    (fr : StackFrame (BasicMem T))
    {Ω Ω_destPre Ω_preArgs Ω_args Ω_mid Ω_dest Ω_fin : SymState}
    {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place} {uw : MiniRust.LLBC.Reg.Block}
    {entry : CallSpecEntry Eff krate sc.ctx}
    {sp_dest : SymPlace}
    {it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h_destPre h_destPost : SymHole} {v_old : SymVal} {τ_dest : SymTy}
    {argVals : List SymVal} {v_ret : SymVal}
    {it_args : SymExecEnv sc.ctx →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × rightProdType (entry.inputTys.map sc.ctx.carrier))}
    (matchAbs : CallSiteAbsMatch krate sc.opaqueAdts fd Ω_args Ω_mid entry.info argVals v_ret)
    {xf_rel : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {rest : List _root_.MiniRust.LLBC.Statement} {post : LAstPost T GF}
    (st : AstState T ctx ci (.Call c.erase dest.erase uw.erase :: rest))
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (hspec :
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm) c.func = some entry)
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
    (hcallAst : fdCallAstWf krate fd sc.ctx.aliasFuel c dest = true)
    (hrel : StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_dest Ω_fin xf_rel)
    (env_exec : SymExecEnv sc.ctx) (Φ : SymExitVal (SymExecEnv sc.ctx) → IProp GF) :
    □ ▷ CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
    CharonSimInvCall sc ci TermPost fr Ω env_exec extPin -∗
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
      CharonSimInvCall sc ci TermPost fr' Ω_fin env₂ extPin -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    LAstWP ctx ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) post st := by
  iintro #Hcrate Hsim Hwp Hk
  iapply (stmtSound_call_dag_hdr sc ctx ci TermPost tbl fnEnv hvalid callees hcallees stageOps
    fr matchAbs st hsc_ctx hth hspec hexpr hbounds hresPre hbox hnotInShrPre hread hnoLB htyDest
    hdeinit hargs hresPost hnotInShrPost htyEq hwrite hcallAst hrel Φ) $$ Hcrate
  inext
  iapply (LUpd_intro ctx.κ ci.γt ci.γf ⊤ ci.entryMask)
  iexists env_exec
  iframe Hsim Hwp Hk

/-! ### 3.4 `DropPlaceOps` → `DropPlaceOpsHyp` Adapter (`[P2-2]`) & Unified `mkControlLeafHyps` / `mkSymEvalStmtsSound` Linker (`[P1-Dag-2]`) -/

/-- Bidirectional equivalence between `StmtSoundDrop.CharonSimInvDrop` and
    `CharonStateOps.CharonSimInv ... .empty` under `hNoUb`. -/
theorem charonSimInvDrop_iff_simInv_empty
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (fr : StackFrame (BasicMem T)) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) :
    CharonSimInvDrop sc ci fr Ω env_exec extPin ⊣⊢@{IProp GF}
      CharonSimInv sc ci TermPost .empty fr Ω env_exec extPin := by
  unfold CharonSimInvDrop CharonSimInv CharonExtPinInv.empty
  isplit
  · iintro ⟨Hcsi, Hpool⟩
    isplitr; · ipureintro; exact hNoUb
    isplitl [Hcsi]; · iexact Hcsi
    isplitl [Hpool]; · iexact Hpool
    itrivial
  · iintro ⟨_, Hcsi, Hpool, _⟩
    iframe Hcsi Hpool

/-- Convert a `CharonSimInv ... .empty`-level `StateRelWithEnv` soundness proof directly into
    `StmtSoundDrop.DropStateRelSoundHyp` under `hNoUb` (free of any `StmtSoundBasic` dependency). -/
theorem dropStateRelSound_of_simInv
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinHook T GF sc}
    (relSound :
      ∀ (fr : StackFrame (BasicMem T)) (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
        (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)),
        StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
        ∀ (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInv sc ci TermPost .empty fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Ψ -∗
          LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
            iprop(∃ env', Ψ env' ∗ CharonSimInv sc ci TermPost .empty fr Ω' env' extPin))
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝) :
    DropStateRelSoundHyp sc ctx ci TermPost extPin := by
  intro Ω Ω' xf fr env_exec Φ hrel
  iintro Hdrop Hwp
  ihave Hsim := (charonSimInvDrop_iff_simInv_empty sc ctx ci TermPost hNoUb fr Ω env_exec extPin).1 $$ Hdrop
  ihave Hupd := relSound fr Ω Ω' env_exec xf hrel Φ $$ Hsim Hwp
  iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
  iintro ⟨%env', Hφ, Hsim'⟩
  ihave Hdrop' := (charonSimInvDrop_iff_simInv_empty sc ctx ci TermPost hNoUb fr Ω' env' extPin).2 $$ Hsim'
  iexists env'
  iframe Hφ Hdrop'

private theorem cdg_symHole_write?_localKeys_eq {Ω Ω' : SymState} {h : SymHole} {w : SymVal}
    (hw : h.write? Ω w = some Ω') (x : LocalId) : (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  cases h with
  | localHole y C =>
    simp only [SymHole.write?] at hw
    cases hg : Ω.getLocal? y <;> simp only [hg] at hw <;> try contradiction
    rename_i slot; cases slot <;> simp only at hw <;> try contradiction
    split at hw <;> try contradiction
    injection hw with hEq; subst hEq
    by_cases hyx : y = x
    · subst hyx; simp [SymState.getLocal?_setLocal_self, hg]
    · rw [SymState.getLocal?_setLocal_ne Ω _ hyx]
  | anonHole u C =>
    simp only [SymHole.write?] at hw
    cases hg : Ω.getAnon? u <;> simp only [hg] at hw <;> try contradiction
    split at hw <;> try contradiction
    injection hw with hEq; subst hEq; rfl

private theorem cdg_evalPlaceExprAtRange_localKeys_eq {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} {opaqueAdts : List TypeDeclId} :
    ∀ (n : Nat) {s₀ s₁ : SymId} {Ω : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {Ω' : SymState} {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)},
      EvalPlaceExprAtRange krate ctx sglob opaqueAdts n s₀ s₁ Ω pl sp Ω' it →
      ∀ x, (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome
  | 0, _, _, _, _, _, _, _, h => False.elim h
  | n + 1, _, _, _, _, _, _, _, h => by
    have hOp : ∀ {a b : SymId} {Ω₁ : SymState} {op : MiniRust.LLBC.Reg.Operand} {v : SymVal} {τ : SymTy} {Ω₂ : SymState}
        {it' : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)},
        EvalOperandWithRange krate opaqueAdts ctx sglob
          (EvalPlaceExprAtRange krate ctx sglob opaqueAdts n) a b Ω₁ op v τ Ω₂ it' →
        ∀ x, (Ω₂.getLocal? x).isSome = (Ω₁.getLocal? x).isSome := by
      intro _ _ _ _ _ _ _ _ ho x
      cases ho with
      | copy _ hex | copyStatic hex | copyDynStatic hex => exact cdg_evalPlaceExprAtRange_localKeys_eq n hex x
      | move _ hex _ _ _ _ _ _ _ _ _ _ _ hw _ =>
        exact (cdg_symHole_write?_localKeys_eq hw x).trans (cdg_evalPlaceExprAtRange_localKeys_eq n hex x)
      | constBool | constUInt | constSInt | constChar | constFn | constUnit | constRefGlobal | constStr => rfl
    induction h with
    | «local» | global => intro _; rfl
    | deref _ _ _ _ _ ih | field _ _ _ _ _ _ _ ih | ptrMetadata _ _ _ _ _ ih => exact ih
    | index _ hidx _ ih => intro x; exact (hOp hidx x).trans (ih x)
    | subslice _ hf ht _ _ ih => intro x; exact ((hOp ht x).trans (hOp hf x)).trans (ih x)

private theorem cdg_evalPlaceExpr_localKeys_eq {krate : Crate} {fd : FunDecl} {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState}
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {it : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω' it) (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  rcases h with ⟨_, _, _, n, hn⟩; exact cdg_evalPlaceExprAtRange_localKeys_eq n hn x

private theorem cdg_stateRelStepRel_localKeys_eq {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {step : StateRelStep} (hs : StateRelStepRel krate opaqueAdts Ω step Ω') (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  cases hs with
  | valToSym _ _ _ _ _ _ hw | valToSymB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
  | weakenToBot _ _ _ _ _ hw | moveToAnon _ _ _ _ _ _ _ hw
  | borToAbs _ _ _ _ _ _ _ _ _ hw | freshMutLoanAbs _ _ _ _ _ _ _ _ _ _ hw
  | reborrowMutBorAbs _ _ _ _ _ _ _ _ _ hw | reborrowMutLoanAbs _ _ _ _ _ _ _ hw
  | freshSharedLoan _ _ _ _ _ _ _ _ _ _ hw => exact cdg_symHole_write?_localKeys_eq hw x
  | substSymB => rw [SymState.substSymB_getLocal?]; cases Ω.getLocal? x <;> rfl
  | substLoan => rw [SymState.substLoan_getLocal?]; cases Ω.getLocal? x <;> rfl
  | eraseAnon | anonToAbs | freshSharedBorrow | splitProjTuple | splitProjAdt | splitProjRegions
  | mergeAbs | mergeParentChild | absEndSharedLoanDrop | absEndDupSharedBorrow | absPerm | clearAbs | pushEmptyAbs => rfl
  | eraseAllAnons hclean => subst hclean; rfl

private theorem cdg_stateRelWithEnv_localKeys_eq {krate : Crate} {fd : FunDecl} {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState}
    {xf : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hrel : StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω' xf) (x : LocalId) :
    (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome := by
  induction hrel with
  | nil => rfl
  | cons hs _ ih => exact ih.trans (cdg_stateRelStepRel_localKeys_eq hs.to_stepRel x)

private theorem cdg_astState_frame_props {sem : SemCtx T GF pc} {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {ss : List _root_.MiniRust.LLBC.Statement} (st : AstState T ctx ci ss) (fr : StackFrame (BasicMem T))
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up }) :
    fr.func = ctx.mfn ∧ LLBC.IrisExt.specMapSorted fr.locals := by
  obtain ⟨fr_s, hst_s, hfn_s, _, _, hsort_s, _⟩ := st.exists_frame
  have h1 := congrArg (fun th : Thread (BasicMem T) => th.stack.reverse) (hth.symm.trans hst_s)
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at h1
  rcases h1 with ⟨rfl, _⟩; exact ⟨hfn_s, hsort_s⟩

private theorem cdg_localDom_of_sameRuntime_and_keys
    {callers : SpecList (StackFrame (BasicMem T))} {up : SpecList (ThinPointer (BasicProvenance Unit))}
    {fr fr' : StackFrame (BasicMem T)} {th₁ th₂ : Thread (BasicMem T)} {Ω Ω' : SymState}
    (hth₁ : th₁ = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })
    (hth₂ : th₂ = { stack := callers ++ [fr'], state := .Enabled, unwind_payloads := up })
    (hsame : Thread.SameRuntime th₁ th₂) (hdom : CharonLocalDomInv Ω fr)
    (hkeys : ∀ x, (Ω'.getLocal? x).isSome = (Ω.getLocal? x).isSome) : CharonLocalDomInv Ω' fr' := by
  have hloc := hsame.curFrame_locals_eq; rw [hth₁, hth₂] at hloc
  simp only [List.getLast?_concat, Option.map_some, Option.some.injEq] at hloc
  exact CharonLocalDomInv.of_sameKeys
    ⟨hdom.1, fun l ptr hg => hdom.2.1 l ptr (hloc ▸ hg), hloc ▸ hdom.2.2⟩ hkeys

/-- `[P2-2]` Canonical adapter converting `CharonStateOps.DropPlaceOps ... .empty extPin` directly
    into `StmtSoundDrop.DropPlaceOpsHyp ... extPin` under `hNoUb`, keeping `StmtSoundDrop` free of
    any import dependency on `CharonStateOps`. -/
noncomputable def DropPlaceOps.toDropPlaceOpsHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc sem} {ci : AstCallerInfo T ctx}
    {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinHook T GF sc}
    (ops : DropPlaceOps sc ctx ci TermPost .empty extPin)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝) :
    DropPlaceOpsHyp sc ctx ci TermPost extPin where
  evalPlace_mention_sound fr th hth Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace
      hexpr hbounds hpl_ast hpl hpi Φ Ψ := by
    iintro Hdrop Hwp Hk
    ihave Hsim := (charonSimInvDrop_iff_simInv_empty sc ctx ci TermPost hNoUb fr Ω env_exec extPin).1 $$ Hdrop
    iapply (ops.evalPlace_mention_sound fr th hth Ω Ω₁ env_exec pl sp it_pl mPlace mmPlace
      hexpr hbounds hpl_ast hpl hpi Φ Ψ) $$ Hsim Hwp [Hk]
    iintro %env₁ Hψ Hsim₁ %p_mr %ty_mr
    ihave Hdrop₁ := (charonSimInvDrop_iff_simInv_empty sc ctx ci TermPost hNoUb fr Ω₁ env₁ extPin).2 $$ Hsim₁
    iapply Hk $$ %env₁ Hψ Hdrop₁ %p_mr %ty_mr
  dropPlace_conditional_deinit fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty it_pl mPlace mmPlace
      hexpr hbounds hres hbox hnotInShr hread hnoLB hnotBot hty hwrite hpl_ast hpl hpi Φ Ψ := by
    iintro Hdrop Hwp Hk
    ihave Hsim := (charonSimInvDrop_iff_simInv_empty sc ctx ci TermPost hNoUb fr Ω env_exec extPin).1 $$ Hdrop
    iapply (ops.dropPlace_conditional_deinit fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty it_pl mPlace mmPlace
      hexpr hbounds hres hbox hnotInShr hread hnoLB hnotBot hty hwrite hpl_ast hpl hpi Φ Ψ) $$ Hsim Hwp [Hk]
    iintro %env₁ Hψ Hsim₂ %p_mr %ty_mr
    ihave Hdrop₂ := (charonSimInvDrop_iff_simInv_empty sc ctx ci TermPost hNoUb fr Ω₂ env₁ extPin).2 $$ Hsim₂
    iapply Hk $$ %env₁ Hψ Hdrop₂ %p_mr %ty_mr
  dropPlace_noop_deinit fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty it_pl mPlace mmPlace
      fnPtr callee resolvedCallee hexpr hbounds hres hbox hnotInShr hread hnoLB hnotBot hty
      hwrite hpl_ast hpl hfn hresC hnoopC hpi Φ Ψ := by
    iintro Hdrop Hwp Hk
    ihave Hsim := (charonSimInvDrop_iff_simInv_empty sc ctx ci TermPost hNoUb fr Ω env_exec extPin).1 $$ Hdrop
    iapply (ops.dropPlace_noop_deinit fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty it_pl mPlace mmPlace
      fnPtr callee resolvedCallee hexpr hbounds hres hbox hnotInShr hread hnoLB hnotBot hty
      hwrite hpl_ast hpl hfn hresC hnoopC hpi Φ Ψ) $$ Hsim Hwp [Hk]
    iintro %env₁ Hψ Hsim₂ %p_mr %ty_mr
    ihave Hdrop₂ := (charonSimInvDrop_iff_simInv_empty sc ctx ci TermPost hNoUb fr Ω₂ env₁ extPin).2 $$ Hsim₂
    iapply Hk $$ %env₁ Hψ Hdrop₂ %p_mr %ty_mr
  dropPlace_noop_pure_deinit fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty it_pl mPlace mmPlace
      fnPtr callee resolvedCallee H hexpr hbounds hres hbox hnotInShr hread hnoLB hnotBot hty
      hsrNoBot hvalMatch hnoBoxPtr hwrite hpl_ast hpl hfn hresC hnoopC hpi hresH Φ Ψ := by
    iintro Hdrop Hwp Hk
    ihave Hsim := (charonSimInvDrop_iff_simInv_empty sc ctx ci TermPost hNoUb fr Ω env_exec extPin).1 $$ Hdrop
    iapply (ops.dropPlace_noop_pure_deinit fr th hth Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty it_pl mPlace mmPlace
      fnPtr callee resolvedCallee H hexpr hbounds hres hbox hnotInShr hread hnoLB hnotBot hty
      hsrNoBot hvalMatch hnoBoxPtr hwrite hpl_ast hpl hfn hresC hnoopC hpi hresH Φ Ψ) $$ Hsim Hwp [Hk]
    iintro %env₁ %a_l1 %a_hi %hpure Hψ Hsim₂ %p_mr %ty_mr
    ihave Hdrop₂ := (charonSimInvDrop_iff_simInv_empty sc ctx ci TermPost hNoUb fr Ω₂ env₁ extPin).2 $$ Hsim₂
    iapply Hk $$ %env₁ %a_l1 %a_hi [] Hψ Hdrop₂ %p_mr %ty_mr
    ipureintro; exact hpure
  dropPlace_glue_focus fr th th1 hth hext Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty pt mk
      fnPtr callee resolvedCallee it_pl mPlace argPlace H hexpr hbounds hres hbox hnotInShr
      hread hnoLB hnotBot hty hsrNoBot hvalMatch hnoBoxPtr hwrite hpl_ast hpl htyLow hfn hresC hneedsC hpi hmk
      hresH Φ Ψ := by
    iintro Hdrop Hwp Hk
    ihave Hsim := (charonSimInvDrop_iff_simInv_empty sc ctx ci TermPost hNoUb fr Ω env_exec extPin).1 $$ Hdrop
    iapply (ops.dropPlace_glue_focus fr th th1 hth hext Ω Ω₁ Ω₂ env_exec pl sp h_pl v ty pt mk
      fnPtr callee resolvedCallee it_pl mPlace argPlace H hexpr hbounds hres hbox hnotInShr
      hread hnoLB hnotBot hty hsrNoBot hvalMatch hnoBoxPtr hwrite hpl_ast hpl htyLow hfn hresC hneedsC hpi hmk
      hresH Φ Ψ) $$ Hsim Hwp [Hk]
    iintro %env₁ %p_mr %ty_mr Hψ ⟨%a_l1, %a_hi, %v_llbc, %hpure, Hhi, Hinb, Hpool, Hclose⟩
    iapply Hk $$ %env₁ %p_mr %ty_mr Hψ [Hhi Hinb Hpool Hclose]
    iexists a_l1, a_hi, v_llbc
    isplitr; · ipureintro; exact hpure
    isplitl [Hhi]; · iexact Hhi
    isplitl [Hinb]; · iexact Hinb
    isplitl [Hpool]; · iexact Hpool
    iintro Hdeinit Hpool'
    ihave Hupd := Hclose $$ Hdeinit Hpool'
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hupd
    iintro Hsim₂
    iapply (charonSimInvDrop_iff_simInv_empty sc ctx ci TermPost hNoUb fr Ω₂ env₁ extPin).2 $$ Hsim₂
  shallowBoxDrop_exec callResolvesTo fr Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃
      tmpPl bPl destPl c uw rest post st sp_b sp_dest tmpLoc it_b it_tmp it_dest
      h_b h_tmp h_dest innerTy v_tmp_old v_dest_old Φ hth hdropCall hargs
      hb_expr hb_bounds hb_res hb_box hb_notInShr hb_ty hb_read
      htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty htmp_read htmp_noLB
      hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr
      hdest_ty hdest_read hdest_noLB hw_dest := by
    iintro #Hspec Hlu
    iapply (ops.shallowBoxDrop_exec callResolvesTo fr Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃
      tmpPl bPl destPl c uw rest post st sp_b sp_dest tmpLoc it_b it_tmp it_dest
      h_b h_tmp h_dest innerTy v_tmp_old v_dest_old Φ hth hdropCall hargs
      hb_expr hb_bounds hb_res hb_box hb_notInShr hb_ty hb_read
      htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty htmp_read htmp_noLB
      hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr
      hdest_ty hdest_read hdest_noLB hw_dest) $$ [] [Hlu]
    · iexact Hspec
    · inext
      iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hlu
      iintro ⟨%env_exec, Hdrop, Hwp, Hk⟩
      ihave Hsim := (charonSimInvDrop_iff_simInv_empty sc ctx ci TermPost hNoUb fr Ω env_exec extPin).1 $$ Hdrop
      iexists env_exec
      isplitl [Hsim]; · iexact Hsim
      isplitl [Hwp]; · iexact Hwp
      iintro %env₃ %fr' %st' %hpure Hφ Hsim₃
      ihave Hdrop₃ := (charonSimInvDrop_iff_simInv_empty sc ctx ci TermPost hNoUb fr' Ω₃ env₃ extPin).2 $$ Hsim₃
      iapply Hk $$ %env₃ %fr' %st' [] Hφ Hdrop₃
      ipureintro; exact hpure

/-- Complete `ControlLeafHyps.call_stmt_sound` derivation from `CallDagStageOps` + `reorg_sound`,
    covering `SymEval.call`, `SymEval.reorgPre`, `SymEval.stateRelPre`, and `SymEval.postWeaken`. -/
theorem call_stmt_sound_of_stageOps
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    {extPin : CharonExtPinHook T GF sc}
    (reorgSound :
      ∀ {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
        (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
        (Φ : SymExecEnv sc.ctx → IProp GF),
        ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env' extPin))
    (stageOps : CallDagStageOps sc ctx ci TermPost tbl fnEnv hvalid callees hcallees extPin)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    {Ω : SymState} {c : MiniRust.LLBC.Reg.Call} {dest : MiniRust.LLBC.Reg.Place}
    {uw : MiniRust.LLBC.Reg.Block} {post : SymPost}
    {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (fr : StackFrame (BasicMem T))
    (rest : List _root_.MiniRust.LLBC.Statement)
    (st : AstState T ctx ci (.Call c.erase dest.erase uw.erase :: rest)) (laPost : LAstPost T GF)
    (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (hcallAst : fdCallAstWf krate fd sc.ctx.aliasFuel c dest = true)
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (hsym : SymEval krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => CallSpecOracle Eff krate c_ctx)
        (callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm)
      ctx.sb.argCount Ω (.stmt (.Call c dest uw)) post it_s) :
    □ ▷ CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Φ_s ∗
        (∀ th' (st_rest : AstState T ctx ci rest),
          ⌜Thread.SameRuntime th' st_rest.th⌝ -∗
          (charonCtrlAstPost sc ctx ci TermPost post Φ_s extPin).normal th' -∗
          LAstWP ctx ci TermPost ci.entryMask rest laPost st_rest)) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Call c.erase dest.erase uw.erase :: rest) laPost st := by
  generalize ht_eq : SymEvalTarget.stmt (.Call c dest uw) = tgt at hsym
  induction hsym generalizing fr st laPost Φ_s with
  | @call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ matchAbs _ _
      hspec hexpr hbounds hresPre hbox hnotInShrPre hread hnoLB htyDest hdeinit
      hargs hresPost hnotInShrPost htyEq hwrite hpost hrel =>
    injection ht_eq with hs_eq
    injection hs_eq with hc_eq hdest_eq huw_eq
    subst hc_eq hdest_eq huw_eq
    iintro #Hcrate Hlu
    iapply (stmtSound_call_dag_hdr sc ctx ci TermPost tbl fnEnv hvalid callees hcallees stageOps
      fr matchAbs st hsc_ctx hth hspec hexpr hbounds hresPre hbox hnotInShrPre hread hnoLB htyDest
      hdeinit hargs hresPost hnotInShrPost htyEq hwrite hcallAst hrel Φ_s) $$ Hcrate
    inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hlu
    iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
    iexists env_exec
    isplitl [Hsim]; · iexact Hsim
    isplitl [Hwp]; · iexact Hwp
    iintro %env₂ %fr' %st' %⟨_, hth'⟩ Hφ Hsim'
    have ⟨hfn', hsort'⟩ := cdg_astState_frame_props st' fr' hth'
    have hrefl' : Thread.SameRuntime st'.th st'.th := by rw [hth']; exact Thread.SameRuntime_refl
    iapply Hk $$ %st'.th %st' [] [Hφ Hsim']
    · ipureintro; exact hrefl'
    · dsimp only [charonCtrlAstPost]
      iexists _, fr', env₂
      isplitr; · ipureintro; exact ⟨hpost, hth', hfn', hsort'⟩
      iframe Hsim' Hφ
  | reorgPre hreorg _ _ ih =>
    subst ht_eq
    iintro #Hcrate Hlu
    iapply (ih fr st laPost Φ_s hth rfl) $$ Hcrate
    inext
    iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hlu
    iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
    ihave Hwp_b := wpWith_bind_inv _ _ Φ_s $$ Hwp
    ihave Hupd := reorgSound fr env_exec _ hreorg $$ Hsim Hwp_b
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hk] Hupd
    iintro ⟨%env', Hwp', Hsim'⟩
    iexists env'; iframe Hsim' Hwp' Hk
  | stateRelPre hrel _ _ ih =>
    subst ht_eq
    iintro #Hcrate Hlu
    iapply (ih fr st laPost Φ_s hth rfl) $$ Hcrate
    inext
    iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hlu
    iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
    ihave Hwp_b := wpWith_bind_inv _ _ Φ_s $$ Hwp
    ihave Hupd := stageOps.stateRel_sound fr env_exec _ hrel $$ Hsim Hwp_b
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hk] Hupd
    iintro ⟨%env', Hwp', Hsim'⟩
    iexists env'; iframe Hsim' Hwp' Hk
  | @postWeaken _ _ post₁ post₂ xf it _ hweak _ ih =>
    subst ht_eq
    let Φ_inner : SymExitVal (SymExecEnv sc.ctx) → IProp GF := fun ex =>
      match ex with
      | .normal env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf .cont_normal env'; pure (.normal e'')) Φ_s
      | .brk d env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf (.brk d) env'; pure (.brk d e'')) Φ_s
      | .contLoop d env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf (.cont_loop d) env'; pure (.contLoop d e'')) Φ_s
      | .ret env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf .ret env'; pure (.ret e'')) Φ_s
    iintro #Hcrate Hlu
    iapply (ih fr st laPost Φ_inner hth rfl) $$ Hcrate
    inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hlu
    iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
    iexists env_exec
    isplitl [Hsim]; · iexact Hsim
    isplitl [Hwp]
    · ihave Hwp_b := wpWith_bind_inv (it env_exec) _ Φ_s $$ Hwp
      iapply (wpWith_wand (MSpecs := sc.MSpecs ci.γt) (TermPost := TermPost)) $$ [] Hwp_b
      iintro %ex Hx; cases ex <;> iexact Hx
    · iintro %th' %st_rest %hsame Hnorm₁
      iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        $$ [Hnorm₁]
      · iapply ((charonCtrlAstPost_weaken sc ctx ci TermPost
          (fun fr' env' Φ' hr => stageOps.stateRel_sound fr' env' Φ' hr) hweak Φ_s).1 th')
        iexact Hnorm₁
      · iintro Hnorm₂
        iapply Hk $$ %th' %st_rest [] Hnorm₂
        ipureintro; exact hsame
  | _ => cases ht_eq

/-- Complete `ControlLeafHyps.drop_stmt_sound` derivation lifting `StmtSoundDropHyp`
    (`CharonSimInvDrop`) to `CharonSimInvCtrl` via `CharonLocalDomInv` local-key preservation. -/
theorem drop_stmt_sound_of_dropHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    (callOracle : CallSpecOracle Eff krate sc.ctx)
    {extPin : CharonExtPinHook T GF sc}
    (reorgSound :
      ∀ {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
        (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
        (Φ : SymExecEnv sc.ctx → IProp GF),
        ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env' extPin))
    (relSound :
      ∀ {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
        (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
        (Φ : SymExecEnv sc.ctx → IProp GF),
        StateRelWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
        LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
          iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env' extPin))
    (dropHyp : StmtSoundDropHyp sc ctx ci TermPost tbl fnEnv dropOracle extPin)
    {Ω : SymState} {pl : MiniRust.LLBC.Reg.Place} {fnPtr : MiniRust.LLBC.Reg.FnPtr}
    {kind : DropKind} {uw : MiniRust.LLBC.Reg.Block} {post : SymPost}
    {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
    (fr : StackFrame (BasicMem T))
    (rest : List _root_.MiniRust.LLBC.Statement)
    (st : AstState T ctx ci (.Drop pl.erase fnPtr.erase kind uw.erase :: rest)) (laPost : LAstPost T GF)
    (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF)
    (hpl_ast : fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hth : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                     state := .Enabled, unwind_payloads := ci.up })
    (hsym : SymEval krate sc.opaqueAdts sc.ctx sc.sglobSig dropOracle callOracle
      ctx.sb.argCount Ω (.stmt (.Drop pl fnPtr kind uw)) post it_s) :
    □ ▷ CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Φ_s ∗
        (∀ th' (st_rest : AstState T ctx ci rest),
          ⌜Thread.SameRuntime th' st_rest.th⌝ -∗
          (charonCtrlAstPost sc ctx ci TermPost post Φ_s extPin).normal th' -∗
          LAstWP ctx ci TermPost ci.entryMask rest laPost st_rest)) -∗
    LAstWP ctx ci TermPost ci.entryMask (.Drop pl.erase fnPtr.erase kind uw.erase :: rest) laPost st := by
  generalize ht_eq : SymEvalTarget.stmt (.Drop pl fnPtr kind uw) = tgt at hsym
  induction hsym generalizing fr st laPost Φ_s with
  | dropConditionalBot hexpr hbounds hres hbox hbot hpost =>
    injection ht_eq with hs_eq
    injection hs_eq with hpl_eq hfp_eq hkind_eq huw_eq
    subst hpl_eq hfp_eq hkind_eq huw_eq
    iintro #_ Hlu
    iapply (dropHyp.dropConditionalBot_sound fr st hth hexpr hbounds hres hbox hbot hpl_ast Φ_s)
    inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hlu
    iintro ⟨%env_exec, Hctrl, Hwp, Hk⟩
    have hunf : ∀ Ω_x, CharonSimInvCtrl sc ci TermPost fr Ω_x env_exec extPin ⊢@{IProp GF}
        iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗ ⌜CharonLocalDomInv Ω_x fr⌝ ∗
          CharonStateInterp sc ci.γt ci.γf fr Ω_x env_exec extPin ∗ NaPool ci.γt (↑unsyncN)) :=
      fun _ => by unfold CharonSimInvCtrl; exact .rfl
    icases hunf _ $$ Hctrl with ⟨%hNoUb, %hdom, Hcsi, Hpool⟩
    iexists env_exec
    isplitl [Hcsi Hpool]; · unfold CharonSimInvDrop; iframe Hcsi Hpool
    isplitl [Hwp]; · dsimp only; iexact Hwp
    iintro %env₁ %fr' %st' %⟨hsame, hth'⟩ Hφ Hdrop'
    have hunf_d : ∀ fr_x Ω_x env_x, CharonSimInvDrop sc ci fr_x Ω_x env_x extPin ⊢@{IProp GF}
        iprop(CharonStateInterp sc ci.γt ci.γf fr_x Ω_x env_x extPin ∗ NaPool ci.γt (↑unsyncN)) :=
      fun _ _ _ => by unfold CharonSimInvDrop; exact .rfl
    icases hunf_d _ _ _ $$ Hdrop' with ⟨Hcsi', Hpool'⟩
    have ⟨hfn', hsort'⟩ := cdg_astState_frame_props st' fr' hth'
    have hdom' := cdg_localDom_of_sameRuntime_and_keys hth hth' hsame hdom (cdg_evalPlaceExpr_localKeys_eq hexpr)
    have hrefl' : Thread.SameRuntime st'.th st'.th := by rw [hth']; exact Thread.SameRuntime_refl
    iapply Hk $$ %st'.th %st' [] [Hφ Hcsi' Hpool']
    · ipureintro; exact hrefl'
    · dsimp only [charonCtrlAstPost]
      iexists _, fr', env₁
      isplitr; · ipureintro; exact ⟨hpost, hth', hfn', hsort'⟩
      isplitl [Hcsi' Hpool']
      · unfold CharonSimInvCtrl
        isplitr; · ipureintro; exact hNoUb
        isplitr; · ipureintro; exact hdom'
        iframe Hcsi' Hpool'
      · iexact Hφ
  | dropActive valOf hexpr hbounds hres hbox hnotInShr hread hnoLB hnotBot hty hnonNoop hwrite hpost hrel hval =>
    injection ht_eq with hs_eq
    injection hs_eq with hpl_eq hfp_eq hkind_eq huw_eq
    subst hpl_eq hfp_eq hkind_eq huw_eq
    iintro #Hcrate Hlu
    iapply (dropHyp.dropActive_sound fr valOf st hth hexpr hbounds hres hbox hnotInShr hread
      hnoLB hnotBot hty hnonNoop hwrite hpl_ast hrel hval Φ_s) $$ Hcrate
    inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hlu
    iintro ⟨%env_exec, Hctrl, Hwp, Hk⟩
    have hunf : ∀ Ω_x, CharonSimInvCtrl sc ci TermPost fr Ω_x env_exec extPin ⊢@{IProp GF}
        iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗ ⌜CharonLocalDomInv Ω_x fr⌝ ∗
          CharonStateInterp sc ci.γt ci.γf fr Ω_x env_exec extPin ∗ NaPool ci.γt (↑unsyncN)) :=
      fun _ => by unfold CharonSimInvCtrl; exact .rfl
    icases hunf _ $$ Hctrl with ⟨%hNoUb, %hdom, Hcsi, Hpool⟩
    iexists env_exec
    isplitl [Hcsi Hpool]; · unfold CharonSimInvDrop; iframe Hcsi Hpool
    isplitl [Hwp]
    · ihave Hwp_b := wpWith_bind_inv _ _ Φ_s $$ Hwp
      iapply wpWith_bind
      iapply (wpWith_wand (MSpecs := sc.MSpecs ci.γt) (TermPost := TermPost)) $$ [] Hwp_b
      iintro %env₁ H1
      cases valOf env₁ <;> iexact H1
    iintro %env₂ %fr' %st' %⟨hsame, hth'⟩ Hφ Hdrop'
    have hunf_d : ∀ fr_x Ω_x env_x, CharonSimInvDrop sc ci fr_x Ω_x env_x extPin ⊢@{IProp GF}
        iprop(CharonStateInterp sc ci.γt ci.γf fr_x Ω_x env_x extPin ∗ NaPool ci.γt (↑unsyncN)) :=
      fun _ _ _ => by unfold CharonSimInvDrop; exact .rfl
    icases hunf_d _ _ _ $$ Hdrop' with ⟨Hcsi', Hpool'⟩
    have ⟨hfn', hsort'⟩ := cdg_astState_frame_props st' fr' hth'
    have hkeys₁ := cdg_evalPlaceExpr_localKeys_eq hexpr
    have hkeys₂ := cdg_symHole_write?_localKeys_eq hwrite
    have hkeys₃ := cdg_stateRelWithEnv_localKeys_eq hrel
    have hdom' := cdg_localDom_of_sameRuntime_and_keys hth hth' hsame hdom
      (fun x => (hkeys₃ x).trans ((hkeys₂ x).trans (hkeys₁ x)))
    have hrefl' : Thread.SameRuntime st'.th st'.th := by rw [hth']; exact Thread.SameRuntime_refl
    iapply Hk $$ %st'.th %st' [] [Hφ Hcsi' Hpool']
    · ipureintro; exact hrefl'
    · dsimp only [charonCtrlAstPost]
      iexists _, fr', env₂
      isplitr; · ipureintro; exact ⟨hpost, hth', hfn', hsort'⟩
      isplitl [Hcsi' Hpool']
      · unfold CharonSimInvCtrl
        isplitr; · ipureintro; exact hNoUb
        isplitr; · ipureintro; exact hdom'
        iframe Hcsi' Hpool'
      · iexact Hφ
  | reorgPre hreorg _ _ ih =>
    subst ht_eq
    iintro #Hcrate Hlu
    iapply (ih fr st laPost Φ_s hth rfl) $$ Hcrate
    inext
    iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hlu
    iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
    ihave Hwp_b := wpWith_bind_inv _ _ Φ_s $$ Hwp
    ihave Hupd := reorgSound fr env_exec _ hreorg $$ Hsim Hwp_b
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hk] Hupd
    iintro ⟨%env', Hwp', Hsim'⟩
    iexists env'; iframe Hsim' Hwp' Hk
  | stateRelPre hrel _ _ ih =>
    subst ht_eq
    iintro #Hcrate Hlu
    iapply (ih fr st laPost Φ_s hth rfl) $$ Hcrate
    inext
    iapply (LUpd_bind ctx.κ ci.γt ci.γf) $$ Hlu
    iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
    ihave Hwp_b := wpWith_bind_inv _ _ Φ_s $$ Hwp
    ihave Hupd := relSound fr env_exec _ hrel $$ Hsim Hwp_b
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hk] Hupd
    iintro ⟨%env', Hwp', Hsim'⟩
    iexists env'; iframe Hsim' Hwp' Hk
  | @postWeaken _ _ post₁ post₂ xf it _ hweak _ ih =>
    subst ht_eq
    let Φ_inner : SymExitVal (SymExecEnv sc.ctx) → IProp GF := fun ex =>
      match ex with
      | .normal env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf .cont_normal env'; pure (.normal e'')) Φ_s
      | .brk d env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf (.brk d) env'; pure (.brk d e'')) Φ_s
      | .contLoop d env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf (.cont_loop d) env'; pure (.contLoop d e'')) Φ_s
      | .ret env' => wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let e'' ← xf .ret env'; pure (.ret e'')) Φ_s
    iintro #Hcrate Hlu
    iapply (ih fr st laPost Φ_inner hth rfl) $$ Hcrate
    inext
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hlu
    iintro ⟨%env_exec, Hsim, Hwp, Hk⟩
    iexists env_exec
    isplitl [Hsim]; · iexact Hsim
    isplitl [Hwp]
    · ihave Hwp_b := wpWith_bind_inv (it env_exec) _ Φ_s $$ Hwp
      iapply (wpWith_wand (MSpecs := sc.MSpecs ci.γt) (TermPost := TermPost)) $$ [] Hwp_b
      iintro %ex Hx; cases ex <;> iexact Hx
    · iintro %th' %st_rest %hsame Hnorm₁
      iapply (last_lupd (ctx := ctx) (ci := ci) (TermPost := TermPost) (F := ci.entryMask))
        $$ [Hnorm₁]
      · iapply ((charonCtrlAstPost_weaken sc ctx ci TermPost
          (fun fr' env' Φ' hr => relSound fr' env' Φ' hr) hweak Φ_s).1 th')
        iexact Hnorm₁
      · iintro Hnorm₂
        iapply Hk $$ %th' %st_rest [] Hnorm₂
        ipureintro; exact hsame
  | _ => cases ht_eq

/-- Complete `ControlLeafHyps.shallowBoxDrop_sound` derivation lifting `StmtSoundDropHyp.shallowBoxDrop_sound`
    from `CharonSimInvDrop` to `CharonSimInvCtrl` via 6-step local-key preservation. -/
theorem shallowBoxDrop_sound_of_dropHyp
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (dropOracle : DropSpecOracle Eff krate sc.ctx)
    {extPin : CharonExtPinHook T GF sc}
    (dropHyp : StmtSoundDropHyp sc ctx ci TermPost tbl fnEnv dropOracle extPin)
    (fr : StackFrame (BasicMem T))
    {Ω Ω_b Ω_tmp Ω₁ Ω₂ Ω_destPre Ω₃ : SymState}
    {tmpPl bPl destPl : MiniRust.LLBC.Reg.Place} {c : MiniRust.LLBC.Reg.Call} {uw : MiniRust.LLBC.Reg.Block}
    {rest : List _root_.MiniRust.LLBC.Statement} {laPost : LAstPost T GF}
    (st : AstState T ctx ci (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest))
    {sp_b sp_dest : SymPlace} {tmpLoc : LocalId}
    {it_b it_tmp it_dest : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {h_b h_tmp h_dest : SymHole} {innerTy : SymTy} {v_tmp_old v_dest_old : SymVal}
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
    (hw_dest : h_dest.write? Ω_destPre (.tuple []) = some Ω₃)
    (Φ : SymExecEnv sc.ctx → IProp GF) :
    □ ▷ CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
    ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
      iprop(∃ env_exec : SymExecEnv sc.ctx,
        CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (do let env₁ ← it_b env_exec; let env₂ ← it_tmp env₁; it_dest env₂) Φ ∗
        (∀ env₃ (fr' : StackFrame (BasicMem T)) (st' : AstState T ctx ci rest),
          ⌜Thread.SameRuntime st.th st'.th ∧
            st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'],
                       state := .Enabled, unwind_payloads := ci.up }⌝ -∗
          Φ env₃ -∗
          CharonSimInvCtrl sc ci TermPost fr' Ω₃ env₃ extPin -∗
          LAstWP ctx ci TermPost ci.entryMask rest laPost st')) -∗
    LAstWP ctx ci TermPost ci.entryMask
      (.Assign tmpPl.erase (.Ref bPl.erase .Mut) :: .Call c.erase destPl.erase uw.erase :: rest) laPost st := by
  iintro #Hcrate Hlu
  iapply (dropHyp.shallowBoxDrop_sound fr st hth hdropCall hargs hb_expr hb_bounds hb_res hb_box
    hb_notInShr hb_ty hb_read htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty
    htmp_read htmp_noLB hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr
    hdest_ty hdest_read hdest_noLB hw_dest Φ) $$ Hcrate
  inext
  iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [] Hlu
  iintro ⟨%env_exec, Hctrl, Hwp, Hk⟩
  have hunf : CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin ⊢@{IProp GF}
      iprop(⌜∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝⌝ ∗ ⌜CharonLocalDomInv Ω fr⌝ ∗
        CharonStateInterp sc ci.γt ci.γf fr Ω env_exec extPin ∗ NaPool ci.γt (↑unsyncN)) := by
    unfold CharonSimInvCtrl; exact .rfl
  icases hunf $$ Hctrl with ⟨%hNoUb, %hdom, Hcsi, Hpool⟩
  iexists env_exec
  isplitl [Hcsi Hpool]; · unfold CharonSimInvDrop; iframe Hcsi Hpool
  isplitl [Hwp]; · iexact Hwp
  iintro %env₃ %fr' %st' %⟨hsame, hth'⟩ Hφ Hdrop'
  have hunf_d : ∀ fr_x Ω_x env_x, CharonSimInvDrop sc ci fr_x Ω_x env_x extPin ⊢@{IProp GF}
      iprop(CharonStateInterp sc ci.γt ci.γf fr_x Ω_x env_x extPin ∗ NaPool ci.γt (↑unsyncN)) :=
    fun _ _ _ => by unfold CharonSimInvDrop; exact .rfl
  icases hunf_d _ _ _ $$ Hdrop' with ⟨Hcsi', Hpool'⟩
  have hkeys : ∀ x, (Ω₃.getLocal? x).isSome = (Ω.getLocal? x).isSome := fun x =>
    (cdg_symHole_write?_localKeys_eq hw_dest x).trans <|
    (cdg_evalPlaceExpr_localKeys_eq hdest_expr x).trans <|
    (cdg_symHole_write?_localKeys_eq hw_tmp x).trans <|
    (cdg_symHole_write?_localKeys_eq hw_b x).trans <|
    (cdg_evalPlaceExpr_localKeys_eq htmp_expr x).trans
    (cdg_evalPlaceExpr_localKeys_eq hb_expr x)
  have hdom' := cdg_localDom_of_sameRuntime_and_keys hth hth' hsame hdom hkeys
  iapply Hk $$ %env₃ %fr' %st' [] Hφ [Hcsi' Hpool']
  · ipureintro; exact ⟨hsame, hth'⟩
  · unfold CharonSimInvCtrl
    isplitr; · ipureintro; exact hNoUb
    isplitr; · ipureintro; exact hdom'
    iframe Hcsi' Hpool'

/-- Complete Wave-3C body-execution linking bundle combining:
    - `M56` / `M57` / `M59`: `reorg_sound`, `basic_stmt_sound`, switch scrutinee rules, `symState_fr_ret0`,
    - `M60`: switch target/type lowering alignment and loop `Break 0` reachability,
    - `M61`: `StmtSoundDropHyp` (`dropConditionalBot`, `dropActive`, `shallowBoxDrop`), and
    - `M63`: `CallDagStageOps` (`hinst`, `hnbox_of_callOracle`, `stateRel_sound`, `exec_call_core`),
    with zero passthrough `hctrl` (`[P1-Dag-2]`). -/
structure BodySoundLinkBundle
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    (stmtWf : MiniRust.LLBC.Reg.Statement → Prop := fun _ => True) : Type 2 where
  hclosed : StmtPredClosed stmtWf
  hbodyWf : ∀ s ∈ (fd.body.map (fun sb => sb.body.statements)).getD [], stmtWf s
  hstmtToDropAst :
    ∀ pl fnPtr kind uw, stmtWf (.Drop pl fnPtr kind uw) →
      fdPlaceAstWf krate fd sc.ctx.aliasFuel pl = true
  hstmtToCallAst :
    ∀ c dest uw, stmtWf (.Call c dest uw) →
      fdCallAstWf krate fd sc.ctx.aliasFuel c dest = true
  reorg_sound :
    ∀ {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
      (fr : StackFrame (BasicMem T)) (env_exec : SymExecEnv sc.ctx)
      (Φ : SymExecEnv sc.ctx → IProp GF),
      ReorgWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf →
      CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (xf env_exec) Φ -∗
      LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env', Φ env' ∗ CharonSimInvCtrl sc ci TermPost fr Ω' env' extPin)
  basic_stmt_sound :
    ∀ {Ω : SymState} {s : MiniRust.LLBC.Reg.Statement} {post : SymPost}
      {it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv sc.ctx))}
      (fr : StackFrame (BasicMem T))
      (rest : List _root_.MiniRust.LLBC.Statement)
      (st : AstState T ctx ci (s.erase :: rest)) (laPost : LAstPost T GF)
      (Φ_s : SymExitVal (SymExecEnv sc.ctx) → IProp GF),
      isBasicCharonStmt ctx.sb.argCount s →
      stmtWf s →
      st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
                state := .Enabled, unwind_payloads := ci.up } →
      SymEval krate sc.opaqueAdts sc.ctx sc.sglobSig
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
        ctx.sb.argCount Ω (.stmt s) post it_s →
      ▷ LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask
        iprop(∃ env_exec : SymExecEnv sc.ctx,
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Φ_s ∗
          (∀ th' (st_rest : AstState T ctx ci rest),
            ⌜Thread.SameRuntime th' st_rest.th⌝ -∗
            (charonCtrlAstPost sc ctx ci TermPost post Φ_s extPin).normal th' -∗
            LAstWP ctx ci TermPost ci.entryMask rest laPost st_rest)) -∗
      LAstWP ctx ci TermPost ci.entryMask (s.erase :: rest) laPost st
  evalBool_scrut_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
        (op : MiniRust.LLBC.Reg.Operand) (v_s : SymVal)
        (it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool)))
        (mOp : PolyValueExpr) (mmOp : ValueExpr),
        EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω op v_s (.scalar .Bool) Ω₁ it_s →
        ((∃ d brs, stmtWf (.Switch d brs) ∧ op = d.scrutinee) ∨
          (∃ a uw, stmtWf (.Assert a uw) ∧ op = a.cond)) →
        OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mOp →
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOp mmOp →
        ∀ (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
          (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool)) → IProp GF),
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Ψ -∗
          (∀ env₁ a_b,
            ⌜v_s = .bool (cast sc.ctx.carrier_bool a_b) ∨ (∃ σ, v_s = .sym σ (.scalar .Bool))⌝ -∗
            Ψ (env₁, a_b) -∗
            CharonSimInvCtrl sc ci TermPost fr Ω₁ env₁ extPin -∗
            Φ (.Bool (cast sc.ctx.carrier_bool a_b)) .Bool) -∗
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th mmOp Φ
  evalIntOrChar_scrut_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr],
             state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
        (op : MiniRust.LLBC.Reg.Operand) (v_s : SymVal) (ity : IntegerTy)
        (it_s : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer ity))))
        (mScrut : PolyValueExpr) (mmScrut : ValueExpr),
        EvalOperand krate sc.opaqueAdts sc.ctx sc.sglobSig Ω op v_s (.scalar (.Integer ity)) Ω₁ it_s →
        (∃ d brs, stmtWf (.Switch d brs) ∧ op = d.scrutinee) →
        SwitchScrutLowers ctx.krate ctx.ptrSize pc.bundle op.erase mScrut →
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mScrut mmScrut →
        ∀ (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
          (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer ity))) → IProp GF),
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_s env_exec) Ψ -∗
          (∀ env₁ a_i sv n,
            ⌜carrierToScalarVal? sc.ctx (.Integer ity) a_i = some sv ∧
              sv.intVal? = some n⌝ -∗
            Ψ (env₁, a_i) -∗
            CharonSimInvCtrl sc ci TermPost fr Ω₁ env₁ extPin -∗
            ∀ ty_m, Φ (.Int n) ty_m) -∗
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th mmScrut Φ
  evalEnumDiscr_concrete_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
        (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (t : SymReadTarget)
        (tyId : TypeDeclId) (vid : VariantId) (disc : Int) (fs : List SymVal) (adtTy : SymTy)
        (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
        (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
        PlaceBoundsOk Ω₁ sp → ResolvePlaceRead Ω₁ sp t →
        ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t (.variant tyId vid disc fs) adtTy →
        (∃ d brs, stmtWf (.Switch d brs) ∧ d.scrutinee = .Copy pl) →
        isEnumPlaceTy ctx.krate pl.ty.erase = true →
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace →
        PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv false mPlace mmPlace →
        ∀ (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          (∀ env₁, Ψ env₁ -∗ CharonSimInvCtrl sc ci TermPost fr Ω₁ env₁ extPin -∗ ∀ ty_m, Φ (.Int disc) ty_m) -∗
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th (.GetDiscriminant mmPlace) Φ
  expandSymEnum_sound :
    ∀ (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T)),
      th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up } →
      ∀ (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
        (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (h_scrut : SymHole)
        (tyId : TypeDeclId) (σ : SymId) (rs : List RegionVar) (ts : List SymTy)
        (cs : List Int) (trs : List SymTraitRef) (enumBranches : List ExpandEnumBranch)
        (it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
        (mPlace : PolyPlaceExpr) (mmPlace : PlaceExpr),
        EvalPlaceExpr krate sc.opaqueAdts sc.ctx sc.sglobSig Ω pl sp Ω₁ it_pl →
        PlaceBoundsOk Ω₁ sp → ResolvePlace Ω₁ sp h_scrut →
        (h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨
          h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs))) →
        ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId enumBranches →
        (∃ d brs, stmtWf (.Switch d brs) ∧ d.scrutinee = .Copy pl) →
        isEnumPlaceTy ctx.krate pl.ty.erase = true →
        PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mPlace →
        PlaceInstCore T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv false mPlace mmPlace →
        ∀ (Φ : MrValue → _root_.MiniRust.Ty → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF),
          (∀ env₁,
            (env₁.vals σ (.adt tyId rs ts cs trs) = none ∨
              (∃ a_enum, env₁.vals σ (.adt tyId rs ts cs trs) = some a_enum ∧
                sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = none) ∨
              (∃ a_enum vid d p_ft,
                env₁.vals σ (.adt tyId rs ts cs trs) = some a_enum ∧
                sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = some (vid, d, p_ft) ∧
                enumBranches.find? (fun b => b.disc == d) = none)) →
            Ψ env₁ ⊢@{IProp GF} |={⊤}=> ⌜False⌝) →
          CharonSimInvCtrl sc ci TermPost fr Ω env_exec extPin -∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) Ψ -∗
          (∀ env₁ a_enum vid d p_ft (br : ExpandEnumBranch) (Γ_br : SymValEnv sc.ctx),
            ⌜env₁.vals σ (.adt tyId rs ts cs trs) = some a_enum ∧
              sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = some (vid, d, p_ft) ∧
              enumBranches.find? (fun b => b.disc == d) = some br ∧
              br ∈ enumBranches ∧ br.disc = d ∧
              (∀ br' ∈ enumBranches, br'.disc = d → br' = br) ∧
              bindSymPairsTyped? sc.ctx br.fields (unpackRightProd sc.ctx p_ft.1 p_ft.2)
                (match h_scrut.read? Ω₁ with
                 | some (.symB _ _) =>
                   prePackAdtBacks sc.ctx Ω₁.abs σ tyId rs ts cs trs (some br.variantId) p_ft.1 p_ft.2 br.fields env₁
                 | _ => env₁).vals = some Γ_br⌝ -∗
            Ψ env₁ -∗
            CharonSimInvCtrl sc ci TermPost fr br.state
              ((match h_scrut.read? Ω₁ with
                | some (.symB _ _) =>
                  prePackAdtBacks sc.ctx Ω₁.abs σ tyId rs ts cs trs (some br.variantId) p_ft.1 p_ft.2 br.fields env₁
                | _ => env₁).withVals (fun _ => Γ_br)) extPin -∗
            ∀ ty_m, Φ (.Int d) ty_m) -∗
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
            ⊤ ci.entryMask ci.entryMask th (.GetDiscriminant mmPlace) Φ
  dropHyp :
    StmtSoundDropHyp sc ctx ci TermPost tbl fnEnv
      (@Eq.rec (PolyTyCtx Eff krate fd) hvalid.stdCtx (fun c_ctx _ => DropSpecOracle Eff krate c_ctx)
        (callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
          (layouts := hvalid.layouts) (dicts := hvalid.dicts)
          (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
          (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        sc.ctx (hsc_ctx.trans hcallees.hstd).symm)
      extPin
  callStageOps :
    CallDagStageOps sc ctx ci TermPost tbl fnEnv hvalid callees hcallees extPin
  hswitch_bool_ty : CharonSwitchBoolTyHyp sc ctx ci
  hswitch_bool_tgt : CharonSwitchBoolTgtHyp ctx ci krate
  hswitch_int_tgt : CharonSwitchIntTgtHyp ctx ci krate
  hswitch_enum_ty : CharonSwitchEnumTyHyp sc ctx ci TermPost extPin stmtWf
  hswitch_enum_m : CharonSwitchEnumMHyp ctx ci stmtWf

/-- Package the 3 crate-equality switch hypotheses (`hswitch_bool_ty`, `hswitch_bool_tgt`,
    `hswitch_int_tgt`) for `BodySoundLinkBundle` directly from `hkrate : ctx.krate = krate.erase`. -/
theorem charonSwitchTriplet_of_krate_eq
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (hkrate : ctx.krate = krate.erase) :
    CharonSwitchBoolTyHyp sc ctx ci ∧
    CharonSwitchBoolTgtHyp ctx ci krate ∧
    CharonSwitchIntTgtHyp ctx ci krate :=
  ⟨charonSwitchBoolTyHyp_of_krate_eq sc ctx ci hkrate,
   charonSwitchBoolTgtHyp_of_krate_eq ctx ci hkrate,
   charonSwitchIntTgtHyp_of_krate_eq ctx ci hkrate⟩

/-- Assemble `ControlLeafHyps` (`StmtSoundControlCore`) genuinely from `BodySoundLinkBundle`,
    wiring `drop_stmt_sound_of_dropHyp`, `shallowBoxDrop_sound_of_dropHyp`, and
    `call_stmt_sound_of_stageOps` with `P_ctx := ▷ CrateFnSpecsCharon` (`[P1-Dag-2]`). -/
noncomputable def mkControlLeafHyps
    {sem : SemCtx T GF pc} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (ctx : AstFunCtx T GF pc sem) (ci : AstCallerInfo T ctx)
    (TermPost : TerminationInfo → IProp GF)
    (tbl : MonoTables) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (callees : CalleeSpecTable Eff krate fd adtMap aliasFuel)
    (hcallees : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
    (hsc_ctx : sc.ctx = hvalid.ctx)
    {extPin : CharonExtPinHook T GF sc}
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (bundle : BodySoundLinkBundle sc ctx ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx extPin stmtWf) :
    ControlLeafHyps sc ctx ci TermPost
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
      extPin
      iprop(▷ CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv)
      stmtWf where
  reorg_sound := bundle.reorg_sound
  stateRel_sound := bundle.callStageOps.stateRel_sound
  basic_stmt_sound := bundle.basic_stmt_sound
  drop_stmt_sound fr rest st laPost Φ_s hsWf hth hsym :=
    drop_stmt_sound_of_dropHyp sc ctx ci TermPost tbl fnEnv _ _
      bundle.reorg_sound bundle.callStageOps.stateRel_sound bundle.dropHyp
      fr rest st laPost Φ_s (bundle.hstmtToDropAst _ _ _ _ hsWf) hth hsym
  shallowBoxDrop_sound fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ st _ _ _ _ _ _ _ _ _ _ _ _
      hth hdropCall hargs hb_expr hb_bounds hb_res hb_box hb_notInShr hb_ty hb_read
      htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty htmp_read
      htmp_noLB hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr hdest_ty
      hdest_read hdest_noLB hw_dest Φ :=
    shallowBoxDrop_sound_of_dropHyp sc ctx ci TermPost tbl fnEnv _ bundle.dropHyp
      fr st hth hdropCall hargs hb_expr hb_bounds hb_res hb_box hb_notInShr hb_ty hb_read
      htmp_expr htmp_bounds htmp_res htmp_box htmp_notInShr htmp_ty htmp_read htmp_noLB
      hw_b hw_tmp hdest_expr hdest_bounds hdest_res hdest_box hdest_notInShr hdest_ty
      hdest_read hdest_noLB hw_dest Φ
  call_stmt_sound fr rest st laPost Φ_s hsWf hth hsym :=
    call_stmt_sound_of_stageOps sc ctx ci TermPost tbl fnEnv hvalid callees hcallees hsc_ctx
      bundle.reorg_sound bundle.callStageOps _ fr rest st laPost Φ_s
      (bundle.hstmtToCallAst _ _ _ hsWf) hth hsym
  evalBool_scrut_sound := bundle.evalBool_scrut_sound
  evalIntOrChar_scrut_sound := bundle.evalIntOrChar_scrut_sound
  evalEnumDiscr_concrete_sound := bundle.evalEnumDiscr_concrete_sound
  expandSymEnum_sound := bundle.expandSymEnum_sound

/-- Top-level Wave-3C `SymEvalStmtsCharon` soundness linker (`M59` + `M60` + `M61` + `M62` + `M63`):
    genuinely invokes `StmtSoundControl.symEvalStmtsCharon_sound_4conj` over `mkControlLeafHyps`
    to produce `FnSoundDropGlue.SymEvalStmtsSoundHyp` (`[P1-Dag-2]`, zero passthrough `hctrl`). -/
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
    (extHook : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True)
    {stmtWf : MiniRust.LLBC.Reg.Statement → Prop}
    (bundleOf :
      ∀ (ci : AstCallerInfo T ac)
        (hsc_ctx : sc.ctx = hvalid.ctx)
        (hcallees_sc : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees)
        (_hac_krate : ac.krate = krate.erase)
        (_hac_fd : ac.fd = fd.erase)
        (_hκ : sc.env.hκ.toInstCtx = ac.κ)
        (_hmsp : sc.MSpecs = MSpecs)
        (_hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝),
        BodySoundLinkBundle sc ac ci TermPost tbl fnEnv hvalid callees hcallees_sc hsc_ctx extHook stmtWf) :
    SymEvalStmtsSoundHyp sc ac TermPost tbl MSpecs fnEnv hvalid callees extHook := by
  intro ci fr₀ st₀ Ω₀ Ω_end env₀ it Φ_ex hsc_ctx hcallees
    hac_krate hac_fd hκ hsym _hwf₀ hmsp hth₀ _hfn₀ _hsort₀ hdom_bound₀ hdom_align₀ hfr0_ret0 hNoUb
  subst hmsp
  have hcallees_sc : CalleeSpecsSound pc tbl TermPost sc.MSpecs hvalid fnEnv callees := hcallees
  have heq_cal :
      (hsc_ctx.trans hcallees_sc.hstd).symm = (hsc_ctx.trans hcallees.hstd).symm :=
    Subsingleton.elim _ _
  let bundle := bundleOf ci hsc_ctx hcallees_sc hac_krate hac_fd hκ rfl hNoUb
  let leafHyps := mkControlLeafHyps sc ac ci TermPost tbl fnEnv hvalid callees hcallees_sc hsc_ctx bundle
  have hsym_sc :
      SymEvalStmtsCharon krate sc.opaqueAdts sc.ctx sc.sglobSig
        ((hsc_ctx.trans hcallees_sc.hstd).symm ▸
          callees.dropOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
            (layouts := hvalid.layouts) (dicts := hvalid.dicts)
            (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
            (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        ((hsc_ctx.trans hcallees_sc.hstd).symm ▸
          callees.callOracle (tyCarriers := hvalid.tyCarriers) (constVals := hvalid.constVals)
            (layouts := hvalid.layouts) (dicts := hvalid.dicts)
            (adtCodec := l1Env.adtCodecOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts)
            (copyOracle := l1Env.copyOracleOf hvalid.tyCarriers hvalid.constVals hvalid.layouts hvalid.dicts))
        ac.sb.argCount Ω₀ ((fd.body.map (fun sb => sb.body.statements)).getD []) (SymPost.ofRet Ω_end) it := by
    rw [heq_cal]; exact hsym
  have hbody_map : fd.body.map StructuredBody.erase = some ac.sb := by
    have h0 : (fd.erase).body = some ac.sb := hac_fd ▸ ac.hsb
    exact h0
  obtain ⟨sb_r, hfd_b, hsb_er⟩ := Option.map_eq_some_iff.mp hbody_map
  have herase_ss : eraseStatementList ((fd.body.map (fun sb => sb.body.statements)).getD []) =
      ac.sb.body.statements := by
    rw [hfd_b]; dsimp only [Option.map_some, Option.getD_some]
    rw [← hsb_er]
    rcases sb_r with ⟨_, _, ⟨_⟩⟩
    rfl
  suffices hmain : ∀ (ss_tcb : List _root_.MiniRust.LLBC.Statement),
      eraseStatementList ((fd.body.map (fun sb => sb.body.statements)).getD []) = ss_tcb →
      ∀ (st_tcb : AstState T ac ci ss_tcb),
      st_tcb.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr₀],
                    state := .Enabled, unwind_payloads := ci.up } →
      (□ ▷ CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv -∗
        CharonStateInterp sc ci.γt ci.γf fr₀ Ω₀ env₀ extHook -∗
        NaPool ci.γt (↑unsyncN) -∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it env₀) Φ_ex -∗
        (∀ (fr_end : StackFrame (BasicMem T)) (deadRest : List _root_.MiniRust.LLBC.Statement)
           (st_ret : AstState T ac ci (.Return :: deadRest)) (env_end : SymExecEnv sc.ctx)
           (laPost_r : LAstPost T GF),
          ⌜st_ret.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_end],
                         state := .Enabled, unwind_payloads := ci.up } ∧
            fr_end.func = ac.mfn ∧ LLBC.IrisExt.specMapSorted fr_end.locals ∧
            (∀ x s, Ω_end.getLocal? x = some s → x < UInt32.size) ∧
            (∀ l ptr, fr_end.locals.get l = some ptr →
              ∃ x s, Ω_end.getLocal? x = some s ∧ l = ⟨mkName x⟩)⌝ -∗
          CharonStateInterp sc ci.γt ci.γf fr_end Ω_end env_end extHook -∗
          NaPool ci.γt (↑unsyncN) -∗
          Φ_ex (.ret env_end) -∗
          LAstWP ac ci TermPost ci.entryMask (.Return :: deadRest) laPost_r st_ret) -∗
        LAstWP ac ci TermPost ci.entryMask ss_tcb LAstPost.empty st_tcb) by
    exact hmain ac.sb.body.statements herase_ss st₀ hth₀
  rintro _ rfl st_tcb hth_tcb
  iintro #Hcrate Hcsi Hpool Hwp Hret
  iapply (symEvalStmtsCharon_sound_4conj sc ac ci TermPost iprop(emp) _ _ extHook
    iprop(▷ CrateFnSpecsCharon pc tbl TermPost sc.MSpecs krate fnEnv) leafHyps bundle.hclosed
    bundle.hswitch_bool_ty bundle.hswitch_bool_tgt bundle.hswitch_int_tgt
    bundle.hswitch_enum_ty bundle.hswitch_enum_m hsym_sc bundle.hbodyWf fr₀ env₀ st_tcb Φ_ex hth_tcb)
    $$ Hcrate [Hcsi Hpool] Hwp [Hret]
  · isplitr; · ipureintro; exact hNoUb
    isplitr; · ipureintro; exact ⟨hdom_bound₀, hdom_align₀, hfr0_ret0⟩
    isplitl [Hcsi]; · iexact Hcsi
    isplitl [Hpool]; · iexact Hpool
    itrivial
  · iintro %fr_end %deadRest %st_ret %env_end %laPost_r %⟨hth_end, hfn_end, hsort_end⟩
      ⟨%_, %hdom_end, Hcsi_end, Hpool_end, _⟩ Hφ
    iapply Hret $$ %fr_end %deadRest %st_ret %env_end %laPost_r [] Hcsi_end Hpool_end Hφ
    ipureintro
    exact ⟨hth_end, hfn_end, hsort_end, hdom_end.1, hdom_end.2.1⟩

end StmtSoundCallDagAndLinker

/-! ## Section 4: Silent Kernel Sanity Canaries -/

section CallDagSanityCanaries

private noncomputable example := @callNewEdges
private noncomputable example := @callDag_outlEdge_of_s_wire_slice
private noncomputable example := @buildDagAbsList_ownAbsDagEntries
private noncomputable example := @registerCallBacks_interpAbsDag
private noncomputable example := @callDag_interpAbsShrDagEager_pushAbsList
private noncomputable example := @mkCallShrRegionWand
private noncomputable example := @mkCallShrRegionWand_inv
private noncomputable example := @call_callShrWandsBag_pushList
private noncomputable example := @charonCallExtPinHook
private noncomputable example := @callStep_wire_and_extPin_preserve
private noncomputable example := @stmtSound_call_mode1_spec
private noncomputable example := @stmtSound_call_mode2_spec
private noncomputable example := @stmtSound_call_oracle_spec
private noncomputable example := @mkExecCallCore_regular_unpacked
private noncomputable example := @stmtSound_call_dag_hdr
private noncomputable example := @stmtSound_call_dag
private noncomputable example := @dropStateRelSound_of_simInv
private noncomputable example := @DropPlaceOps.toDropPlaceOpsHyp
private noncomputable example := @charonSwitchTriplet_of_krate_eq
private noncomputable example := @mkControlLeafHyps
private noncomputable example := @mkSymEvalStmtsSound

end CallDagSanityCanaries

end Aeneas.IrisWP
