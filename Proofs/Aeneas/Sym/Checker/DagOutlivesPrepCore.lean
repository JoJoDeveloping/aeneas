import Proofs.Aeneas.Sym.Checker.LoopAndPostReorg
import Proofs.Aeneas.Sym.SemanticsITree

/-!
# `[AU-1]` DAG Outlives Return Prep & Certified Function Borrow Checker (`Aeneas.Sym.Checker.DagOutlivesPrep`)

Implements `M39` (`AENEAS_LLBC_PORT_PLAN.md` `§3` row 13, `§4.3`, `[AU-1]`), unlocking Wave-4B
`#aeneas_*` Frontend (`M74..M76`):

1. **Section 1 — `[AU-1]` DAG Outlives Return Prep (`prepFinalSymDag?` / `prepFinalSymDag?_sound`)**:
   - **(a) `Ω.anons` Overwritten-Borrow Harvesting**: harvests active borrows/loans evacuated into
     `Ω.anons` (`.unnamed u`) into `canEnd = true` abstractions (`anonToAbs` / `eraseAnon` / `eraseAllAnons`).
   - **(b) Typed Multi-Hop Relay Reborrowing**: across `2+`-hop outlives chains (e.g. `'0 : '1`,
     `'1 : '2`, `'0 : '2`), synthesizes certified `.reborrowMutBorAbs` + `.mergeAbs` /
     `.mergeParentChild` relay steps along `immediateActiveShorts` / `outlivesDagOrder`.
   - **(c) `pipeIdsDag` Nested-Inner Sink Protection**: protects `initRes.pipeAbsIds` sinks by
     splitting nested borrows via `splitPendingMutBorrow{,Multi}` before harvesting and never
     merging `pipe` abstractions into outer `main` abstractions (`A_long`).
   - **(d) Final Canonicalization**: combines pre-return `Reorg` teardown, `Ω.anons` harvest,
     multi-hop relay, `pipeIdsDag` sink routing, `.clearAbs`, `.absPerm` (`mutBeforeSymProjDag`),
     and `Ω.abs` ordering, certified via `runReorgTrace?_sound`, `runStateRelTrace?_sound`, and
     `checkFinalSymDag?_sound`.
2. **Section 2 — Certified Symbolic Body & Function Borrow Checker (`checkBorrowChecksCharon?` & `checkBorrowChecksDropGlue?`)**:
   - Total fuel-bounded certificate verifier (`SymBodyCert`, `SymDropGlueCert`, `checkSymStmtsCert?`)
     lifting `ReorgStep` / `StateRelStep` traces, `EvalPlaceExpr` / `EvalOperand` / `EvalRval`,
     branches, `Loop` invariants, `Call` / `Drop`, `shallowBoxDrop`, `prepFinalSymDag?`, and
     `FinalSymDag` / `FinalSymDropGlue` into `BorrowChecksCharonGen` and `BorrowChecksDropGlue`.
3. **Section 3 — Kernel-Checked `by cbv` Canaries (`Zero #check`)**:
   - 2-hop DAG outlives relay, `Ω.anons` overwritten-borrow harvest, `pipeIdsDag` nested-inner
     sink protection (`*w = &mut *x`), and `drop_glue` certificate verification.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym.Checker

open Aeneas.Sym
open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg

/-! ## Section 1: `[AU-1]` DAG Outlives Return Prep (`prepFinalSymDag?`) -/

section DagOutlivesPrep

/-- Certified output of `prepFinalSymDag?`: `Reorg` + `StateRel` traces transforming `Ω`
    into `endState`, verified by `checkFinalSymDag?` to produce `(finalState, contract)`. -/
structure FinalSymPrepResult where
  reorgTrace    : List ReorgStep
  stateRelTrace : List StateRelStep
  midState      : SymState
  endState      : SymState
  finalState    : SymState
  contract      : FinalSymContract

private def dagPrep_mainIds (initRes : InitSymResult) : List AbsId :=
  initRes.mainAbsIds.map Prod.snd

private def dagPrep_pipeIds (initRes : InitSymResult) : List AbsId :=
  initRes.pipeAbsIds.map Prod.snd

private def dagPrep_allDagIds (initRes : InitSymResult) : List AbsId :=
  dagPrep_mainIds initRes ++ dagPrep_pipeIds initRes

private def dagPrep_mainIdOfRegion? (initRes : InitSymResult) (ρ : RegionVar) : Option AbsId :=
  lookupDagAbsId? initRes.mainAbsIds ρ

private def dagPrep_pipeIdOfRegion? (initRes : InitSymResult) (ρ : RegionVar) : Option AbsId :=
  lookupDagAbsId? initRes.pipeAbsIds ρ

/-- Pick a `splitPendingMutBorrow{,Multi}` step moving nested inner borrows out of a non-return
    local or anon into protected `initRes.pipeAbsIds` sinks before any `anonToAbs` / `borToAbs`. -/
private def dagPrep_pickSplitPendingStep? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (initRes : InitSymResult) (Ω : SymState) : Option ReorgStep :=
  let holes : List SymHole :=
    (Ω.locals.toList.filterMap fun (x, s) =>
      if x == 0 then none else match s with | .live _ => some (.localHole x .hole) | .dead _ => none) ++
    (Ω.anons.toList.map fun (u, _) => .anonHole u .hole)
  (dagPrep_mainIds initRes).findSome? fun outerId =>
    match Ω.findAbs? outerId with
    | none => none
    | some A_outer =>
      (A_outer.entries.zipIdx).findSome? fun (e, idx) =>
        match e with
        | .loanMut ℓ ty_in =>
          if !ty_in.hasBorrows || !ty_in.nestedMutShapeOk then none
          else holes.findSome? fun h_bor =>
            match h_bor.read? Ω with
            | some (.borrowMut ℓ' v_inner) =>
              if ℓ' == ℓ && v_inner.canSplitPendingMut &&
                 (boxDerefPtrPlacesInVal v_inner).isEmpty && noBoxDerefIntoMutHole Ω h_bor then
                let candidates : List ReorgStep :=
                  let targets : List SplitPendingTarget :=
                    initRes.pipeAbsIds.filterMap fun (ρ_in, pipeId) =>
                      match Ω.findAbs? pipeId with
                      | some A_pipe =>
                        if A_pipe.parents.contains outerId && A_pipe.regions.contains ρ_in &&
                           ty_in.containsRegion ρ_in &&
                           splitPendingTargetNoOverlap [ρ_in] v_inner ty_in &&
                           (!((splitPendingByTyDag [ρ_in] v_inner ty_in).2.isEmpty) ||
                            (ty_in.giveBackSlotTy? [ρ_in]).isSome) then
                          some { pipeId := pipeId, R_reg := [ρ_in] }
                        else none
                      | none => none
                  let h_loan := SymLoanTarget.absHole outerId idx .hole
                  match targets with
                  | [] => []
                  | [t] => [.splitPendingMutBorrow h_loan h_bor t.pipeId t.R_reg,
                            .splitPendingMutBorrowMulti h_loan h_bor [t]]
                  | ts => [.splitPendingMutBorrowMulti h_loan h_bor ts]
                candidates.find? fun stp => (applyReorgStep? krate opaqueAdts Ω stp).isSome
              else none
            | _ => none
        | _ => none

private def dagPrep_pickAnyEndMutOrShrStep? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (Ω : SymState) : Option (ReorgStep × SymState) :=
  -- Try ending dead shared/reserved borrows in `anons` or non-ret locals, then `canEnd = true` abs,
  -- then ending dead loans in `anons` or non-ret locals, without touching `local 0`.
  match Ω.anons.toList.findSome? (fun (u, _) => pickEndShrBorHoleInPlace? Ω (.anonHole u .hole)) with
  | some s => (applyReorgStep? krate opaqueAdts Ω s).map (s, ·)
  | none =>
    let locShr? := Ω.locals.toList.findSome? fun (x, slot) =>
      if x == 0 then none
      else match slot with
      | .dead _ => none
      | .live v => if v.hasBorrows then pickEndShrBorHoleInPlace? Ω (.localHole x .hole) else none
    match locShr? with
    | some s => (applyReorgStep? krate opaqueAdts Ω s).map (s, ·)
    | none =>
      let readyAbs? := Ω.abs.findSome? fun A =>
        if A.canEndNow then
          let step := if Ω.abs.all (fun C => !C.parents.contains A.id) then
            ReorgStep.endAbsFlat A.id else ReorgStep.endAbsDag A.id
          (applyReorgStep? krate opaqueAdts Ω step).map (step, ·)
        else none
      match readyAbs? with
      | some r => some r
      | none =>
        -- Check `synthPreReorgForLoan?` one step? Use `endMutLoan` / `endShrLoan` on non-ret dead borrows.
        let deadAnonMut? := Ω.anons.toList.findSome? fun (u, v) =>
          (mutBorrowsInVal v).findSome? fun ℓ =>
            let h_bor := SymHole.anonHole u .hole
            match h_bor.read? Ω with
            | some (.borrowMut ℓ' v_in) =>
              if ℓ' == ℓ && v_in.canEndMutBor then
                (Ω.abs.findSome? fun A =>
                  (A.entries.zipIdx).findSome? fun (e, idx) =>
                    match e with
                    | .loanMut ℓ₂ _ =>
                      if ℓ₂ == ℓ then
                        let step := ReorgStep.endMutLoan (.absHole A.id idx .hole) h_bor
                        (applyReorgStep? krate opaqueAdts Ω step).map (step, ·)
                      else none
                    | _ => none)
              else none
            | _ => none
        deadAnonMut?

private def dagPrep_reorgLoop? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (initRes : InitSymResult) :
    Nat → SymState → List ReorgStep → SymState × List ReorgStep
  | 0, Ω, tr => (Ω, tr.reverse)
  | fuel + 1, Ω, tr =>
    match dagPrep_pickSplitPendingStep? krate opaqueAdts initRes Ω with
    | some step =>
      match applyReorgStep? krate opaqueAdts Ω step with
      | some Ω' => dagPrep_reorgLoop? krate opaqueAdts initRes fuel Ω' (step :: tr)
      | none => (Ω, tr.reverse)
    | none =>
      match dagPrep_pickAnyEndMutOrShrStep? krate opaqueAdts Ω with
      | some (step, Ω') => dagPrep_reorgLoop? krate opaqueAdts initRes fuel Ω' (step :: tr)
      | none =>
        -- Fallback to safe single-step `endMutLoan`/`endShrLoan` on non-ret locals via `synthPreReorgForLoan?`
        -- only for loans NOT returned/borrowed in `local 0` and NOT borrowed by `pipeAbsIds`.
        let retValLoansAndBors : List LLBC.Loan := match Ω.getLocal? 0 with
          | some (.live v₀) => loansInVal v₀ ++ borrowsInVal v₀
          | _ => []
        let pipeBors : List LLBC.Loan := (dagPrep_pipeIds initRes).flatMap fun pid =>
          match Ω.findAbs? pid with
          | some A_p => borrowsInAbs A_p
          | none => []
        let prot := retValLoansAndBors ++ pipeBors
        let dagIds := dagPrep_allDagIds initRes
        let stepSafeForRet (s : ReorgStep) : Bool :=
          match s with
          | .endMutLoan _ (.localHole 0 _) | .endShrBorHole (.localHole 0 _)
          | .endShrLoan (.symHole (.localHole 0 _)) => false
          | .endAbsFlat aid | .endAbsDag aid => !dagIds.contains aid
          | _ => true
        let nonRetOnlyLoans : List LLBC.Loan :=
          (Ω.locals.toList.flatMap fun (x, s) =>
            if x == 0 then []
            else match s with | .dead _ => [] | .live v => mutLoansInVal v ++ shrLoansInVal v) ++
          (Ω.anons.toList.flatMap fun (_, v) => mutLoansInVal v ++ shrLoansInVal v)
        let cand? := (nonRetOnlyLoans.filter (!prot.contains ·)).findSome? fun ℓ =>
          match synthPreReorgForLoan? krate opaqueAdts Ω ℓ 16 with
          | some (_, stp :: restStps) =>
            if (stp :: restStps).all stepSafeForRet then
              (applyReorgStep? krate opaqueAdts Ω stp).map (stp, ·)
            else none
          | _ => none
        match cand? with
        | some (step, Ω') => dagPrep_reorgLoop? krate opaqueAdts initRes fuel Ω' (step :: tr)
        | none => (Ω, tr.reverse)

/-- Find the unique immediate-short path `[r_from, ..., r_to]` along `outlivesChildrenFor`
    using `immediateActiveShorts` (falling back to BFS shortest path if needed). -/
private def dagPrep_outlivesPathAux? (outlChildren : RegionVar → List RegionVar)
    (reachesSink : RegionVar → Bool) (reachFuel : Nat) (r_to : RegionVar) :
    Nat → RegionVar → List RegionVar → Option (List RegionVar)
  | 0, _, _ => none
  | fuel + 1, r_cur, visited =>
    if r_cur == r_to then some [r_cur]
    else if visited.contains r_cur then none
    else
      let visited' := r_cur :: visited
      let imms := immediateActiveShorts outlChildren reachesSink reachFuel r_cur
      let cands :=
        let immReach := imms.filter (fun r => outlReachableAux outlChildren r_to reachFuel r)
        if !immReach.isEmpty then immReach
        else (outlChildren r_cur).filter (fun r => outlReachableAux outlChildren r_to reachFuel r)
      cands.findSome? fun r_next =>
        (dagPrep_outlivesPathAux? outlChildren reachesSink reachFuel r_to fuel r_next visited').map
          (r_cur :: ·)

private def dagPrep_outlivesHopPath? (info : InferredSigSlots) (r_from r_to : RegionVar) :
    Option (List RegionVar) :=
  let regs := info.sig.activeRegions
  let fuel := regs.length + 1
  let outlChildren := outlivesChildrenFor info.sig
  let hasLocalMutSink (r : RegionVar) : Bool :=
    !(info.sig.output.flatDirectMutSlotsAt r).isEmpty ||
    !(info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt r)).isEmpty
  let reachesSink (r : RegionVar) : Bool :=
    regs.any fun r' => hasLocalMutSink r' && outlReachableAux outlChildren r' fuel r
  dagPrep_outlivesPathAux? outlChildren reachesSink fuel r_to fuel r_from []

private def dagPrep_findLoanMainRegion? (initRes : InitSymResult) (Ω : SymState)
    (ℓ : LLBC.Loan) : Option (RegionVar × AbsId) :=
  initRes.mainAbsIds.findSome? fun (ρ, aid) =>
    match Ω.findAbs? aid with
    | some A => if A.containsLoanMut ℓ then some (ρ, aid) else none
    | none => none

private def dagPrep_findBorrowRegion? (initRes : InitSymResult) (Ω : SymState)
    (ℓ : LLBC.Loan) : Option RegionVar :=
  (initRes.pipeAbsIds.findSome? fun (ρ, pid) =>
    match Ω.findAbs? pid with
    | some A_p => if A_p.containsBorrowMut ℓ then some ρ else none
    | none => none).orElse fun _ =>
      initRes.mainAbsIds.findSome? fun (ρ, mid) =>
        match Ω.findAbs? mid with
        | some A_m => if A_m.containsBorrowMut ℓ then some ρ else none
        | none => none

private def dagPrep_mergeStep? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (Ω : SymState) (aid₁ aid₂ newAid : AbsId) : Option (StateRelStep × SymState) :=
  if aid₁ == aid₂ then none
  else match Ω.findAbs? aid₁, Ω.findAbs? aid₂ with
  | some A₁, some A₂ =>
    let step? : Option StateRelStep :=
      if A₁.parents.contains aid₂ then
        let Ω_noDirect := Ω.updateAbsParents aid₁ (A₁.parents.filter (· != aid₂))
        if Ω_noDirect.parentsReachable aid₁ aid₂ then none
        else some (.mergeParentChild aid₁ aid₂ newAid)
      else if A₂.parents.contains aid₁ then
        let Ω_noDirect := Ω.updateAbsParents aid₂ (A₂.parents.filter (· != aid₁))
        if Ω_noDirect.parentsReachable aid₂ aid₁ then none
        else some (.mergeParentChild aid₂ aid₁ newAid)
      else some (.mergeAbs aid₁ aid₂ newAid)
    step?.bind fun stp => (applyStateRelStep? krate opaqueAdts Ω stp).map (stp, ·)
  | _, _ => none

private def dagPrep_relayHoleAlongPath? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (initRes : InitSymResult) (h_bor : SymHole) (τ_inner : SymTy) (path : List RegionVar)
    (includeFinalTarget : Bool)
    (Ω : SymState) (tr : List StateRelStep) (sup : FreshSupply) :
    Option (SymState × List StateRelStep × FreshSupply) :=
  let rec go (curΩ : SymState) (curTr : List StateRelStep) (curSup : FreshSupply) :
      List RegionVar → Option (SymState × List StateRelStep × FreshSupply)
    | [] => some (curΩ, curTr, curSup)
    | [r_last] =>
      if !includeFinalTarget then some (curΩ, curTr, curSup)
      else
        match dagPrep_mainIdOfRegion? initRes r_last with
        | none => none
        | some id_last =>
          let (ℓ_fin, sup1) := curSup.allocLoan
          let (aid_tmp, sup2) := sup1.allocAbs
          let stepReb := StateRelStep.reborrowMutBorAbs h_bor ℓ_fin aid_tmp [] (some τ_inner)
          match applyStateRelStep? krate opaqueAdts curΩ stepReb with
          | none => none
          | some Ω₁ =>
            match dagPrep_mergeStep? krate opaqueAdts Ω₁ id_last aid_tmp id_last with
            | none => none
            | some (stepMerge, Ω₂) =>
              some (Ω₂, curTr ++ [stepReb, stepMerge], sup2.syncWithStates Ω₂ Ω₂)
    | r_cur :: r_next :: rest =>
      match dagPrep_mainIdOfRegion? initRes r_cur with
      | none => none
      | some id_cur =>
        let (ℓ_hop, sup1) := curSup.allocLoan
        let (aid_tmp, sup2) := sup1.allocAbs
        let stepReb := StateRelStep.reborrowMutBorAbs h_bor ℓ_hop aid_tmp [] (some τ_inner)
        match applyStateRelStep? krate opaqueAdts curΩ stepReb with
        | none => none
        | some Ω₁ =>
          match dagPrep_mergeStep? krate opaqueAdts Ω₁ id_cur aid_tmp id_cur with
          | none => none
          | some (stepMerge, Ω₂) =>
            go Ω₂ (curTr ++ [stepReb, stepMerge]) (sup2.syncWithStates Ω₂ Ω₂) (r_next :: rest)
  go Ω tr (sup.syncWithStates Ω Ω) path

private def dagPrep_sinkChainAux (outlChildren : RegionVar → List RegionVar)
    (reachesSink : RegionVar → Bool) (reachFuel : Nat) :
    Nat → RegionVar → List RegionVar
  | 0, r => [r]
  | fuel + 1, r =>
    match immediateActiveShorts outlChildren reachesSink reachFuel r with
    | [r_next] => r :: dagPrep_sinkChainAux outlChildren reachesSink reachFuel fuel r_next
    | _ => [r]

private def dagPrep_sinkChainFrom? (info : InferredSigSlots) (r_from : RegionVar) :
    Option (List RegionVar) :=
  if info.sig.outlives.isEmpty then none
  else
    let regs := info.sig.activeRegions
    let fuel := regs.length + 1
    let outlChildren := outlivesChildrenFor info.sig
    let hasLocalMutSink (r : RegionVar) : Bool :=
      !(info.sig.output.flatDirectMutSlotsAt r).isEmpty ||
      !(info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt r)).isEmpty
    let reachesSink (r : RegionVar) : Bool :=
      regs.any fun r' => hasLocalMutSink r' && outlReachableAux outlChildren r' fuel r
    let chain := dagPrep_sinkChainAux outlChildren reachesSink fuel fuel r_from
    if chain.length ≥ 2 then some chain else none

private def dagPrep_collectNonRetBorHoles (fuel : Nat) (h : SymHole) (v : SymVal) : List SymHole :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    let rec goList (mkCtx : List SymVal → List SymVal → SymValCtx) (pre : List SymVal) :
        List SymVal → List SymHole
      | [] => []
      | f :: rest =>
        dagPrep_collectNonRetBorHoles fuel' (h.comp (mkCtx pre rest)) f ++
        goList mkCtx (pre ++ [f]) rest
    match v with
    | .borrowMut _ _ => [h]
    | .box inner => dagPrep_collectNonRetBorHoles fuel' (h.comp (.box .hole)) inner
    | .tuple fs => goList (fun pre rest => .tuple pre .hole rest) [] fs
    | .variant tid vid disc fs => goList (fun pre rest => .variant tid vid disc pre .hole rest) [] fs
    | .array elemTy fs => goList (fun pre rest => .array elemTy pre .hole rest) [] fs
    | _ => []

private def dagPrep_relaySingleBorHoleBeforeAbs (krate : Crate) (opaqueAdts : List TypeDeclId)
    (initRes : InitSymResult) (h_bor : SymHole)
    (Ω : SymState) (tr : List StateRelStep) (sup : FreshSupply) :
    SymState × List StateRelStep × FreshSupply :=
  match h_bor.read? Ω with
  | some (.borrowMut ℓ_src (.loanMut ℓ_dst ty_in)) =>
    match dagPrep_findLoanMainRegion? initRes Ω ℓ_src, dagPrep_findBorrowRegion? initRes Ω ℓ_dst with
    | some (r_src, _), some r_dst =>
      if r_src == r_dst then (Ω, tr, sup)
      else match dagPrep_outlivesHopPath? initRes.info r_src r_dst with
        | some path =>
          match dagPrep_relayHoleAlongPath? krate opaqueAdts initRes h_bor ty_in path false Ω tr sup with
          | some res => res
          | none => (Ω, tr, sup)
        | none => (Ω, tr, sup)
    | _, _ => (Ω, tr, sup)
  | some (.borrowMut ℓ_src v_in) =>
    if v_in.hasLoans then (Ω, tr, sup)
    else
      match dagPrep_findLoanMainRegion? initRes Ω ℓ_src,
            (inferValSymTy? krate opaqueAdts Ω v_in none).orElse (fun _ => v_in.ty?) with
      | some (r_src, _), some ty_in =>
        match dagPrep_sinkChainFrom? initRes.info r_src with
        | some path =>
          match dagPrep_relayHoleAlongPath? krate opaqueAdts initRes h_bor ty_in path true Ω tr sup with
          | some res => res
          | none => (Ω, tr, sup)
        | none => (Ω, tr, sup)
      | _, _ => (Ω, tr, sup)
  | _ => (Ω, tr, sup)

private def dagPrep_relayInnerHoleBeforeAbs? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (initRes : InitSymResult) (h_root : SymHole)
    (Ω : SymState) (tr : List StateRelStep) (sup : FreshSupply) :
    SymState × List StateRelStep × FreshSupply :=
  match h_root.read? Ω with
  | some v =>
    (dagPrep_collectNonRetBorHoles 16 h_root v).foldl
      (fun (cΩ, cTr, cSup) h_bor =>
        dagPrep_relaySingleBorHoleBeforeAbs krate opaqueAdts initRes h_bor cΩ cTr cSup)
      (Ω, tr, sup)
  | none => (Ω, tr, sup)

private def dagPrep_inferLocalTy? (initRes : InitSymResult) (_Ω : SymState) (x : LocalId) (_v : SymVal) :
    Option SymTy :=
  if x == 0 then some initRes.info.sig.output
  else if x ≤ initRes.info.sig.inputs.length then
    initRes.info.sig.inputs[x - 1]?
  else none

/-- **(a) `Ω.anons` Harvest & Non-Return Local Evacuation**:
    Pre-relays any multi-hop `.borrowMut ℓ_src (.loanMut ℓ_dst _)` in non-ret locals/anons,
    erases borrow/loan-free anons (`.eraseAllAnons` / `.eraseAnon`), harvests active anons into
    `canEnd = true` abstractions (`.anonToAbs`), and evacuates non-ret locals (`.weakenToBot` / `.borToAbs`). -/
private def dagPrep_harvestAnonsAndLocals? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (initRes : InitSymResult) (Ω : SymState) (tr : List StateRelStep) (sup : FreshSupply)
    (localTyHint? : LocalId → Option SymTy := fun _ => none) :
    Option (SymState × List StateRelStep × FreshSupply) := do
  -- 1. Pre-relay multi-hop borrow-loan chains in `anons` and non-return locals (`x > 0`).
  let (Ω₀, tr₀, sup0) :=
    (Ω.anons.toList.map Prod.fst).foldl (fun (cΩ, cTr, cSup) u =>
      dagPrep_relayInnerHoleBeforeAbs? krate opaqueAdts initRes (.anonHole u .hole) cΩ cTr cSup)
      (Ω, tr, sup.syncWithStates Ω Ω)
  let (Ω₁, tr₁, sup1) :=
    (Ω₀.locals.toList.filterMap fun (x, s) =>
      if x == 0 then none else match s with | .live _ => some x | .dead _ => none).foldl
      (fun (cΩ, cTr, cSup) x =>
        dagPrep_relayInnerHoleBeforeAbs? krate opaqueAdts initRes (.localHole x .hole) cΩ cTr cSup)
      (Ω₀, tr₀, sup0)
  -- 2. Erase borrow/loan-free anons via `.eraseAllAnons`.
  let (Ω₂, tr₂) ←
    if Ω₁.anons.toList.any (fun (_, v) => v.hasNoLoansOrBorrows) then
      applyStepsAcc? krate opaqueAdts Ω₁ tr₁ [.eraseAllAnons]
    else some (Ω₁, tr₁)
  -- 3. Harvest remaining `Ω.anons` via `.anonToAbs u aidBase []`.
  let (Ω₃, tr₃, sup3) ← Ω₂.anons.toList.foldlM (fun (cur, trace, s) (u, v) => do
    if v.hasNoLoansOrBorrows then
      let (cur', trace') ← applyStepsAcc? krate opaqueAdts cur trace [.eraseAnon u]
      pure (cur', trace', s.syncWithStates cur' cur')
    else if !v.hasResBorrow then
      let aidBase := s.nextAbs
      let (As, nextAid) ← toAbs? krate opaqueAdts aidBase [] v none
      if As.all (fun A => !cur.hasAbsId A.id) then
        let (cur', trace') ← applyStepsAcc? krate opaqueAdts cur trace [.anonToAbs u aidBase []]
        if absListLoanCompat cur' As then
          let s' := { s with nextAbs := max s.nextAbs nextAid }
          pure (cur', trace', s'.syncWithStates cur' cur')
        else none
      else none
    else none) (Ω₂, tr₂, sup1.syncWithStates Ω₂ Ω₂)
  -- 4. Evacuate non-return live locals `x > 0` via `.weakenToBot` or `.borToAbs`.
  Ω₃.locals.toList.foldlM (fun (cur, trace, s) (x, slot) => do
    if x == 0 then pure (cur, trace, s)
    else match slot with
    | .dead _ => pure (cur, trace, s)
    | .live (.bot _) => pure (cur, trace, s)
    | .live v =>
      let hint? := match dagPrep_inferLocalTy? initRes cur x v, localTyHint? x with
        | some t₁, some t₂ => (mergeSymTy? krate opaqueAdts 32 t₁ t₂).orElse (fun _ => some t₁)
        | some t₁, none => some t₁
        | none, h₂ => h₂
      let ty ← (inferValSymTy? krate opaqueAdts cur v hint?).orElse
        (fun _ => hint?.orElse (fun _ => v.ty?))
      if v.hasNoLoansOrBorrows then
        let (cur', trace') ← applyStepsAcc? krate opaqueAdts cur trace [.weakenToBot (.localHole x .hole) ty]
        pure (cur', trace', s.syncWithStates cur' cur')
      else if !v.hasOuterLoan && !v.hasResBorrow then
        let aidBase := s.nextAbs
        let (As, nextAid) ← toAbs? krate opaqueAdts aidBase [] v (some ty)
        if As.all (fun A => !cur.hasAbsId A.id) then
          let (cur', trace') ← applyStepsAcc? krate opaqueAdts cur trace [.borToAbs (.localHole x .hole) aidBase [] ty]
          let s' := { s with nextAbs := max s.nextAbs nextAid }
          pure (cur', trace', s'.syncWithStates cur' cur')
        else none
      else none) (Ω₃, tr₃, sup3)

private def dagPrep_absHaveCancellingPair (A₁ A₂ : RegionAbs) : Bool :=
  A₁.entries.any fun e₁ =>
    A₂.entries.any fun e₂ =>
      match e₁, e₂ with
      | .loanMut ℓ _, .borrowMut ℓ' _ | .borrowMut ℓ' _, .loanMut ℓ _ => ℓ == ℓ'
      | .projLoans σ τ₁ R₁, .projBorrows σ' τ₂ R₂
      | .projBorrows σ' τ₂ R₂, .projLoans σ τ₁ R₁ => σ == σ' && projMaskMatch τ₁ R₁ τ₂ R₂
      | .loanShr ℓ _, .borrowShr ℓ' _ | .borrowShr ℓ' _, .loanShr ℓ _ => ℓ == ℓ'
      | _, _ => false

/-- **(c) `pipeIdsDag`-Protected `canEnd = true` Merging & Cleanup**:
    Merges `canEnd = true` abstractions into matching `mainAbsIds` (or each other), NEVER
    merging two `dagIds` and NEVER merging into `initRes.pipeAbsIds` (`pipeIdsDag` sinks!). -/
private def dagPrep_mergeCanEndLoop? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (initRes : InitSymResult) :
    Nat → SymState → List StateRelStep → SymState × List StateRelStep
  | 0, Ω, tr => (Ω, tr)
  | fuel + 1, Ω, tr =>
    let dagIds := dagPrep_allDagIds initRes
    let mainIds := dagPrep_mainIds initRes
    let nonDagAbs := Ω.abs.filter (fun A => !dagIds.contains A.id)
    if nonDagAbs.isEmpty then (Ω, tr)
    else
      -- 1. Clear empty `canEnd = true` abstractions.
      let clear? := nonDagAbs.findSome? fun A =>
        if A.entries.isEmpty && A.parents.isEmpty && A.canEnd &&
           Ω.abs.all (fun C => !C.parents.contains A.id) then
          (applyStateRelStep? krate opaqueAdts Ω (.clearAbs A.id)).map (.clearAbs A.id, ·)
        else none
      match clear? with
      | some (stp, Ω') => dagPrep_mergeCanEndLoop? krate opaqueAdts initRes fuel Ω' (tr ++ [stp])
      | none =>
        -- 2. Merge two non-DAG `canEnd = true` abstractions with cancelling entries.
        let pairTmp? := nonDagAbs.findSome? fun A₁ =>
          nonDagAbs.findSome? fun A₂ =>
            if A₁.id != A₂.id && dagPrep_absHaveCancellingPair A₁ A₂ then
              dagPrep_mergeStep? krate opaqueAdts Ω A₁.id A₂.id A₁.id
            else none
        match pairTmp? with
        | some (stp, Ω') => dagPrep_mergeCanEndLoop? krate opaqueAdts initRes fuel Ω' (tr ++ [stp])
        | none =>
          -- 3. Merge a non-DAG `canEnd = true` abstraction into a `main_ρ` (NEVER `pipe_ρ`!)
          --    when they share a cancelling loan/borrow/proj pair.
          let intoMain? := mainIds.findSome? fun mid =>
            match Ω.findAbs? mid with
            | none => none
            | some A_m =>
              nonDagAbs.findSome? fun A_tmp =>
                if dagPrep_absHaveCancellingPair A_m A_tmp then
                  dagPrep_mergeStep? krate opaqueAdts Ω A_m.id A_tmp.id A_m.id
                else none
          match intoMain? with
          | some (stp, Ω') => dagPrep_mergeCanEndLoop? krate opaqueAdts initRes fuel Ω' (tr ++ [stp])
          | none =>
            -- 4. Route any remaining `canEnd = true` `.loanShr` into the `main_ρ` whose return
            --    type references that shared loan (checked against `initRes.info.sig.output`).
            let retShrRoute? := match Ω.getLocal? 0 with
              | some (.live v_ret) =>
                initRes.mainAbsIds.findSome? fun (ρ, mid) =>
                  let hasRetShr := (shrBorrowsInVal v_ret).any fun ℓ =>
                    nonDagAbs.any (·.containsLoanShr ℓ) &&
                    (initRes.info.sig.output.containsRegion ρ)
                  if hasRetShr then
                    nonDagAbs.findSome? fun A_tmp =>
                      if (shrLoansInAbs A_tmp).any (fun ℓ => (shrBorrowsInVal v_ret).contains ℓ) then
                        dagPrep_mergeStep? krate opaqueAdts Ω mid A_tmp.id mid
                      else none
                  else none
              | _ => none
            match retShrRoute? with
            | some (stp, Ω') => dagPrep_mergeCanEndLoop? krate opaqueAdts initRes fuel Ω' (tr ++ [stp])
            | none =>
              -- 5. Merge an empty `canEnd = true` `call_pipe_ρ` as `A₁` into `initRes`'s `pipe_ρ` as `A₂`.
              let intoPipe? := initRes.pipeAbsIds.findSome? fun (_, pid) =>
                match Ω.findAbs? pid with
                | none => none
                | some A_p =>
                  nonDagAbs.findSome? fun A_tmp =>
                    if A_tmp.entries.isEmpty && A_tmp.canEnd && A_tmp.regions == A_p.regions then
                      dagPrep_mergeStep? krate opaqueAdts Ω A_tmp.id pid pid
                    else none
              match intoPipe? with
              | some (stp, Ω') => dagPrep_mergeCanEndLoop? krate opaqueAdts initRes fuel Ω' (tr ++ [stp])
              | none => (Ω, tr)

/-- Collect `(C_ret, ℓ, τ_inner, r_ret)` for every `.borrowMut ℓ v_in` inside `v_ret`
    whose target region in `τ_ret` is `r_ret`, where `ℓ` currently resides in a `main_{r_cur}`
    with `r_cur ≠ r_ret`. -/
private def dagPrep_collectReturnMutRelaysAux (fuel : Nat) (C : SymValCtx) (τ : SymTy) (v : SymVal) :
    List (SymValCtx × LLBC.Loan × SymTy × RegionVar) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match τ, v with
    | .pattern base _, _ => dagPrep_collectReturnMutRelaysAux fuel' C base v
    | .box innerTy, .box v_in =>
      dagPrep_collectReturnMutRelaysAux fuel' (C.comp (.box .hole)) innerTy v_in
    | .ref r_ret innerTy .Mut, .borrowMut ℓ v_in =>
      [(C, ℓ, innerTy, r_ret)] ++
      dagPrep_collectReturnMutRelaysAux fuel' (C.comp (.borrowMut ℓ .hole)) innerTy v_in
    | .tuple τs, .tuple vs =>
      let rec go (pre : List SymVal) : List SymTy → List SymVal →
          List (SymValCtx × LLBC.Loan × SymTy × RegionVar)
        | t :: ts, x :: xs =>
          dagPrep_collectReturnMutRelaysAux fuel' (C.comp (.tuple pre .hole xs)) t x ++
          go (pre ++ [x]) ts xs
        | _, _ => []
      go [] τs vs
    | _, _ => []

/-- **(b) Typed Multi-Hop Relay Reborrowing on Return Borrows**:
    For every returned `&'r_ret mut τ_inner` at `.localHole 0 C_ret` whose loan `ℓ_cur` currently
    lives in `main_{r_cur}` (`r_cur ≠ r_ret`), synthesizes certified `.reborrowMutBorAbs` +
    `.mergeAbs`/`.mergeParentChild` relay steps along `dagPrep_outlivesHopPath? r_cur r_ret`! -/
private def dagPrep_relayReturnBorrows? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (initRes : InitSymResult) (Ω : SymState) (tr : List StateRelStep) (sup : FreshSupply) :
    SymState × List StateRelStep × FreshSupply :=
  let rec go (fuel : Nat) (curΩ : SymState) (curTr : List StateRelStep) (curSup : FreshSupply) :
      SymState × List StateRelStep × FreshSupply :=
    match fuel with
    | 0 => (curΩ, curTr, curSup)
    | fuel' + 1 =>
      match curΩ.getLocal? 0 with
      | some (.live v_ret) =>
        let cands := dagPrep_collectReturnMutRelaysAux 32 .hole initRes.info.sig.output v_ret
        let step? := cands.findSome? fun (C_ret, ℓ_cur, τ_inner, r_ret) =>
          match dagPrep_findLoanMainRegion? initRes curΩ ℓ_cur with
          | some (r_cur, _) =>
            if r_cur == r_ret then none
            else match dagPrep_outlivesHopPath? initRes.info r_cur r_ret with
              | some path =>
                dagPrep_relayHoleAlongPath? krate opaqueAdts initRes (.localHole 0 C_ret)
                  τ_inner path true curΩ curTr curSup
              | none => none
          | none => none
        match step? with
        | some (Ω', tr', sup') => go fuel' Ω' tr' sup'
        | none => (curΩ, curTr, curSup)
      | _ => (curΩ, curTr, curSup)
  go 16 Ω tr (sup.syncWithStates Ω Ω)

private def dagPrep_removeFirst {α : Type} [BEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if x == y then ys else y :: dagPrep_removeFirst x ys

private def dagPrep_diffMultiset {α : Type} [BEq α] (xs pref : List α) : List α :=
  pref.foldl (fun acc p => dagPrep_removeFirst p acc) xs

private def dagPrep_matchLinksToSlotTys (ρ : RegionVar) (links : List InternalLink)
    (wantTys : List SymTy) : Option (List InternalLink) :=
  let rec go (rem : List InternalLink) : List SymTy → Option (List InternalLink)
    | [] => if rem.isEmpty then some [] else none
    | w :: ws =>
      let mut? := rem.find? fun
        | .mutLoan _ τ => τ.eraseSlotTy == w
        | _ => false
      let pick? := mut?.orElse fun _ =>
        rem.find? fun lk => lk.slotTy ρ == some w
      match pick? with
      | none => none
      | some lk =>
        (go (dagPrep_removeFirst lk rem) ws).map (lk :: ·)
  go links wantTys

private def dagPrep_extractSharedLinks (rs : RegionVar) (esLong esShort : List AbsProjEntry) :
    List InternalLink :=
  esLong.filterMap fun
    | .loanMut ℓ τ =>
      if esShort.any (· == .borrowMut ℓ (.ignored τ)) then some (.mutLoan ℓ τ) else none
    | .projLoans σ τ regs =>
      if regs == [rs] && esShort.any (· == .projBorrows σ τ [rs]) then some (.symProj σ τ) else none
    | _ => none

/-- **(d) Final `mutBeforeSymProjDag` `.absPerm` & `Ω.abs` Order Canonicalization**:
    Computes exact `finalPipeEntries` and `finalMainEntries` matching `checkFinalSymDag?`,
    applies `.absPerm` per abstraction, and reorders `Ω.abs` via `.pushEmptyAbs` + `.mergeAbs`. -/
private def dagPrep_canonicalizeDagAbs? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (initRes : InitSymResult) (Ω : SymState) (tr : List StateRelStep) (sup : FreshSupply) :
    Option (SymState × List StateRelStep) := do
  let v_ret ← match Ω.getLocal? 0 with | some (.live v) => some v | _ => none
  let (A_out_ret, P_out_ret, _) ←
    matchRetProjDag? krate opaqueAdts Ω initRes.mainAbsIds initRes.info.sig.output v_ret
  let info := initRes.info
  let regs := info.sig.activeRegions
  let ni := info.sig.nestedInnerRegions
  let outlChildren := outlivesChildrenFor info.sig
  -- 1. Recover `pipeLinks` for each `ρ ∈ ni`.
  let pipeLinksPairs ← ni.mapM fun ρ => do
    let id_p ← dagPrep_pipeIdOfRegion? initRes ρ
    let A_p ← Ω.findAbs? id_p
    let remEs := dagPrep_diffMultiset A_p.entries (P_out_ret ρ ++ initRes.extEntriesPipe ρ)
    let rawLinks ← remEs.mapM (InternalLink.ofPipeEntry? ρ)
    let ordered ← dagPrep_matchLinksToSlotTys ρ rawLinks (info.remSlotTysFor ρ)
    if !InternalLink.mutBeforeSymProjDag ordered then none
    pure (ρ, ordered)
  let pipeLinksFn : RegionVar → List InternalLink := fun ρ =>
    ((pipeLinksPairs.find? (fun p => p.1 == ρ)).map Prod.snd).getD []
  -- 2. Recover `outlLinks` for each `(rs, rl)` edge.
  let outlPairs ← regs.flatMap (fun rl => (outlChildren rl).map (rl, ·)) |>.mapM fun (rl, rs) => do
    let id_l ← dagPrep_mainIdOfRegion? initRes rl
    let id_s ← dagPrep_mainIdOfRegion? initRes rs
    let A_l ← Ω.findAbs? id_l
    let A_s ← Ω.findAbs? id_s
    let remL := dagPrep_diffMultiset A_l.entries
      (A_out_ret rl ++ initRes.extEntries rl ++ (pipeLinksFn rl).flatMap (InternalLink.mainEntries rl))
    let remS := dagPrep_diffMultiset A_s.entries
      (A_out_ret rs ++ initRes.extEntries rs ++ (pipeLinksFn rs).flatMap (InternalLink.mainEntries rs))
    let shared := dagPrep_extractSharedLinks rs remL remS
    let ordered ← dagPrep_matchLinksToSlotTys rs shared (info.remEdgeSlotTysFor rs rl)
    if !InternalLink.mutBeforeSymProjDag ordered then none
    pure ((rs, rl), ordered)
  let outlLinksFn : RegionVar × RegionVar → List InternalLink := fun (rs, rl) =>
    ((outlPairs.find? (fun p => p.1 == (rs, rl))).map Prod.snd).getD []
  -- 3. Permute every `pipe_ρ` and `main_ρ` to exact `finalPipeEntries` / `finalMainEntries`.
  let pipeEntriesFn := finalPipeEntries initRes P_out_ret pipeLinksFn
  let mainEntriesFn := finalMainEntries initRes A_out_ret pipeLinksFn outlLinksFn
  let targetAbs := buildDagAbsList info initRes.mainAbsIds initRes.pipeAbsIds pipeEntriesFn mainEntriesFn false
  let (Ω_perm, tr_perm) ← targetAbs.foldlM (fun (cur, trace) A_tgt => do
    let A_cur ← cur.findAbs? A_tgt.id
    if A_cur.entries == A_tgt.entries then pure (cur, trace)
    else if decide (A_cur.entries.Perm A_tgt.entries) then
      applyStepsAcc? krate opaqueAdts cur trace [.absPerm A_tgt.id A_tgt.entries]
    else none) (Ω, tr)
  -- 4. Restore exact `Ω.abs` ordering via `[.pushEmptyAbs tmpId A.regions, .mergeAbs A.id tmpId A.id]`.
  if Ω_perm.abs == targetAbs then
    pure (Ω_perm, tr_perm)
  else
    let (Ω_ord, tr_ord, _) ← targetAbs.foldlM (fun (cur, trace, s) A_tgt => do
      let (tmpId, s') := s.allocAbs
      let (cur', trace') ← applyStepsAcc? krate opaqueAdts cur trace
        [.pushEmptyAbs tmpId A_tgt.regions, .mergeAbs A_tgt.id tmpId A_tgt.id]
      pure (cur', trace', s'.syncWithStates cur' cur')) (Ω_perm, tr_perm, sup.syncWithStates Ω_perm Ω_perm)
    pure (Ω_ord, tr_ord)

/-- **`[AU-1]` Top-Level DAG Outlives Return Preparation (`prepFinalSymDag?`)**:
    Combines pre-return `Reorg` teardown + `pipeIdsDag` splitting, `Ω.anons` harvest,
    `pipeIdsDag`-protected `canEnd = true` merging, multi-hop DAG relay reborrowing, `.clearAbs`,
    `.absPerm` (`mutBeforeSymProjDag`), and `Ω.abs` ordering, then replays both traces through
    `runReorgTrace?` and `runStateRelTrace?` and certifies via `checkFinalSymDag?`. -/
def prepFinalSymDag? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (initRes : InitSymResult) (Ω : SymState) (fuel : Nat := 64)
    (localTyHint? : LocalId → Option SymTy := fun _ => none) : Option FinalSymPrepResult :=
  let (_, reorgTr) := dagPrep_reorgLoop? krate opaqueAdts initRes fuel Ω []
  match runReorgTrace? krate opaqueAdts Ω reorgTr with
  | none => none
  | some Ω_mid =>
    let sup0 : FreshSupply := FreshSupply.ofPair Ω_mid Ω_mid
    match dagPrep_harvestAnonsAndLocals? krate opaqueAdts initRes Ω_mid [] sup0 localTyHint? with
    | none => none
    | some (Ω₁, tr₁, sup1) =>
      let (Ω₂, tr₂) := dagPrep_mergeCanEndLoop? krate opaqueAdts initRes fuel Ω₁ tr₁
      let (Ω₃, tr₃, sup3) := dagPrep_relayReturnBorrows? krate opaqueAdts initRes Ω₂ tr₂ sup1
      let (Ω₄, tr₄) := dagPrep_mergeCanEndLoop? krate opaqueAdts initRes fuel Ω₃ tr₃
      match dagPrep_canonicalizeDagAbs? krate opaqueAdts initRes Ω₄ tr₄ sup3 with
      | none => none
      | some (_, stateRelTr) =>
        match runStateRelTrace? krate opaqueAdts Ω_mid stateRelTr with
        | none => none
        | some Ω_end =>
          match checkFinalSymDag? krate initRes Ω_end opaqueAdts with
          | none => none
          | some (Ω_fin, contract) =>
            some { reorgTrace := reorgTr, stateRelTrace := stateRelTr
                   midState := Ω_mid, endState := Ω_end
                   finalState := Ω_fin, contract := contract }

/-- Certified soundness theorem for `prepFinalSymDag?` (`Reorg`, `StateRel`, and `FinalSymDag`). -/
theorem prepFinalSymDag?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {initRes : InitSymResult} {Ω : SymState} {fuel : Nat}
    {localTyHint? : LocalId → Option SymTy} {res : FinalSymPrepResult}
    (h : prepFinalSymDag? krate opaqueAdts initRes Ω fuel localTyHint? = some res) :
    runReorgTrace? krate opaqueAdts Ω res.reorgTrace = some res.midState ∧
    runStateRelTrace? krate opaqueAdts res.midState res.stateRelTrace = some res.endState ∧
    Reorg krate opaqueAdts Ω res.midState ∧
    StateRel krate opaqueAdts res.midState res.endState ∧
    FinalSymDag krate initRes res.endState opaqueAdts res.finalState res.contract := by
  dsimp only [prepFinalSymDag?] at h
  split at h <;> try contradiction
  rename_i Ω_mid hreorg
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i stateRelTr hcan
  split at h <;> try contradiction
  rename_i Ω_end hrel
  split at h <;> try contradiction
  rename_i Ω_fin contract hfin
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨hreorg, hrel, runReorgTrace?_sound hreorg, runStateRelTrace?_sound hrel,
    checkFinalSymDag?_sound hfin⟩

end DagOutlivesPrep

/-! ## Section 2: Certified Symbolic Body & Function Borrow Checker (`checkBorrowChecksCharon?` & `checkBorrowChecksDropGlue?`) -/

section BodyAndFunctionChecker

open Aeneas.ITree
open Aeneas.Std
open _root_.ITree (Effect ITree)
open _root_.MiniRust.Iris (termE)

/-! ### 2A. Region-Erasure Carrier Bridge, `StaticLoansMono`, & `evalSymValFn?` -/

private theorem dagPrep_map_attach_eq {α β : Type _} (xs : List α) (f : α → β) :
    (xs.attach.map fun ⟨x, _⟩ => f x) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (f x :: ·) ih

private theorem dagPrep_map_attach_snd_eq {α β γ : Type _} (xs : List (α × β)) (f : β → γ) :
    (xs.attach.map fun ⟨⟨a, b⟩, _⟩ => (a, f b)) = xs.map fun (a, b) => (a, f b) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg ((p.1, f p.2) :: ·) ih

private theorem dagPrep_eraseSlot_substRegion_aux (f : RegionVar → RegionVar) :
    ∀ (n : Nat),
      (∀ (tr : SymTraitRef), sizeOf tr ≤ n → (tr.substRegion f).eraseSlotRegions = tr.eraseSlotRegions) ∧
      (∀ (t : SymTy), sizeOf t ≤ n → (t.substRegion f).eraseSlotTy = t.eraseSlotTy) := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro tr h; have : 0 < sizeOf tr := by cases tr <;> simp +arith
      omega
    · intro t h; have : 0 < sizeOf t := by cases t <;> simp +arith
      omega
  | succ n ih =>
    have ihTr := fun tr (h : sizeOf tr ≤ n) => ih.1 tr h
    have ihTy := fun t (h : sizeOf t ≤ n) => ih.2 t h
    constructor
    · intro tr hle
      cases tr with
      | clause _ | selfId => simp [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions]
      | parentClause b _ =>
        have hb : sizeOf b ≤ n := by simp only [SymTraitRef.parentClause.sizeOf_spec] at hle; omega
        simp [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions, ihTr b hb]
      | itemClause b _ _ =>
        have hb : sizeOf b ≤ n := by simp only [SymTraitRef.itemClause.sizeOf_spec] at hle; omega
        simp [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions, ihTr b hb]
      | traitImpl id rs ts cs trs =>
        simp only [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions,
          dagPrep_map_attach_eq, List.map_map, Function.comp_def]
        refine congr (congrArg (fun x => SymTraitRef.traitImpl id (rs.map fun _ => .erased) x cs) ?_) ?_
        · exact List.map_congr_left fun t ht => by
            have hsz := SymTraitRef.mem_traitImpl_types_sizeOf_lt (implId := id) (rs := rs) (cs := cs) (trs := trs) ht
            exact ihTy t (by omega)
        · exact List.map_congr_left fun r hr => by
            have hsz := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt (implId := id) (rs := rs) (ts := ts) (cs := cs) hr
            exact ihTr r (by omega)
      | builtinOrAuto tid assocTys =>
        simp only [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions,
          dagPrep_map_attach_snd_eq, List.map_map, Function.comp_def]
        congr 1
        exact List.map_congr_left fun ⟨a, t⟩ ht => by
          have hsz := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at hsz hle
          exact Prod.ext rfl (ihTy t (by omega))
    · intro t hle
      cases t with
      | scalar _ | typeVar _ | never => simp [SymTy.substRegion, SymTy.eraseSlotTy]
      | fnDef _ _ => simp [SymTy.substRegion, SymTy.eraseSlotTy]
      | array e _ =>
        have he : sizeOf e ≤ n := by simp only [SymTy.array.sizeOf_spec] at hle; omega
        simp [SymTy.substRegion, SymTy.eraseSlotTy, ihTy e he]
      | slice e =>
        have he : sizeOf e ≤ n := by simp only [SymTy.slice.sizeOf_spec] at hle; omega
        simp [SymTy.substRegion, SymTy.eraseSlotTy, ihTy e he]
      | box e =>
        have he : sizeOf e ≤ n := by simp only [SymTy.box.sizeOf_spec] at hle; omega
        simp [SymTy.substRegion, ihTy e he]
      | ref _ e _ =>
        have he : sizeOf e ≤ n := by simp only [SymTy.ref.sizeOf_spec] at hle; omega
        simp [SymTy.substRegion, ihTy e he]
      | rawPtr e _ =>
        have he : sizeOf e ≤ n := by simp only [SymTy.rawPtr.sizeOf_spec] at hle; omega
        simp [SymTy.substRegion, SymTy.eraseSlotTy, ihTy e he]
      | pattern e _ =>
        have he : sizeOf e ≤ n := by simp only [SymTy.pattern.sizeOf_spec] at hle; omega
        simp [SymTy.substRegion, SymTy.eraseSlotTy, ihTy e he]
      | tuple elems =>
        simp only [SymTy.substRegion, SymTy.eraseSlotTy,
          dagPrep_map_attach_eq, List.map_map, Function.comp_def]
        congr 1
        exact List.map_congr_left fun x hx => by
          have hsz := SymTy.mem_tuple_sizeOf_lt hx
          exact ihTy x (by omega)
      | fnPtr inputs output =>
        have hout : sizeOf output ≤ n := by simp only [SymTy.fnPtr.sizeOf_spec] at hle; omega
        simp only [SymTy.substRegion, SymTy.eraseSlotTy,
          dagPrep_map_attach_eq, List.map_map, Function.comp_def]
        exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun x hx => by
          have hsz := SymTy.mem_fnPtr_inputs_sizeOf_lt (output := output) hx
          exact ihTy x (by omega))) (ihTy output hout)
      | adt id rs ts cs trs =>
        simp only [SymTy.substRegion, SymTy.eraseSlotTy,
          dagPrep_map_attach_eq, List.map_map, Function.comp_def]
        refine congr (congrArg (fun x => SymTy.adt id (rs.map fun _ => .erased) x cs) ?_) ?_
        · exact List.map_congr_left fun x hx => by
            have hsz := SymTy.mem_adt_types_sizeOf_lt (id := id) (rs := rs) (cs := cs) (trs := trs) hx
            exact ihTy x (by omega)
        · exact List.map_congr_left fun x hx => by
            have hsz := SymTy.mem_adt_traitRefs_sizeOf_lt (id := id) (rs := rs) (ts := ts) (cs := cs) hx
            exact ihTr x (by omega)
      | traitType tr _ =>
        have htr : sizeOf tr ≤ n := by simp only [SymTy.traitType.sizeOf_spec] at hle; omega
        simp [SymTy.substRegion, SymTy.eraseSlotTy, ihTr tr htr]

theorem eqUpToErasedRegions_imp_eraseSlotTy_eq {t₁ t₂ : SymTy}
    (h : t₁.eqUpToErasedRegions t₂ = true) : t₁.eraseSlotTy = t₂.eraseSlotTy := by
  have heq : t₁.substRegion (fun _ => .erased) = t₂.substRegion (fun _ => .erased) :=
    beq_iff_eq.mp h
  have h1 := (dagPrep_eraseSlot_substRegion_aux (fun _ => .erased) (sizeOf t₁)).2 t₁ (Nat.le_refl _)
  have h2 := (dagPrep_eraseSlot_substRegion_aux (fun _ => .erased) (sizeOf t₂)).2 t₂ (Nat.le_refl _)
  rw [← h1, heq, h2]

/-- Monotonicity of `staticLoans` preserving `StaticGlobalSigValid`. -/
def StaticLoansMono (Ω₀ Ω₁ : SymState) : Prop :=
  ∀ ℓ ty, Ω₀.getStaticLoan? ℓ = some ty → Ω₁.getStaticLoan? ℓ = some ty

theorem StaticLoansMono.refl (Ω : SymState) : StaticLoansMono Ω Ω := fun _ _ h => h

theorem StaticLoansMono.trans {Ω₀ Ω₁ Ω₂ : SymState}
    (h₁ : StaticLoansMono Ω₀ Ω₁) (h₂ : StaticLoansMono Ω₁ Ω₂) : StaticLoansMono Ω₀ Ω₂ :=
  fun ℓ ty h => h₂ ℓ ty (h₁ ℓ ty h)

theorem StaticGlobalSigValid.mono {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω₀ Ω₁ : SymState} {sglob : StaticGlobalSig Eff krate fd ctx}
    (hvalid : StaticGlobalSigValid Ω₀ sglob) (hmono : StaticLoansMono Ω₀ Ω₁) :
    StaticGlobalSigValid Ω₁ sglob := by
  intro gid entry hg
  obtain ⟨hl, hb⟩ := hvalid gid entry hg
  exact ⟨hmono _ _ hl, hb⟩

theorem staticLoans_eq_imp_mono {Ω₀ Ω₁ : SymState} (h : Ω₁.staticLoans = Ω₀.staticLoans) :
    StaticLoansMono Ω₀ Ω₁ := by
  intro ℓ ty hl
  simpa [SymState.getStaticLoan?, h] using hl

/-- Decidable check ensuring `evalSymValFn?` agrees 1-to-1 (`↔`) with `EvalSymVal`
    under `StaticGlobalSigValid Ω sglob`. -/
def dagPrep_canEvalFn (krate : Crate) (opaqueAdts : List TypeDeclId) (Ω : SymState)
    (aliasFuel : Nat) : Nat → SymVal → SymTy → Bool
  | 0, _, _ => false
  | fuel' + 1, v, τ =>
    match v, τ with
    | .sym _ _, .pattern _ _ | .symB _ _, .pattern _ _ | .loanShr _ _, .pattern _ _ => false
    | _, .pattern base _ => dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel fuel' v base
    | .bool _, .scalar .Bool => true
    | .int (.Unsigned u) n, .scalar (.Integer (.Unsigned u')) =>
      u == u' && (UScalar.ofInt? 64 u' n).isSome
    | .int (.Signed i) n, .scalar (.Integer (.Signed i')) =>
      i == i' && (IScalar.ofInt? 64 i' n).isSome
    | .char _, .scalar .Char => true
    | .fnDef fp, .fnDef fp' _ => fp == fp'
    | .boxDerefPtr _ innerTy, .rawPtr innerTy' _ => innerTy.eqUpToRegions innerTy'
    | .sym _ (.slice elemTy'), .array elemTy _
    | .symB _ (.slice elemTy'), .array elemTy _ => elemTy'.eqUpToErasedRegions elemTy
    | .sym _ τ', _ | .symB _ τ', _ => τ'.eqUpToErasedRegions τ
    | .box inner, .box innerTy => dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel fuel' inner innerTy
    | .borrowMut _ inner, .ref _ innerTy .Mut =>
      dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel fuel' inner innerTy
    | .loanShr _ snap, _ => dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel fuel' snap τ
    | .borrowShr ℓ _, .ref _ τ_in .Shared =>
      (Ω.getStaticLoan? ℓ).isNone &&
      match findLoanShr? Ω ℓ with
      | some t_loan =>
        t_loan.isHoleTarget &&
        match t_loan.read? Ω with
        | some (.loanShr ℓ' snap) =>
          ℓ' == ℓ && dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel fuel' snap τ_in
        | _ => false
      | none => false
    | .borrowRes ℓ _, .ref _ τ_in .Mut =>
      match findLoanShr? Ω ℓ with
      | some t_loan =>
        t_loan.isHoleTarget &&
        match t_loan.read? Ω with
        | some (.loanShr ℓ' snap) =>
          ℓ' == ℓ && dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel fuel' snap τ_in
        | _ => false
      | none => false
    | .array elemTy es, .array elemTy' len =>
      elemTy.eqUpToRegions elemTy' && es.length == len &&
      es.all (dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel fuel' · elemTy')
    | .slice elemTy es, .array elemTy' len =>
      elemTy.dagEqUpToErasedRegions elemTy' && es.length == len &&
      es.all (dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel fuel' · elemTy')
    | .slice elemTy es, .slice elemTy' =>
      elemTy.eqUpToRegions elemTy' &&
      es.all (dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel fuel' · elemTy')
    | .array elemTy es, .slice elemTy' =>
      elemTy.dagEqUpToErasedRegions elemTy' &&
      es.all (dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel fuel' · elemTy')
    | .tuple vs, .tuple τs =>
      vs.length == τs.length &&
      (vs.zip τs).all fun (v', τ') => dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel fuel' v' τ'
    | .tuple vs, .adt id rs ts cs trs =>
      match structAdtFields? krate opaqueAdts id rs ts cs trs aliasFuel with
      | some (none, fieldTys) =>
        vs.length == fieldTys.length &&
        (vs.zip fieldTys).all fun (v', τ') => dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel fuel' v' τ'
      | _ => false
    | .variant id vid disc vs, .adt id' rs ts cs trs =>
      id == id' &&
      match enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) aliasFuel with
      | some (_, fieldTys) =>
        vs.length == fieldTys.length &&
        (vs.zip fieldTys).all fun (v', τ') => dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel fuel' v' τ'
      | none => false
    | _, _ => false

def evalSymValListWith? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd)
    (f : ∀ (_v : SymVal) (τ : SymTy), Option (ctx.carrier τ))
    (vs : List SymVal) (elemTy : SymTy) : Option (List (ctx.carrier elemTy)) :=
  match vs with
  | [] => some []
  | v :: rest =>
    match f v elemTy, evalSymValListWith? ctx f rest elemTy with
    | some a, some as' => some (a :: as')
    | _, _ => none

def evalSymValTupleWith? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd)
    (f : ∀ (_v : SymVal) (τ : SymTy), Option (ctx.carrier τ)) :
    List SymVal → (τs : List SymTy) → Option (rightProdType (τs.map ctx.carrier))
  | [], [] => some ()
  | [v], [τ] => f v τ
  | v₁ :: v₂ :: vs, τ₁ :: τ₂ :: τs =>
    match f v₁ τ₁, evalSymValTupleWith? ctx f (v₂ :: vs) (τ₂ :: τs) with
    | some a₁, some tl => some (a₁, tl)
    | _, _ => none
  | _, _ => none

/-- Total computable evaluator computing `ctx.carrier τ` from `(Ω, Γ, v, τ)`. -/
def evalSymValFn? {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (Γ : SymValEnv ctx) :
    Nat → SymVal → (τ : SymTy) → Option (ctx.carrier τ)
  | 0, _, _ => none
  | fuel' + 1, v, τ =>
    match v, τ with
    | .sym _ _, .pattern _ _ | .symB _ _, .pattern _ _ | .loanShr _ _, .pattern _ _ => none
    | v, .pattern base pat =>
      (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel' v base).map
        (cast (ctx.carrier_pattern base pat).symm)
    | .bool b, .scalar .Bool => some (cast ctx.carrier_bool.symm b)
    | .int (.Unsigned u) n, .scalar (.Integer (.Unsigned u')) =>
      if _h : u = u' then
        (UScalar.ofInt? 64 u' n).map (cast (ctx.carrier_uint u').symm)
      else none
    | .int (.Signed i) n, .scalar (.Integer (.Signed i')) =>
      if _h : i = i' then
        (IScalar.ofInt? 64 i' n).map (cast (ctx.carrier_int i').symm)
      else none
    | .char c, .scalar .Char => some (cast ctx.carrier_char.symm c)
    | .fnDef fp, .fnDef fp' rs =>
      if fp == fp' then some (cast (ctx.carrier_fnDef fp' rs).symm ()) else none
    | .boxDerefPtr _ innerTy, .rawPtr innerTy' rk =>
      if innerTy.eqUpToRegions innerTy' then
        some (cast (ctx.carrier_rawPtr innerTy' rk).symm
          (UScalar.zero (ptrBits := 64) (ty := .Usize)))
      else none
    | .sym σ (.slice elemTy'), .array elemTy len | .symB σ (.slice elemTy'), .array elemTy len =>
      if h : elemTy'.eqUpToErasedRegions elemTy = true then
        (Γ σ (.array elemTy' len)).map
          (cast (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq (by
            simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at h ⊢
            rw [SymTy.eraseAllRegions.eq_def, SymTy.substRegion.eq_def]
            conv => rhs; rw [SymTy.eraseAllRegions.eq_def, SymTy.substRegion.eq_def]
            exact congrArg (SymTy.array · len) h))))
      else none
    | .sym σ τ', τ₀ | .symB σ τ', τ₀ =>
      if h : τ'.eqUpToErasedRegions τ₀ = true then
        (Γ σ τ').map (cast (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq h)))
      else none
    | .box inner, .box innerTy =>
      (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel' inner innerTy).map
        (cast (ctx.carrier_box innerTy).symm)
    | .borrowMut _ inner, .ref ρ innerTy .Mut =>
      (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel' inner innerTy).map
        (cast (ctx.carrier_ref ρ innerTy .Mut).symm)
    | .loanShr _ snap, τ₀ => evalSymValFn? krate opaqueAdts ctx Ω Γ fuel' snap τ₀
    | .borrowShr ℓ _, .ref ρ τ_in .Shared =>
      if (Ω.getStaticLoan? ℓ).isNone then
        match findLoanShr? Ω ℓ with
        | some t_loan =>
          if t_loan.isHoleTarget then
            match t_loan.read? Ω with
            | some (.loanShr ℓ' snap) =>
              if ℓ' == ℓ then
                (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel' snap τ_in).map
                  (cast (ctx.carrier_ref ρ τ_in .Shared).symm)
              else none
            | _ => none
          else none
        | none => none
      else none
    | .borrowRes ℓ _, .ref ρ τ_in .Mut =>
      match findLoanShr? Ω ℓ with
      | some t_loan =>
        if t_loan.isHoleTarget then
          match t_loan.read? Ω with
          | some (.loanShr ℓ' snap) =>
            if ℓ' == ℓ then
              (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel' snap τ_in).map
                (cast (ctx.carrier_ref ρ τ_in .Mut).symm)
            else none
          | _ => none
        else none
      | none => none
    | .array elemTy es, .array elemTy' len =>
      if elemTy.eqUpToRegions elemTy' && es.length == len then
        (evalSymValListWith? ctx (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') es elemTy').map
          (cast (ctx.carrier_array elemTy' len).symm)
      else none
    | .slice elemTy es, .array elemTy' len =>
      if elemTy.dagEqUpToErasedRegions elemTy' && es.length == len then
        (evalSymValListWith? ctx (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') es elemTy').map
          (cast (ctx.carrier_array elemTy' len).symm)
      else none
    | .slice elemTy es, .slice elemTy' =>
      if elemTy.eqUpToRegions elemTy' then
        (evalSymValListWith? ctx (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') es elemTy').map
          (cast (ctx.carrier_slice elemTy').symm)
      else none
    | .array elemTy es, .slice elemTy' =>
      if elemTy.dagEqUpToErasedRegions elemTy' then
        (evalSymValListWith? ctx (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') es elemTy').map
          (cast (ctx.carrier_slice elemTy').symm)
      else none
    | .tuple vs, .tuple τs =>
      (evalSymValTupleWith? ctx (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') vs τs).map
        (cast (ctx.carrier_tuple τs).symm)
    | .tuple vs, .adt id rs ts cs trs =>
      match structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel with
      | some (none, fieldTys) =>
        (evalSymValTupleWith? ctx (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') vs fieldTys).bind
          fun tup => ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup
      | _ => none
    | .variant id vid disc vs, .adt id' rs ts cs trs =>
      if _hid : id = id' then
        match enumAdtVariantFields? krate opaqueAdts id' rs ts cs trs vid (some disc) ctx.aliasFuel with
        | some (_, fieldTys) =>
          (evalSymValTupleWith? ctx (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') vs fieldTys).bind
            fun tup => ctx.adtCodec.packVariant? id' rs ts cs trs vid fieldTys tup
        | none => none
      else none
    | _, _ => none

theorem evalSymValListWith?_spec {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValEnv ctx}
    {f : ∀ (_v : SymVal) (τ : SymTy), Option (ctx.carrier τ)}
    {elemTy : SymTy} {vs : List SymVal}
    (hf : ∀ v ∈ vs, ∀ a, f v elemTy = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω Γ v elemTy a)
    (as' : List (ctx.carrier elemTy)) :
    evalSymValListWith? ctx f vs elemTy = some as' ↔
      EvalSymValList krate opaqueAdts ctx sglob Ω Γ vs elemTy as' := by
  induction vs generalizing as' with
  | nil =>
    simp only [evalSymValListWith?, Option.some.injEq]
    constructor
    · rintro rfl; exact .nil _
    · intro h; cases h; rfl
  | cons v rest ih =>
    dsimp only [evalSymValListWith?]
    cases hfv : f v elemTy with
    | none =>
      constructor
      · intro h; cases h
      · intro h; cases h with | cons hhd _ =>
        have h1 := (hf v (.head _) _).mpr hhd; rw [hfv] at h1; cases h1
    | some a =>
      cases htl : evalSymValListWith? ctx f rest elemTy with
      | none =>
        constructor
        · intro h; cases h
        · intro h; cases h with | cons _ htl' =>
          have h2 := (ih (fun x hx => hf x (.tail _ hx)) _).mpr htl'; rw [htl] at h2; cases h2
      | some tl =>
        simp only [Option.some.injEq]
        constructor
        · rintro rfl
          exact .cons ((hf v (.head _) a).mp hfv) ((ih (fun x hx => hf x (.tail _ hx)) tl).mp htl)
        · intro h; cases h with | cons hhd htl' =>
          have h1 := ((hf v (.head _) _).mpr hhd).symm.trans hfv
          have h2 := ((ih (fun x hx => hf x (.tail _ hx)) _).mpr htl').symm.trans htl
          cases h1; cases h2; rfl

theorem evalSymValTupleWith?_spec {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValEnv ctx}
    {f : ∀ (_v : SymVal) (τ : SymTy), Option (ctx.carrier τ)} :
    ∀ (vs : List SymVal) (τs : List SymTy) (_hlen : vs.length = τs.length)
      (_hf : ∀ p ∈ vs.zip τs, ∀ a, f p.1 p.2 = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω Γ p.1 p.2 a)
      (tup : rightProdType (τs.map ctx.carrier)),
      evalSymValTupleWith? ctx f vs τs = some tup ↔
        EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ vs τs tup
  | [], [], _, _, () => by
    constructor
    · intro _; exact .nil
    · intro _; rfl
  | [v], [τ], _, hf, a => by
    simp only [evalSymValTupleWith?]
    have hv := hf (v, τ) (by simp) a
    constructor
    · intro h; exact .single (hv.mp h)
    · intro h; cases h with | single ha => exact hv.mpr ha
  | v₁ :: v₂ :: vs, τ₁ :: τ₂ :: τs, hlen, hf, (a₁, tl) => by
    have hlen' : (v₂ :: vs).length = (τ₂ :: τs).length := by
      simp only [List.length_cons, Nat.succ.injEq] at hlen; simpa using hlen
    have hf' : ∀ p ∈ (v₂ :: vs).zip (τ₂ :: τs), ∀ a,
        f p.1 p.2 = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω Γ p.1 p.2 a :=
      fun p hp => hf p (List.mem_cons_of_mem _ hp)
    have ih := evalSymValTupleWith?_spec (v₂ :: vs) (τ₂ :: τs) hlen' hf' tl
    dsimp only [evalSymValTupleWith?]
    cases hf1 : f v₁ τ₁ with
    | none =>
      constructor
      · intro h; cases h
      · intro h; cases h with | cons hhd _ =>
        have h1 := (hf (v₁, τ₁) (by simp) a₁).mpr hhd; rw [hf1] at h1; cases h1
    | some a₁' =>
      cases htl : evalSymValTupleWith? ctx f (v₂ :: vs) (τ₂ :: τs) with
      | none =>
        constructor
        · intro h; cases h
        · intro h; cases h with | cons _ htl' =>
          have h2 := ih.mpr htl'; rw [htl] at h2; cases h2
      | some tl' =>
        simp only [Option.some.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact .cons ((hf (v₁, τ₁) (by simp) a₁).mp hf1) (ih.mp htl)
        · intro h; cases h with | cons hhd htl' =>
          have h1 := ((hf (v₁, τ₁) (by simp) a₁).mpr hhd).symm.trans hf1
          have h2 := (ih.mpr htl').symm.trans htl
          cases h1; cases h2; rfl
  | [], _ :: _, hlen, _, _ | [_], [], hlen, _, _ | [_], _ :: _ :: _, hlen, _, _
  | _ :: _ :: _, [], hlen, _, _ | _ :: _ :: _, [_], hlen, _, _ => by
    simp at hlen

theorem evalSymValFn?_spec {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} (hsglob : StaticGlobalSigValid Ω sglob)
    {fuel : Nat} {v : SymVal} {τ : SymTy}
    (hcan : dagPrep_canEvalFn krate opaqueAdts Ω ctx.aliasFuel fuel v τ = true) :
    ∀ (Γ : SymValEnv ctx) (a : ctx.carrier τ),
      evalSymValFn? krate opaqueAdts ctx Ω Γ fuel v τ = some a ↔
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ v τ a := by
  induction fuel generalizing v τ with
  | zero => simp [dagPrep_canEvalFn] at hcan
  | succ fuel' ih =>
    intro Γ a
    have h_sym : ∀ (σ : SymId) (τ' τ₀ : SymTy)
        (_hnoPat : match τ₀ with | .pattern _ _ => False | _ => True)
        (hc : τ'.eqUpToErasedRegions τ₀ = true) (a₀ : ctx.carrier τ₀),
        (if h : τ'.eqUpToErasedRegions τ₀ = true then
          (Γ σ τ').map (cast (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq h)))
        else none) = some a₀ ↔
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.sym σ τ') τ₀ a₀ :=
      fun σ τ' τ₀ hnoPat hc a₀ => by
        simp only [hc, ↓reduceDIte, Option.map_eq_some_iff]
        constructor
        · rintro ⟨a', ha', hcast⟩; subst hcast; exact .sym ha' hc _
        · intro h; cases h with
          | sym ha' _ _ => exact ⟨_, ha', rfl⟩
          | symSliceAsArray _ _ _ =>
            simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at hc
            rw [SymTy.eraseAllRegions.eq_def, SymTy.substRegion.eq_def] at hc
            conv at hc => rhs; rw [SymTy.eraseAllRegions.eq_def, SymTy.substRegion.eq_def]
            cases hc
          | pattern => exact False.elim hnoPat
    have h_symB : ∀ (σ : SymId) (τ' τ₀ : SymTy)
        (_hnoPat : match τ₀ with | .pattern _ _ => False | _ => True)
        (hc : τ'.eqUpToErasedRegions τ₀ = true) (a₀ : ctx.carrier τ₀),
        (if h : τ'.eqUpToErasedRegions τ₀ = true then
          (Γ σ τ').map (cast (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq h)))
        else none) = some a₀ ↔
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.symB σ τ') τ₀ a₀ :=
      fun σ τ' τ₀ hnoPat hc a₀ => by
        simp only [hc, ↓reduceDIte, Option.map_eq_some_iff]
        constructor
        · rintro ⟨a', ha', hcast⟩; subst hcast; exact .symB ha' hc _
        · intro h; cases h with
          | symB ha' _ _ => exact ⟨_, ha', rfl⟩
          | symBSliceAsArray _ _ _ =>
            simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at hc
            rw [SymTy.eraseAllRegions.eq_def, SymTy.substRegion.eq_def] at hc
            conv at hc => rhs; rw [SymTy.eraseAllRegions.eq_def, SymTy.substRegion.eq_def]
            cases hc
          | pattern => exact False.elim hnoPat
    cases τ with
    | pattern base pat =>
      cases v with
      | sym _ _ | symB _ _ | loanShr _ _ => simp [dagPrep_canEvalFn] at hcan
      | _ =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        rw [Option.map_eq_some_iff]
        constructor
        · rintro ⟨a', ha', hcast⟩; subst hcast
          exact .pattern ((ih hcan Γ a').mp ha') (ctx.carrier_pattern base pat).symm
        · intro h
          cases h with
          | pattern hbase _ =>
            refine ⟨_, (ih hcan Γ _).mpr hbase, ?_⟩
            simp
    | scalar s =>
      cases v with
      | bool b =>
        cases s with
        | Bool =>
          rw [evalSymValFn?.eq_def]; dsimp only
          simp only [Option.some.injEq]
          constructor
          · rintro hcast; subst hcast; exact .bool b
          · intro h; cases h; rfl
        | _ => simp [dagPrep_canEvalFn] at hcan
      | int it n =>
        cases s with
        | Integer it' =>
          cases it with
          | Unsigned u =>
            cases it' with
            | Unsigned u' =>
              simp only [dagPrep_canEvalFn, Bool.and_eq_true] at hcan
              have hu : u = u' := by cases u <;> cases u' <;> first | rfl | exact absurd hcan.1 (by decide)
              subst hu
              rw [evalSymValFn?.eq_def]; dsimp only
              simp only [↓reduceDIte, Option.map_eq_some_iff]
              constructor
              · rintro ⟨u₀, hu₀, hcast⟩; subst hcast; exact .uint u n u₀ hu₀
              · intro h; cases h with | uint _ _ u₀ hu₀ => exact ⟨u₀, hu₀, rfl⟩
            | Signed _ => simp [dagPrep_canEvalFn] at hcan
          | Signed i =>
            cases it' with
            | Signed i' =>
              simp only [dagPrep_canEvalFn, Bool.and_eq_true] at hcan
              have hi : i = i' := by cases i <;> cases i' <;> first | rfl | exact absurd hcan.1 (by decide)
              subst hi
              rw [evalSymValFn?.eq_def]; dsimp only
              simp only [↓reduceDIte, Option.map_eq_some_iff]
              constructor
              · rintro ⟨i₀, hi₀, hcast⟩; subst hcast; exact .sint i n i₀ hi₀
              · intro h; cases h with | sint _ _ i₀ hi₀ => exact ⟨i₀, hi₀, rfl⟩
            | Unsigned _ => simp [dagPrep_canEvalFn] at hcan
        | _ => simp [dagPrep_canEvalFn] at hcan
      | char c =>
        cases s with
        | Char =>
          rw [evalSymValFn?.eq_def]; dsimp only
          simp only [Option.some.injEq]
          constructor
          · rintro hcast; subst hcast; exact .char c
          · intro h; cases h; rfl
        | _ => simp [dagPrep_canEvalFn] at hcan
      | sym σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_sym σ τ' (.scalar s) trivial hcan a
      | symB σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_symB σ τ' (.scalar s) trivial hcan a
      | loanShr _ snap =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        constructor
        · intro h; exact .loanShr ((ih hcan Γ a).mp h)
        · intro h; cases h with | loanShr hs => exact (ih hcan Γ a).mpr hs
      | _ => simp [dagPrep_canEvalFn] at hcan
    | fnDef fp' rs =>
      cases v with
      | fnDef fp =>
        simp only [dagPrep_canEvalFn, beq_iff_eq] at hcan
        subst hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro hcast; subst hcast; exact .fnDef rfl (ctx.carrier_fnDef fp rs)
        · intro h; cases h; rfl
      | sym σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_sym σ τ' (.fnDef fp' rs) trivial hcan a
      | symB σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_symB σ τ' (.fnDef fp' rs) trivial hcan a
      | loanShr _ snap =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        constructor
        · intro h; exact .loanShr ((ih hcan Γ a).mp h)
        · intro h; cases h with | loanShr hs => exact (ih hcan Γ a).mpr hs
      | _ => simp [dagPrep_canEvalFn] at hcan
    | rawPtr innerTy' rk =>
      cases v with
      | boxDerefPtr bp innerTy =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        simp only [hcan, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro hcast; subst hcast; exact .boxDerefPtr hcan (ctx.carrier_rawPtr innerTy' rk)
        · intro h; cases h; rfl
      | sym σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_sym σ τ' (.rawPtr innerTy' rk) trivial hcan a
      | symB σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_symB σ τ' (.rawPtr innerTy' rk) trivial hcan a
      | loanShr _ snap =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        constructor
        · intro h; exact .loanShr ((ih hcan Γ a).mp h)
        · intro h; cases h with | loanShr hs => exact (ih hcan Γ a).mpr hs
      | _ => simp [dagPrep_canEvalFn] at hcan
    | box innerTy =>
      cases v with
      | box inner =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        rw [Option.map_eq_some_iff]
        constructor
        · rintro ⟨a', ha', hcast⟩; subst hcast; exact .box ((ih hcan Γ a').mp ha')
        · intro h; cases h with
          | box hi => exact ⟨_, (ih hcan Γ _).mpr hi, by simp⟩
      | sym σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_sym σ τ' (.box innerTy) trivial hcan a
      | symB σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_symB σ τ' (.box innerTy) trivial hcan a
      | loanShr _ snap =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        constructor
        · intro h; exact .loanShr ((ih hcan Γ a).mp h)
        · intro h; cases h with | loanShr hs => exact (ih hcan Γ a).mpr hs
      | _ => simp [dagPrep_canEvalFn] at hcan
    | ref ρ innerTy kind =>
      cases kind with
      | Mut =>
        cases v with
        | borrowMut _ inner =>
          simp only [dagPrep_canEvalFn] at hcan
          rw [evalSymValFn?.eq_def]; dsimp only
          rw [Option.map_eq_some_iff]
          constructor
          · rintro ⟨a', ha', hcast⟩; subst hcast; exact .borrowMut ((ih hcan Γ a').mp ha')
          · intro h; cases h with
            | borrowMut hi => exact ⟨_, (ih hcan Γ _).mpr hi, by simp⟩
        | borrowRes ℓ ty_b =>
          simp only [dagPrep_canEvalFn] at hcan
          cases hf : findLoanShr? Ω ℓ with
          | none => simp [hf] at hcan
          | some t_loan =>
            simp only [hf, Bool.and_eq_true] at hcan
            rcases hcan with ⟨ht, hread⟩
            cases hr : t_loan.read? Ω with
            | none => simp [hr] at hread
            | some v_r =>
              cases v_r with
              | loanShr ℓ' snap =>
                simp only [hr, Bool.and_eq_true, beq_iff_eq] at hread
                rcases hread with ⟨rfl, hsnap⟩
                rw [evalSymValFn?.eq_def]; dsimp only
                simp only [hf, ht, ↓reduceIte, hr, beq_self_eq_true, Option.map_eq_some_iff]
                constructor
                · rintro ⟨a', ha', hcast⟩; subst hcast
                  exact .borrowRes hf ht hr ((ih hsnap Γ a').mp ha')
                · intro h
                  cases h with
                  | borrowRes hfind ht' hread' hsn =>
                    rw [hf, Option.some.injEq] at hfind; subst hfind
                    rw [hr, Option.some.injEq, SymVal.loanShr.injEq] at hread'
                    rcases hread' with ⟨_, rfl⟩
                    exact ⟨_, (ih hsnap Γ _).mpr hsn, by simp⟩
              | _ => simp [hr] at hread
        | sym σ τ' =>
          simp only [dagPrep_canEvalFn] at hcan
          rw [evalSymValFn?.eq_def]; dsimp only
          exact h_sym σ τ' (.ref ρ innerTy .Mut) trivial hcan a
        | symB σ τ' =>
          simp only [dagPrep_canEvalFn] at hcan
          rw [evalSymValFn?.eq_def]; dsimp only
          exact h_symB σ τ' (.ref ρ innerTy .Mut) trivial hcan a
        | loanShr _ snap =>
          simp only [dagPrep_canEvalFn] at hcan
          rw [evalSymValFn?.eq_def]; dsimp only
          constructor
          · intro h; exact .loanShr ((ih hcan Γ a).mp h)
          · intro h; cases h with | loanShr hs => exact (ih hcan Γ a).mpr hs
        | _ => simp [dagPrep_canEvalFn] at hcan
      | Shared =>
        cases v with
        | borrowShr ℓ ty_b =>
          simp only [dagPrep_canEvalFn, Bool.and_eq_true, Option.isNone_iff_eq_none] at hcan
          rcases hcan with ⟨hstat, hrest⟩
          cases hf : findLoanShr? Ω ℓ with
          | none => simp [hf] at hrest
          | some t_loan =>
            simp only [hf, Bool.and_eq_true] at hrest
            rcases hrest with ⟨ht, hread⟩
            cases hr : t_loan.read? Ω with
            | none => simp [hr] at hread
            | some v_r =>
              cases v_r with
              | loanShr ℓ' snap =>
                simp only [hr, Bool.and_eq_true, beq_iff_eq] at hread
                rcases hread with ⟨rfl, hsnap⟩
                rw [evalSymValFn?.eq_def]; dsimp only
                simp only [hstat, Option.isNone_none, ↓reduceIte, hf, ht, hr,
                  beq_self_eq_true, Option.map_eq_some_iff]
                constructor
                · rintro ⟨a', ha', hcast⟩; subst hcast
                  exact .borrowShrLocal hf ht hr ((ih hsnap Γ a').mp ha')
                · intro h
                  cases h with
                  | borrowShrLocal hfind ht' hread' hsn =>
                    rw [hf, Option.some.injEq] at hfind; subst hfind
                    rw [hr, Option.some.injEq, SymVal.loanShr.injEq] at hread'
                    rcases hread' with ⟨_, rfl⟩
                    exact ⟨_, (ih hsnap Γ _).mpr hsn, by simp⟩
                  | borrowShrStatic hsg hl _ _ =>
                    obtain ⟨hget, _⟩ := hsglob _ _ hsg
                    rw [hl, hstat] at hget; cases hget
                  | borrowShrDynStatic hst _ _ _ _ =>
                    rw [hstat] at hst; cases hst
              | _ => simp [hr] at hread
        | sym σ τ' =>
          simp only [dagPrep_canEvalFn] at hcan
          rw [evalSymValFn?.eq_def]; dsimp only
          exact h_sym σ τ' (.ref ρ innerTy .Shared) trivial hcan a
        | symB σ τ' =>
          simp only [dagPrep_canEvalFn] at hcan
          rw [evalSymValFn?.eq_def]; dsimp only
          exact h_symB σ τ' (.ref ρ innerTy .Shared) trivial hcan a
        | loanShr _ snap =>
          simp only [dagPrep_canEvalFn] at hcan
          rw [evalSymValFn?.eq_def]; dsimp only
          constructor
          · intro h; exact .loanShr ((ih hcan Γ a).mp h)
          · intro h; cases h with | loanShr hs => exact (ih hcan Γ a).mpr hs
        | _ => simp [dagPrep_canEvalFn] at hcan
    | array elemTy' len =>
      cases v with
      | array elemTy es =>
        simp only [dagPrep_canEvalFn, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcan
        rcases hcan with ⟨⟨heqTy, rfl⟩, hall⟩
        rw [evalSymValFn?.eq_def]; dsimp only
        simp only [heqTy, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.map_eq_some_iff]
        have hspec := evalSymValListWith?_spec (ctx := ctx) (sglob := sglob) (Ω := Ω) (Γ := Γ)
          (f := evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') (elemTy := elemTy') (vs := es)
          (fun e he => ih (hall e he) Γ)
        constructor
        · rintro ⟨elems', hev, hcast⟩; subst hcast
          exact .array heqTy rfl ((hspec elems').mp hev)
        · intro h
          cases h with
          | array _ _ helems =>
            exact ⟨_, (hspec _).mpr helems, by simp⟩
      | slice elemTy es =>
        simp only [dagPrep_canEvalFn, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcan
        rcases hcan with ⟨⟨heqTy, rfl⟩, hall⟩
        rw [evalSymValFn?.eq_def]; dsimp only
        simp only [heqTy, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.map_eq_some_iff]
        have hspec := evalSymValListWith?_spec (ctx := ctx) (sglob := sglob) (Ω := Ω) (Γ := Γ)
          (f := evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') (elemTy := elemTy') (vs := es)
          (fun e he => ih (hall e he) Γ)
        constructor
        · rintro ⟨elems', hev, hcast⟩; subst hcast
          exact .sliceAsArray heqTy rfl ((hspec elems').mp hev)
        · intro h
          cases h with
          | sliceAsArray _ _ helems =>
            exact ⟨_, (hspec _).mpr helems, by simp⟩
      | sym σ τ' =>
        cases τ' with
        | slice elemTy₀ =>
          simp only [dagPrep_canEvalFn] at hcan
          rw [evalSymValFn?.eq_def]; dsimp only
          simp only [hcan, ↓reduceDIte, Option.map_eq_some_iff]
          constructor
          · rintro ⟨a', ha', hcast⟩; subst hcast; exact .symSliceAsArray ha' hcan _
          · intro h; cases h with
            | sym _ hne _ =>
              simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at hne
              rw [SymTy.eraseAllRegions.eq_def, SymTy.substRegion.eq_def] at hne
              conv at hne => rhs; rw [SymTy.eraseAllRegions.eq_def, SymTy.substRegion.eq_def]
              cases hne
            | symSliceAsArray ha' _ _ => exact ⟨_, ha', rfl⟩
        | _ =>
          simp only [dagPrep_canEvalFn] at hcan
          rw [evalSymValFn?.eq_def]; dsimp only
          exact h_sym σ _ (.array elemTy' len) trivial hcan a
      | symB σ τ' =>
        cases τ' with
        | slice elemTy₀ =>
          simp only [dagPrep_canEvalFn] at hcan
          rw [evalSymValFn?.eq_def]; dsimp only
          simp only [hcan, ↓reduceDIte, Option.map_eq_some_iff]
          constructor
          · rintro ⟨a', ha', hcast⟩; subst hcast; exact .symBSliceAsArray ha' hcan _
          · intro h; cases h with
            | symB _ hne _ =>
              simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at hne
              rw [SymTy.eraseAllRegions.eq_def, SymTy.substRegion.eq_def] at hne
              conv at hne => rhs; rw [SymTy.eraseAllRegions.eq_def, SymTy.substRegion.eq_def]
              cases hne
            | symBSliceAsArray ha' _ _ => exact ⟨_, ha', rfl⟩
        | _ =>
          simp only [dagPrep_canEvalFn] at hcan
          rw [evalSymValFn?.eq_def]; dsimp only
          exact h_symB σ _ (.array elemTy' len) trivial hcan a
      | loanShr _ snap =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        constructor
        · intro h; exact .loanShr ((ih hcan Γ a).mp h)
        · intro h; cases h with | loanShr hs => exact (ih hcan Γ a).mpr hs
      | _ => simp [dagPrep_canEvalFn] at hcan
    | slice elemTy' =>
      cases v with
      | slice elemTy es =>
        simp only [dagPrep_canEvalFn, Bool.and_eq_true, List.all_eq_true] at hcan
        rcases hcan with ⟨heqTy, hall⟩
        rw [evalSymValFn?.eq_def]; dsimp only
        simp only [heqTy, ↓reduceIte, Option.map_eq_some_iff]
        have hspec := evalSymValListWith?_spec (ctx := ctx) (sglob := sglob) (Ω := Ω) (Γ := Γ)
          (f := evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') (elemTy := elemTy') (vs := es)
          (fun e he => ih (hall e he) Γ)
        constructor
        · rintro ⟨elems', hev, hcast⟩; subst hcast
          exact .slice heqTy ((hspec elems').mp hev)
        · intro h
          cases h with
          | slice _ helems =>
            exact ⟨_, (hspec _).mpr helems, by simp⟩
      | array elemTy es =>
        simp only [dagPrep_canEvalFn, Bool.and_eq_true, List.all_eq_true] at hcan
        rcases hcan with ⟨heqTy, hall⟩
        rw [evalSymValFn?.eq_def]; dsimp only
        simp only [heqTy, ↓reduceIte, Option.map_eq_some_iff]
        have hspec := evalSymValListWith?_spec (ctx := ctx) (sglob := sglob) (Ω := Ω) (Γ := Γ)
          (f := evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') (elemTy := elemTy') (vs := es)
          (fun e he => ih (hall e he) Γ)
        constructor
        · rintro ⟨elems', hev, hcast⟩; subst hcast
          exact .arrayAsSlice heqTy ((hspec elems').mp hev)
        · intro h
          cases h with
          | arrayAsSlice _ helems =>
            exact ⟨_, (hspec _).mpr helems, by simp⟩
      | sym σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_sym σ τ' (.slice elemTy') trivial hcan a
      | symB σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_symB σ τ' (.slice elemTy') trivial hcan a
      | loanShr _ snap =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        constructor
        · intro h; exact .loanShr ((ih hcan Γ a).mp h)
        · intro h; cases h with | loanShr hs => exact (ih hcan Γ a).mpr hs
      | _ => simp [dagPrep_canEvalFn] at hcan
    | tuple τs =>
      cases v with
      | tuple vs =>
        simp only [dagPrep_canEvalFn, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcan
        rcases hcan with ⟨hlen, hall⟩
        rw [evalSymValFn?.eq_def]; dsimp only
        rw [Option.map_eq_some_iff]
        have hspec := evalSymValTupleWith?_spec (ctx := ctx) (sglob := sglob) (Ω := Ω) (Γ := Γ)
          (f := evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') vs τs hlen
          (fun p hp => ih (hall p hp) Γ)
        constructor
        · rintro ⟨tup, htup, hcast⟩; subst hcast
          exact .tuple ((hspec tup).mp htup) (ctx.carrier_tuple τs) rfl
        · intro h
          cases h with
          | tuple htup heq ha =>
            refine ⟨_, (hspec _).mpr htup, ?_⟩
            rw [ha]
      | sym σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_sym σ τ' (.tuple τs) trivial hcan a
      | symB σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_symB σ τ' (.tuple τs) trivial hcan a
      | loanShr _ snap =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        constructor
        · intro h; exact .loanShr ((ih hcan Γ a).mp h)
        · intro h; cases h with | loanShr hs => exact (ih hcan Γ a).mpr hs
      | _ => simp [dagPrep_canEvalFn] at hcan
    | adt id' rs ts cs trs =>
      cases v with
      | tuple vs =>
        simp only [dagPrep_canEvalFn] at hcan
        cases hf : structAdtFields? krate opaqueAdts id' rs ts cs trs ctx.aliasFuel with
        | none => simp [hf] at hcan
        | some p =>
          rcases p with ⟨var?, fieldTys⟩
          cases var? with
          | some _ => simp [hf] at hcan
          | none =>
            simp only [hf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcan
            rcases hcan with ⟨hlen, hall⟩
            rw [evalSymValFn?.eq_def]; dsimp only
            simp only [hf, Option.bind_eq_some_iff]
            have hspec := evalSymValTupleWith?_spec (ctx := ctx) (sglob := sglob) (Ω := Ω) (Γ := Γ)
              (f := evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') vs fieldTys hlen
              (fun p hp => ih (hall p hp) Γ)
            constructor
            · rintro ⟨tup, htup, hpack⟩
              exact .structAdt hf ((hspec tup).mp htup) hpack
            · intro h
              cases h with
              | structAdt hfields htup hpack =>
                rw [hf, Option.some.injEq, Prod.mk.injEq] at hfields
                obtain ⟨_, rfl⟩ := hfields
                exact ⟨_, (hspec _).mpr htup, hpack⟩
      | variant id vid disc vs =>
        simp only [dagPrep_canEvalFn, Bool.and_eq_true, beq_iff_eq] at hcan
        rcases hcan with ⟨rfl, hrest⟩
        cases hf : enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel with
        | none => simp [hf] at hrest
        | some p =>
          rcases p with ⟨vd, fieldTys⟩
          simp only [hf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrest
          rcases hrest with ⟨hlen, hall⟩
          rw [evalSymValFn?.eq_def]; dsimp only
          simp only [↓reduceDIte, hf, Option.bind_eq_some_iff]
          have hspec := evalSymValTupleWith?_spec (ctx := ctx) (sglob := sglob) (Ω := Ω) (Γ := Γ)
            (f := evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') vs fieldTys hlen
            (fun p hp => ih (hall p hp) Γ)
          constructor
          · rintro ⟨tup, htup, hpack⟩
            exact .enumAdt hf ((hspec tup).mp htup) hpack
          · intro h
            cases h with
            | enumAdt hfields htup hpack =>
              rw [hf, Option.some.injEq, Prod.mk.injEq] at hfields
              obtain ⟨rfl, rfl⟩ := hfields
              exact ⟨_, (hspec _).mpr htup, hpack⟩
      | sym σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_sym σ τ' (.adt id' rs ts cs trs) trivial hcan a
      | symB σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_symB σ τ' (.adt id' rs ts cs trs) trivial hcan a
      | loanShr _ snap =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        constructor
        · intro h; exact .loanShr ((ih hcan Γ a).mp h)
        · intro h; cases h with | loanShr hs => exact (ih hcan Γ a).mpr hs
      | _ => simp [dagPrep_canEvalFn] at hcan
    | typeVar _ | traitType _ _ | never | fnPtr _ _ =>
      cases v with
      | sym σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_sym σ τ' _ trivial hcan a
      | symB σ τ' =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        exact h_symB σ τ' _ trivial hcan a
      | loanShr _ snap =>
        simp only [dagPrep_canEvalFn] at hcan
        rw [evalSymValFn?.eq_def]; dsimp only
        constructor
        · intro h; exact .loanShr ((ih hcan Γ a).mp h)
        · intro h; cases h with | loanShr hs => exact (ih hcan Γ a).mpr hs
      | _ => simp [dagPrep_canEvalFn] at hcan

theorem dagPrep_findSome?_mem {α β : Type} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h
    cases fx : f x with
    | some y => rw [fx] at h; injection h with hy; subst hy; exact ⟨x, .head _, fx⟩
    | none => rw [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩

theorem dagPrep_releaseAbsEntriesSyms?_sound {allowNested : Bool} {releasingAid : AbsId}
    {Ω Ω' : SymState} {es : List AbsProjEntry}
    (h : releaseAbsEntries? allowNested releasingAid Ω es = some Ω') :
    ∃ outSyms projLinks, ReleaseAbsEntriesSyms allowNested releasingAid Ω es outSyms projLinks Ω' := by
  induction es generalizing Ω Ω' with
  | nil => simp only [releaseAbsEntries?, Option.some.injEq] at h; subst h; exact ⟨[], [], .nil Ω⟩
  | cons e es ih =>
    cases e with
    | borrowShr ℓ ty =>
      obtain ⟨os, pl, hos⟩ := ih h
      exact ⟨os, pl, .borrowShr Ω.freshAnon_isFresh hos⟩
    | borrowMut ℓ v' =>
      simp only [releaseAbsEntries?] at h
      cases hty : v'.absBorrowMutPointeeTy? with
      | none => simp [hty] at h
      | some ty =>
        simp only [hty] at h
        split at h <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨⟨hnl, hnb⟩, hflatB⟩, hcovB⟩
        have hflat : allowNested = false → ty.hasBorrows = false := by
          intro hf; subst hf; simpa using hflatB
        have hcover : ty.hasBorrows = true → childProjLoansCover releasingAid ty Ω.abs = true := by
          intro htb
          rcases hcovB with hfb | hc
          · rw [htb] at hfb; cases hfb
          · exact hc
        obtain ⟨os, pl, hos⟩ := ih h
        exact ⟨_ :: os, pl, .borrowMut hty ⟨hnl, hnb⟩ hflat Ω.freshAnon_isFresh Ω.freshSym_isFresh Ω.freshSym_gt_allSyms hcover hos⟩
    | projBorrows σ ty R =>
      simp only [releaseAbsEntries?] at h
      split at h <;> try contradiction
      rename_i Ω₁ hm
      obtain ⟨A_anc, _, hA⟩ := dagPrep_findSome?_mem hm
      obtain ⟨idx, _, hidx⟩ := dagPrep_findSome?_mem hA
      split at hidx <;> try contradiction
      rename_i σ' ty' R' _
      split at hidx <;> try contradiction
      rename_i hmatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨rfl, hmask⟩
      split at hidx <;> try contradiction
      rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.some.injEq] at hcond hidx
      rcases hcond with ⟨⟨⟨⟨hanc, huniq⟩, hentries⟩, hslot⟩, hall⟩
      subst hidx
      have huniqSlot : ∀ e ∈ A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1),
          ¬ (e.kind = .projLoans ∧ e.symId? = some σ' ∧ e.regions = R') := by
        intro e he ⟨hk, hs, hr⟩
        have he' := List.all_eq_true.mp hslot e he
        simp [hk, hs, hr] at he'
      have huniqLender : ∀ B ∈ Ω.abs, B.id ≠ A_anc.id → ∀ e ∈ B.entries,
          ¬ (e.kind = .projLoans ∧ e.symId? = some σ' ∧ e.regions = R') := by
        intro B hB hne e he ⟨hk, hs, hr⟩
        have hB' := List.all_eq_true.mp hall B hB
        simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at hB'
        have he' := List.all_eq_true.mp hB' e he
        simp [hk, hs, hr] at he'
      obtain ⟨os, pl, hos⟩ := ih h
      exact ⟨os, _ :: pl, .projBorrows hanc huniq hentries huniqSlot huniqLender hmask hos⟩
    | symProj σ ty R isLoan =>
      cases isLoan with
      | true => simp [releaseAbsEntries?] at h
      | false =>
        simp only [releaseAbsEntries?] at h
        split at h <;> try contradiction
        rename_i Ω₁ hm
        obtain ⟨A_anc, _, hA⟩ := dagPrep_findSome?_mem hm
        obtain ⟨idx, _, hidx⟩ := dagPrep_findSome?_mem hA
        split at hidx <;> try contradiction
        rename_i σ' ty' R' _
        split at hidx <;> try contradiction
        rename_i hmatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        rcases hmatch with ⟨rfl, hmask⟩
        split at hidx <;> try contradiction
        rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.some.injEq] at hcond hidx
        rcases hcond with ⟨⟨⟨⟨hanc, huniq⟩, hentries⟩, hslot⟩, hall⟩
        subst hidx
        have huniqSlot : ∀ e ∈ A_anc.entries.take idx ++ A_anc.entries.drop (idx + 1),
            ¬ (e.kind = .symProj ∧ e.symId? = some σ' ∧ e.regions = R' ∧ e.isActiveLoan = true) := by
          intro e he ⟨hk, hs, hr, ha⟩
          have he' := List.all_eq_true.mp hslot e he
          simp [hk, hs, hr, ha] at he'
        have huniqLender : ∀ B ∈ Ω.abs, B.id ≠ A_anc.id → ∀ e ∈ B.entries,
            ¬ (e.kind = .symProj ∧ e.symId? = some σ' ∧ e.regions = R' ∧ e.isActiveLoan = true) := by
          intro B hB hne e he ⟨hk, hs, hr, ha⟩
          have hB' := List.all_eq_true.mp hall B hB
          simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at hB'
          have he' := List.all_eq_true.mp hB' e he
          simp [hk, hs, hr, ha] at he'
        obtain ⟨os, pl, hos⟩ := ih h
        exact ⟨os, _ :: pl, .symProjBorrow hanc huniq hentries huniqSlot huniqLender hmask hos⟩
    | loanMut _ _ | loanShr _ _ | projLoans _ _ _ => simp [releaseAbsEntries?] at h

def dagPrep_targetsDisjointBool : List SplitPendingTarget → Bool
  | [] => true
  | t₁ :: ts =>
    ts.all (fun t₂ => t₁.R_reg.all (fun r => !t₂.R_reg.contains r)) &&
    dagPrep_targetsDisjointBool ts

theorem dagPrep_targetsDisjoint_of_bool {targets : List SplitPendingTarget}
    (h : dagPrep_targetsDisjointBool targets = true) :
    targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) := by
  induction targets with
  | nil => exact .nil
  | cons t₁ ts ih =>
    simp only [dagPrep_targetsDisjointBool, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.pairwise_cons.mpr ⟨fun t₂ ht₂ r hr₁ hr₂ => ?_, ih h.2⟩
    have hf := h.1 t₂ ht₂ r hr₁
    rw [List.contains_iff_mem.mpr hr₂] at hf
    exact Bool.noConfusion hf

def dagPrep_uniqAbsTargetBool (Ω : SymState) (t : SymLoanTarget) : Bool :=
  match t.absId? with
  | some aid => decide (Ω.UniqueAbsAt aid)
  | none => true

theorem dagPrep_uniqAbsTarget_of_bool {Ω : SymState} {t : SymLoanTarget}
    (h : dagPrep_uniqAbsTargetBool Ω t = true) :
    ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid := by
  intro aid ha; simpa [dagPrep_uniqAbsTargetBool, ha] using h

def dagPrep_notAbsBorrowMutTopHole : SymLoanTarget → Bool :=
  SymLoanTarget.notAbsBorrowMutTarget

theorem dagPrep_notAbsBorrowMutTopHole_eq_true {t : SymLoanTarget}
    (h : dagPrep_notAbsBorrowMutTopHole t = true) :
    ∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in) :=
  SymLoanTarget.notAbsBorrowMutTarget_iff.mp h

def dagPrep_projLoansTyEqOk (Ω : SymState) (σ : SymId) (ty_old : SymTy) : Bool :=
  Ω.abs.all fun A => A.entries.all fun e =>
    !(e.symId? == some σ && e.isActiveLoan) ||
    match e with
    | .projLoans _ ty _ => ty.eqUpToRegions ty_old
    | _ => false

/-- Extra `EvalSymVal` & public uniqueness guard ensuring a single `ReorgStep` lifts to `ReorgOneWithEnv`. -/
def dagPrep_reorgStepWithEnvOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) : ReorgStep → Bool
  | .endMutLoan (.absHole aid idx C) h_bor =>
    decide (Ω.UniqueAbsAt aid) &&
    match (SymLoanTarget.absHole aid idx C).read? Ω, h_bor.read? Ω with
    | some (.loanMut _ ty), some (.borrowMut _ v_in) =>
      v_in.isPlain && dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel 32 v_in ty
    | _, _ => false
  | .endShrLoan t | .expandSymRefShr t =>
    dagPrep_uniqAbsTargetBool Ω t
  | .expandSymTuple t =>
    dagPrep_uniqAbsTargetBool Ω t &&
    match t.read? Ω with
    | some (.sym _ (.tuple elemTys)) => elemTys.all (!·.isSlice)
    | _ => false
  | .expandSymStruct t =>
    dagPrep_uniqAbsTargetBool Ω t && dagPrep_notAbsBorrowMutTopHole t &&
    match t.read? Ω with
    | some (.sym _ (.adt id rs ts cs trs)) =>
      !(SymTy.adt id rs ts cs trs).hasBorrows &&
      match structAdtFields? krate opaqueAdts id rs ts cs trs with
      | some (_, fieldTys) => fieldTys.all (!·.isSlice)
      | none => false
    | _ => false
  | .expandSymBox t =>
    dagPrep_uniqAbsTargetBool Ω t &&
    match t.read? Ω with
    | some (.sym _ (.box innerTy)) => !innerTy.isSlice
    | _ => false
  | .expandSymBTuple t =>
    dagPrep_uniqAbsTargetBool Ω t &&
    match t.read? Ω with
    | some (.symB σ ty_old) => dagPrep_projLoansTyEqOk Ω σ ty_old
    | _ => false
  | .expandSymBStruct t =>
    dagPrep_uniqAbsTargetBool Ω t && dagPrep_notAbsBorrowMutTopHole t &&
    match t.read? Ω with
    | some (.symB σ ty_old) => dagPrep_projLoansTyEqOk Ω σ ty_old
    | _ => false
  | .expandSymBBox t =>
    dagPrep_uniqAbsTargetBool Ω t &&
    match t.read? Ω with
    | some (.symB σ ty_old) => dagPrep_projLoansTyEqOk Ω σ ty_old
    | _ => false
  | .expandSymRefMut h =>
    match h.read? Ω with
    | some (.symB σ _) => expandSymRefMutReady Ω σ
    | _ => false
  | .splitPendingMutBorrow h_loan h_bor pipeId R_reg =>
    match h_loan, h_loan.read? Ω, h_bor.read? Ω with
    | .absHole outerId _ .hole, some (.loanMut _ ty_in), some (.borrowMut _ v_inner) =>
      (boxDerefPtrPlacesInVal v_inner).isEmpty &&
      noBoxDerefIntoMutHole Ω h_bor &&
      dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel 32 v_inner ty_in &&
      (match Ω.findAbs? pipeId with
        | some A_p => R_reg.all (A_p.regions.contains ·)
        | none => false) &&
      (match Ω.findAbs? outerId with
        | some A_outer =>
          ty_in.allRegions.all fun r =>
            r == .erased || (ty_in.giveBackSlotTy? [r]).isNone ||
              A_outer.regions.contains r || R_reg.contains r
        | none => false) &&
      (match valToAbsEntries? (splitPendingByTy R_reg v_inner ty_in).1 with
        | some es => (es.flatMap symAbsOutKeysOfEntry).isEmpty
        | none => true)
    | _, _, _ => false
  | .splitPendingMutBorrowMulti h_loan h_bor targets =>
    dagPrep_targetsDisjointBool targets &&
    match h_loan, h_loan.read? Ω, h_bor.read? Ω with
    | .absHole outerId _ .hole, some (.loanMut _ ty_in), some (.borrowMut _ v_inner) =>
      (boxDerefPtrPlacesInVal v_inner).isEmpty &&
      noBoxDerefIntoMutHole Ω h_bor &&
      dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel 32 v_inner ty_in &&
      (match Ω.findAbs? outerId with
        | some A_outer =>
          ty_in.allRegions.all fun r =>
            r == .erased || (ty_in.giveBackSlotTy? [r]).isNone ||
              A_outer.regions.contains r || (targets.flatMap SplitPendingTarget.R_reg).contains r
        | none => false) &&
      (targets.all fun t =>
        match Ω.findAbs? t.pipeId with
        | some A_p => t.R_reg.all (A_p.regions.contains ·)
        | none => false) &&
      (match valToAbsEntries? (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 with
        | some es => (es.flatMap symAbsOutKeysOfEntry).isEmpty
        | none => true) &&
      match h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) with
      | some Ω₁ =>
        match h_loan.replaceWithVal? Ω₁ (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 with
        | some Ω₂ =>
          targets.all fun t =>
            t.pipeId != outerId &&
            match Ω₂.findAbs? t.pipeId with
            | some A_pipe => decide (Ω₂.UniqueAbsAt t.pipeId) && A_pipe.parents.contains outerId
            | none => false
        | none => false
      | none => false
    | _, _, _ => false
  | _ => true

/-- Check and execute a single `ReorgStep` with `ReorgOneWithEnv` compatibility. -/
def checkReorgStepWithEnv? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (step : ReorgStep) : Option SymState :=
  if dagPrep_reorgStepWithEnvOk krate opaqueAdts aliasFuel Ω step then
    applyReorgStep? krate opaqueAdts Ω step
  else none

/-- Check and execute a `List ReorgStep` trace with `ReorgWithEnv` compatibility
    (enforcing `checkBoxDerefPtrsAlive` at the end). -/
def checkReorgTraceWithEnv? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) : List ReorgStep → Option SymState
  | [] => if Ω.checkBoxDerefPtrsAlive 16 then some Ω else none
  | step :: rest =>
    (checkReorgStepWithEnv? krate opaqueAdts aliasFuel Ω step).bind
      (checkReorgTraceWithEnv? krate opaqueAdts aliasFuel · rest)

theorem checkReorgStepWithEnv?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState} {step : ReorgStep}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : checkReorgStepWithEnv? krate opaqueAdts ctx.aliasFuel Ω step = some Ω') :
    StaticLoansMono Ω Ω' ∧ ∃ xf, ReorgOneWithEnv krate opaqueAdts ctx sglob Ω Ω' xf := by
  dsimp only [checkReorgStepWithEnv?] at h
  split at h <;> try contradiction
  rename_i hok
  have hreorg := applyReorgStep?_sound h
  refine ⟨staticLoans_eq_imp_mono hreorg.staticLoans_eq, ?_⟩
  cases step with
  | endMutLoan h_loan h_bor =>
    simp only [applyReorgStep?, reorgEndMutLoan?] at h
    split at h <;> try contradiction
    rename_i ℓ ty ℓ' v_in hloan hbor
    split at h <;> try contradiction
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨rfl, hnsL⟩, hnb⟩, hns⟩, hvalid⟩, _⟩, _⟩
    split at h <;> try contradiction
    rename_i v_out hcoerce
    split at h <;> try contradiction
    rename_i Ω₁ hupd₁
    split at h <;> try contradiction
    rename_i hnbm; simp only [Bool.not_eq_true'] at hnbm
    cases h_loan with
    | symHole h₀ =>
      exact ⟨_, .endMutLoanLocal rfl hloan hbor hnsL ⟨hnb, hns⟩ hvalid hcoerce hupd₁
        (SymState.not_containsBorrowMut_of_hasBorrowMut_false hnbm) h⟩
    | absHole aid idx C =>
      simp only [dagPrep_reorgStepWithEnvOk, hloan, hbor, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hval := evalSymValFn?_spec hsglob hok.2.2
      exact ⟨_, .endMutLoanAbs (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v_in ty)
        hloan hbor hnsL ⟨hnb, hns⟩ hvalid hok.1 hok.2.1 hcoerce
        hupd₁ (SymState.not_containsBorrowMut_of_hasBorrowMut_false hnbm) h (fun env a => hval env.vals a)⟩
  | endShrLoan h_loan =>
    simp only [applyReorgStep?, reorgEndShrLoan?] at h
    split at h <;> try contradiction
    rename_i ℓ snap hloan
    split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    exact ⟨_, .endShrLoan hloan (SymState.not_containsBorrowShrRes_of_hasBorrowShrRes_false hcond.1.1)
      hcond.1.2 (dagPrep_uniqAbsTarget_of_bool hok) h⟩
  | endShrBorHole h_bor =>
    simp only [applyReorgStep?, reorgEndShrBorHole?] at h
    split at h <;> try contradiction
    rename_i hnb; simp only [Bool.or_eq_true] at hnb
    have hnb' : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false :=
      ⟨Bool.eq_false_iff.mpr fun ht => hnb (.inl ht), Bool.eq_false_iff.mpr fun ht => hnb (.inr ht)⟩
    split at h
    · rename_i ℓ ty hlook; split at h <;> try contradiction
      exact ⟨_, .endShrBorHole hlook (.inl ⟨ℓ, ty, rfl, SymState.containsLoanShr_of_hasLoanShr ‹_›, rfl⟩) hnb' h⟩
    · rename_i ℓ ty hlook; split at h <;> try contradiction
      exact ⟨_, .endShrBorHole hlook (.inr (.inl ⟨ℓ, ty, rfl, SymState.containsLoanShr_of_hasLoanShr ‹_›, rfl⟩)) hnb' h⟩
    · rename_i ty hlook
      exact ⟨_, .endShrBorHole hlook (.inr (.inr ⟨ty, rfl, rfl⟩)) hnb' h⟩
    · contradiction
  | activateResBor h_loan h_bor =>
    simp only [applyReorgStep?, reorgActivateResBor?] at h
    split at h <;> try contradiction
    rename_i hnb; simp only [Bool.or_eq_true] at hnb
    have hnSl : h_loan.insideLoanShr = false := Bool.eq_false_iff.mpr fun ht => hnb (.inl (.inl ht))
    have hnBb : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false :=
      ⟨Bool.eq_false_iff.mpr fun ht => hnb (.inl (.inr ht)), Bool.eq_false_iff.mpr fun ht => hnb (.inr ht)⟩
    split at h <;> try contradiction
    rename_i ℓ v ℓ' ty_bor hloan hbor
    split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true, beq_iff_eq] at hcond; rcases hcond with ⟨rfl, hvalid⟩
    split at h <;> try contradiction
    rename_i ty_loan v_bor hpair
    have hcompat := activateResBorPair?_spec hpair
    split at h <;> try contradiction
    rename_i Ω₁ hc₁; split at h <;> try contradiction
    rename_i Ω₂ hc₂; split at h <;> try contradiction
    rename_i hfr; simp only [Bool.not_eq_true'] at hfr
    split at h <;> try contradiction
    rename_i Ω₃ hu₁
    exact ⟨_, .activateResBor hloan hbor hcompat hnSl hnBb hvalid hc₁ hc₂
      (SymState.loanFresh_of_hasLoan_false hfr) hu₁ h⟩
  | expandSymTuple t =>
    simp only [applyReorgStep?, reorgExpandSymTuple?] at h
    split at h <;> try contradiction
    rename_i htg; simp only [Bool.and_eq_true] at htg
    split at h <;> try contradiction
    rename_i σ elemTys hlook; split at h <;> try contradiction
    rename_i hnoBor; simp only [List.all_eq_true, Bool.not_eq_true'] at hnoBor
    simp only [dagPrep_reorgStepWithEnvOk, hlook, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
    rcases hok with ⟨hokU, hnoSl⟩
    exact ⟨_, .expandSymTuple hlook (dagPrep_uniqAbsTarget_of_bool hokU)
      (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2) (fun ty hty => ⟨hnoBor ty hty, hnoSl ty hty⟩)
      (SymState.freshSymsList_length _ _) (SymState.freshSymsList_nodup _ _)
      (SymState.freshSymsList_isFresh _ _) h⟩
  | expandSymBTuple t =>
    simp only [applyReorgStep?, reorgExpandSymBTuple?] at h
    split at h <;> try contradiction
    rename_i htg; simp only [Bool.and_eq_true] at htg
    split at h <;> try contradiction
    rename_i σ elemTys hlook
    split at h <;> try contradiction
    rename_i halignB
    simp only [dagPrep_reorgStepWithEnvOk, hlook, dagPrep_projLoansTyEqOk, Bool.and_eq_true] at hok
    rcases hok with ⟨hokU, hokEq⟩
    have halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans ∧
          (SymTy.tuple ts').eqUpToRegions (.tuple elemTys) = true) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true) := by
      intro A hA e he hs ha
      have he' := List.all_eq_true.mp (List.all_eq_true.mp halignB A hA) e he
      have heqB := List.all_eq_true.mp (List.all_eq_true.mp hokEq A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at he' heqB
      cases e with
      | projLoans σ' ty R =>
        cases ty with
        | tuple ts' => exact ⟨⟨ts', rfl, rfl, heqB⟩, fun ρ hρ => List.all_eq_true.mp he' ρ hρ⟩
        | _ => cases he'
      | _ => cases he'
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hupd, rfl⟩
    exact ⟨_, .expandSymBTuple hlook (dagPrep_uniqAbsTarget_of_bool hokU)
      (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2)
      (SymState.freshSymsList_length _ _) (SymState.freshSymsList_nodup _ _)
      (SymState.freshSymsList_isFresh _ _) halign hupd⟩
  | expandSymStruct t =>
    simp only [applyReorgStep?, reorgExpandSymStruct?] at h
    split at h <;> try contradiction
    rename_i htg; simp only [Bool.and_eq_true] at htg
    split at h <;> try contradiction
    rename_i σ id rs ts cs trs hlook; split at h <;> try contradiction
    rename_i var? fieldTys hadt; split at h <;> try contradiction
    rename_i hnoBor; simp only [List.all_eq_true, Bool.not_eq_true'] at hnoBor
    simp only [dagPrep_reorgStepWithEnvOk, hlook, hadt, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
    rcases hok with ⟨⟨hokU, hokNh⟩, hadtNoBor, hnoSl⟩
    cases var? with
    | none =>
      exact ⟨_, .expandSymStruct hlook (dagPrep_uniqAbsTarget_of_bool hokU)
        ⟨SymLoanTarget.isNonTopAbsHole_iff.mp htg.2.1, dagPrep_notAbsBorrowMutTopHole_eq_true hokNh⟩ hadt
        ⟨hadtNoBor, fun ty hty => ⟨hnoBor ty hty, hnoSl ty hty⟩⟩
        (SymState.freshSymsList_length _ _) (SymState.freshSymsList_nodup _ _)
        (SymState.freshSymsList_isFresh _ _) h⟩
    | some _ =>
      exact ⟨_, .expandSymStruct hlook (dagPrep_uniqAbsTarget_of_bool hokU)
        ⟨SymLoanTarget.isNonTopAbsHole_iff.mp htg.2.1, dagPrep_notAbsBorrowMutTopHole_eq_true hokNh⟩ hadt
        ⟨hadtNoBor, fun ty hty => ⟨hnoBor ty hty, hnoSl ty hty⟩⟩
        (SymState.freshSymsList_length _ _) (SymState.freshSymsList_nodup _ _)
        (SymState.freshSymsList_isFresh _ _) h⟩
  | expandSymBStruct t =>
    simp only [applyReorgStep?, reorgExpandSymBStruct?] at h
    split at h <;> try contradiction
    rename_i htg; simp only [Bool.and_eq_true] at htg
    split at h <;> try contradiction
    rename_i σ id rs ts cs trs hlook; split at h <;> try contradiction
    rename_i var? fieldTys hadt
    split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true] at hcond
    simp only [dagPrep_reorgStepWithEnvOk, hlook, dagPrep_projLoansTyEqOk, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hokU, hokNh⟩, hokEq⟩
    have hsub : ∀ tᵢ ∈ fieldTys, ∀ ρ ∈ tᵢ.allRegions,
        ρ = .erased ∨ (SymTy.adt id rs ts cs trs).containsRegion ρ = true := by
      intro tᵢ htᵢ ρ hρ
      have hρ' := List.all_eq_true.mp (List.all_eq_true.mp hcond.1 tᵢ htᵢ) ρ hρ
      simpa [Bool.or_eq_true, beq_iff_eq] using hρ'
    have halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ id' rs' ts' cs' trs', e.ty? = some (.adt id' rs' ts' cs' trs') ∧ e.kind = .projLoans ∧
          (SymTy.adt id' rs' ts' cs' trs').eqUpToRegions (.adt id rs ts cs trs) = true) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple fieldTys).containsRegion ρ = true) := by
      intro A hA e he hs ha
      have he' := List.all_eq_true.mp (List.all_eq_true.mp hcond.2 A hA) e he
      have heqB := List.all_eq_true.mp (List.all_eq_true.mp hokEq A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at he' heqB
      cases e with
      | projLoans σ' ty R =>
        cases ty with
        | adt id' rs' ts' cs' trs' =>
          exact ⟨⟨id', rs', ts', cs', trs', rfl, rfl, heqB⟩, fun ρ hρ => List.all_eq_true.mp he' ρ hρ⟩
        | _ => cases he'
      | _ => cases he'
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hupd, rfl⟩
    cases var? with
    | none =>
      exact ⟨_, .expandSymBStruct hlook (dagPrep_uniqAbsTarget_of_bool hokU)
        ⟨SymLoanTarget.isNonTopAbsHole_iff.mp htg.2.1, dagPrep_notAbsBorrowMutTopHole_eq_true hokNh⟩ hadt
        (SymState.freshSymsList_length _ _) (SymState.freshSymsList_nodup _ _)
        (SymState.freshSymsList_isFresh _ _) hsub halign hupd⟩
    | some _ =>
      exact ⟨_, .expandSymBStruct hlook (dagPrep_uniqAbsTarget_of_bool hokU)
        ⟨SymLoanTarget.isNonTopAbsHole_iff.mp htg.2.1, dagPrep_notAbsBorrowMutTopHole_eq_true hokNh⟩ hadt
        (SymState.freshSymsList_length _ _) (SymState.freshSymsList_nodup _ _)
        (SymState.freshSymsList_isFresh _ _) hsub halign hupd⟩
  | expandSymBox t =>
    simp only [applyReorgStep?, reorgExpandSymBox?] at h
    split at h <;> try contradiction
    rename_i htg; simp only [Bool.and_eq_true] at htg
    split at h <;> try contradiction
    rename_i σ innerTy hlook; split at h <;> try contradiction
    rename_i hnoBor; simp only [Bool.not_eq_true'] at hnoBor
    simp only [dagPrep_reorgStepWithEnvOk, hlook, Bool.and_eq_true, Bool.not_eq_true'] at hok
    rcases hok with ⟨hokU, hnoSl⟩
    exact ⟨_, .expandSymBox hlook (dagPrep_uniqAbsTarget_of_bool hokU)
      (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2) ⟨hnoBor, hnoSl⟩ Ω.freshSym_isFresh h⟩
  | expandSymBBox t =>
    simp only [applyReorgStep?, reorgExpandSymBBox?] at h
    split at h <;> try contradiction
    rename_i htg; simp only [Bool.and_eq_true] at htg
    split at h <;> try contradiction
    rename_i σ innerTy hlook
    split at h <;> try contradiction
    rename_i halignB
    simp only [dagPrep_reorgStepWithEnvOk, hlook, dagPrep_projLoansTyEqOk, Bool.and_eq_true] at hok
    rcases hok with ⟨hokU, hokEq⟩
    have halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans ∧
          (SymTy.box bt).eqUpToRegions (.box innerTy) = true) ∧
        (∀ ρ ∈ e.regions, innerTy.containsRegion ρ = true) := by
      intro A hA e he hs ha
      have he' := List.all_eq_true.mp (List.all_eq_true.mp halignB A hA) e he
      have heqB := List.all_eq_true.mp (List.all_eq_true.mp hokEq A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at he' heqB
      cases e with
      | projLoans σ' ty R =>
        cases ty with
        | box bt => exact ⟨⟨bt, rfl, rfl, heqB⟩, fun ρ hρ => List.all_eq_true.mp he' ρ hρ⟩
        | _ => cases he'
      | _ => cases he'
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hupd, rfl⟩
    exact ⟨_, .expandSymBBox hlook (dagPrep_uniqAbsTarget_of_bool hokU)
      (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2) Ω.freshSym_isFresh halign hupd⟩
  | expandSymRefMut h_hole =>
    simp only [applyReorgStep?, reorgExpandSymRefMut?] at h
    split at h <;> try contradiction
    rename_i hns; split at h <;> try contradiction
    rename_i σ ρ innerTy hlook; split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hcond
    simp only [dagPrep_reorgStepWithEnvOk, hlook] at hok
    have hinnerRegs : ∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ := fun r hr => by
      simpa [Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp hcond.2 r hr
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hupd, rfl⟩
    exact ⟨_, .expandSymRefMut hlook (Bool.eq_false_iff.mpr hns) hcond.1.1 hcond.1.2 hinnerRegs
      Ω.freshLoan_isFresh Ω.freshSym_isFresh Ω.freshAbsId_isFresh hupd hok⟩
  | expandSymRefShr t =>
    simp only [applyReorgStep?, reorgExpandSymRefShr?] at h
    split at h <;> try contradiction
    rename_i htg; simp only [Bool.and_eq_true] at htg
    split at h <;> try contradiction
    rename_i σ ρ innerTy hlook; split at h <;> try contradiction
    rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hcond
    have halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∀ ρ' ∈ e.regions, ρ' = ρ ∨ innerTy.containsRegion ρ' = true) ∧
        (∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared)) := by
      intro A hA e he hs ha
      have he' := List.all_eq_true.mp (List.all_eq_true.mp hcond.2 A hA) e he
      simp only [hs, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
        Bool.and_eq_true] at he'
      refine ⟨fun ρ' hρ' => by simpa [Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp he'.1 ρ' hρ', ?_⟩
      cases hty : e.ty? with
      | none => simp [hty] at he'
      | some ty₀ =>
        cases ty₀ with
        | ref ρ₀ inner₀ rk =>
          cases rk with
          | Shared => exact ⟨ρ₀, inner₀, rfl⟩
          | Mut => simp [hty] at he'
        | _ => simp [hty] at he'
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hupd, rfl⟩
    exact ⟨_, .expandSymRefShr hlook (dagPrep_uniqAbsTarget_of_bool hok)
      (SymLoanTarget.isNonTopAbsHole_iff.mp htg.2) ⟨hcond.1.1.1, hcond.1.1.2⟩ hcond.1.2 halign
      Ω.freshLoan_isFresh Ω.freshSym_isFresh Ω.freshAbsId_isFresh hupd⟩
  | splitPendingMutBorrow h_loan h_bor pipeId R_reg =>
    simp only [applyReorgStep?, reorgSplitPendingMutBorrow?] at h
    cases h_loan with
    | symHole _ => simp at h
    | absHole oId i C =>
      cases C with
      | hole =>
        simp only [dagPrep_reorgStepWithEnvOk] at hok
        dsimp only at h
        cases hl : (SymLoanTarget.absHole oId i .hole).read? Ω <;> simp only [hl] at h <;> try contradiction
        rename_i v_l; cases v_l <;> try simp only at h <;> try contradiction
        cases hb : h_bor.read? Ω <;> simp only [hb] at h <;> try contradiction
        rename_i v_b; cases v_b <;> try (simp only at h; contradiction)
        rename_i ℓ_l ty_l ℓ_b v_in_b
        rw [hl, hb] at hok
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨⟨⟨⟨hnbp, hnoInto⟩, hcan⟩, hpr_b⟩, hcov_b⟩, hvo_ok⟩
        have hval := evalSymValFn?_spec hsglob hcan
        have hpipe_regs : ∃ A_p, Ω.findAbs? pipeId = some A_p ∧ ∀ r ∈ R_reg, r ∈ A_p.regions := by
          cases hfp : Ω.findAbs? pipeId with
          | none => simp [hfp] at hpr_b
          | some Ap =>
            simp only [hfp, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpr_b
            exact ⟨Ap, rfl, hpr_b⟩
        have hcover_regs : ∃ A_outer, Ω.findAbs? oId = some A_outer ∧
            ∀ r ∈ ty_l.allRegions, r ≠ .erased → (ty_l.giveBackSlotTy? [r]).isSome →
              r ∈ A_outer.regions ++ R_reg := by
          cases hfo : Ω.findAbs? oId with
          | none => simp [hfo] at hcov_b
          | some Ao =>
            refine ⟨Ao, rfl, fun r hr hner hgb => ?_⟩
            simp only [hfo, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
              List.contains_eq_mem, decide_eq_true_eq] at hcov_b
            rcases hcov_b r hr with ((rfl | hnone) | hinA) | hinR
            · exact False.elim (hner rfl)
            · simp [hnone] at hgb
            · exact List.mem_append.mpr (Or.inl hinA)
            · exact List.mem_append.mpr (Or.inr hinR)
        dsimp only at h
        split at h
        · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc
          rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne', rfl⟩, huO⟩, hnb⟩, hns⟩, hbt⟩, hfm⟩, hv⟩, hok'⟩, hnd⟩, hner⟩, huniqPipeReg⟩
          have hner' : .erased ∉ R_reg := fun hm => by rw [List.contains_iff_mem.mpr hm] at hner; cases hner
          split at h <;> try contradiction
          rename_i Ω₁' hu₁; split at h <;> try contradiction
          rename_i hnbm'; simp only [Bool.not_eq_true'] at hnbm'
          split at h <;> try contradiction
          rename_i Ω₂' hu₂; split at h <;> try contradiction
          rename_i Ap hAp; split at h <;> try contradiction
          rename_i hc₂; simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hc₂
          injection h with hEq; subst hEq
          exact ⟨_, .splitPendingMutBorrow (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v_in_b ty_l)
            hne' hl huO hb ⟨hnb, hns⟩ ⟨hbt, hfm⟩ ⟨hv, hnbp, hnoInto⟩ hok' ⟨hnd, hner'⟩ hu₁
            (SymState.not_containsBorrowMut_of_hasBorrowMut_false hnbm') hu₂ hAp hc₂.1 hc₂.2
            (fun r hr => beq_iff_eq.mpr (huniqPipeReg r hr)) hpipe_regs hcover_regs
            (fun outerEs hve => List.isEmpty_iff.mp (by simpa [hve] using hvo_ok))
            (fun env a => hval env.vals a)⟩
        · contradiction
      | _ => simp at h
  | splitPendingMutBorrowMulti h_loan h_bor targets =>
    simp only [applyReorgStep?, reorgSplitPendingMutBorrowMulti?] at h
    cases h_loan with
    | symHole _ => simp at h
    | absHole oId i C =>
      cases C with
      | hole =>
        simp only [dagPrep_reorgStepWithEnvOk] at hok
        dsimp only at h
        cases hl : (SymLoanTarget.absHole oId i .hole).read? Ω <;> simp only [hl] at h <;> try contradiction
        rename_i v_l; cases v_l <;> try simp only at h <;> try contradiction
        cases hb : h_bor.read? Ω <;> simp only [hb] at h <;> try contradiction
        rename_i v_b; cases v_b <;> try (simp only at h; contradiction)
        rename_i ℓ_l ty_l ℓ_b v_in_b
        simp only [hl, hb, Bool.and_eq_true] at hok
        rcases hok with ⟨hdisjOk, ⟨⟨⟨⟨⟨⟨hnbp, hnoInto⟩, hcan⟩, hcov_b⟩, hpr_b⟩, hvo_ok⟩, hpipesOk⟩⟩
        have hval := evalSymValFn?_spec hsglob hcan
        have hpipe_regs : ∀ t ∈ targets, ∃ A_p, Ω.findAbs? t.pipeId = some A_p ∧ ∀ r ∈ t.R_reg, r ∈ A_p.regions := by
          intro t ht
          have ht' := List.all_eq_true.mp hpr_b t ht
          cases hfp : Ω.findAbs? t.pipeId with
          | none => simp [hfp] at ht'
          | some Ap =>
            simp only [hfp, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at ht'
            exact ⟨Ap, rfl, ht'⟩
        have hcover_regs : ∃ A_outer, Ω.findAbs? oId = some A_outer ∧
            ∀ r ∈ ty_l.allRegions, r ≠ .erased → (ty_l.giveBackSlotTy? [r]).isSome →
              r ∈ A_outer.regions ++ targets.flatMap SplitPendingTarget.R_reg := by
          cases hfo : Ω.findAbs? oId with
          | none => simp [hfo] at hcov_b
          | some Ao =>
            refine ⟨Ao, rfl, fun r hr hner hgb => ?_⟩
            simp only [hfo, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
              List.contains_eq_mem, decide_eq_true_eq] at hcov_b
            rcases hcov_b r hr with ((rfl | hnone) | hinA) | hinR
            · exact False.elim (hner rfl)
            · simp [hnone] at hgb
            · exact List.mem_append.mpr (Or.inl hinA)
            · exact List.mem_append.mpr (Or.inr hinR)
        dsimp only at h
        split at h
        · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc
          rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hnd⟩, _⟩, htreg⟩, rfl⟩, huO⟩, hnb⟩, hns⟩, hbt⟩, hnm⟩, hv⟩, hok'⟩, hnoov⟩, huniqPipeReg⟩
          have htreg' : ∀ t ∈ targets, t.R_reg.Nodup ∧ .erased ∉ t.R_reg := fun t ht => by
            have h' := htreg t ht
            exact ⟨h'.1, fun hm => by rw [List.contains_iff_mem.mpr hm] at h'; cases h'.2⟩
          split at h <;> try contradiction
          rename_i Ω₁' hu₁; split at h <;> try contradiction
          rename_i hnbm'; simp only [Bool.not_eq_true'] at hnbm'
          split at h <;> try contradiction
          rename_i Ω₂' hu₂; split at h <;> try contradiction
          injection h with hEq; subst hEq
          simp only [hu₁, hu₂, List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at hpipesOk
          have hps : (∀ t ∈ targets, oId ≠ t.pipeId) ∧
              (∀ t ∈ targets, ∃ A_pipe, Ω₂'.findAbs? t.pipeId = some A_pipe ∧ Ω₂'.UniqueAbsAt t.pipeId ∧ oId ∈ A_pipe.parents) := by
            refine ⟨fun t ht he => (hpipesOk t ht).1 he.symm, fun t ht => ?_⟩
            have ht' := (hpipesOk t ht).2
            cases hf : Ω₂'.findAbs? t.pipeId with
            | none => simp [hf] at ht'
            | some Ap =>
              simp only [hf, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at ht'
              exact ⟨Ap, rfl, ht'.1, ht'.2⟩
          exact ⟨_, .splitPendingMutBorrowMulti
            (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v_in_b ty_l)
            (fun hn => by simp [hn] at hne) hnd (dagPrep_targetsDisjoint_of_bool hdisjOk) htreg' hps.1 hl huO hb ⟨hnb, hns⟩ ⟨hbt, hnm⟩
            ⟨hv, hnbp, hnoInto⟩ hok' hnoov hu₁ (SymState.not_containsBorrowMut_of_hasBorrowMut_false hnbm') hu₂ hps.2
            (fun t ht r hr => beq_iff_eq.mpr (huniqPipeReg t ht r hr)) hpipe_regs hcover_regs
            (fun outerEs hve => List.isEmpty_iff.mp (by simpa [hve] using hvo_ok))
            (fun env a => hval env.vals a)⟩
        · contradiction
      | _ => simp at h
  | endAbsFlat aid =>
    simp only [applyReorgStep?, reorgEndAbsFlat?] at h
    split at h <;> try contradiction
    rename_i A hA; split at h <;> try contradiction
    rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at hc
    obtain ⟨outSyms, projLinks, hsyms⟩ := dagPrep_releaseAbsEntriesSyms?_sound h
    exact ⟨_, .endAbsFlat hA hc.1.1 hc.1.2 hc.2 hsyms⟩
  | endAbsDag aid =>
    simp only [applyReorgStep?, reorgEndAbsDag?] at h
    split at h <;> try contradiction
    rename_i A hA; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω_mid, hrel, rfl⟩
    obtain ⟨outSyms, projLinks, hsyms⟩ := dagPrep_releaseAbsEntriesSyms?_sound hrel
    exact ⟨_, .endAbsDag hA hc.1 hc.2 hsyms⟩

theorem checkReorgTraceWithEnv?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState} {tr : List ReorgStep}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω tr = some Ω') :
    StaticLoansMono Ω Ω' ∧ ∃ xf, ReorgWithEnv krate opaqueAdts ctx sglob Ω Ω' xf := by
  induction tr generalizing Ω with
  | nil =>
    simp only [checkReorgTraceWithEnv?] at h
    split at h <;> try contradiction
    rename_i hal
    simp only [Option.some.injEq] at h; subst h
    exact ⟨StaticLoansMono.refl Ω, _, .nil Ω (SymState.checkBoxDerefPtrsAlive_sound hal)⟩
  | cons step rest ih =>
    simp only [checkReorgTraceWithEnv?, Option.bind_eq_some_iff] at h
    rcases h with ⟨Ω₁, hstep, hrest⟩
    obtain ⟨hmono1, xf₁, hs₁⟩ := checkReorgStepWithEnv?_sound hsglob hstep
    obtain ⟨hmono2, xf₂, hs₂⟩ := ih (StaticGlobalSigValid.mono hsglob hmono1) hrest
    exact ⟨hmono1.trans hmono2, _, .cons hs₁ hs₂⟩

def dagPrep_findSymBTyInVal? (σ : SymId) : Nat → SymVal → Option SymTy
  | 0, _ => none
  | fuel' + 1, v =>
    match v with
    | .symB σ' ty => if σ' == σ then some ty else none
    | .box inner | .borrowMut _ inner | .loanShr _ inner => dagPrep_findSymBTyInVal? σ fuel' inner
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
      fs.findSome? (dagPrep_findSymBTyInVal? σ fuel')
    | _ => none

private theorem dagPrep_findSymBTyInVal?_spec {σ : SymId} :
    ∀ (fuel : Nat) (v : SymVal) {ty : SymTy},
      dagPrep_findSymBTyInVal? σ fuel v = some ty → v = .symB σ ty ∨ v.containsSymB σ = true
  | 0, _, _, h => by simp [dagPrep_findSymBTyInVal?] at h
  | fuel' + 1, v, ty, h => by
    cases v with
    | symB σ' ty' =>
      simp only [dagPrep_findSymBTyInVal?] at h
      split at h <;> try contradiction
      rename_i heq; simp only [beq_iff_eq] at heq; subst heq
      simp only [Option.some.injEq] at h; subst h
      exact .inl rfl
    | box inner =>
      simp only [dagPrep_findSymBTyInVal?] at h
      rcases dagPrep_findSymBTyInVal?_spec fuel' inner h with rfl | hcb
      · exact .inr (by simp [SymVal.containsSymB])
      · exact .inr (by simpa [SymVal.containsSymB] using hcb)
    | borrowMut ℓ inner =>
      simp only [dagPrep_findSymBTyInVal?] at h
      rcases dagPrep_findSymBTyInVal?_spec fuel' inner h with rfl | hcb
      · exact .inr (by simp [SymVal.containsSymB])
      · exact .inr (by simpa [SymVal.containsSymB] using hcb)
    | loanShr ℓ inner =>
      simp only [dagPrep_findSymBTyInVal?] at h
      rcases dagPrep_findSymBTyInVal?_spec fuel' inner h with rfl | hcb
      · exact .inr (by simp [SymVal.containsSymB])
      · exact .inr (by simpa [SymVal.containsSymB] using hcb)
    | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
      simp only [dagPrep_findSymBTyInVal?] at h
      obtain ⟨f, hf, hcf⟩ := dagPrep_findSome?_mem h
      have ihf := dagPrep_findSymBTyInVal?_spec fuel' f hcf
      refine .inr ?_
      simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      refine ⟨f, hf, ?_⟩
      rcases ihf with rfl | hcb
      · simp [SymVal.containsSymB]
      · exact hcb
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
    | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
      simp [dagPrep_findSymBTyInVal?] at h

def dagPrep_findSymBTy? (Ω : SymState) (σ : SymId) : Option SymTy :=
  (Ω.locals.toList.findSome? fun (_, s) =>
    match s with | .dead _ => none | .live v => dagPrep_findSymBTyInVal? σ 32 v).orElse fun _ =>
    Ω.anons.toList.findSome? fun (_, v) => dagPrep_findSymBTyInVal? σ 32 v

theorem dagPrep_findSymBTy?_spec {Ω : SymState} {σ : SymId} {ty : SymTy}
    (h : dagPrep_findSymBTy? Ω σ = some ty) : Ω.hasSymBAt σ ty := by
  dsimp only [dagPrep_findSymBTy?] at h
  cases hloc : Ω.locals.toList.findSome? (fun p =>
      match p.2 with | .dead _ => none | .live v => dagPrep_findSymBTyInVal? σ 32 v) with
  | some ty' =>
    rw [hloc] at h; simp only [Option.orElse_some, Option.some.injEq] at h; subst h
    obtain ⟨⟨x, s⟩, hm, hs⟩ := dagPrep_findSome?_mem hloc
    cases s with
    | dead _ => simp at hs
    | live v =>
      exact .inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm,
        dagPrep_findSymBTyInVal?_spec 32 v hs⟩
  | none =>
    rw [hloc] at h; simp only [Option.orElse_none] at h
    obtain ⟨⟨u, v⟩, hm, hs⟩ := dagPrep_findSome?_mem h
    exact .inr ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm,
      dagPrep_findSymBTyInVal?_spec 32 v hs⟩

def dagPrep_toAbsBackSyncRem? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (Ω : SymState) (aliasFuel : Nat) :
    Nat → SymVal → List (List AbsProjEntry) → Option (List (List AbsProjEntry))
  | 0, _, _ => none
  | fuel' + 1, v, esL =>
    match v with
    | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _
    | .bot _ | .sym _ _ | .ignored _ | .borrowFake _ => some esL
    | .borrowRes _ _ => none
    | .loanShr _ snap =>
      if snap.hasMutOrResBorrows || !snap.hasNoSymB then none
      else match esL with | _ :: rest => some rest | [] => none
    | .borrowShr _ _ | .loanMut _ _ | .symB _ _ =>
      match esL with | _ :: rest => some rest | [] => none
    | .box inner => dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω aliasFuel fuel' inner esL
    | .borrowMut _ inner =>
      match esL with
      | (.borrowMut _ (.ignored ty) :: subEntries) :: rest =>
        if inner.hasNoLoansOrBorrows then
          if (boxDerefPtrPlacesInVal inner).isEmpty &&
             dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel 32 inner ty then some rest else none
        else match inner with
        | .loanMut _ ty' => if ty' == ty then some rest else none
        | .borrowMut ℓ_in _ =>
          match ty.stripPatterns, subEntries with
          | .ref _ τ_o .Mut, .borrowMut ℓ_in' (.ignored ty_in) :: _ =>
            if ℓ_in' == ℓ_in && (ty_in.eraseSlotTy == τ_o.eraseSlotTy) then
              match dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω aliasFuel fuel' inner [subEntries] with
              | some [] => some rest
              | _ => none
            else none
          | _, _ => none
        | _ => none
      | _ => none
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
      fs.foldlM (fun acc f => dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω aliasFuel fuel' f acc) esL

private theorem dagPrep_toAbs_nil_of_hasNoLB {krate : Crate} {opaqueAdts : List TypeDeclId} :
    ∀ (v : SymVal) (As : List RegionAbs),
      v.hasNoLoansOrBorrows = true → ToAbs krate opaqueAdts v As → As = [] := by
  intro v
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ =>
    intro As _ hto
    cases hto with
    | empty _ => rfl
    | container hfs _ => rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | borrowMut _ _ | loanMut _ _ | loanShr _ _ | borrowShr _ _
  | borrowRes _ _ | borrowFake _ | symB _ _ =>
    intro As hp _; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at hp
  | box inner ih =>
    intro As hp hto
    have hp' : inner.hasNoLoansOrBorrows = true := by
      simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hp
    cases hto with
    | empty _ => rfl
    | container hfs _ => rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | box hinner => exact ih _ hp' hinner
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro As hp hto
    cases hto with
    | empty _ => rfl
    | container hfs hlist =>
      have hp' : ∀ f ∈ fs, f.hasNoLoansOrBorrows = true := by
        intro f hf
        simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows,
          Bool.and_eq_true, Bool.not_eq_true'] at hp
        have h1 : f.hasLoans = false := by
          cases hfl : f.hasLoans with
          | false => rfl
          | true =>
            have hany : (fs.attach.any fun x => x.val.hasLoans) = true :=
              List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hfl⟩
            rw [hany] at hp; cases hp.1
        have h2 : f.hasBorrows = false := by
          cases hfb : f.hasBorrows with
          | false => rfl
          | true =>
            have hany : (fs.attach.any fun x => x.val.hasBorrows) = true :=
              List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hfb⟩
            rw [hany] at hp; cases hp.2
        simp [SymVal.hasNoLoansOrBorrows, h1, h2]
      clear hp
      have hfseq : ∀ {xs : List SymVal} {AsL : List RegionAbs},
          (∀ f ∈ xs, ∀ As', f.hasNoLoansOrBorrows = true → ToAbs krate opaqueAdts f As' → As' = []) →
          (∀ f ∈ xs, f.hasNoLoansOrBorrows = true) →
          ToAbsList krate opaqueAdts xs AsL → AsL = [] := by
        intro xs
        induction xs with
        | nil => intro AsL _ _ hl; cases hl; rfl
        | cons x xs' ihL =>
          intro AsL ihX hpX hl
          cases hl with
          | cons hd tl _ =>
            rw [ihX x (.head _) _ (hpX x (.head _)) hd,
                ihL (fun g hg => ihX g (.tail _ hg)) (fun g hg => hpX g (.tail _ hg)) tl]
            rfl
      rcases hfs with heq | ⟨_, _, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        (cases heq <;> exact hfseq ih hp' hlist)

private theorem dagPrep_toAbsBackSyncRem?_plain {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω : SymState} {aliasFuel : Nat} :
    ∀ (fuel : Nat) (v : SymVal) (esL rest : List (List AbsProjEntry)),
      v.hasNoLoansOrBorrows = true →
      dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω aliasFuel fuel v esL = some rest →
      rest = esL
  | 0, _, _, _, _, h => by simp [dagPrep_toAbsBackSyncRem?] at h
  | fuel' + 1, v, esL, rest, hp, h => by
    cases v with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ =>
      simp [dagPrep_toAbsBackSyncRem?] at h; exact h.symm
    | borrowMut _ _ | loanMut _ _ | loanShr _ _ | borrowShr _ _
    | borrowRes _ _ | borrowFake _ | symB _ _ =>
      simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at hp
    | box inner =>
      have hp' : inner.hasNoLoansOrBorrows = true := by
        simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hp
      exact dagPrep_toAbsBackSyncRem?_plain fuel' inner esL rest hp' h
    | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
      simp only [dagPrep_toAbsBackSyncRem?] at h
      have hp' : ∀ f ∈ fs, f.hasNoLoansOrBorrows = true := by
        intro f hf
        simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows,
          Bool.and_eq_true, Bool.not_eq_true'] at hp
        have h1 : f.hasLoans = false := by
          cases hfl : f.hasLoans with
          | false => rfl
          | true =>
            have hany : (fs.attach.any fun x => x.val.hasLoans) = true :=
              List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hfl⟩
            rw [hany] at hp; cases hp.1
        have h2 : f.hasBorrows = false := by
          cases hfb : f.hasBorrows with
          | false => rfl
          | true =>
            have hany : (fs.attach.any fun x => x.val.hasBorrows) = true :=
              List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach _ _, hfb⟩
            rw [hany] at hp; cases hp.2
        simp [SymVal.hasNoLoansOrBorrows, h1, h2]
      clear hp
      induction fs generalizing esL rest with
      | nil => simp only [List.foldlM_nil, pure, Option.some.injEq] at h; exact h.symm
      | cons f fs' ihL =>
        rw [List.foldlM_cons] at h; dsimp only [bind, Option.bind] at h
        cases hm : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω aliasFuel fuel' f esL <;>
          simp only [hm] at h <;> try contradiction
        rename_i mid
        exact (ihL mid rest h (fun g hg => hp' g (.tail _ hg))).trans
          (dagPrep_toAbsBackSyncRem?_plain fuel' f esL mid (hp' f (.head _)) hm)

/-- Extra guards ensuring a `StateRelStep` lifts to `StateRelStepWithEnv`. -/
def dagPrep_stateRelStepWithEnvOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (Ω : SymState) : StateRelStep → Bool
  | .freshMutLoanAbs h ℓ_new _ _ ty? =>
    match h.read? Ω with
    | some v =>
      match ty?.orElse (fun _ => v.ty?) with
      | some ty =>
        (boxDerefPtrPlacesInVal v).isEmpty &&
        dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel 32 v ty &&
        fdHoleMatchesStaticTy krate aliasFuel fd h ty &&
        match h.write? Ω (.loanMut ℓ_new ty) with
        | some Ω₁ => Ω₁.checkBoxDerefPtrsAlive 16
        | none => false
      | none => false
    | none => false
  | .weakenToBot h ty =>
    match applyStateRelStep? krate opaqueAdts Ω (.weakenToBot h ty) with
    | some Ω' =>
      Ω'.checkBoxDerefPtrsAlive 16 &&
      match h with
      | .localHole _ C => C.hasNoSlice
      | .anonHole _ C => match C with | .hole => true | _ => false
    | none => false
  | .moveToAnon h u ty =>
    match applyStateRelStep? krate opaqueAdts Ω (.moveToAnon h u ty) with
    | some Ω' =>
      Ω'.checkBoxDerefPtrsAlive 16 &&
      match h.read? Ω with
      | some v =>
        !v.hasLoans && (mutBorrowsInVal v).all Ω.hasLoanMut &&
        match h with
        | .localHole _ C =>
          C.hasNoSlice &&
          (match C with | .hole => true | _ => (boxDerefPtrPlacesInVal v).isEmpty) &&
          ((mutBorrowsInVal v).isEmpty || (v.isMoveToAnonModeBOk && ty.isMoveToAnonModeBTy))
        | .anonHole _ C => match C with | .hole => true | _ => false
      | none => false
    | none => false
  | .freshSharedBorrow h ℓ _ ty =>
    !h.insideLoanShr &&
    match h.read? Ω with
    | some (.loanShr ℓ' snap) =>
      ℓ' == ℓ && dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel 32 snap ty
    | _ => false
  | .freshSharedLoan h ℓ_new =>
    h.isLocal && h.ctx.hasNoSlice &&
    match h.read? Ω with
    | some v =>
      (mutBorrowsInVal v).all Ω.hasLoanMut &&
      match h.write? Ω (.loanShr ℓ_new v) with
      | some Ω' => Ω'.checkBoxDerefPtrsAlive 16
      | none => false
    | none => false
  | .valToSym h σ ty =>
    match h.read? Ω with
    | some v =>
      (boxDerefPtrPlacesInVal v).isEmpty &&
      dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel 32 v ty &&
      fdHoleMatchesStaticTy krate aliasFuel fd h ty &&
      (!h.insideLoanShr || (match v with | .sym _ ty' => ty' == ty && !ty.isSlice | _ => false)) &&
      match h.write? Ω (.sym σ ty) with
      | some Ω' => Ω'.checkBoxDerefPtrsAlive 16
      | none => false
    | none => false
  | .valToSymB h σ ty aid _ =>
    ty.allRegions.all (· != .erased) &&
    match h.read? Ω with
    | some v =>
      (boxDerefPtrPlacesInVal v).isEmpty &&
      dagPrep_canEvalFn krate opaqueAdts Ω aliasFuel 32 v ty &&
      fdHoleMatchesStaticTy krate aliasFuel fd h ty &&
      (mutBorrowsInVal v).all Ω.hasLoanMut &&
      match toAbs? krate opaqueAdts (aid + 1) [] v (some ty), h.write? Ω (.symB σ ty) with
      | some (As, _), some Ω_mid => Ω_mid.checkBoxDerefPtrsAlive 16 && absListLoanCompat Ω_mid As
      | _, _ => false
    | none => false
  | .substSymB _ σ_old => (dagPrep_findSymBTy? Ω σ_old).isSome
  | .anonToAbs u aidBase regions =>
    match Ω.getAnon? u with
    | some v =>
      (boxDerefPtrPlacesInVal v).isEmpty &&
      match toAbs? krate opaqueAdts aidBase regions v none with
      | some (As, _) =>
        (dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω aliasFuel 32 v (As.map RegionAbs.entries)).isSome &&
        absListLoanCompat ((Ω.eraseAnon u).pushAbsList As) As
      | none => false
    | none => false
  | .borToAbs h aidBase regions ty =>
    match h.read? Ω with
    | some v =>
      (boxDerefPtrPlacesInVal v).isEmpty &&
      fdHoleMatchesStaticTy krate aliasFuel fd h ty &&
      (mutBorrowsInVal v).all Ω.hasLoanMut &&
      match toAbs? krate opaqueAdts aidBase regions v (some ty), h.write? Ω (.bot ty) with
      | some (As, _), some Ω₁ =>
        Ω₁.checkBoxDerefPtrsAlive 16 &&
        (dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω aliasFuel 32 v (As.map RegionAbs.entries)).isSome &&
        absListLoanCompat (Ω₁.pushAbsList As) As
      | _, _ => false
    | none => false
  | .reborrowMutBorAbs h _ _ _ ty? =>
    match h.read? Ω with
    | some (.borrowMut ℓ₀ v) =>
      Ω.hasLoanMut ℓ₀ &&
      match ty?.orElse (fun _ => v.ty?) with
      | some ty => loanMutEraseTyCompat Ω ℓ₀ ty
      | none => false
    | _ => false
  | .mergeAbs aid₁ aid₂ newAid =>
    match Ω.findAbs? aid₁, Ω.findAbs? aid₂,
        applyStateRelStep? krate opaqueAdts Ω (.mergeAbs aid₁ aid₂ newAid) with
    | some A₁, some A₂, some Ω' =>
      match Ω'.findAbs? newAid with
      | some A_m =>
        noSelfProjConflict A_m && noOrphanNestedMutCancel Ω A₁ A₂ A_m &&
        noCrossWireMerge Ω A₁ A₂ && !(!A₁.canEnd && !A₂.canEnd) &&
        (A₁.canEnd || (newAid == A₁.id && A₂.parents.isEmpty && Ω.abs.all (fun B => !B.parents.contains A₂.id))) &&
        (A₂.canEnd || (newAid == A₂.id && A₁.parents.isEmpty && Ω.abs.all (fun B => !B.parents.contains A₁.id))) &&
        noDualNestedMutBorPostCancel Ω A₁ A₂
      | none => false
    | _, _, _ => false
  | .mergeParentChild aid₁ aid₂ newAid =>
    match Ω.findAbs? aid₁, Ω.findAbs? aid₂,
        applyStateRelStep? krate opaqueAdts Ω (.mergeParentChild aid₁ aid₂ newAid) with
    | some A₁, some A₂, some Ω' =>
      match Ω'.findAbs? newAid with
      | some A_m => noSelfProjConflict A_m && noUnsplitParentNestedFor A₁.regions A₂ &&
          noOrphanNestedMutCancel Ω A₁ A₂ A_m && A₂.canEnd &&
          noCrossWireMerge Ω A₁ A₂ && !(!A₁.canEnd && !A₂.canEnd) &&
          (A₁.canEnd || (newAid == A₁.id && A₂.parents.isEmpty && Ω.abs.all (fun B => !B.parents.contains A₂.id))) &&
          (A₂.canEnd || (newAid == A₂.id && A₁.parents.isEmpty && Ω.abs.all (fun B => !B.parents.contains A₁.id))) &&
          noDualNestedMutBorPostCancel Ω A₁ A₂
      | none => false
    | _, _, _ => false
  | .splitProjTuple aid idx =>
    match applyStateRelStep? krate opaqueAdts Ω (.splitProjTuple aid idx) with
    | some Ω' => checkProjSlotTyCoherent Ω'
    | none => false
  | .splitProjAdt aid idx =>
    match applyStateRelStep? krate opaqueAdts Ω (.splitProjAdt aid idx) with
    | some Ω' => checkProjSlotTyCoherent Ω'
    | none => false
  | _ => true

/-- Check and execute a single `StateRelStep` with `StateRelStepWithEnv` compatibility. -/
def checkStateRelStepWithEnv? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (Ω : SymState) (step : StateRelStep) : Option SymState :=
  if dagPrep_stateRelStepWithEnvOk krate opaqueAdts aliasFuel fd Ω step then
    applyStateRelStep? krate opaqueAdts Ω step
  else none

/-- Check and execute a `List StateRelStep` trace with `StateRelWithEnv` compatibility
    (enforcing `checkBoxDerefPtrsAlive` at the end). -/
def checkStateRelTraceWithEnv? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (Ω : SymState) : List StateRelStep → Option SymState
  | [] => if Ω.checkBoxDerefPtrsAlive 16 then some Ω else none
  | step :: rest =>
    (checkStateRelStepWithEnv? krate opaqueAdts aliasFuel fd Ω step).bind
      (checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd · rest)

theorem dagPrep_valToSym_inShr_sound {h : SymHole} {v : SymVal} {ty : SymTy}
    (hok : (!h.insideLoanShr || (match v with | .sym _ ty' => ty' == ty && !ty.isSlice | _ => false)) = true) :
    h.insideLoanShr = false ∨ ∃ σ_cur, v = .sym σ_cur ty ∧ ty.isSlice = false := by
  cases hin : h.insideLoanShr with
  | false => exact .inl rfl
  | true =>
    rw [hin] at hok; cases v <;> simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true'] at hok <;> try contradiction
    exact .inr ⟨_, congrArg (SymVal.sym _) hok.1, hok.2⟩

theorem dagPrep_stateRelStepRel_staticLoans_eq {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {step : StateRelStep} (h : StateRelStepRel krate opaqueAdts Ω step Ω') :
    Ω'.staticLoans = Ω.staticLoans := by
  cases h <;> first
    | rfl
    | (subst_vars; rfl)
    | (have hs := SymHole.write?_staticLoans_eq ‹_›; exact hs)

theorem dagPrep_toAbsBackSyncRem?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob) :
    ∀ (fuel : Nat) (v : SymVal) (As₁ : List RegionAbs) (es₂ rest : List (List AbsProjEntry)),
      ToAbs krate opaqueAdts v As₁ →
      dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel v
        (As₁.map RegionAbs.entries ++ es₂) = some rest →
      rest = es₂ ∧ ∃ xf, ToAbsBackSync krate opaqueAdts ctx sglob Ω v As₁ xf
  | 0, _, _, _, _, _, h => by simp [dagPrep_toAbsBackSyncRem?] at h
  | fuel' + 1, v, As₁, es₂, rest, hto, hok => by
    cases hto with
    | empty hplain =>
      simp only [List.map_nil, List.nil_append] at hok
      exact ⟨dagPrep_toAbsBackSyncRem?_plain (fuel' + 1) _ es₂ rest hplain hok, _, .empty hplain⟩
    | borrowFake ty =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_nil, List.nil_append, Option.some.injEq] at hok
      exact ⟨hok.symm, _, .borrowFake ty⟩
    | box hinner =>
      dsimp only [dagPrep_toAbsBackSyncRem?] at hok
      obtain ⟨rfl, xf, hxf⟩ := dagPrep_toAbsBackSyncRem?_sound hsglob fuel' _ As₁ es₂ rest hinner hok
      exact ⟨rfl, xf, .box hxf⟩
    | container hfs hlist =>
      have aux : ∀ (fs : List SymVal) (AsL : List RegionAbs) (es₂' rest' : List (List AbsProjEntry)),
          ToAbsList krate opaqueAdts fs AsL →
          fs.foldlM (fun acc f => dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel' f acc)
            (AsL.map RegionAbs.entries ++ es₂') = some rest' →
          rest' = es₂' ∧ ∃ xf, ToAbsListBackSync krate opaqueAdts ctx sglob Ω fs AsL xf := by
        intro fs
        induction fs with
        | nil =>
          intro AsL es₂' rest' hl hfl
          cases hl; simp only [List.foldlM_nil, pure, List.map_nil, List.nil_append, Option.some.injEq] at hfl
          exact ⟨hfl.symm, _, .nil⟩
        | cons f fs' ihL =>
          intro AsL es₂' rest' hl hfl
          cases hl with
          | cons hd tl hdisj =>
            rename_i As_hd As_tl
            simp only [List.map_append, List.append_assoc] at hfl
            rw [List.foldlM_cons] at hfl; dsimp only [bind, Option.bind] at hfl
            cases hmid : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel' f
                (As_hd.map RegionAbs.entries ++ (As_tl.map RegionAbs.entries ++ es₂')) with
            | none => rw [hmid] at hfl; cases hfl
            | some mid =>
              rw [hmid] at hfl; dsimp only at hfl
              obtain ⟨rfl, xf₁, h₁⟩ :=
                dagPrep_toAbsBackSyncRem?_sound hsglob fuel' f As_hd (As_tl.map RegionAbs.entries ++ es₂') mid hd hmid
              obtain ⟨rfl, xf₂, h₂⟩ := ihL As_tl es₂' rest' tl hfl
              exact ⟨rfl, _, .cons h₁ h₂⟩
      rcases hfs with rfl | ⟨tid, vid, disc, rfl⟩ | ⟨ty, rfl⟩ | ⟨ty, rfl⟩
      · dsimp only [dagPrep_toAbsBackSyncRem?] at hok
        obtain ⟨rfl, xf, hxf⟩ := aux _ As₁ es₂ rest hlist hok
        exact ⟨rfl, xf, .container (.inl rfl) hxf⟩
      · dsimp only [dagPrep_toAbsBackSyncRem?] at hok
        obtain ⟨rfl, xf, hxf⟩ := aux _ As₁ es₂ rest hlist hok
        exact ⟨rfl, xf, .container (.inr (.inl ⟨tid, vid, disc, rfl⟩)) hxf⟩
      · dsimp only [dagPrep_toAbsBackSyncRem?] at hok
        obtain ⟨rfl, xf, hxf⟩ := aux _ As₁ es₂ rest hlist hok
        exact ⟨rfl, xf, .container (.inr (.inr (.inl ⟨ty, rfl⟩))) hxf⟩
      · dsimp only [dagPrep_toAbsBackSyncRem?] at hok
        obtain ⟨rfl, xf, hxf⟩ := aux _ As₁ es₂ rest hlist hok
        exact ⟨rfl, xf, .container (.inr (.inr (.inr ⟨ty, rfl⟩))) hxf⟩
    | sharedBorrow aid regions ℓ ty _ =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, Option.some.injEq] at hok
      exact ⟨hok.symm, _, .sharedBorrow aid regions ℓ ty⟩
    | sharedLoan aid regions ℓ snap _ _ =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append] at hok
      cases hmut : snap.hasMutOrResBorrows <;> cases hns : snap.hasNoSymB <;> simp [hmut, hns] at hok
      exact ⟨hok.symm, _, .sharedLoan aid regions ℓ snap hmut hns⟩
    | mutLoan aid regions ℓ ty _ =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, Option.some.injEq] at hok
      exact ⟨hok.symm, _, .mutLoan aid regions ℓ ty⟩
    | symB aid regions σ ty _ _ _ =>
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, Option.some.injEq] at hok
      exact ⟨hok.symm, _, .symB aid regions σ ty⟩
    | mutBorrow aid regions ty hinner hnm hty hne =>
      rename_i ℓ v_in As_in
      simp only [dagPrep_toAbsBackSyncRem?, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append] at hok
      split at hok
      · rename_i hpl
        split at hok <;> try contradiction
        rename_i hbc; simp only [Bool.and_eq_true] at hbc
        simp only [Option.some.injEq] at hok; subst hok
        have hnil := dagPrep_toAbs_nil_of_hasNoLB v_in As_in hpl hinner
        subst hnil
        have hval := evalSymValFn?_spec hsglob hbc.2
        exact ⟨rfl, _, .mutBorrowPlain aid regions ℓ v_in ty
          (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 v_in ty)
          hpl hbc.1 (fun env a => hval env.vals a)⟩
      · cases v_in with
        | loanMut ℓ_in ty' =>
          dsimp only at hok
          split at hok <;> try contradiction
          rename_i htyEq; simp only [beq_iff_eq] at htyEq; subst htyEq
          simp only [Option.some.injEq] at hok; subst hok
          cases hinner with
          | empty hp => simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans] at hp
          | container hfs _ => rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          | mutLoan _ _ _ _ _ => exact ⟨rfl, _, .mutBorrowLoan aid regions ℓ ℓ_in ty'⟩
        | borrowMut ℓ_in inner =>
          cases hinner with
          | empty hp => simp [SymVal.hasNoLoansOrBorrows, SymVal.hasBorrows] at hp
          | container hfs _ => rcases hfs with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          | mutBorrow aid_in reg_in ty_in hinner₂ hnm₂ hty₂ hne₂ =>
            rename_i As_in₂
            dsimp only at hok
            cases hstrip : ty.stripPatterns with
            | ref ρ_o τ_o rk_o =>
              cases rk_o with
              | Shared => simp [hstrip] at hok
              | Mut =>
                have htyEr : ty_in.eraseSlotTy = τ_o.eraseSlotTy := by
                  by_cases he : ty_in.eraseSlotTy = τ_o.eraseSlotTy
                  · exact he
                  · simp [hstrip, he] at hok
                simp [hstrip, htyEr] at hok
                cases hrec : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel'
                    (.borrowMut ℓ_in inner)
                    [.borrowMut ℓ_in (.ignored ty_in) :: As_in₂.flatMap RegionAbs.entries] with
                | none => rw [hrec] at hok; cases hok
                | some recOut =>
                  rw [hrec] at hok
                  cases recOut with
                  | cons _ _ => cases hok
                  | nil =>
                    simp only [Option.some.injEq] at hok; subst hok
                    have hinner' : ToAbs krate opaqueAdts (.borrowMut ℓ_in inner)
                        [{ id := aid_in, regions := reg_in,
                           entries := .borrowMut ℓ_in (.ignored ty_in) :: As_in₂.flatMap RegionAbs.entries }] :=
                      .mutBorrow aid_in reg_in ty_in hinner₂ hnm₂ hty₂ hne₂
                    have hrec' : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel'
                        (.borrowMut ℓ_in inner)
                        (([{ id := aid_in, regions := reg_in,
                             entries := .borrowMut ℓ_in (.ignored ty_in) :: As_in₂.flatMap RegionAbs.entries }].map
                          RegionAbs.entries) ++ []) = some [] := by
                      simpa using hrec
                    obtain ⟨_, xf_in, hxf_in⟩ := dagPrep_toAbsBackSyncRem?_sound hsglob fuel' _ _ [] [] hinner' hrec'
                    let As_in' : List RegionAbs :=
                      [{ id := aid_in, regions := reg_in,
                         entries := .borrowMut ℓ_in (.ignored ty_in) :: As_in₂.flatMap RegionAbs.entries }]
                    exact ⟨rfl, _, .mutBorrowNested aid regions ℓ ℓ_in ty ρ_o τ_o hstrip inner As_in'
                      (List.any_eq_true.mpr ⟨_, List.mem_singleton.mpr rfl,
                        List.any_eq_true.mpr ⟨_, List.mem_cons_self, by simp⟩⟩)
                      ⟨_, List.mem_singleton.mpr rfl, .ignored ty_in, ty_in, List.mem_cons_self, rfl, htyEr⟩
                      xf_in hxf_in⟩
            | _ => simp [hstrip] at hok
        | _ => simp at hok

theorem checkStateRelStepWithEnv?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState} {step : StateRelStep}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : checkStateRelStepWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω step = some Ω') :
    StaticLoansMono Ω Ω' ∧ ∃ xf, StateRelStepWithEnv krate opaqueAdts ctx sglob Ω step Ω' xf := by
  dsimp only [checkStateRelStepWithEnv?] at h
  split at h <;> try contradiction
  rename_i hok
  have hrel := applyStateRelStep?_sound h
  refine ⟨staticLoans_eq_imp_mono (dagPrep_stateRelStepRel_staticLoans_eq hrel), ?_⟩
  cases hrel with
  | valToSym h1 h2 h3 h4 h5 h6 h7 =>
    simp only [dagPrep_stateRelStepWithEnvOk, h1, h7, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨hbox, hcan⟩, hfd⟩, hinShr⟩, halive⟩
    have hval := evalSymValFn?_spec hsglob hcan
    exact ⟨_, .valToSym (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 _ _)
      h1 h2 hbox ⟨h3, SymState.checkBoxDerefPtrsAlive_sound halive, dagPrep_valToSym_inShr_sound hinShr⟩
      h4 ⟨h5, hfd⟩ h6 h7 (fun env a => hval env.vals a)⟩
  | valToSymB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
    rename_i Ω_mid h_hole v σ ty aid regions As
    simp only [applyStateRelStep?, h1] at h
    split at h <;> try contradiction
    cases hto? : toAbs? krate opaqueAdts (aid + 1) [] v (some ty) <;>
      simp only [hto?, h16] at h <;> try contradiction
    rename_i pair; rcases pair with ⟨As', nextId⟩
    have hlast := congrArg (fun Ω'' : SymState => (Ω''.abs.getLast?).map RegionAbs.entries) (Option.some.inj h)
    simp only [SymState.pushAbs, List.getLast?_concat, Option.map_some, Option.some.injEq] at hlast
    have hflat : As'.flatMap RegionAbs.entries = As.flatMap RegionAbs.entries :=
      List.append_cancel_right hlast
    simp only [dagPrep_stateRelStepWithEnvOk, h1, hto?, h16, Bool.and_eq_true] at hok
    rcases hok with ⟨htyNoEr, ⟨⟨⟨⟨hbox, hcan⟩, hfd⟩, hbacked⟩, halive, hcomp'⟩⟩
    have hval := evalSymValFn?_spec hsglob hcan
    have hcomp : absListLoanCompat Ω_mid As = true := by
      simp only [absListLoanCompat, List.all_eq_true] at hcomp' ⊢
      intro A hA e he
      have he' : e ∈ As'.flatMap RegionAbs.entries := hflat ▸ List.mem_flatMap.mpr ⟨A, hA, he⟩
      obtain ⟨A', hA', heA'⟩ := List.mem_flatMap.mp he'
      exact hcomp' A' hA' e heA'
    exact ⟨_, .valToSymB (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 _ _)
      h1 h2 ⟨h3, SymState.checkBoxDerefPtrsAlive_sound halive⟩ h4 hbox h5 h6 h7 h8 h9 h10 h11 htyNoEr
      ⟨h12, hfd⟩ hbacked h13 h14 h15 h16 (fun env a => hval env.vals a) hcomp⟩
  | substSymB h1 h2 h3 =>
    exact ⟨_, .substSymB h1 h2 h3⟩
  | anonToAbs h1 h2 h3 h4 =>
    rename_i u v aidBase regions As
    simp only [applyStateRelStep?, h1, h2] at h
    cases hto? : toAbs? krate opaqueAdts aidBase regions v none <;>
      simp only [hto?] at h <;> try contradiction
    rename_i pair; rcases pair with ⟨As', nextId⟩
    dsimp only at h
    cases hfr? : As'.all (fun A => !Ω.hasAbsId A.id) <;> simp only [hfr?, Bool.false_eq_true, ↓reduceIte] at h
    · cases h
    · simp only [Option.some.injEq] at h
      have hAs : As' = As := @List.append_cancel_left _ Ω.abs As' As
        (by simpa [SymState.pushAbsList] using congrArg SymState.abs h)
      subst hAs
      simp only [dagPrep_stateRelStepWithEnvOk, h1, hto?, Bool.and_eq_true] at hok
      rcases hok with ⟨hbox, hsyncSome, hcompat⟩
      obtain ⟨rest, hok'⟩ := Option.isSome_iff_exists.mp hsyncSome
      have hok'' : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel 32 v
          (As'.map RegionAbs.entries ++ []) = some rest := by simpa using hok'
      obtain ⟨_, xf, hxf⟩ := dagPrep_toAbsBackSyncRem?_sound hsglob 32 v As' [] rest h3 hok''
      exact ⟨xf, .anonToAbs h1 hbox h2 h3 h4 hxf hcompat⟩
  | borToAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    rename_i Ω₁ h_bor v aidBase regions ty As
    simp only [applyStateRelStep?, h1, h2, h3, h4, h5, h6, h7] at h
    cases hto? : toAbs? krate opaqueAdts aidBase regions v (some ty) <;>
      simp only [hto?] at h <;> try contradiction
    rename_i pair; rcases pair with ⟨As', nextId⟩
    rw [h10] at h; dsimp only at h
    cases hfr? : As'.all (fun A => !Ω.hasAbsId A.id) <;> simp only [hfr?, Bool.false_eq_true, ↓reduceIte] at h
    · cases h
    · have hAs : As' = As := @List.append_cancel_left _ Ω₁.abs As' As
        (by simpa [SymState.pushAbsList] using congrArg SymState.abs (Option.some.inj h))
      subst hAs
      simp only [dagPrep_stateRelStepWithEnvOk, h1, hto?, h10, Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨hbox, hfd⟩, hbacked⟩, ⟨halive, hsyncSome⟩, hcompat⟩
      obtain ⟨rest, hok'⟩ := Option.isSome_iff_exists.mp hsyncSome
      have hok'' : dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel 32 v
          (As'.map RegionAbs.entries ++ []) = some rest := by simpa using hok'
      obtain ⟨_, xf, hxf⟩ := dagPrep_toAbsBackSyncRem?_sound hsglob 32 v As' [] rest h8 hok''
      exact ⟨xf, .borToAbs h1 hbox h2 h3 h4 ⟨h5, SymState.checkBoxDerefPtrsAlive_sound halive⟩ h6 ⟨h7, hfd⟩
        hbacked h8 h9 h10 hxf hcompat⟩
  | freshMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    simp only [dagPrep_stateRelStepWithEnvOk, h1, h5, h11, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨hbox, hcan⟩, hfd⟩, halive⟩
    have hval := evalSymValFn?_spec hsglob hcan
    exact ⟨_, .freshMutLoanAbs (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 _ _)
      h1 h2 ⟨h3, SymState.checkBoxDerefPtrsAlive_sound halive⟩ h4 hbox h5 h6 ⟨h7, hfd⟩
      h8 h9 h10 h11 (fun env a => hval env.vals a)⟩
  | reborrowMutBorAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    simp only [dagPrep_stateRelStepWithEnvOk, h1, h4, Bool.and_eq_true] at hok
    exact ⟨_, .reborrowMutBorAbs h1 h2 h3 h4 h5 h6 h7 hok.1 h8 h9 h10 hok.2⟩
  | reborrowMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8 =>
    exact ⟨_, .reborrowMutLoanAbs h1 h2 h3 h4 h5 h6 h7 h8⟩
  | mergeAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    rename_i A₁ A₂ A_merged
    have hfNew : ((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
        A_merged.id A₂.id).dedupParentsAll.AbsIdFresh A_merged.id := by
      rintro ⟨B, hB, hBid⟩
      simp only [SymState.dedupParentsAll, SymState.rewriteParentAll, List.mem_map] at hB
      rcases hB with ⟨B₁, ⟨B₂, ⟨B₃, hB₃, rfl⟩, rfl⟩, rfl⟩
      exact h7 ⟨B₃, hB₃, hBid⟩
    have hfind := SymState.findAbs?_pushAbs_self hfNew
    simp only [dagPrep_stateRelStepWithEnvOk, h1, h2, h, hfind, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩
    have hnonEnd₁ : !A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents := fun hne => by
      have hcF : A₁.canEnd = false := by cases hc : A₁.canEnd <;> simp [hc] at hne; rfl
      rw [hcF] at hc5
      simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
        List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc5
      exact ⟨hc5.1.1, hc5.1.2, hc5.2⟩
    have hnonEnd₂ : !A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents := fun hne => by
      have hcF : A₂.canEnd = false := by cases hc : A₂.canEnd <;> simp [hc] at hne; rfl
      rw [hcF] at hc6
      simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
        List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc6
      exact ⟨hc6.1.1, hc6.1.2, hc6.2⟩
    exact ⟨_, .mergeAbs h1 h2 (.mergeAbs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
      hc1 hc2 hc3 (by cases hA : A₁.canEnd <;> cases hB : A₂.canEnd <;> simp_all) hnonEnd₁ hnonEnd₂ hc7⟩
  | mergeParentChild h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
    rename_i A₁ A₂ A_merged
    have hfNew : ((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
        A_merged.id A₂.id).dedupParentsAll.AbsIdFresh A_merged.id := by
      rintro ⟨B, hB, hBid⟩
      simp only [SymState.dedupParentsAll, SymState.rewriteParentAll, List.mem_map] at hB
      rcases hB with ⟨B₁, ⟨B₂, ⟨B₃, hB₃, rfl⟩, rfl⟩, rfl⟩
      exact h10 ⟨B₃, hB₃, hBid⟩
    have hfind := SymState.findAbs?_pushAbs_self hfNew
    simp only [dagPrep_stateRelStepWithEnvOk, h1, h2, h, hfind, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc8⟩, hc9⟩
    have hnonEnd₁ : !A₁.canEnd → A_merged.id = A₁.id ∧ A₂.parents = [] ∧ ∀ B ∈ Ω.abs, A₂.id ∉ B.parents := fun hne => by
      have hcF : A₁.canEnd = false := by cases hc : A₁.canEnd <;> simp [hc] at hne; rfl
      rw [hcF] at hc7
      simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
        List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc7
      exact ⟨hc7.1.1, hc7.1.2, hc7.2⟩
    have hnonEnd₂ : !A₂.canEnd → A_merged.id = A₂.id ∧ A₁.parents = [] ∧ ∀ B ∈ Ω.abs, A₁.id ∉ B.parents := fun hne => by
      have hcF : A₂.canEnd = false := by cases hc : A₂.canEnd <;> simp [hc] at hne; rfl
      rw [hcF] at hc8
      simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
        List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc8
      exact ⟨hc8.1.1, hc8.1.2, hc8.2⟩
    exact ⟨_, .mergeParentChild h1 h2 (.mergeParentChild h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15)
      hc1 hc2 hc3 hc4 hc5 (by cases hA : A₁.canEnd <;> cases hB : A₂.canEnd <;> simp_all) hnonEnd₁ hnonEnd₂ hc9⟩
  | substLoan h1 h2 h3 => exact ⟨_, .substLoan h1 h2 h3⟩
  | weakenToBot h1 h2 h3 h4 h5 h6 =>
    rename_i h_hole _ _
    simp only [dagPrep_stateRelStepWithEnvOk, h] at hok
    cases h_hole with
    | localHole x C =>
      simp only [Bool.and_eq_true] at hok
      exact ⟨_, .pureStep (.weakenToBot h1 h2 h3 h4 h5 h6) trivial
        ⟨SymState.checkBoxDerefPtrsAlive_sound hok.1, hok.2⟩⟩
    | anonHole u C =>
      cases C <;> simp only [Bool.and_eq_true, Bool.and_false] at hok <;> try contradiction
      exact ⟨_, .pureStep (.weakenToBot h1 h2 h3 h4 h5 h6) trivial
        ⟨SymState.checkBoxDerefPtrsAlive_sound hok.1, rfl⟩⟩
  | moveToAnon h1 h2 h3 h4 h5 h6 h7 h8 =>
    rename_i h_hole v _ _
    simp only [dagPrep_stateRelStepWithEnvOk, h, h1] at hok
    cases h_hole with
    | localHole x C =>
      cases C with
      | hole =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_true] at hok
        refine ⟨_, .pureStep (.moveToAnon h1 h2 h3 h4 h5 h6 h7 h8) trivial ?_⟩
        dsimp only [PureStateRelStepOk]; rw [h1]
        exact ⟨SymState.checkBoxDerefPtrsAlive_sound hok.1, rfl, hok.2.1.1, hok.2.1.2, Or.inl rfl, hok.2.2.2⟩
      | _ =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hok
        refine ⟨_, .pureStep (.moveToAnon h1 h2 h3 h4 h5 h6 h7 h8) trivial ?_⟩
        dsimp only [PureStateRelStepOk]; rw [h1]
        exact ⟨SymState.checkBoxDerefPtrsAlive_sound hok.1, hok.2.2.1.1, hok.2.1.1, hok.2.1.2,
          Or.inr hok.2.2.1.2, by simpa [List.isEmpty_iff] using hok.2.2.2⟩
    | anonHole u C =>
      cases C <;> simp only [Bool.and_false] at hok <;> try contradiction
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_true] at hok
      refine ⟨_, .pureStep (.moveToAnon h1 h2 h3 h4 h5 h6 h7 h8) trivial ?_⟩
      dsimp only [PureStateRelStepOk]; rw [h1]
      exact ⟨SymState.checkBoxDerefPtrsAlive_sound hok.1, rfl, hok.2.1, hok.2.2⟩
  | eraseAnon h1 h2 =>
    exact ⟨_, .pureStep (.eraseAnon h1 h2) trivial trivial⟩
  | eraseAllAnons h1 =>
    exact ⟨_, .pureStep (.eraseAllAnons h1) trivial trivial⟩
  | freshSharedLoan h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    simp only [dagPrep_stateRelStepWithEnvOk, h1, h11, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hloc, hnoSl⟩, hbacked, halive⟩
    exact ⟨_, .freshSharedLoan h1 hloc hnoSl ⟨h3, SymState.checkBoxDerefPtrsAlive_sound halive⟩
      h4 h5 h6 h7 h8 h9 hbacked h10 h11⟩
  | freshSharedBorrow h1 h2 h3 =>
    simp only [dagPrep_stateRelStepWithEnvOk, h1, beq_self_eq_true, Bool.true_and,
      Bool.and_eq_true, Bool.not_eq_true'] at hok
    have hval := evalSymValFn?_spec hsglob hok.2
    exact ⟨_, .freshSharedBorrow
      (fun env => evalSymValFn? krate opaqueAdts ctx Ω env.vals 32 _ _)
      (.freshSharedBorrow h1 h2 h3) h1 hok.1 (fun env a => hval env.vals a)⟩
  | splitProjTuple h1 h2 h3 h4 h5 =>
    simp only [dagPrep_stateRelStepWithEnvOk, h] at hok
    exact ⟨_, .pureStep (.splitProjTuple h1 h2 h3 h4 h5) trivial hok⟩
  | splitProjAdt h1 h2 h3 h4 h5 =>
    simp only [dagPrep_stateRelStepWithEnvOk, h] at hok
    exact ⟨_, .splitProjAdt h1 h2 h3 h4 h5 hok⟩
  | splitProjRegions h1 h2 h3 h4 h5 =>
    exact ⟨_, .pureStep (.splitProjRegions h1 h2 h3 h4 h5) trivial trivial⟩
  | absEndSharedLoanDrop h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    exact ⟨_, .pureStep (.absEndSharedLoanDrop h1 h2 h3 h4 h5 h6 h7 h8 h9) trivial trivial⟩
  | absEndDupSharedBorrow h1 h2 h3 h4 h5 =>
    exact ⟨_, .pureStep (.absEndDupSharedBorrow h1 h2 h3 h4 h5) trivial trivial⟩
  | absPerm h1 h2 h3 =>
    exact ⟨_, .pureStep (.absPerm h1 h2 h3) trivial trivial⟩
  | clearAbs h1 h2 h3 h4 h5 h6 => exact ⟨_, .clearAbs h1 h2 h3 h4 h5 h6⟩
  | pushEmptyAbs h1 h2 =>
    exact ⟨_, .pureStep (.pushEmptyAbs h1 h2) trivial trivial⟩

theorem checkStateRelTraceWithEnv?_sound {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω Ω' : SymState} {tr : List StateRelStep}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (h : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel fd Ω tr = some Ω') :
    StaticLoansMono Ω Ω' ∧ ∃ xf, StateRelWithEnv krate opaqueAdts ctx sglob Ω Ω' xf := by
  induction tr generalizing Ω with
  | nil =>
    simp only [checkStateRelTraceWithEnv?] at h
    split at h <;> try contradiction
    rename_i hal
    simp only [Option.some.injEq] at h; subst h
    exact ⟨StaticLoansMono.refl Ω, _, .nil Ω (SymState.checkBoxDerefPtrsAlive_sound hal)⟩
  | cons step rest ih =>
    simp only [checkStateRelTraceWithEnv?, Option.bind_eq_some_iff] at h
    rcases h with ⟨Ω₁, hstep, hrest⟩
    obtain ⟨hmono1, xf₁, hs₁⟩ := checkStateRelStepWithEnv?_sound hsglob hstep
    obtain ⟨hmono2, xf₂, hs₂⟩ := ih (StaticGlobalSigValid.mono hsglob hmono1) hrest
    exact ⟨hmono1.trans hmono2, _, .cons hs₁ hs₂⟩

end BodyAndFunctionChecker

end Aeneas.Sym.Checker
