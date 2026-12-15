import Proofs.Aeneas.Elab.TranslateExprAndBody
import Proofs.Aeneas.Elab.TranslateLoopsCore

/-!
# Full Loop-Capable Synthesizer, Signature-Only DAG Wrapper, & Kernel Canaries (`M76`)

Implements `M76` atop `Proofs.Aeneas.Elab.TranslateExprAndBody` and
`Proofs.Aeneas.Elab.TranslateLoopsCore`:

1. **Section 1 — Full Loop-Capable & Return-Teardown Certificate Synthesizer**:
   - `synthStmtCert?`, `synthBlockCert?`, `synthBodyCert?` / `_sound`,
     and `synthDropGlueCert?` / `_sound`.
   - Plugs into `synthNonLoopStmtCert?` (`BlockSynthFn` + `brkPost` / `contPost`), adding:
     - `.Loop body` synthesis via 4-pass `synthesizeLoopInvariant?`, `solveStateRel?`,
       `synthBreakPostReorg?`, recursive loop-body certificate synthesis with `brkPost`/`contPost`
       and tail-alignment,
     - `.Break d` teardown via `synthBreakPostReorg?` + `solveStateRel?`,
     - `.Assign` / `.Call` overwritten-borrow `.moveToAnon` pre-`StateRel` fallback,
     - `.Return` `.symB` / `canEnd` teardown fallback via `synthReturnTeardown?` +
       `prepFinalSymDag?`.
   - Top-level packagers `certifyCanonicalFn?` and `certifyCanonicalDropGlue?` returning
     kernel-verified `BorrowChecksCharonGen` / `BorrowChecksDropGlue` witnesses for
     `canonicalPolyFnITreeModel` / `canonicalDropGlueModel`.
2. **Section 2 — Signature-Only `InferRemSlots` & Multi-Hop DAG Outlives Return-Prep Wrapper**:
   - `tdlInferAndInitFn?` / `_sound` combining `initDagFnEntry?` with `synthBodyCert?`
     (zero manual `remSlotTys` / `remEdgeSlotTys` annotations).
3. **Section 3 — Silent Kernel-Checked `by cbv` & `BorrowChecksCharonGen` Canaries (`0` banned tokens)**:
   - **(a)** `Option<&'0 mut u32>` `Loop` + `Switch` + `Break` + `&mut` mutation (`synthBodyCert?`
     + `checkBorrowChecksCharon?` + `tebCheckCharonExtractCompat?` + `certifyCanonicalFn?`).
   - **(b)** 2-hop DAG outlives relay (`'0 : '1`, `'1 : '2`) with signature-only `InferRemSlots` +
     `prepFinalSymDag?`.
   - **(c)** Nested `&'0 mut (&'1 mut u32)` (`pipeIdsDag` sink protection `[main_'0, pipe_'1, main_'1]`).
   - **(d)** `Ω.anons` overwritten-borrow harvest (`.moveToAnon` + `prepFinalSymDag?`) and `drop_glue`
     canary (`synthDropGlueCert?` + `certifyCanonicalDropGlue?`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Elab

open Aeneas.Sym
open Aeneas.Sym.Checker
open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg
open Aeneas.Std
open Aeneas.ITree
open _root_.ITree (Effect ITree ITreeF)
open _root_.MiniRust.Iris (termE)

/-! ## Section 1: Full Loop-Capable & Return-Teardown Certificate Synthesizer -/

section LoopAndCertSynth

mutual
  private def tdlStmtFuel : Statement → Nat
    | .Switch _ branches => tdlBlocksFuel branches
    | .Loop body => tdlStmtsFuel body.statements
    | _ => 0
  termination_by s => sizeOf s
  decreasing_by
    · simp_wf; omega
    · simp_wf; cases body; simp +arith

  private def tdlStmtsFuel : List Statement → Nat
    | [] => 1
    | s :: ss => 2 + tdlStmtFuel s + tdlStmtsFuel ss
  termination_by ss => sizeOf ss
  decreasing_by all_goals (simp_wf; omega)

  private def tdlBlocksFuel : List Block → Nat
    | [] => 0
    | b :: bs => tdlStmtsFuel b.statements + tdlBlocksFuel bs
  termination_by bs => sizeOf bs
  decreasing_by
    · simp_wf; cases b; simp +arith
    · simp_wf; omega
end

private def tdlAlignArmJoinRels? :
    List (Option SymState) → List (List StateRelStep) → Option (List (List StateRelStep))
  | [], _ => some []
  | none :: restEnds, trs => (tdlAlignArmJoinRels? restEnds trs).map ([] :: ·)
  | some _ :: restEnds, tr :: restTrs => (tdlAlignArmJoinRels? restEnds restTrs).map (tr :: ·)
  | some _ :: _, [] => none

private def tdlJoinSwitchArms? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (armEnds? : List (Option SymState)) :
    Option (Option SymState × List (List StateRelStep)) :=
  let falling := armEnds?.filterMap id
  match falling with
  | [] => some (none, armEnds?.map (fun _ => []))
  | [Ω_j] =>
    if Ω_j.checkBoxDerefPtrsAlive 16 then
      some (some Ω_j, armEnds?.map (fun _ => []))
    else none
  | _ :: _ :: _ =>
    match joinBranchList? krate opaqueAdts falling 64 (fdLocalSymTyHint? krate aliasFuel fd) with
    | none => none
    | some res =>
      if !res.joined.checkBoxDerefPtrsAlive 16 then none
      else if !checkJoinBranchesWithEnv? krate opaqueAdts aliasFuel fd (falling.zip res.traces) res.joined then none
      else (tdlAlignArmJoinRels? armEnds? res.traces).map (some res.joined, ·)

private def tdlSolveArmToTarget? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (Ω_tgt : SymState) : Option SymState → Option (List StateRelStep)
  | none => some []
  | some Ω_e =>
    if Ω_e.beq Ω_tgt then some []
    else match solveStateRel? krate opaqueAdts Ω_e Ω_tgt 64 with
      | none => none
      | some tr =>
        if tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω_e tr then
          match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω_e tr with
          | some Ω_end => if Ω_end.beq Ω_tgt then some tr else none
          | none => none
        else none

private def tdlAlignSwitchTail? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (Ω₀ Ω_tgt : SymState) (c : SymStmtCert) : Option SymStmtCert :=
  if !Ω_tgt.checkBoxDerefPtrsAlive 16 || !tebStaticLoansMonoB Ω₀ Ω_tgt then none
  else match c with
  | .switchConcrete preReorg preRel armCerts armEnd? joinState? _ =>
    match joinState? with
    | none => some c
    | some _ =>
      (tdlSolveArmToTarget? krate opaqueAdts aliasFuel fd Ω_tgt armEnd?).map fun tr =>
        .switchConcrete preReorg preRel armCerts armEnd? (some Ω_tgt) tr
  | .switchSym preReorg preRel tc fc te? fe? joinState? _ _ =>
    match joinState? with
    | none => some c
    | some _ =>
      match tdlSolveArmToTarget? krate opaqueAdts aliasFuel fd Ω_tgt te?,
            tdlSolveArmToTarget? krate opaqueAdts aliasFuel fd Ω_tgt fe? with
      | some tRel, some fRel =>
        some (.switchSym preReorg preRel tc fc te? fe? (some Ω_tgt) tRel fRel)
      | _, _ => none
  | .switchInt preReorg preRel ac dc aes? de? joinState? _ _ =>
    match joinState? with
    | none => some c
    | some _ =>
      match aes?.mapM (tdlSolveArmToTarget? krate opaqueAdts aliasFuel fd Ω_tgt),
            tdlSolveArmToTarget? krate opaqueAdts aliasFuel fd Ω_tgt de? with
      | some armRels, some defRel =>
        some (.switchInt preReorg preRel ac dc aes? de? (some Ω_tgt) armRels defRel)
      | _, _ => none
  | .switchEnumSym preReorg preRel ac aes? joinState? _ =>
    match joinState? with
    | none => some c
    | some _ =>
      (aes?.mapM (tdlSolveArmToTarget? krate opaqueAdts aliasFuel fd Ω_tgt)).map fun armRels =>
        .switchEnumSym preReorg preRel ac aes? (some Ω_tgt) armRels
  | _ => some c

private def tdlPrependPreToCert (preReorg : List ReorgStep) (preRel : List StateRelStep) :
    SymStmtCert → SymStmtCert
  | .plain r1 r2 pr => .plain (preReorg ++ r1) (preRel ++ r2) pr
  | .retPrep r1 r2 pf => .retPrep (preReorg ++ r1) (preRel ++ r2) pf
  | .shallowBoxDrop r1 r2 => .shallowBoxDrop (preReorg ++ r1) (preRel ++ r2)
  | .switchConcrete r1 r2 ac ae j jr => .switchConcrete (preReorg ++ r1) (preRel ++ r2) ac ae j jr
  | .switchSym r1 r2 tc fc te fe j tr fr => .switchSym (preReorg ++ r1) (preRel ++ r2) tc fc te fe j tr fr
  | .switchInt r1 r2 ac dc ae de j ar dr => .switchInt (preReorg ++ r1) (preRel ++ r2) ac dc ae de j ar dr
  | .switchEnumSym r1 r2 ac ae j ar => .switchEnumSym (preReorg ++ r1) (preRel ++ r2) ac ae j ar
  | .loop r1 r2 inv init bc bj => .loop (preReorg ++ r1) (preRel ++ r2) inv init bc bj

private def tdlDestPlaceOfStmt? : Statement → Option MiniRust.LLBC.Reg.Place
  | .Assign dest _ => some dest
  | .Call _ dest _ => some dest
  | _ => none

mutual
  private def tdlCollectMoveToAnonSteps? (krate : Crate) (opaqueAdts : List TypeDeclId)
      (aliasFuel : Nat) (h : SymHole) (v : SymVal) (ty : SymTy) (nextU : LLBC.Unnamed) :
      Option (List StateRelStep × SymVal × LLBC.Unnamed) :=
    if !v.hasBorrows then some ([], v, nextU)
    else if (mutBorrowsInVal v).isEmpty || (v.isMoveToAnonModeBOk && ty.isMoveToAnonModeBTy) then
      some ([.moveToAnon h nextU ty], .bot ty, nextU + 1)
    else match v, ty with
    | .box inner, .box innerTy =>
      (tdlCollectMoveToAnonSteps? krate opaqueAdts aliasFuel (h.comp (.box .hole)) inner innerTy nextU).map
        fun (tr, inner', u') => (tr, .box inner', u')
    | .tuple fs, .tuple ts =>
      if fs.length != ts.length then none
      else
        (tdlCollectMoveToAnonList? krate opaqueAdts aliasFuel
          (fun pre post => h.comp (.tuple pre .hole post)) [] fs ts nextU).map
          fun (tr, fs', u') => (tr, .tuple fs', u')
    | .tuple fs, .adt id rs ts cs trs =>
      match structAdtFields? krate opaqueAdts id rs ts cs trs aliasFuel with
      | some (none, fieldTys) =>
        if fs.length != fieldTys.length then none
        else
          (tdlCollectMoveToAnonList? krate opaqueAdts aliasFuel
            (fun pre post => h.comp (.tuple pre .hole post)) [] fs fieldTys nextU).map
            fun (tr, fs', u') => (tr, .tuple fs', u')
      | _ => none
    | .variant tid vid disc fs, .adt id rs ts cs trs =>
      if tid != id then none
      else match enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) aliasFuel with
      | some (_, fieldTys) =>
        if fs.length != fieldTys.length then none
        else
          (tdlCollectMoveToAnonList? krate opaqueAdts aliasFuel
            (fun pre post => h.comp (.variant tid vid disc pre .hole post)) [] fs fieldTys nextU).map
            fun (tr, fs', u') => (tr, .variant tid vid disc fs', u')
      | none => none
    | .array elemTy fs, .array elemTy' _ =>
      (tdlCollectMoveToAnonArr? krate opaqueAdts aliasFuel
        (fun pre post => h.comp (.array elemTy pre .hole post)) [] fs elemTy' nextU).map
        fun (tr, fs', u') => (tr, .array elemTy fs', u')
    | _, _ => none
  termination_by sizeOf v
  decreasing_by
    all_goals (simp_wf; try omega)

  private def tdlCollectMoveToAnonList? (krate : Crate) (opaqueAdts : List TypeDeclId)
      (aliasFuel : Nat) (mkH : List SymVal → List SymVal → SymHole)
      (revPre : List SymVal) :
      List SymVal → List SymTy → LLBC.Unnamed → Option (List StateRelStep × List SymVal × LLBC.Unnamed)
    | [], [], nextU => some ([], [], nextU)
    | f :: fs, t :: ts, nextU => do
      let (stps1, f', nextU1) ← tdlCollectMoveToAnonSteps? krate opaqueAdts aliasFuel
        (mkH revPre.reverse fs) f t nextU
      let (stps2, fs', nextU2) ← tdlCollectMoveToAnonList? krate opaqueAdts aliasFuel mkH
        (f' :: revPre) fs ts nextU1
      return (stps1 ++ stps2, f' :: fs', nextU2)
    | _, _, _ => none
  termination_by fs => sizeOf fs

  private def tdlCollectMoveToAnonArr? (krate : Crate) (opaqueAdts : List TypeDeclId)
      (aliasFuel : Nat) (mkH : List SymVal → List SymVal → SymHole)
      (revPre : List SymVal) :
      List SymVal → SymTy → LLBC.Unnamed → Option (List StateRelStep × List SymVal × LLBC.Unnamed)
    | [], _, nextU => some ([], [], nextU)
    | f :: fs, elemTy, nextU => do
      let (stps1, f', nextU1) ← tdlCollectMoveToAnonSteps? krate opaqueAdts aliasFuel
        (mkH revPre.reverse fs) f elemTy nextU
      let (stps2, fs', nextU2) ← tdlCollectMoveToAnonArr? krate opaqueAdts aliasFuel mkH
        (f' :: revPre) fs elemTy nextU1
      return (stps1 ++ stps2, f' :: fs', nextU2)
  termination_by fs => sizeOf fs
end

private def tdlIsAdtOrPatternTy : SymTy → Bool
  | .adt .. | .pattern .. => true
  | _ => false

private def tdlHasNestedBorrowMut (v : SymVal) (fuel : Nat := 32) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match v with
    | .borrowMut _ inner => inner.hasBorrows
    | .box inner | .loanShr _ inner => tdlHasNestedBorrowMut inner fuel'
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
      fs.any fun f => tdlHasNestedBorrowMut f fuel'
    | _ => false

mutual
  private def tdlCoarsenExpandedAdtsSteps? (krate : Crate) (opaqueAdts : List TypeDeclId)
      (aliasFuel : Nat) (h : SymHole) (v : SymVal) (ty : SymTy) (nextSym : SymId)
      (fuel : Nat := 64) :
      List StateRelStep × SymVal × SymId :=
    match fuel with
    | 0 => ([], v, nextSym)
    | fuel' + 1 =>
      if h.insideLoanShr then ([], v, nextSym)
      else if !v.hasLoans && !v.hasBorrows && v.isPlain && (boxDerefPtrPlacesInVal v).isEmpty then
        let alreadyTypedSym := match v with | .sym _ t => t == ty | _ => false
        if !alreadyTypedSym && !ty.hasBorrows && (tdlIsAdtOrPatternTy ty || v.ty?.isNone) &&
           valMatchesErasedTy krate opaqueAdts v ty then
          ([.valToSym h nextSym ty], .sym nextSym ty, nextSym + 1)
        else match v, ty.stripPatterns with
        | .box inner, .box innerTy =>
          let (tr, inner', s') := tdlCoarsenExpandedAdtsSteps? krate opaqueAdts aliasFuel
            (h.comp (.box .hole)) inner innerTy nextSym fuel'
          (tr, .box inner', s')
        | .tuple fs, .tuple ts =>
          if fs.length != ts.length then ([], v, nextSym)
          else
            let (tr, fs', s') := tdlCoarsenExpandedAdtsList? krate opaqueAdts aliasFuel
              (fun pre post => h.comp (.tuple pre .hole post)) [] fs ts nextSym fuel'
            (tr, .tuple fs', s')
        | _, _ => ([], v, nextSym)
      else match v, ty.stripPatterns with
      | .borrowMut ℓ inner, .ref _ innerTy .Mut =>
        let (tr, inner', s') := tdlCoarsenExpandedAdtsSteps? krate opaqueAdts aliasFuel
          (h.comp (.borrowMut ℓ .hole)) inner innerTy nextSym fuel'
        (tr, .borrowMut ℓ inner', s')
      | .box inner, .box innerTy =>
        let (tr, inner', s') := tdlCoarsenExpandedAdtsSteps? krate opaqueAdts aliasFuel
          (h.comp (.box .hole)) inner innerTy nextSym fuel'
        (tr, .box inner', s')
      | .tuple fs, .tuple ts =>
        if fs.length != ts.length then ([], v, nextSym)
        else
          let (tr, fs', s') := tdlCoarsenExpandedAdtsList? krate opaqueAdts aliasFuel
            (fun pre post => h.comp (.tuple pre .hole post)) [] fs ts nextSym fuel'
          (tr, .tuple fs', s')
      | .tuple fs, .adt id rs ts cs trs =>
        match structAdtFields? krate opaqueAdts id rs ts cs trs aliasFuel with
        | some (none, fieldTys) =>
          if fs.length != fieldTys.length then ([], v, nextSym)
          else
            let (tr, fs', s') := tdlCoarsenExpandedAdtsList? krate opaqueAdts aliasFuel
              (fun pre post => h.comp (.tuple pre .hole post)) [] fs fieldTys nextSym fuel'
            (tr, .tuple fs', s')
        | _ => ([], v, nextSym)
      | .variant tid vid disc fs, .adt id rs ts cs trs =>
        if tid != id then ([], v, nextSym)
        else match enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) aliasFuel with
        | some (_, fieldTys) =>
          if fs.length != fieldTys.length then ([], v, nextSym)
          else
            let (tr, fs', s') := tdlCoarsenExpandedAdtsList? krate opaqueAdts aliasFuel
              (fun pre post => h.comp (.variant tid vid disc pre .hole post)) [] fs fieldTys nextSym fuel'
            (tr, .variant tid vid disc fs', s')
        | none => ([], v, nextSym)
      | .array elemTy fs, .array elemTy' _ =>
        let (tr, fs', s') := tdlCoarsenExpandedAdtsArr? krate opaqueAdts aliasFuel
          (fun pre post => h.comp (.array elemTy pre .hole post)) [] fs elemTy' nextSym fuel'
        (tr, .array elemTy fs', s')
      | _, _ => ([], v, nextSym)

  private def tdlCoarsenExpandedAdtsList? (krate : Crate) (opaqueAdts : List TypeDeclId)
      (aliasFuel : Nat) (mkH : List SymVal → List SymVal → SymHole)
      (revPre : List SymVal) :
      List SymVal → List SymTy → SymId → Nat → List StateRelStep × List SymVal × SymId
    | [], [], nextSym, _ => ([], [], nextSym)
    | fs, _, nextSym, 0 => ([], fs, nextSym)
    | f :: fs, t :: ts, nextSym, fuel' + 1 =>
      let (tr1, f', s1) := tdlCoarsenExpandedAdtsSteps? krate opaqueAdts aliasFuel
        (mkH revPre.reverse fs) f t nextSym fuel'
      let (tr2, fs', s2) := tdlCoarsenExpandedAdtsList? krate opaqueAdts aliasFuel mkH
        (f' :: revPre) fs ts s1 fuel'
      (tr1 ++ tr2, f' :: fs', s2)
    | fs, _, nextSym, _ => ([], fs, nextSym)

  private def tdlCoarsenExpandedAdtsArr? (krate : Crate) (opaqueAdts : List TypeDeclId)
      (aliasFuel : Nat) (mkH : List SymVal → List SymVal → SymHole)
      (revPre : List SymVal) :
      List SymVal → SymTy → SymId → Nat → List StateRelStep × List SymVal × SymId
    | [], _, nextSym, _ => ([], [], nextSym)
    | fs, _, nextSym, 0 => ([], fs, nextSym)
    | f :: fs, elemTy, nextSym, fuel' + 1 =>
      let (tr1, f', s1) := tdlCoarsenExpandedAdtsSteps? krate opaqueAdts aliasFuel
        (mkH revPre.reverse fs) f elemTy nextSym fuel'
      let (tr2, fs', s2) := tdlCoarsenExpandedAdtsArr? krate opaqueAdts aliasFuel mkH
        (f' :: revPre) fs elemTy s1 fuel'
      (tr1 ++ tr2, f' :: fs', s2)
end

private def tdlRunCheckedRelTrace? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (fd : FunDecl) (Ω : SymState) (tr : List StateRelStep) :
    Option (SymState × List StateRelStep) :=
  if tr.isEmpty then none
  else if tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω tr then
    (checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω tr).map (·, tr)
  else none

private def tdlSynthMoveToAnonPreRel? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (fd : FunDecl) (Ω : SymState) (s : Statement) : Option (SymState × List StateRelStep) :=
  match tdlDestPlaceOfStmt? s with
  | none => none
  | some dest =>
    match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω dest with
    | none => none
    | some (sp, Ω_pl) =>
      if !Ω_pl.beq Ω then none
      else match resolvePlace? Ω_pl sp 16 with
      | none => none
      | some h =>
        match h.read? Ω_pl, placeSymTy? krate aliasFuel dest with
        | some v_old, some ty =>
          if v_old.hasBorrows && !v_old.isBot && !v_old.hasOuterLoan &&
             !h.insideBorrowMut && !h.insideLoanShr then
            let ty_eff := (inferValSymTy? krate opaqueAdts Ω v_old (some ty)).getD ty
            let (tr_c, _, _) := tdlCoarsenExpandedAdtsSteps? krate opaqueAdts aliasFuel h v_old ty_eff Ω.freshSym
            let (Ω_c, tr_c_ok, v_c) :=
              match tdlRunCheckedRelTrace? krate opaqueAdts aliasFuel fd Ω tr_c with
              | some (Ω₁, tr₁) =>
                match h.read? Ω₁ with
                | some v₁ => (Ω₁, tr₁, v₁)
                | none => (Ω, [], v_old)
              | none => (Ω, [], v_old)
            let moveAttempt? :=
              match tdlCollectMoveToAnonSteps? krate opaqueAdts aliasFuel h v_c ty_eff Ω_c.freshAnon with
              | some (tr_m, _, _) =>
                tdlRunCheckedRelTrace? krate opaqueAdts aliasFuel fd Ω (tr_c_ok ++ tr_m)
              | none => none
            moveAttempt?.orElse fun _ =>
              if !v_c.hasOuterLoan && !v_c.hasResBorrow then
                tdlRunCheckedRelTrace? krate opaqueAdts aliasFuel fd Ω
                  (tr_c_ok ++ [.borToAbs h Ω_c.freshAbsId [] ty_eff])
              else none
          else none
        | _, _ => none

private def tdlSynthStorageDeadPreRel? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (fd : FunDecl) (Ω : SymState) (loc : LocalId) :
    Option (SymState × List StateRelStep) :=
  let argCount := (fd.body.map (·.argCount)).getD 0
  if loc ≤ argCount then none
  else
    match Ω.getLocal? loc, fdLocalSymTyHint? krate aliasFuel fd loc with
    | some (.live v_old), some staticTy =>
      if v_old.hasBorrows && !v_old.isBot && !v_old.hasOuterLoan then
        let h := SymHole.localHole loc .hole
        let ty_eff := (inferValSymTy? krate opaqueAdts Ω v_old (some staticTy)).getD staticTy
        let (tr_c, _, _) := tdlCoarsenExpandedAdtsSteps? krate opaqueAdts aliasFuel h v_old ty_eff Ω.freshSym
        let (Ω_c, tr_c_ok, v_c) :=
          match tdlRunCheckedRelTrace? krate opaqueAdts aliasFuel fd Ω tr_c with
          | some (Ω₁, tr₁) =>
            match h.read? Ω₁ with
            | some v₁ => (Ω₁, tr₁, v₁)
            | none => (Ω, [], v_old)
          | none => (Ω, [], v_old)
        let allMutInAbs := (mutBorrowsInVal v_c).all fun ℓ => Ω_c.abs.any (·.containsLoanMut ℓ)
        let borAttempt? :=
          if allMutInAbs && !v_c.hasOuterLoan && !v_c.hasResBorrow &&
             (tdlIsAdtOrPatternTy ty_eff || tdlHasNestedBorrowMut v_c) then
            tdlRunCheckedRelTrace? krate opaqueAdts aliasFuel fd Ω
              (tr_c_ok ++ [.borToAbs h Ω_c.freshAbsId [] ty_eff])
          else none
        borAttempt?.orElse fun _ =>
          if !tr_c_ok.isEmpty then some (Ω_c, tr_c_ok) else none
      else none
    | _, _ => none

private def tdlCheckPreRel? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (Ω : SymState) (preReorg : List ReorgStep) (preRel : List StateRelStep) : Option SymState :=
  match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω preReorg with
  | none => none
  | some Ω₁ =>
    if tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω₁ preRel then
      checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω₁ preRel
    else none

private def tdlPlacesOfOperand : Operand → List MiniRust.LLBC.Reg.Place
  | .Copy pl | .Move pl => [pl]
  | .Const _ => []

private def tdlPlacesOfRval : Rvalue → List MiniRust.LLBC.Reg.Place
  | .Use op _ | .UnaryOp _ op | .Repeat op _ _ | .ShallowInitBox op _ => tdlPlacesOfOperand op
  | .BinaryOp _ l r => tdlPlacesOfOperand l ++ tdlPlacesOfOperand r
  | .Aggregate _ ops => ops.flatMap tdlPlacesOfOperand
  | .Ref pl _ | .Discriminant pl | .Len pl _ _ => [pl]
  | _ => []

private def tdlTargetPlacesOfStmt : Statement → List MiniRust.LLBC.Reg.Place
  | .Assign dest rv => tdlPlacesOfRval rv ++ [dest]
  | .SetDiscriminant dest _ | .Drop dest _ _ _ | .PlaceMention dest => [dest]
  | .Call c dest _ => dest :: c.args.flatMap tdlPlacesOfOperand
  | .Assert data _ => tdlPlacesOfOperand data.cond
  | .Switch data _ => tdlPlacesOfOperand data.scrutinee
  | .StorageDead loc => [{ kind := .Local loc, ty := .Error "local" }]
  | _ => []

private def tdlProjPrefixesOfPlace : MiniRust.LLBC.Reg.Place →
    List (MiniRust.LLBC.Reg.Place × ProjectionElem)
  | { kind := .Projection base pe, .. } => tdlProjPrefixesOfPlace base ++ [(base, pe)]
  | _ => []

private def tdlExpandStepForProj? (pe : ProjectionElem) (h : SymHole) (v : SymVal) :
    Option ReorgStep :=
  match pe with
  | .Deref =>
    match v with
    | .symB _ (.ref _ _ .Mut) => some (.expandSymRefMut h)
    | .sym _ ty =>
      match ty.stripPatterns with
      | .box _ => some (.expandSymBox (.symHole h))
      | _ => none
    | .symB _ ty =>
      match ty.stripPatterns with
      | .box _ => some (.expandSymBBox (.symHole h))
      | _ => none
    | _ => none
  | .Field _ _ =>
    match v with
    | .sym _ ty =>
      match ty.stripPatterns with
      | .tuple _ => some (.expandSymTuple (.symHole h))
      | .adt .. => some (.expandSymStruct (.symHole h))
      | _ => none
    | .symB _ ty =>
      match ty.stripPatterns with
      | .tuple _ => some (.expandSymBTuple (.symHole h))
      | .adt .. => some (.expandSymBStruct (.symHole h))
      | _ => none
    | _ => none
  | _ => none

private def tdlSynthPreReorgForStmt? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (s : Statement) : SymState × List ReorgStep :=
  let (Ω₁, tr₁) := synthPreReorgForStmt? krate opaqueAdts aliasFuel Ω s
  let prefixes := (tdlTargetPlacesOfStmt s).flatMap tdlProjPrefixesOfPlace
  let (Ω₂, tr₂) := prefixes.foldl (fun (curΩ, accTr) (base, pe) =>
    match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel curΩ base with
    | some (sp, Ω_pl) =>
      if Ω_pl.beq curΩ then
        match resolvePlace? Ω_pl sp 16 with
        | some h =>
          let (curΩ', accTr') :=
            match h.read? curΩ with
            | some v =>
              if v.hasLoans then
                match synthPreReorgForHole? krate opaqueAdts aliasFuel curΩ h with
                | some (Ω_cl, tr_cl) => (Ω_cl, accTr ++ tr_cl)
                | none => (curΩ, accTr)
              else (curΩ, accTr)
            | none => (curΩ, accTr)
          match h.read? curΩ' with
          | some v' =>
            match tdlExpandStepForProj? pe h v' with
            | some stp =>
              match checkReorgStepWithEnv? krate opaqueAdts aliasFuel curΩ' stp with
              | some Ω_next => (Ω_next, accTr' ++ [stp])
              | none => (curΩ', accTr')
            | none => (curΩ', accTr')
          | none => (curΩ', accTr')
        | none => (curΩ, accTr)
      else (curΩ, accTr)
    | none => (curΩ, accTr)) (Ω₁, tr₁)
  let trAll :=
    if tr₂.length > tr₁.length then
      let (_, tr₃) := synthPreReorgForStmt? krate opaqueAdts aliasFuel Ω₂ s
      tr₂ ++ tr₃
    else tr₂
  if trAll.isEmpty then (Ω, [])
  else match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω trAll with
    | some Ω_fin => (Ω_fin, trAll)
    | none => (Ω₁, tr₁)

private def tdlSynthWithPre? {α : Type} (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (fd : FunDecl) (Ω : SymState) (s : Statement)
    (attempt : SymState → Option α) :
    Option (List ReorgStep × List StateRelStep × SymState × α) :=
  let preStorageDead? :=
    match s with
    | .StorageDead loc =>
      match tdlSynthStorageDeadPreRel? krate opaqueAdts aliasFuel fd Ω loc with
      | some (Ω₀, preRel) => (attempt Ω₀).map fun a => ([], preRel, Ω₀, a)
      | none => none
    | _ => none
  preStorageDead?.orElse fun _ =>
  match attempt Ω with
  | some a => some ([], [], Ω, a)
  | none =>
    let (Ω_re, preReorg) := tdlSynthPreReorgForStmt? krate opaqueAdts aliasFuel Ω s
    if !preReorg.isEmpty then
      match attempt Ω_re with
      | some a => some (preReorg, [], Ω_re, a)
      | none =>
        match tdlSynthMoveToAnonPreRel? krate opaqueAdts aliasFuel fd Ω_re s with
        | some (Ω₀, preRel) =>
          match tdlCheckPreRel? krate opaqueAdts aliasFuel fd Ω preReorg preRel with
          | some Ω₀' =>
            if Ω₀'.beq Ω₀ then (attempt Ω₀').map fun a => (preReorg, preRel, Ω₀', a) else none
          | none => none
        | none => none
    else
      match tdlSynthMoveToAnonPreRel? krate opaqueAdts aliasFuel fd Ω s with
      | some (Ω₀, preRel) =>
        match attempt Ω₀ with
        | some a => some ([], preRel, Ω₀, a)
        | none =>
          let (Ω₁, preReorg₂) := tdlSynthPreReorgForStmt? krate opaqueAdts aliasFuel Ω₀ s
          if preReorg₂.isEmpty then none
          else
            match tdlSynthMoveToAnonPreRel? krate opaqueAdts aliasFuel fd Ω₁ s with
            | _ =>
              -- Try reorg first if needed after moveToAnon? No: run preReorg₂ then moveToAnon on Ω!
              match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω preReorg₂ with
              | none => none
              | some Ω_r =>
                match tdlSynthMoveToAnonPreRel? krate opaqueAdts aliasFuel fd Ω_r s with
                | some (Ω_f, preRel₂) =>
                  match tdlCheckPreRel? krate opaqueAdts aliasFuel fd Ω preReorg₂ preRel₂ with
                  | some Ω_chk =>
                    if Ω_chk.beq Ω_f then (attempt Ω_chk).map fun a => (preReorg₂, preRel₂, Ω_chk, a) else none
                  | none => none
                | none => none
      | none => none

private def tdlTryRetPrepWithFuel? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (initRes? : Option InitSymResult) (Ω₀ : SymState) (prepFuel : Nat) :
    Option (Bool × Nat × SymState) :=
  match initRes? with
  | none =>
    match Ω₀.getLocal? 0 with
    | some (.live v_ret) => if v_ret.isOwnedReturned then some (true, prepFuel, Ω₀) else none
    | _ => none
  | some initRes =>
    match prepFinalSymDag? krate opaqueAdts initRes Ω₀ prepFuel (fdLocalSymTyHint? krate aliasFuel fd) with
    | some prepRes =>
      if (match prepRes.midState.getLocal? 0 with | some (.live v_ret) => v_ret.isOwnedReturned | _ => false) &&
         (match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω₀ prepRes.reorgTrace with
          | some m => m.beq prepRes.midState | none => false) &&
         tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel prepRes.midState prepRes.stateRelTrace &&
         (match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd prepRes.midState prepRes.stateRelTrace with
          | some e => e.beq prepRes.endState | none => false) then
        some (false, prepFuel, Ω₀)
      else none
    | none => none

private def tdlSynthRetCert? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (initRes? : Option InitSymResult) (Ω : SymState) :
    Option (SymStmtCert × Option SymState) :=
  let attempt (Ω₀ : SymState) : Option (Bool × Nat × SymState) :=
    (tdlTryRetPrepWithFuel? krate opaqueAdts aliasFuel fd initRes? Ω₀ 16).orElse fun _ =>
      tdlTryRetPrepWithFuel? krate opaqueAdts aliasFuel fd initRes? Ω₀ 32
  match tdlSynthWithPre? krate opaqueAdts aliasFuel fd Ω .Return attempt with
  | some (preReorg, preRel, _, isPlain, pf, Ω_preRet) =>
    if isPlain then some (.plain preReorg preRel [], some Ω_preRet)
    else some (.retPrep preReorg preRel pf, some Ω_preRet)
  | none =>
    match synthReturnTeardown? krate opaqueAdts Ω 8 64 with
    | some (.leaf trace _) =>
      match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω trace with
      | none => none
      | some Ω₀ =>
        match attempt Ω₀ with
        | some (isPlain, pf, Ω_preRet) =>
          if isPlain then some (.plain trace [] [], some Ω_preRet)
          else some (.retPrep trace [] pf, some Ω_preRet)
        | none => none
    | _ => none

private def tdlSynthBreakOrContinueCert? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (fd : FunDecl) (Ω : SymState) (tgt? : Option SymState) (allowBrkReorg : Bool) :
    Option SymStmtCert :=
  match tgt? with
  | none => none
  | some Ω_tgt =>
    if Ω.beq Ω_tgt then some (.plain [] [] [])
    else
      let tryRel (Ω_src : SymState) (preReorg : List ReorgStep) : Option SymStmtCert :=
        if Ω_src.beq Ω_tgt then some (.plain preReorg [] [])
        else match solveStateRel? krate opaqueAdts Ω_src Ω_tgt 64 with
          | none => none
          | some preRel =>
            if tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω_src preRel then
              match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω_src preRel with
              | some Ω₀ => if Ω₀.beq Ω_tgt then some (.plain preReorg preRel []) else none
              | none => none
            else none
      match tryRel Ω [] with
      | some c => some c
      | none =>
        if !allowBrkReorg then none
        else match synthBreakPostReorg? krate opaqueAdts Ω [] 64 with
          | none => none
          | some (_, preReorg) =>
            match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω preReorg with
            | none => none
            | some Ω_re => tryRel Ω_re preReorg

private def tdlCheckReturnSummary? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (fd : FunDecl) (initRes? : Option InitSymResult) (Ω : SymState) : Bool :=
  (tdlSynthRetCert? krate opaqueAdts aliasFuel fd initRes? Ω).isSome ||
  (synthReturnTeardown? krate opaqueAdts Ω 8 64).isSome

private def evalLoopSummaryIntArms? (krate : Crate)
    (evalBlk : SymState → List Statement → Option (LoopBodySummary × Option SymState))
    (allBranches : List Block) (Ω₁ : SymState) :
    List (ConstExpr × Nat) → Option (LoopBodySummary × List (Option SymState))
  | [] => some ({ contStates := [], brk0States := [] }, [])
  | (c, brIdx) :: rest =>
    match constExprMatchInt? krate c, allBranches[brIdx]? with
    | some _, some blk =>
      match evalBlk Ω₁ blk.statements, evalLoopSummaryIntArms? krate evalBlk allBranches Ω₁ rest with
      | some (s1, e1?), some (sRest, esRest) =>
        some ({ contStates := s1.contStates ++ sRest.contStates,
                brk0States := s1.brk0States ++ sRest.brk0States }, e1? :: esRest)
      | _, _ => none
    | _, _ => none

private def evalLoopSummaryEnumArms? (krate : Crate)
    (evalBlk : SymState → List Statement → Option (LoopBodySummary × Option SymState))
    (dataBranches : List (ConstExpr × Nat)) (fallback : Nat) (allBranches : List Block) :
    List ExpandEnumBranch → Option (LoopBodySummary × List (Option SymState))
  | [] => some ({ contStates := [], brk0States := [] }, [])
  | br :: rest =>
    let idx := switchTargetIdx dataBranches fallback fun c =>
      match constExprMatchInt? krate c with | some n => n == br.disc | none => false
    match allBranches[idx]? with
    | some blk =>
      match evalBlk br.state blk.statements,
            evalLoopSummaryEnumArms? krate evalBlk dataBranches fallback allBranches rest with
      | some (s1, e1?), some (sRest, esRest) =>
        some ({ contStates := s1.contStates ++ sRest.contStates,
                brk0States := s1.brk0States ++ sRest.brk0States }, e1? :: esRest)
      | _, _ => none
    | none => none

private def evalLoopSummaryAux? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
    (outerBrk outerCont : Nat → Option SymState) :
    Nat → Nat → (Nat → SymState → Option LoopBodySummary) → (Nat → SymState → Option LoopBodySummary) →
    SymState → List Statement → Option (LoopBodySummary × Option SymState)
  | 0, _, _, _, _, _ => none
  | _, 0, _, _, _, _ => none
  | _ + 1, _ + 1, _, _, Ω, [] =>
    some ({ contStates := [], brk0States := [] }, some Ω)
  | loopFuel + 1, stmtFuel + 1, onBrk, onCont, Ω, s :: rest =>
    let evalSub := fun Ω' ss' =>
      evalLoopSummaryAux? krate opaqueAdts aliasFuel fd spec argCount initRes?
        outerBrk outerCont (loopFuel + 1) stmtFuel onBrk onCont Ω' ss'
    let dummySynthBlock : BlockSynthFn := fun _ _ => none
    match s with
    | .Assign tmpPl (.Ref bPl .Mut) =>
      match rest with
      | .Call cCall destPl _uw :: rest' =>
        match tdlSynthWithPre? krate opaqueAdts aliasFuel fd Ω s (fun Ω₀ =>
            tebCheckShallowBoxDrop? krate opaqueAdts aliasFuel Ω₀ tmpPl bPl destPl cCall) with
        | some (_, _, _, Ω₃) => evalSub Ω₃ rest'
        | none =>
          match tdlSynthWithPre? krate opaqueAdts aliasFuel fd Ω s (fun Ω₀ =>
              tebRunStraightWithPostRel? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s []) with
          | some (_, _, _, Ω_fin) => evalSub Ω_fin rest
          | none => none
      | _ =>
        match tdlSynthWithPre? krate opaqueAdts aliasFuel fd Ω s (fun Ω₀ =>
            tebRunStraightWithPostRel? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s []) with
        | some (_, _, _, Ω_fin) => evalSub Ω_fin rest
        | none => none
    | .Assign _ _ | .SetDiscriminant _ _ | .StorageLive _ | .StorageDead _
    | .PlaceMention _ | .Drop _ _ _ _ | .Assert _ _ | .Call _ _ _ | .Nop =>
      match tdlSynthWithPre? krate opaqueAdts aliasFuel fd Ω s (fun Ω₀ =>
          tebRunStraightWithPostRel? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s []) with
      | some (_, _, _, Ω_fin) => evalSub Ω_fin rest
      | none => none
    | .Return =>
      if !rest.isEmpty then none
      else if tdlCheckReturnSummary? krate opaqueAdts aliasFuel fd initRes? Ω then
        some ({ contStates := [], brk0States := [] }, none)
      else none
    | .Break d =>
      (onBrk d Ω).map fun sum => (sum, none)
    | .Continue d =>
      (onCont d Ω).map fun sum => (sum, none)
    | .Panic _ _ | .UnwindTerminate _ | .UnwindResume | .UndefinedBehavior | .Unsupported _ =>
      some ({ contStates := [], brk0States := [] }, none)
    | .Switch data branches =>
      let handleArms (swSum : LoopBodySummary) (join? : Option SymState) :
          Option (LoopBodySummary × Option SymState) :=
        match join? with
        | none => some (swSum, none)
        | some Ω_j =>
          (evalSub Ω_j rest).map fun (rSum, rEnd?) =>
            ({ contStates := swSum.contStates ++ rSum.contStates,
               brk0States := swSum.brk0States ++ rSum.brk0States }, rEnd?)
      let attempt (Ω₀ : SymState) : Option (LoopBodySummary × Option SymState) :=
        let concreteBool? : Option (LoopBodySummary × Option SymState) :=
          match dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
          | some (.bool b, .scalar .Bool, Ω₁) =>
            let idx := switchTargetIdx data.branches data.fallback fun c =>
              match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false
            match branches[idx]? with
            | some blk =>
              (evalSub Ω₁ blk.statements).bind fun (aSum, aEnd?) =>
                match aEnd? with
                | none => handleArms aSum none
                | some Ω_e =>
                  if Ω_e.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_e then
                    handleArms aSum (some Ω_e)
                  else none
            | none => none
          | _ => none
        let concreteEnum? : Option (LoopBodySummary × Option SymState) :=
          match data.scrutinee with
          | .Copy pl =>
            match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω₀ pl with
            | some (sp, Ω₁) =>
              if !dagPrep_checkPlaceBounds Ω₁ sp then none
              else match resolvePlaceRead? Ω₁ sp 16 with
              | some t =>
                if !t.isHoleTarget then none
                else match t.read? Ω₁, placeSymTy? krate aliasFuel pl with
                | some v_raw, some adtTy =>
                  match v_raw.stripLoans with
                  | .variant tyId vid disc fs =>
                    if !valMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy then none
                    else
                      let idx := switchTargetIdx data.branches data.fallback fun c =>
                        match constExprMatchInt? krate c with | some n => n == disc | none => false
                      match branches[idx]? with
                      | some blk =>
                        (evalSub Ω₁ blk.statements).bind fun (aSum, aEnd?) =>
                          match aEnd? with
                          | none => handleArms aSum none
                          | some Ω_e =>
                            if Ω_e.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_e then
                              handleArms aSum (some Ω_e)
                            else none
                      | none => none
                  | _ => none
                | _, _ => none
              | none => none
            | none => none
          | _ => none
        let symBool? : Option (LoopBodySummary × Option SymState) :=
          match dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
          | some (.sym _ (.scalar .Bool), .scalar .Bool, Ω₁) =>
            let idxT := switchTargetIdx data.branches data.fallback fun c =>
              match constExprMatchInt? krate c with | some n => n == 1 | none => false
            let idxF := switchTargetIdx data.branches data.fallback fun c =>
              match constExprMatchInt? krate c with | some n => n == 0 | none => false
            match branches[idxT]?, branches[idxF]? with
            | some blkT, some blkF =>
              match evalSub Ω₁ blkT.statements, evalSub Ω₁ blkF.statements with
              | some (sT, tEnd?), some (sF, fEnd?) =>
                match tdlJoinSwitchArms? krate opaqueAdts aliasFuel fd [tEnd?, fEnd?] with
                | some (join?, _) =>
                  let monoOk := match join? with
                    | some Ω_j => Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j
                    | none => true
                  if monoOk then
                    handleArms
                      { contStates := sT.contStates ++ sF.contStates,
                        brk0States := sT.brk0States ++ sF.brk0States } join?
                  else none
                | none => none
              | _, _ => none
            | _, _ => none
          | _ => none
        let symInt? : Option (LoopBodySummary × Option SymState) :=
          match dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
          | some (_, .scalar (.Integer _), Ω₁) =>
            match branches[data.fallback]? with
            | some blkD =>
              match evalLoopSummaryIntArms? krate evalSub branches Ω₁ data.branches,
                    evalSub Ω₁ blkD.statements with
              | some (sA, armEnds?), some (sD, defEnd?) =>
                match tdlJoinSwitchArms? krate opaqueAdts aliasFuel fd (armEnds? ++ [defEnd?]) with
                | some (join?, _) =>
                  let monoOk := match join? with
                    | some Ω_j => Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j
                    | none => true
                  if monoOk then
                    handleArms
                      { contStates := sA.contStates ++ sD.contStates,
                        brk0States := sA.brk0States ++ sD.brk0States } join?
                  else none
                | none => none
              | _, _ => none
            | none => none
          | _ => none
        let symEnum? : Option (LoopBodySummary × Option SymState) :=
          match data.scrutinee with
          | .Copy pl =>
            match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω₀ pl with
            | some (sp, Ω₁) =>
              if !dagPrep_checkPlaceBounds Ω₁ sp then none
              else match resolvePlace? Ω₁ sp 16 with
              | some h_scrut =>
                let tid? := match h_scrut.read? Ω₁ with
                  | some (.sym _ (.adt tid _ _ _ _)) | some (.symB _ (.adt tid _ _ _ _)) => some tid
                  | _ => none
                match tid? with
                | some tyId =>
                  match expandSymEnum? krate opaqueAdts Ω₁ (.symHole h_scrut) tyId with
                  | some enumBranches =>
                    match evalLoopSummaryEnumArms? krate evalSub data.branches data.fallback branches enumBranches with
                    | some (sE, armEnds?) =>
                      match tdlJoinSwitchArms? krate opaqueAdts aliasFuel fd armEnds? with
                      | some (join?, _) =>
                        let monoOk := match join? with
                          | some Ω_j => Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j
                          | none => true
                        if monoOk then handleArms sE join? else none
                      | none => none
                    | none => none
                  | none => none
                | none => none
              | none => none
            | none => none
          | _ => none
        let _ := dummySynthBlock
        concreteBool?.orElse (fun _ => concreteEnum?.orElse (fun _ =>
          symBool?.orElse (fun _ => symInt?.orElse (fun _ => symEnum?))))
      (tdlSynthWithPre? krate opaqueAdts aliasFuel fd Ω s attempt).bind fun (_, _, _, res) => some res
    | .Loop innerBody =>
      let innerEval? (Ω_c : SymState) : Option LoopBodySummary :=
        (evalLoopSummaryAux? krate opaqueAdts aliasFuel fd spec argCount initRes?
          outerBrk outerCont loopFuel (tdlStmtsFuel innerBody.statements + 1)
          (fun d Ω_x => match d with
            | 0 => some { contStates := [], brk0States := [Ω_x] }
            | d' + 1 => onBrk d' Ω_x)
          (fun d Ω_x => match d with
            | 0 => some { contStates := [Ω_x], brk0States := [] }
            | d' + 1 => onCont d' Ω_x)
          Ω_c innerBody.statements).map fun (sum, fall?) =>
            match fall? with
            | some Ω_f => { sum with contStates := sum.contStates ++ [Ω_f] }
            | none => sum
      match synthesizeLoopInvariant? krate opaqueAdts innerEval? Ω [] 4 64 64
          (fdLocalSymTyHint? krate aliasFuel fd) with
      | none => none
      | some innerCert =>
        let brk0Join? := innerCert.postBreak?.map Prod.fst
        match brk0Join? with
        | none =>
          if rest.isEmpty then some ({ contStates := [], brk0States := [] }, none) else none
        | some Ω_a => evalSub Ω_a rest
termination_by loopFuel stmtFuel _ _ _ _ => (loopFuel, stmtFuel)

/-- Collect `LoopBodySummary` (`contStates`, `brk0States`) by symbolically executing `bodyStmts` from `Ω_cand`. -/
def evalLoopBodySummary? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
    (brkPost contPost : Nat → Option SymState) (loopFuel : Nat) (bodyStmts : List Statement)
    (Ω_cand : SymState) : Option LoopBodySummary :=
  (evalLoopSummaryAux? krate opaqueAdts aliasFuel fd spec argCount initRes?
    brkPost contPost (loopFuel + 1) (tdlStmtsFuel bodyStmts + 1)
    (fun d Ω_x => match d with
      | 0 => some { contStates := [], brk0States := [Ω_x] }
      | d' + 1 => if (brkPost d').isSome then some { contStates := [], brk0States := [] } else none)
    (fun d Ω_x => match d with
      | 0 => some { contStates := [Ω_x], brk0States := [] }
      | d' + 1 => if (contPost d').isSome then some { contStates := [], brk0States := [] } else none)
    Ω_cand bodyStmts).map fun (sum, fall?) =>
      match fall? with
      | some Ω_f => { sum with contStates := sum.contStates ++ [Ω_f] }
      | none => sum

private def tdlSynthStraightTail? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (Ω : SymState) (s : Statement)
    (restIsEmpty : Bool) (normalTarget? : Option SymState) :
    Option (SymStmtCert × Option SymState) :=
  let attempt (Ω₀ : SymState) : Option (List StateRelStep × SymState) :=
    match dagPrep_checkStraightStep? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s with
    | none => none
    | some Ω_mid =>
      if !tebStaticLoansMonoB Ω₀ Ω_mid then none
      else match restIsEmpty, normalTarget? with
      | true, some Ω_tgt =>
        if Ω_mid.beq Ω_tgt then
          if Ω_mid.checkBoxDerefPtrsAlive 16 then some ([], Ω_mid) else none
        else match solveStateRel? krate opaqueAdts Ω_mid Ω_tgt 64 with
          | none => none
          | some postRel =>
            if tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω_mid postRel then
              match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω_mid postRel with
              | some Ω_fin => if Ω_fin.beq Ω_tgt then some (postRel, Ω_fin) else none
              | none => none
            else none
      | _, _ =>
        if Ω_mid.checkBoxDerefPtrsAlive 16 then some ([], Ω_mid) else none
  (tdlSynthWithPre? krate opaqueAdts aliasFuel fd Ω s attempt).map fun (preReorg, preRel, _, postRel, Ω_fin) =>
    (.plain preReorg preRel postRel, some Ω_fin)

mutual
  /-- Full computable statement certificate synthesizer supporting straight-line statements,
      `shallowBoxDrop`, `Switch`, `Return` teardown, `Break`/`Continue` post-reorg, and
      4-pass `Loop` invariant synthesis (`M76`). -/
  def synthStmtCert? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
      (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
      (loopFuel stmtFuel : Nat)
      (Ω : SymState) (s : Statement) (rest : List Statement)
      (brkPost contPost : Nat → Option SymState := fun _ => none)
      (normalTarget? : Option SymState := none) :
      Option (SymStmtCert × Option SymState × List Statement × Option SymState) :=
    match loopFuel, stmtFuel with
    | 0, _ | _, 0 => none
    | loopFuel' + 1, stmtFuel' + 1 =>
      let synthArm : BlockSynthFn := fun Ω' ss' =>
        synthBlockCertAux? krate opaqueAdts aliasFuel fd spec argCount initRes?
          (loopFuel' + 1) stmtFuel' Ω' ss' brkPost contPost none
      match s with
      | .Assign tmpPl (.Ref bPl .Mut) =>
        match rest with
        | .Call cCall destPl _uw :: rest' =>
          let tryShallow? := tdlSynthWithPre? krate opaqueAdts aliasFuel fd Ω s fun Ω₀ =>
            match tebCheckShallowBoxDrop? krate opaqueAdts aliasFuel Ω₀ tmpPl bPl destPl cCall with
            | none => none
            | some Ω₃ =>
              match rest'.isEmpty, normalTarget? with
              | true, some Ω_tgt => if Ω₃.beq Ω_tgt then some Ω₃ else none
              | _, _ => some Ω₃
          match tryShallow? with
          | some (preReorg, preRel, _, Ω₃) => some (.shallowBoxDrop preReorg preRel, some Ω₃, rest', none)
          | none =>
            (tdlSynthStraightTail? krate opaqueAdts aliasFuel fd spec argCount Ω s rest.isEmpty normalTarget?).map
              fun (c, next?) => (c, next?, rest, none)
        | _ =>
          (tdlSynthStraightTail? krate opaqueAdts aliasFuel fd spec argCount Ω s rest.isEmpty normalTarget?).map
            fun (c, next?) => (c, next?, rest, none)
      | .Assign _ _ | .SetDiscriminant _ _ | .StorageLive _ | .StorageDead _
      | .PlaceMention _ | .Drop _ _ _ _ | .Assert _ _ | .Call _ _ _ | .Nop =>
        (tdlSynthStraightTail? krate opaqueAdts aliasFuel fd spec argCount Ω s rest.isEmpty normalTarget?).map
          fun (c, next?) => (c, next?, rest, none)
      | .Return =>
        if !rest.isEmpty then none
        else (tdlSynthRetCert? krate opaqueAdts aliasFuel fd initRes? Ω).map fun (c, pr?) => (c, none, [], pr?)
      | .Break d =>
        (tdlSynthBreakOrContinueCert? krate opaqueAdts aliasFuel fd Ω (brkPost d) (d == 0)).map
          fun c => (c, none, rest, none)
      | .Continue d =>
        (tdlSynthBreakOrContinueCert? krate opaqueAdts aliasFuel fd Ω (contPost d) false).map
          fun c => (c, none, rest, none)
      | .Panic _ _ | .UnwindTerminate _ | .UnwindResume | .UndefinedBehavior | .Unsupported _ =>
        some (.plain [] [] [], none, rest, none)
      | .Switch _ _ =>
        let rawSw? :=
          (synthNonLoopStmtCert? krate opaqueAdts aliasFuel fd spec argCount initRes?
              synthArm Ω s rest brkPost contPost).orElse fun _ =>
            let (Ω_re, preReorg) := tdlSynthPreReorgForStmt? krate opaqueAdts aliasFuel Ω s
            if preReorg.isEmpty then none
            else (synthNonLoopStmtCert? krate opaqueAdts aliasFuel fd spec argCount initRes?
                synthArm Ω_re s rest brkPost contPost).map fun (c, n?, rm, rt?) =>
              (tdlPrependPreToCert preReorg [] c, n?, rm, rt?)
        match rawSw? with
        | none => none
        | some (c, next?, rem, ret?) =>
          match rest.isEmpty, normalTarget? with
          | true, some Ω_tgt =>
            match next? with
            | none => some (c, none, rem, ret?)
            | some _ =>
              (tdlAlignSwitchTail? krate opaqueAdts aliasFuel fd Ω Ω_tgt c).map fun c' =>
                (c', some Ω_tgt, rem, ret?)
          | _, _ => some (c, next?, rem, ret?)
      | .Loop body =>
        let evalBody? := evalLoopBodySummary? krate opaqueAdts aliasFuel fd spec argCount initRes?
          brkPost contPost loopFuel' body.statements
        match synthesizeLoopInvariant? krate opaqueAdts evalBody? Ω [] 4 64 64
            (fdLocalSymTyHint? krate aliasFuel fd) with
        | none => none
        | some cert =>
          if !tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω cert.initTrace then none
          else match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω cert.initTrace with
          | none => none
          | some Ω_i =>
            if !Ω_i.beq cert.Ω_inv then none
            else
              let brk0Join? := cert.postBreak?.map Prod.fst
              let contOk := match brk0Join? with
                | some Ω_a => Ω_a.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω Ω_a
                | none => rest.isEmpty
              if !contOk then none
              else
                let brkPostLoop : Nat → Option SymState
                  | 0 => brk0Join?
                  | d + 1 => brkPost d
                let contPostLoop : Nat → Option SymState
                  | 0 => some cert.Ω_inv
                  | d + 1 => contPost d
                match synthBlockCertAux? krate opaqueAdts aliasFuel fd spec argCount initRes?
                    loopFuel' (tdlStmtsFuel body.statements + 1)
                    cert.Ω_inv body.statements brkPostLoop contPostLoop (some cert.Ω_inv) with
                | none => none
                | some (bodyCerts, bodyEnd?, rBody?) =>
                  let tailOk := match bodyEnd? with
                    | some Ω_bEnd => Ω_bEnd.beq cert.Ω_inv
                    | none => true
                  if !tailOk then none
                  else
                    let loopCert := SymStmtCert.loop [] [] cert.Ω_inv cert.initTrace bodyCerts brk0Join?
                    some (loopCert, brk0Join?, rest, rBody?)
  termination_by (loopFuel, stmtFuel)
  decreasing_by
    all_goals (simp_wf; first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega))

  /-- Recursive block certificate synthesizer supporting loops, branches, and optional `normalTarget?`. -/
  def synthBlockCertAux? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
      (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
      (loopFuel stmtFuel : Nat)
      (Ω : SymState) (ss : List Statement)
      (brkPost contPost : Nat → Option SymState := fun _ => none)
      (normalTarget? : Option SymState := none) :
      Option (List SymStmtCert × Option SymState × Option SymState) :=
    match loopFuel, stmtFuel with
    | 0, _ | _, 0 => none
    | loopFuel' + 1, stmtFuel' + 1 =>
      match ss with
      | [] =>
        match normalTarget? with
        | none => some ([], some Ω, none)
        | some Ω_tgt => if Ω.beq Ω_tgt then some ([], some Ω, none) else none
      | s :: rest =>
        match synthStmtCert? krate opaqueAdts aliasFuel fd spec argCount initRes?
            (loopFuel' + 1) stmtFuel' Ω s rest brkPost contPost normalTarget? with
        | none => none
        | some (c, none, rem, r?) =>
          if rem.isEmpty then some ([c], none, r?) else none
        | some (c, some Ω_next, rem, r1?) =>
          (synthBlockCertAux? krate opaqueAdts aliasFuel fd spec argCount initRes?
              (loopFuel' + 1) stmtFuel' Ω_next rem brkPost contPost normalTarget?).map
            fun (cs, end?, r2?) => (c :: cs, end?, r1?.orElse (fun _ => r2?))
  termination_by (loopFuel, stmtFuel)
  decreasing_by
    all_goals (simp_wf; first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega))
end

/-- Top-level block certificate synthesizer (default max loop nesting depth `8`). -/
def synthBlockCert? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
    (Ω : SymState) (ss : List Statement)
    (brkPost contPost : Nat → Option SymState := fun _ => none)
    (normalTarget? : Option SymState := none) (loopDepth : Nat := 8) :
    Option (List SymStmtCert × Option SymState × Option SymState) :=
  synthBlockCertAux? krate opaqueAdts aliasFuel fd spec argCount initRes?
    (loopDepth + 1) (tdlStmtsFuel ss + 1) Ω ss brkPost contPost normalTarget?

/-- Top-level computable `SymBodyCert` synthesizer supporting loops, switches, calls,
    `.moveToAnon`, and `.Return` teardown, gated by BOTH `checkBorrowChecksCharon?`
    and `tebCheckCharonExtractCompat?` (`M76`). -/
def synthBodyCert? (krate : Crate) (fd : FunDecl)
    (opaqueAdts : List TypeDeclId := []) (aliasFuel : Nat := 64)
    (spec : SymOracleSpec := {}) (loopDepth : Nat := 8) : Option SymBodyCert :=
  match fd.body with
  | none => none
  | some sb =>
    match mkInitSymResult? krate fd aliasFuel with
    | none => none
    | some initRes =>
      match synthBlockCert? krate opaqueAdts aliasFuel fd spec sb.argCount (some initRes)
          initRes.state sb.body.statements (fun _ => none) (fun _ => none) none loopDepth with
      | some (certs, none, some preRetState) =>
        let cand16 : SymBodyCert := { stmts := certs, preRetState, prepFuel := 16 }
        if checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel spec cand16 &&
           tebCheckCharonExtractCompat? krate fd opaqueAdts aliasFuel spec cand16 then
          some cand16
        else
          let cand32 : SymBodyCert := { stmts := certs, preRetState, prepFuel := 32 }
          if checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel spec cand32 &&
             tebCheckCharonExtractCompat? krate fd opaqueAdts aliasFuel spec cand32 then
            some cand32
          else none
      | _ => none

theorem synthBodyCert?_sound {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId} {aliasFuel : Nat} {spec : SymOracleSpec} {loopDepth : Nat}
    {cert : SymBodyCert}
    (h : synthBodyCert? krate fd opaqueAdts aliasFuel spec loopDepth = some cert) :
    checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel spec cert = true ∧
    tebCheckCharonExtractCompat? krate fd opaqueAdts aliasFuel spec cert = true := by
  dsimp only [synthBodyCert?] at h
  cases hsb : fd.body with
  | none => rw [hsb] at h; cases h
  | some sb =>
    rw [hsb] at h; dsimp only at h
    cases hinit : mkInitSymResult? krate fd aliasFuel with
    | none => rw [hinit] at h; cases h
    | some initRes =>
      rw [hinit] at h; dsimp only at h
      cases hsyn : synthBlockCert? krate opaqueAdts aliasFuel fd spec sb.argCount (some initRes)
          initRes.state sb.body.statements (fun _ => none) (fun _ => none) none loopDepth with
      | none => rw [hsyn] at h; cases h
      | some res =>
        rcases res with ⟨certs, end?, preRet?⟩
        rw [hsyn] at h
        cases end? with
        | some _ => cases h
        | none =>
          cases preRet? with
          | none => cases h
          | some preRetState =>
            dsimp only at h
            split at h
            · rename_i hok
              simp only [Option.some.injEq] at h; subst h
              exact Bool.and_eq_true _ _ |>.mp hok
            · split at h
              · rename_i hok2
                simp only [Option.some.injEq] at h; subst h
                exact Bool.and_eq_true _ _ |>.mp hok2
              · cases h

/-- Top-level computable `SymDropGlueCert` synthesizer gated by `checkBorrowChecksDropGlue?`
    and `tebCheckDropGlueExtractCompat?` (`M76`). -/
def synthDropGlueCert? (krate : Crate) (fd : FunDecl) (ty : SymTy) (ptrLoan : LLBC.Loan)
    (v_init : SymVal) (Ω₀ : SymState)
    (opaqueAdts : List TypeDeclId := []) (aliasFuel : Nat := 64)
    (spec : SymOracleSpec := {}) (loopDepth : Nat := 8) : Option SymDropGlueCert :=
  match fd.body with
  | none => none
  | some sb =>
    match synthBlockCert? krate opaqueAdts aliasFuel fd spec sb.argCount none
        Ω₀ sb.body.statements (fun _ => none) (fun _ => none) none loopDepth with
    | some (certs, none, some preRetState) =>
      let cert : SymDropGlueCert := { stmts := certs, endState := preRetState }
      if checkBorrowChecksDropGlue? krate fd ty ptrLoan v_init Ω₀ opaqueAdts aliasFuel spec cert &&
         tebCheckDropGlueExtractCompat? krate fd ty v_init Ω₀ opaqueAdts aliasFuel spec cert then
        some cert
      else none
    | _ => none

theorem synthDropGlueCert?_sound {krate : Crate} {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan}
    {v_init : SymVal} {Ω₀ : SymState} {opaqueAdts : List TypeDeclId} {aliasFuel : Nat}
    {spec : SymOracleSpec} {loopDepth : Nat} {cert : SymDropGlueCert}
    (h : synthDropGlueCert? krate fd ty ptrLoan v_init Ω₀ opaqueAdts aliasFuel spec loopDepth = some cert) :
    checkBorrowChecksDropGlue? krate fd ty ptrLoan v_init Ω₀ opaqueAdts aliasFuel spec cert = true ∧
    tebCheckDropGlueExtractCompat? krate fd ty v_init Ω₀ opaqueAdts aliasFuel spec cert = true := by
  dsimp only [synthDropGlueCert?] at h
  cases hsb : fd.body with
  | none => rw [hsb] at h; cases h
  | some sb =>
    rw [hsb] at h; dsimp only at h
    cases hsyn : synthBlockCert? krate opaqueAdts aliasFuel fd spec sb.argCount none
        Ω₀ sb.body.statements (fun _ => none) (fun _ => none) none loopDepth with
    | none => rw [hsyn] at h; cases h
    | some res =>
      rcases res with ⟨certs, end?, preRet?⟩
      rw [hsyn] at h
      cases end? with
      | some _ => cases h
      | none =>
        cases preRet? with
        | none => cases h
        | some preRetState =>
          dsimp only at h
          split at h
          · rename_i hok
            simp only [Option.some.injEq] at h; subst h
            exact Bool.and_eq_true _ _ |>.mp hok
          · cases h

/-- End-to-end polymorphic packager: synthesizes `cert ← synthBodyCert?` and returns the
    kernel-verified `BorrowChecksCharonGen` witness for `canonicalPolyFnITreeModel` (`M76`). -/
noncomputable def certifyCanonicalFn? {Eff : Effect.{0}} (krate : Crate) (fd : FunDecl)
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (opaqueAdts : List TypeDeclId := [])
    (calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel := {})
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (spec : SymOracleSpec := {}) (loopDepth : Nat := 8)
    (hspec : CalleeSpecTableMatches spec calleeSpecs := by exact CalleeSpecTableMatches_default)
    (hsglob : ∀ tyCarriers constVals layouts dicts,
        ∀ initRes, mkInitSymResult? krate fd aliasFuel = some initRes →
        StaticGlobalSigValid initRes.state (l1Env.sglobOf tyCarriers constVals layouts dicts) := by
      intros; exact StaticGlobalSig.empty_valid _ _) :
    Option (Σ cert : SymBodyCert,
      BorrowChecksCharonGen krate fd adtMap aliasFuel
        (canonicalPolyFnITreeModel krate fd adtMap aliasFuel opaqueAdts calleeSpecs l1Env spec cert)
        opaqueAdts calleeSpecs l1Env) :=
  match hsyn : synthBodyCert? krate fd opaqueAdts aliasFuel spec loopDepth with
  | none => none
  | some cert =>
    let hpair := synthBodyCert?_sound hsyn
    some ⟨cert, mkCanonicalBorrowChecksCharonGen hspec hpair.1 hpair.2 hsglob⟩

/-- End-to-end `drop_glue` packager: synthesizes `cert ← synthDropGlueCert?` and returns the
    kernel-verified `BorrowChecksDropGlue` witness for `canonicalDropGlueModel` (`M76`). -/
noncomputable def certifyCanonicalDropGlue? {Eff : Effect.{0}} (krate : Crate) (fd : FunDecl)
    (ty : SymTy) (ptrLoan : LLBC.Loan) (v_init : SymVal) (Ω₀ : SymState)
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (opaqueAdts : List TypeDeclId := [])
    (calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel := {})
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (spec : SymOracleSpec := {}) (loopDepth : Nat := 8)
    (hspec : CalleeSpecTableMatches spec calleeSpecs := by exact CalleeSpecTableMatches_default)
    (hsglob : ∀ tyCarriers constVals layouts dicts,
        StaticGlobalSigValid Ω₀ (l1Env.sglobOf tyCarriers constVals layouts dicts) := by
      intros; exact StaticGlobalSig.empty_valid _ _) :
    Option (Σ cert : SymDropGlueCert,
      BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel
        (canonicalDropGlueModel krate fd ty v_init Ω₀ adtMap aliasFuel opaqueAdts calleeSpecs l1Env spec cert)
        opaqueAdts calleeSpecs l1Env) :=
  match hsyn : synthDropGlueCert? krate fd ty ptrLoan v_init Ω₀ opaqueAdts aliasFuel spec loopDepth with
  | none => none
  | some cert =>
    let hpair := synthDropGlueCert?_sound hsyn
    some ⟨cert, mkCanonicalBorrowChecksDropGlue hspec hpair.1 hpair.2 hsglob⟩

end LoopAndCertSynth

/-! ## Section 2: Signature-Only `InferRemSlots` & Multi-Hop DAG Outlives Integration -/

section DagSigInferenceIntegration

/-- Result of signature-only `InferRemSlots` entry inference paired with certified body synthesis
    and `prepFinalSymDag?` return-prep resolution (`0` manual slot annotations). -/
structure DagInferAndCertResult where
  entry   : DagFnSigInitResult
  cert    : SymBodyCert
  prepRes : FinalSymPrepResult

/-- Signature-only pipeline: infers `InferredSigSlots` + `InitSymDag` purely from `(krate, fd)`,
    synthesizes `cert : SymBodyCert`, and resolves multi-hop DAG `FinalSymPrepResult`. -/
def tdlInferAndInitFn? (krate : Crate) (fd : FunDecl)
    (opaqueAdts : List TypeDeclId := []) (aliasFuel : Nat := 64)
    (spec : SymOracleSpec := {}) (loopDepth : Nat := 8) :
    Option DagInferAndCertResult :=
  match initDagFnEntry? krate fd aliasFuel, synthBodyCert? krate fd opaqueAdts aliasFuel spec loopDepth with
  | some entry, some cert =>
    (prepFinalSymDag? krate opaqueAdts entry.initRes cert.preRetState cert.prepFuel
      (fdLocalSymTyHint? krate aliasFuel fd)).map fun prepRes =>
      { entry, cert, prepRes }
  | _, _ => none

theorem tdlInferAndInitFn?_sound {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId} {aliasFuel : Nat} {spec : SymOracleSpec} {loopDepth : Nat}
    {res : DagInferAndCertResult}
    (h : tdlInferAndInitFn? krate fd opaqueAdts aliasFuel spec loopDepth = some res) :
    inferSigSlots? krate aliasFuel fd = some res.entry.info ∧
    res.entry.info.isDag = true ∧
    InitSymDag krate fd aliasFuel res.entry.initRes.info res.entry.initRes.mainAbsIds
      res.entry.initRes.pipeAbsIds res.entry.initRes.extEntries res.entry.initRes.extEntriesPipe
      res.entry.initRes.paramVals res.entry.initRes.state ∧
    FinalSymDag krate res.entry.initRes res.prepRes.endState opaqueAdts
      res.prepRes.finalState res.prepRes.contract ∧
    checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel spec res.cert = true ∧
    tebCheckCharonExtractCompat? krate fd opaqueAdts aliasFuel spec res.cert = true := by
  dsimp only [tdlInferAndInitFn?] at h
  cases he : initDagFnEntry? krate fd aliasFuel with
  | none => rw [he] at h; cases h
  | some entry =>
    cases hs : synthBodyCert? krate fd opaqueAdts aliasFuel spec loopDepth with
    | none => rw [he, hs] at h; cases h
    | some cert =>
      rw [he, hs] at h
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨prepRes, hp, rfl⟩
      obtain ⟨hinf, hdag, _, hInit⟩ := initDagFnEntry?_sound he
      obtain ⟨hchk, hcomp⟩ := synthBodyCert?_sound hs
      have hfin := (prepFinalSymDag?_sound hp).2.2.2.2
      exact ⟨hinf, hdag, hInit, hfin, hchk, hcomp⟩

end DagSigInferenceIntegration

@[cbv_eval] theorem list_findSome?_cons_cbv {α β : Type _} (f : α → Option β) (a : α) (xs : List α) :
    (a :: xs).findSome? f = (f a).orElse (fun _ => xs.findSome? f) := by
  dsimp only [List.findSome?]
  cases f a <;> rfl

/-! ## Section 3: Kernel-Checked `by cbv` End-to-End & `BorrowChecksCharonGen` Canaries -/

section M76Canaries

@[cbv_eval] private theorem tdl_array_getElem?_toList {α : Type _} (a : Array α) (i : Nat) :
    a[i]? = a.toList[i]? :=
  Array.getElem?_toList.symm

private abbrev tdlU64LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U64))
private abbrev tdlU32LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U32))
private abbrev tdlIsizeLLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Signed .Isize))
private abbrev tdlUnitLLBC : MiniRust.LLBC.Reg.Ty :=
  .Adt { id := 9, generics := { regions := [], types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) }
private abbrev tdlU64Sym : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev tdlR (i : Nat) : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := i, isFree := true }
private abbrev tdlMut (r : MiniRust.LLBC.Reg.Region) (t : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Ty := .Ref t .Mut r
private abbrev tdlLoc (i : LocalId) (t : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Place := { kind := .Local i, ty := t }
private abbrev tdlDeref (p : MiniRust.LLBC.Reg.Place) (t : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Place :=
  { kind := .Projection p .Deref, ty := t }

private def tdlUnitRval : Rvalue :=
  .Aggregate (.Adt { id := 9, generics := { regions := [], types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) } none none) []

private def tdlCanEmptyCrate : Crate :=
  { crateName := "m76_canary", targets := [], typeDecls := #[],
    funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private def tdlOptTypeDecl : TypeDecl :=
  { id := 0
    itemMeta := { name := "Option", shortName := "Option" }
    generics := { numRegions := 0, numTypes := 1 }
    kind := .Enum
      [ { name := "None", fields := [], discriminant := { ty := .Signed .Isize, value := 0 } }
      , { name := "Some", fields := [{ name := "0", ty := .TypeVar { depth := 0, id := 0 } }],
          discriminant := { ty := .Signed .Isize, value := 1 } } ]
    layouts := [], monoLayouts := [] }

private def tdlOptCrate : Crate :=
  { crateName := "m76_opt_loop_canary", targets := [], typeDecls := #[some tdlOptTypeDecl],
    funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private def tdlOptMutU32Tref : TypeDeclRef :=
  { id := 0
    generics := { regions := [], types := [tdlMut (tdlR 0) tdlU32LLBC], constGenerics := [], traitRefs := [] }
    builtin := none }

private def tdlOptMutU32LLBC : MiniRust.LLBC.Reg.Ty := .Adt tdlOptMutU32Tref

private def tdlOptSomeFieldPl : MiniRust.LLBC.Reg.Place :=
  { kind := .Projection (tdlLoc 1 tdlOptMutU32LLBC) (.Field (some 1) 0)
    ty := tdlMut (tdlR 0) tdlU32LLBC }

/-- **Canary (a) (`Option<&'0 mut u32>` `Loop` + `Switch` + `Break` + `&mut` mutation)**:
    `fn sum_or_zero_loop(mut opt: Option<&'0 mut u32>) -> u32`:
    widens entry `.symB` invariant across `None` (`Break 0`) and `Some(r)` (`*r = 1; acc += 1; opt = None`),
    synthesized end-to-end by `synthBodyCert?` and verified for `checkBorrowChecksCharon?` and
    `tebCheckCharonExtractCompat?` inside the Lean kernel (`by cbv`). -/
private def tdlCanOptLoopBody : List Statement :=
  [ .Switch
      { scrutinee := .Copy (tdlLoc 1 tdlOptMutU32LLBC)
        branches :=
          [ ({ kind := .Integer { ty := .Signed .Isize, value := 0 }, ty := tdlIsizeLLBC }, 0)
          , ({ kind := .Integer { ty := .Signed .Isize, value := 1 }, ty := tdlIsizeLLBC }, 1) ]
        fallback := 0 }
      [ { statements := [ .Break 0 ] }
      , { statements :=
            [ .Assign (tdlDeref tdlOptSomeFieldPl tdlU32LLBC)
                (.Use (.Const { kind := .Integer { ty := .Unsigned .U32, value := 1 }, ty := tdlU32LLBC }))
            , .Assign (tdlLoc 0 tdlU32LLBC)
                (.BinaryOp (.Add .Wrap)
                  (.Copy (tdlLoc 0 tdlU32LLBC))
                  (.Const { kind := .Integer { ty := .Unsigned .U32, value := 1 }, ty := tdlU32LLBC }))
            , .Assign (tdlLoc 1 tdlOptMutU32LLBC)
                (.Aggregate (.Adt tdlOptMutU32Tref (some 0) none) []) ] } ] ]

private def tdlCanOptLoopFd : FunDecl :=
  { id := 0, itemMeta := { name := "sum_or_zero_loop", shortName := "sum_or_zero_loop" }
    generics := { numRegions := 1 }
    signature := { inputs := [tdlOptMutU32LLBC], output := tdlU32LLBC }
    body := some
      { argCount := 1
        locals := [ { index := 0, ty := tdlU32LLBC }
                  , { index := 1, ty := tdlOptMutU32LLBC } ]
        body := { statements :=
          [ .StorageLive 0
          , .Assign (tdlLoc 0 tdlU32LLBC)
              (.Use (.Const { kind := .Integer { ty := .Unsigned .U32, value := 0 }, ty := tdlU32LLBC }))
          , .Loop { statements := tdlCanOptLoopBody }
          , .Return ] } } }

private example :
    (match synthBodyCert? tdlOptCrate tdlCanOptLoopFd with
     | some cert =>
       checkBorrowChecksCharon? tdlOptCrate tdlCanOptLoopFd [] 64 {} cert &&
       tebCheckCharonExtractCompat? tdlOptCrate tdlCanOptLoopFd [] 64 {} cert
     | none => false) = true := by
  cbv

private noncomputable def tdlCanOptLoopBorrowChecks? (Eff : Effect.{0}) :
    Option (Σ cert : SymBodyCert,
      BorrowChecksCharonGen tdlOptCrate tdlCanOptLoopFd (fun _ _ _ => none) 64
        (@canonicalPolyFnITreeModel Eff tdlOptCrate tdlCanOptLoopFd (fun _ _ _ => none) 64 [] {} {} {} cert)
        [] {} {}) :=
  certifyCanonicalFn? tdlOptCrate tdlCanOptLoopFd

/-- **Canary (b) (2-hop DAG outlives relay `'0 : '1`, `'1 : '2`, `'0 : '2`)**:
    signature-only `InferRemSlots` (`tdlInferAndInitFn?`) + `synthBodyCert?` + `prepFinalSymDag?`
    inside the Lean kernel (`by cbv`). -/
private def tdlCanRelay2HopFd : FunDecl :=
  let r0 := tdlR 0; let r1 := tdlR 1; let r2 := tdlR 2
  let tIn := tdlMut r0 tdlU64LLBC; let tOut := tdlMut r2 tdlU64LLBC
  { id := 1, itemMeta := { name := "relay_2hop", shortName := "relay_2hop" }
    generics := { numRegions := 3, regionsOutlive := [(r0, r1), (r1, r2), (r0, r2)] }
    signature := { inputs := [tIn], output := tOut }
    body := some
      { argCount := 1
        locals := [{ index := 0, ty := tOut }, { index := 1, ty := tIn }]
        body := { statements :=
          [ .Assign (tdlLoc 0 tOut) (.Ref (tdlDeref (tdlLoc 1 tIn) tdlU64LLBC) .Mut)
          , .Return ] } } }

private example :
    (match tdlInferAndInitFn? tdlCanEmptyCrate tdlCanRelay2HopFd with
     | some res =>
       (res.entry.info.outlivesDagOrder == [.free 0, .free 1, .free 2]) &&
       (res.cert.stmts.length == 2) &&
       checkBorrowChecksCharon? tdlCanEmptyCrate tdlCanRelay2HopFd [] 64 {} res.cert &&
       tebCheckCharonExtractCompat? tdlCanEmptyCrate tdlCanRelay2HopFd [] 64 {} res.cert
     | none => false) = true := by
  cbv

private noncomputable def tdlCanRelay2HopBorrowChecks? (Eff : Effect.{0}) :
    Option (Σ cert : SymBodyCert,
      BorrowChecksCharonGen tdlCanEmptyCrate tdlCanRelay2HopFd (fun _ _ _ => none) 64
        (@canonicalPolyFnITreeModel Eff tdlCanEmptyCrate tdlCanRelay2HopFd (fun _ _ _ => none) 64 [] {} {} {} cert)
        [] {} {}) :=
  certifyCanonicalFn? tdlCanEmptyCrate tdlCanRelay2HopFd

/-- **Canary (c) (Nested `&'0 mut (&'1 mut u64)` `pipeIdsDag` sink protection)**:
    verifies `[main_'0, pipe_'1, main_'1]` synthesis with zero manual slot annotations (`by cbv`). -/
private def tdlCanNestedPipeFd : FunDecl :=
  let r0 := tdlR 0; let r1 := tdlR 1
  let tX := tdlMut r1 tdlU64LLBC; let tW := tdlMut r0 tX
  { id := 2, itemMeta := { name := "nested_pipe", shortName := "nested_pipe" }
    generics := { numRegions := 2, regionsOutlive := [(r1, r0)] }
    signature := { inputs := [tW, tX], output := tdlUnitLLBC }
    body := some
      { argCount := 2
        locals := [ { index := 0, ty := tdlUnitLLBC }
                  , { index := 1, ty := tW }
                  , { index := 2, ty := tX }
                  , { index := 3, ty := tX } ]
        body := { statements :=
          [ .StorageLive 3
          , .Assign (tdlLoc 3 tX) (.Ref (tdlDeref (tdlLoc 2 tX) tdlU64LLBC) .Mut)
          , .Assign (tdlLoc 0 tdlUnitLLBC) tdlUnitRval
          , .Return ] } } }

private example :
    (match tdlInferAndInitFn? tdlCanEmptyCrate tdlCanNestedPipeFd with
     | some res =>
       (res.entry.initRes.mainAbsIds == [(.free 0, 0), (.free 1, 1)]) &&
       (res.entry.initRes.pipeAbsIds == [(.free 1, 2)]) &&
       (res.prepRes.endState.abs.length == 3) &&
       checkBorrowChecksCharon? tdlCanEmptyCrate tdlCanNestedPipeFd [] 64 {} res.cert &&
       tebCheckCharonExtractCompat? tdlCanEmptyCrate tdlCanNestedPipeFd [] 64 {} res.cert
     | none => false) = true := by
  cbv

private noncomputable def tdlCanNestedPipeBorrowChecks? (Eff : Effect.{0}) :
    Option (Σ cert : SymBodyCert,
      BorrowChecksCharonGen tdlCanEmptyCrate tdlCanNestedPipeFd (fun _ _ _ => none) 64
        (@canonicalPolyFnITreeModel Eff tdlCanEmptyCrate tdlCanNestedPipeFd (fun _ _ _ => none) 64 [] {} {} {} cert)
        [] {} {}) :=
  certifyCanonicalFn? tdlCanEmptyCrate tdlCanNestedPipeFd

/-- **Canary (d) (`Ω.anons` Overwritten-Borrow `.moveToAnon` + `drop_glue` Synthesis)**:
    overwrites live-borrow local `3` automatically via `tdlSynthMoveToAnonPreRel?` and harvests
    `Ω.anons` via `prepFinalSymDag?`; also synthesizes and packages `drop_glue`. -/
private def tdlCanAnonHarvestFd : FunDecl :=
  let tR := tdlMut (tdlR 0) tdlU64LLBC
  { id := 3, itemMeta := { name := "anon_harvest", shortName := "anon_harvest" }
    generics := { numRegions := 1 }
    signature := { inputs := [tR, tR], output := tR }
    body := some
      { argCount := 2
        locals := [ { index := 0, ty := tR }, { index := 1, ty := tR }
                  , { index := 2, ty := tR }, { index := 3, ty := tR } ]
        body := { statements :=
          [ .StorageLive 3
          , .Assign (tdlLoc 3 tR) (.Ref (tdlDeref (tdlLoc 1 tR) tdlU64LLBC) .Mut)
          , .Assign (tdlLoc 3 tR) (.Ref (tdlDeref (tdlLoc 2 tR) tdlU64LLBC) .Mut)
          , .Assign (tdlLoc 0 tR) (.Use (.Move (tdlLoc 3 tR)))
          , .Return ] } } }

private example :
    (match synthBodyCert? tdlCanEmptyCrate tdlCanAnonHarvestFd with
     | some cert =>
       checkBorrowChecksCharon? tdlCanEmptyCrate tdlCanAnonHarvestFd [] 64 {} cert &&
       tebCheckCharonExtractCompat? tdlCanEmptyCrate tdlCanAnonHarvestFd [] 64 {} cert
     | none => false) = true := by
  cbv

private def tdlCanDropGlueFd : FunDecl :=
  let tPtr := tdlMut (tdlR 0) tdlU64LLBC
  let fp : FnPtr := { kind := .Builtin .ArrayToSliceShared, generics := { types := [], constGenerics := [], traitRefs := [], regions := [] } }
  { id := 4, itemMeta := { name := "drop_glue_u64", shortName := "drop_glue_u64" }
    generics := { numRegions := 1 }
    signature := { inputs := [tPtr], output := tdlUnitLLBC }
    body := some
      { argCount := 1
        locals := [{ index := 0, ty := tdlUnitLLBC }, { index := 1, ty := tPtr }]
        body := { statements :=
          [ .Drop (tdlDeref (tdlLoc 1 tPtr) tdlU64LLBC) fp .Precise { statements := [] }
          , .Assign (tdlLoc 0 tdlUnitLLBC) tdlUnitRval
          , .Return ] } } }

private example :
    let Ω₀ : SymState :=
      (SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1 (.live (.borrowMut 1 (.sym 1 tdlU64Sym)))
    (match synthDropGlueCert? tdlCanEmptyCrate tdlCanDropGlueFd tdlU64Sym 1 (.sym 1 tdlU64Sym) Ω₀ with
     | some cert =>
       checkBorrowChecksDropGlue? tdlCanEmptyCrate tdlCanDropGlueFd tdlU64Sym 1 (.sym 1 tdlU64Sym) Ω₀ [] 64 {} cert &&
       tebCheckDropGlueExtractCompat? tdlCanEmptyCrate tdlCanDropGlueFd tdlU64Sym (.sym 1 tdlU64Sym) Ω₀ [] 64 {} cert
     | none => false) = true := by
  cbv

private noncomputable def tdlCanDropGlueBorrowChecks? (Eff : Effect.{0}) :
    let Ω₀ : SymState :=
      (SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1 (.live (.borrowMut 1 (.sym 1 tdlU64Sym)))
    Option (Σ cert : SymDropGlueCert,
      BorrowChecksDropGlue tdlCanEmptyCrate tdlCanDropGlueFd tdlU64Sym 1 (.sym 1 tdlU64Sym) (fun _ _ _ => none) 64
        (@canonicalDropGlueModel Eff tdlCanEmptyCrate tdlCanDropGlueFd tdlU64Sym (.sym 1 tdlU64Sym) Ω₀
          (fun _ _ _ => none) 64 [] {} {} {} cert)
        [] {} {}) :=
  let Ω₀ : SymState :=
    (SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1 (.live (.borrowMut 1 (.sym 1 tdlU64Sym)))
  certifyCanonicalDropGlue? tdlCanEmptyCrate tdlCanDropGlueFd tdlU64Sym 1 (.sym 1 tdlU64Sym) Ω₀

/-- **Canary (e) (`[P2-B116-1]` End-to-End `write_wrap` & `overwrite_point` Synthesis)**:
    1. `write_wrap_live`: `let w: Wrap<'_> = Wrap { r: p }; *w.r = 7; return;` (`w > argCount` live at `Return`).
    2. `write_wrap_dead`: `StorageLive(w); w = Wrap { r: p }; *w.r = 7; StorageDead(w); return;` (`StorageDead(w)`).
    3. `overwrite_point`: `r = &mut *p1; (*r).x = 10; r = &mut *p2; (*r).y = 20; StorageDead(r); return;`
       (coarsens `.borrowMut ℓ (.tuple [10, sym_y])` to `.borrowMut ℓ (.sym σ Point)` via `.valToSym`). -/
private def tdlCanPointDecl : TypeDecl :=
  { id := 0, itemMeta := { name := "Point", shortName := "Point" }, generics := {},
    kind := .Struct [{ name := "x", ty := tdlU32LLBC }, { name := "y", ty := tdlU32LLBC }],
    layouts := [], monoLayouts := [] }

private def tdlCanWrapDecl : TypeDecl :=
  { id := 1, itemMeta := { name := "Wrap", shortName := "Wrap" },
    generics := { numRegions := 1 },
    kind := .Struct [{ name := "r", ty := tdlMut (tdlR 0) tdlU64LLBC }],
    layouts := [], monoLayouts := [] }

private def tdlCanWrapPointCrate : Crate :=
  { tdlCanEmptyCrate with typeDecls := #[some tdlCanPointDecl, some tdlCanWrapDecl] }

private example :
    let tMutU64 := tdlMut (tdlR 0) tdlU64LLBC
    let wrapErasedTref : TypeDeclRef :=
      { id := 1, generics := { regions := [.Erased], types := [], constGenerics := [], traitRefs := [] }, builtin := none }
    let tWrapErased : MiniRust.LLBC.Reg.Ty := .Adt wrapErasedTref
    let tMutU64Erased := tdlMut .Erased tdlU64LLBC
    let wField0 : MiniRust.LLBC.Reg.Place :=
      { kind := .Projection (tdlLoc 2 tWrapErased) (.Field none 0), ty := tMutU64Erased }
    let c7 : Operand := .Const { kind := .Integer { ty := .Unsigned .U64, value := 7 }, ty := tdlU64LLBC }
    let mkWrapFd (fid : Nat) (withDead : Bool) : FunDecl :=
      { id := fid, itemMeta := { name := "write_wrap", shortName := "write_wrap" }
        generics := { numRegions := 1 }
        signature := { inputs := [tMutU64], output := tdlUnitLLBC }
        body := some
          { argCount := 1
            locals := [{ index := 0, ty := tdlUnitLLBC }, { index := 1, ty := tMutU64 }, { index := 2, ty := tWrapErased }]
            body := { statements :=
              [ .StorageLive 2
              , .Assign (tdlLoc 2 tWrapErased) (.Aggregate (.Adt wrapErasedTref none none) [.Move (tdlLoc 1 tMutU64)])
              , .Assign (tdlDeref wField0 tdlU64LLBC) (.Use c7 false)
              , .Assign (tdlLoc 0 tdlUnitLLBC) tdlUnitRval ] ++
              (if withDead then [.StorageDead 2, .Return] else [.Return]) } } }
    let pointTref : TypeDeclRef :=
      { id := 0, generics := { regions := [], types := [], constGenerics := [], traitRefs := [] }, builtin := none }
    let tPoint : MiniRust.LLBC.Reg.Ty := .Adt pointTref
    let tMutPoint := tdlMut (tdlR 0) tPoint
    let tMutPointErased := tdlMut .Erased tPoint
    let rDeref : MiniRust.LLBC.Reg.Place := tdlDeref (tdlLoc 3 tMutPointErased) tPoint
    let rFieldX : MiniRust.LLBC.Reg.Place := { kind := .Projection rDeref (.Field none 0), ty := tdlU32LLBC }
    let rFieldY : MiniRust.LLBC.Reg.Place := { kind := .Projection rDeref (.Field none 1), ty := tdlU32LLBC }
    let c10 : Operand := .Const { kind := .Integer { ty := .Unsigned .U32, value := 10 }, ty := tdlU32LLBC }
    let c20 : Operand := .Const { kind := .Integer { ty := .Unsigned .U32, value := 20 }, ty := tdlU32LLBC }
    let overwritePointFd : FunDecl :=
      { id := 72, itemMeta := { name := "overwrite_point", shortName := "overwrite_point" }
        generics := { numRegions := 1 }
        signature := { inputs := [tMutPoint, tMutPoint], output := tdlUnitLLBC }
        body := some
          { argCount := 2
            locals := [ { index := 0, ty := tdlUnitLLBC }, { index := 1, ty := tMutPoint }
                      , { index := 2, ty := tMutPoint }, { index := 3, ty := tMutPointErased } ]
            body := { statements :=
              [ .StorageLive 3
              , .Assign (tdlLoc 3 tMutPointErased) (.Ref (tdlDeref (tdlLoc 1 tMutPoint) tPoint) .Mut)
              , .Assign rFieldX (.Use c10 false)
              , .Assign (tdlLoc 3 tMutPointErased) (.Ref (tdlDeref (tdlLoc 2 tMutPoint) tPoint) .Mut)
              , .Assign rFieldY (.Use c20 false)
              , .StorageDead 3
              , .Assign (tdlLoc 0 tdlUnitLLBC) tdlUnitRval
              , .Return ] } } }
    let checkFn (fd : FunDecl) : Bool :=
      match synthBodyCert? tdlCanWrapPointCrate fd with
      | some cert =>
        checkBorrowChecksCharon? tdlCanWrapPointCrate fd [] 64 {} cert &&
        tebCheckCharonExtractCompat? tdlCanWrapPointCrate fd [] 64 {} cert
      | none => false
    (checkFn (mkWrapFd 70 false) && checkFn (mkWrapFd 71 true) && checkFn overwritePointFd) = true := by
  cbv

end M76Canaries
