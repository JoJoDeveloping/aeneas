import Proofs.Aeneas.Elab.TranslateBodyCongruence

/-!
# Canonical `ITree` Packagers, Straight/Switch Synthesizer, & Kernel Canaries (`M75`)

Implements Part 2D, Section 3, and Section 4 of `M75` atop `Proofs.Aeneas.Elab.TranslateBodyCongruence`:

1. **Part 2D (Universal Packagers)**:
   - `canonicalPolyFnITreeModel`, `canonicalDropGlueModel`,
     `mkCanonicalBorrowChecksCharonGen`, and `mkCanonicalBorrowChecksDropGlue`.
2. **Section 3 — Computable Straight-Line, Call, & Switch `SymStmtCert` Synthesizer**:
   - `synthNonLoopStmtCert?` and `synthStraightBodyCert?` (parameterized by `synthBlock` for `M76`).
3. **Section 4 — 3 Silent Kernel `by cbv` Canaries (`id_u64`, `&mut u64` Call, `Option<&mut u32>` `Switch`)**.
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

/-! ## Part 2D: Canonical `PolyFnITreeModel` / `DropGlue` Packagers (`M75`) -/

section UniversalPackagers

private theorem tebEnvStateAgree_symm {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {e₁ e₂ : SymExecEnv ctx}
    (h : EnvStateAgree Ω e₁ e₂) : EnvStateAgree Ω e₂ e₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, fun s t ht => (h.2.2.2 s t ht).symm⟩

private theorem tebSymExitValRel_ofRet_inv {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω_end : SymState}
    {x y : SymExitVal (SymExecEnv ctx)}
    (h : SymExitValRel (SymPost.ofRet Ω_end) x y) :
    ∃ e₁ e₂, x = .ret e₁ ∧ y = .ret e₂ ∧ EnvStateAgree Ω_end e₁ e₂ := by
  cases x <;> cases y <;> simp only [SymExitValRel] at h <;> try exact False.elim h
  · rcases h with ⟨Ω, hg, _⟩; simp [SymPost.get, SymPost.ofRet] at hg
  · rcases h with ⟨_, Ω, hg, _⟩; simp [SymPost.get, SymPost.ofRet] at hg
  · rcases h with ⟨_, Ω, hg, _⟩; simp [SymPost.get, SymPost.ofRet] at hg
  · rcases h with ⟨Ω, hg, hag⟩
    simp only [SymPost.get, SymPost.ofRet, Option.some.injEq] at hg; subst hg
    exact ⟨_, _, rfl, rfl, hag⟩

/-- Deterministic canonical Layer-1 `PolyFnITreeModel` extracted from `(spec, cert)` (`M75` Part 2D). -/
noncomputable def canonicalPolyFnITreeModel {Eff : Effect.{0}} (krate : Crate) (fd : FunDecl)
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (opaqueAdts : List TypeDeclId := [])
    (calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel := {})
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (spec : SymOracleSpec := {}) (cert : SymBodyCert) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts args =>
    let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
    let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
    let ctx : PolyTyCtx Eff krate fd :=
      { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
    let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
    match fd.body, mkInitSymResult? krate fd aliasFuel with
    | some sb, some initRes =>
      match prepFinalSymDag? krate opaqueAdts initRes cert.preRetState cert.prepFuel (fdLocalSymTyHint? krate aliasFuel fd) with
      | some prepRes =>
        match evalSymStmtsITree? krate opaqueAdts ctx sglob
            calleeSpecs.dropOracle calleeSpecs.callOracle spec sb.argCount (some initRes)
            initRes.state sb.body.statements cert.stmts (SymPost.ofRet prepRes.endState) with
        | some it =>
          if hinf : inferSigSlots? krate aliasFuel fd = some initRes.info then
            if hinfC : inferSigSlots? krate ctx.aliasFuel fd = some prepRes.contract.info then
              let args' : rightProdType (initRes.info.sig.inputs.map ctx.carrier) :=
                cast (by simp only [ParamTuple, hinf]; rfl) args
              let env₀ : SymExecEnv ctx :=
                { vals := buildInitParamValEnv krate opaqueAdts ctx initRes args',
                  backs := initParamBacks ctx initRes,
                  innerOrigin := id,
                  usedOrigins := initRes.state.allLoans }
              let valOf := fun env : SymExecEnv ctx =>
                evalSymValFn? krate opaqueAdts ctx prepRes.endState env.vals
                  (cert.prepFuel + 16) prepRes.contract.retVal prepRes.contract.info.sig.output
              it env₀ >>= fun
                | .ret env_end =>
                  evalFinalRetAndBacks krate fd ctx initRes prepRes.contract hinfC valOf env_end
                | _ => Aeneas.ITree.ub "non-return exit in fn body"
            else Aeneas.ITree.ub "canonicalPolyFnITreeModel: missing contract info"
          else Aeneas.ITree.ub "canonicalPolyFnITreeModel: missing init info"
        | none => Aeneas.ITree.ub "canonicalPolyFnITreeModel: evalSymStmtsITree? failed"
      | none => Aeneas.ITree.ub "canonicalPolyFnITreeModel: prepFinalSymDag? failed"
    | _, _ => Aeneas.ITree.ub "canonicalPolyFnITreeModel: missing body or initRes"

/-- Package `(hspec, hchk, hcompat)` into a complete `BorrowChecksCharonGen` witness for
    `canonicalPolyFnITreeModel` with zero manual `hmodel` obligation (`M75` Part 2D). -/
noncomputable def mkCanonicalBorrowChecksCharonGen {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {spec : SymOracleSpec} {cert : SymBodyCert}
    (hspec : CalleeSpecTableMatches spec calleeSpecs)
    (hchk : checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel spec cert = true)
    (hcompat : tebCheckCharonExtractCompat? krate fd opaqueAdts aliasFuel spec cert = true)
    (hsglob : ∀ tyCarriers constVals layouts dicts,
        ∀ initRes, mkInitSymResult? krate fd aliasFuel = some initRes →
        StaticGlobalSigValid initRes.state (l1Env.sglobOf tyCarriers constVals layouts dicts) := by
      intros; exact StaticGlobalSig.empty_valid _ _) :
    BorrowChecksCharonGen krate fd adtMap aliasFuel
      (canonicalPolyFnITreeModel krate fd adtMap aliasFuel opaqueAdts calleeSpecs l1Env spec cert)
      opaqueAdts calleeSpecs l1Env :=
  match hsb : fd.body, hinit? : mkInitSymResult? krate fd aliasFuel with
  | none, _ => False.elim (by simp [checkBorrowChecksCharon?, hsb] at hchk)
  | some _, none => False.elim (by simp [checkBorrowChecksCharon?, hsb, hinit?] at hchk)
  | some sb, some initRes =>
    { sb, hsb, initRes, hinit := mkInitSymResult?_sound hinit?
      hcert := fun tyCarriers constVals layouts dicts => by
        let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
        let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
        let ctx : PolyTyCtx Eff krate fd :=
          { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
        let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
        have hsglob' := hsglob tyCarriers constVals layouts dicts initRes hinit?
        refine ⟨hsglob', ?_⟩
        obtain ⟨sb', initRes', prepRes, hsb', hinit'?, hinitDag, hprep?, hfinDag, hmono, hcan, _⟩ :=
          checkBorrowChecksCharon?_sound hchk
        rw [hsb] at hsb'; cases hsb'
        rw [hinit?] at hinit'?; cases hinit'?
        have hal : prepRes.endState.checkBoxDerefPtrsAlive 16 = true := by
          dsimp only [checkBorrowChecksCharon?] at hchk
          simp only [hsb, hinit?, hprep?, Bool.and_eq_true] at hchk
          exact hchk.1.1.1
        have hcompPair :
            tebNoSliceAsArrayFn krate opaqueAdts aliasFuel prepRes.endState (cert.prepFuel + 16)
              prepRes.contract.retVal prepRes.contract.info.sig.output = true ∧
            tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec sb.argCount (some initRes)
              initRes.state sb.body.statements cert.stmts (SymPost.ofRet prepRes.endState) = true := by
          dsimp only [tebCheckCharonExtractCompat?] at hcompat
          simp only [hsb, hinit?, hprep?, Bool.and_eq_true] at hcompat
          exact hcompat
        rcases hcompPair with ⟨hnosa, hcomp⟩
        have hstmts := tebCheckSymStmtsCompat?_to_checkSymStmts? initRes.state sb.body.statements cert.stmts
          (SymPost.ofRet prepRes.endState) hcomp
        obtain ⟨hdrop, hcall⟩ := hspec tyCarriers constVals layouts dicts adtCodec copyOracle
        obtain ⟨it, hex, hit⟩ := evalSymStmtsITree?_sound calleeSpecs.dropOracle calleeSpecs.callOracle
          hdrop hcall initRes.state sb.body.statements cert.stmts (SymPost.ofRet prepRes.endState)
          hsglob' (SymPostAlive.ofRet (SymState.checkBoxDerefPtrsAlive_sound hal)) hstmts
        let valOf : SymExecEnv ctx → Option (ctx.carrier prepRes.contract.info.sig.output) :=
          fun env => evalSymValFn? krate opaqueAdts ctx prepRes.endState env.vals
            (cert.prepFuel + 16) prepRes.contract.retVal prepRes.contract.info.sig.output
        have hsig : inferSigSlots? krate aliasFuel fd = some initRes.info := by
          generalize initRes.state = st at hinitDag; cases hinitDag; assumption
        have hinfC : inferSigSlots? krate ctx.aliasFuel fd = some prepRes.contract.info := by
          have hcEq : prepRes.contract.info = initRes.info := by
            cases hfinDag with
            | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc => rw [hc]; rfl
          rw [hcEq]; exact hsig
        refine ⟨prepRes.endState, prepRes.finalState, prepRes.contract, it, valOf, hit, hfinDag,
          ⟨hinfC, fun env a => evalSymValFn?_spec (StaticGlobalSigValid.mono hsglob' hmono) hcan env.vals a⟩, ?_⟩
        intro args env₀ hinner hused hbacks ⟨_, hparam⟩ hinfC'
        have hagree := initParamEnv_agrees hinit? hsglob' hbacks hinner hused hparam
        dsimp only [canonicalPolyFnITreeModel]
        dsimp only [ctx, adtCodec, copyOracle, sglob] at hex
        simp only [hsb, hinit?, hprep?, hex]
        simp only [dite_eq_left_of_eq_true (eq_true hsig), dite_eq_left_of_eq_true (eq_true hinfC')]
        refine ITreeRel.eq_of_eq (ITreeRel.bind
          (evalSymStmtsITree?_congr ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle
            hdrop hcall initRes.state sb.body.statements cert.stmts (SymPost.ofRet prepRes.endState)
            hcomp hex (tebEnvStateAgree_symm hagree))
          fun x y hxy => ?_)
        obtain ⟨e₁, e₂, rfl, rfl, hagreeEnd⟩ := tebSymExitValRel_ofRet_inv hxy
        exact ITreeRel.of_eq (evalFinalRetAndBacks_congr ctx initRes hfinDag hinfC' (cert.prepFuel + 16) hnosa hagreeEnd) }

/-- Deterministic canonical Layer-1 `drop_glue` model extracted from `(spec, cert)` (`M75` Part 2D). -/
noncomputable def canonicalDropGlueModel {Eff : Effect.{0}} (krate : Crate) (fd : FunDecl)
    (ty : SymTy) (v_init : SymVal) (Ω₀ : SymState)
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (opaqueAdts : List TypeDeclId := [])
    (calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel := {})
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (spec : SymOracleSpec := {}) (cert : SymDropGlueCert) :
    ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
      (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout)
      (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts ty adtMap → ITree (termE ⊕ₑ Eff) Unit :=
  fun tyCarriers constVals layouts dicts a_self =>
    let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
    let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
    let ctx : PolyTyCtx Eff krate fd :=
      { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
    let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
    match fd.body with
    | none => Aeneas.ITree.ub "canonicalDropGlueModel: missing body"
    | some sb =>
      match evalSymStmtsITree? krate opaqueAdts ctx sglob
          calleeSpecs.dropOracle calleeSpecs.callOracle spec sb.argCount none
          Ω₀ sb.body.statements cert.stmts (SymPost.ofRet cert.endState) with
      | none => Aeneas.ITree.ub "canonicalDropGlueModel: evalSymStmtsITree? failed"
      | some it =>
        let env₀ : SymExecEnv ctx :=
          { vals := buildSymValEnvFromVal krate opaqueAdts ctx Ω₀ 1 v_init ty a_self (SymValEnv.empty ctx)
            backs := fun _ _ => pure (SlotValMap.empty ctx)
            innerOrigin := id
            usedOrigins := Ω₀.allLoans }
        it env₀ >>= fun | .ret _ => pure () | _ => Aeneas.ITree.ub "non-return exit in drop_glue"

/-- Package `(hspec, hchk, hcompat)` into a complete `BorrowChecksDropGlue` witness for
    `canonicalDropGlueModel` with zero manual `hmodel` obligation (`M75` Part 2D). -/
noncomputable def mkCanonicalBorrowChecksDropGlue {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal} {Ω₀ : SymState}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {opaqueAdts : List TypeDeclId} {calleeSpecs : CalleeSpecTable Eff krate fd adtMap aliasFuel}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    {spec : SymOracleSpec} {cert : SymDropGlueCert}
    (hspec : CalleeSpecTableMatches spec calleeSpecs)
    (hchk : checkBorrowChecksDropGlue? krate fd ty ptrLoan v_init Ω₀ opaqueAdts aliasFuel spec cert = true)
    (hcompat : tebCheckDropGlueExtractCompat? krate fd ty v_init Ω₀ opaqueAdts aliasFuel spec cert = true)
    (hsglob : ∀ tyCarriers constVals layouts dicts,
        StaticGlobalSigValid Ω₀ (l1Env.sglobOf tyCarriers constVals layouts dicts) := by
      intros; exact StaticGlobalSig.empty_valid _ _) :
    BorrowChecksDropGlue krate fd ty ptrLoan v_init adtMap aliasFuel
      (canonicalDropGlueModel krate fd ty v_init Ω₀ adtMap aliasFuel opaqueAdts calleeSpecs l1Env spec cert)
      opaqueAdts calleeSpecs l1Env :=
  match hsb : fd.body with
  | none => False.elim (by simp [checkBorrowChecksDropGlue?, hsb] at hchk)
  | some sb =>
    { sb, hsb, Ω₀
      hinit := by obtain ⟨_, _, hinit, _⟩ := checkBorrowChecksDropGlue?_sound hchk; exact hinit
      hcert := fun tyCarriers constVals layouts dicts => by
        let adtCodec := l1Env.adtCodecOf tyCarriers constVals layouts dicts
        let copyOracle := l1Env.copyOracleOf tyCarriers constVals layouts dicts
        let ctx : PolyTyCtx Eff krate fd :=
          { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
        let sglob := l1Env.sglobOf tyCarriers constVals layouts dicts
        have hsglob' := hsglob tyCarriers constVals layouts dicts
        refine ⟨hsglob', ?_⟩
        obtain ⟨sb', hsb', _, hfin, _⟩ := checkBorrowChecksDropGlue?_sound hchk
        rw [hsb] at hsb'; cases hsb'
        have hal : cert.endState.checkBoxDerefPtrsAlive 16 = true := by
          dsimp only [checkBorrowChecksDropGlue?] at hchk
          rw [hsb] at hchk
          simp only [Bool.and_eq_true] at hchk
          exact hchk.1.1.2
        have hcompAll : tebNoLoanShr v_init = true ∧ tebStateStaticDisjLoanShrB Ω₀ = true ∧
            tebStateTypedSymsIn Ω₀ v_init = true ∧
            tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω₀ 1 v_init ty = true ∧
            tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec sb.argCount none
              Ω₀ sb.body.statements cert.stmts (SymPost.ofRet cert.endState) = true := by
          dsimp only [tebCheckDropGlueExtractCompat?] at hcompat
          rw [hsb] at hcompat
          simp only [Bool.and_eq_true] at hcompat
          exact ⟨hcompat.1.1.1.1, hcompat.1.1.1.2, hcompat.1.1.2, hcompat.1.2, hcompat.2⟩
        rcases hcompAll with ⟨_, hdisjB, hsymsIn, hnosa, hcomp⟩
        have hstmts := tebCheckSymStmtsCompat?_to_checkSymStmts? Ω₀ sb.body.statements cert.stmts
          (SymPost.ofRet cert.endState) hcomp
        obtain ⟨hdrop, hcall⟩ := hspec tyCarriers constVals layouts dicts adtCodec copyOracle
        obtain ⟨it, hex, hit⟩ := evalSymStmtsITree?_sound calleeSpecs.dropOracle calleeSpecs.callOracle
          hdrop hcall Ω₀ sb.body.statements cert.stmts (SymPost.ofRet cert.endState)
          hsglob' (SymPostAlive.ofRet (SymState.checkBoxDerefPtrsAlive_sound hal)) hstmts
        refine ⟨cert.endState, it, hit, hfin, ?_⟩
        intro a_self env₀ hinner hused hbacks heval
        have hagree := tebDropGlueInit_agrees ctx hsglob' hdisjB hsymsIn hinner hused hbacks hnosa heval
        dsimp only [canonicalDropGlueModel]
        dsimp only [ctx, adtCodec, copyOracle, sglob] at hex
        simp only [hsb, hex]
        refine ITreeRel.eq_of_eq (ITreeRel.bind
          (evalSymStmtsITree?_congr ctx sglob calleeSpecs.dropOracle calleeSpecs.callOracle
            hdrop hcall Ω₀ sb.body.statements cert.stmts (SymPost.ofRet cert.endState)
            hcomp hex (tebEnvStateAgree_symm hagree))
          fun x y hxy => ?_)
        obtain ⟨_, _, rfl, rfl, _⟩ := tebSymExitValRel_ofRet_inv hxy
        exact ITreeRel.pure rfl }

end UniversalPackagers

/-! ## Section 3: Computable Straight-Line & `Switch` Certificate Synthesizer -/

section CertSynthesizer

/-- Collect strict `.Deref` target prefix places (`outermost` last) along `pl`. -/
private def tebDerefPrefixesOfPlace : MiniRust.LLBC.Reg.Place → List MiniRust.LLBC.Reg.Place
  | { kind := .Projection base .Deref, .. } => tebDerefPrefixesOfPlace base ++ [base]
  | { kind := .Projection base _, .. } => tebDerefPrefixesOfPlace base
  | _ => []

/-- Collect LLBC `Place`s referenced by an `Operand`. -/
private def tebPlacesOfOperand : Operand → List MiniRust.LLBC.Reg.Place
  | .Copy pl | .Move pl => [pl]
  | .Const _ => []

/-- Collect LLBC `Place`s referenced by an `Rvalue`. -/
private def tebPlacesOfRval : Rvalue → List MiniRust.LLBC.Reg.Place
  | .Use op _ | .UnaryOp _ op | .Repeat op _ _ | .ShallowInitBox op _ => tebPlacesOfOperand op
  | .BinaryOp _ l r => tebPlacesOfOperand l ++ tebPlacesOfOperand r
  | .Aggregate _ ops => ops.flatMap tebPlacesOfOperand
  | .Ref pl _ | .Discriminant pl | .Len pl _ _ => [pl]
  | _ => []

/-- Target LLBC `Place`s whose active loans may block a `Statement`. -/
private def tebTargetPlacesOfStmt : Statement → List MiniRust.LLBC.Reg.Place
  | .Assign dest rv => tebPlacesOfRval rv ++ [dest]
  | .SetDiscriminant dest _ | .Drop dest _ _ _ | .PlaceMention dest => [dest]
  | .Call c dest _ => dest :: c.args.flatMap tebPlacesOfOperand
  | .Assert data _ => tebPlacesOfOperand data.cond
  | .Switch data _ => tebPlacesOfOperand data.scrutinee
  | .StorageDead loc => [{ kind := .Local loc, ty := .Error "local" }]
  | _ => []

/-- Clear any active loans / dead borrows inside `h` and replay through `checkReorgTraceWithEnv?`. -/
def synthPreReorgForHole? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (h : SymHole) : Option (SymState × List ReorgStep) :=
  match endDeadBorrowsInPlace? krate opaqueAdts Ω h 32 with
  | none => none
  | some (Ω₁, tr₁) =>
    match synthClearLoansAtPlace? krate opaqueAdts Ω₁ h 64 with
    | none =>
      (checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω tr₁).map (·, tr₁)
    | some (_, tr₂) =>
      let tr := tr₁ ++ tr₂
      (checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω tr).map (·, tr)

/-- Clear all loans/dead borrows on `pl` when `pl` evaluates to a `SymHole`. -/
def synthPreReorgForPlace? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (pl : MiniRust.LLBC.Reg.Place) : Option (SymState × List ReorgStep) :=
  match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω pl with
  | none => none
  | some (sp, Ω₁) =>
    if !Ω₁.beq Ω then none
    else match resolvePlace? Ω₁ sp 16 with
    | none => none
    | some h => synthPreReorgForHole? krate opaqueAdts aliasFuel Ω h

/-- Synthesize a minimal `ReorgStep` prefix clearing blocking loans and expanding
    dereferenced `.symB` mutable references for `s`. -/
def synthPreReorgForStmt? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (s : Statement) : SymState × List ReorgStep :=
  let targetPls := tebTargetPlacesOfStmt s
  let derefPls := targetPls.flatMap tebDerefPrefixesOfPlace
  let (Ω_exp, revExp) := derefPls.foldl (fun (curΩ, accTr) pl =>
    match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel curΩ pl with
    | some (sp, Ω_pl) =>
      if Ω_pl.beq curΩ then
        match resolvePlace? Ω_pl sp 16 with
        | some h =>
          match h.read? Ω_pl with
          | some (.symB _ (.ref _ _ .Mut)) =>
            let stp := ReorgStep.expandSymRefMut h
            match checkReorgStepWithEnv? krate opaqueAdts aliasFuel curΩ stp with
            | some Ω'' => (Ω'', stp :: accTr)
            | none => (curΩ, accTr)
          | _ => (curΩ, accTr)
        | none => (curΩ, accTr)
      else (curΩ, accTr)
    | none => (curΩ, accTr)) (Ω, [])
  let (_, revTr) := targetPls.foldl (fun (curΩ, accTr) pl =>
    match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel curΩ pl with
    | some (sp, Ω_pl) =>
      if Ω_pl.beq curΩ then
        match resolvePlace? Ω_pl sp 16 with
        | some h =>
          match h.read? Ω_pl with
          | some v =>
            if v.hasLoans then
              match synthPreReorgForHole? krate opaqueAdts aliasFuel curΩ h with
              | some (Ω'', tr_h) => (Ω'', tr_h.reverse ++ accTr)
              | none => (curΩ, accTr)
            else (curΩ, accTr)
          | none => (curΩ, accTr)
        | none => (curΩ, accTr)
      else (curΩ, accTr)
    | none => (curΩ, accTr)) (Ω_exp, revExp)
  let tr := revTr.reverse
  if tr.isEmpty then (Ω, [])
  else match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω tr with
    | some Ω_fin => (Ω_fin, tr)
    | none => (Ω, [])

private def synthWithPreFallback? {α : Type} (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (Ω : SymState) (s : Statement)
    (attempt : SymState → Option α) : Option (List ReorgStep × SymState × α) :=
  match attempt Ω with
  | some a => some ([], Ω, a)
  | none =>
    let (Ω₀, preReorg) := synthPreReorgForStmt? krate opaqueAdts aliasFuel Ω s
    if preReorg.isEmpty then none
    else (attempt Ω₀).map fun a => (preReorg, Ω₀, a)

private def tebAlignArmJoinRels? :
    List (Option SymState) → List (List StateRelStep) → Option (List (List StateRelStep))
  | [], _ => some []
  | none :: restEnds, trs => (tebAlignArmJoinRels? restEnds trs).map ([] :: ·)
  | some _ :: restEnds, tr :: restTrs => (tebAlignArmJoinRels? restEnds restTrs).map (tr :: ·)
  | some _ :: _, [] => none

private def tebJoinSwitchArms? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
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
      else (tebAlignArmJoinRels? armEnds? res.traces).map (some res.joined, ·)

/-- Block-level certificate synthesizer callback signature (reused by `M76` for loops). -/
abbrev BlockSynthFn :=
  SymState → List Statement → Option (List SymStmtCert × Option SymState × Option SymState)

private def synthIntArmsAux? (krate : Crate) (synthBlock : BlockSynthFn)
    (allBranches : List Block) (Ω₁ : SymState) :
    List (ConstExpr × Nat) →
    Option (List (List SymStmtCert) × List (Option SymState) × Option SymState)
  | [] => some ([], [], none)
  | (c, brIdx) :: rest =>
    match constExprMatchInt? krate c, allBranches[brIdx]? with
    | some _, some blk =>
      match synthBlock Ω₁ blk.statements, synthIntArmsAux? krate synthBlock allBranches Ω₁ rest with
      | some (ac, ae, ar?), some (acs, aes, rRest?) =>
        some (ac :: acs, ae :: aes, rRest?.orElse (fun _ => ar?))
      | _, _ => none
    | _, _ => none

private def synthEnumArmsAux? (krate : Crate) (synthBlock : BlockSynthFn)
    (dataBranches : List (ConstExpr × Nat)) (fallback : Nat) (allBranches : List Block) :
    List ExpandEnumBranch →
    Option (List (List SymStmtCert) × List (Option SymState) × Option SymState)
  | [] => some ([], [], none)
  | br :: rest =>
    let idx := switchTargetIdx dataBranches fallback fun c =>
      match constExprMatchInt? krate c with | some n => n == br.disc | none => false
    match allBranches[idx]? with
    | some blk =>
      match synthBlock br.state blk.statements, synthEnumArmsAux? krate synthBlock dataBranches fallback allBranches rest with
      | some (ac, ae, ar?), some (acs, aes, rRest?) =>
        some (ac :: acs, ae :: aes, rRest?.orElse (fun _ => ar?))
      | _, _ => none
    | none => none

private def synthTryConcreteSwitch?
    (synthBlock : BlockSynthFn) (Ω₀ Ω₁ : SymState) (blk : Block) :
    Option (SymStmtCert × Option SymState × Option SymState) :=
  (synthBlock Ω₁ blk.statements).bind fun (ac, ae?, ar?) =>
    match ae? with
    | none => some (.switchConcrete [] [] ac none none [], none, ar?)
    | some Ω_e =>
      if Ω_e.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_e then
        some (.switchConcrete [] [] ac (some Ω_e) (some Ω_e) [], some Ω_e, ar?)
      else none

/-- Computable per-statement certificate synthesizer for all non-loop statements (`M75`, `M76`).
    Parameterized by `synthBlock` (for `Switch` arms) and optional `brkPost`/`contPost`
    (for loop bodies in `M76`). Consumes either 2 statements (`shallowBoxDrop`) or 1 statement (`s`),
    returning `(cert, nextNormalState?, remainingStmts, preRetState?)`. -/
def synthNonLoopStmtCert? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
    (synthBlock : BlockSynthFn)
    (Ω : SymState) (s : Statement) (rest : List Statement)
    (brkPost contPost : Nat → Option SymState := fun _ => none) :
    Option (SymStmtCert × Option SymState × List Statement × Option SymState) :=
  match s with
  | .Assign tmpPl (.Ref bPl .Mut) =>
    match rest with
    | .Call cCall destPl _uw :: rest' =>
      let tryShallow? := synthWithPreFallback? krate opaqueAdts aliasFuel Ω s fun Ω₀ =>
        tebCheckShallowBoxDrop? krate opaqueAdts aliasFuel Ω₀ tmpPl bPl destPl cCall
      match tryShallow? with
      | some (preReorg, _, Ω₃) => some (.shallowBoxDrop preReorg [], some Ω₃, rest', none)
      | none =>
        (synthWithPreFallback? krate opaqueAdts aliasFuel Ω s fun Ω₀ =>
          tebRunStraightWithPostRel? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s []).map
          fun (preReorg, _, Ω_fin) => (.plain preReorg [] [], some Ω_fin, rest, none)
    | _ =>
      (synthWithPreFallback? krate opaqueAdts aliasFuel Ω s fun Ω₀ =>
        tebRunStraightWithPostRel? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s []).map
        fun (preReorg, _, Ω_fin) => (.plain preReorg [] [], some Ω_fin, rest, none)
  | .Assign _ _ | .SetDiscriminant _ _ | .StorageLive _ | .StorageDead _
  | .PlaceMention _ | .Drop _ _ _ _ | .Assert _ _ | .Call _ _ _ | .Nop =>
    (synthWithPreFallback? krate opaqueAdts aliasFuel Ω s fun Ω₀ =>
      tebRunStraightWithPostRel? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s []).map
      fun (preReorg, _, Ω_fin) => (.plain preReorg [] [], some Ω_fin, rest, none)
  | .Return =>
    if !rest.isEmpty then none
    else
      let tryRet? := synthWithPreFallback? krate opaqueAdts aliasFuel Ω s fun Ω₀ =>
        match initRes? with
        | none =>
          match Ω₀.getLocal? 0 with
          | some (.live v_ret) => if v_ret.isOwnedReturned then some (true, Ω₀) else none
          | _ => none
        | some initRes =>
          match prepFinalSymDag? krate opaqueAdts initRes Ω₀ 16 (fdLocalSymTyHint? krate aliasFuel fd) with
          | some prepRes =>
            if (match prepRes.midState.getLocal? 0 with | some (.live v_ret) => v_ret.isOwnedReturned | _ => false) &&
               (match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω₀ prepRes.reorgTrace with
                | some m => m.beq prepRes.midState | none => false) &&
               (match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd prepRes.midState prepRes.stateRelTrace with
                | some e => e.beq prepRes.endState | none => false) then
              some (false, Ω₀)
            else none
          | none => none
      tryRet?.map fun (preReorg, _, isPlain, Ω_preRet) =>
        if isPlain then (.plain preReorg [] [], none, [], some Ω_preRet)
        else (.retPrep preReorg [] 16, none, [], some Ω_preRet)
  | .Break d =>
    match brkPost d with
    | none => none
    | some Ω_b =>
      if Ω.beq Ω_b then some (.plain [] [] [], none, rest, none)
      else match solveStateRel? krate opaqueAdts Ω Ω_b 64 with
        | some preRel =>
          match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω preRel with
          | some Ω₀ => if Ω₀.beq Ω_b then some (.plain [] preRel [], none, rest, none) else none
          | none => none
        | none => none
  | .Continue d =>
    match contPost d with
    | none => none
    | some Ω_c =>
      if Ω.beq Ω_c then some (.plain [] [] [], none, rest, none)
      else match solveStateRel? krate opaqueAdts Ω Ω_c 64 with
        | some preRel =>
          match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω preRel with
          | some Ω₀ => if Ω₀.beq Ω_c then some (.plain [] preRel [], none, rest, none) else none
          | none => none
        | none => none
  | .Panic _ _ | .UnwindTerminate _ | .UnwindResume | .UndefinedBehavior | .Unsupported _ =>
    some (.plain [] [] [], none, rest, none)
  | .Switch data branches =>
    (synthWithPreFallback? krate opaqueAdts aliasFuel Ω s fun Ω₀ =>
      let concreteBool? : Option (SymStmtCert × Option SymState × Option SymState) :=
        match dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
        | some (.bool b, .scalar .Bool, Ω₁) =>
          let idx := switchTargetIdx data.branches data.fallback fun c =>
            match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false
          match branches[idx]? with
          | some blk => synthTryConcreteSwitch? synthBlock Ω₀ Ω₁ blk
          | none => none
        | _ => none
      let concreteEnum? : Option (SymStmtCert × Option SymState × Option SymState) :=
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
                    | some blk => synthTryConcreteSwitch? synthBlock Ω₀ Ω₁ blk
                    | none => none
                | _ => none
              | _, _ => none
            | none => none
          | none => none
        | _ => none
      let symBool? : Option (SymStmtCert × Option SymState × Option SymState) :=
        match dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
        | some (.sym _ (.scalar .Bool), .scalar .Bool, Ω₁) =>
          let idxT := switchTargetIdx data.branches data.fallback fun c =>
            match constExprMatchInt? krate c with | some n => n == 1 | none => false
          let idxF := switchTargetIdx data.branches data.fallback fun c =>
            match constExprMatchInt? krate c with | some n => n == 0 | none => false
          match branches[idxT]?, branches[idxF]? with
          | some blkT, some blkF =>
            match synthBlock Ω₁ blkT.statements, synthBlock Ω₁ blkF.statements with
            | some (tCerts, tEnd?, rT?), some (fCerts, fEnd?, rF?) =>
              match tebJoinSwitchArms? krate opaqueAdts aliasFuel fd [tEnd?, fEnd?] with
              | some (join?, [tRel, fRel]) =>
                let monoOk := match join? with
                  | some Ω_j => Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j
                  | none => true
                if monoOk then
                  some (.switchSym [] [] tCerts fCerts tEnd? fEnd? join? tRel fRel, join?, rT?.orElse (fun _ => rF?))
                else none
              | _ => none
            | _, _ => none
          | _, _ => none
        | _ => none
      let symInt? : Option (SymStmtCert × Option SymState × Option SymState) :=
        match dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
        | some (_, .scalar (.Integer _), Ω₁) =>
          match branches[data.fallback]? with
          | some blkD =>
            match synthIntArmsAux? krate synthBlock branches Ω₁ data.branches, synthBlock Ω₁ blkD.statements with
            | some (armCerts, armEnds?, rA?), some (defCerts, defEnd?, rD?) =>
              match tebJoinSwitchArms? krate opaqueAdts aliasFuel fd (armEnds? ++ [defEnd?]) with
              | some (join?, rels) =>
                let armRels := rels.take armEnds?.length
                let defRel := (rels.drop armEnds?.length).headD []
                let monoOk := match join? with
                  | some Ω_j => Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j
                  | none => true
                if monoOk then
                  some (.switchInt [] [] armCerts defCerts armEnds? defEnd? join? armRels defRel, join?,
                    rA?.orElse (fun _ => rD?))
                else none
              | none => none
            | _, _ => none
          | none => none
        | _ => none
      let symEnum? : Option (SymStmtCert × Option SymState × Option SymState) :=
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
                  match synthEnumArmsAux? krate synthBlock data.branches data.fallback branches enumBranches with
                  | some (armCerts, armEnds?, rE?) =>
                    match tebJoinSwitchArms? krate opaqueAdts aliasFuel fd armEnds? with
                    | some (join?, armRels) =>
                      let monoOk := match join? with
                        | some Ω_j => Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j
                        | none => true
                      if monoOk then
                        some (.switchEnumSym [] [] armCerts armEnds? join? armRels, join?, rE?)
                      else none
                    | none => none
                  | none => none
                | none => none
              | none => none
            | none => none
          | none => none
        | _ => none
      concreteBool?.orElse (fun _ => concreteEnum?.orElse (fun _ =>
        symBool?.orElse (fun _ => symInt?.orElse (fun _ => symEnum?))))).map
      fun (preReorg, _, cert, join?, ret?) =>
        let cert' := match cert with
          | .switchConcrete _ p2 ac ae j jr => .switchConcrete preReorg p2 ac ae j jr
          | .switchSym _ p2 tc fc te fe j tr fr => .switchSym preReorg p2 tc fc te fe j tr fr
          | .switchInt _ p2 ac dc ae de j ar dr => .switchInt preReorg p2 ac dc ae de j ar dr
          | .switchEnumSym _ p2 ac ae j ar => .switchEnumSym preReorg p2 ac ae j ar
          | other => other
        (cert', join?, rest, ret?)
  | .Loop _ => none

mutual
  private def tebStmtFuel : Statement → Nat
    | .Switch _ branches => 1 + tebBlocksFuel branches
    | .Loop body => 1 + tebStmtsFuel body.statements
    | _ => 1
  termination_by s => sizeOf s
  decreasing_by
    · simp_wf; omega
    · simp_wf; cases body; simp +arith
  private def tebStmtsFuel : List Statement → Nat
    | [] => 0
    | s :: ss => tebStmtFuel s + tebStmtsFuel ss
  termination_by ss => sizeOf ss
  decreasing_by all_goals (simp_wf; omega)
  private def tebBlocksFuel : List Block → Nat
    | [] => 0
    | b :: bs => tebStmtsFuel b.statements + tebBlocksFuel bs
  termination_by bs => sizeOf bs
  decreasing_by
    · simp_wf; cases b; simp +arith
    · simp_wf; omega
end

private def synthStraightBlockCertAux? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult) :
    Nat → SymState → List Statement →
    Option (List SymStmtCert × Option SymState × Option SymState)
  | 0, _, _ => none
  | _ + 1, Ω, [] => some ([], some Ω, none)
  | fuel + 1, Ω, s :: rest =>
    match synthNonLoopStmtCert? krate opaqueAdts aliasFuel fd spec argCount initRes?
        (fun Ω' ss' => synthStraightBlockCertAux? krate opaqueAdts aliasFuel fd spec argCount initRes? fuel Ω' ss')
        Ω s rest with
    | none => none
    | some (c, none, rem, r?) =>
      if rem.isEmpty then some ([c], none, r?) else none
    | some (c, some Ω_next, rem, r1?) =>
      (synthStraightBlockCertAux? krate opaqueAdts aliasFuel fd spec argCount initRes? fuel Ω_next rem).map
        fun (cs, end?, r2?) => (c :: cs, end?, r1?.orElse (fun _ => r2?))

/-- Synthesize certificates for a loop-free statement list (`[]` returns `normal? = some Ω`). -/
def synthStraightBlockCert? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
    (Ω : SymState) (ss : List Statement) :
    Option (List SymStmtCert × Option SymState × Option SymState) :=
  synthStraightBlockCertAux? krate opaqueAdts aliasFuel fd spec argCount initRes? (tebStmtsFuel ss + 1) Ω ss

/-- Top-level computable `SymBodyCert` synthesizer for loop-free functions, gated by `checkBorrowChecksCharon?`. -/
def synthStraightBodyCert? (krate : Crate) (fd : FunDecl)
    (opaqueAdts : List TypeDeclId := []) (aliasFuel : Nat := 64)
    (spec : SymOracleSpec := {}) : Option SymBodyCert :=
  match fd.body with
  | none => none
  | some sb =>
    match mkInitSymResult? krate fd aliasFuel with
    | none => none
    | some initRes =>
      match synthStraightBlockCert? krate opaqueAdts aliasFuel fd spec sb.argCount (some initRes)
          initRes.state sb.body.statements with
      | some (certs, none, some preRetState) =>
        let cert : SymBodyCert := { stmts := certs, preRetState, prepFuel := 16 }
        if checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel spec cert then some cert else none
      | _ => none

theorem synthStraightBodyCert?_sound {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId} {aliasFuel : Nat} {spec : SymOracleSpec} {cert : SymBodyCert}
    (h : synthStraightBodyCert? krate fd opaqueAdts aliasFuel spec = some cert) :
    checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel spec cert = true := by
  dsimp only [synthStraightBodyCert?] at h
  cases hsb : fd.body with
  | none => rw [hsb] at h; cases h
  | some sb =>
    rw [hsb] at h; dsimp only at h
    cases hinit : mkInitSymResult? krate fd aliasFuel with
    | none => rw [hinit] at h; cases h
    | some initRes =>
      rw [hinit] at h; dsimp only at h
      cases hsyn : synthStraightBlockCert? krate opaqueAdts aliasFuel fd spec sb.argCount (some initRes)
          initRes.state sb.body.statements with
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
            · rename_i hchk; simp only [Option.some.injEq] at h; subst h; exact hchk
            · cases h

end CertSynthesizer

/-! ## Section 4: Kernel-Checked `by cbv` Canaries (`id_u64`, `&mut u64` Call, `Option<&mut u32>` `Switch`) -/

section ElabCanaries

private abbrev u64LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U64))
private abbrev u32LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U32))
private abbrev u64Sym : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev u32Sym : SymTy := .scalar (.Integer (.Unsigned .U32))
private abbrev r0 : RegionVar := .free 0

private def canEmptyCrate : Crate :=
  { crateName := "m75_canary", targets := [], typeDecls := #[], funDecls := #[],
    globalDecls := #[], traitDecls := #[], traitImpls := #[] }

/-- Canary 1 (straight-line `id_u64`): `synthStraightBodyCert?` succeeds and passes
    `checkBorrowChecksCharon?` strictly inside the Lean kernel (`by cbv`). -/
private def canIdU64Fd : FunDecl :=
  { id := 0, itemMeta := { name := "id_u64", shortName := "id_u64" }
    generics := {}
    signature := { inputs := [u64LLBC], output := u64LLBC }
    body := some
      { argCount := 1
        locals := [{ index := 0, ty := u64LLBC }, { index := 1, ty := u64LLBC }]
        body := { statements :=
          [ .StorageLive 0
          , .Assign { kind := .Local 0, ty := u64LLBC }
              (.Use (.Move { kind := .Local 1, ty := u64LLBC }))
          , .StorageDead 1
          , .Return ] } } }

private example :
    (match synthStraightBodyCert? canEmptyCrate canIdU64Fd with
     | some cert => checkBorrowChecksCharon? canEmptyCrate canIdU64Fd [] 64 {} cert
     | none => false) = true := by
  cbv

/-- Canary 2 (`&'0 mut u64` callee call): `fn caller(x: &mut u64) -> u64` calls
    `fn take_mut(r: &'0 mut u64) -> u64`, exercising `.Call` + `&mut` reborrow & back-closure. -/
private def canMutRefLLBC : MiniRust.LLBC.Reg.Ty := .Ref u64LLBC .Mut (.Var { depth := 0, id := 0 })

private def canCalleeInfo : InferredSigSlots :=
  inferSigSlots
    { regions := [r0]
      inputs := [.ref r0 u64Sym .Mut]
      output := u64Sym
      outlives := [] }

private def canCalleeFnOp : FnOperand :=
  .Regular { kind := .Fun 1, generics := { regions := [], types := [], constGenerics := [], traitRefs := [] } }

private def canMutCallSpec : SymOracleSpec :=
  { isNoopDrop := fun _ _ => true
    callSig? := fun fnOp =>
      match fnOp with
      | .Regular { kind := .Fun 1, .. } => some canCalleeInfo
      | _ => none }

private def canMutCallerFd : FunDecl :=
  { id := 0, itemMeta := { name := "mut_caller", shortName := "mut_caller" }
    generics := { numRegions := 1 }
    signature := { inputs := [canMutRefLLBC], output := u64LLBC }
    body := some
      { argCount := 1
        locals := [ { index := 0, ty := u64LLBC }
                  , { index := 1, ty := canMutRefLLBC }
                  , { index := 2, ty := canMutRefLLBC } ]
        body := { statements :=
          [ .StorageLive 0
          , .StorageLive 2
          , .Assign { kind := .Local 2, ty := canMutRefLLBC }
              (.Ref { kind := .Projection { kind := .Local 1, ty := canMutRefLLBC } .Deref, ty := u64LLBC } .Mut)
          , .Call { func := canCalleeFnOp, args := [.Move { kind := .Local 2, ty := canMutRefLLBC }] }
              { kind := .Local 0, ty := u64LLBC } { statements := [] }
          , .StorageDead 2
          , .Return ] } } }

private def canMutPreRetState : SymState :=
  match mkInitSymResult? canEmptyCrate canMutCallerFd 64 with
  | none => .empty
  | some ir =>
    let stmts : List Statement :=
      [ .StorageLive 0
      , .StorageLive 2
      , .Assign { kind := .Local 2, ty := canMutRefLLBC }
          (.Ref { kind := .Projection { kind := .Local 1, ty := canMutRefLLBC } .Deref, ty := u64LLBC } .Mut)
      , .Call { func := canCalleeFnOp, args := [.Move { kind := .Local 2, ty := canMutRefLLBC }] }
          { kind := .Local 0, ty := u64LLBC } { statements := [] }
      , .StorageDead 2 ]
    (stmts.foldlM (fun Ω s =>
      dagPrep_checkStraightStep? canEmptyCrate [] 64 canMutCallerFd canMutCallSpec 1 Ω s) ir.state).getD .empty

private example :
    (synthStraightBlockCert? canEmptyCrate [] 64 canMutCallerFd canMutCallSpec 1 none
      (match mkInitSymResult? canEmptyCrate canMutCallerFd 64 with | some ir => ir.state | none => .empty)
      [ .StorageLive 0
      , .StorageLive 2
      , .Assign { kind := .Local 2, ty := canMutRefLLBC }
          (.Ref { kind := .Projection { kind := .Local 1, ty := canMutRefLLBC } .Deref, ty := u64LLBC } .Mut)
      , .Call { func := canCalleeFnOp, args := [.Move { kind := .Local 2, ty := canMutRefLLBC }] }
          { kind := .Local 0, ty := u64LLBC } { statements := [] }
      , .StorageDead 2 ]).isSome = true := by
  cbv

private example :
    let cert : SymBodyCert :=
      { stmts := [.plain, .plain, .plain, .plain, .plain, .retPrep [] [] 16]
        preRetState := canMutPreRetState
        prepFuel := 16 }
    (match mkInitSymResult? canEmptyCrate canMutCallerFd 64 with
     | some ir =>
       let stmts : List Statement :=
         [ .StorageLive 0
         , .StorageLive 2
         , .Assign { kind := .Local 2, ty := canMutRefLLBC }
             (.Ref { kind := .Projection { kind := .Local 1, ty := canMutRefLLBC } .Deref, ty := u64LLBC } .Mut)
         , .Call { func := canCalleeFnOp, args := [.Move { kind := .Local 2, ty := canMutRefLLBC }] }
             { kind := .Local 0, ty := u64LLBC } { statements := [] }
         , .StorageDead 2 ]
       match stmts.foldlM (fun Ω s =>
           dagPrep_checkStraightStep? canEmptyCrate [] 64 canMutCallerFd canMutCallSpec 1 Ω s) ir.state with
       | some Ω_pre =>
         Ω_pre.beq cert.preRetState &&
         match applyReorgStep? canEmptyCrate [] Ω_pre (.endAbsFlat 1) with
         | some Ω₂ =>
           match synthPreReorgForLoan? canEmptyCrate [] Ω₂ 3 16 with
           | some (_, tr) =>
             match runReorgTrace? canEmptyCrate [] Ω₂ tr with
             | some Ω₃ =>
               let trRel : List StateRelStep :=
                 [ .borToAbs (.localHole 1 .hole) 1 [] (.ref r0 u64Sym .Mut)
                 , .mergeAbs 0 1 0 ]
               match checkStateRelTraceWithEnv? canEmptyCrate [] 64 canMutCallerFd Ω₃ trRel with
               | some Ω_end => (checkFinalSymDag? canEmptyCrate ir Ω_end []).isSome
               | none => false
             | none => false
           | none => false
         | none => false
       | none => false
     | none => false) = true := by
  cbv

/-- Canary 3 (`Option<&'0 mut u32>` `Switch`): matches `opt : Option<&'0 mut u32>`,
    reading `*r` in `Some(r)` vs returning `0 : u32` in `None` with `joinBranchList?`
    and verified `optionAdtMap` / `optionAdtCodec`. -/
private def canOptTypeDecl : TypeDecl :=
  { id := 0
    itemMeta := { name := "Option", shortName := "Option" }
    generics := { numRegions := 0, numTypes := 1 }
    kind := .Enum
      [ { name := "None", fields := [], discriminant := { ty := .Signed .Isize, value := 0 } }
      , { name := "Some", fields := [{ name := "0", ty := .TypeVar { depth := 0, id := 0 } }],
          discriminant := { ty := .Signed .Isize, value := 1 } } ]
    layouts := [], monoLayouts := [] }

private def canOptCrate : Crate :=
  { crateName := "m75_opt_canary", targets := [], typeDecls := #[some canOptTypeDecl],
    funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private def canOptRefU32LLBC : MiniRust.LLBC.Reg.Ty :=
  .Adt
    { id := 0
      generics :=
        { regions := []
          types := [.Ref u32LLBC .Mut (.Var { depth := 0, id := 0 })]
          constGenerics := []
          traitRefs := [] }
      builtin := none }

private def canOptSomeFieldPlace : MiniRust.LLBC.Reg.Place :=
  { kind := .Projection { kind := .Local 1, ty := canOptRefU32LLBC } (.Field (some 1) 0)
    ty := .Ref u32LLBC .Mut (.Var { depth := 0, id := 0 }) }

private def canOptSomeDerefPlace : MiniRust.LLBC.Reg.Place :=
  { kind := .Projection canOptSomeFieldPlace .Deref
    ty := u32LLBC }

private def canOptMutFd : FunDecl :=
  { id := 0, itemMeta := { name := "unwrap_or_zero", shortName := "unwrap_or_zero" }
    generics := { numRegions := 1 }
    signature := { inputs := [canOptRefU32LLBC], output := u32LLBC }
    body := some
      { argCount := 1
        locals := [ { index := 0, ty := u32LLBC }
                  , { index := 1, ty := canOptRefU32LLBC } ]
        body := { statements :=
          [ .StorageLive 0
          , .Switch
              { scrutinee := .Copy { kind := .Local 1, ty := canOptRefU32LLBC }
                branches :=
                  [ ({ kind := .Integer { ty := .Signed .Isize, value := 0 }, ty := .Scalar (.Integer (.Signed .Isize)) }, 0)
                  , ({ kind := .Integer { ty := .Signed .Isize, value := 1 }, ty := .Scalar (.Integer (.Signed .Isize)) }, 1) ]
                fallback := 0 }
              [ { statements :=
                    [ .Assign { kind := .Local 0, ty := u32LLBC }
                        (.Use (.Const { kind := .Integer { ty := .Unsigned .U32, value := 0 }, ty := u32LLBC })) ] }
              , { statements :=
                    [ .Assign { kind := .Local 0, ty := u32LLBC }
                        (.Use (.Copy canOptSomeDerefPlace)) ] } ]
          , .Return ] } } }

private example :
    (match synthStraightBodyCert? canOptCrate canOptMutFd with
     | some cert =>
       checkBorrowChecksCharon? canOptCrate canOptMutFd [] 64 {} cert &&
       tebCheckCharonExtractCompat? canOptCrate canOptMutFd [] 64 {} cert
     | none => false) = true := by
  cbv

private def canIdU64Cert? : Option SymBodyCert :=
  synthStraightBodyCert? canEmptyCrate canIdU64Fd

private example :
    (match canIdU64Cert? with
     | some cert =>
       checkBorrowChecksCharon? canEmptyCrate canIdU64Fd [] 64 {} cert &&
       tebCheckCharonExtractCompat? canEmptyCrate canIdU64Fd [] 64 {} cert
     | none => false) = true := by
  cbv

private noncomputable def canIdU64CanonicalCert? (Eff : Effect.{0}) :
    Option (Σ cert : SymBodyCert,
      BorrowChecksCharonGen canEmptyCrate canIdU64Fd (fun _ _ _ => none) 64
        (@canonicalPolyFnITreeModel Eff canEmptyCrate canIdU64Fd (fun _ _ _ => none) 64 [] {} {} {} cert)
        [] {} {}) :=
  match _h : canIdU64Cert? with
  | none => none
  | some cert =>
    if hchk : checkBorrowChecksCharon? canEmptyCrate canIdU64Fd [] 64 {} cert then
      if hcomp : tebCheckCharonExtractCompat? canEmptyCrate canIdU64Fd [] 64 {} cert then
        some ⟨cert, mkCanonicalBorrowChecksCharonGen CalleeSpecTableMatches_default hchk hcomp⟩
      else none
    else none

end ElabCanaries

end Aeneas.Elab
