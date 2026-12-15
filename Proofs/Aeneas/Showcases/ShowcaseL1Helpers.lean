/-
  Wave-5B Shared Layer-1 Symbolic Borrow-Checking & Mode-1 Instantiation Helpers
  (`Aeneas.Showcases.ShowcaseL1Helpers`, companion to `M80..M83` `*L1.lean`).

  Crate-independent (`0` `import_llbc`, `0` `IrisWP` dependency) Layer-1 helpers extending
  `M75`/`M76`/`M77` for real Charon `0.1.341` `--reconstruct-matches --erase-body-lifetimes`
  output:
  1. `define_showcase_l1_crate`: loads & slices `.llbc` JSON `Crate` constants matching the
     `*Defs.lean` crate witnesses 1-to-1.
  2. `scSynthPreReorgForStmt?`: extends `synthPreReorgForStmt?` with:
     - Outermost-first symbolic container & reference expansion along projection prefixes
       (`.expandSymRefMut`, `.expandSymRefShr`, `.expandSymTuple`, `.expandSymBTuple`,
       `.expandSymStruct`, `.expandSymBStruct`, `.expandSymBox`, `.expandSymBBox`),
     - Two-phase `.borrowRes ℓ` activation via `.activateResBor` (`findLoanShrSymHole?`),
     - Blocking loan & dead-borrow clearing (`synthPreReorgForHole?`).
  3. `scCleanupDeadAnonsAndAbs?` + `scSynthBodyCert?` / `scSynthDropGlueCert?`: tears down dead
     anonymous borrows and finished `canEndNow` abstractions at loop `Continue` / `Break` edges,
     gated end-to-end by `checkBorrowChecksCharon? && tebCheckCharonExtractCompat?`.
  4. Marker-clause-permissive Mode-1 intra-crate instantiation (`scInstMode1Callee?`,
     `mkShowcaseSymOracleSpec`, `mkShowcaseCalleeSpecTable`, `mkShowcaseCalleeSpecTable_matches`),
     allowing Charon `--precise-drops` `Sized` / `NoopDestruct` marker clauses (`numTraitClauses ≥ 0`)
     whenever `sig_callee` has `allTraitClauses = []` and `instSigGTyHasNoTraitImpl = true`.
-/
import Proofs.Aeneas.Elab.CompileCrateCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Showcases

open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.Aeneas.Std _root_.Aeneas.Sym _root_.Aeneas.ITree
open _root_.Aeneas.Sym.Checker _root_.Aeneas.Elab
open _root_.ITree (Effect ITree)
open _root_.MiniRust.Iris (termE)

macro "sc_cbv" : tactic =>
  `(tactic| (cbv; first | done | (dsimp; first | done | (cbv; first | done | (dsimp; cbv)))))

@[cbv_eval] theorem sc_array_getElem?_toList {α : Type _} (a : Array α) (i : Nat) :
    a[i]? = a.toList[i]? :=
  Array.getElem?_toList.symm

@[cbv_eval] theorem sc_array_size_mk {α : Type _} (l : List α) :
    (Array.mk l).size = l.length := rfl

@[cbv_eval] theorem sc_array_getElem_mk {α : Type _} (l : List α) (i : Nat)
    (h : i < (Array.mk l).size) :
    (Array.mk l)[i]'h = l[i]'h := rfl

/-! ## Section 1: Direct `.llbc` JSON `Crate` Loader & Array Slicer -/

section LoadAndSliceCrate
open Lean Meta Elab Command

initialize scCrateCacheExt : Lean.EnvExtension (List (Lean.Name × Crate)) ←
  Lean.registerEnvExtension (pure [])

private def scAddNoncompDecl (stx : Syntax) (fullName : Lean.Name) (tyExpr valExpr : Expr) :
    CommandElabM Unit := do
  liftTermElabM do
    let env ← getEnv
    let height := valExpr.foldConsts 0 fun c h =>
      match env.find? c with
      | some (.defnInfo v) => match v.hints with | .regular h' => max h (h' + 1) | _ => h
      | _ => h
    addDecl (.defnDecl {
      name := fullName, levelParams := [], type := tyExpr,
      value := valExpr, hints := .regular height, safety := .safe
    })
    modifyEnv (Lean.addNoncomputable · fullName)
    addDeclarationRangesFromSyntax fullName stx

private def scSliceArr {α : Type} (arr : Array α) (maxLen : Nat) : Array α :=
  arr.extract 0 (Nat.min maxLen arr.size)

private def scAddReflCbvEvalThm (stx : Syntax) (shortThmName : String) (lhsExpr rhsExpr : Expr) :
    CommandElabM Unit := do
  let ns ← getCurrNamespace
  let thmId := Lean.Name.mkSimple shortThmName
  let fullThmName := ns ++ thmId
  liftTermElabM do
    let eqTy ← mkEq lhsExpr rhsExpr
    let pf ← mkEqRefl rhsExpr
    addDecl (.thmDecl {
      name := fullThmName, levelParams := [], type := eqTy, value := pf
    })
    addDeclarationRangesFromSyntax fullThmName stx
  let identStx := mkIdentFrom stx thmId
  elabCommand (← `(command| attribute [cbv_eval] $identStx:ident))

/-- Load a `MiniRust.LLBC.Crate` directly from an `.llbc` JSON path, slice its 5 declaration
    arrays `(typeDecls, funDecls, globalDecls, traitDecls, traitImpls)` to match `*Defs.lean`,
    and isolate `funDecls` behind a `@[cbv_opaque]` constant with `O(1)` `@[cbv_eval]` per-function
    lookups so `Crate` projections (`.typeDecls`, `.traitImpls`, etc.) reduce natively in `by cbv`
    while `funDecls` bodies are never walked. -/
elab stx:"define_showcase_l1_crate " id:ident path:str
    "(" nTy:num "," nFn:num "," nGl:num "," nTd:num "," nTi:num ")" : command => do
  let raw ← loadCrateFromJsonOrConst (.inr path.getString)
  let sliced : Crate :=
    { raw with
      typeDecls := scSliceArr raw.typeDecls nTy.getNat
      funDecls := scSliceArr raw.funDecls nFn.getNat
      globalDecls := scSliceArr raw.globalDecls nGl.getNat
      traitDecls := scSliceArr raw.traitDecls nTd.getNat
      traitImpls := scSliceArr raw.traitImpls nTi.getNat }
  let ns ← getCurrNamespace
  let baseStr := id.getId.toString
  let funsShort := Lean.Name.mkSimple s!"{baseStr}_funDecls"
  let funsFull := ns ++ funsShort
  let funsTy := toTypeExpr (Array (Option MiniRust.LLBC.Reg.FunDecl))
  scAddNoncompDecl stx funsFull funsTy (toExpr sliced.funDecls)
  -- Build `sliced` expression with `funDecls` replaced by the `O(1)` constant `funsFull`.
  let krateFullName := ns ++ id.getId
  let valExpr ← liftTermElabM do
    let rawExpr := toExpr { sliced with funDecls := #[] }
    -- `{ sliced with funDecls := #[] }` is `Crate.mk a0 a1 a2 a3 a4 typeDecls (#[]) globalDecls ...`
    let fn := rawExpr.getAppFn
    let args := rawExpr.getAppArgs
    -- Field index 6 of `Crate.mk` is `funDecls` (`crateName, charonVersion, hasErrors, runtimeChecks, targets, typeDecls, funDecls`).
    let args' := args.set! 6 (mkConst funsFull)
    pure (mkAppN fn args')
  scAddNoncompDecl stx krateFullName (mkConst ``MiniRust.LLBC.Reg.Crate) valExpr
  let krateConst := mkConst krateFullName
  for (fd?, idx) in sliced.funDecls.toList.zipIdx do
    if let some fd := fd? then
      if fd.id == idx then
        let fdShort := Lean.Name.mkSimple s!"{baseStr}_fd_{idx}"
        let fdFull := ns ++ fdShort
        scAddNoncompDecl stx fdFull (mkConst ``MiniRust.LLBC.Reg.FunDecl) (toExpr fd)
        let fdConst := mkConst fdFull
        let idxExpr := toExpr idx
        let someFdExpr := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``MiniRust.LLBC.Reg.FunDecl) fdConst
        scAddReflCbvEvalThm stx s!"{baseStr}_cbv_lookup_fd_{idx}"
          (mkApp2 (mkConst ``Aeneas.Elab.cccLookupFunDecl?) krateConst idxExpr) someFdExpr
        scAddReflCbvEvalThm stx s!"{baseStr}_cbv_lookup_val_fd_{idx}"
          (mkApp2 (mkConst ``Aeneas.Elab.cccLookupFunDecl?) valExpr idxExpr) someFdExpr
        scAddReflCbvEvalThm stx s!"{baseStr}_cbv_get_fd_{idx}"
          (mkApp2 (mkConst ``Aeneas.Elab.cccGetFunDecl) krateConst idxExpr) fdConst
        scAddReflCbvEvalThm stx s!"{baseStr}_cbv_get_val_fd_{idx}"
          (mkApp2 (mkConst ``Aeneas.Elab.cccGetFunDecl) valExpr idxExpr) fdConst
  let funsIdent := mkIdentFrom stx funsShort
  elabCommand (← `(command| attribute [cbv_opaque] $funsIdent:ident))
  modifyEnv fun env => scCrateCacheExt.modifyState env fun xs => (krateFullName, sliced) :: xs

end LoadAndSliceCrate

/-! ## Section 2: Extended Pre-Reorg, Two-Phase Activation, & Loop Teardown Synthesizer -/

section ShowcaseBodySynth

/-- All strict projection prefixes of `pl` in outermost-first order. -/
private def scProjectionPrefixesOfPlace : Place → List Place
  | { kind := .Projection base _, .. } => scProjectionPrefixesOfPlace base ++ [base]
  | _ => []

private def scPlacesOfOperand : Operand → List Place
  | .Copy pl | .Move pl => [pl]
  | .Const _ => []

private def scPlacesOfRval : Rvalue → List Place
  | .Use op _ | .UnaryOp _ op | .Repeat op _ _ | .ShallowInitBox op _ => scPlacesOfOperand op
  | .BinaryOp _ l r => scPlacesOfOperand l ++ scPlacesOfOperand r
  | .Aggregate _ ops => ops.flatMap scPlacesOfOperand
  | .Ref pl _ | .Discriminant pl | .Len pl _ _ => [pl]
  | _ => []

private def scTargetPlacesOfStmt : Statement → List Place
  | .Assign dest rv => scPlacesOfRval rv ++ [dest]
  | .SetDiscriminant dest _ | .Drop dest _ _ _ | .PlaceMention dest => [dest]
  | .Call c dest _ => dest :: c.args.flatMap scPlacesOfOperand
  | .Assert data _ => scPlacesOfOperand data.cond
  | .Switch data _ => scPlacesOfOperand data.scrutinee
  | .StorageDead loc => [{ kind := .Local loc, ty := .Error "local" }]
  | _ => []

private def scDestPlaceOfStmt? : Statement → Option Place
  | .Assign dest _ => some dest
  | .Call _ dest _ => some dest
  | _ => none

private def scFindSomeZipIdx? {α β : Type} (xs : List α)
    (f : List α → α → List α → Option β) : Option β :=
  let rec go (pre : List α) : List α → Option β
    | [] => none
    | x :: post =>
      match f pre x post with
      | some b => some b
      | none => go (pre ++ [x]) post
  go [] xs

/-- Locate a `.borrowRes ℓ _` leaf inside `v` outside `.borrowMut`/`.loanShr`. -/
private def scFindBorrowResCtxInVal? : Nat → SymValCtx → SymVal → Option (LLBC.Loan × SymValCtx)
  | 0, _, _ => none
  | fuel + 1, ctx, v =>
    match v with
    | .borrowRes ℓ _ => some (ℓ, ctx)
    | .box inner => scFindBorrowResCtxInVal? fuel (ctx.comp (.box .hole)) inner
    | .tuple fs =>
      scFindSomeZipIdx? fs fun pre f post =>
        scFindBorrowResCtxInVal? fuel (ctx.comp (.tuple pre .hole post)) f
    | .variant tid vid disc fs =>
      scFindSomeZipIdx? fs fun pre f post =>
        scFindBorrowResCtxInVal? fuel (ctx.comp (.variant tid vid disc pre .hole post)) f
    | .array et es =>
      scFindSomeZipIdx? es fun pre e post =>
        scFindBorrowResCtxInVal? fuel (ctx.comp (.array et pre .hole post)) e
    | .slice et es =>
      scFindSomeZipIdx? es fun pre e post =>
        scFindBorrowResCtxInVal? fuel (ctx.comp (.slice et pre .hole post)) e
    | _ => none

/-- End any dead `.borrowShr ℓ` in `Ω.anons` blocking activation of `.borrowRes ℓ`. -/
private def scClearAnonShrBorForLoan (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (ℓ : LLBC.Loan) :
    Nat → SymState → List ReorgStep → SymState × List ReorgStep
  | 0, curΩ, revTr => (curΩ, revTr)
  | fuel + 1, curΩ, revTr =>
    let step? := curΩ.anons.toList.findSome? fun (u, v) =>
      match v with
      | .borrowShr ℓ' _ =>
        if ℓ' == ℓ then some (ReorgStep.endShrBorHole (.anonHole u .hole)) else none
      | _ => none
    match step? with
    | none => (curΩ, revTr)
    | some stp =>
      match checkReorgStepWithEnv? krate opaqueAdts aliasFuel curΩ stp with
      | some nextΩ => scClearAnonShrBorForLoan krate opaqueAdts aliasFuel ℓ fuel nextΩ (stp :: revTr)
      | none => (curΩ, revTr)

/-- Activate all `.borrowRes` sub-values inside `pl` (up to `fuel` activations). -/
private def scActivateResBorsAtPlace (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (pl : Place) :
    Nat → SymState → List ReorgStep → SymState × List ReorgStep
  | 0, curΩ, revTr => (curΩ, revTr)
  | fuel + 1, curΩ, revTr =>
    match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel curΩ pl with
    | none => (curΩ, revTr)
    | some (sp, Ω_pl) =>
      if !Ω_pl.beq curΩ then (curΩ, revTr)
      else match resolvePlace? Ω_pl sp 16 with
      | none => (curΩ, revTr)
      | some h_pl =>
        if Bool.or h_pl.insideBorrowMut h_pl.insideLoanShr then (curΩ, revTr)
        else match h_pl.read? Ω_pl with
        | none => (curΩ, revTr)
        | some v =>
          match scFindBorrowResCtxInVal? 32 .hole v with
          | none => (curΩ, revTr)
          | some (ℓ, C) =>
            let (Ω_c, revTr₁) := scClearAnonShrBorForLoan krate opaqueAdts aliasFuel ℓ 8 curΩ revTr
            match findLoanShrSymHole? Ω_c ℓ with
            | none => (curΩ, revTr)
            | some (h_loan, _) =>
              let stp := ReorgStep.activateResBor h_loan (h_pl.comp C)
              match checkReorgStepWithEnv? krate opaqueAdts aliasFuel Ω_c stp with
              | some Ω_act =>
                scActivateResBorsAtPlace krate opaqueAdts aliasFuel pl fuel Ω_act (stp :: revTr₁)
              | none => (curΩ, revTr)

private def scReadTargetToLoanTarget? : SymReadTarget → Option SymLoanTarget
  | .symHole h => some (.symHole h)
  | .absHole aid idx C => some (.absHole aid idx C)
  | _ => none

/-- Pick a symbolic expansion `ReorgStep` for a projection prefix place `pl`. -/
private def scExpandPrefixStep? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (curΩ : SymState) (pl : Place) :
    Option (SymState × ReorgStep) :=
  match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel curΩ pl with
  | none => none
  | some (sp, Ω_pl) =>
    if !Ω_pl.beq curΩ then none
    else
      let tryMut? : Option (SymState × ReorgStep) :=
        match resolvePlace? Ω_pl sp 16 with
        | some h =>
          match h.read? Ω_pl with
          | some (.symB _ (.ref _ _ .Mut)) =>
            let stp := ReorgStep.expandSymRefMut h
            (checkReorgStepWithEnv? krate opaqueAdts aliasFuel curΩ stp).map (·, stp)
          | _ => none
        | none => none
      tryMut?.orElse fun _ =>
        match (resolvePlaceRead? Ω_pl sp 16).bind scReadTargetToLoanTarget? with
        | none => none
        | some t₀ =>
          let t : SymLoanTarget :=
            match t₀.read? Ω_pl with
            | some (.loanShr ℓ _) =>
              match t₀ with
              | .symHole h => .symHole (h.comp (.loanShr ℓ .hole))
              | .absHole aid idx C => .absHole aid idx (C.comp (.loanShr ℓ .hole))
            | _ => t₀
          let stp? : Option ReorgStep :=
            match t.read? Ω_pl with
            | some (.sym _ (.tuple _)) => some (.expandSymTuple t)
            | some (.symB _ (.tuple _)) => some (.expandSymBTuple t)
            | some (.sym _ (.adt _ _ _ _ _)) => some (.expandSymStruct t)
            | some (.symB _ (.adt _ _ _ _ _)) => some (.expandSymBStruct t)
            | some (.sym _ (.box _)) => some (.expandSymBox t)
            | some (.symB _ (.box _)) => some (.expandSymBBox t)
            | some (.symB _ (.ref _ _ .Shared)) => some (.expandSymRefShr t)
            | _ => none
          match stp? with
          | none => none
          | some stp => (checkReorgStepWithEnv? krate opaqueAdts aliasFuel curΩ stp).map (·, stp)

private def scFindAnonEndableMutLoan? : Nat → SymVal → Option LLBC.Loan
  | 0, _ => none
  | fuel + 1, v =>
    match v with
    | .borrowMut ℓ inner => if inner.canEndMutBor then some ℓ else scFindAnonEndableMutLoan? fuel inner
    | .box inner => scFindAnonEndableMutLoan? fuel inner
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
      fs.findSome? (scFindAnonEndableMutLoan? fuel)
    | _ => none

private def scFindDeadLoanShrInVal? (Ω : SymState) : Nat → SymVal → Option LLBC.Loan
  | 0, _ => none
  | fuel + 1, v =>
    match v with
    | .loanShr ℓ snap =>
      (scFindDeadLoanShrInVal? Ω fuel snap).orElse fun _ =>
        if !Ω.hasBorrowShrRes ℓ && !snap.containsLoan ℓ then some ℓ else none
    | .borrowMut _ inner | .box inner => scFindDeadLoanShrInVal? Ω fuel inner
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
      fs.findSome? (scFindDeadLoanShrInVal? Ω fuel)
    | _ => none

private def scPickCleanupTrace? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (curΩ : SymState) : Option (SymState × List ReorgStep) :=
  -- 1. Dead `.borrowShr` / `.borrowRes` / `.borrowFake` in `anons`
  let deadAnon? : Option (SymState × List ReorgStep) :=
    curΩ.anons.toList.findSome? fun (u, _) =>
      match pickEndShrBorHoleInPlace? curΩ (.anonHole u .hole) with
      | none => none
      | some stp => (checkReorgStepWithEnv? krate opaqueAdts aliasFuel curΩ stp).map (·, [stp])
  deadAnon?.orElse fun _ =>
    -- 2. Endable `.borrowMut ℓ v` sitting in `anons`
    let anonMut? : Option (SymState × List ReorgStep) :=
      curΩ.anons.toList.findSome? fun (_, v) =>
        match scFindAnonEndableMutLoan? 16 v with
        | none => none
        | some ℓ =>
          match synthPreReorgForLoan? krate opaqueAdts curΩ ℓ 64 with
          | none => none
          | some (_, tr) =>
            if tr.isEmpty then none
            else (checkReorgTraceWithEnv? krate opaqueAdts aliasFuel curΩ tr).map (·, tr)
    anonMut?.orElse fun _ =>
      -- 3. Unreferenced `.loanShr ℓ` (`!hasBorrowShrRes ℓ`) in locals, anons, or `canEnd` abs
      let deadShrLoc? : Option LLBC.Loan :=
        curΩ.locals.toList.findSome? fun (_, s) =>
          match s with
          | .dead _ => none
          | .live v => scFindDeadLoanShrInVal? curΩ 16 v
      let deadShrAnon? : Option LLBC.Loan :=
        deadShrLoc?.orElse fun _ =>
          curΩ.anons.toList.findSome? fun (_, v) => scFindDeadLoanShrInVal? curΩ 16 v
      let deadShrAbs? : Option LLBC.Loan :=
        deadShrAnon?.orElse fun _ =>
          curΩ.abs.findSome? fun A =>
            A.entries.findSome? fun
              | .loanShr ℓ snap =>
                (scFindDeadLoanShrInVal? curΩ 16 snap).orElse fun _ =>
                  if !curΩ.hasBorrowShrRes ℓ && !snap.containsLoan ℓ then some ℓ else none
              | _ => none
      let shrLoanStep? : Option (SymState × List ReorgStep) :=
        match deadShrAbs? with
        | none => none
        | some ℓ =>
          match synthPreReorgForLoan? krate opaqueAdts curΩ ℓ 64 with
          | none => none
          | some (_, tr) =>
            if tr.isEmpty then none
            else (checkReorgTraceWithEnv? krate opaqueAdts aliasFuel curΩ tr).map (·, tr)
      shrLoanStep?.orElse fun _ =>
        -- 4. Finished `canEndNow` abstractions
        curΩ.abs.findSome? fun A =>
          if !A.canEndNow then none
          else
            let stp :=
              if curΩ.abs.all (fun C => !C.parents.contains A.id) then ReorgStep.endAbsFlat A.id
              else ReorgStep.endAbsDag A.id
            (checkReorgStepWithEnv? krate opaqueAdts aliasFuel curΩ stp).map (·, [stp])

private def scCleanupLoop (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) :
    Nat → SymState → List ReorgStep → SymState × List ReorgStep
  | 0, curΩ, acc => (curΩ, acc)
  | fuel + 1, curΩ, acc =>
    match scPickCleanupTrace? krate opaqueAdts aliasFuel curΩ with
    | none => (curΩ, acc)
    | some (nextΩ, tr) => scCleanupLoop krate opaqueAdts aliasFuel fuel nextΩ (acc ++ tr)

/-- Tear down dead `anons` borrows, unreferenced shared loans, and `canEndNow` abstractions
    before loop `Continue` / `Break` edges, re-verifying the trace via `checkReorgTraceWithEnv?`. -/
def scCleanupDeadAnonsAndAbs? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (fuel : Nat := 16) : SymState × List ReorgStep :=
  let (_, tr) := scCleanupLoop krate opaqueAdts aliasFuel fuel Ω []
  if tr.isEmpty then (Ω, [])
  else match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω tr with
    | some Ω_fin => (Ω_fin, tr)
    | none => (Ω, [])

/-- Extended pre-reorg synthesizer supporting projection-prefix symbolic container/ref expansion,
    two-phase `.borrowRes` activation, and blocking-loan clearing. -/
def scSynthPreReorgForStmt? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (s : Statement) (forceCleanup : Bool := false) : SymState × List ReorgStep :=
  let targetPls := scTargetPlacesOfStmt s
  let projPls := targetPls.flatMap scProjectionPrefixesOfPlace
  -- Pass 0: on Switch / Ref / Loop boundaries (or block/arm tails), clean up dead anons & canEnd abs
  let (Ω₀_pre, rev₀) :=
    if forceCleanup || (match s with | .Switch _ _ | .Assign _ (.Ref _ _) | .Loop _ => true | _ => false) then
      let (Ω_c, tr_c) := scCleanupDeadAnonsAndAbs? krate opaqueAdts aliasFuel Ω 16
      (Ω_c, tr_c.reverse)
    else (Ω, [])
  -- Pass 1 (2 rounds for chained deref + struct/tuple projection): expand symbolic prefixes
  let (Ω₁, rev₁) := [0, 1].foldl (fun acc _ =>
    projPls.foldl (fun (curΩ, accTr) pl =>
      match scExpandPrefixStep? krate opaqueAdts aliasFuel curΩ pl with
      | some (nextΩ, stp) => (nextΩ, stp :: accTr)
      | none => (curΩ, accTr)) acc) (Ω₀_pre, rev₀)
  -- Pass 2: activate two-phase `.borrowRes` inside prefixes and target places
  let (Ω₂, rev₂) := (projPls ++ targetPls).foldl (fun (curΩ, accTr) pl =>
    scActivateResBorsAtPlace krate opaqueAdts aliasFuel pl 4 curΩ accTr) (Ω₁, rev₁)
  -- Pass 3: expand any newly exposed symbolic prefixes after activation
  let (Ω₃, rev₃) := projPls.foldl (fun (curΩ, accTr) pl =>
    match scExpandPrefixStep? krate opaqueAdts aliasFuel curΩ pl with
    | some (nextΩ, stp) => (nextΩ, stp :: accTr)
    | none => (curΩ, accTr)) (Ω₂, rev₂)
  -- Pass 4: clear blocking loans / dead borrows on target places
  let (_, rev₄) := targetPls.foldl (fun (curΩ, accTr) pl =>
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
              | none =>
                let (Ω_cl, tr_cl) := scCleanupDeadAnonsAndAbs? krate opaqueAdts aliasFuel curΩ 16
                if tr_cl.isEmpty then (curΩ, accTr)
                else match synthPreReorgForHole? krate opaqueAdts aliasFuel Ω_cl h with
                  | some (Ω'', tr_h) => (Ω'', tr_h.reverse ++ tr_cl.reverse ++ accTr)
                  | none => (Ω_cl, tr_cl.reverse ++ accTr)
            else (curΩ, accTr)
          | none => (curΩ, accTr)
        | none => (curΩ, accTr)
      else (curΩ, accTr)
    | none => (curΩ, accTr)) (Ω₃, rev₃)
  let tr := rev₄.reverse
  if tr.isEmpty then (Ω, [])
  else match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω tr with
    | some Ω_fin => (Ω_fin, tr)
    | none => (Ω, [])

mutual
  private def scStmtFuel : Statement → Nat
    | .Switch _ branches => scBlocksFuel branches
    | .Loop body => scStmtsFuel body.statements
    | _ => 0
  termination_by s => sizeOf s
  decreasing_by
    · simp_wf; omega
    · simp_wf; cases body; simp +arith

  private def scStmtsFuel : List Statement → Nat
    | [] => 1
    | s :: ss => 2 + scStmtFuel s + scStmtsFuel ss
  termination_by ss => sizeOf ss
  decreasing_by all_goals (simp_wf; omega)

  private def scBlocksFuel : List Block → Nat
    | [] => 0
    | b :: bs => scStmtsFuel b.statements + scBlocksFuel bs
  termination_by bs => sizeOf bs
  decreasing_by
    · simp_wf; cases b; simp +arith
    · simp_wf; omega
end

private def scAlignArmJoinRels? :
    List (Option SymState) → List (List StateRelStep) → Option (List (List StateRelStep))
  | [], _ => some []
  | none :: restEnds, trs => (scAlignArmJoinRels? restEnds trs).map ([] :: ·)
  | some _ :: restEnds, tr :: restTrs => (scAlignArmJoinRels? restEnds restTrs).map (tr :: ·)
  | some _ :: _, [] => none

private def scJoinSwitchArms? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) (fd : FunDecl)
    (armEnds? : List (Option SymState)) :
    Option (Option SymState × List (List StateRelStep)) :=
  let falling := armEnds?.filterMap id
  match falling with
  | [] => some (none, armEnds?.map (fun _ => []))
  | [Ω_j] =>
    if Ω_j.checkBoxDerefPtrsAlive 16 then
      some (some Ω_j, armEnds?.map (fun _ => []))
    else none
  | _ :: _ :: _ =>
    match joinBranchList? krate opaqueAdts falling 64 with
    | none => none
    | some res =>
      if !res.joined.checkBoxDerefPtrsAlive 16 then none
      else if !checkJoinBranchesWithEnv? krate opaqueAdts aliasFuel fd (falling.zip res.traces) res.joined then none
      else (scAlignArmJoinRels? armEnds? res.traces).map (some res.joined, ·)

private def scSolveArmToTarget? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) (fd : FunDecl)
    (Ω_tgt : SymState) : Option SymState → Option (List StateRelStep)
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

private def scAlignSwitchTail? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) (fd : FunDecl)
    (Ω₀ Ω_tgt : SymState) (c : SymStmtCert) : Option SymStmtCert :=
  if Bool.or (!Ω_tgt.checkBoxDerefPtrsAlive 16) (!tebStaticLoansMonoB Ω₀ Ω_tgt) then none
  else match c with
  | .switchConcrete preReorg preRel armCerts armEnd? joinState? _ =>
    match joinState? with
    | none => some c
    | some _ =>
      (scSolveArmToTarget? krate opaqueAdts aliasFuel fd Ω_tgt armEnd?).map fun tr =>
        .switchConcrete preReorg preRel armCerts armEnd? (some Ω_tgt) tr
  | .switchSym preReorg preRel tc fc te? fe? joinState? _ _ =>
    match joinState? with
    | none => some c
    | some _ =>
      match scSolveArmToTarget? krate opaqueAdts aliasFuel fd Ω_tgt te?,
            scSolveArmToTarget? krate opaqueAdts aliasFuel fd Ω_tgt fe? with
      | some tRel, some fRel =>
        some (.switchSym preReorg preRel tc fc te? fe? (some Ω_tgt) tRel fRel)
      | _, _ => none
  | .switchInt preReorg preRel ac dc aes? de? joinState? _ _ =>
    match joinState? with
    | none => some c
    | some _ =>
      match aes?.mapM (scSolveArmToTarget? krate opaqueAdts aliasFuel fd Ω_tgt),
            scSolveArmToTarget? krate opaqueAdts aliasFuel fd Ω_tgt de? with
      | some armRels, some defRel =>
        some (.switchInt preReorg preRel ac dc aes? de? (some Ω_tgt) armRels defRel)
      | _, _ => none
  | .switchEnumSym preReorg preRel ac aes? joinState? _ =>
    match joinState? with
    | none => some c
    | some _ =>
      (aes?.mapM (scSolveArmToTarget? krate opaqueAdts aliasFuel fd Ω_tgt)).map fun armRels =>
        .switchEnumSym preReorg preRel ac aes? (some Ω_tgt) armRels
  | _ => some c

private def scPrependPreToCert (preReorg : List ReorgStep) (preRel : List StateRelStep) :
    SymStmtCert → SymStmtCert
  | .plain r1 r2 pr => .plain (preReorg ++ r1) (preRel ++ r2) pr
  | .retPrep r1 r2 pf => .retPrep (preReorg ++ r1) (preRel ++ r2) pf
  | .shallowBoxDrop r1 r2 => .shallowBoxDrop (preReorg ++ r1) (preRel ++ r2)
  | .switchConcrete r1 r2 ac ae j jr => .switchConcrete (preReorg ++ r1) (preRel ++ r2) ac ae j jr
  | .switchSym r1 r2 tc fc te fe j tr fr => .switchSym (preReorg ++ r1) (preRel ++ r2) tc fc te fe j tr fr
  | .switchInt r1 r2 ac dc ae de j ar dr => .switchInt (preReorg ++ r1) (preRel ++ r2) ac dc ae de j ar dr
  | .switchEnumSym r1 r2 ac ae j ar => .switchEnumSym (preReorg ++ r1) (preRel ++ r2) ac ae j ar
  | .loop r1 r2 inv init bc bj => .loop (preReorg ++ r1) (preRel ++ r2) inv init bc bj

mutual
  private def scCollectMoveToAnonSteps? (krate : Crate) (opaqueAdts : List TypeDeclId)
      (aliasFuel : Nat) (h : SymHole) (v : SymVal) (ty : SymTy) (nextU : LLBC.Unnamed) :
      Option (List StateRelStep × SymVal × LLBC.Unnamed) :=
    if !v.hasBorrows then some ([], v, nextU)
    else if Bool.or (mutBorrowsInVal v).isEmpty (v.isMoveToAnonModeBOk && ty.isMoveToAnonModeBTy) then
      some ([.moveToAnon h nextU ty], .bot ty, nextU + 1)
    else match v, ty with
    | .box inner, .box innerTy =>
      (scCollectMoveToAnonSteps? krate opaqueAdts aliasFuel (h.comp (.box .hole)) inner innerTy nextU).map
        fun (tr, inner', u') => (tr, .box inner', u')
    | .tuple fs, .tuple ts =>
      if fs.length != ts.length then none
      else
        (scCollectMoveToAnonList? krate opaqueAdts aliasFuel
          (fun pre post => h.comp (.tuple pre .hole post)) [] fs ts nextU).map
          fun (tr, fs', u') => (tr, .tuple fs', u')
    | .tuple fs, .adt id rs ts cs trs =>
      match structAdtFields? krate opaqueAdts id rs ts cs trs aliasFuel with
      | some (none, fieldTys) =>
        if fs.length != fieldTys.length then none
        else
          (scCollectMoveToAnonList? krate opaqueAdts aliasFuel
            (fun pre post => h.comp (.tuple pre .hole post)) [] fs fieldTys nextU).map
            fun (tr, fs', u') => (tr, .tuple fs', u')
      | _ => none
    | .variant tid vid disc fs, .adt id rs ts cs trs =>
      if tid != id then none
      else match enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) aliasFuel with
      | some (_, fieldTys) =>
        if fs.length != fieldTys.length then none
        else
          (scCollectMoveToAnonList? krate opaqueAdts aliasFuel
            (fun pre post => h.comp (.variant tid vid disc pre .hole post)) [] fs fieldTys nextU).map
            fun (tr, fs', u') => (tr, .variant tid vid disc fs', u')
      | none => none
    | .array elemTy fs, .array elemTy' _ =>
      (scCollectMoveToAnonArr? krate opaqueAdts aliasFuel
        (fun pre post => h.comp (.array elemTy pre .hole post)) [] fs elemTy' nextU).map
        fun (tr, fs', u') => (tr, .array elemTy fs', u')
    | _, _ => none
  termination_by sizeOf v
  decreasing_by
    all_goals (simp_wf; try omega)

  private def scCollectMoveToAnonList? (krate : Crate) (opaqueAdts : List TypeDeclId)
      (aliasFuel : Nat) (mkH : List SymVal → List SymVal → SymHole)
      (revPre : List SymVal) :
      List SymVal → List SymTy → LLBC.Unnamed → Option (List StateRelStep × List SymVal × LLBC.Unnamed)
    | [], [], nextU => some ([], [], nextU)
    | f :: fs, t :: ts, nextU => do
      let (stps1, f', nextU1) ← scCollectMoveToAnonSteps? krate opaqueAdts aliasFuel
        (mkH revPre.reverse fs) f t nextU
      let (stps2, fs', nextU2) ← scCollectMoveToAnonList? krate opaqueAdts aliasFuel mkH
        (f' :: revPre) fs ts nextU1
      return (stps1 ++ stps2, f' :: fs', nextU2)
    | _, _, _ => none
  termination_by fs => sizeOf fs

  private def scCollectMoveToAnonArr? (krate : Crate) (opaqueAdts : List TypeDeclId)
      (aliasFuel : Nat) (mkH : List SymVal → List SymVal → SymHole)
      (revPre : List SymVal) :
      List SymVal → SymTy → LLBC.Unnamed → Option (List StateRelStep × List SymVal × LLBC.Unnamed)
    | [], _, nextU => some ([], [], nextU)
    | f :: fs, elemTy, nextU => do
      let (stps1, f', nextU1) ← scCollectMoveToAnonSteps? krate opaqueAdts aliasFuel
        (mkH revPre.reverse fs) f elemTy nextU
      let (stps2, fs', nextU2) ← scCollectMoveToAnonArr? krate opaqueAdts aliasFuel mkH
        (f' :: revPre) fs elemTy nextU1
      return (stps1 ++ stps2, f' :: fs', nextU2)
  termination_by fs => sizeOf fs
end

private def scSynthMoveToAnonPreRel? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (fd : FunDecl) (Ω : SymState) (s : Statement) : Option (SymState × List StateRelStep) :=
  match scDestPlaceOfStmt? s with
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
            match scCollectMoveToAnonSteps? krate opaqueAdts aliasFuel h v_old ty Ω.freshAnon with
            | some (tr, _, _) =>
              if tr.isEmpty then none
              else if tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω tr then
                (checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω tr).map (·, tr)
              else none
            | none => none
          else none
        | _, _ => none

private def scSynthCallArgValToSymBPreRel? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (fd : FunDecl) (spec? : Option SymOracleSpec) (Ω : SymState) (s : Statement) :
    Option (SymState × List StateRelStep) :=
  match s, spec? with
  | .Call c _ _, some spec =>
    match spec.callSig? c.func with
    | none => none
    | some info =>
      let (Ω_fin, revSteps) := (c.args.zip info.sig.inputs).foldl
        (fun (curΩ, acc) (op, τ_in) =>
          if !(τ_in.hasBorrows && τ_in.isSymProjHeadDag && τ_in.flatMut && !τ_in.projRegions.isEmpty) then
            (curΩ, acc)
          else
            match op with
            | .Move pl | .Copy pl =>
              match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel curΩ pl with
              | none => (curΩ, acc)
              | some (sp, Ω_pl) =>
                if !Ω_pl.beq curΩ then (curΩ, acc)
                else match resolvePlace? Ω_pl sp 16 with
                | none => (curΩ, acc)
                | some h =>
                  match h.read? Ω_pl with
                  | none | some (.symB _ _) => (curΩ, acc)
                  | some _ =>
                    let stp := StateRelStep.valToSymB h curΩ.freshSym τ_in curΩ.freshAbsId τ_in.projRegions
                    if tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel curΩ [stp] then
                      match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd curΩ [stp] with
                      | some nextΩ => (nextΩ, stp :: acc)
                      | none => (curΩ, acc)
                    else (curΩ, acc)
            | .Const _ => (curΩ, acc))
        (Ω, [])
      let tr := revSteps.reverse
      if tr.isEmpty then none
      else if tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω tr then
        match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω tr with
        | some Ω_chk => if Ω_chk.beq Ω_fin then some (Ω_chk, tr) else none
        | none => none
      else none
  | _, _ => none

private def scSynthStmtPreRel? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (fd : FunDecl) (spec? : Option SymOracleSpec) (Ω : SymState) (s : Statement) :
    Option (SymState × List StateRelStep) :=
  let (Ω₁, tr₁) := match scSynthMoveToAnonPreRel? krate opaqueAdts aliasFuel fd Ω s with
    | some (Ω', tr') => (Ω', tr')
    | none => (Ω, [])
  let (_, tr₂) := match scSynthCallArgValToSymBPreRel? krate opaqueAdts aliasFuel fd spec? Ω₁ s with
    | some (Ω'', tr'') => (Ω'', tr'')
    | none => (Ω₁, [])
  let tr := tr₁ ++ tr₂
  if tr.isEmpty then none
  else if tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω tr then
    (checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω tr).map (·, tr)
  else none

private def scCheckPreRel? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) (fd : FunDecl)
    (Ω : SymState) (preReorg : List ReorgStep) (preRel : List StateRelStep) : Option SymState :=
  match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω preReorg with
  | none => none
  | some Ω₁ =>
    if tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω₁ preRel then
      checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω₁ preRel
    else none

private def scSynthWithPre? {α : Type} (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (fd : FunDecl) (Ω : SymState) (s : Statement)
    (attempt : SymState → Option α)
    (spec? : Option SymOracleSpec := none)
    (forceCleanup : Bool := false) :
    Option (List ReorgStep × List StateRelStep × SymState × α) :=
  let (Ω_sw, preSw) :=
    if forceCleanup || (match s with | .Switch _ _ => true | _ => false) then
      scSynthPreReorgForStmt? krate opaqueAdts aliasFuel Ω s forceCleanup
    else (Ω, [])
  match attempt Ω_sw with
  | some a => some (preSw, [], Ω_sw, a)
  | none =>
    let (Ω_re, preReorg) := scSynthPreReorgForStmt? krate opaqueAdts aliasFuel Ω s forceCleanup
    if !preReorg.isEmpty then
      match attempt Ω_re with
      | some a => some (preReorg, [], Ω_re, a)
      | none =>
        match scSynthStmtPreRel? krate opaqueAdts aliasFuel fd spec? Ω_re s with
        | some (Ω₀, preRel) =>
          match scCheckPreRel? krate opaqueAdts aliasFuel fd Ω preReorg preRel with
          | some Ω₀' =>
            if Ω₀'.beq Ω₀ then (attempt Ω₀').map fun a => (preReorg, preRel, Ω₀', a) else none
          | none => none
        | none => none
    else
      match scSynthStmtPreRel? krate opaqueAdts aliasFuel fd spec? Ω s with
      | some (Ω₀, preRel) =>
        match attempt Ω₀ with
        | some a => some ([], preRel, Ω₀, a)
        | none =>
          let (_, preReorg₂) := scSynthPreReorgForStmt? krate opaqueAdts aliasFuel Ω₀ s forceCleanup
          if preReorg₂.isEmpty then none
          else
            match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω preReorg₂ with
            | none => none
            | some Ω_r =>
              match scSynthStmtPreRel? krate opaqueAdts aliasFuel fd spec? Ω_r s with
              | some (Ω_f, preRel₂) =>
                match scCheckPreRel? krate opaqueAdts aliasFuel fd Ω preReorg₂ preRel₂ with
                | some Ω_chk =>
                  if Ω_chk.beq Ω_f then (attempt Ω_chk).map fun a => (preReorg₂, preRel₂, Ω_chk, a) else none
                | none => none
              | none => none
      | none => none

private def scTryRetPrepWithFuel? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) (fd : FunDecl)
    (initRes? : Option InitSymResult) (Ω₀ : SymState) (prepFuel : Nat) :
    Option (Bool × Nat × SymState) :=
  match initRes? with
  | none =>
    match Ω₀.getLocal? 0 with
    | some (.live v_ret) => if v_ret.isOwnedReturned then some (true, prepFuel, Ω₀) else none
    | _ => none
  | some initRes =>
    match prepFinalSymDag? krate opaqueAdts initRes Ω₀ prepFuel with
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

private def scEndDeadBorrowsOnNonRetLocals (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (Ω : SymState) : SymState × List ReorgStep :=
  let (_, tr) := Ω.locals.toList.foldl (fun (curΩ, acc) (x, _) =>
    if x == 0 then (curΩ, acc)
    else match endDeadBorrowsInPlace? krate opaqueAdts curΩ (.localHole x .hole) 16 with
      | some (nextΩ, tr_x) =>
        if tr_x.isEmpty then (curΩ, acc) else (nextΩ, acc ++ tr_x)
      | none => (curΩ, acc)) (Ω, [])
  if tr.isEmpty then (Ω, [])
  else match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω tr with
    | some Ω_fin => (Ω_fin, tr)
    | none => (Ω, [])

private def scAbsLendsTo (A₁ A₂ : RegionAbs) : Bool :=
  A₁.entries.any fun e₁ =>
    A₂.entries.any fun e₂ =>
      match e₁, e₂ with
      | .loanMut ℓ _, .borrowMut ℓ' _ => ℓ == ℓ'
      | .projLoans σ τ₁ R₁, .projBorrows σ' τ₂ R₂ => σ == σ' && projMaskMatch τ₁ R₁ τ₂ R₂
      | .loanShr ℓ _, .borrowShr ℓ' _ => ℓ == ℓ'
      | _, _ => false

private def scTryOneRelStep? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) (fd : FunDecl)
    (Ω : SymState) (stp : StateRelStep) : Option SymState :=
  if tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω [stp] then
    checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω [stp]
  else none

private def scDirectionalMergeLoop (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) (fd : FunDecl)
    (initRes : InitSymResult) :
    Nat → SymState → List StateRelStep → SymState × List StateRelStep
  | 0, Ω, tr => (Ω, tr)
  | fuel + 1, Ω, tr =>
    let mainIds := initRes.mainAbsIds.map Prod.snd
    let dagIds := mainIds ++ initRes.pipeAbsIds.map Prod.snd
    let nonDagAbs := Ω.abs.filter fun A => !dagIds.contains A.id
    if nonDagAbs.isEmpty then (Ω, tr)
    else
      let pairTmp? := nonDagAbs.findSome? fun A₁ =>
        nonDagAbs.findSome? fun A₂ =>
          if A₁.id != A₂.id && scAbsLendsTo A₁ A₂ then
            let stp := StateRelStep.mergeAbs A₁.id A₂.id A₁.id
            (scTryOneRelStep? krate opaqueAdts aliasFuel fd Ω stp).map (stp, ·)
          else none
      match pairTmp? with
      | some (stp, Ω') => scDirectionalMergeLoop krate opaqueAdts aliasFuel fd initRes fuel Ω' (tr ++ [stp])
      | none =>
        let intoMain? := mainIds.findSome? fun mid =>
          match Ω.findAbs? mid with
          | none => none
          | some A_m =>
            nonDagAbs.findSome? fun A_tmp =>
              if scAbsLendsTo A_m A_tmp then
                let stp := StateRelStep.mergeAbs mid A_tmp.id mid
                (scTryOneRelStep? krate opaqueAdts aliasFuel fd Ω stp).map (stp, ·)
              else none
        match intoMain? with
        | some (stp, Ω') => scDirectionalMergeLoop krate opaqueAdts aliasFuel fd initRes fuel Ω' (tr ++ [stp])
        | none => (Ω, tr)

private def scDirectionalPreHarvestAndMerge? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (fd : FunDecl) (initRes : InitSymResult) (Ω : SymState) :
    Option (SymState × List StateRelStep) :=
  let (Ω₁, tr₁) := Ω.anons.toList.foldl (fun (cur, acc) (u, v) =>
    if Bool.or (!v.hasBorrows) (Bool.or v.hasOuterLoan v.hasResBorrow) then (cur, acc)
    else
      let stp := StateRelStep.anonToAbs u cur.freshAbsId []
      match scTryOneRelStep? krate opaqueAdts aliasFuel fd cur stp with
      | some nxt => (nxt, acc ++ [stp])
      | none => (cur, acc)) (Ω, [])
  let (Ω₂, tr₂) := Ω₁.locals.toList.foldl (fun (cur, acc) (x, slot) =>
    if x == 0 then (cur, acc)
    else match slot with
    | .dead _ | .live (.bot _) => (cur, acc)
    | .live v =>
      if Bool.or v.hasNoLoansOrBorrows (Bool.or v.hasOuterLoan v.hasResBorrow) then (cur, acc)
      else match (initRes.state.localSymTy? x).orElse (fun _ => inferValSymTy? krate opaqueAdts cur v) with
      | none => (cur, acc)
      | some ty =>
        let stp := StateRelStep.borToAbs (.localHole x .hole) cur.freshAbsId [] ty
        match scTryOneRelStep? krate opaqueAdts aliasFuel fd cur stp with
        | some nxt => (nxt, acc ++ [stp])
        | none => (cur, acc)) (Ω₁, tr₁)
  let (_, tr₃) := scDirectionalMergeLoop krate opaqueAdts aliasFuel fd initRes 16 Ω₂ tr₂
  if tr₃.isEmpty then none
  else if tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω tr₃ then
    (checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel fd Ω tr₃).map (·, tr₃)
  else none

private def scSynthRetCert? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) (fd : FunDecl)
    (initRes? : Option InitSymResult) (Ω : SymState) :
    Option (SymStmtCert × Option SymState) :=
  let attempt (Ω₀ : SymState) : Option (Bool × Nat × SymState) :=
    (scTryRetPrepWithFuel? krate opaqueAdts aliasFuel fd initRes? Ω₀ 16).orElse fun _ =>
      scTryRetPrepWithFuel? krate opaqueAdts aliasFuel fd initRes? Ω₀ 32
  let tryWithDirHarvest (preReorg : List ReorgStep) (Ω_src : SymState) :
      Option (SymStmtCert × Option SymState) :=
    match attempt Ω_src with
    | some (isPlain, pf, Ω_preRet) =>
      if isPlain then some (.plain preReorg [] [], some Ω_preRet)
      else some (.retPrep preReorg [] pf, some Ω_preRet)
    | none =>
      match initRes? with
      | none => none
      | some initRes =>
        match scDirectionalPreHarvestAndMerge? krate opaqueAdts aliasFuel fd initRes Ω_src with
        | none => none
        | some (Ω_h, preRel) =>
          match attempt Ω_h with
          | some (isPlain, pf, Ω_preRet) =>
            if isPlain then some (.plain preReorg preRel [], some Ω_preRet)
            else some (.retPrep preReorg preRel pf, some Ω_preRet)
          | none => none
  match scSynthWithPre? krate opaqueAdts aliasFuel fd Ω .Return attempt with
  | some (preReorg, preRel, _, isPlain, pf, Ω_preRet) =>
    if isPlain then some (.plain preReorg preRel [], some Ω_preRet)
    else some (.retPrep preReorg preRel pf, some Ω_preRet)
  | none =>
    (tryWithDirHarvest [] Ω).orElse fun _ =>
      let (Ω_loc, tr_loc) := scEndDeadBorrowsOnNonRetLocals krate opaqueAdts aliasFuel Ω
      let (_, tr_cl0) := scCleanupDeadAnonsAndAbs? krate opaqueAdts aliasFuel Ω_loc 16
      let tr_cl := tr_loc ++ tr_cl0
      let afterClean? : Option (SymStmtCert × Option SymState) :=
        if tr_cl.isEmpty then none
        else match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω tr_cl with
          | none => none
          | some Ω_cl => tryWithDirHarvest tr_cl Ω_cl
      afterClean?.orElse fun _ =>
        match synthReturnTeardown? krate opaqueAdts Ω 8 64 with
        | some (.leaf trace _) =>
          match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω trace with
          | none => none
          | some Ω₀ => tryWithDirHarvest trace Ω₀
        | _ => none

private def scSynthBreakOrContinueCert? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (fd : FunDecl) (Ω : SymState) (tgt? : Option SymState) :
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
        let (Ω_cl, tr_cl) := scCleanupDeadAnonsAndAbs? krate opaqueAdts aliasFuel Ω 16
        let cleanTry? := if tr_cl.isEmpty then none else tryRel Ω_cl tr_cl
        cleanTry?.orElse fun _ =>
          match synthBreakPostReorg? krate opaqueAdts Ω [] 64 with
          | none => none
          | some (_, preReorg) =>
            match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω preReorg with
            | none => none
            | some Ω_re => tryRel Ω_re preReorg

private def scCheckReturnSummary? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (fd : FunDecl) (initRes? : Option InitSymResult) (Ω : SymState) : Bool :=
  Bool.or (scSynthRetCert? krate opaqueAdts aliasFuel fd initRes? Ω).isSome
    (synthReturnTeardown? krate opaqueAdts Ω 8 64).isSome

private def scEvalLoopSummaryIntArms? (krate : Crate)
    (evalBlk : SymState → List Statement → Option (LoopBodySummary × Option SymState))
    (allBranches : List Block) (Ω₁ : SymState) :
    List (ConstExpr × Nat) → Option (LoopBodySummary × List (Option SymState))
  | [] => some ({ contStates := [], brk0States := [] }, [])
  | (c, brIdx) :: rest =>
    match constExprMatchInt? krate c, allBranches[brIdx]? with
    | some _, some blk =>
      match evalBlk Ω₁ blk.statements, scEvalLoopSummaryIntArms? krate evalBlk allBranches Ω₁ rest with
      | some (s1, e1?), some (sRest, esRest) =>
        some ({ contStates := s1.contStates ++ sRest.contStates,
                brk0States := s1.brk0States ++ sRest.brk0States }, e1? :: esRest)
      | _, _ => none
    | _, _ => none

private def scEvalLoopSummaryEnumArms? (krate : Crate)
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
            scEvalLoopSummaryEnumArms? krate evalBlk dataBranches fallback allBranches rest with
      | some (s1, e1?), some (sRest, esRest) =>
        some ({ contStates := s1.contStates ++ sRest.contStates,
                brk0States := s1.brk0States ++ sRest.brk0States }, e1? :: esRest)
      | _, _ => none
    | none => none

private def scEvalLoopSummaryAux? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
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
      scEvalLoopSummaryAux? krate opaqueAdts aliasFuel fd spec argCount initRes?
        outerBrk outerCont (loopFuel + 1) stmtFuel onBrk onCont Ω' ss'
    match s with
    | .Assign tmpPl (.Ref bPl .Mut) =>
      match rest with
      | .Call cCall destPl _uw :: rest' =>
        match scSynthWithPre? krate opaqueAdts aliasFuel fd Ω s (fun Ω₀ =>
            tebCheckShallowBoxDrop? krate opaqueAdts aliasFuel Ω₀ tmpPl bPl destPl cCall) (some spec) with
        | some (_, _, _, Ω₃) => evalSub Ω₃ rest'
        | none =>
          match scSynthWithPre? krate opaqueAdts aliasFuel fd Ω s (fun Ω₀ =>
              tebRunStraightWithPostRel? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s []) (some spec) with
          | some (_, _, _, Ω_fin) => evalSub Ω_fin rest
          | none => none
      | _ =>
        match scSynthWithPre? krate opaqueAdts aliasFuel fd Ω s (fun Ω₀ =>
            tebRunStraightWithPostRel? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s []) (some spec) with
        | some (_, _, _, Ω_fin) => evalSub Ω_fin rest
        | none => none
    | .Assign _ _ | .SetDiscriminant _ _ | .StorageLive _ | .StorageDead _
    | .PlaceMention _ | .Drop _ _ _ _ | .Assert _ _ | .Call _ _ _ | .Nop =>
      match scSynthWithPre? krate opaqueAdts aliasFuel fd Ω s (fun Ω₀ =>
          tebRunStraightWithPostRel? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s [])
          (some spec) rest.isEmpty with
      | some (_, _, _, Ω_fin) => evalSub Ω_fin rest
      | none => none
    | .Return =>
      if !rest.isEmpty then none
      else if scCheckReturnSummary? krate opaqueAdts aliasFuel fd initRes? Ω then
        some ({ contStates := [], brk0States := [] }, none)
      else none
    | .Break d =>
      let (Ω_cl, _) := scCleanupDeadAnonsAndAbs? krate opaqueAdts aliasFuel Ω 16
      (onBrk d Ω_cl).map fun sum => (sum, none)
    | .Continue d =>
      let (Ω_cl, _) := scCleanupDeadAnonsAndAbs? krate opaqueAdts aliasFuel Ω 16
      (onCont d Ω_cl).map fun sum => (sum, none)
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
                match scJoinSwitchArms? krate opaqueAdts aliasFuel fd [tEnd?, fEnd?] with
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
              match scEvalLoopSummaryIntArms? krate evalSub branches Ω₁ data.branches,
                    evalSub Ω₁ blkD.statements with
              | some (sA, armEnds?), some (sD, defEnd?) =>
                match scJoinSwitchArms? krate opaqueAdts aliasFuel fd (armEnds? ++ [defEnd?]) with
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
                    match scEvalLoopSummaryEnumArms? krate evalSub data.branches data.fallback branches enumBranches with
                    | some (sE, armEnds?) =>
                      match scJoinSwitchArms? krate opaqueAdts aliasFuel fd armEnds? with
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
        concreteBool?.orElse (fun _ => concreteEnum?.orElse (fun _ =>
          symBool?.orElse (fun _ => symInt?.orElse (fun _ => symEnum?))))
      (scSynthWithPre? krate opaqueAdts aliasFuel fd Ω s attempt).bind fun (_, _, _, res) => some res
    | .Loop innerBody =>
      let innerEval? (Ω_c : SymState) : Option LoopBodySummary :=
        (scEvalLoopSummaryAux? krate opaqueAdts aliasFuel fd spec argCount initRes?
          outerBrk outerCont loopFuel (scStmtsFuel innerBody.statements + 1)
          (fun d Ω_x => match d with
            | 0 => some { contStates := [], brk0States := [Ω_x] }
            | d' + 1 => onBrk d' Ω_x)
          (fun d Ω_x => match d with
            | 0 => some { contStates := [Ω_x], brk0States := [] }
            | d' + 1 => onCont d' Ω_x)
          Ω_c innerBody.statements).map fun (sum, fall?) =>
            match fall? with
            | some Ω_f =>
              let (Ω_fc, _) := scCleanupDeadAnonsAndAbs? krate opaqueAdts aliasFuel Ω_f 16
              { sum with contStates := sum.contStates ++ [Ω_fc] }
            | none => sum
      match synthesizeLoopInvariant? krate opaqueAdts innerEval? Ω [] 4 64 64 with
      | none => none
      | some innerCert =>
        let brk0Join? := innerCert.postBreak?.map Prod.fst
        match brk0Join? with
        | none =>
          if rest.isEmpty then some ({ contStates := [], brk0States := [] }, none) else none
        | some Ω_a => evalSub Ω_a rest
termination_by loopFuel stmtFuel _ _ _ _ => (loopFuel, stmtFuel)

def scEvalLoopBodySummary? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
    (brkPost contPost : Nat → Option SymState) (loopFuel : Nat) (bodyStmts : List Statement)
    (Ω_cand : SymState) : Option LoopBodySummary :=
  (scEvalLoopSummaryAux? krate opaqueAdts aliasFuel fd spec argCount initRes?
    brkPost contPost (loopFuel + 1) (scStmtsFuel bodyStmts + 1)
    (fun d Ω_x => match d with
      | 0 => some { contStates := [], brk0States := [Ω_x] }
      | d' + 1 => if (brkPost d').isSome then some { contStates := [], brk0States := [] } else none)
    (fun d Ω_x => match d with
      | 0 => some { contStates := [Ω_x], brk0States := [] }
      | d' + 1 => if (contPost d').isSome then some { contStates := [], brk0States := [] } else none)
    Ω_cand bodyStmts).map fun (sum, fall?) =>
      match fall? with
      | some Ω_f =>
        let (Ω_fc, _) := scCleanupDeadAnonsAndAbs? krate opaqueAdts aliasFuel Ω_f 16
        { sum with contStates := sum.contStates ++ [Ω_fc] }
      | none => sum

private def scSynthStraightTail? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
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
  (scSynthWithPre? krate opaqueAdts aliasFuel fd Ω s attempt (some spec) restIsEmpty).map
    fun (preReorg, preRel, _, postRel, Ω_fin) =>
      (.plain preReorg preRel postRel, some Ω_fin)

private def scSynthIntArmsAux? (krate : Crate) (synthBlock : BlockSynthFn)
    (allBranches : List Block) (Ω₁ : SymState) :
    List (ConstExpr × Nat) →
    Option (List (List SymStmtCert) × List (Option SymState) × Option SymState)
  | [] => some ([], [], none)
  | (c, brIdx) :: rest =>
    match constExprMatchInt? krate c, allBranches[brIdx]? with
    | some _, some blk =>
      match synthBlock Ω₁ blk.statements, scSynthIntArmsAux? krate synthBlock allBranches Ω₁ rest with
      | some (ac, ae, ar?), some (acs, aes, rRest?) =>
        some (ac :: acs, ae :: aes, rRest?.orElse (fun _ => ar?))
      | _, _ => none
    | _, _ => none

private def scSynthEnumArmsAux? (krate : Crate) (synthBlock : BlockSynthFn)
    (dataBranches : List (ConstExpr × Nat)) (fallback : Nat) (allBranches : List Block) :
    List ExpandEnumBranch →
    Option (List (List SymStmtCert) × List (Option SymState) × Option SymState)
  | [] => some ([], [], none)
  | br :: rest =>
    let idx := switchTargetIdx dataBranches fallback fun c =>
      match constExprMatchInt? krate c with | some n => n == br.disc | none => false
    match allBranches[idx]? with
    | some blk =>
      match synthBlock br.state blk.statements, scSynthEnumArmsAux? krate synthBlock dataBranches fallback allBranches rest with
      | some (ac, ae, ar?), some (acs, aes, rRest?) =>
        some (ac :: acs, ae :: aes, rRest?.orElse (fun _ => ar?))
      | _, _ => none
    | none => none

private def scSynthTryConcreteSwitch?
    (synthBlock : BlockSynthFn) (Ω₀ Ω₁ : SymState) (blk : Block) :
    Option (SymStmtCert × Option SymState × Option SymState) :=
  (synthBlock Ω₁ blk.statements).bind fun (ac, ae?, ar?) =>
    match ae? with
    | none => some (.switchConcrete [] [] ac none none [], none, ar?)
    | some Ω_e =>
      if Ω_e.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_e then
        some (.switchConcrete [] [] ac (some Ω_e) (some Ω_e) [], some Ω_e, ar?)
      else none

private def scSynthSwitchCert? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) (fd : FunDecl)
    (synthBlock : BlockSynthFn) (Ω : SymState) (data : SwitchData) (branches : List Block) :
    Option (SymStmtCert × Option SymState × Option SymState) :=
  let attempt (Ω₀ : SymState) : Option (SymStmtCert × Option SymState × Option SymState) :=
    let concreteBool? :=
      match dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
      | some (.bool b, .scalar .Bool, Ω₁) =>
        let idx := switchTargetIdx data.branches data.fallback fun c =>
          match constExprMatchInt? krate c with | some n => n == (if b then 1 else 0) | none => false
        match branches[idx]? with
        | some blk => scSynthTryConcreteSwitch? synthBlock Ω₀ Ω₁ blk
        | none => none
      | _ => none
    let concreteEnum? :=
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
                  | some blk => scSynthTryConcreteSwitch? synthBlock Ω₀ Ω₁ blk
                  | none => none
              | _ => none
            | _, _ => none
          | none => none
        | none => none
      | _ => none
    let symBool? :=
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
            match scJoinSwitchArms? krate opaqueAdts aliasFuel fd [tEnd?, fEnd?] with
            | some (join?, [tRel, fRel]) =>
              let monoOk := match join? with
                | some Ω_j => Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j
                | none => true
              if monoOk then
                some (SymStmtCert.switchSym [] [] tCerts fCerts tEnd? fEnd? join? tRel fRel, join?, rT?.orElse (fun _ => rF?))
              else none
            | _ => none
          | _, _ => none
        | _, _ => none
      | _ => none
    let symInt? :=
      match dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
      | some (_, .scalar (.Integer _), Ω₁) =>
        match branches[data.fallback]? with
        | some blkD =>
          match scSynthIntArmsAux? krate synthBlock branches Ω₁ data.branches, synthBlock Ω₁ blkD.statements with
          | some (armCerts, armEnds?, rA?), some (defCerts, defEnd?, rD?) =>
            match scJoinSwitchArms? krate opaqueAdts aliasFuel fd (armEnds? ++ [defEnd?]) with
            | some (join?, rels) =>
              let armRels := rels.take armEnds?.length
              let defRel := (rels.drop armEnds?.length).headD []
              let monoOk := match join? with
                | some Ω_j => Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j
                | none => true
              if monoOk then
                some (SymStmtCert.switchInt [] [] armCerts defCerts armEnds? defEnd? join? armRels defRel, join?,
                  rA?.orElse (fun _ => rD?))
              else none
            | none => none
          | _, _ => none
        | none => none
      | _ => none
    let symEnum? :=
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
                match scSynthEnumArmsAux? krate synthBlock data.branches data.fallback branches enumBranches with
                | some (armCerts, armEnds?, rE?) =>
                  match scJoinSwitchArms? krate opaqueAdts aliasFuel fd armEnds? with
                  | some (join?, armRels) =>
                    let monoOk := match join? with
                      | some Ω_j => Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j
                      | none => true
                    if monoOk then
                      some (SymStmtCert.switchEnumSym [] [] armCerts armEnds? join? armRels, join?, rE?)
                    else none
                  | none => none
                | none => none
              | none => none
            | none => none
          | none => none
        | none => none
      | _ => none
    concreteBool?.orElse (fun _ => concreteEnum?.orElse (fun _ =>
      symBool?.orElse (fun _ => symInt?.orElse (fun _ => symEnum?))))
  (scSynthWithPre? krate opaqueAdts aliasFuel fd Ω (.Switch data branches) attempt).map
    fun (preReorg, preRel, _, c, join?, r?) => (scPrependPreToCert preReorg preRel c, join?, r?)

mutual
  def scSynthStmtCert? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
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
        scSynthBlockCertAux? krate opaqueAdts aliasFuel fd spec argCount initRes?
          (loopFuel' + 1) stmtFuel' Ω' ss' brkPost contPost none
      match s with
      | .Assign tmpPl (.Ref bPl .Mut) =>
        match rest with
        | .Call cCall destPl _uw :: rest' =>
          let tryShallow? := scSynthWithPre? krate opaqueAdts aliasFuel fd Ω s fun Ω₀ =>
            match tebCheckShallowBoxDrop? krate opaqueAdts aliasFuel Ω₀ tmpPl bPl destPl cCall with
            | none => none
            | some Ω₃ =>
              match rest'.isEmpty, normalTarget? with
              | true, some Ω_tgt => if Ω₃.beq Ω_tgt then some Ω₃ else none
              | _, _ => some Ω₃
          match tryShallow? with
          | some (preReorg, preRel, _, Ω₃) => some (.shallowBoxDrop preReorg preRel, some Ω₃, rest', none)
          | none =>
            (scSynthStraightTail? krate opaqueAdts aliasFuel fd spec argCount Ω s rest.isEmpty normalTarget?).map
              fun (c, next?) => (c, next?, rest, none)
        | _ =>
          (scSynthStraightTail? krate opaqueAdts aliasFuel fd spec argCount Ω s rest.isEmpty normalTarget?).map
            fun (c, next?) => (c, next?, rest, none)
      | .Assign _ _ | .SetDiscriminant _ _ | .StorageLive _ | .StorageDead _
      | .PlaceMention _ | .Drop _ _ _ _ | .Assert _ _ | .Call _ _ _ | .Nop =>
        (scSynthStraightTail? krate opaqueAdts aliasFuel fd spec argCount Ω s rest.isEmpty normalTarget?).map
          fun (c, next?) => (c, next?, rest, none)
      | .Return =>
        if !rest.isEmpty then none
        else (scSynthRetCert? krate opaqueAdts aliasFuel fd initRes? Ω).map fun (c, pr?) => (c, none, [], pr?)
      | .Break d =>
        (scSynthBreakOrContinueCert? krate opaqueAdts aliasFuel fd Ω (brkPost d)).map
          fun c => (c, none, rest, none)
      | .Continue d =>
        (scSynthBreakOrContinueCert? krate opaqueAdts aliasFuel fd Ω (contPost d)).map
          fun c => (c, none, rest, none)
      | .Panic _ _ | .UnwindTerminate _ | .UnwindResume | .UndefinedBehavior | .Unsupported _ =>
        some (.plain [] [] [], none, rest, none)
      | .Switch data branches =>
        match scSynthSwitchCert? krate opaqueAdts aliasFuel fd synthArm Ω data branches with
        | none => none
        | some (c, next?, ret?) =>
          match rest.isEmpty, normalTarget? with
          | true, some Ω_tgt =>
            match next? with
            | none => some (c, none, rest, ret?)
            | some _ =>
              (scAlignSwitchTail? krate opaqueAdts aliasFuel fd Ω Ω_tgt c).map fun c' =>
                (c', some Ω_tgt, rest, ret?)
          | _, _ => some (c, next?, rest, ret?)
      | .Loop body =>
        let evalBody? := scEvalLoopBodySummary? krate opaqueAdts aliasFuel fd spec argCount initRes?
          brkPost contPost loopFuel' body.statements
        match synthesizeLoopInvariant? krate opaqueAdts evalBody? Ω [] 4 64 64 with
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
                match scSynthBlockCertAux? krate opaqueAdts aliasFuel fd spec argCount initRes?
                    loopFuel' (scStmtsFuel body.statements + 1)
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

  def scSynthBlockCertAux? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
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
        match scSynthStmtCert? krate opaqueAdts aliasFuel fd spec argCount initRes?
            (loopFuel' + 1) stmtFuel' Ω s rest brkPost contPost normalTarget? with
        | none => none
        | some (c, none, rem, r?) =>
          if rem.isEmpty then some ([c], none, r?) else none
        | some (c, some Ω_next, rem, r1?) =>
          (scSynthBlockCertAux? krate opaqueAdts aliasFuel fd spec argCount initRes?
              (loopFuel' + 1) stmtFuel' Ω_next rem brkPost contPost normalTarget?).map
            fun (cs, end?, r2?) => (c :: cs, end?, r1?.orElse (fun _ => r2?))
  termination_by (loopFuel, stmtFuel)
  decreasing_by
    all_goals (simp_wf; first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega))
end

def scSynthBlockCert? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
    (Ω : SymState) (ss : List Statement)
    (brkPost contPost : Nat → Option SymState := fun _ => none)
    (normalTarget? : Option SymState := none) (loopDepth : Nat := 8) :
    Option (List SymStmtCert × Option SymState × Option SymState) :=
  scSynthBlockCertAux? krate opaqueAdts aliasFuel fd spec argCount initRes?
    (loopDepth + 1) (scStmtsFuel ss + 1) Ω ss brkPost contPost normalTarget?

/-- Showcase `SymBodyCert` synthesizer gated end-to-end by `checkBorrowChecksCharon?`
    and `tebCheckCharonExtractCompat?`. -/
def scSynthBodyCert? (krate : Crate) (fd : FunDecl)
    (opaqueAdts : List TypeDeclId := []) (aliasFuel : Nat := 64)
    (spec : SymOracleSpec := {}) (loopDepth : Nat := 8) : Option SymBodyCert :=
  match fd.body with
  | none => none
  | some sb =>
    match mkInitSymResult? krate fd aliasFuel with
    | none => none
    | some initRes =>
      match scSynthBlockCert? krate opaqueAdts aliasFuel fd spec sb.argCount (some initRes)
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

theorem scSynthBodyCert?_sound {krate : Crate} {fd : FunDecl}
    {opaqueAdts : List TypeDeclId} {aliasFuel : Nat} {spec : SymOracleSpec} {loopDepth : Nat}
    {cert : SymBodyCert}
    (h : scSynthBodyCert? krate fd opaqueAdts aliasFuel spec loopDepth = some cert) :
    checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel spec cert = true ∧
    tebCheckCharonExtractCompat? krate fd opaqueAdts aliasFuel spec cert = true := by
  dsimp only [scSynthBodyCert?] at h
  cases hsb : fd.body with
  | none => rw [hsb] at h; cases h
  | some sb =>
    rw [hsb] at h; dsimp only at h
    cases hinit : mkInitSymResult? krate fd aliasFuel with
    | none => rw [hinit] at h; cases h
    | some initRes =>
      rw [hinit] at h; dsimp only at h
      cases hsyn : scSynthBlockCert? krate opaqueAdts aliasFuel fd spec sb.argCount (some initRes)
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

/-- Showcase `SymDropGlueCert` synthesizer gated end-to-end by `checkBorrowChecksDropGlue?`
    and `tebCheckDropGlueExtractCompat?`. -/
def scSynthDropGlueCert? (krate : Crate) (fd : FunDecl) (ty : SymTy) (ptrLoan : LLBC.Loan)
    (v_init : SymVal) (Ω₀ : SymState)
    (opaqueAdts : List TypeDeclId := []) (aliasFuel : Nat := 64)
    (spec : SymOracleSpec := {}) (loopDepth : Nat := 8) : Option SymDropGlueCert :=
  match fd.body with
  | none => none
  | some sb =>
    match scSynthBlockCert? krate opaqueAdts aliasFuel fd spec sb.argCount none
        Ω₀ sb.body.statements (fun _ => none) (fun _ => none) none loopDepth with
    | some (certs, none, some preRetState) =>
      let cert : SymDropGlueCert := { stmts := certs, endState := preRetState }
      if checkBorrowChecksDropGlue? krate fd ty ptrLoan v_init Ω₀ opaqueAdts aliasFuel spec cert &&
         tebCheckDropGlueExtractCompat? krate fd ty v_init Ω₀ opaqueAdts aliasFuel spec cert then
        some cert
      else none
    | _ => none

theorem scSynthDropGlueCert?_sound {krate : Crate} {fd : FunDecl} {ty : SymTy} {ptrLoan : LLBC.Loan}
    {v_init : SymVal} {Ω₀ : SymState} {opaqueAdts : List TypeDeclId} {aliasFuel : Nat}
    {spec : SymOracleSpec} {loopDepth : Nat} {cert : SymDropGlueCert}
    (h : scSynthDropGlueCert? krate fd ty ptrLoan v_init Ω₀ opaqueAdts aliasFuel spec loopDepth = some cert) :
    checkBorrowChecksDropGlue? krate fd ty ptrLoan v_init Ω₀ opaqueAdts aliasFuel spec cert = true ∧
    tebCheckDropGlueExtractCompat? krate fd ty v_init Ω₀ opaqueAdts aliasFuel spec cert = true := by
  dsimp only [scSynthDropGlueCert?] at h
  cases hsb : fd.body with
  | none => rw [hsb] at h; cases h
  | some sb =>
    rw [hsb] at h; dsimp only at h
    cases hsyn : scSynthBlockCert? krate opaqueAdts aliasFuel fd spec sb.argCount none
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

end ShowcaseBodySynth

/-! ## Section 3: Marker-Clause-Permissive Mode-1 Intra-Crate Instantiation -/

section Mode1MarkerPermissive

def scEmptyTraitDictTupleAux (Eff : Effect.{0}) (krate : Crate)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type)
    (constVals : Fin numConsts → Int) (layouts : Fin numTypes → RustLayout) :
    (n : Nat) → TraitDictTupleAux Eff krate tyCarriers constVals layouts n
  | 0 => PUnit.unit
  | 1 => .empty
  | n + 2 => ⟨.empty, scEmptyTraitDictTupleAux Eff krate tyCarriers constVals layouts (n + 1)⟩

private theorem sc_map_attach_eq {α β : Type _} (xs : List α) (f : α → β) :
    (xs.attach.map fun ⟨x, _⟩ => f x) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (f x :: ·) ih

private theorem sc_map_attach_snd_eq {α β γ : Type _} (xs : List (α × β)) (f : β → γ) :
    (xs.attach.map fun ⟨⟨a, b⟩, _⟩ => (a, f b)) = xs.map fun (a, b) => (a, f b) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg ((p.1, f p.2) :: ·) ih

private theorem sc_findSome?_assoc_map {α : Type} (xs : List (AssocTypeId × α))
    (f : α → α) (g₁ g₂ : α → Type) (aid : AssocTypeId)
    (h : ∀ p ∈ xs, g₁ (f p.2) = g₂ p.2) :
    ((xs.map fun p => (p.1, f p.2)).attach.findSome? fun p => if p.1.1 == aid then some (g₁ p.1.2) else none) =
    (xs.attach.findSome? fun p => if p.1.1 == aid then some (g₂ p.1.2) else none) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a, x⟩
    rw [List.map_cons, List.attach_cons, List.attach_cons, List.findSome?_cons, List.findSome?_cons,
      List.findSome?_map, List.findSome?_map]
    dsimp only [Function.comp_def]
    by_cases ha : (a == aid) = true
    · simp [ha, h (a, x) (.head _)]
    · have hbf : (a == aid) = false := Bool.eq_false_iff.mpr ha
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q hq => h q (.tail _ hq))

private theorem sc_flatMap_attach_eq {α β : Type _} (xs : List α) (g : α → List β) :
    (xs.attach.flatMap fun x => g x.val) = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (g x ++ ·) ih

private theorem sc_flatMap_attach_snd_eq {α β γ : Type _} (xs : List (α × β)) (g : β → List γ) :
    (xs.attach.flatMap fun x => g x.val.2) = xs.flatMap (fun x => g x.2) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (g p.2 ++ ·) ih

private theorem sc_flatMap_eq_of_mem {α β : Type _} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]

mutual
  private theorem sc_allTraitClauses_substRegion (f : RegionVar → RegionVar) (tr : SymTraitRef) :
      (tr.substRegion f).allTraitClauses = tr.allTraitClauses := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.substRegion, SymTraitRef.allTraitClauses]
    | parentClause b _ | itemClause b _ _ =>
      subst htr
      simpa [SymTraitRef.substRegion, SymTraitRef.allTraitClauses] using sc_allTraitClauses_substRegion f b
    | traitImpl id rs ts cs trs =>
      subst htr; simp only [SymTraitRef.substRegion, SymTraitRef.allTraitClauses]
      rw [sc_flatMap_attach_eq _ SymTy.allTraitClauses,
          sc_flatMap_attach_eq _ SymTraitRef.allTraitClauses,
          sc_flatMap_attach_eq ts SymTy.allTraitClauses,
          sc_flatMap_attach_eq trs SymTraitRef.allTraitClauses,
          sc_map_attach_eq ts (SymTy.substRegion f),
          sc_map_attach_eq trs (SymTraitRef.substRegion f),
          List.flatMap_map, List.flatMap_map]
      exact congr (congrArg (· ++ ·) (sc_flatMap_eq_of_mem fun t ht => by
          have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
            SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
          exact scSymTy_allTraitClauses_substRegion f t))
        (sc_flatMap_eq_of_mem fun r hr => by
          have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
            SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
          exact sc_allTraitClauses_substRegion f r)
    | builtinOrAuto tid assocTys =>
      subst htr; simp only [SymTraitRef.substRegion, SymTraitRef.allTraitClauses]
      rw [sc_flatMap_attach_snd_eq _ SymTy.allTraitClauses,
          sc_flatMap_attach_snd_eq assocTys SymTy.allTraitClauses,
          sc_map_attach_snd_eq assocTys (SymTy.substRegion f),
          List.flatMap_map]
      exact sc_flatMap_eq_of_mem fun ⟨aid, t⟩ ht => by
        have h1 : sizeOf t < sizeOf (aid, t) := by simp_wf; omega
        have h2 := list_mem_sizeOf_lt ht
        have : sizeOf t < 1 + tid + sizeOf assocTys := by omega
        exact scSymTy_allTraitClauses_substRegion f t
  termination_by sizeOf tr

  private theorem scSymTy_allTraitClauses_substRegion (f : RegionVar → RegionVar) (t : SymTy) :
      (t.substRegion f).allTraitClauses = t.allTraitClauses := by
    cases ht : t with
    | scalar _ | typeVar _ | never | fnDef _ _ => simp [SymTy.substRegion, SymTy.allTraitClauses]
    | tuple elems =>
      subst ht; simp only [SymTy.substRegion, SymTy.allTraitClauses]
      rw [sc_flatMap_attach_eq _ SymTy.allTraitClauses,
          sc_flatMap_attach_eq elems SymTy.allTraitClauses,
          sc_map_attach_eq elems (SymTy.substRegion f), List.flatMap_map]
      exact sc_flatMap_eq_of_mem fun e he => by
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        exact scSymTy_allTraitClauses_substRegion f e
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ | ref _ e _ =>
      subst ht; simpa [SymTy.substRegion, SymTy.allTraitClauses] using scSymTy_allTraitClauses_substRegion f e
    | fnPtr inputs output =>
      subst ht; simp only [SymTy.substRegion, SymTy.allTraitClauses]
      rw [sc_flatMap_attach_eq _ SymTy.allTraitClauses,
          sc_flatMap_attach_eq inputs SymTy.allTraitClauses,
          sc_map_attach_eq inputs (SymTy.substRegion f), List.flatMap_map]
      congr 1
      · exact sc_flatMap_eq_of_mem fun e he => by
          have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
          exact scSymTy_allTraitClauses_substRegion f e
      · exact scSymTy_allTraitClauses_substRegion f output
    | adt id rs ts cs trs =>
      subst ht; simp only [SymTy.substRegion, SymTy.allTraitClauses]
      rw [sc_flatMap_attach_eq _ SymTy.allTraitClauses,
          sc_flatMap_attach_eq _ SymTraitRef.allTraitClauses,
          sc_flatMap_attach_eq ts SymTy.allTraitClauses,
          sc_flatMap_attach_eq trs SymTraitRef.allTraitClauses,
          sc_map_attach_eq ts (SymTy.substRegion f),
          sc_map_attach_eq trs (SymTraitRef.substRegion f),
          List.flatMap_map, List.flatMap_map]
      congr 1
      · exact sc_flatMap_eq_of_mem fun e he => by
          have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
          exact scSymTy_allTraitClauses_substRegion f e
      · exact sc_flatMap_eq_of_mem fun r hr => by
          have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
          exact sc_allTraitClauses_substRegion f r
    | traitType tr _ =>
      subst ht; simpa [SymTy.substRegion, SymTy.allTraitClauses] using sc_allTraitClauses_substRegion f tr
  termination_by sizeOf t
end

private theorem sc_resolveTraitDict?_eq_none_of_noClauses {Eff : Effect.{0}} {krate : Crate}
    {nt nc : Nat} {tyC : Fin nt → Type} {cV : Fin nc → Int} {lay : Fin nt → RustLayout}
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) :
    ∀ tr : SymTraitRef, tr.allTraitClauses = [] → resolveTraitDict? cd? tr = none
  | .clause _, h => by simp [SymTraitRef.allTraitClauses] at h
  | .selfId, _ => rfl
  | .traitImpl _ _ _ _ _, _ | .builtinOrAuto _ _, _ => by simp [resolveTraitDict?]
  | .parentClause b _, h | .itemClause b _ _, h => by
    simp only [SymTraitRef.allTraitClauses] at h
    simp [resolveTraitDict?, sc_resolveTraitDict?_eq_none_of_noClauses cd? b h]

private theorem sc_resolveTraitDict?_substGenerics_eq_none {Eff : Effect.{0}} {krate : Crate}
    {nt nc : Nat} {tyC : Fin nt → Type} {cV : Fin nc → Int} {lay : Fin nt → RustLayout}
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay))
    (regArgs : List RegionVar) (tyArgs : List SymTy) :
    ∀ tr : SymTraitRef, tr.allTraitClauses = [] →
      resolveTraitDict? cd? (tr.substGenerics regArgs tyArgs []) = none
  | .clause _, h => by simp [SymTraitRef.allTraitClauses] at h
  | .selfId, _ => by simp [SymTraitRef.substGenerics, resolveTraitDict?]
  | .traitImpl _ _ _ _ _, _ | .builtinOrAuto _ _, _ => by
    simp [SymTraitRef.substGenerics, resolveTraitDict?]
  | .parentClause b _, h | .itemClause b _ _, h => by
    simp only [SymTraitRef.allTraitClauses] at h
    simp only [SymTraitRef.substGenerics, resolveTraitDict?]
    rw [sc_resolveTraitDict?_substGenerics_eq_none cd? regArgs tyArgs b h]; rfl

private theorem sc_evalHiCarrierCore_tuple {Eff : Effect.{0}}
    (krate : Crate) {nt nc : Nat} (tyC : Fin nt → Type) (cV : Fin nc → Int) (lay : Fin nt → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) (adtMap : AdtCarrierMap) (fuel : Nat) (elems : List SymTy) :
    evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.tuple elems) =
      rightProdType (elems.map (evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel)) := by
  rw [show evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.tuple elems) =
      rightProdType (elems.attach.map fun ⟨e, _⟩ => evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel e)
    from by rw [evalHiCarrierCore.eq_def], sc_map_attach_eq]

private theorem sc_evalHiCarrierCore_fnPtr {Eff : Effect.{0}}
    (krate : Crate) {nt nc : Nat} (tyC : Fin nt → Type) (cV : Fin nc → Int) (lay : Fin nt → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) (adtMap : AdtCarrierMap) (fuel : Nat) (inputs : List SymTy) (output : SymTy) :
    evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.fnPtr inputs output) =
      (rightProdType (inputs.map (evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel)) →
        evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel output) := by
  rw [show evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.fnPtr inputs output) =
      (rightProdType (inputs.attach.map fun ⟨e, _⟩ => evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel e) →
        evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel output)
    from by rw [evalHiCarrierCore.eq_def], sc_map_attach_eq]

private theorem sc_evalHiCarrierCore_adt_congr {Eff : Effect.{0}}
    (krate : Crate) {nt₁ nc₁ nt₂ nc₂ : Nat}
    (tyC₁ : Fin nt₁ → Type) (cV₁ : Fin nc₁ → Int) (lay₁ : Fin nt₁ → RustLayout) (cd₁? : TraitClauseId → Option (TraitClauseDict Eff krate tyC₁ cV₁ lay₁))
    (tyC₂ : Fin nt₂ → Type) (cV₂ : Fin nc₂ → Int) (lay₂ : Fin nt₂ → RustLayout) (cd₂? : TraitClauseId → Option (TraitClauseDict Eff krate tyC₂ cV₂ lay₂))
    (adtMap : AdtCarrierMap) (fuel : Nat) (id : TypeDeclId) (rs₁ rs₂ : List RegionVar) (ts₁ ts₂ : List SymTy) (cs : List Int) (trs₁ trs₂ : List SymTraitRef)
    (h : ts₁.map (evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel) = ts₂.map (evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel)) :
    evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel (.adt id rs₁ ts₁ cs trs₁) =
      evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel (.adt id rs₂ ts₂ cs trs₂) := by
  let evalAdt := fun (argCarriers : List Type) =>
    match adtMap id argCarriers cs with
    | some T => T
    | none => match (krate.typeDecls[id]?).join with
      | some td => if isVecTypeDecl krate td then List (argCarriers.headD Unit) else if isArcTypeDecl krate td then argCarriers.headD Unit
        else if isCellTypeDecl krate td then CellId else if isSpinMutexTypeDecl krate td then MutexId else Unit
      | none => Unit
  have h1 : evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel (.adt id rs₁ ts₁ cs trs₁) =
      evalAdt (ts₁.map (evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel)) := by
    rw [show evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel (.adt id rs₁ ts₁ cs trs₁) =
        evalAdt (ts₁.attach.map fun ⟨e, _⟩ => evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel e)
      from by rw [evalHiCarrierCore.eq_def]; rfl, sc_map_attach_eq]
  have h2 : evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel (.adt id rs₂ ts₂ cs trs₂) =
      evalAdt (ts₂.map (evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel)) := by
    rw [show evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel (.adt id rs₂ ts₂ cs trs₂) =
        evalAdt (ts₂.attach.map fun ⟨e, _⟩ => evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel e)
      from by rw [evalHiCarrierCore.eq_def]; rfl, sc_map_attach_eq]
  rw [h1, h2, h]

private theorem sc_evalHiCarrierCore_builtinOrAuto {Eff : Effect.{0}}
    (krate : Crate) {nt nc : Nat} (tyC : Fin nt → Type) (cV : Fin nc → Int) (lay : Fin nt → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) (adtMap : AdtCarrierMap) (fuel : Nat) (tid : TraitDeclId)
    (assocTys : List (AssocTypeId × SymTy)) (aid : AssocTypeId) :
    evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.traitType (.builtinOrAuto tid assocTys) aid) =
      (assocTys.attach.findSome? fun p => if p.1.1 == aid then some (evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel p.1.2) else none).getD Unit := by
  rw [evalHiCarrierCore.eq_def]

private theorem sc_evalHiCarrierCore_substGenerics_noClauses {Eff : _root_.ITree.Effect.{0}}
    (krate : Crate) {nt_p nc_p nt_c nc_c : Nat}
    (tyCarriers_p : Fin nt_p → Type) (constVals_p : Fin nc_p → Int) (layouts_p : Fin nt_p → RustLayout)
    (clauseDict_p? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers_p constVals_p layouts_p))
    (tyCarriers_c : Fin nt_c → Type) (constVals_c : Fin nc_c → Int) (layouts_c : Fin nt_c → RustLayout)
    (clauseDict_c? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers_c constVals_c layouts_c))
    (adtMap : AdtCarrierMap) (fuel : Nat) (regArgs : List RegionVar) (tyArgs : List SymTy)
    (hty : ∀ (vid : Nat) (h : vid < nt_p), ∃ u, tyArgs[vid]? = some u ∧
      evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel u = tyCarriers_p ⟨vid, h⟩)
    (t : SymTy) (hno : Gen.instSigGTyHasNoTraitImpl t = true)
    (hclauses : t.allTraitClauses = []) (htv : ∀ vid ∈ t.allTypeVars, vid < nt_p) :
    evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel
        (t.substGenerics regArgs tyArgs []) =
      evalHiCarrierCore Eff krate tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel t := by
  cases ht : t with
  | scalar s =>
    simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    cases s with | Integer i => cases i <;> rfl | Bool => rfl | Char => rfl | Float _ => rfl
  | rawPtr _ _ | fnDef _ _ | never =>
    simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
  | typeVar vid =>
    rw [ht] at htv
    have hlt := htv vid (by simp [SymTy.allTypeVars]); obtain ⟨u, hget, hu⟩ := hty vid hlt
    rw [SymTy.substGenerics, hget]; dsimp only [Option.getD]; rw [hu]; symm; rw [evalHiCarrierCore.eq_def]; simp [hlt]
  | array e _ =>
    rw [ht] at hno hclauses htv; simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact congrArg List (sc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e
      (by simpa [Gen.instSigGTyHasNoTraitImpl] using hno)
      (by simpa [SymTy.allTraitClauses] using hclauses) (by simpa [SymTy.allTypeVars] using htv))
  | slice e =>
    rw [ht] at hno hclauses htv; simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact congrArg List (sc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e
      (by simpa [Gen.instSigGTyHasNoTraitImpl] using hno)
      (by simpa [SymTy.allTraitClauses] using hclauses) (by simpa [SymTy.allTypeVars] using htv))
  | box e | ref _ e _ | pattern e _ =>
    rw [ht] at hno hclauses htv; simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact sc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e
      (by simpa [Gen.instSigGTyHasNoTraitImpl] using hno)
      (by simpa [SymTy.allTraitClauses] using hclauses) (by simpa [SymTy.allTypeVars] using htv)
  | tuple elems =>
    rw [ht] at hno hclauses htv
    simp only [Gen.instSigGTyHasNoTraitImpl] at hno
    have hno' : ∀ e ∈ elems, Gen.instSigGTyHasNoTraitImpl e = true := by
      simpa [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] using hno
    have hcl' : ∀ e ∈ elems, e.allTraitClauses = [] := by
      simpa [SymTy.allTraitClauses, sc_flatMap_attach_eq, List.flatMap_eq_nil_iff] using hclauses
    rw [SymTy.substGenerics, sc_map_attach_eq elems (SymTy.substGenerics regArgs tyArgs []),
      sc_evalHiCarrierCore_tuple, sc_evalHiCarrierCore_tuple, List.map_map]
    congr 1; refine List.map_congr_left fun e he => ?_; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    exact sc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e (hno' e he) (hcl' e he)
      (fun v hv => htv v (by simp only [SymTy.allTypeVars, sc_flatMap_attach_eq, List.mem_flatMap]; exact ⟨e, he, hv⟩))
  | fnPtr inputs output =>
    rw [ht] at hno hclauses htv
    simp only [Gen.instSigGTyHasNoTraitImpl, Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at hno
    simp only [SymTy.allTraitClauses, sc_flatMap_attach_eq, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hclauses
    rw [SymTy.substGenerics, sc_map_attach_eq inputs (SymTy.substGenerics regArgs tyArgs []),
      sc_evalHiCarrierCore_fnPtr, sc_evalHiCarrierCore_fnPtr, List.map_map]
    have hin : List.map (evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel ∘
        SymTy.substGenerics regArgs tyArgs []) inputs =
        List.map (evalHiCarrierCore Eff krate tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel) inputs :=
      List.map_congr_left fun e he => by
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        exact sc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
          tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e (hno.1 e he) (hclauses.1 e he)
          (fun v hv => htv v (by simp only [SymTy.allTypeVars, sc_flatMap_attach_eq, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨e, he, hv⟩))
    have hout := sc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty output hno.2 hclauses.2
      (fun v hv => htv v (by simp only [SymTy.allTypeVars, sc_flatMap_attach_eq, List.mem_append]; exact Or.inr hv))
    rw [hin, hout]
  | adt id rs ts cs trs =>
    rw [ht] at hno hclauses htv
    simp only [Gen.instSigGTyHasNoTraitImpl, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at hno
    simp only [SymTy.allTraitClauses, sc_flatMap_attach_eq, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hclauses
    rw [SymTy.substGenerics, sc_map_attach_eq ts (SymTy.substGenerics regArgs tyArgs [])]
    refine sc_evalHiCarrierCore_adt_congr krate tyCarriers_c constVals_c layouts_c clauseDict_c?
      tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel id _ rs _ ts cs _ trs ?_
    rw [List.map_map]; exact List.map_congr_left fun e he => by
      have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      exact sc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
        tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e (hno e he) (hclauses.1 e he)
        (fun v hv => htv v (by simp only [SymTy.allTypeVars, sc_flatMap_attach_eq, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨e, he, hv⟩))
  | traitType tr aid =>
    rw [ht] at hno hclauses htv
    simp only [Gen.instSigGTyHasNoTraitImpl] at hno
    simp only [SymTy.allTraitClauses] at hclauses
    cases htr_c : tr with
    | traitImpl _ _ _ _ _ => rw [htr_c] at hno; simp [Gen.instSigGTraitHasNoTraitImpl] at hno
    | selfId => simp [SymTy.substGenerics, SymTraitRef.substGenerics]; rw [evalHiCarrierCore.eq_def]; symm; rw [evalHiCarrierCore.eq_def]
    | clause _ => rw [htr_c] at hclauses; simp [SymTraitRef.allTraitClauses] at hclauses
    | parentClause b_tr _ | itemClause b_tr _ _ =>
      subst htr_c
      simp only [SymTraitRef.allTraitClauses] at hclauses
      have hL := sc_resolveTraitDict?_substGenerics_eq_none clauseDict_c? regArgs tyArgs b_tr hclauses
      have hR := sc_resolveTraitDict?_eq_none_of_noClauses clauseDict_p? b_tr hclauses
      rw [SymTy.substGenerics, SymTraitRef.substGenerics]
      conv => lhs; rw [evalHiCarrierCore.eq_def]
      conv => rhs; rw [evalHiCarrierCore.eq_def]
      simp only [resolveTraitDict?, hL, hR]; rfl
    | builtinOrAuto tid assocTys =>
      rw [htr_c] at hno hclauses htv
      simp only [Gen.instSigGTraitHasNoTraitImpl, List.all_eq_true] at hno
      simp only [SymTraitRef.allTraitClauses, sc_flatMap_attach_snd_eq, List.flatMap_eq_nil_iff] at hclauses
      rw [SymTy.substGenerics, SymTraitRef.substGenerics, sc_map_attach_snd_eq assocTys (SymTy.substGenerics regArgs tyArgs []),
        sc_evalHiCarrierCore_builtinOrAuto, sc_evalHiCarrierCore_builtinOrAuto]
      exact congrArg (Option.getD · Unit) (sc_findSome?_assoc_map assocTys (SymTy.substGenerics regArgs tyArgs [])
        (evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel)
        (evalHiCarrierCore Eff krate tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel) aid
        fun ⟨aid₀, t₀⟩ ht₀ => by
          have : sizeOf t₀ < sizeOf (SymTy.traitType (SymTraitRef.builtinOrAuto tid assocTys) aid) :=
            Nat.lt_of_lt_of_le (SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht₀) (by simp only [SymTy.traitType.sizeOf_spec]; omega)
          exact sc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
            tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty t₀
            (hno ⟨(aid₀, t₀), ht₀⟩ (List.mem_attach _ _)) (hclauses (aid₀, t₀) ht₀)
            (fun v hv => htv v (by simp only [SymTy.allTypeVars, SymTraitRef.allTypeVars, List.mem_flatMap]; exact ⟨⟨(aid₀, t₀), ht₀⟩, List.mem_attach _ _, hv⟩)))
termination_by sizeOf t

theorem sc_evalHiCarrier_substSymTy_noClauses {Eff : _root_.ITree.Effect.{0}}
    (krate : Crate) (fd_poly fd_inst : FunDecl) (gs : Gen.GenSubst)
    (hnt_le : fd_poly.generics.numTypes ≤ gs.numTypes)
    (tyCarriers_c : Fin fd_inst.generics.numTypes → Type) (constVals_c : Fin fd_inst.generics.numConsts → Int)
    (layouts_c : Fin fd_inst.generics.numTypes → RustLayout) (dicts_c : TraitDictTuple Eff krate fd_inst tyCarriers_c constVals_c layouts_c)
    (constVals_p : Fin fd_poly.generics.numConsts → Int) (layouts_p : Fin fd_poly.generics.numTypes → RustLayout)
    (adtMap : AdtCarrierMap)
    (dicts_p : TraitDictTuple Eff krate fd_poly
      (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap 64) constVals_p layouts_p)
    (τ : SymTy) (hno : Gen.instSigGTyHasNoTraitImpl τ = true)
    (hclauses : τ.allTraitClauses = []) (htv : ∀ vid ∈ τ.allTypeVars, vid < fd_poly.generics.numTypes) :
    evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.substSymTy 0 τ) adtMap 64 =
      evalHiCarrier krate fd_poly
        (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap 64)
        constVals_p (layouts := layouts_p) dicts_p τ adtMap 64 := by
  dsimp only [evalHiCarrier, Gen.GenSubst.substSymTy, Gen.GenSubst.trArgs, List.range_zero, List.map_nil]
  have h1 := sc_evalHiCarrierCore_substGenerics_noClauses krate
    (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap 64)
    constVals_p layouts_p (TraitDictTupleAux.get? fd_poly.generics.numTraitClauses dicts_p)
    tyCarriers_c constVals_c layouts_c (TraitDictTupleAux.get? fd_inst.generics.numTraitClauses dicts_c)
    adtMap 64 gs.regArgs gs.tyArgs
    (fun vid h => ⟨gs.tySubst vid, by simp [gs.getElem?_tyArgs, Nat.lt_of_lt_of_le h hnt_le], rfl⟩)
    (τ.substRegion gs.substBodyRegion) (Gen.instSigGTyHasNoTraitImpl_substRegion gs.substBodyRegion τ hno)
    (by rw [scSymTy_allTraitClauses_substRegion]; exact hclauses)
    (by simpa [Gen.SymTy.allTypeVars_substRegion] using htv)
  have h2 := Gen.evalHiCarrierCore_substRegion krate
    (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap 64)
    constVals_p layouts_p (TraitDictTupleAux.get? fd_poly.generics.numTraitClauses dicts_p) adtMap 64 gs.substBodyRegion τ hno
  exact h1.trans h2

private theorem scSlotListMatchesSubst_map_carrier_eq
    {Eff : Effect.{0}} {krate : Crate} {fd_caller fd_callee : FunDecl} {adtMap : AdtCarrierMap}
    (ctx : PolyTyCtx Eff krate fd_caller) (gs : Gen.GenSubst)
    (hnt_le : fd_callee.generics.numTypes ≤ gs.numTypes) (hgs_nt : gs.numTypes = fd_callee.generics.numTypes)
    (hadt : ctx.adtMap = adtMap)
    (cv_p : Fin fd_callee.generics.numConsts → Int) (lay_p : Fin fd_callee.generics.numTypes → RustLayout)
    (dicts_p : TraitDictTuple Eff krate fd_callee
      (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
      cv_p lay_p) :
    ∀ (ts_call ts_callee : List SymTy),
      cccSlotListMatchesSubst gs ts_call ts_callee = true →
      ts_call.map ctx.carrier =
        ts_callee.map (evalHiCarrier krate fd_callee
          (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
          cv_p (layouts := lay_p) dicts_p · adtMap 64)
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by simp [cccSlotListMatchesSubst] at h
  | t_c :: cs, t_p :: ps, h => by
    simp only [cccSlotListMatchesSubst, List.length_cons, Nat.succ.injEq, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    rcases h with ⟨hlen, ⟨⟨⟨hno, hcl⟩, htv⟩, hEq⟩, htl⟩
    have ih := scSlotListMatchesSubst_map_carrier_eq ctx gs hnt_le hgs_nt hadt cv_p lay_p dicts_p cs ps (by
      simp only [cccSlotListMatchesSubst, hlen, Bool.and_eq_true, List.all_eq_true,
        List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq]
      exact ⟨trivial, fun ⟨a, b⟩ hab => htl (a, b) hab⟩)
    have hc₁ : ctx.carrier t_c =
        evalHiCarrier krate fd_callee
          (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
          cv_p (layouts := lay_p) dicts_p t_p adtMap 64 := by
      have ha : ctx.carrier t_c = ctx.carrier (gs.substSymTy 0 t_p) :=
        ctx.carrier_eq_of_eraseSlotTy_eq hEq
      have hb : ctx.carrier (gs.substSymTy 0 t_p) =
          evalHiCarrier krate fd_callee
            (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
            cv_p (layouts := lay_p) dicts_p t_p adtMap 64 := by
        dsimp only [PolyTyCtx.carrier]
        rw [hadt]
        exact sc_evalHiCarrier_substSymTy_noClauses krate fd_callee fd_caller gs hnt_le
          ctx.tyCarriers ctx.constVals ctx.layouts ctx.dicts cv_p lay_p adtMap dicts_p
          t_p hno hcl (fun vid hv => hgs_nt ▸ htv vid hv)
      exact ha.trans hb
    simp only [List.map_cons, hc₁, ih]

private theorem scMode1BackSlotsMatch_eq
    {Eff : Effect.{0}} {krate : Crate} {fd_caller fd_callee : FunDecl} {adtMap : AdtCarrierMap}
    (ctx : PolyTyCtx Eff krate fd_caller) (gs : Gen.GenSubst)
    (hnt_le : fd_callee.generics.numTypes ≤ gs.numTypes) (hgs_nt : gs.numTypes = fd_callee.generics.numTypes)
    (hadt : ctx.adtMap = adtMap)
    (cv_p : Fin fd_callee.generics.numConsts → Int) (lay_p : Fin fd_callee.generics.numTypes → RustLayout)
    (dicts_p : TraitDictTuple Eff krate fd_callee
      (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
      cv_p lay_p)
    {info_callee info_call : InferredSigSlots}
    (hm : cccMode1BackSlotsMatch gs info_callee info_call = true) :
    info_call.sig.hasNonStaticMutSignature = info_callee.sig.hasNonStaticMutSignature ∧
    BackClosureTuple Eff krate fd_callee
        (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
        cv_p dicts_p info_callee adtMap =
      BackClosureTuple Eff krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts info_call ctx.adtMap := by
  simp only [cccMode1BackSlotsMatch, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm
  rcases hm with ⟨⟨hmut, hord⟩, hregs⟩
  refine ⟨hmut, ?_⟩
  dsimp only [BackClosureTuple]
  rw [hord, List.map_map]
  refine congrArg rightProdType (List.map_congr_left fun ρ hρ => ?_)
  dsimp only [Function.comp_def]
  have hreg := hregs ρ hρ
  rcases hreg with ⟨⟨⟨hni, hpipe⟩, hmin⟩, hmout⟩
  have hMainIn := scSlotListMatchesSubst_map_carrier_eq ctx gs hnt_le hgs_nt hadt cv_p lay_p dicts_p
    (mainInSlotTysAt info_call (gs.mapRegionSingle ρ)) (mainInSlotTysAt info_callee ρ) hmin
  have hMainOut := scSlotListMatchesSubst_map_carrier_eq ctx gs hnt_le hgs_nt hadt cv_p lay_p dicts_p
    (mainOutSlotTysAt info_call (gs.mapRegionSingle ρ)) (mainOutSlotTysAt info_callee ρ) hmout
  have hMain : BackSlotClosure Eff krate fd_callee
        (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
        cv_p dicts_p (mainInSlotTysAt info_callee ρ) (mainOutSlotTysAt info_callee ρ) adtMap =
      BackSlotClosure Eff krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts
        (mainInSlotTysAt info_call (gs.mapRegionSingle ρ)) (mainOutSlotTysAt info_call (gs.mapRegionSingle ρ)) ctx.adtMap := by
    dsimp only [BackSlotClosure]
    unfold PolyTyCtx.carrier at hMainIn hMainOut
    rw [hadt] at hMainIn hMainOut ⊢
    rw [← hMainIn, ← hMainOut]
  dsimp only [BackRegionClosure]
  cases hni_c : info_callee.sig.nestedInnerRegions.contains ρ
  · have hni_call : info_call.sig.nestedInnerRegions.contains (gs.mapRegionSingle ρ) = false := hni.trans hni_c
    simp only [hni_call, Bool.false_eq_true, ↓reduceIte, hMain]
  · have hni_call : info_call.sig.nestedInnerRegions.contains (gs.mapRegionSingle ρ) = true := hni.trans hni_c
    simp only [hni_c, ↓reduceIte, Bool.and_eq_true] at hpipe
    have hPipeIn := scSlotListMatchesSubst_map_carrier_eq ctx gs hnt_le hgs_nt hadt cv_p lay_p dicts_p
      (pipeInSlotTysAt info_call (gs.mapRegionSingle ρ)) (pipeInSlotTysAt info_callee ρ) hpipe.1
    have hPipeOut := scSlotListMatchesSubst_map_carrier_eq ctx gs hnt_le hgs_nt hadt cv_p lay_p dicts_p
      (pipeOutSlotTysAt info_call (gs.mapRegionSingle ρ)) (pipeOutSlotTysAt info_callee ρ) hpipe.2
    have hPipe : BackSlotClosure Eff krate fd_callee
          (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
          cv_p dicts_p (pipeInSlotTysAt info_callee ρ) (pipeOutSlotTysAt info_callee ρ) adtMap =
        BackSlotClosure Eff krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts
          (pipeInSlotTysAt info_call (gs.mapRegionSingle ρ)) (pipeOutSlotTysAt info_call (gs.mapRegionSingle ρ)) ctx.adtMap := by
      dsimp only [BackSlotClosure]
      unfold PolyTyCtx.carrier at hPipeIn hPipeOut
      rw [hadt] at hPipeIn hPipeOut ⊢
      rw [← hPipeIn, ← hPipeOut]
    simp only [hni_call, ↓reduceIte, hPipe, hMain]

private def scListNodupB {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && scListNodupB xs

private theorem scListNodupB_sound {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, scListNodupB xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [scListNodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, scListNodupB_sound h.2⟩
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at h; cases h.1

/-- Marker-clause-permissive Mode-1 intra-crate call instantiator: permits arbitrary marker
    trait clauses (`Sized`, `NoopDestruct`) on `fd_callee` as long as `sig_callee` itself
    references zero trait-clause associated types (`allTraitClauses = []`). -/
def scInstMode1Callee? (krate : Crate) (aliasFuel : Nat) (fd_caller : FunDecl)
    (opaqueFuns availFids : List FunDeclId) (fnOp : FnOperand) :
    Option InstIntraCalleeResult :=
  match fnOp with
  | .Regular fp =>
    match fp.kind with
    | .Fun fid =>
      if Bool.or (opaqueFuns.contains fid) (!availFids.contains fid) then none
      else match cccLookupFunDecl? krate fid with
      | none => none
      | some fd_callee =>
        if (fd_callee.generics.numConsts == 0) &&
           fp.generics.constGenerics.isEmpty &&
           (fp.generics.traitRefs.length == fd_callee.generics.numTraitClauses) &&
           (fp.generics.regions.length == fd_callee.generics.numRegions) &&
           (fp.generics.types.length == fd_callee.generics.numTypes) then
          match SymFunSig.ofFunDecl? krate aliasFuel fd_callee,
                SymTy.ofLLBCTyList? krate aliasFuel fp.generics.types with
          | some sig_callee, some rawTyArgs =>
            let info_callee := inferSigSlots sig_callee
            let tyArgs := rawTyArgs.map (SymTy.substRegion RegionVar.normalizeSig)
            let gs := cccMkMode1GenSubst fd_callee fp tyArgs
            let callerOutlives :=
              ((SymFunSig.ofFunDecl? krate aliasFuel fd_caller).map (·.outlives)).getD []
            let sig_call := Gen.substGSymFunSig sig_callee gs 0 callerOutlives
            let info_call := inferSigSlots sig_call
            let regsOk := scListNodupB sig_callee.regions &&
              sig_callee.regions.all (fun r => r != .erased && gs.mapRegionSingle r != .erased) &&
              sig_callee.regions.all (fun r₁ => sig_callee.regions.all fun r₂ =>
                Bool.or (!(gs.mapRegionSingle r₁ == gs.mapRegionSingle r₂)) (r₁ == r₂))
            let scopeOk :=
              sig_callee.inputs.all (fun t => t.allRegions.all fun r => Bool.or (r == .erased) (sig_callee.regions.contains r)) &&
              sig_callee.output.allRegions.all (fun r => Bool.or (r == .erased) (sig_callee.regions.contains r)) &&
              scListNodupB sig_callee.outlives &&
              sig_callee.outlives.all (fun p => p.1 != p.2 && sig_callee.regions.contains p.1 && sig_callee.regions.contains p.2)
            let mode1Ok :=
              tyArgs.all (fun t => t.hasNoRegions && !t.hasBorrows) &&
              sig_callee.inputs.all (fun t => Gen.instSigGTyHasNoTraitImpl t && t.allTraitClauses.isEmpty && t.allTypeVars.all (· < fd_callee.generics.numTypes)) &&
              Gen.instSigGTyHasNoTraitImpl sig_callee.output && sig_callee.output.allTraitClauses.isEmpty &&
              sig_callee.output.allTypeVars.all (· < fd_callee.generics.numTypes)
            if info_callee.isDag && info_call.isDag && regsOk && scopeOk && mode1Ok &&
               cccMode1BackSlotsMatch gs info_callee info_call then
              some { fid, fd_callee, gs, sig_callee, info_callee, sig_call, info_call }
            else none
          | _, _ => none
        else none
    | _ => none
  | _ => none

private theorem scInstMode1Callee?_props {krate : Crate} {aliasFuel : Nat} {fd_caller : FunDecl}
    {opaqueFuns availFids : List FunDeclId} {fnOp : FnOperand} {res : InstIntraCalleeResult}
    (h : scInstMode1Callee? krate aliasFuel fd_caller opaqueFuns availFids fnOp = some res) :
    (∃ fp, fnOp = .Regular fp ∧ fp.kind = .Fun res.fid) ∧
    opaqueFuns.contains res.fid = false ∧
    res.fid ∈ availFids ∧
    cccLookupFunDecl? krate res.fid = some res.fd_callee ∧
    res.fd_callee.generics.numConsts = 0 ∧
    res.gs.numTypes = res.fd_callee.generics.numTypes ∧
    SymFunSig.ofFunDecl? krate aliasFuel res.fd_callee = some res.sig_callee ∧
    res.info_callee = inferSigSlots res.sig_callee ∧
    res.info_call = inferSigSlots res.sig_call ∧
    res.info_call.isDag = true ∧
    res.sig_call.inputs = res.sig_callee.inputs.map (res.gs.substSymTy 0) ∧
    res.sig_call.output = res.gs.substSymTy 0 res.sig_callee.output ∧
    (∀ t ∈ res.sig_callee.inputs,
      Gen.instSigGTyHasNoTraitImpl t = true ∧ t.allTraitClauses = [] ∧
      ∀ vid ∈ t.allTypeVars, vid < res.fd_callee.generics.numTypes) ∧
    (Gen.instSigGTyHasNoTraitImpl res.sig_callee.output = true ∧ res.sig_callee.output.allTraitClauses = [] ∧
      ∀ vid ∈ res.sig_callee.output.allTypeVars, vid < res.fd_callee.generics.numTypes) ∧
    cccMode1BackSlotsMatch res.gs res.info_callee res.info_call = true := by
  dsimp only [scInstMode1Callee?] at h
  cases fnOp with
  | Move _ | Const _ => cases h
  | Regular fp =>
    dsimp only at h
    cases hkind : fp.kind with
    | Trait _ _ | Builtin _ => rw [hkind] at h; cases h
    | Fun fid =>
      rw [hkind] at h; dsimp only at h
      split at h
      · cases h
      · rename_i hguard'
        have hguard : opaqueFuns.contains fid = false ∧ availFids.contains fid = true := by
          cases h1 : opaqueFuns.contains fid <;> cases h2 : availFids.contains fid <;> simp_all [Bool.or]
        cases hfd : cccLookupFunDecl? krate fid with
        | none => rw [hfd] at h; cases h
        | some fd_callee =>
          rw [hfd] at h; dsimp only at h
          split at h
          · rename_i harity
            simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at harity
            cases hsig : SymFunSig.ofFunDecl? krate aliasFuel fd_callee with
            | none => rw [hsig] at h; cases h
            | some sig_callee =>
              cases hty : SymTy.ofLLBCTyList? krate aliasFuel fp.generics.types with
              | none => rw [hsig, hty] at h; cases h
              | some rawTyArgs =>
                rw [hsig, hty] at h; dsimp only at h
                split at h
                · rename_i hcond
                  simp only [Option.some.injEq] at h; subst h
                  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bne_iff_ne,
                    Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨_, hdag⟩, hregs⟩, hscope⟩, hm1⟩, hback⟩
                  let gs := cccMkMode1GenSubst fd_callee fp (rawTyArgs.map (SymTy.substRegion RegionVar.normalizeSig))
                  have hreg_nd : sig_callee.regions.Nodup := scListNodupB_sound hregs.1.1
                  have hreg_ne : ∀ r ∈ sig_callee.regions,
                      r ≠ .erased ∧ gs.mapRegionSingle r ≠ .erased := fun r hr => hregs.1.2 r hr
                  have hreg_inj : ∀ r₁ ∈ sig_callee.regions, ∀ r₂ ∈ sig_callee.regions,
                      gs.mapRegionSingle r₁ = gs.mapRegionSingle r₂ → r₁ = r₂ := fun r₁ h1 r₂ h2 heq => by
                    rcases hregs.2 r₁ h1 r₂ h2 with hne | hEq
                    · rw [heq, beq_self_eq_true] at hne; cases hne
                    · exact hEq
                  have hin_sc : ∀ t ∈ sig_callee.inputs, ∀ r ∈ t.allRegions, r ≠ .erased → r ∈ sig_callee.regions :=
                    fun t ht r hr hne => by
                      rcases hscope.1.1.1 t ht r hr with rfl | hmem
                      · exact absurd rfl hne
                      · exact List.contains_iff_mem.mp hmem
                  have hout_sc : ∀ r ∈ sig_callee.output.allRegions, r ≠ .erased → r ∈ sig_callee.regions :=
                    fun r hr hne => by
                      rcases hscope.1.1.2 r hr with rfl | hmem
                      · exact absurd rfl hne
                      · exact List.contains_iff_mem.mp hmem
                  have hty_noReg : ∀ vid < fd_callee.generics.numTypes,
                      (gs.tySubst vid).hasNoRegions = true := by
                    intro vid hvid
                    dsimp only [gs, cccMkMode1GenSubst]
                    have hlen : (rawTyArgs.map (SymTy.substRegion RegionVar.normalizeSig)).length = fd_callee.generics.numTypes := by
                      rw [List.length_map]
                      have hsz : ∀ (ts : List Ty) (ys : List SymTy),
                          SymTy.ofLLBCTyList? krate aliasFuel ts 0 = some ys → ys.length = ts.length := by
                        intro ts
                        induction ts with
                        | nil => intro ys hy; rw [SymTy.ofLLBCTyList?.eq_def] at hy; cases hy; rfl
                        | cons t ts ih =>
                          intro ys hy; rw [SymTy.ofLLBCTyList?.eq_def] at hy
                          cases h1 : SymTy.ofLLBCTy? krate aliasFuel t 0 with
                          | none => simp [h1] at hy
                          | some y =>
                            cases h2 : SymTy.ofLLBCTyList? krate aliasFuel ts 0 with
                            | none => simp [h1, h2] at hy
                            | some ys' =>
                              simp [h1, h2] at hy
                              subst hy; simp [ih ys' h2]
                      exact (hsz fp.generics.types rawTyArgs hty).trans harity.2
                    have hlt : vid < (rawTyArgs.map (SymTy.substRegion RegionVar.normalizeSig)).length := hlen ▸ hvid
                    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
                    exact (hm1.1.1.1.1 _ (List.getElem_mem hlt)).1
                  have hm1_sig := Gen.substGSymFunSig_mode1 (callerOutlives :=
                      ((SymFunSig.ofFunDecl? krate aliasFuel fd_caller).map (·.outlives)).getD [])
                    hreg_nd hreg_ne hreg_inj hin_sc hout_sc hty_noReg (fun cid h => absurd h (Nat.not_lt_zero cid))
                    (scListNodupB_sound hscope.1.2)
                    (fun p hp => let h := hscope.2 p hp
                      ⟨h.1.1, List.contains_iff_mem.mp h.1.2, List.contains_iff_mem.mp h.2⟩)
                  refine ⟨⟨fp, rfl, hkind⟩, hguard.1, List.contains_iff_mem.mp hguard.2, hfd,
                    harity.1.1.1.1, rfl, hsig, rfl, rfl, hdag,
                    hm1_sig.2.2.1, hm1_sig.2.2.2, ?_, ?_, hback⟩
                  · intro t ht
                    have h1 := hm1.1.1.1.2 t ht
                    exact ⟨h1.1.1, h1.1.2, fun vid hvid => h1.2 vid hvid⟩
                  · exact ⟨hm1.1.1.2, hm1.1.2, fun vid hvid => hm1.2 vid hvid⟩
                · cases h
          · cases h

private def scFindModel? {Eff : Effect.{0}} {krate : Crate} {adtMap : AdtCarrierMap} {aliasFuel : Nat} :
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel)) → (fid : FunDeclId) →
    fid ∈ models.map (·.fid) →
    { m : CrateCalleeModel Eff krate adtMap aliasFuel // m ∈ models ∧ m.fid = fid }
  | [], _, h => False.elim (by cases h)
  | m :: ms, fid, h =>
    if heq : m.fid == fid then ⟨m, .head _, beq_iff_eq.mp heq⟩
    else
      let htl : fid ∈ ms.map (·.fid) := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with heq' | htl
        · exact False.elim (heq (beq_iff_eq.mpr heq'.symm))
        · exact htl
      let ⟨m', hm', hfid⟩ := scFindModel? ms fid htl
      ⟨m', .tail _ hm', hfid⟩

/-- Signature-only `SymOracleSpec` routing intra-crate `fid ∈ availFids` through `scInstMode1Callee?`
    (with fallback to `externCallSig?` when a call is Mode-2 or extern!). -/
def mkShowcaseSymOracleSpec (krate : Crate) (fd_caller : FunDecl) (aliasFuel : Nat := 64)
    (opaqueFuns : List FunDeclId := []) (availFids : List FunDeclId := [])
    (isNoopDrop : FnPtr → SymTy → Bool := fun _ _ => true)
    (externCallSig? : FnOperand → Option InferredSigSlots := fun _ => none) :
    SymOracleSpec where
  isNoopDrop := isNoopDrop
  callSig? := fun fnOp =>
    match fnOp with
    | .Regular fp =>
      match fp.kind with
      | .Fun fid =>
        if opaqueFuns.contains fid then externCallSig? fnOp
        else
          match scInstMode1Callee? krate aliasFuel fd_caller opaqueFuns availFids fnOp with
          | some res => some res.info_call
          | none => externCallSig? fnOp
      | _ => externCallSig? fnOp
    | _ => externCallSig? fnOp

noncomputable def scBuildIntraCalleeEntry {Eff : Effect.{0}} {krate : Crate} {fd_caller : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (ctx : PolyTyCtx Eff krate fd_caller)
    (hctxAdt : ctx.adtMap = adtMap)
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel))
    {opaqueFuns : List FunDeclId} {fnOp : FnOperand}
    (res : InstIntraCalleeResult)
    (hres : scInstMode1Callee? krate aliasFuel fd_caller opaqueFuns (models.map (·.fid)) fnOp = some res) :
    CallSpecEntry Eff krate ctx :=
  have hp := scInstMode1Callee?_props hres
  let m := (scFindModel? models res.fid hp.2.2.1).1
  have hm_eq : m.fd = res.fd_callee := by
    have h1 := m.hfd
    rw [(scFindModel? models res.fid hp.2.2.1).2.2] at h1
    exact Option.some.inj (h1.symm.trans hp.2.2.2.1)
  have hnc : m.fd.generics.numConsts = 0 := hm_eq ▸ hp.2.2.2.2.1
  have hnt_le : m.fd.generics.numTypes ≤ res.gs.numTypes := hm_eq ▸ Nat.le_of_eq hp.2.2.2.2.2.1.symm
  have hgs_nt : res.gs.numTypes = m.fd.generics.numTypes := hm_eq ▸ hp.2.2.2.2.2.1
  have hsig_fd : SymFunSig.ofFunDecl? krate aliasFuel m.fd = some res.sig_callee :=
    hm_eq ▸ hp.2.2.2.2.2.2.1
  have hinf_m : inferSigSlots? krate aliasFuel m.fd = some res.info_callee := by
    simp only [inferSigSlots?, hsig_fd, Option.map_some, hp.2.2.2.2.2.2.2.1]
  let tcM : Fin m.fd.generics.numTypes → Type := fun vid =>
    evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (res.gs.tySubst vid.val) adtMap 64
  let cvM : Fin m.fd.generics.numConsts → Int := fun i => Fin.elim0 (hnc ▸ i)
  let lM : Fin m.fd.generics.numTypes → RustLayout := fun vid =>
    cccLayoutOfSymTy krate
      (fun w => if h : w < fd_caller.generics.numTypes then ctx.layouts ⟨w, h⟩ else default)
      16 (res.gs.tySubst vid.val)
  let dictsM : TraitDictTuple Eff krate m.fd tcM cvM lM :=
    scEmptyTraitDictTupleAux Eff krate tcM cvM lM m.fd.generics.numTraitClauses
  have hInEq : rightProdType (res.info_call.sig.inputs.map ctx.carrier) =
      ParamTuple krate m.fd tcM cvM dictsM adtMap aliasFuel := by
    simp only [ParamTuple, hinf_m]
    have hinf_c : res.info_call.sig.inputs = res.sig_callee.inputs.map (res.gs.substSymTy 0) := by
      rw [hp.2.2.2.2.2.2.2.2.1]; exact hp.2.2.2.2.2.2.2.2.2.2.1
    have hmap : (res.sig_callee.inputs.map (res.gs.substSymTy 0)).map ctx.carrier =
        res.sig_callee.inputs.map (evalHiCarrier krate m.fd tcM cvM dictsM · adtMap 64) := by
      rw [List.map_map]
      refine List.map_congr_left fun t ht => ?_
      have ht' := hp.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht
      dsimp only [Function.comp_def, PolyTyCtx.carrier]
      rw [hctxAdt]
      exact sc_evalHiCarrier_substSymTy_noClauses krate m.fd fd_caller res.gs hnt_le
        ctx.tyCarriers ctx.constVals ctx.layouts ctx.dicts cvM lM adtMap dictsM
        t ht'.1 ht'.2.1 (fun vid hvid => hm_eq ▸ ht'.2.2 vid hvid)
    have hsig_eq : res.info_callee.sig.inputs = res.sig_callee.inputs := by
      rw [hp.2.2.2.2.2.2.2.1]; rfl
    rw [hinf_c, hsig_eq]
    exact congrArg rightProdType hmap
  have hRetEq : ReturnAndBackTuple Eff krate m.fd tcM cvM dictsM adtMap aliasFuel =
      CallSpecResult Eff krate ctx res.info_call res.info_call.sig.output := by
    simp only [ReturnAndBackTuple, hinf_m, CallSpecResult]
    have hsig_out : res.info_callee.sig.output = res.sig_callee.output := by
      rw [hp.2.2.2.2.2.2.2.1]; rfl
    have hsig_call_out : res.info_call.sig.output = res.gs.substSymTy 0 res.sig_callee.output := by
      rw [hp.2.2.2.2.2.2.2.2.1]; exact hp.2.2.2.2.2.2.2.2.2.2.2.1
    have hOutEq : evalHiCarrier krate m.fd tcM cvM dictsM res.info_callee.sig.output adtMap 64 =
        ctx.carrier res.info_call.sig.output := by
      rw [hsig_out, hsig_call_out]
      have ho := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [PolyTyCtx.carrier]
      symm
      rw [hctxAdt]
      exact sc_evalHiCarrier_substSymTy_noClauses krate m.fd fd_caller res.gs hnt_le
        ctx.tyCarriers ctx.constVals ctx.layouts ctx.dicts cvM lM adtMap dictsM
        res.sig_callee.output ho.1 ho.2.1 (fun vid hvid => hm_eq ▸ ho.2.2 vid hvid)
    have hBack := scMode1BackSlotsMatch_eq ctx res.gs hnt_le hgs_nt hctxAdt cvM lM dictsM
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hBack.1]
    by_cases hmut : res.info_callee.sig.hasNonStaticMutSignature = true
    · simp only [hmut, ↓reduceIte]; dsimp only [tcM]; rw [hOutEq, hBack.2]
    · have hf : res.info_callee.sig.hasNonStaticMutSignature = false := Bool.eq_false_iff.mpr hmut
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hOutEq]
  { info := res.info_call
    isDag := hp.2.2.2.2.2.2.2.2.2.1
    inputTys := res.info_call.sig.inputs
    outputTy := res.info_call.sig.output
    hsigIn := rfl
    hsigOut := rfl
    callModel := fun args =>
      _root_.Functor.map (cast hRetEq) (m.model tcM cvM lM dictsM (cast hInEq args)) }

/-- Assemble a `CalleeSpecTable` matching `mkShowcaseSymOracleSpec` for `fd_caller`, falling back
    cleanly to `externCallOracle` whenever a call is Mode-2 (`tyArgs` borrow-bearing) or extern. -/
noncomputable def mkShowcaseCalleeSpecTable {Eff : Effect.{0}} (krate : Crate) (fd_caller : FunDecl)
    (adtMap : AdtCarrierMap := mkCrateAdtCarrierMap krate 16) (aliasFuel : Nat := 64)
    (opaqueFuns : List FunDeclId := [])
    (isNoopDrop : FnPtr → SymTy → Bool := fun _ _ => true)
    (dropItree : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle},
      FnPtr → (τ : SymTy) →
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller).carrier τ → ITree (termE ⊕ₑ Eff) Unit :=
      fun {_ _ _ _ _ _} _ _ _ => pure ())
    (externCallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx :=
      fun {_} _ _ => none)
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel) := []) :
    CalleeSpecTable Eff krate fd_caller adtMap aliasFuel where
  dropOracle := fun {_ _ _ _ _ _} => { isNoopDrop := isNoopDrop, dropItree := dropItree }
  callOracle := fun {tyCarriers constVals layouts dicts adtCodec copyOracle} fnOp =>
    let ctx : PolyTyCtx Eff krate fd_caller :=
      { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
    match fnOp with
    | .Regular fp =>
      match fp.kind with
      | .Fun fid =>
        if opaqueFuns.contains fid then externCallOracle ctx fnOp
        else
          match hres : scInstMode1Callee? krate aliasFuel fd_caller opaqueFuns (models.map (·.fid)) fnOp with
          | some res => some (scBuildIntraCalleeEntry ctx rfl models res hres)
          | none => externCallOracle ctx fnOp
      | _ => externCallOracle ctx fnOp
    | _ => externCallOracle ctx fnOp

theorem mkShowcaseCalleeSpecTable_matches {Eff : Effect.{0}} {krate : Crate} {fd_caller : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {opaqueFuns : List FunDeclId}
    {isNoopDrop : FnPtr → SymTy → Bool}
    {dropItree : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle},
      FnPtr → (τ : SymTy) →
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller).carrier τ → ITree (termE ⊕ₑ Eff) Unit}
    {externCallSig? : FnOperand → Option InferredSigSlots}
    {externCallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx}
    (hextern : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle} fnOp,
      ((externCallOracle ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller) fnOp).map (·.info)) = externCallSig? fnOp := by
      intros; rfl)
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel)) :
    CalleeSpecTableMatches
      (mkShowcaseSymOracleSpec krate fd_caller aliasFuel opaqueFuns (models.map (·.fid)) isNoopDrop externCallSig?)
      (mkShowcaseCalleeSpecTable krate fd_caller adtMap aliasFuel opaqueFuns isNoopDrop dropItree
        externCallOracle models) := by
  intro tc cv layouts dicts adtCodec copyOracle
  dsimp only [mkShowcaseCalleeSpecTable, mkShowcaseSymOracleSpec]
  refine ⟨fun _ _ => rfl, fun fnOp => ?_⟩
  cases fnOp with
  | Move _ | Const _ => exact hextern _
  | Regular fp =>
    dsimp only
    cases hkind : fp.kind with
    | Trait _ _ | Builtin _ => dsimp only; exact hextern (.Regular fp)
    | Fun fid =>
      dsimp only
      by_cases hopq : opaqueFuns.contains fid = true
      · simp only [hopq, ↓reduceIte]; exact hextern (.Regular fp)
      · have hopqF : opaqueFuns.contains fid = false := Bool.eq_false_iff.mpr hopq
        simp only [hopqF, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i res hres; simp [hres, scBuildIntraCalleeEntry]
        · rename_i hres; simp [hres]; exact hextern (.Regular fp)

end Mode1MarkerPermissive

/-! ## Section 4: Elaboration-Time Concrete `SymBodyCert` & `SymDropGlueCert` Emission -/

section ConcreteCertEmission
open Lean Meta Elab Command

deriving instance Lean.ToExpr for RegionVar
deriving instance Lean.ToExpr for SymTraitRef, SymTy
deriving instance Lean.ToExpr for SymProjElem
deriving instance Lean.ToExpr for SymPlaceRoot
deriving instance Lean.ToExpr for SymPlace
deriving instance Lean.ToExpr for SymVal
deriving instance Lean.ToExpr for SymValCtx
deriving instance Lean.ToExpr for SymHole
deriving instance Lean.ToExpr for SymLoanTarget
deriving instance Lean.ToExpr for SplitPendingTarget
deriving instance Lean.ToExpr for ReorgStep
deriving instance Lean.ToExpr for AbsProjEntry
deriving instance Lean.ToExpr for RegionAbs
deriving instance Lean.ToExpr for LocalSlot

instance : Lean.ToExpr SymState where
  toTypeExpr := mkConst ``Aeneas.Sym.SymState
  toExpr Ω :=
    mkApp4 (mkConst ``Aeneas.Elab.cccMkSymState)
      (toExpr Ω.locals.toList)
      (toExpr Ω.anons.toList)
      (toExpr Ω.staticLoans.toList)
      (toExpr Ω.abs)

deriving instance Lean.ToExpr for StateRelStep
deriving instance Lean.ToExpr for SymStmtCert
deriving instance Lean.ToExpr for SymBodyCert
deriving instance Lean.ToExpr for SymDropGlueCert

/-- Fold a trailing `.retPrep` in `cert₀` into `.plain` (`prepFuel := 1`) so `by cbv`
    replays the pre-synthesized return traces directly without re-running `prepFinalSymDag?`. -/
def scFoldBodyCertPlain (krate : Crate) (fd : FunDecl) (opaqueAdts : List TypeDeclId)
    (aliasFuel : Nat) (spec : SymOracleSpec) (cert₀ : SymBodyCert) : SymBodyCert :=
  match mkInitSymResult? krate fd aliasFuel with
  | some initRes =>
    match prepFinalSymDag? krate opaqueAdts initRes cert₀.preRetState cert₀.prepFuel with
    | some prepRes =>
      match cert₀.stmts.reverse with
      | .retPrep preReorg preRel _ :: restRev =>
        let certPlain : SymBodyCert :=
          if prepRes.reorgTrace.isEmpty then
            { stmts := (SymStmtCert.plain preReorg preRel prepRes.stateRelTrace :: restRev).reverse
              preRetState := prepRes.endState
              prepFuel := 1 }
          else
            { stmts := (SymStmtCert.plain (preReorg ++ prepRes.reorgTrace) preRel prepRes.stateRelTrace :: restRev).reverse
              preRetState := prepRes.endState
              prepFuel := 1 }
        if checkBorrowChecksCharon? krate fd opaqueAdts aliasFuel spec certPlain &&
           tebCheckCharonExtractCompat? krate fd opaqueAdts aliasFuel spec certPlain then
          certPlain
        else cert₀
      | _ => cert₀
    | none => cert₀
  | none => cert₀

private def scParseNatList (xs : Syntax.TSepArray `num ",") : List Nat :=
  xs.getElems.toList.map (·.getNat)

mutual
  /-- Fuel-bounded normalization of concrete associated types `TraitType (.traitImpl ...)`
      and supertrait projections `.parentClause (.traitImpl ...)` using `krate.traitImpls`
      (e.g. `<[T; N] as IndexMut<usize>>::Output` -> `<[T] as Index<usize>>::Output` -> `T`). -/
  def scNormAssocSymTy (krate : Crate) (aliasFuel : Nat) : Nat → SymTy → SymTy
    | 0, ty => ty
    | fuel + 1, .tuple ts => .tuple (ts.map (scNormAssocSymTy krate aliasFuel fuel))
    | fuel + 1, .array e n => .array (scNormAssocSymTy krate aliasFuel fuel e) n
    | fuel + 1, .slice e => .slice (scNormAssocSymTy krate aliasFuel fuel e)
    | fuel + 1, .box inner => .box (scNormAssocSymTy krate aliasFuel fuel inner)
    | fuel + 1, .ref r inner rk => .ref r (scNormAssocSymTy krate aliasFuel fuel inner) rk
    | fuel + 1, .rawPtr inner rk => .rawPtr (scNormAssocSymTy krate aliasFuel fuel inner) rk
    | fuel + 1, .pattern b p => .pattern (scNormAssocSymTy krate aliasFuel fuel b) p
    | fuel + 1, .fnPtr ins out =>
      .fnPtr (ins.map (scNormAssocSymTy krate aliasFuel fuel)) (scNormAssocSymTy krate aliasFuel fuel out)
    | fuel + 1, .adt id rs ts cs trs =>
      .adt id rs (ts.map (scNormAssocSymTy krate aliasFuel fuel)) cs
        (trs.map (scNormAssocTraitRef krate aliasFuel fuel))
    | fuel + 1, .traitType tr assocId =>
      let tr' := scNormAssocTraitRef krate aliasFuel fuel tr
      match tr' with
      | .traitImpl implId rs ts cs trs =>
        match (krate.traitImpls[implId]?).join with
        | some timpl =>
          match timpl.types.find? (fun (aid, _) => aid == assocId) with
          | some (_, llbcTy) =>
            match SymTy.ofLLBCTy? krate aliasFuel (semSubstLLBCConsts cs llbcTy) 0 with
            | some rawTy =>
              scNormAssocSymTy krate aliasFuel fuel (rawTy.substGenerics rs ts trs)
            | none => .traitType tr' assocId
          | none => .traitType tr' assocId
        | none => .traitType tr' assocId
      | .builtinOrAuto _ assocTys =>
        match assocTys.find? (fun (aid, _) => aid == assocId) with
        | some (_, ty) => scNormAssocSymTy krate aliasFuel fuel ty
        | none => .traitType tr' assocId
      | _ => .traitType tr' assocId
    | _ + 1, ty => ty
  termination_by fuel _ => fuel

  def scNormAssocTraitRef (krate : Crate) (aliasFuel : Nat) : Nat → SymTraitRef → SymTraitRef
    | 0, tr => tr
    | fuel + 1, .parentClause b cid =>
      let b' := scNormAssocTraitRef krate aliasFuel fuel b
      match b' with
      | .traitImpl implId rs ts cs trs =>
        match (krate.traitImpls[implId]?).join with
        | some timpl =>
          match timpl.impliedTraitRefs[cid]? with
          | some parentLlbc =>
            let parentSubst :=
              if cs.isEmpty then parentLlbc
              else substLLBCTraitRef
                { types := [], constGenerics := cs.map semIntToConstExpr, traitRefs := [], regions := [] }
                parentLlbc
            match SymTraitRef.ofLLBCTraitRef? krate aliasFuel parentSubst 0 with
            | some rawParent =>
              scNormAssocTraitRef krate aliasFuel fuel (rawParent.substGenerics rs ts trs)
            | none => .parentClause b' cid
          | none => .parentClause b' cid
        | none => .parentClause b' cid
      | _ => .parentClause b' cid
    | fuel + 1, .itemClause b aid cid => .itemClause (scNormAssocTraitRef krate aliasFuel fuel b) aid cid
    | fuel + 1, .traitImpl id rs ts cs trs =>
      .traitImpl id rs (ts.map (scNormAssocSymTy krate aliasFuel fuel)) cs
        (trs.map (scNormAssocTraitRef krate aliasFuel fuel))
    | fuel + 1, .builtinOrAuto tid assocTys =>
      .builtinOrAuto tid (assocTys.map fun (a, t) => (a, scNormAssocSymTy krate aliasFuel fuel t))
    | _ + 1, tr => tr
  termination_by fuel _ => fuel
end

/-- General call-site `InferredSigSlots` instantiator for extern, Mode-2 (`tyArgs` carrying
    borrows, e.g. `id_poly::<&mut u64>`, `swap_pair_poly`, `core::mem::swap`), const-generic
    array/slice `Index::index` / `IndexMut::index_mut`, and associated-type stdlib calls (`M80..M90`). -/
def scInstExternOrMode2Sig? (krate : Crate) (aliasFuel : Nat) (fd_caller : FunDecl)
    (externOrMode2Fids : List FunDeclId)
    (vecIndexShrFids : List FunDeclId := [])
    (vecIndexMutFids : List FunDeclId := [])
    (autoAllExtern : Bool := false) :
    FnOperand → Option InferredSigSlots
  | .Regular fp =>
    match fp.kind with
    | .Fun fid =>
      match cccLookupFunDecl? krate fid with
      | none => none
      | some fd_callee =>
        let fd_callee' : FunDecl :=
          if fp.generics.constGenerics.isEmpty then fd_callee
          else
            let substConst := substLLBCTy
              { types := [], constGenerics := fp.generics.constGenerics, traitRefs := [], regions := [] }
            { fd_callee with
              signature := { fd_callee.signature with
                inputs := fd_callee.signature.inputs.map substConst
                output := substConst fd_callee.signature.output } }
        match SymFunSig.ofFunDecl? krate aliasFuel fd_callee',
              SymTy.ofLLBCTyList? krate aliasFuel fp.generics.types with
        | some sig_callee, some rawTyArgs =>
          let tyArgs := rawTyArgs.map (fun t =>
            scNormAssocSymTy krate aliasFuel 32 (t.substRegion RegionVar.normalizeSig))
          let trArgs : List SymTraitRef := fp.generics.traitRefs.map fun tr =>
            match SymTraitRef.ofLLBCTraitRef? krate aliasFuel tr 0 with
            | some str => scNormAssocTraitRef krate aliasFuel 32 (str.substRegion RegionVar.normalizeSig)
            | none => .selfId
          let cArgs : List Int := fp.generics.constGenerics.map fun ce =>
            match ce.kind with | .Integer iv => iv.value | _ => 0
          let ntc := fd_callee.generics.numTraitClauses
          let gs : Gen.GenSubst :=
            { cccMkMode1GenSubst fd_callee fp tyArgs with
              numConsts := fd_callee.generics.numConsts
              numTraitClauses := ntc
              constSubst := fun cid => cArgs[cid]?.getD 0
              traitSubst := fun cid => trArgs[cid]?.getD (.clause cid) }
          let callerOutlives :=
            ((SymFunSig.ofFunDecl? krate aliasFuel fd_caller).map (·.outlives)).getD []
          if Bool.or (vecIndexShrFids.contains fid) (vecIndexMutFids.contains fid) then
            let rk : RefKind := if vecIndexMutFids.contains fid then .Mut else .Shared
            match tyArgs.head?, sig_callee.inputs with
            | some elemTy, [vecRefIn, idxIn] =>
              let ρ := gs.regSubst 0
              let sig_call : SymFunSig :=
                { regions := [ρ]
                  inputs := [scNormAssocSymTy krate aliasFuel 32 (gs.substSymTy ntc vecRefIn),
                             scNormAssocSymTy krate aliasFuel 32 (gs.substSymTy ntc idxIn)]
                  output := .ref ρ elemTy rk
                  outlives := [] }
              some (inferSigSlots sig_call)
            | _, _ => none
          else if Bool.or (externOrMode2Fids.contains fid)
                    (autoAllExtern && (!fd_callee.itemMeta.isLocal || fd_callee.body.isNone)) then
            let sig0 := Gen.substGSymFunSig sig_callee gs ntc callerOutlives
            let sig1 : SymFunSig :=
              { sig0 with
                inputs := sig0.inputs.map (scNormAssocSymTy krate aliasFuel 32)
                output := scNormAssocSymTy krate aliasFuel 32 sig0.output }
            some (inferSigSlots sig1)
          else none
        | _, _ => none
    | _ => none
  | _ => none

/-- `isNoopDrop` predicate returning `false` only on `nonNoopDropFids`. -/
def scIsNoopDropExcept (nonNoopDropFids : List FunDeclId) : FnPtr → SymTy → Bool :=
  fun fp _ =>
    match fp.kind with
    | .Fun fid => !nonNoopDropFids.contains fid
    | _ => true

/-- Build canonical `(ty, v_init, Ω₀)` entry state for `<Ty as Destruct>::drop_glue(&'0 mut Ty)`. -/
def scMkDropGlueInit? (krate : Crate) (aliasFuel : Nat) (fd : FunDecl)
    (ptrLoan : LLBC.Loan := 1) : Option (SymTy × SymVal × SymState) := do
  let _ ← fd.body
  let sig ← SymFunSig.ofFunDecl? krate aliasFuel fd
  match sig.inputs with
  | [.ref _ ty .Mut] =>
    let v_init := SymVal.mkSym 0 ty
    let extraTys ← extractExtraBodyLocals? krate aliasFuel fd 1
    let extraLocs := extraTys.map fun (x, lty) => (x, LocalSlot.dead lty)
    let Ω₀ := cccMkSymState
      ((0, .live (.bot .unit)) :: (1, .live (.borrowMut ptrLoan v_init)) :: extraLocs)
      [] [] []
    pure (ty, v_init, Ω₀)
  | _ => none

/-- Look up an already-loaded & sliced `Crate` from `scCrateCacheExt` in `O(1)` (`0` JSON re-parse). -/
private def scLookupCachedCrate (crateId : Ident) : CommandElabM Crate := do
  let fullName ← liftTermElabM (Lean.resolveGlobalConstNoOverload crateId)
  let entries := scCrateCacheExt.getState (← getEnv)
  match entries.find? (fun p => p.1 == fullName) with
  | some (_, krate) => return krate
  | none => throwError "scLookupCachedCrate: `{fullName}` not found in `define_showcase_l1_crate` cache"

/-- Synthesize, fold, validate, and define a concrete `SymBodyCert` constant in `O(1)` from an
    already-loaded `define_showcase_l1_crate` constant (`0` `.llbc` JSON re-parsing). -/
elab stx:"define_showcase_body_cert " certId:ident
    "crate:=" crateId:ident
    "fid:=" fid:num
    "opaqueAdts:=" "[" opqAdts:num,* "]"
    "opaqueFuns:=" "[" opqFuns:num,* "]"
    "availFids:=" "[" avFids:num,* "]"
    "nonNoopDrops:=" "[" nnDrops:num,* "]"
    "externFids:=" "[" extFids:num,* "]"
    "vecIndexShr:=" "[" viShr:num,* "]"
    "vecIndexMut:=" "[" viMut:num,* "]" : command => do
  let krate ← scLookupCachedCrate crateId
  let fd := cccGetFunDecl krate fid.getNat
  let opaqueAdts := scParseNatList opqAdts
  let opaqueFuns := scParseNatList opqFuns
  let availFids := scParseNatList avFids
  let nonNoopDrops := scParseNatList nnDrops
  let externFids := scParseNatList extFids
  let vecShr := scParseNatList viShr
  let vecMut := scParseNatList viMut
  let spec := mkShowcaseSymOracleSpec krate fd 64 opaqueFuns availFids
    (scIsNoopDropExcept nonNoopDrops)
    (scInstExternOrMode2Sig? krate 64 fd externFids vecShr vecMut)
  let some cert₀ := scSynthBodyCert? krate fd opaqueAdts 64 spec 8
    | throwError "define_showcase_body_cert: scSynthBodyCert? failed for fid={fid.getNat} ({fd.itemMeta.shortName})"
  let cert := scFoldBodyCertPlain krate fd opaqueAdts 64 spec cert₀
  let ns ← getCurrNamespace
  scAddNoncompDecl stx (ns ++ certId.getId) (mkConst ``Aeneas.Sym.Checker.SymBodyCert) (toExpr cert)

/-- Synthesize, validate, and define a concrete `SymDropGlueCert` constant in `O(1)` from an
    already-loaded `define_showcase_l1_crate` constant (`0` `.llbc` JSON re-parsing). -/
elab stx:"define_showcase_drop_glue_cert " certId:ident
    "crate:=" crateId:ident
    "fid:=" fid:num
    "ptrLoan:=" ptrLoan:num
    "opaqueAdts:=" "[" opqAdts:num,* "]"
    "opaqueFuns:=" "[" opqFuns:num,* "]"
    "availFids:=" "[" avFids:num,* "]"
    "nonNoopDrops:=" "[" nnDrops:num,* "]"
    "externFids:=" "[" extFids:num,* "]" : command => do
  let krate ← scLookupCachedCrate crateId
  let fd := cccGetFunDecl krate fid.getNat
  let opaqueAdts := scParseNatList opqAdts
  let opaqueFuns := scParseNatList opqFuns
  let availFids := scParseNatList avFids
  let nonNoopDrops := scParseNatList nnDrops
  let externFids := scParseNatList extFids
  let some (ty, v_init, Ω₀) := scMkDropGlueInit? krate 64 fd ptrLoan.getNat
    | throwError "define_showcase_drop_glue_cert: scMkDropGlueInit? failed for fid={fid.getNat}"
  let spec := mkShowcaseSymOracleSpec krate fd 64 opaqueFuns availFids
    (scIsNoopDropExcept nonNoopDrops)
    (scInstExternOrMode2Sig? krate 64 fd externFids [] [])
  let some cert := scSynthDropGlueCert? krate fd ty ptrLoan.getNat v_init Ω₀ opaqueAdts 64 spec 8
    | throwError "define_showcase_drop_glue_cert: scSynthDropGlueCert? failed for fid={fid.getNat} ({fd.itemMeta.shortName})"
  let ns ← getCurrNamespace
  scAddNoncompDecl stx (ns ++ certId.getId) (mkConst ``Aeneas.Sym.Checker.SymDropGlueCert) (toExpr cert)

/-- Synthesize, fold, validate, and define a concrete `SymBodyCert` constant at elaboration time
    so `checkBorrowChecksCharon? = true` and `tebCheckCharonExtractCompat? = true` close in `< 1s` via `by cbv`. -/
elab stx:"define_showcase_body_cert " certId:ident
    "path:=" path:str
    "bounds:=" "(" nTy:num "," nFn:num "," nGl:num "," nTd:num "," nTi:num ")"
    "fid:=" fid:num
    "opaqueAdts:=" "[" opqAdts:num,* "]"
    "opaqueFuns:=" "[" opqFuns:num,* "]"
    "availFids:=" "[" avFids:num,* "]"
    "nonNoopDrops:=" "[" nnDrops:num,* "]"
    "externFids:=" "[" extFids:num,* "]"
    "vecIndexShr:=" "[" viShr:num,* "]"
    "vecIndexMut:=" "[" viMut:num,* "]" : command => do
  let raw ← loadCrateFromJsonOrConst (.inr path.getString)
  let krate : Crate :=
    { raw with
      typeDecls := scSliceArr raw.typeDecls nTy.getNat
      funDecls := scSliceArr raw.funDecls nFn.getNat
      globalDecls := scSliceArr raw.globalDecls nGl.getNat
      traitDecls := scSliceArr raw.traitDecls nTd.getNat
      traitImpls := scSliceArr raw.traitImpls nTi.getNat }
  let fd := cccGetFunDecl krate fid.getNat
  let opaqueAdts := scParseNatList opqAdts
  let opaqueFuns := scParseNatList opqFuns
  let availFids := scParseNatList avFids
  let nonNoopDrops := scParseNatList nnDrops
  let externFids := scParseNatList extFids
  let vecShr := scParseNatList viShr
  let vecMut := scParseNatList viMut
  let spec := mkShowcaseSymOracleSpec krate fd 64 opaqueFuns availFids
    (scIsNoopDropExcept nonNoopDrops)
    (scInstExternOrMode2Sig? krate 64 fd externFids vecShr vecMut)
  let some cert₀ := scSynthBodyCert? krate fd opaqueAdts 64 spec 8
    | throwError "define_showcase_body_cert: scSynthBodyCert? failed for fid={fid.getNat} ({fd.itemMeta.shortName})"
  let cert := scFoldBodyCertPlain krate fd opaqueAdts 64 spec cert₀
  let ns ← getCurrNamespace
  scAddNoncompDecl stx (ns ++ certId.getId) (mkConst ``Aeneas.Sym.Checker.SymBodyCert) (toExpr cert)

/-- Synthesize, validate, and define a concrete `SymDropGlueCert` constant at elaboration time
    for `<Ty as Destruct>::drop_glue(&'0 mut Ty)`. -/
elab stx:"define_showcase_drop_glue_cert " certId:ident
    "path:=" path:str
    "bounds:=" "(" nTy:num "," nFn:num "," nGl:num "," nTd:num "," nTi:num ")"
    "fid:=" fid:num
    "ptrLoan:=" ptrLoan:num
    "opaqueAdts:=" "[" opqAdts:num,* "]"
    "opaqueFuns:=" "[" opqFuns:num,* "]"
    "availFids:=" "[" avFids:num,* "]"
    "nonNoopDrops:=" "[" nnDrops:num,* "]"
    "externFids:=" "[" extFids:num,* "]" : command => do
  let raw ← loadCrateFromJsonOrConst (.inr path.getString)
  let krate : Crate :=
    { raw with
      typeDecls := scSliceArr raw.typeDecls nTy.getNat
      funDecls := scSliceArr raw.funDecls nFn.getNat
      globalDecls := scSliceArr raw.globalDecls nGl.getNat
      traitDecls := scSliceArr raw.traitDecls nTd.getNat
      traitImpls := scSliceArr raw.traitImpls nTi.getNat }
  let fd := cccGetFunDecl krate fid.getNat
  let opaqueAdts := scParseNatList opqAdts
  let opaqueFuns := scParseNatList opqFuns
  let availFids := scParseNatList avFids
  let nonNoopDrops := scParseNatList nnDrops
  let externFids := scParseNatList extFids
  let some (ty, v_init, Ω₀) := scMkDropGlueInit? krate 64 fd ptrLoan.getNat
    | throwError "define_showcase_drop_glue_cert: scMkDropGlueInit? failed for fid={fid.getNat}"
  let spec := mkShowcaseSymOracleSpec krate fd 64 opaqueFuns availFids
    (scIsNoopDropExcept nonNoopDrops)
    (scInstExternOrMode2Sig? krate 64 fd externFids [] [])
  let some cert := scSynthDropGlueCert? krate fd ty ptrLoan.getNat v_init Ω₀ opaqueAdts 64 spec 8
    | throwError "define_showcase_drop_glue_cert: scSynthDropGlueCert? failed for fid={fid.getNat} ({fd.itemMeta.shortName})"
  let ns ← getCurrNamespace
  scAddNoncompDecl stx (ns ++ certId.getId) (mkConst ``Aeneas.Sym.Checker.SymDropGlueCert) (toExpr cert)

end ConcreteCertEmission

end Aeneas.Showcases
