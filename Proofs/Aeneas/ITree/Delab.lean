/-
  Idiomatic `do`-Notation Delaborator & Pretty-Printer for Aeneas `ITree` Programs
  (`Proofs.Aeneas.ITree.Delab`).

  Registers `Lean.PrettyPrinter.Delaborator` hooks over upstream `_root_.ITree.ITree`
  and `Aeneas.ITree` combinators so `#print` and the Infoview render extracted shallow
  functions using idiomatic Lean `do`-notation, tuple/backward-closure destructuring,
  clean `if` / `match` control flow, and readable `Aeneas.ITree.loop` lambdas without
  altering the underlying kernel `Expr`s.
-/
import Lean
import Proofs.Aeneas.ITree.Effects
import Proofs.Aeneas.Std.ScalarDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.ITree.Delab

open Lean PrettyPrinter Delaborator SubExpr
open Elab Command

/-- Controls whether `_root_.ITree.ITree.tau` steps are displayed when pretty-printing
    `ITree` terms. Defaults to `true` so interactive proof goals preserve `.tau` ticks
    faithfully (`#print_itree!` hides `.tau` steps when inspecting raw unnormalized `ITree`s;
    emitted shallow functions already contain zero raw `ITree.tau` nodes). -/
register_option pp.itree.tau : Bool := {
  defValue := true
  descr := "(pretty printer) display `ITree.tau` steps around `ITree` computations"
}

/-- Returns the effective value of `pp.itree.tau`. -/
def getPPITreeTau (o : Options) : Bool :=
  o.get pp.itree.tau.name pp.itree.tau.defValue

/-! ## 1. `ITree` Type & Combinator Recognition Helpers -/

/-- Checks whether `ty` is `_root_.ITree.ITree E R` (either unreduced or unfolded to `CoInd`). -/
def isITreeTy (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  if ty.isAppOfArity ``_root_.ITree.ITree 2 then
    true
  else if ty.isAppOfArity ``Coinductive.CoInd 1 then
    (ty.getAppArgs[0]!).consumeMData.isAppOfArity ``_root_.ITree.ITreeF 2
  else
    false

/-- Checks whether `m` is the monad type constructor `_root_.ITree.ITree E`. -/
def isITreeMonad (m : Expr) : Bool :=
  let m := m.consumeMData
  if m.isAppOfArity ``_root_.ITree.ITree 1 then
    true
  else
    match m with
    | .lam _ _ b _ => isITreeTy b
    | _ => false

/-- Checks whether `ty` is a function returning `ITree` (typical of Aeneas backward closures). -/
partial def isITreeArrowTy (ty : Expr) : Bool :=
  match ty.consumeMData with
  | .forallE _ _ b _ => isITreeArrowTy b
  | t => isITreeTy t

/-- Recognizes either `@Bind.bind (ITree E) inst α β ma k` or `@ITree.ITree.bind E α β ma k`,
    returning `(maArgIdx, kArgIdx, α, k)`. -/
def asITreeBind? (e : Expr) : Option (Nat × Nat × Expr × Expr) :=
  if e.isAppOfArity ``Bind.bind 6 then
    let args := e.getAppArgs
    if isITreeMonad args[0]! then
      some (4, 5, args[2]!, args[5]!)
    else
      none
  else if e.isAppOfArity ``_root_.ITree.ITree.bind 5 then
    let args := e.getAppArgs
    some (3, 4, args[0]!, args[4]!)
  else
    none

/-- Recognizes either `@Pure.pure (ITree E) inst α r` or `@ITree.ITree.ret E α r`,
    returning the argument index of `r`. -/
def asITreePureArgIdx? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``Pure.pure 4 then
    let args := e.getAppArgs
    if isITreeMonad args[0]! then some 3 else none
  else if e.isAppOfArity ``_root_.ITree.ITree.ret 3 then
    some 2
  else
    none

/-! ## 2. Tuple & Backward-Closure Projection Destructuring (`ProjTree`) -/

/-- Tree describing how a bound tuple variable is accessed via `Prod.fst` / `Prod.snd`. -/
private inductive ProjTree where
  | unused
  | whole
  | pair (fst snd : ProjTree)
  deriving Inhabited, BEq

private def ProjTree.merge : ProjTree → ProjTree → ProjTree
  | .unused, t => t
  | t, .unused => t
  | .whole, _ => .whole
  | _, .whole => .whole
  | .pair a1 b1, .pair a2 b2 => .pair (a1.merge a2) (b1.merge b2)

private def ProjTree.ofPath : List Bool → ProjTree
  | [] => .whole
  | false :: rest => .pair (ProjTree.ofPath rest) .unused
  | true :: rest => .pair .unused (ProjTree.ofPath rest)

/-- If `e` is a chain of `Prod.fst`/`Prod.snd` (or `.proj ``Prod`) rooted at `xFvarId`,
    returns the projection path (`false` = `fst`, `true` = `snd`) from `xFvarId` outward. -/
private partial def asFVarProjPath? (xFvarId : FVarId) (e : Expr) : Option (List Bool) :=
  go e []
where
  go (e : Expr) (acc : List Bool) : Option (List Bool) :=
    let e := e.consumeMData
    if e == .fvar xFvarId then
      some acc
    else
      match e with
      | .proj ``Prod 0 inner => go inner (false :: acc)
      | .proj ``Prod 1 inner => go inner (true :: acc)
      | _ =>
        if e.isAppOfArity ``Prod.fst 3 then
          let args := e.getAppArgs
          if !args[0]!.hasAnyFVar (· == xFvarId) && !args[1]!.hasAnyFVar (· == xFvarId) then
            go args[2]! (false :: acc)
          else none
        else if e.isAppOfArity ``Prod.snd 3 then
          let args := e.getAppArgs
          if !args[0]!.hasAnyFVar (· == xFvarId) && !args[1]!.hasAnyFVar (· == xFvarId) then
            go args[2]! (true :: acc)
          else none
        else none

/-- Collects how `xFvarId` is accessed throughout `e`. -/
private partial def collectProjTree (xFvarId : FVarId) (e : Expr) : ProjTree :=
  if !e.hasAnyFVar (· == xFvarId) then
    .unused
  else if let some path := asFVarProjPath? xFvarId e then
    ProjTree.ofPath path
  else
    match e with
    | .app f a => (collectProjTree xFvarId f).merge (collectProjTree xFvarId a)
    | .lam _ d b _ => (collectProjTree xFvarId d).merge (collectProjTree xFvarId b)
    | .forallE _ d b _ => (collectProjTree xFvarId d).merge (collectProjTree xFvarId b)
    | .letE _ t v b _ =>
      ((collectProjTree xFvarId t).merge (collectProjTree xFvarId v)).merge
        (collectProjTree xFvarId b)
    | .mdata _ inner => collectProjTree xFvarId inner
    | .proj _ _ inner => collectProjTree xFvarId inner
    | .fvar fid => if fid == xFvarId then .whole else .unused
    | _ => .unused

/-- Bound projection tree mapping each `.whole` leaf to a fresh `FVar` expression. -/
private inductive BoundProjTree where
  | unused
  | whole (fvar : Expr)
  | pair (fst snd : BoundProjTree)

private def BoundProjTree.lookupPrefix? : List Bool → BoundProjTree → Option (Expr × List Bool)
  | path, .whole fv => some (fv, path)
  | false :: rest, .pair a _ => a.lookupPrefix? rest
  | true :: rest, .pair _ b => b.lookupPrefix? rest
  | _, _ => none

/-- Replaces projection chains rooted at `xFvarId` with the fresh `FVar`s in `tree`. -/
private partial def substProjTree (xFvarId : FVarId) (tree : BoundProjTree) (e : Expr) : Expr :=
  if !e.hasAnyFVar (· == xFvarId) then
    e
  else if let some path := asFVarProjPath? xFvarId e then
    match tree.lookupPrefix? path with
    | some (fv, remainingPath) =>
      remainingPath.foldl (fun acc isSnd => Expr.proj ``Prod (if isSnd then 1 else 0) acc) fv
    | none => e
  else
    match e with
    | .app f a => e.updateApp! (substProjTree xFvarId tree f) (substProjTree xFvarId tree a)
    | .lam _ d b bi =>
      e.updateLambda! bi (substProjTree xFvarId tree d) (substProjTree xFvarId tree b)
    | .forallE _ d b bi =>
      e.updateForall! bi (substProjTree xFvarId tree d) (substProjTree xFvarId tree b)
    | .letE _ t v b nd =>
      e.updateLet! (substProjTree xFvarId tree t) (substProjTree xFvarId tree v)
        (substProjTree xFvarId tree b) nd
    | .mdata _ inner => e.updateMData! (substProjTree xFvarId tree inner)
    | .proj _ _ inner => e.updateProj! (substProjTree xFvarId tree inner)
    | _ => e

/-- Chooses a readable candidate binder name for a destructured tuple leaf. -/
private def suggestLeafName (baseName : Name) (ty : Expr) (isFstOfPairWithBack : Bool) : Name :=
  let baseClean := baseName.eraseMacroScopes
  if isITreeArrowTy ty then
    `back
  else if isFstOfPairWithBack &&
      (baseClean == `x || baseClean == `r || baseClean == `a || baseClean == `p || baseClean.isAnonymous) then
    `res
  else if baseClean.isAnonymous then
    `x
  else
    baseClean

/-- Builds a pattern `Term` from component pattern terms, flattening right-nested pairs. -/
private def mkPairPat (p1 p2 : Term) : DelabM Term := do
  match p2 with
  | `(($x, $xs,*)) => `(($p1, $x, $xs,*))
  | _ => `(($p1, $p2))

/-- Allocates local declarations for every `.whole` leaf of `tree` and passes the resulting
    pattern syntax and `BoundProjTree` to `k`. -/
private partial def withProjTreeBinders {α : Type}
    (baseName : Name) (ty : Expr) (body : Expr) (tree : ProjTree)
    (avoid : NameSet) (k : Term → BoundProjTree → DelabM α) : DelabM α := do
  match tree with
  | .unused =>
    k (← `(_)) .unused
  | .whole =>
    let cand := suggestLeafName baseName ty false
    let n ← getUnusedName cand body (avoid := avoid)
    Meta.withLocalDecl n .default ty fun fv =>
      k (mkIdent n) (.whole fv)
  | .pair t1 t2 =>
    let tyWhnf ← Meta.whnf ty
    match_expr tyWhnf with
    | Prod αTy βTy =>
      let hasBack := match t2 with
        | .whole => isITreeArrowTy βTy
        | .pair _ _ => true
        | .unused => false
      match t1 with
      | .whole =>
        let cand1 := suggestLeafName baseName αTy hasBack
        let n1 ← getUnusedName cand1 body (avoid := avoid)
        Meta.withLocalDecl n1 .default αTy fun fv1 =>
          withProjTreeBinders baseName βTy body t2 (avoid.insert n1) fun p2 bt2 => do
            k (← mkPairPat (mkIdent n1) p2) (.pair (.whole fv1) bt2)
      | _ =>
        withProjTreeBinders baseName αTy body t1 avoid fun p1 bt1 =>
          withProjTreeBinders baseName βTy body t2 avoid fun p2 bt2 => do
            k (← mkPairPat p1 p2) (.pair bt1 bt2)
    | _ =>
      let cand := suggestLeafName baseName ty false
      let n ← getUnusedName cand body (avoid := avoid)
      Meta.withLocalDecl n .default ty fun fv =>
        k (mkIdent n) (.whole fv)

/-- Checks if `e` is `Prod.casesOn α β motive (.fvar scrutId) (fun a b => body)`
    where `scrutId` does not appear inside the alternative lambda. -/
private def isProdCasesOnFVar (scrutId : FVarId) (e : Expr) : Bool :=
  if e.isAppOfArity ``Prod.casesOn 5 then
    let args := e.getAppArgs
    let scrut := args[3]!
    let alt := args[4]!
    scrut == .fvar scrutId && !alt.hasAnyFVar (· == scrutId) &&
      alt.isLambda && alt.bindingBody!.isLambda
  else
    false

/-- Recursively enters `Prod.casesOn scrut (fun a b => body')` (and nested `Prod.casesOn` on
    `a` or `b`), builds a tuple pattern `pat`, and runs `cont pat` in the inner `SubExpr`. -/
private partial def withProdCases {α : Type}
    (scrutId : FVarId) (cont : Term → DelabM α) : DelabM α := do
  let e ← getExpr
  guard <| isProdCasesOnFVar scrutId e
  withNaryArg 4 do
    let n1 ← getUnusedName (← getExpr).bindingName! (← getExpr).bindingBody!
    withBindingBody' n1 (fun fv1 => pure fv1) fun fv1 => do
      let n2 ← getUnusedName (← getExpr).bindingName! (← getExpr).bindingBody!
      withBindingBody' n2 (fun fv2 => pure fv2) fun fv2 => do
        let inner ← getExpr
        let fid1 := fv1.fvarId!
        let fid2 := fv2.fvarId!
        if isProdCasesOnFVar fid1 inner then
          withProdCases fid1 fun p1 => do
            let inner1 ← getExpr
            if isProdCasesOnFVar fid2 inner1 then
              withProdCases fid2 fun p2 => do
                cont (← mkPairPat p1 p2)
            else
              let p2 : Term ← if inner1.hasAnyFVar (· == fid2) then pure (mkIdent n2) else `(_)
              cont (← mkPairPat p1 p2)
        else if isProdCasesOnFVar fid2 inner then
          withProdCases fid2 fun p2 => do
            let inner1 ← getExpr
            let p1 : Term ← if inner1.hasAnyFVar (· == fid1) then pure (mkIdent n1) else `(_)
            cont (← mkPairPat p1 p2)
        else
          let p1 : Term ← if inner.hasAnyFVar (· == fid1) then pure (mkIdent n1) else `(_)
          let p2 : Term ← if inner.hasAnyFVar (· == fid2) then pure (mkIdent n2) else `(_)
          cont (← mkPairPat p1 p2)

/-! ## 3. General User-ADT & Standard `.casesOn` Inspection -/

/-- Metadata for a recognized enum/ADT `<I>.casesOn` application. -/
private structure EnumCasesInfo where
  indName  : Name
  scrutIdx : Nat
  ctors    : List (Name × Nat)

/-- Excluded structural/propositional inductives handled separately or better left to Lean's core delaborator. -/
private def isExcludedCasesInd (indName : Name) : Bool :=
  indName == ``Prod || indName == ``PProd || indName == ``MProd ||
  indName == ``Sigma || indName == ``PSigma || indName == ``Subtype ||
  indName == ``Eq || indName == ``HEq || indName == ``And || indName == ``Or ||
  indName == ``Exists || indName == ``Unit || indName == ``PUnit ||
  indName == ``Empty || indName == ``PEmpty || indName == ``False || indName == ``True

/-- Recognizes `<Ind>.casesOn` applications on enum/ADT inductives (including `Option`, `Sum`, `Bool`,
    and user-generated `#aeneas_gen_types` `inductive` types). -/
private def asEnumCasesOn? (env : Environment) (e : Expr) : Option EnumCasesInfo := do
  let .const fnName _ := e.getAppFn | none
  if fnName.getString! != "casesOn" then none
  let indName := fnName.getPrefix
  if isExcludedCasesInd indName then none
  let some (.inductInfo ival) := env.find? indName | none
  let scrutIdx := ival.numParams + 1 + ival.numIndices
  let expectedArity := scrutIdx + 1 + ival.ctors.length
  if e.getAppNumArgs != expectedArity then none
  let mut ctorInfos : List (Name × Nat) := []
  for ctorName in ival.ctors do
    let some (.ctorInfo cval) := env.find? ctorName | none
    ctorInfos := ctorInfos ++ [(ctorName, cval.numFields)]
  -- Only render 1-constructor inductives as `match` if they have fields; enums always have ≥1 ctor.
  if ctorInfos.isEmpty then none
  some { indName, scrutIdx, ctors := ctorInfos }

/-- Peels `numFields` lambda binders from a `.casesOn` minor premise, producing field pattern terms
    and running `kBody` inside the innermost SubExpr. -/
private partial def delabCtorFields {α : Type} (numFields : Nat)
    (kBody : DelabM α) : DelabM (Array Term × α) := do
  match numFields with
  | 0 => return (#[], ← kBody)
  | k + 1 =>
    let e ← getExpr
    guard e.isLambda
    let used := e.bindingBody!.hasLooseBVar 0
    let base := if e.bindingName!.eraseMacroScopes.isAnonymous then `x else e.bindingName!
    let n ← getUnusedName base e.bindingBody!
    let pat : Term ← if used then pure (mkIdent n) else `(_)
    withBindingBody n do
      let (restPats, res) ← delabCtorFields k kBody
      return (#[pat] ++ restPats, res)

/-- Builds a constructor pattern `.Ctor p₁ ... pₙ` (or `none` / `some x` / `true` / `false`). -/
private def mkCtorPattern (indName ctorName : Name) (fieldPats : Array Term) : DelabM Term := do
  let shortCtor := Name.mkSimple ctorName.getString!
  if indName == ``Bool || indName == ``Option then
    let cId := mkIdent shortCtor
    if fieldPats.isEmpty then
      return cId
    else
      `($cId $fieldPats*)
  else
    let cId := mkIdent shortCtor
    if fieldPats.isEmpty then
      `(.$cId:ident)
    else
      `(.$cId:ident $fieldPats*)

/-! ## 4. Mutual `do`-Block Sequence & Control-Flow Delaborator -/

/-- Converts a list of `doElem` syntax nodes into a `doSeq`. -/
private def mkDoSeq (elems : List (TSyntax `doElem)) :
    DelabM (TSyntax ``Parser.Term.doSeq) := do
  let items ← elems.toArray.mapM fun el => `(Parser.Term.doSeqItem|$el:doElem)
  `(Parser.Term.doSeq|$items:doSeqItem*)

mutual

/-- Delaborates an `ITree` expression as a sequence of `doElem`s, flattening `Bind.bind` /
    `ITree.bind`, `let`, `Prod.casesOn`, and hidden `ITree.tau` steps. -/
partial def delabDoElems : DelabM (List (TSyntax `doElem)) := do
  let e ← getExpr
  if let some (maIdx, kIdx, α, k) := asITreeBind? e then
    if k.isLambda then
      let maStx ← withNaryArg maIdx delab
      withNaryArg kIdx do
        let Expr.lam n dom body _ ← getExpr | failure
        if !body.hasLooseBVar 0 then
          let αWhnf ← Meta.whnf α
          let item ←
            if αWhnf.isConstOf ``Unit || αWhnf.isConstOf ``PUnit then
              `(doElem|$maStx:term)
            else
              `(doElem|let _ ← $maStx:term)
          withBindingBody n do
            return item :: (← delabDoElems)
        else
          let tmpName ← MonadQuotation.addMacroScope `_itree_bind_tmp
          let (isProdCases, tree) ← Meta.withLocalDeclD tmpName dom fun fv => do
            let bodyInst := body.instantiate1 fv
            pure (isProdCasesOnFVar fv.fvarId! bodyInst, collectProjTree fv.fvarId! bodyInst)
          if isProdCases then
            let n' ← getUnusedName n body
            withBindingBody' n' (fun fv => pure fv) fun fv =>
              withProdCases fv.fvarId! fun pat => do
                let item ← `(doElem|let $pat:term ← $maStx:term)
                return item :: (← delabDoElems)
          else
            match tree with
            | .pair _ _ =>
              Meta.withLocalDeclD tmpName dom fun fv => do
                let bodyInst := body.instantiate1 fv
                withProjTreeBinders n dom bodyInst tree {} fun pat btree => do
                  let bodySub := substProjTree fv.fvarId! btree bodyInst
                  let item ← `(doElem|let $pat:term ← $maStx:term)
                  let rest ← withTheReader SubExpr
                    (fun cfg => { cfg with expr := bodySub, pos := cfg.pos.pushBindingBody })
                    delabDoElems
                  return item :: rest
            | _ =>
              let n' ← getUnusedName n body
              withBindingBody n' do
                let idStx := mkIdent n'
                let item ← `(doElem|let $idStx:term ← $maStx:term)
                return item :: (← delabDoElems)
    else
      let stx ← delab
      return [← `(doElem|$stx:term)]
  else if e.isLet then
    let Expr.letE n t v b nondep ← getExpr | unreachable!
    let n ← getUnusedName n b
    let stxV ← descend v 1 delab
    let showType ← getPPOption getPPLetVarTypes
    let item ←
      if showType then
        let stxT ← descend t 0 delab
        if nondep then
          `(doElem|have $(mkIdent n) : $stxT := $stxV)
        else
          `(doElem|let $(mkIdent n) : $stxT := $stxV)
      else
        if nondep then
          `(doElem|have $(mkIdent n) := $stxV)
        else
          `(doElem|let $(mkIdent n) := $stxV)
    Meta.withLetDecl n t v (nondep := nondep) fun fvar =>
      descend (b.instantiate1 fvar) 2 do
        return item :: (← delabDoElems)
  else if e.isAppOfArity ``_root_.ITree.ITree.tau 3 then
    if !(← getPPOption getPPITreeTau) then
      withAppArg delabDoElems
    else
      let stx ← delab
      return [← `(doElem|$stx:term)]
  else if e.isAppOfArity ``Prod.casesOn 5 &&
      (e.getAppArgs[4]!).isLambda && (e.getAppArgs[4]!).bindingBody!.isLambda then
    let scrutStx ← withNaryArg 3 delab
    withNaryArg 4 do
      let e1 ← getExpr
      let u1 := e1.bindingBody!.hasLooseBVar 0
      let n1 ← getUnusedName (if e1.bindingName!.isAnonymous then `a else e1.bindingName!) e1.bindingBody!
      let p1 : Term ← if u1 then pure (mkIdent n1) else `(_)
      withBindingBody n1 do
        let e2 ← getExpr
        let u2 := e2.bindingBody!.hasLooseBVar 0
        let n2 ← getUnusedName (if e2.bindingName!.isAnonymous then `b else e2.bindingName!) e2.bindingBody!
        let p2 : Term ← if u2 then pure (mkIdent n2) else `(_)
        let pat ← mkPairPat p1 p2
        let item ← `(doElem|let $pat:term := $scrutStx:term)
        withBindingBody n2 do
          return item :: (← delabDoElems)
  else
    delabDoTail

/-- Delaborates the tail expression of a `do` block without introducing redundant `do` keywords. -/
partial def delabDoTail : DelabM (List (TSyntax `doElem)) := do
  let e ← getExpr
  if let some rIdx := asITreePureArgIdx? e then
    let rStx ← withNaryArg rIdx delab
    return [← `(doElem|return $rStx)]
  else if e.isAppOfArity ``ite 5 then
    let cStx ← withNaryArg 1 delab
    let tSeq ← withNaryArg 3 delabDoSeq
    let eSeq ← withNaryArg 4 delabDoSeq
    return [← `(doElem|if $cStx then $tSeq else $eSeq)]
  else if e.isAppOfArity ``dite 5 then
    let args := e.getAppArgs
    if args[3]!.isLambda && args[4]!.isLambda then
      let cStx ← withNaryArg 1 delab
      let tUses := args[3]!.bindingBody!.hasLooseBVar 0
      let eUses := args[4]!.bindingBody!.hasLooseBVar 0
      let (tSeq, hName) ← withNaryArg 3 do
        let n ← getUnusedName (← getExpr).bindingName! (← getExpr).bindingBody!
        withBindingBody n do
          return (← delabDoSeq, n)
      let eSeq ← withNaryArg 4 do
        withBindingBody hName delabDoSeq
      if !tUses && !eUses then
        return [← `(doElem|if $cStx then $tSeq else $eSeq)]
      else
        return [← `(doElem|if $(mkIdent hName):ident : $cStx then $tSeq else $eSeq)]
    else
      let stx ← delab
      return [← `(doElem|$stx:term)]
  else if e.isAppOfArity ``cond 4 then
    let cStx ← withNaryArg 1 delab
    let tSeq ← withNaryArg 2 delabDoSeq
    let eSeq ← withNaryArg 3 delabDoSeq
    return [← `(doElem|if $cStx then $tSeq else $eSeq)]
  else if e.isAppOfArity ``Bool.casesOn 4 then
    let cStx ← withNaryArg 1 delab
    let fSeq ← withNaryArg 2 delabDoSeq
    let tSeq ← withNaryArg 3 delabDoSeq
    return [← `(doElem|if $cStx then $tSeq else $fSeq)]
  else if let some info := asEnumCasesOn? (← getEnv) e then
    -- Verify every minor premise has at least `numFields` lambda binders before building `match`.
    let args := e.getAppArgs
    let mut allLambdasOk := true
    let mut idx := info.scrutIdx + 1
    for (_, nf) in info.ctors do
      let mut cur := args[idx]!
      for _ in [:nf] do
        if cur.isLambda then
          cur := cur.bindingBody!
        else
          allLambdasOk := false
      idx := idx + 1
    if allLambdasOk then
      let scrutStx ← withNaryArg info.scrutIdx delab
      let discr ← `(Parser.Term.matchDiscr|$scrutStx:term)
      let mut firstMatch? : Option (TSyntax `doElem) := none
      let mut altNodes : Array Syntax := #[]
      let mut mIdx := info.scrutIdx + 1
      for (ctorName, nf) in info.ctors do
        let (fieldPats, rhsSeq) ← withNaryArg mIdx (delabCtorFields nf delabDoSeq)
        let pat ← mkCtorPattern info.indName ctorName fieldPats
        let single ← `(doElem|match $discr:matchDiscr with | $pat:term => $rhsSeq)
        if firstMatch?.isNone then
          firstMatch? := some single
        let altsWrapper := single.raw.getArgs.back!
        altNodes := altNodes.push ((altsWrapper.getArg 0).getArg 0)
        mIdx := mIdx + 1
      if let some firstMatch := firstMatch? then
        let lastIdx := firstMatch.raw.getNumArgs - 1
        let altsWrapper := firstMatch.raw.getArg lastIdx
        let fullRaw := firstMatch.raw.setArg lastIdx (altsWrapper.setArg 0 (mkNullNode altNodes))
        return [⟨fullRaw⟩]
      else
        let stx ← delab
        return [← `(doElem|$stx:term)]
    else
      let stx ← delab
      return [← `(doElem|$stx:term)]
  else
    let stx ← delab
    return [← `(doElem|$stx:term)]

/-- Delaborates an `ITree` expression as a `doSeq` (flattening binds inside `do` branches). -/
partial def delabDoSeq : DelabM (TSyntax ``Parser.Term.doSeq) := do
  let elems ← delabDoElems
  mkDoSeq elems

end

/-! ## 5. Registered `@[delab]` Attributes -/

/-- Delaborates `Bind.bind` on `_root_.ITree.ITree` as idiomatic Lean `do`-notation. -/
@[delab app.Bind.bind]
def delabBindITree : Delab := whenNotPPOption getPPExplicit <| whenPPOption getPPNotation do
  let e ← getExpr
  let some (_, _, _, k) := asITreeBind? e | failure
  guard k.isLambda
  let seq ← delabDoSeq
  `(do $seq)

/-- Delaborates direct `_root_.ITree.ITree.bind` chains as idiomatic Lean `do`-notation. -/
@[delab app.ITree.ITree.bind]
def delabITreeBind : Delab := whenNotPPOption getPPExplicit <| whenPPOption getPPNotation do
  let e ← getExpr
  let some (_, _, _, k) := asITreeBind? e | failure
  guard k.isLambda
  let seq ← delabDoSeq
  `(do $seq)

/-- Delaborates standalone `_root_.ITree.ITree.ret r` as `pure r`. -/
@[delab app.ITree.ITree.ret]
def delabITreeRet : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation <| withOverApp 3 do
    let r ← withAppArg delab
    let pureId := mkIdent `pure
    `($pureId $r)

/-- Delaborates `_root_.ITree.ITree.tau t` as prefix `ITree.tau t` when `pp.itree.tau` is `true`,
    or hides the `.tau` step completely when `pp.itree.tau` is `false` (default). -/
@[delab app.ITree.ITree.tau]
def delabITreeTau : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation <| withOverApp 3 do
    if !(← getPPOption getPPITreeTau) then
      withAppArg delab
    else
      let fn ← withBoundedAppFn 3 delabConst
      let body ← withAppArg delab
      `($fn $body)

/-- Delaborates `Aeneas.ITree.loop body init`, destructuring tuple loop-state parameters
    `(s : A₁ × A₂ × ...)` in `body` into clean pattern lambdas `fun (x₁, x₂, ...) => ...`. -/
@[delab app.Aeneas.ITree.loop]
def delabAeneasLoop : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation <| withOverApp 5 do
    let e ← getExpr
    let args := e.getAppArgs
    let bodyExpr := args[3]!
    guard bodyExpr.isLambda
    let fnStx ← withBoundedAppFn 5 delabConst
    let initStx ← withNaryArg 4 delab
    let bodyStx ← withNaryArg 3 do
      let Expr.lam n dom body _ ← getExpr | failure
      let tmpName ← MonadQuotation.addMacroScope `_itree_loop_tmp
      let (isProdCases, tree) ← Meta.withLocalDeclD tmpName dom fun fv => do
        let bodyInst := body.instantiate1 fv
        pure (isProdCasesOnFVar fv.fvarId! bodyInst, collectProjTree fv.fvarId! bodyInst)
      if isProdCases then
        let n' ← getUnusedName n body
        withBindingBody' n' (fun fv => pure fv) fun fv =>
          withProdCases fv.fvarId! fun pat => do
            let innerStx ← delab
            `(fun $pat:term => $innerStx)
      else
        match tree with
        | .pair _ _ =>
          Meta.withLocalDeclD tmpName dom fun fv => do
            let bodyInst := body.instantiate1 fv
            withProjTreeBinders n dom bodyInst tree {} fun pat btree => do
              let bodySub := substProjTree fv.fvarId! btree bodyInst
              let innerStx ← withTheReader SubExpr
                (fun cfg => { cfg with expr := bodySub, pos := cfg.pos.pushBindingBody })
                delab
              `(fun $pat:term => $innerStx)
        | _ => delab
    `($fnStx $bodyStx $initStx)

/-- Delaborates top-level raw `<Adt>.casesOn` / `Prod.casesOn` applications whose return type
    is an `_root_.ITree.ITree E R` into idiomatic Lean `match ... with` (or `do let (a, b) := ...`),
    even when not enclosed in an outer `Bind.bind`. -/
@[delab app]
def delabTopLevelITreeCasesOn : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation do
    let e ← getExpr
    let .const fnName _ := e.getAppFn | failure
    guard (fnName.getString! == "casesOn")
    let retTy ← Meta.inferType e
    guard (isITreeTy retTy)
    if e.isAppOfArity ``Prod.casesOn 5 &&
        (e.getAppArgs[4]!).isLambda && (e.getAppArgs[4]!).bindingBody!.isLambda then
      let seq ← delabDoSeq
      `(do $seq)
    else if e.isAppOfArity ``Bool.casesOn 4 then
      let seq ← delabDoSeq
      `(do $seq)
    else if let some info := asEnumCasesOn? (← getEnv) e then
      let args := e.getAppArgs
      for i in [:info.ctors.length] do
        let (_, nf) := info.ctors[i]!
        let mut cur := args[info.scrutIdx + 1 + i]!
        for _ in [:nf] do
          guard cur.isLambda
          cur := cur.bindingBody!
      let scrutStx ← withNaryArg info.scrutIdx delab
      let discr ← `(Parser.Term.matchDiscr|$scrutStx:term)
      let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
      let mut mIdx := info.scrutIdx + 1
      for (ctorName, nf) in info.ctors do
        let (fieldPats, rhsTerm) ← withNaryArg mIdx (delabCtorFields nf delab)
        let pat ← mkCtorPattern info.indName ctorName fieldPats
        let alt ← `(Parser.Term.matchAltExpr| | $pat:term => $rhsTerm)
        alts := alts.push alt
        mIdx := mIdx + 1
      `(match $discr:matchDiscr with $alts:matchAlt*)
    else
      failure

/-! ## 6. `Aeneas.Std` Scalar Type & Literal Pretty-Printing -/

/-- Maps `MiniRust.LLBC.UIntTy` constructor names to `Aeneas.Std` 64-bit type alias names. -/
private def uintAliasName? : Name → Option Name
  | ``MiniRust.LLBC.UIntTy.U8    => some ``Aeneas.Std.U8
  | ``MiniRust.LLBC.UIntTy.U16   => some ``Aeneas.Std.U16
  | ``MiniRust.LLBC.UIntTy.U32   => some ``Aeneas.Std.U32
  | ``MiniRust.LLBC.UIntTy.U64   => some ``Aeneas.Std.U64
  | ``MiniRust.LLBC.UIntTy.U128  => some ``Aeneas.Std.U128
  | ``MiniRust.LLBC.UIntTy.Usize => some ``Aeneas.Std.Usize
  | _ => none

/-- Maps `MiniRust.LLBC.IntTy` constructor names to `Aeneas.Std` 64-bit type alias names. -/
private def intAliasName? : Name → Option Name
  | ``MiniRust.LLBC.IntTy.I8    => some ``Aeneas.Std.I8
  | ``MiniRust.LLBC.IntTy.I16   => some ``Aeneas.Std.I16
  | ``MiniRust.LLBC.IntTy.I32   => some ``Aeneas.Std.I32
  | ``MiniRust.LLBC.IntTy.I64   => some ``Aeneas.Std.I64
  | ``MiniRust.LLBC.IntTy.I128  => some ``Aeneas.Std.I128
  | ``MiniRust.LLBC.IntTy.Isize => some ``Aeneas.Std.Isize
  | _ => none

/-- Delaborates `Aeneas.Std.UScalar 64 .U64` (etc.) as `U64` (`Aeneas.Std.U64`). -/
@[delab app.Aeneas.Std.UScalar]
def delabUScalarTy : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation do
    let e ← getExpr
    guard <| e.isAppOfArity ``Aeneas.Std.UScalar 2
    let args := e.getAppArgs
    guard <| args[0]!.nat? == some 64
    let .const utyName _ := args[1]!.consumeMData | failure
    let some aliasName := uintAliasName? utyName | failure
    let id ← unresolveNameGlobalAvoidingLocals aliasName
    return mkIdent id

/-- Delaborates `Aeneas.Std.IScalar 64 .I64` (etc.) as `I64` (`Aeneas.Std.I64`). -/
@[delab app.Aeneas.Std.IScalar]
def delabIScalarTy : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation do
    let e ← getExpr
    guard <| e.isAppOfArity ``Aeneas.Std.IScalar 2
    let args := e.getAppArgs
    guard <| args[0]!.nat? == some 64
    let .const ityName _ := args[1]!.consumeMData | failure
    let some aliasName := intAliasName? ityName | failure
    let id ← unresolveNameGlobalAvoidingLocals aliasName
    return mkIdent id

/-- Extracts a concrete `Nat` value from `BitVec.ofNat w n` or `OfNat.ofNat (BitVec w) n _`. -/
private def extractBitVecNatLit? (bv : Expr) : Option Nat :=
  let bv := bv.consumeMData
  if bv.isAppOfArity ``BitVec.ofNat 2 then
    (bv.getAppArgs[1]!).nat?
  else if bv.isAppOfArity ``OfNat.ofNat 3 then
    (bv.getAppArgs[1]!).nat?
  else if bv.isAppOfArity ``BitVec.ofFin 2 then
    let finArg := (bv.getAppArgs[1]!).consumeMData
    if finArg.isAppOfArity ``Fin.mk 3 then (finArg.getAppArgs[1]!).nat? else none
  else
    none

/-- Delaborates concrete `UScalar.mk 64 ty (BitVec.ofNat w n)` literals cleanly as `n`
    (paired with `OfNat (UScalar ptrBits ty) n`). -/
@[delab app.Aeneas.Std.UScalar.mk]
def delabUScalarLit : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation do
    let e ← getExpr
    guard <| e.isAppOfArity ``Aeneas.Std.UScalar.mk 3
    let args := e.getAppArgs
    let some n := extractBitVecNatLit? args[2]! | failure
    return Syntax.mkNumLit (toString n)

/-- Bit-width of a `MiniRust.LLBC.IntTy` given pointer width `ptrBits`. -/
private def intTyBitWidth? (ptrBits : Nat) : Name → Option Nat
  | ``MiniRust.LLBC.IntTy.I8    => some 8
  | ``MiniRust.LLBC.IntTy.I16   => some 16
  | ``MiniRust.LLBC.IntTy.I32   => some 32
  | ``MiniRust.LLBC.IntTy.I64   => some 64
  | ``MiniRust.LLBC.IntTy.I128  => some 128
  | ``MiniRust.LLBC.IntTy.Isize => some ptrBits
  | _ => none

/-- Delaborates concrete `IScalar.mk ptrBits ty (BitVec.ofNat w n)` literals cleanly as `n`
    (for `0 ≤ n < 2^(w-1)`) or `-(2^w - n)` (for two's-complement negative literals `2^(w-1) ≤ n < 2^w`). -/
@[delab app.Aeneas.Std.IScalar.mk]
def delabIScalarLit : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation do
    let e ← getExpr
    guard <| e.isAppOfArity ``Aeneas.Std.IScalar.mk 3
    let args := e.getAppArgs
    let some n := extractBitVecNatLit? args[2]! | failure
    let ptrBits := (args[0]!).nat?.getD 64
    if let .const ityName _ := (args[1]!).consumeMData then
      if let some w := intTyBitWidth? ptrBits ityName then
        if w > 0 && 2 ^ (w - 1) ≤ n && n < 2 ^ w then
          let magLit := Syntax.mkNumLit (toString (2 ^ w - n))
          return ← `(-$magLit)
    return Syntax.mkNumLit (toString n)

/-! ## 7. `#print_itree` & `#print_itree!` Inspection Commands -/

/-- `#print_itree <ident>` prints a declaration with `pp.itree.tau` set to `true`
    (explicitly displaying `ITree.tau` steps). -/
elab "#print_itree " id:ident : command => do
  withScope (fun sc => { sc with opts := sc.opts.setBool pp.itree.tau.name true }) do
    elabCommand (← `(#print $id:ident))

/-- `#print_itree! <ident>` prints a declaration with `pp.itree.tau` set to `false`
    (hiding internal `ITree.tau` steps for clean shallow-Lean inspection). -/
elab "#print_itree! " id:ident : command => do
  withScope (fun sc => { sc with opts := sc.opts.setBool pp.itree.tau.name false }) do
    elabCommand (← `(#print $id:ident))

end Aeneas.ITree.Delab
